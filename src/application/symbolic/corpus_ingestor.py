from __future__ import annotations

import json
import re
import sqlite3
from pathlib import Path

from src.application.symbolic.frontier_miner import extract_concepts
from src.application.symbolic.main_theorem_miner import (
    DECL_RE,
    GLUE_NAME_SUBSTRS,
    PRIVATE_RE,
    SIMP_ATTR_RE,
    classify_roles,
    extract_doc_main_names,
)
from src.application.symbolic.subgraph_miner import is_valid_bridge_concept

NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.]+)")
OPEN_RE = re.compile(r"^\s*open(?:\s+scoped)?\s+([A-Za-z0-9_.\s]+)")
DEF_DECL_RE = re.compile(
    r"^(?:@\[.*?\]\s*)*(?:public\s+|protected\s+|noncomputable\s+)*"
    r"(?:def|structure|class|abbrev|inductive)\s+([A-Za-z0-9_.']+)\b"
)


def ensure_base_schema(conn: sqlite3.Connection) -> None:
    """Idempotently ensure v3 graph-base tables & columns exist on main_theorems.db."""
    conn.executescript(
        """
        CREATE TABLE IF NOT EXISTS main_theorems (
            id INTEGER PRIMARY KEY,
            name TEXT,
            domain TEXT,
            rel_file TEXT,
            in_main_doc INTEGER,
            proof_lines INTEGER,
            roles_json TEXT,
            signature TEXT,
            concepts_json TEXT,
            source TEXT DEFAULT 'paperlib'
        );
        CREATE INDEX IF NOT EXISTS idx_mt_domain ON main_theorems (domain);

        CREATE TABLE IF NOT EXISTS main_concepts (
            thm_id INTEGER,
            concept TEXT
        );
        CREATE INDEX IF NOT EXISTS idx_mc_concept ON main_concepts (concept);

        CREATE TABLE IF NOT EXISTS definitions (
            id INTEGER PRIMARY KEY,
            source TEXT,
            domain TEXT,
            rel_file TEXT,
            name TEXT,
            full_name TEXT,
            body_concepts_json TEXT
        );
        CREATE INDEX IF NOT EXISTS idx_def_source ON definitions (source);
        CREATE INDEX IF NOT EXISTS idx_def_name ON definitions (name);

        CREATE TABLE IF NOT EXISTS core_concepts (
            concept TEXT PRIMARY KEY,
            mathlib_df INTEGER
        );
        """
    )
    cols = {r[1] for r in conn.execute("PRAGMA table_info(main_theorems)")}
    if "source" not in cols:
        conn.execute("ALTER TABLE main_theorems ADD COLUMN source TEXT DEFAULT 'paperlib'")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_mt_source ON main_theorems (source)")
    conn.commit()


def normalize_with_open_context(sig: str, open_prefixes: list[str], current_ns: str) -> str:
    """
    Append namespace-qualified aliases for bare identifiers when unambiguous `open`
    prefixes are present, improving cross-repo concept alignment.
    """
    if not open_prefixes and not current_ns:
        return sig
    # Keep signature intact; extract bare UpperCamel concepts and attach normalized prefixes
    # only if they appear as top-level identifiers not already dotted.
    extras: list[str] = []
    seen = set()
    for m in re.finditer(r"(?<![A-Za-z0-9_.])([A-Z][A-Za-z0-9_]{4,})\b", sig):
        tok = m.group(1)
        if tok in seen or not is_valid_bridge_concept(tok):
            continue
        seen.add(tok)
        if current_ns and not tok.startswith(current_ns + "."):
            extras.append(f"{current_ns}.{tok}")
        for pref in open_prefixes[:3]:
            if pref and pref[0].isupper() and not tok.startswith(pref + "."):
                extras.append(f"{pref}.{tok}")
    if not extras:
        return sig
    return sig + " " + " ".join(extras[:6])


def _extract_file_context(text: str) -> tuple[str, list[str]]:
    ns = ""
    opens: list[str] = []
    for line in text.splitlines()[:80]:
        m_ns = NAMESPACE_RE.match(line)
        if m_ns and not ns:
            ns = m_ns.group(1)
        m_op = OPEN_RE.match(line)
        if m_op:
            for tok in m_op.group(1).split():
                if tok in {"in", "hiding", "renaming"}:
                    break
                if tok[0].isupper() and tok not in opens:
                    opens.append(tok)
    return ns, opens


class CorpusIngestor:
    """
    Incremental multi-repo Lean 4 corpus ingestor for `data/main_theorems.db`.

    - Supports idempotent per-source ingestion (`grh-compact`, `discoveries`, etc.)
      without wiping existing PaperLib rows.
    - Indexes both substantive theorems and non-private `def`/`structure`/`class`/`abbrev`
      definitions with namespace/open context awareness.
    - Syncs `core_concepts` from `data/mathlib_index.db` to reward mainstream external concepts.
    """

    def __init__(self, db_path: Path) -> None:
        self.db_path = db_path

    def ingest_directory(self, source: str, root: Path, min_proof_lines: int = 4) -> dict[str, int]:
        if not root.exists():
            raise FileNotFoundError(f"Corpus root not found: {root}")

        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        conn = sqlite3.connect(self.db_path)
        ensure_base_schema(conn)

        # Idempotent replace for this source only
        old_ids = [r[0] for r in conn.execute("SELECT id FROM main_theorems WHERE source = ?", (source,))]
        if old_ids:
            conn.executemany("DELETE FROM main_concepts WHERE thm_id = ?", [(i,) for i in old_ids])
            conn.execute("DELETE FROM main_theorems WHERE source = ?", (source,))
        conn.execute("DELETE FROM definitions WHERE source = ?", (source,))

        next_id = (conn.execute("SELECT COALESCE(MAX(id), 0) FROM main_theorems").fetchone()[0] or 0) + 1
        lean_files = sorted(root.rglob("*.lean")) if root.is_dir() else [root]

        thm_rows = []
        concept_rows = []
        def_rows = []
        scanned_files = 0

        for f in lean_files:
            try:
                text = f.read_text(encoding="utf-8", errors="ignore")
            except OSError:
                continue
            scanned_files += 1
            rel = str(f.relative_to(root)) if root.is_dir() else f.name
            parts = Path(rel).parts
            domain = f"{source}:{parts[0]}" if len(parts) >= 2 else source
            doc_mains = extract_doc_main_names(text)
            file_ns, file_opens = _extract_file_context(text)

            lines = text.splitlines()
            n_lines = len(lines)
            i = 0
            while i < n_lines:
                raw = lines[i]
                stripped = raw.strip()

                # Capture top-level definitions (def / structure / class / abbrev)
                dm = DEF_DECL_RE.match(stripped) if not PRIVATE_RE.match(raw) else None
                if dm and not raw.startswith(" "):
                    dname = dm.group(1)
                    j = i + 1
                    buf = [stripped]
                    while j < min(n_lines, i + 15):
                        nxt = lines[j]
                        if j > i and nxt and not nxt.startswith(" ") and not nxt.startswith("\t"):
                            break
                        buf.append(nxt.strip())
                        j += 1
                    body_text = " ".join(buf)
                    b_concepts = sorted(c for c in extract_concepts(body_text) if is_valid_bridge_concept(c))
                    full_dname = f"{file_ns}.{dname}" if file_ns and "." not in dname else dname
                    if b_concepts:
                        def_rows.append((source, domain, rel, dname, full_dname, json.dumps(b_concepts)))
                    i = j
                    continue

                # Capture substantive theorems / lemmas
                m = DECL_RE.match(stripped)
                if not m or PRIVATE_RE.match(raw) or SIMP_ATTR_RE.search(raw):
                    i += 1
                    continue

                name = m.group(1)
                low = name.lower()
                in_doc = 1 if (name in doc_mains or name.split(".")[-1] in doc_mains) else 0
                if not in_doc and any(sub in low for sub in GLUE_NAME_SUBSTRS):
                    i += 1
                    continue

                sig_parts = [stripped]
                j = i + 1
                while j < min(n_lines, i + 25) and ":=" not in sig_parts[-1]:
                    sig_parts.append(lines[j].strip())
                    j += 1
                full_sig = " ".join(sig_parts)
                if ":=" in full_sig:
                    full_sig = full_sig.split(":=", 1)[0].strip()

                k = j
                while k < n_lines:
                    ln = lines[k]
                    if ln and not ln.startswith(" ") and not ln.startswith("\t") and not ln.startswith("--"):
                        break
                    k += 1
                proof_lines = max(1, k - j + 1)

                if not in_doc and proof_lines < min_proof_lines:
                    i = k
                    continue

                enriched = normalize_with_open_context(full_sig, file_opens, file_ns)
                concepts = sorted(c for c in extract_concepts(enriched) if is_valid_bridge_concept(c))
                if not concepts:
                    i = k
                    continue

                tid = next_id
                next_id += 1
                roles = classify_roles(name, full_sig)
                thm_rows.append(
                    (
                        tid,
                        name,
                        domain,
                        rel,
                        in_doc,
                        proof_lines,
                        json.dumps(roles),
                        full_sig[:600],
                        json.dumps(concepts),
                        source,
                    )
                )
                for c in concepts:
                    concept_rows.append((tid, c))
                i = k

        conn.executemany(
            """
            INSERT INTO main_theorems
            (id, name, domain, rel_file, in_main_doc, proof_lines, roles_json, signature, concepts_json, source)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            thm_rows,
        )
        conn.executemany("INSERT INTO main_concepts (thm_id, concept) VALUES (?, ?)", concept_rows)
        conn.executemany(
            """
            INSERT INTO definitions (source, domain, rel_file, name, full_name, body_concepts_json)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            def_rows,
        )
        conn.commit()
        conn.close()

        return {
            "files_scanned": scanned_files,
            "theorems_ingested": len(thm_rows),
            "definitions_ingested": len(def_rows),
            "concept_edges": len(concept_rows),
        }

    def refresh_core_concepts(self, mathlib_db: Path) -> int:
        """Populate `core_concepts` from Mathlib's indexed predicates & theorem symbols."""
        if not mathlib_db.exists():
            raise FileNotFoundError(f"Mathlib index not found: {mathlib_db}")

        mcon = sqlite3.connect(mathlib_db)
        counts: dict[str, int] = {}
        for (head, cnt) in mcon.execute(
            "SELECT concl_head, COUNT(*) FROM theorems WHERE concl_head != '' GROUP BY concl_head"
        ):
            if is_valid_bridge_concept(head):
                counts[head] = counts.get(head, 0) + cnt
        for (head, cnt) in mcon.execute(
            "SELECT prem_head, COUNT(*) FROM theorem_premises WHERE prem_head != '' GROUP BY prem_head"
        ):
            if is_valid_bridge_concept(head):
                counts[head] = counts.get(head, 0) + cnt
        # Also include module-level mathematical concepts from non-plumbing Mathlib conclusions
        for (concl,) in mcon.execute("SELECT conclusion FROM theorems WHERE is_plumbing = 0 LIMIT 40000"):
            for c in extract_concepts(concl):
                if is_valid_bridge_concept(c):
                    counts[c] = counts.get(c, 0) + 1
        mcon.close()

        conn = sqlite3.connect(self.db_path)
        ensure_base_schema(conn)
        conn.execute("DELETE FROM core_concepts")
        conn.executemany(
            "INSERT INTO core_concepts (concept, mathlib_df) VALUES (?, ?)",
            [(c, df) for c, df in counts.items() if df >= 2],
        )
        conn.commit()
        total = conn.execute("SELECT COUNT(*) FROM core_concepts").fetchone()[0]
        conn.close()
        return total
