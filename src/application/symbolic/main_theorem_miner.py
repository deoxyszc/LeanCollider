from __future__ import annotations

import json
import math
import re
import sqlite3
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
from pathlib import Path

from src.application.symbolic.frontier_miner import ATTR_MEGA_RE, extract_concepts

MAIN_SECTION_RE = re.compile(
    r"##\s*(?:Main\s+(?:declarations|results|theorems|statements|definitions))",
    re.IGNORECASE,
)
BACKTICK_IDENT_RE = re.compile(r"`([A-Za-z_][A-Za-z0-9_.']*)`")
DECL_RE = re.compile(
    r"^(?:@\[.*?\]\s*)*(?:public\s+|protected\s+|noncomputable\s+)*"
    r"(?:theorem|lemma)\s+([A-Za-z0-9_.']+)\b"
)
PRIVATE_RE = re.compile(r"^\s*(?:@\[.*?\]\s*)*private\b")
SIMP_ATTR_RE = re.compile(r"@\[[^\]]*\bsimp\b[^\]]*\]")

GLUE_NAME_SUBSTRS = (
    "_def", "_aux", "_mk", "mk_", "_coe", "coe_", "_cast", "cast_",
    "_self", "_zero", "_one", "_bot", "_top", "_simp", "rfl", "ext",
    "_apply", "_mem", "mem_", "_iff_true", "_iff_false", "_congr",
)

# Role classification keywords for Stage 2 structural pattern matching
ROLE_KEYWORDS: dict[str, tuple[str, ...]] = {
    "SYMMETRY": (
        "Equiv", "Bijective", "MulEquiv", "AddEquiv", "RingEquiv", "LinearEquiv",
        "Homeomorph", "Isometry", "Group", "MulAction", "AddAction", "Perm",
        "Aut", "Conj", "Invariant", "Symmetric", "Commute",
    ),
    "INVARIANT": (
        "Entropy", "shannonEntropy", "renyiEntropy", "klDiv", "Measure",
        "det", "trace", "rank", "eigenvalue", "spectrum", "spectralRadius",
        "chromaticNumber", "dominationNumber", "independenceNumber", "cliqueNumber",
        "diameter", "girth", "genus", "eulerChar", "volume", "dimension", "finrank",
    ),
    "EXTREMAL": (
        "≤", "<", "sSup", "sInf", "IsMax", "IsMin", "Max", "Min",
        "UpperBound", "LowerBound", "Bound", "Optimal", "Extremal",
    ),
    "EXISTENCE": (
        "∃", "Exists", "Infinite", "Finite", "Nonempty", "Reachable", "Recurrent",
    ),
}


def extract_doc_main_names(text: str) -> set[str]:
    """Extract backticked declaration names listed under `## Main declarations/results`."""
    m = MAIN_SECTION_RE.search(text[:6000])
    if not m:
        return set()
    # Read until the next markdown heading or end of docblock `-/`
    start = m.end()
    tail = text[start : start + 4000]
    end_candidates = [pos for pos in (tail.find("-/"), tail.find("\n## ")) if pos != -1]
    section = tail[: min(end_candidates)] if end_candidates else tail

    names: set[str] = set()
    for bm in BACKTICK_IDENT_RE.finditer(section):
        raw = bm.group(1)
        names.add(raw)
        if "." in raw:
            names.add(raw.split(".")[-1])
    return names


def classify_roles(name: str, sig: str) -> list[str]:
    text = f"{name} {sig}"
    roles = []
    for role, kws in ROLE_KEYWORDS.items():
        if any(kw in text for kw in kws):
            roles.append(role)
    return roles or ["GENERAL"]


@dataclass
class MainCollision:
    score: float
    shared_concepts: list[str]
    role_pair: str
    # Theorem A
    dom_a: str
    file_a: str
    name_a: str
    roles_a: list[str]
    sig_a: str
    # Theorem B
    dom_b: str
    file_b: str
    name_b: str
    roles_b: list[str]
    sig_b: str


class MainTheoremMiner:
    """
    Stage 1+2 Engine:
      1. Purifies PaperLib (~986k decls -> ~20k-50k top-level main theorems) using
         module `## Main declarations` curation + proof substance + glue filtering.
      2. Tags each main theorem with structural roles (SYMMETRY, INVARIANT, EXTREMAL, EXISTENCE).
      3. Collides cross-domain main theorems sharing rare mathematical concepts and
         complementary structural roles (e.g., SYMMETRY x INVARIANT).
    """

    def __init__(self, paperlib_root: Path, db_path: Path) -> None:
        self.paperlib_root = paperlib_root
        self.db_path = db_path

    def build_index(self) -> dict[str, int]:
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        if self.db_path.exists():
            self.db_path.unlink()

        conn = sqlite3.connect(self.db_path)
        conn.executescript(
            """
            CREATE TABLE main_theorems (
                id INTEGER PRIMARY KEY,
                name TEXT,
                domain TEXT,
                rel_file TEXT,
                in_main_doc INTEGER,
                proof_lines INTEGER,
                roles_json TEXT,
                signature TEXT,
                concepts_json TEXT
            );
            CREATE INDEX idx_mt_domain ON main_theorems (domain);

            CREATE TABLE main_concepts (
                thm_id INTEGER,
                concept TEXT
            );
            CREATE INDEX idx_mc_concept ON main_concepts (concept);
            """
        )
        cur = conn.cursor()

        pl_dir = self.paperlib_root / "PaperLib"
        files = list(pl_dir.rglob("*.lean")) if pl_dir.exists() else []

        thm_rows = []
        concept_rows = []
        tid = 0
        total_scanned_decls = 0
        doc_curated_hits = 0

        for f in files:
            rel_path = f.relative_to(pl_dir)
            if len(rel_path.parts) < 2:
                continue
            domain = rel_path.parts[0]
            rel = str(rel_path)

            try:
                text = f.read_text(encoding="utf-8", errors="ignore")
            except Exception:
                continue

            doc_main = extract_doc_main_names(text)
            lines = text.splitlines()
            n = len(lines)

            # Find all theorem/lemma declaration start indices to estimate proof lengths
            decl_positions: list[tuple[int, str]] = []
            for idx, line in enumerate(lines):
                if PRIVATE_RE.match(line):
                    continue
                dm = DECL_RE.match(line)
                if dm:
                    decl_positions.append((idx, dm.group(1)))

            total_scanned_decls += len(decl_positions)

            for pos_i, (i, name) in enumerate(decl_positions):
                # Filter glue names and @[megatheorem] / @[simp]
                if any(g in name.lower() for g in GLUE_NAME_SUBSTRS):
                    continue
                prev_ctx = " ".join(lines[max(0, i - 3) : i + 1])
                if ATTR_MEGA_RE.search(prev_ctx) or SIMP_ATTR_RE.search(prev_ctx):
                    continue

                # Estimate proof length until next declaration (or EOF)
                next_i = decl_positions[pos_i + 1][0] if pos_i + 1 < len(decl_positions) else min(n, i + 80)
                proof_lines = max(1, next_i - i)

                short_name = name.split(".")[-1]
                in_doc = 1 if (name in doc_main or short_name in doc_main) else 0

                # Strict purification criterion:
                # Either explicitly highlighted in `## Main declarations` (with >= 3 lines)
                # OR a substantial non-private theorem (>= 25 lines of proof)
                if not ((in_doc and proof_lines >= 3) or proof_lines >= 25):
                    continue

                # Extract signature up to `:=`
                sig_lines = [lines[i]]
                j = i + 1
                while ":=" not in sig_lines[-1] and j < n and j < i + 12:
                    sig_lines.append(lines[j])
                    j += 1
                full = " ".join(l.strip() for l in sig_lines)
                if ":=" not in full:
                    continue
                sig = full.split(":=", 1)[0].strip()
                if len(sig) < 25 or len(sig) > 450:
                    continue

                concepts = sorted(extract_concepts(sig))
                if len(concepts) < 2:
                    continue

                roles = classify_roles(name, sig)
                tid += 1
                if in_doc:
                    doc_curated_hits += 1
                thm_rows.append(
                    (
                        tid,
                        name,
                        domain,
                        rel,
                        in_doc,
                        proof_lines,
                        json.dumps(roles, ensure_ascii=False),
                        sig,
                        json.dumps(concepts, ensure_ascii=False),
                    )
                )
                for c in concepts:
                    concept_rows.append((tid, c))

        cur.executemany(
            """
            INSERT INTO main_theorems (
                id, name, domain, rel_file, in_main_doc, proof_lines, roles_json, signature, concepts_json
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            thm_rows,
        )
        cur.executemany(
            "INSERT INTO main_concepts (thm_id, concept) VALUES (?, ?)",
            concept_rows,
        )
        conn.commit()
        conn.close()

        return {
            "files_scanned": len(files),
            "public_decls_seen": total_scanned_decls,
            "main_theorems_kept": len(thm_rows),
            "doc_curated_hits": doc_curated_hits,
            "compression_pct": round((1 - len(thm_rows) / max(total_scanned_decls, 1)) * 100, 1),
        }

    def collide(
        self,
        min_shared: int = 2,
        max_concept_df: int = 120,
        limit: int = 30,
        complementary_only: bool = True,
    ) -> list[MainCollision]:
        conn = sqlite3.connect(self.db_path)
        cur = conn.cursor()

        total_thms = cur.execute("SELECT COUNT(*) FROM main_theorems").fetchone()[0]
        if total_thms == 0:
            conn.close()
            return []

        # Document frequency of concepts
        df_rows = cur.execute(
            "SELECT concept, COUNT(DISTINCT thm_id) FROM main_concepts GROUP BY concept"
        ).fetchall()
        concept_df = {c: cnt for c, cnt in df_rows if 2 <= cnt <= max_concept_df}

        # Load metadata for main theorems
        meta = {}
        for row in cur.execute(
            "SELECT id, name, domain, rel_file, in_main_doc, proof_lines, roles_json, signature FROM main_theorems"
        ):
            tid, name, dom, rel, in_doc, plines, rjson, sig = row
            meta[tid] = {
                "name": name,
                "domain": dom,
                "file": rel,
                "in_doc": in_doc,
                "proof_lines": plines,
                "roles": json.loads(rjson),
                "sig": sig,
            }

        # Build inverted index for rare concepts that span >= 2 domains
        c_to_tids: dict[str, list[int]] = defaultdict(list)
        for tid, c in cur.execute("SELECT thm_id, concept FROM main_concepts"):
            if c in concept_df:
                c_to_tids[c].append(tid)
        conn.close()

        # Accumulate cross-domain theorem pairs sharing rare concepts
        pair_concepts: dict[tuple[int, int], list[str]] = defaultdict(list)
        for c, tids in c_to_tids.items():
            # Skip concepts confined to a single domain
            doms = {meta[t]["domain"] for t in tids}
            if len(doms) < 2:
                continue
            # Cap per-concept list to keep O(k^2) fast
            sample_tids = sorted(tids, key=lambda t: (meta[t]["in_doc"], meta[t]["proof_lines"]), reverse=True)[:45]
            for i_idx, a in enumerate(sample_tids):
                da = meta[a]["domain"]
                for b in sample_tids[i_idx + 1 :]:
                    if meta[b]["domain"] == da:
                        continue
                    key = (a, b) if a < b else (b, a)
                    pair_concepts[key].append(c)

        # Complementary structural role pairs that often yield deep theorems
        complementary_pairs = {
            ("SYMMETRY", "INVARIANT"),
            ("INVARIANT", "SYMMETRY"),
            ("SYMMETRY", "EXTREMAL"),
            ("EXTREMAL", "SYMMETRY"),
            ("INVARIANT", "EXTREMAL"),
            ("EXTREMAL", "INVARIANT"),
            ("EXISTENCE", "INVARIANT"),
            ("INVARIANT", "EXISTENCE"),
        }

        scored: list[MainCollision] = []
        for (a, b), shared in pair_concepts.items():
            if len(shared) < min_shared:
                continue
            ma, mb = meta[a], meta[b]
            # Check complementary role pairs
            matched_role_pair = ""
            for ra in ma["roles"]:
                for rb in mb["roles"]:
                    if (ra, rb) in complementary_pairs:
                        matched_role_pair = f"{ra} × {rb}"
                        break
                if matched_role_pair:
                    break

            if complementary_only and not matched_role_pair:
                continue
            if not matched_role_pair:
                matched_role_pair = f"{ma['roles'][0]} × {mb['roles'][0]}"

            idf_score = sum(math.log((total_thms + 1) / (concept_df[c] + 1)) for c in shared)
            doc_bonus = (ma["in_doc"] + mb["in_doc"]) * 2.5
            comp_bonus = 6.0 if ("SYMMETRY" in matched_role_pair and "INVARIANT" in matched_role_pair) else 3.0
            score = round(idf_score + doc_bonus + comp_bonus, 2)

            scored.append(
                MainCollision(
                    score=score,
                    shared_concepts=sorted(shared),
                    role_pair=matched_role_pair,
                    dom_a=ma["domain"],
                    file_a=ma["file"],
                    name_a=ma["name"],
                    roles_a=ma["roles"],
                    sig_a=ma["sig"],
                    dom_b=mb["domain"],
                    file_b=mb["file"],
                    name_b=mb["name"],
                    roles_b=mb["roles"],
                    sig_b=mb["sig"],
                )
            )

        scored.sort(key=lambda x: x.score, reverse=True)

        # Diversify across files and domain pairs
        diverse: list[MainCollision] = []
        seen_files: Counter = Counter()
        seen_dom_pair: Counter = Counter()
        for item in scored:
            dp = tuple(sorted((item.dom_a, item.dom_b)))
            if seen_files[item.file_a] >= 2 or seen_files[item.file_b] >= 2:
                continue
            if seen_dom_pair[dp] >= 4:
                continue
            seen_files[item.file_a] += 1
            seen_files[item.file_b] += 1
            seen_dom_pair[dp] += 1
            diverse.append(item)
            if len(diverse) >= limit:
                break
        return diverse

    @staticmethod
    def save_jsonl(items: list[MainCollision], out_path: Path) -> None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        with out_path.open("w", encoding="utf-8") as f:
            for it in items:
                f.write(json.dumps(asdict(it), ensure_ascii=False) + "\n")
