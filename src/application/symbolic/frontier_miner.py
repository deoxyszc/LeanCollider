from __future__ import annotations

import json
import math
import re
import sqlite3
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
from pathlib import Path

# Match Lean 4.33+/4.36+ theorem/lemma declarations (including `public theorem`)
DECL_RE = re.compile(
    r"^(?:@\[.*?\]\s*)*(?:public\s+|private\s+|protected\s+|noncomputable\s+)*"
    r"(?:theorem|lemma)\s+([A-Za-z0-9_.']+)\b"
)
ATTR_OPEN_RE = re.compile(r"@\[[^\]]*category\s+research\s+open[^\]]*\]")
ATTR_MEGA_RE = re.compile(r"@\[[^\]]*megatheorem[^\]]*\]")
IDENT_RE = re.compile(r"\b([A-Za-z][A-Za-z0-9_.']{3,})\b")

# Ubiquitous Lean / Mathlib plumbing identifiers to ignore in concept matching
STOP_SYMBOLS = {
    "theorem", "lemma", "public", "private", "protected", "noncomputable",
    "Type", "Prop", "Sort", "sorry", "where", "with", "match", "have", "from",
    "true", "false", "True", "False", "Exists", "Forall", "Function",
    "Set", "Finset", "Fintype", "List", "Option", "Prod", "Subtype", "Quotient",
    "Nat", "Int", "Real", "Rat", "Complex", "ENat", "NNReal", "ENNReal", "ZMod",
    "Set.univ", "Set.Icc", "Set.Ico", "Set.Ioo", "Set.Ici", "Set.Ioi",
    "Finset.range", "Finset.Icc", "Finset.Ico", "Finset.univ", "Finset.filter",
    "Finset.card", "Set.ncard", "Nat.card", "Set.Finite", "Set.Infinite",
    "Finite", "Infinite", "Inhabited", "Nonempty", "Decidable", "DecidableEq",
    "DecidablePred", "Countable", "MeasurableSpace", "TopologicalSpace",
    "MetricSpace", "PseudoMetricSpace", "NormedAddCommGroup", "NormedSpace",
    "CommRing", "Ring", "Field", "Group", "CommGroup", "AddCommGroup",
    "Monoid", "CommMonoid", "Semiring", "CommSemiring", "Module", "Algebra",
    "LinearOrder", "PartialOrder", "Preorder", "CompleteLattice", "Order",
    "Continuous", "Measurable", "Monotone", "StrictMono", "Injective",
    "Surjective", "Bijective", "Function.Injective", "Function.Surjective",
    "Filter", "Filter.atTop", "Filter.Tendsto", "Filter.Eventually",
    "Real.log", "Real.exp", "Real.sqrt", "Real.pi", "norm", "dist", "card",
    "length", "size", "zero", "succ", "cast", "Equiv", "LinearMap", "RingHom",
    "MonoidHom", "AddMonoidHom", "Subgroup", "Submodule", "Ideal", "Fact",
    "answer", "sorry", "Mathlib", "PaperLib",
}


def extract_concepts(sig: str) -> set[str]:
    """Extract distinctive mathematical identifiers from a Lean theorem signature."""
    concepts: set[str] = set()
    for m in IDENT_RE.finditer(sig):
        tok = m.group(1).strip(".")
        if not tok or tok in STOP_SYMBOLS:
            continue
        # Require either dotted qualified name or meaningful length >= 5
        if "." in tok:
            # Skip purely lowercase local method chains unless well-known math prefix
            head = tok.split(".")[0]
            if head[0].isupper() and tok not in STOP_SYMBOLS:
                concepts.add(tok)
        elif len(tok) >= 5 and tok[0].isupper():
            concepts.add(tok)
    return concepts


@dataclass
class FrontierConjectureMatch:
    score: float
    shared_concepts: list[str]
    # Open conjecture from FormalConjectures
    conj_name: str
    conj_file: str
    conj_sig: str
    # Matching theorem from PaperLib
    paper_domain: str
    paper_file: str
    paper_thm_name: str
    paper_sig: str
    is_megatheorem: bool


class FrontierMiner:
    def __init__(self, paperlib_root: Path, conjectures_root: Path, db_path: Path) -> None:
        self.paperlib_root = paperlib_root
        self.conjectures_root = conjectures_root
        self.db_path = db_path

    def build_index(self) -> dict[str, int]:
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        if self.db_path.exists():
            self.db_path.unlink()

        conn = sqlite3.connect(self.db_path)
        conn.executescript(
            """
            CREATE TABLE open_conjectures (
                id INTEGER PRIMARY KEY,
                name TEXT,
                rel_file TEXT,
                signature TEXT,
                concepts_json TEXT
            );
            CREATE TABLE conjecture_concepts (
                conjecture_id INTEGER,
                concept TEXT
            );
            CREATE INDEX idx_cc_concept ON conjecture_concepts (concept);

            CREATE TABLE paper_theorems (
                id INTEGER PRIMARY KEY,
                name TEXT,
                domain TEXT,
                rel_file TEXT,
                is_megatheorem INTEGER,
                signature TEXT,
                concepts_json TEXT
            );
            CREATE TABLE paper_concepts (
                paper_thm_id INTEGER,
                concept TEXT
            );
            CREATE INDEX idx_pc_concept ON paper_concepts (concept);
            """
        )
        cur = conn.cursor()

        # 1. Index FormalConjectures (research open)
        fc_dir = self.conjectures_root / "FormalConjectures"
        fc_files = list(fc_dir.rglob("*.lean")) if fc_dir.exists() else []
        conj_rows = []
        cc_rows = []
        cid = 0

        for f in fc_files:
            rel = str(f.relative_to(fc_dir))
            try:
                lines = f.read_text(encoding="utf-8", errors="ignore").splitlines()
            except Exception:
                continue

            n = len(lines)
            i = 0
            while i < n:
                if ATTR_OPEN_RE.search(lines[i]):
                    # Look ahead up to 4 lines for the theorem declaration
                    k = i + 1
                    while k < n and k <= i + 4 and not DECL_RE.match(lines[k]):
                        k += 1
                    if k < n:
                        dm = DECL_RE.match(lines[k])
                        if dm:
                            name = dm.group(1)
                            sig_lines = [lines[k]]
                            j = k + 1
                            while ":=" not in sig_lines[-1] and j < n and j < k + 14:
                                sig_lines.append(lines[j])
                                j += 1
                            sig = " ".join(l.strip() for l in sig_lines).split(":=", 1)[0].strip()
                            concepts = sorted(extract_concepts(sig))
                            if concepts:
                                cid += 1
                                conj_rows.append((cid, name, rel, sig[:450], json.dumps(concepts, ensure_ascii=False)))
                                for c in concepts:
                                    cc_rows.append((cid, c))
                            i = j
                            continue
                i += 1

        # 2. Index PaperLib theorems
        pl_dir = self.paperlib_root / "PaperLib"
        pl_files = list(pl_dir.rglob("*.lean")) if pl_dir.exists() else []
        pl_rows = []
        pc_rows = []
        pid = 0

        for f in pl_files:
            rel_path = f.relative_to(pl_dir)
            if len(rel_path.parts) < 2:
                continue
            domain = rel_path.parts[0]
            rel = str(rel_path)
            try:
                lines = f.read_text(encoding="utf-8", errors="ignore").splitlines()
            except Exception:
                continue

            n = len(lines)
            i = 0
            while i < n:
                dm = DECL_RE.match(lines[i])
                if not dm:
                    i += 1
                    continue

                # Check previous 2 lines for @[megatheorem]
                prev_ctx = " ".join(lines[max(0, i - 2) : i + 1])
                is_mega = 1 if ATTR_MEGA_RE.search(prev_ctx) else 0

                name = dm.group(1)
                sig_lines = [lines[i]]
                j = i + 1
                while ":=" not in sig_lines[-1] and j < n and j < i + 10:
                    sig_lines.append(lines[j])
                    j += 1
                full = " ".join(l.strip() for l in sig_lines)
                if ":=" not in full:
                    i = j
                    continue
                sig = full.split(":=", 1)[0].strip()
                concepts = sorted(extract_concepts(sig))
                if len(concepts) >= 2:
                    pid += 1
                    pl_rows.append((pid, name, domain, rel, is_mega, sig[:450], json.dumps(concepts, ensure_ascii=False)))
                    for c in concepts:
                        pc_rows.append((pid, c))
                i = j

        cur.executemany(
            "INSERT INTO open_conjectures (id, name, rel_file, signature, concepts_json) VALUES (?, ?, ?, ?, ?)",
            conj_rows,
        )
        cur.executemany(
            "INSERT INTO conjecture_concepts (conjecture_id, concept) VALUES (?, ?)",
            cc_rows,
        )
        cur.executemany(
            "INSERT INTO paper_theorems (id, name, domain, rel_file, is_megatheorem, signature, concepts_json) VALUES (?, ?, ?, ?, ?, ?, ?)",
            pl_rows,
        )
        cur.executemany(
            "INSERT INTO paper_concepts (paper_thm_id, concept) VALUES (?, ?)",
            pc_rows,
        )
        conn.commit()
        conn.close()

        return {
            "conjecture_files": len(fc_files),
            "open_conjectures_indexed": len(conj_rows),
            "paperlib_files": len(pl_files),
            "paperlib_theorems_indexed": len(pl_rows),
        }

    def match_conjectures(
        self,
        min_shared: int = 2,
        max_concept_df: int = 400,
        limit: int = 30,
        exclude_megatheorems: bool = True,
    ) -> list[FrontierConjectureMatch]:
        conn = sqlite3.connect(self.db_path)
        cur = conn.cursor()

        total_papers = cur.execute("SELECT COUNT(*) FROM paper_theorems").fetchone()[0]
        # Compute document frequency of concepts in PaperLib
        df_rows = cur.execute(
            "SELECT concept, COUNT(DISTINCT paper_thm_id) FROM paper_concepts GROUP BY concept"
        ).fetchall()
        concept_df = {c: cnt for c, cnt in df_rows}

        # Find concepts that appear in BOTH open conjectures and PaperLib, and are rare enough to be distinctive
        conj_concept_rows = cur.execute("SELECT conjecture_id, concept FROM conjecture_concepts").fetchall()
        conj_to_rare: dict[int, set[str]] = defaultdict(set)
        useful_concepts: set[str] = set()
        for cid, c in conj_concept_rows:
            df = concept_df.get(c, 0)
            if 1 <= df <= max_concept_df:
                conj_to_rare[cid].add(c)
                useful_concepts.add(c)

        if not useful_concepts:
            conn.close()
            return []

        # Fetch inverted index for only those rare overlapping concepts
        concept_to_papers: dict[str, list[int]] = defaultdict(list)
        useful_list = list(useful_concepts)
        for start in range(0, len(useful_list), 500):
            chunk = useful_list[start : start + 500]
            ph = ",".join("?" for _ in chunk)
            rows = cur.execute(
                f"SELECT concept, paper_thm_id FROM paper_concepts WHERE concept IN ({ph})",
                chunk,
            ).fetchall()
            for c, pid in rows:
                concept_to_papers[c].append(pid)

        # Score (conjecture_id, paper_thm_id) by sum of IDF weights of shared rare concepts
        pair_scores: list[tuple[float, int, int, list[str]]] = []
        for cid, rare_cs in conj_to_rare.items():
            if len(rare_cs) < min_shared:
                continue
            pid_hits: dict[int, list[str]] = defaultdict(list)
            for c in rare_cs:
                for pid in concept_to_papers.get(c, ()):
                    pid_hits[pid].append(c)
            for pid, shared in pid_hits.items():
                if len(shared) < min_shared:
                    continue
                idf_sum = sum(math.log((total_papers + 1) / (concept_df[c] + 1)) for c in shared)
                pair_scores.append((round(idf_sum, 2), cid, pid, sorted(shared)))

        pair_scores.sort(reverse=True)

        # Hydrate top diverse matches
        matches: list[FrontierConjectureMatch] = []
        seen_conj: Counter = Counter()
        seen_paper_file: Counter = Counter()

        for score, cid, pid, shared in pair_scores:
            if seen_conj[cid] >= 2:
                continue
            p_row = cur.execute(
                "SELECT name, domain, rel_file, is_megatheorem, signature FROM paper_theorems WHERE id = ?",
                (pid,),
            ).fetchone()
            if not p_row:
                continue
            p_name, p_dom, p_file, is_mega, p_sig = p_row
            if exclude_megatheorems and is_mega:
                continue
            if seen_paper_file[p_file] >= 2:
                continue

            c_row = cur.execute(
                "SELECT name, rel_file, signature FROM open_conjectures WHERE id = ?",
                (cid,),
            ).fetchone()
            if not c_row:
                continue
            c_name, c_file, c_sig = c_row

            matches.append(
                FrontierConjectureMatch(
                    score=score,
                    shared_concepts=shared,
                    conj_name=c_name,
                    conj_file=c_file,
                    conj_sig=c_sig,
                    paper_domain=p_dom,
                    paper_file=p_file,
                    paper_thm_name=p_name,
                    paper_sig=p_sig,
                    is_megatheorem=bool(is_mega),
                )
            )
            seen_conj[cid] += 1
            seen_paper_file[p_file] += 1
            if len(matches) >= limit:
                break

        conn.close()
        return matches

    @staticmethod
    def save_jsonl(items: list[FrontierConjectureMatch], out_path: Path) -> None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        with out_path.open("w", encoding="utf-8") as f:
            for it in items:
                f.write(json.dumps(asdict(it), ensure_ascii=False) + "\n")
