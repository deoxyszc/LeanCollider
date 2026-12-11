from __future__ import annotations

import json
import math
import sqlite3
from collections import Counter
from dataclasses import asdict, dataclass
from pathlib import Path

from src.application.symbolic.frontier_miner import extract_concepts
from src.application.symbolic.main_theorem_miner import DECL_RE, PRIVATE_RE
from src.application.symbolic.subgraph_miner import is_valid_bridge_concept, split_signature_directed


@dataclass
class RelatedHit:
    direction: str  # UPSTREAM | DOWNSTREAM | SHARED_NEIGHBOR | OPEN_CONJECTURE
    score: float
    shared_concepts: list[str]
    source: str
    domain: str
    file: str
    name: str
    proof_lines: int
    signature: str


def extract_target_profile(target_file: Path) -> dict[str, object]:
    """Extract public theorem signatures and directed (premise, conclusion) concepts from a .lean file."""
    if not target_file.exists():
        raise FileNotFoundError(f"Target Lean file not found: {target_file}")

    text = target_file.read_text(encoding="utf-8", errors="ignore")
    lines = text.splitlines()
    n_lines = len(lines)

    prem_all: set[str] = set()
    concl_all: set[str] = set()
    all_concepts: set[str] = set()
    decls: list[dict[str, str]] = []

    i = 0
    while i < n_lines:
        raw = lines[i]
        stripped = raw.strip()
        m = DECL_RE.match(stripped)
        if not m or PRIVATE_RE.match(raw):
            i += 1
            continue
        name = m.group(1)
        sig_parts = [stripped]
        j = i + 1
        while j < min(n_lines, i + 25) and ":=" not in sig_parts[-1]:
            sig_parts.append(lines[j].strip())
            j += 1
        full_sig = " ".join(sig_parts)
        if ":=" in full_sig:
            full_sig = full_sig.split(":=", 1)[0].strip()

        p_set, c_set = split_signature_directed(full_sig)
        raw_c = {c for c in extract_concepts(full_sig) if is_valid_bridge_concept(c)}
        prem_all |= p_set
        concl_all |= c_set
        all_concepts |= p_set | c_set | raw_c
        decls.append({"name": name, "signature": full_sig[:300]})
        i = j

    return {
        "target_file": str(target_file),
        "decl_count": len(decls),
        "decls": decls[:12],
        "premise_concepts": sorted(prem_all),
        "conclusion_concepts": sorted(concl_all),
        "all_concepts": sorted(all_concepts),
    }


class StrengthenMiner:
    """
    0-token targeted neighborhood miner around an existing Lean 4 theorem file.
    Searches `main_theorems.db` (and optionally `frontier_index.db`) for upstream
    generalizers, downstream extensions, rare-concept neighbors, and related open conjectures.
    """

    def __init__(self, main_db: Path, frontier_db: Path | None = None) -> None:
        self.main_db = main_db
        self.frontier_db = frontier_db

    def search(
        self,
        target_file: Path,
        min_proof_lines: int = 12,
        max_df: int = 120,
        per_direction: int = 6,
        per_concept_cap: int = 3,
    ) -> dict[str, object]:
        profile = extract_target_profile(target_file)
        t_prem = set(profile["premise_concepts"])
        t_concl = set(profile["conclusion_concepts"])
        t_all = set(profile["all_concepts"])
        target_fname = target_file.name

        if not t_all:
            return {"profile": profile, "hits": []}

        conn = sqlite3.connect(self.main_db)
        cols = {r[1] for r in conn.execute("PRAGMA table_info(main_theorems)")}
        has_source = "source" in cols

        # Estimate concept document frequency from main_concepts table
        placeholders = ",".join("?" for _ in t_all)
        df_rows = conn.execute(
            f"SELECT concept, COUNT(*) FROM main_concepts WHERE concept IN ({placeholders}) GROUP BY concept",
            list(t_all),
        ).fetchall()
        df_map = {c: cnt for c, cnt in df_rows}
        total_thms = max(1, conn.execute("SELECT COUNT(*) FROM main_theorems").fetchone()[0])

        # Also include short/namespace family matches for rare concepts
        active_concepts = [c for c in t_all if 1 <= df_map.get(c, 0) <= max_df]
        if not active_concepts:
            active_concepts = sorted(t_all, key=lambda c: df_map.get(c, 10**9))[:12]

        ph2 = ",".join("?" for _ in active_concepts)
        if has_source:
            sql = f"""
                SELECT DISTINCT mt.id, mt.name, mt.domain, mt.rel_file, mt.proof_lines, mt.signature, COALESCE(mt.source, 'paperlib')
                FROM main_theorems mt
                JOIN main_concepts mc ON mc.thm_id = mt.id
                WHERE mc.concept IN ({ph2}) AND mt.proof_lines >= ?
            """
        else:
            sql = f"""
                SELECT DISTINCT mt.id, mt.name, mt.domain, mt.rel_file, mt.proof_lines, mt.signature, 'paperlib'
                FROM main_theorems mt
                JOIN main_concepts mc ON mc.thm_id = mt.id
                WHERE mc.concept IN ({ph2}) AND mt.proof_lines >= ?
            """
        rows = conn.execute(sql, [*active_concepts, min_proof_lines]).fetchall()
        conn.close()

        def idf(c: str) -> float:
            return math.log(total_thms / (1.0 + df_map.get(c, 1)))

        buckets: dict[str, list[RelatedHit]] = {
            "UPSTREAM": [],
            "DOWNSTREAM": [],
            "SHARED_NEIGHBOR": [],
            "OPEN_CONJECTURE": [],
        }

        for _tid, name, dom, rfile, plines, sig, src in rows:
            if target_fname in rfile:
                continue
            p_set, c_set = split_signature_directed(sig)
            all_set = p_set | c_set | {c for c in extract_concepts(sig) if is_valid_bridge_concept(c)}

            up_shared = sorted((c_set & t_prem) & set(active_concepts))
            down_shared = sorted((p_set & t_concl) & set(active_concepts))
            any_shared = sorted((all_set & set(active_concepts)))

            if up_shared:
                sc = round(sum(idf(c) for c in up_shared) * math.log1p(plines), 3)
                buckets["UPSTREAM"].append(
                    RelatedHit("UPSTREAM", sc, up_shared, src, dom, rfile, name, plines, sig[:240])
                )
            if down_shared:
                sc = round(sum(idf(c) for c in down_shared) * math.log1p(plines), 3)
                buckets["DOWNSTREAM"].append(
                    RelatedHit("DOWNSTREAM", sc, down_shared, src, dom, rfile, name, plines, sig[:240])
                )
            if len(any_shared) >= 2 or (any_shared and not up_shared and not down_shared):
                sc = round(sum(idf(c) for c in any_shared) * math.log1p(plines), 3)
                buckets["SHARED_NEIGHBOR"].append(
                    RelatedHit("SHARED_NEIGHBOR", sc, any_shared, src, dom, rfile, name, plines, sig[:240])
                )

        # Optional: search FormalConjectures in frontier_index.db for related open conjectures
        if self.frontier_db and self.frontier_db.exists() and active_concepts:
            fcon = sqlite3.connect(self.frontier_db)
            tables = {r[0] for r in fcon.execute("SELECT name FROM sqlite_master WHERE type='table'")}
            if "open_conjectures" in tables and "conjecture_concepts" in tables:
                f_rows = fcon.execute(
                    f"""
                    SELECT DISTINCT oc.id, oc.name, oc.rel_file, oc.signature, oc.concepts_json
                    FROM open_conjectures oc
                    JOIN conjecture_concepts cc ON cc.conjecture_id = oc.id
                    WHERE cc.concept IN ({ph2})
                    """,
                    active_concepts,
                ).fetchall()
                for _cid, cname, cfile, csig, cjson in f_rows:
                    cset = set(json.loads(cjson))
                    shared = sorted(cset & set(active_concepts))
                    if shared:
                        sc = round(sum(idf(c) for c in shared) * 2.0, 3)
                        buckets["OPEN_CONJECTURE"].append(
                            RelatedHit("OPEN_CONJECTURE", sc, shared, "formal-conjectures", "OpenConjecture", cfile, cname, 0, csig[:240])
                        )
            fcon.close()

        selected: list[dict[str, object]] = []
        for direction in ("UPSTREAM", "DOWNSTREAM", "SHARED_NEIGHBOR", "OPEN_CONJECTURE"):
            items = sorted(buckets[direction], key=lambda h: (-h.score, h.name))
            seen_files: Counter[str] = Counter()
            seen_primary_concept: Counter[str] = Counter()
            picked = 0
            for item in items:
                if seen_files[item.file] >= 2:
                    continue
                primary = item.shared_concepts[0] if len(item.shared_concepts) == 1 else ""
                if primary and per_concept_cap > 0 and seen_primary_concept[primary] >= per_concept_cap:
                    continue
                seen_files[item.file] += 1
                if primary:
                    seen_primary_concept[primary] += 1
                selected.append(asdict(item))
                picked += 1
                if picked >= per_direction:
                    break

        return {
            "profile": profile,
            "active_concepts": active_concepts[:25],
            "hits": selected,
        }
