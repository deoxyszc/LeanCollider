from __future__ import annotations

import hashlib
import json
import math
import random
import re
import sqlite3
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
from pathlib import Path

from src.application.symbolic.frontier_miner import STOP_SYMBOLS, extract_concepts
from src.application.symbolic.indexer import find_top_level_colon, split_top_level_arrows

# Additional generic/plumbing symbols that cause false cross-domain links in PaperLib
EXTRA_STOP_SYMBOLS = {
    "Matrix.replicateRow",
    "Matrix.replicateCol",
    "Matrix.transpose",
    "Matrix.diagonal",
    "Matrix.updateRow",
    "Matrix.updateCol",
    "IsExistential",
    "IsUniversal",
    "BoundedFormula",
    "Relations",
    "Subsingleton",
    "Unique",
    "Nontrivial",
    "DecidableRel",
    "Classical",
    "Module.Finite",
    "Set.Subset",
    "Set.Nonempty",
    "Finset.Nonempty",
    "Finset.sum",
    "Finset.prod",
    "Finset.image",
    "Finset.biUnion",
    "Finset.powerset",
    "Filter.EventuallyEq",
    "Filter.Frequently",
    "Filter.atBot",
    "Filter.principal",
    "MeasureTheory.Measure",
    "MeasureTheory.ae",
    "MeasureTheory.volume",
    "ProbabilityTheory.Measure",
    "LinearMap.ker",
    "LinearMap.range",
    "Polynomial.eval",
    "MvPolynomial.eval",
    "Complex.re",
    "Complex.im",
    "Complex.normSq",
    "Real.rpow",
    "ENNReal.ofReal",
    "NNReal.coe",
    "Nat.cast",
    "Int.cast",
    "Rat.cast",
}

TOP_IFF_RE = re.compile(r"\s*↔\s*")


def is_valid_bridge_concept(tok: str) -> bool:
    """Filter out single-letter type variables, local chains, and ubiquitous plumbing."""
    if not tok or tok in STOP_SYMBOLS or tok in EXTRA_STOP_SYMBOLS:
        return False
    if "." in tok:
        parts = tok.split(".")
        # Reject local variable method chains like `Z.Nonempty`, `A.Finite`, `M.card`
        if len(parts[0]) <= 2:
            return False
        if parts[-1] in {"Nonempty", "Finite", "Infinite", "Injective", "Surjective", "Bijective"}:
            return False
        return len(tok) >= 6
    return len(tok) >= 5 and tok[0].isupper()


def split_top_level_iff(expr: str) -> tuple[str, str] | None:
    """Split `A ↔ B` at top-level `↔` outside brackets/parens."""
    depth = 0
    for idx, ch in enumerate(expr):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth = max(0, depth - 1)
        elif ch == "↔" and depth == 0:
            return expr[:idx].strip(), expr[idx + 1 :].strip()
    return None


def split_signature_directed(sig: str) -> tuple[set[str], set[str]]:
    """
    Split a Lean theorem signature into directed `(premise_concepts, conclusion_concepts)`.

    - Everything before the final top-level arrow (`binders` + arrow hypotheses) feeds `premise_concepts`.
    - The final clause after the last top-level arrow feeds `conclusion_concepts`.
    - For top-level `A ↔ B`, both sides can act as premise or conclusion.
    """
    colon_idx = find_top_level_colon(sig)
    if colon_idx != -1:
        binders = sig[:colon_idx]
        body = sig[colon_idx + 1 :].strip()
    else:
        binders = ""
        body = sig.strip()

    arrows = split_top_level_arrows(body)
    if len(arrows) >= 2:
        prem_text = binders + " " + " ".join(arrows[:-1])
        concl_text = arrows[-1]
    else:
        prem_text = binders
        concl_text = body

    prem_concepts = {c for c in extract_concepts(prem_text) if is_valid_bridge_concept(c)}
    concl_concepts = {c for c in extract_concepts(concl_text) if is_valid_bridge_concept(c)}

    iff_parts = split_top_level_iff(concl_text)
    if iff_parts is not None:
        lhs_c = {c for c in extract_concepts(iff_parts[0]) if is_valid_bridge_concept(c)}
        rhs_c = {c for c in extract_concepts(iff_parts[1]) if is_valid_bridge_concept(c)}
        prem_concepts |= lhs_c | rhs_c
        concl_concepts |= lhs_c | rhs_c

    return prem_concepts, concl_concepts


@dataclass
class SubgraphCandidate:
    score: float
    pattern: str  # DIRECTED_3CHAIN | CONVERGENT_TRIANGLE | ONE_HOLE_BRIDGE
    domains: list[str]
    sources: list[str]
    eliminated_concepts: list[str]
    hole_hint: str
    external_concept_count: int
    core_ratio: float
    total_proof_lines: int
    nodes: list[dict[str, object]]


class SubgraphMiner:
    """
    Domain-agnostic K=3 cross-domain directed subgraph + 1-hole gap miner.

    Operates directly on `data/main_theorems.db` (zero re-compilation, zero tokens):
      1. Splits each substantive main theorem signature into directed (premises -> conclusion) concepts.
      2. Filters out single-letter variables and generic plumbing.
      3. Mines 3-domain directed chains, convergent triangles, and 1-hole missing-link bridges.
      4. Ranks candidates by compression ratio: proof depth * bridge rarity / external interface size.
    """

    def __init__(self, db_path: Path) -> None:
        self.db_path = db_path

    def mine(
        self,
        min_proof_lines: int = 12,
        max_df: int = 50,
        min_df: int = 2,
        limit: int = 30,
        per_domain_triple_limit: int = 2,
        jitter: float = 0.0,
        seed: int | None = None,
        domain_filter: str | None = None,
        explored_file: Path | None = None,
        record_top: int = 0,
    ) -> list[SubgraphCandidate]:
        conn = sqlite3.connect(self.db_path)
        cols = {r[1] for r in conn.execute("PRAGMA table_info(main_theorems)")}
        has_source = "source" in cols
        if has_source:
            rows = conn.execute(
                """
                SELECT id, name, domain, rel_file, proof_lines, signature, COALESCE(source, 'paperlib')
                FROM main_theorems
                WHERE proof_lines >= ?
                ORDER BY proof_lines DESC
                """,
                (min_proof_lines,),
            ).fetchall()
        else:
            rows = [
                (*r, "paperlib")
                for r in conn.execute(
                    """
                    SELECT id, name, domain, rel_file, proof_lines, signature
                    FROM main_theorems
                    WHERE proof_lines >= ?
                    ORDER BY proof_lines DESC
                    """,
                    (min_proof_lines,),
                ).fetchall()
            ]

        core_concepts: set[str] = set()
        tables = {r[0] for r in conn.execute("SELECT name FROM sqlite_master WHERE type='table'")}
        if "core_concepts" in tables:
            core_concepts = {r[0] for r in conn.execute("SELECT concept FROM core_concepts")}
        conn.close()

        thm_meta: dict[int, tuple[str, str, str, int, str, str]] = {}
        prem_map: dict[int, set[str]] = {}
        concl_map: dict[int, set[str]] = {}
        df_prem: Counter[str] = Counter()
        df_concl: Counter[str] = Counter()

        for tid, name, dom, rfile, plines, sig, src in rows:
            p_set, c_set = split_signature_directed(sig)
            if not p_set and not c_set:
                continue
            thm_meta[tid] = (dom, name, rfile, plines, sig, src)
            prem_map[tid] = p_set
            concl_map[tid] = c_set
            for c in p_set:
                df_prem[c] += 1
            for c in c_set:
                df_concl[c] += 1

        total_thms = max(1, len(thm_meta))
        valid_bridges = {
            c
            for c in (set(df_prem) & set(df_concl))
            if min_df <= df_prem[c] <= max_df and min_df <= df_concl[c] <= max_df
        }

        producers: dict[str, list[int]] = defaultdict(list)
        consumers: dict[str, list[int]] = defaultdict(list)
        for tid in thm_meta:
            for c in concl_map[tid] & valid_bridges:
                producers[c].append(tid)
            for c in prem_map[tid] & valid_bridges:
                consumers[c].append(tid)

        # Keep top substantive theorems per bridge to bound fan-out
        for c in list(producers):
            producers[c].sort(key=lambda t: -thm_meta[t][3])
            producers[c] = producers[c][:8]
        for c in list(consumers):
            consumers[c].sort(key=lambda t: -thm_meta[t][3])
            consumers[c] = consumers[c][:8]

        def idf(c: str) -> float:
            return math.log(total_thms / (1.0 + df_prem[c] + df_concl[c]))

        def make_node(tid: int, role: str) -> dict[str, object]:
            dom, name, rfile, plines, sig, src = thm_meta[tid]
            return {
                "role": role,
                "source": src,
                "domain": dom,
                "file": rfile,
                "name": name,
                "proof_lines": plines,
                "signature": sig[:240],
            }

        def score_subgraph(
            tids: tuple[int, int, int],
            eliminated: list[str],
            pattern_bonus: float,
        ) -> tuple[float, int, float, int, list[str]]:
            a, b, c = tids
            all_concepts = (
                prem_map[a] | concl_map[a] | prem_map[b] | concl_map[b] | prem_map[c] | concl_map[c]
            )
            external = all_concepts - set(eliminated)
            ext_cnt = len(external)
            core_hits = sum(1 for x in external if x in core_concepts) if core_concepts else 0
            core_ratio = round(core_hits / max(1, ext_cnt), 3) if ext_cnt > 0 else 0.0
            total_lines = thm_meta[a][3] + thm_meta[b][3] + thm_meta[c][3]
            sources = sorted({thm_meta[a][5], thm_meta[b][5], thm_meta[c][5]})
            cross_repo_bonus = 1.25 if len(sources) >= 2 else 1.0
            core_bonus = 1.0 + 0.4 * core_ratio
            rarity = sum(idf(x) for x in eliminated) / max(1, len(eliminated))
            # Compression score: deep proofs * rare eliminated bridges * mainstream external concepts * cross-repo bonus
            score = round(
                (math.log1p(total_lines) * rarity * pattern_bonus * core_bonus * cross_repo_bonus)
                / (1.0 + 0.35 * ext_cnt),
                3,
            )
            return score, ext_cnt, core_ratio, total_lines, sources

        candidates: list[SubgraphCandidate] = []
        seen_triples: set[tuple[int, int, int]] = set()

        # 1. DIRECTED_3CHAIN & CONVERGENT_TRIANGLE: A --(c1)--> B --(c2)--> C across 3 distinct domains
        for c1 in sorted(valid_bridges, key=lambda x: -idf(x)):
            for b_id in consumers[c1]:
                d2 = thm_meta[b_id][0]
                out_b = [c2 for c2 in (concl_map[b_id] & valid_bridges) if c2 != c1]
                if not out_b:
                    continue
                a_cands = [a for a in producers[c1] if thm_meta[a][0] != d2][:4]
                if not a_cands:
                    continue
                for c2 in out_b[:3]:
                    c_cands = [c for c in consumers[c2] if thm_meta[c][0] != d2][:4]
                    for a_id in a_cands:
                        d1 = thm_meta[a_id][0]
                        for c_id in c_cands:
                            d3 = thm_meta[c_id][0]
                            if d3 == d1 or a_id == c_id:
                                continue
                            key = tuple(sorted((a_id, b_id, c_id)))
                            if key in seen_triples:
                                continue
                            seen_triples.add(key)

                            shared_ac = sorted(
                                ((concl_map[a_id] | prem_map[a_id]) & (concl_map[c_id] | prem_map[c_id]) & valid_bridges)
                                - {c1, c2}
                            )
                            if shared_ac:
                                pattern = "CONVERGENT_TRIANGLE"
                                eliminated = [c1, c2, shared_ac[0]]
                                bonus = 1.45
                            else:
                                pattern = "DIRECTED_3CHAIN"
                                eliminated = [c1, c2]
                                bonus = 1.0

                            sc, ext_cnt, core_ratio, total_lines, sources = score_subgraph(
                                (a_id, b_id, c_id), eliminated, bonus
                            )
                            candidates.append(
                                SubgraphCandidate(
                                    score=sc,
                                    pattern=pattern,
                                    domains=[d1, d2, d3],
                                    sources=sources,
                                    eliminated_concepts=eliminated,
                                    hole_hint="",
                                    external_concept_count=ext_cnt,
                                    core_ratio=core_ratio,
                                    total_proof_lines=total_lines,
                                    nodes=[
                                        make_node(a_id, "A (producer)"),
                                        make_node(b_id, "B (bridge)"),
                                        make_node(c_id, "C (consumer)"),
                                    ],
                                )
                            )
                            if len(candidates) >= limit * 40:
                                break
                        if len(candidates) >= limit * 40:
                            break
                    if len(candidates) >= limit * 40:
                        break
                if len(candidates) >= limit * 40:
                    break
            if len(candidates) >= limit * 40:
                break

        # 2. ONE_HOLE_BRIDGE: A produces c1, C consumes c2 (same namespace family as c1, no direct c1->c2 theorem),
        #    while B bridges another concept of C from a 3rd domain.
        direct_pairs: set[tuple[str, str]] = set()
        for tid in thm_meta:
            for p in prem_map[tid] & valid_bridges:
                for q in concl_map[tid] & valid_bridges:
                    if p != q:
                        direct_pairs.add((p, q))

        by_namespace: dict[str, list[str]] = defaultdict(list)
        for c in valid_bridges:
            if "." in c:
                by_namespace[c.split(".")[0]].append(c)

        hole_count = 0
        for ns, cs in by_namespace.items():
            if len(cs) < 2 or len(cs) > 40:
                continue
            cs_sorted = sorted(cs, key=lambda x: -idf(x))[:10]
            for i in range(len(cs_sorted)):
                c1 = cs_sorted[i]
                if not producers[c1]:
                    continue
                for j in range(len(cs_sorted)):
                    if i == j:
                        continue
                    c2 = cs_sorted[j]
                    if (c1, c2) in direct_pairs or not consumers[c2]:
                        continue
                    a_id = producers[c1][0]
                    d1 = thm_meta[a_id][0]
                    for c_id in consumers[c2][:3]:
                        d3 = thm_meta[c_id][0]
                        if d3 == d1:
                            continue
                        # Find a 3rd-domain theorem B sharing a rare concept with C (or A)
                        c_other = [x for x in (concl_map[c_id] & valid_bridges) if x not in (c1, c2)]
                        if not c_other:
                            continue
                        c3 = c_other[0]
                        b_cands = [b for b in consumers[c3] if thm_meta[b][0] not in (d1, d3)]
                        if not b_cands:
                            continue
                        b_id = b_cands[0]
                        d2 = thm_meta[b_id][0]
                        key = tuple(sorted((a_id, b_id, c_id)))
                        if key in seen_triples:
                            continue
                        seen_triples.add(key)

                        eliminated = [c1, c2, c3]
                        sc, ext_cnt, core_ratio, total_lines, sources = score_subgraph(
                            (a_id, b_id, c_id), eliminated, 1.25
                        )
                        candidates.append(
                            SubgraphCandidate(
                                score=sc,
                                pattern="ONE_HOLE_BRIDGE",
                                domains=[d1, d3, d2],
                                sources=sources,
                                eliminated_concepts=eliminated,
                                hole_hint=f"Missing bridge in `{ns}`: `{c1}` ==> `{c2}`",
                                external_concept_count=ext_cnt,
                                core_ratio=core_ratio,
                                total_proof_lines=total_lines,
                                nodes=[
                                    make_node(a_id, "A (produces left of hole)"),
                                    make_node(c_id, "C (consumes right of hole)"),
                                    make_node(b_id, "B (3rd-domain extension)"),
                                ],
                            )
                        )
                        hole_count += 1
                        if hole_count >= limit * 10:
                            break
                    if hole_count >= limit * 10:
                        break
                if hole_count >= limit * 10:
                    break
            if hole_count >= limit * 10:
                break

        if domain_filter:
            target_dom = domain_filter.lower()
            candidates = [c for c in candidates if any(d.lower() == target_dom for d in c.domains)]

        explored_keys: set[str] = set()
        if explored_file and explored_file.exists():
            explored_keys = {
                line.strip()
                for line in explored_file.read_text(encoding="utf-8").splitlines()
                if line.strip()
            }

        if explored_keys:
            unexplored = [c for c in candidates if self.fingerprint(c) not in explored_keys]
            if unexplored:
                candidates = unexplored

        if jitter > 0.0:
            rng = random.Random(seed)
            j = min(0.95, max(0.0, jitter))
            scored = [(c.score * rng.uniform(1.0 - j, 1.0 + j), c) for c in candidates]
            scored.sort(key=lambda x: -x[0])
            candidates = [c for _, c in scored]
        else:
            candidates.sort(key=lambda x: -x.score)

        # Diversify across domain triples and balance pattern types
        selected: list[SubgraphCandidate] = []
        triple_counts: Counter[tuple[str, ...]] = Counter()
        pattern_counts: Counter[str] = Counter()
        per_pattern_cap = max(3, (limit + 2) // 2)
        for cand in candidates:
            key = tuple(sorted(cand.domains))
            if triple_counts[key] >= per_domain_triple_limit:
                continue
            if pattern_counts[cand.pattern] >= per_pattern_cap:
                continue
            triple_counts[key] += 1
            pattern_counts[cand.pattern] += 1
            selected.append(cand)
            if len(selected) >= limit:
                break

        if explored_file and record_top > 0 and selected:
            explored_file.parent.mkdir(parents=True, exist_ok=True)
            with explored_file.open("a", encoding="utf-8") as f:
                for cand in selected[:record_top]:
                    f.write(self.fingerprint(cand) + "\n")

        return selected

    @staticmethod
    def fingerprint(cand: SubgraphCandidate) -> str:
        names = sorted(str(n.get("name", "")) for n in cand.nodes)
        raw = f"{cand.pattern}|{'|'.join(names)}"
        return hashlib.sha256(raw.encode("utf-8")).hexdigest()[:16]

    @staticmethod
    def save_jsonl(items: list[SubgraphCandidate], out_path: Path) -> None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        with out_path.open("w", encoding="utf-8") as f:
            for item in items:
                f.write(json.dumps(asdict(item), ensure_ascii=False) + "\n")
