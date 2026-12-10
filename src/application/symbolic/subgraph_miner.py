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


PLUMBING_PREFIXES = {
    "Fin",
    "List",
    "Array",
    "Vector",
    "Prod",
    "Sum",
    "Option",
    "Subtype",
    "Sigma",
    "Equiv",
    "Function",
}


def is_valid_bridge_concept(tok: str) -> bool:
    """Filter out single-letter type variables, container/index plumbing, and ubiquitous symbols."""
    if not tok or tok in STOP_SYMBOLS or tok in EXTRA_STOP_SYMBOLS:
        return False
    if "." in tok:
        parts = tok.split(".")
        # Reject local variable method chains like `Z.Nonempty`, `A.Finite`, `M.card`
        if len(parts[0]) <= 2 or parts[0] in PLUMBING_PREFIXES:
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
        hops: int = 3,
        limit: int = 30,
        per_domain_triple_limit: int = 2,
        jitter: float = 0.0,
        seed: int | None = None,
        domain_filter: str | None = None,
        explored_file: Path | None = None,
        record_top: int = 0,
    ) -> list[SubgraphCandidate]:
        hops = max(2, min(6, int(hops)))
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
        for c in sorted(producers):
            producers[c].sort(key=lambda t: (-thm_meta[t][3], t))
            producers[c] = producers[c][:8]
        for c in sorted(consumers):
            consumers[c].sort(key=lambda t: (-thm_meta[t][3], t))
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
            tids: tuple[int, ...],
            eliminated: list[str],
            pattern_bonus: float,
        ) -> tuple[float, int, float, int, list[str]]:
            all_concepts: set[str] = set()
            total_lines = 0
            source_set: set[str] = set()
            for tid in tids:
                all_concepts |= prem_map[tid] | concl_map[tid]
                total_lines += thm_meta[tid][3]
                source_set.add(thm_meta[tid][5])
            external = all_concepts - set(eliminated)
            ext_cnt = len(external)
            core_hits = sum(1 for x in external if x in core_concepts) if core_concepts else 0
            core_ratio = round(core_hits / max(1, ext_cnt), 3) if ext_cnt > 0 else 0.0
            sources = sorted(source_set)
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
        seen_sets: set[tuple[int, ...]] = set()
        max_chain_cands = limit * 40

        # 1. General K-hop directed chains & cycles across K pairwise-distinct domains
        def dfs_chain(
            path_tids: list[int],
            path_doms: list[str],
            path_bridges: list[str],
        ) -> None:
            if len(candidates) >= max_chain_cands:
                return
            if len(path_tids) == hops:
                key = tuple(sorted(path_tids))
                if key in seen_sets:
                    return
                seen_sets.add(key)
                first_id, last_id = path_tids[0], path_tids[-1]
                shared_ends = sorted(
                    ((concl_map[first_id] | prem_map[first_id]) & (concl_map[last_id] | prem_map[last_id]) & valid_bridges)
                    - set(path_bridges)
                )
                if hops >= 3 and shared_ends:
                    pattern = "CONVERGENT_TRIANGLE" if hops == 3 else f"CONVERGENT_CYCLE_{hops}"
                    eliminated = [*path_bridges, shared_ends[0]]
                    bonus = 1.45
                else:
                    pattern = f"DIRECTED_{hops}CHAIN"
                    eliminated = list(path_bridges)
                    bonus = 1.0 + 0.1 * max(0, hops - 3)

                sc, ext_cnt, core_ratio, total_lines, sources = score_subgraph(
                    tuple(path_tids), eliminated, bonus
                )
                node_list = []
                for idx, tid in enumerate(path_tids):
                    if idx == 0:
                        rlabel = "N1 (producer)"
                    elif idx == len(path_tids) - 1:
                        rlabel = f"N{idx + 1} (consumer)"
                    else:
                        rlabel = f"N{idx + 1} (bridge)"
                    node_list.append(make_node(tid, rlabel))

                candidates.append(
                    SubgraphCandidate(
                        score=sc,
                        pattern=pattern,
                        domains=list(path_doms),
                        sources=sources,
                        eliminated_concepts=eliminated,
                        hole_hint="",
                        external_concept_count=ext_cnt,
                        core_ratio=core_ratio,
                        total_proof_lines=total_lines,
                        nodes=node_list,
                    )
                )
                return

            cur_tid = path_tids[-1]
            out_bridges = sorted(c for c in (concl_map[cur_tid] & valid_bridges) if c not in path_bridges)
            for c_next in out_bridges[:3]:
                for nxt_tid in consumers[c_next][:4]:
                    nxt_dom = thm_meta[nxt_tid][0]
                    if nxt_tid in path_tids or nxt_dom in path_doms:
                        continue
                    dfs_chain(
                        [*path_tids, nxt_tid],
                        [*path_doms, nxt_dom],
                        [*path_bridges, c_next],
                    )
                    if len(candidates) >= max_chain_cands:
                        return

        rng = random.Random(seed) if jitter > 0.0 else None
        if rng is not None:
            bridge_order = sorted(
                sorted(valid_bridges),
                key=lambda x: (-(idf(x) * rng.uniform(0.25, 1.75)), x),
            )
        else:
            bridge_order = sorted(valid_bridges, key=lambda x: (-idf(x), x))

        for c1 in bridge_order:
            if len(candidates) >= max_chain_cands:
                break
            for a_id in producers[c1][:4]:
                d1 = thm_meta[a_id][0]
                for b_id in consumers[c1][:4]:
                    d2 = thm_meta[b_id][0]
                    if b_id == a_id or d2 == d1:
                        continue
                    dfs_chain([a_id, b_id], [d1, d2], [c1])
                    if len(candidates) >= max_chain_cands:
                        break
                if len(candidates) >= max_chain_cands:
                    break

        # 2. ONE_HOLE_BRIDGE: A produces c1, C consumes c2 (same namespace family as c1, no direct c1->c2 theorem),
        #    then extends up to `hops` distinct domains.
        direct_pairs: set[tuple[str, str]] = set()
        for tid in thm_meta:
            for p in prem_map[tid] & valid_bridges:
                for q in concl_map[tid] & valid_bridges:
                    if p != q:
                        direct_pairs.add((p, q))

        by_namespace: dict[str, list[str]] = defaultdict(list)
        for c in sorted(valid_bridges):
            if "." in c:
                by_namespace[c.split(".")[0]].append(c)

        hole_count = 0
        ns_order = sorted(by_namespace)
        if rng is not None:
            rng.shuffle(ns_order)
        for ns in ns_order:
            cs = by_namespace[ns]
            if len(cs) < 2 or len(cs) > 40:
                continue
            cs_sorted = sorted(cs, key=lambda x: (-idf(x), x))[:10]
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
                        d2 = thm_meta[c_id][0]
                        if d2 == d1 or c_id == a_id:
                            continue
                        # Greedily extend from c_id to reach `hops` distinct domains
                        h_tids = [a_id, c_id]
                        h_doms = [d1, d2]
                        h_elim = [c1, c2]
                        cur = c_id
                        while len(h_tids) < hops:
                            ext_cs = sorted(x for x in (concl_map[cur] & valid_bridges) if x not in h_elim)
                            nxt = None
                            nxt_c = None
                            for xc in ext_cs:
                                cands_b = [b for b in consumers[xc] if b not in h_tids and thm_meta[b][0] not in h_doms]
                                if cands_b:
                                    nxt = cands_b[0]
                                    nxt_c = xc
                                    break
                            if nxt is None or nxt_c is None:
                                break
                            h_tids.append(nxt)
                            h_doms.append(thm_meta[nxt][0])
                            h_elim.append(nxt_c)
                            cur = nxt
                        if len(h_tids) < hops:
                            continue
                        key = tuple(sorted(h_tids))
                        if key in seen_sets:
                            continue
                        seen_sets.add(key)

                        sc, ext_cnt, core_ratio, total_lines, sources = score_subgraph(
                            tuple(h_tids), h_elim, 1.25
                        )
                        node_list = [
                            make_node(h_tids[0], "N1 (produces left of hole)"),
                            make_node(h_tids[1], "N2 (consumes right of hole)"),
                            *[make_node(t, f"N{k + 3} (domain extension)") for k, t in enumerate(h_tids[2:])],
                        ]
                        candidates.append(
                            SubgraphCandidate(
                                score=sc,
                                pattern="ONE_HOLE_BRIDGE",
                                domains=h_doms,
                                sources=sources,
                                eliminated_concepts=h_elim,
                                hole_hint=f"Missing bridge in `{ns}`: `{c1}` ==> `{c2}`",
                                external_concept_count=ext_cnt,
                                core_ratio=core_ratio,
                                total_proof_lines=total_lines,
                                nodes=node_list,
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

        explored_counts: Counter[str] = Counter()
        if explored_file and explored_file.exists():
            for line in explored_file.read_text(encoding="utf-8").splitlines():
                tok = line.strip()
                if tok:
                    explored_counts[tok] += 1

        def effective_score(cand: SubgraphCandidate) -> float:
            seen_n = explored_counts.get(self.fingerprint(cand), 0)
            decay = 0.45**seen_n if seen_n > 0 else 1.0
            noise = rng.uniform(1.0 - min(0.95, max(0.0, jitter)), 1.0 + min(0.95, max(0.0, jitter))) if rng is not None else 1.0
            return cand.score * decay * noise

        scored = [(effective_score(c), c) for c in candidates]
        scored.sort(key=lambda x: -x[0])
        candidates = [c for _, c in scored]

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
