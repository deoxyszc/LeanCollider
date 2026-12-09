from __future__ import annotations

import json
import sqlite3
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
from pathlib import Path

# Predicates that are too generic/noisy to be interesting bridge concepts
NOISY_BRIDGE_HEADS = {
    "Eq", "Ne", "LE", "LT", "And", "Or", "Not", "Iff", "True", "False",
    "Exists", "Function", "Set.Subset", "Set.Mem", "Finset.Subset",
    "Submodule", "Subgroup", "Subring", "Ideal", "LinearMap", "RingHom",
    "MonoidHom", "AddMonoidHom", "CategoryTheory.Functor",
}


@dataclass
class CutCandidate:
    score: float
    bridge_head: str
    domain_a: str
    domain_b: str
    direct_domain_links: int
    # Producer T1: P1 -> M
    t1_name: str
    t1_module: str
    t1_premises: list[str]
    t1_conclusion: str
    # Consumer T2: M & P2 -> C
    t2_name: str
    t2_module: str
    t2_other_premises: list[str]
    t2_matched_premise: str
    t2_conclusion: str
    # Synthesized cut: P1 & P2 -> C (eliminating M!)
    cut_premises: list[str]
    cut_conclusion: str
    compression_ratio: float


class CutSynthesizer:
    """
    2-hop Cross-Domain Cut (Intermediate-Term Elimination) Synthesizer.

    Given:
      T1 in Domain A:  P1 -> M(...)
      T2 in Domain B:  M(...) & P2 -> C
    Eliminates intermediate concept M to propose cross-domain conjecture:
      P1 & P2 -> C
    """

    def __init__(self, db_path: Path) -> None:
        self.db_path = db_path

    def _load_domain_link_counts(self, conn: sqlite3.Connection) -> dict[tuple[str, str], int]:
        cur = conn.cursor()
        rows = cur.execute(
            """
            SELECT src_domain, dst_domain, COUNT(DISTINCT src_module)
            FROM module_imports
            WHERE src_domain != dst_domain
            GROUP BY src_domain, dst_domain
            """
        ).fetchall()
        links: dict[tuple[str, str], int] = defaultdict(int)
        for a, b, cnt in rows:
            pair = (a, b) if a < b else (b, a)
            links[pair] += cnt
        return links

    def find_bridge_concepts(self, min_domains: int = 3) -> list[dict]:
        """List mathematical predicates M that are produced and consumed across distant domains."""
        conn = sqlite3.connect(self.db_path)
        cur = conn.cursor()

        prod = cur.execute(
            """
            SELECT concl_head, domain, COUNT(*)
            FROM theorems
            WHERE is_plumbing = 0 AND concl_head IS NOT NULL
            GROUP BY concl_head, domain
            """
        ).fetchall()

        cons = cur.execute(
            """
            SELECT tp.prem_head, t.domain, COUNT(*)
            FROM theorem_premises tp
            JOIN theorems t ON t.id = tp.theorem_id
            WHERE t.is_plumbing = 0 AND tp.prem_head IS NOT NULL
            GROUP BY tp.prem_head, t.domain
            """
        ).fetchall()
        conn.close()

        prod_doms: dict[str, Counter] = defaultdict(Counter)
        for head, dom, cnt in prod:
            if len(head) >= 3 and head not in NOISY_BRIDGE_HEADS:
                prod_doms[head][dom] = cnt

        cons_doms: dict[str, Counter] = defaultdict(Counter)
        for head, dom, cnt in cons:
            if len(head) >= 3 and head not in NOISY_BRIDGE_HEADS:
                cons_doms[head][dom] = cnt

        bridges = []
        for head in set(prod_doms.keys()) & set(cons_doms.keys()):
            p_set = set(prod_doms[head].keys())
            c_set = set(cons_doms[head].keys())
            all_doms = p_set | c_set
            # Must have cross-domain pairs (A != B)
            if len(all_doms) >= min_domains and any(a != b for a in p_set for b in c_set):
                bridges.append(
                    {
                        "bridge": head,
                        "prod_domains": sorted(p_set),
                        "cons_domains": sorted(c_set),
                        "prod_count": sum(prod_doms[head].values()),
                        "cons_count": sum(cons_doms[head].values()),
                    }
                )

        bridges.sort(
            key=lambda x: (len(set(x["prod_domains"]) | set(x["cons_domains"])), x["prod_count"] + x["cons_count"]),
            reverse=True,
        )
        return bridges

    def synthesize(
        self,
        max_direct_links: int = 3,
        max_candidates: int = 40,
        per_bridge_limit: int = 4,
        target_bridges: list[str] | None = None,
    ) -> list[CutCandidate]:
        conn = sqlite3.connect(self.db_path)
        domain_links = self._load_domain_link_counts(conn)
        cur = conn.cursor()

        if target_bridges:
            bridge_names = target_bridges
        else:
            bridge_names = [b["bridge"] for b in self.find_bridge_concepts(min_domains=3)[:50]]

        candidates: list[CutCandidate] = []

        for head in bridge_names:
            # Fetch clean producers T1: P1 -> head(...)
            producers = cur.execute(
                """
                SELECT id, full_name, domain, module, premises_json, conclusion, concl_len, num_typeclasses
                FROM theorems
                WHERE is_plumbing = 0
                  AND concl_head = ?
                  AND num_premises BETWEEN 1 AND 3
                  AND num_typeclasses <= 3
                  AND concl_len BETWEEN 12 AND 110
                ORDER BY num_premises ASC, concl_len ASC
                LIMIT 60
                """,
                (head,),
            ).fetchall()

            # Fetch clean consumers T2: head(...) & P2 -> C (where C has a DIFFERENT head!)
            consumers = cur.execute(
                """
                SELECT t.id, t.full_name, t.domain, t.module, t.premises_json,
                       t.conclusion, t.concl_head, t.concl_len, t.num_typeclasses,
                       tp.prem_text
                FROM theorem_premises tp
                JOIN theorems t ON t.id = tp.theorem_id
                WHERE t.is_plumbing = 0
                  AND tp.prem_head = ?
                  AND (t.concl_head IS NULL OR t.concl_head != ?)
                  AND t.num_premises BETWEEN 1 AND 3
                  AND t.num_typeclasses <= 3
                  AND t.concl_len BETWEEN 15 AND 120
                ORDER BY t.concl_len ASC, t.num_premises ASC
                LIMIT 60
                """,
                (head, head),
            ).fetchall()

            bridge_hits: list[CutCandidate] = []
            seen_dom_pairs: Counter = Counter()

            for p in producers:
                _, p_name, dom_a, mod_a, p_prem_json, p_concl, p_len, _ = p
                p_prems: list[str] = json.loads(p_prem_json)

                for c in consumers:
                    _, c_name, dom_b, mod_b, c_prem_json, c_concl, c_head, c_len, _, matched_prem = c
                    if dom_a == dom_b:
                        continue

                    pair = (dom_a, dom_b) if dom_a < dom_b else (dom_b, dom_a)
                    links = domain_links.get(pair, 0)
                    if links > max_direct_links:
                        continue

                    # Avoid flooding from the exact same domain pair per bridge
                    if seen_dom_pairs[(dom_a, dom_b)] >= 2:
                        continue

                    c_prems: list[str] = json.loads(c_prem_json)
                    other_c_prems = [x for x in c_prems if x != matched_prem]

                    # Cut elimination: drop intermediate M, combine remaining premises
                    cut_prems = p_prems + other_c_prems
                    if len(cut_prems) > 4:
                        continue

                    # Skip trivial if conclusion still literally mentions bridge head
                    if head in c_concl:
                        continue

                    # Compute compression & novelty heuristic score
                    raw_len = sum(len(x) for x in p_prems) + len(p_concl) + sum(len(x) for x in c_prems) + c_len
                    cut_len = sum(len(x) for x in cut_prems) + c_len
                    compression = round(raw_len / max(cut_len, 1), 2)

                    # Higher score for: 0 direct links, higher compression, shorter cut conclusion, existential/inequality
                    sparsity_bonus = 40 if links == 0 else (25 if links == 1 else 10)
                    shape_bonus = 0
                    if any(sym in c_concl for sym in ("∃", "≤", "<", "≠", "Infinite", "Finite")):
                        shape_bonus += 15
                    if c_head and c_head != head:
                        shape_bonus += 10

                    score = round(
                        sparsity_bonus
                        + compression * 20
                        + shape_bonus
                        - c_len * 0.25
                        - len(cut_prems) * 6,
                        1,
                    )

                    bridge_hits.append(
                        CutCandidate(
                            score=score,
                            bridge_head=head,
                            domain_a=dom_a,
                            domain_b=dom_b,
                            direct_domain_links=links,
                            t1_name=p_name,
                            t1_module=mod_a,
                            t1_premises=p_prems,
                            t1_conclusion=p_concl,
                            t2_name=c_name,
                            t2_module=mod_b,
                            t2_other_premises=other_c_prems,
                            t2_matched_premise=matched_prem,
                            t2_conclusion=c_concl,
                            cut_premises=cut_prems,
                            cut_conclusion=c_concl,
                            compression_ratio=compression,
                        )
                    )
                    seen_dom_pairs[(dom_a, dom_b)] += 1

            bridge_hits.sort(key=lambda x: x.score, reverse=True)
            candidates.extend(bridge_hits[:per_bridge_limit])

        conn.close()
        candidates.sort(key=lambda x: x.score, reverse=True)
        return candidates[:max_candidates]

    @staticmethod
    def save_jsonl(candidates: list[CutCandidate], out_path: Path) -> None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        with out_path.open("w", encoding="utf-8") as f:
            for c in candidates:
                f.write(json.dumps(asdict(c), ensure_ascii=False) + "\n")
