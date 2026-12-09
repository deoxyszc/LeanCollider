from __future__ import annotations

import json
import re
import sqlite3
from collections import Counter
from dataclasses import asdict, dataclass
from pathlib import Path

# Elementary vocabulary: concepts easily understood by an undergraduate / human reader
ELEMENTARY_VOCAB = {
    "Nat", "ℕ", "Int", "ℤ", "Real", "ℝ", "Rat", "ℚ",
    "Prime", "Nat.Prime", "Even", "Odd", "Coprime", "gcd", "lcm", "factorial",
    "Finset", "Fintype", "card", "ncard", "Set.Finite", "Finite", "Infinite",
    "SimpleGraph", "Adj", "degree", "Clique", "IndepSet", "Walk", "Connected",
    "Matrix", "det", "trace", "rank", "Polynomial", "natDegree", "roots",
    "List", "length", "sum", "prod", "∑", "∏", "≤", "<", "=", "≠", "∣", "∃", "∀",
}

# High-abstraction jargon that should NOT leak into the final elementary conclusion
ABSTRACT_JARGON = {
    "Functor", "Category", "Sheaf", "Scheme", "Spectrum", "PrimeSpectrum",
    "TopRep", "Rep", "Homology", "Cohomology", "Presheaf", "Morphism",
    "Filter", "Tendsto", "nhds", "𝓝", "ae", "∀ᵐ", "Measure", "Measurable",
    "VectorMeasure", "Bochner", "Uniformity", "Entourage", "Galois",
    "IsMittagLeffler", "ValuationSubring", "Ideal", "Submodule", "Algebra",
    "LinearMap", "RingHom", "MonoidHom", "Equiv", "OrderIso", "Homeomorph",
    "Diff", "HasDerivAt", "ContDiff", "Manifold", "ChartedSpace", "Bundle",
    "Ultrapower", "Ordinal", "Cardinal", "Aleph", "preAleph", "SSet", "Simplex",
}

# Substantive intermediate bridge concepts (the hidden machinery we want to eliminate!)
MACHINERY_BRIDGES = {
    "Continuous", "IsCompact", "IsClosed", "IsOpen", "Dense", "Connected",
    "Monotone", "StrictMono", "Antitone", "Convex", "Concave",
    "IsUnit", "Irreducible", "IsNilpotent", "IsIdempotentElem",
    "HasSum", "Summable", "HasProd", "LinearIndependent", "IsBasis",
    "IsNormal", "IsCommutative", "IsCyclic", "IsSimple", "IsSolvable",
    "Measurable", "Integrable", "IsProbabilityMeasure",
}


def is_elementary_expr(expr: str) -> bool:
    """Check whether a Lean proposition reads like an elementary mathematical statement."""
    if len(expr) < 8 or len(expr) > 100:
        return False
    # Reject if any high-abstraction jargon appears
    for j in ABSTRACT_JARGON:
        if j in expr:
            return False
    # Must contain at least one elementary math token/relation
    if not any(tok in expr for tok in ELEMENTARY_VOCAB):
        return False
    # Prefer concrete relations/quantifiers
    if not any(op in expr for op in ("=", "≤", "<", "≠", "∣", "∃", "Finite", "Infinite", "Prime", "Even", "Odd")):
        return False
    return True


@dataclass
class RoundTripCandidate:
    score: float
    hidden_machinery: str
    domain_a: str
    domain_b: str
    t1_name: str
    t1_module: str
    t1_premises: list[str]
    t1_middle: str
    t2_name: str
    t2_module: str
    t2_other_premises: list[str]
    t2_conclusion: str
    elementary_premises: list[str]
    elementary_conclusion: str


class RoundTripMiner:
    """
    Mines 'Elementary -> High-Machinery -> Elementary' 2-hop cuts:
      T1 (Domain A): Elementary P1  ==>  Hidden Machinery M
      T2 (Domain B): Hidden Machinery M & Elementary P2  ==>  Elementary Conclusion C
    Eliminates M so the resulting conjecture `P1 & P2 ==> C` is completely elementary!
    """

    def __init__(self, db_path: Path) -> None:
        self.db_path = db_path

    def mine(self, max_results: int = 30) -> list[RoundTripCandidate]:
        conn = sqlite3.connect(self.db_path)
        cur = conn.cursor()

        # Fetch all candidate T1: premises -> M (where M is a machinery bridge)
        placeholders = ",".join("?" for _ in MACHINERY_BRIDGES)
        t1_rows = cur.execute(
            f"""
            SELECT id, full_name, domain, module, premises_json, conclusion, concl_head
            FROM theorems
            WHERE concl_head IN ({placeholders})
              AND num_premises BETWEEN 1 AND 2
              AND num_typeclasses <= 3
              AND concl_len <= 100
            """,
            tuple(MACHINERY_BRIDGES),
        ).fetchall()

        # Keep T1 whose premises are elementary
        producers_by_bridge: dict[str, list[tuple]] = {}
        for row in t1_rows:
            prems = json.loads(row[4])
            if all(is_elementary_expr(p) for p in prems):
                producers_by_bridge.setdefault(row[6], []).append((row, prems))

        # Fetch all candidate T2: M & P2 -> C (where C is elementary and doesn't mention M)
        t2_rows = cur.execute(
            f"""
            SELECT t.id, t.full_name, t.domain, t.module, t.premises_json,
                   t.conclusion, tp.prem_head, tp.prem_text
            FROM theorem_premises tp
            JOIN theorems t ON t.id = tp.theorem_id
            WHERE tp.prem_head IN ({placeholders})
              AND t.num_premises BETWEEN 1 AND 3
              AND t.num_typeclasses <= 3
              AND t.concl_len BETWEEN 8 AND 100
            """,
            tuple(MACHINERY_BRIDGES),
        ).fetchall()
        conn.close()

        candidates: list[RoundTripCandidate] = []
        seen_pairs: Counter = Counter()

        for row2 in t2_rows:
            _, c_name, dom_b, mod_b, c_prem_json, c_concl, bridge, matched_prem = row2
            if bridge not in producers_by_bridge:
                continue
            if bridge in c_concl or not is_elementary_expr(c_concl):
                continue

            c_prems = json.loads(c_prem_json)
            other_prems = [p for p in c_prems if p != matched_prem]
            if not all(is_elementary_expr(p) for p in other_prems):
                continue

            # Require matched_prem to be simple (e.g. `Monotone f`, `IsCompact s`) to improve compatibility
            if len(matched_prem) > 45:
                continue

            for row1, p_prems in producers_by_bridge[bridge]:
                _, p_name, dom_a, mod_a, _, p_concl, _ = row1
                if dom_a == dom_b:
                    continue
                if seen_pairs[(bridge, dom_a, dom_b)] >= 2:
                    continue

                elem_prems = p_prems + other_prems
                if len(elem_prems) > 3:
                    continue

                # Score: shorter elementary conclusion & fewer premises = simpler & more appealing
                score = round(
                    120
                    - len(c_concl) * 0.6
                    - sum(len(p) for p in elem_prems) * 0.25
                    - len(elem_prems) * 10
                    + (15 if any(s in c_concl for s in ("∃", "≤", "<", "≠", "Prime", "card")) else 0),
                    1,
                )

                candidates.append(
                    RoundTripCandidate(
                        score=score,
                        hidden_machinery=bridge,
                        domain_a=dom_a,
                        domain_b=dom_b,
                        t1_name=p_name,
                        t1_module=mod_a,
                        t1_premises=p_prems,
                        t1_middle=p_concl,
                        t2_name=c_name,
                        t2_module=mod_b,
                        t2_other_premises=other_prems,
                        t2_conclusion=c_concl,
                        elementary_premises=elem_prems,
                        elementary_conclusion=c_concl,
                    )
                )
                seen_pairs[(bridge, dom_a, dom_b)] += 1

        candidates.sort(key=lambda x: x.score, reverse=True)
        return candidates[:max_results]

    @staticmethod
    def save_jsonl(items: list[RoundTripCandidate], out_path: Path) -> None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        with out_path.open("w", encoding="utf-8") as f:
            for it in items:
                f.write(json.dumps(asdict(it), ensure_ascii=False) + "\n")
