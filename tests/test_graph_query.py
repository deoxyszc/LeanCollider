from __future__ import annotations

import json
import sqlite3
import tempfile
import unittest
from pathlib import Path

from src.application.symbolic.graph_query import MathGraphQuery
from src.application.symbolic.strengthen_miner import StrengthenMiner


def _build_fixture_db(db_path: Path) -> None:
    conn = sqlite3.connect(db_path)
    conn.execute(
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
            concepts_json TEXT,
            source TEXT DEFAULT 'paperlib'
        )
        """
    )
    conn.execute("CREATE TABLE main_concepts (thm_id INTEGER, concept TEXT)")
    conn.execute(
        """
        CREATE TABLE definitions (
            id INTEGER PRIMARY KEY,
            source TEXT,
            domain TEXT,
            rel_file TEXT,
            name TEXT,
            full_name TEXT,
            body_concepts_json TEXT
        )
        """
    )
    conn.execute("CREATE TABLE core_concepts (concept TEXT PRIMARY KEY, mathlib_df INTEGER)")

    theorems = [
        (
            1,
            "integrableOn_selbergAbsKernel",
            "Analysis",
            "Analysis/SpecialFunctions/SelbergIntegral/Cluster.lean",
            1,
            177,
            "{}",
            "theorem integrableOn_selbergAbsKernel {n : ℕ} (hn : 0 < n) : IntegrableOn (selbergAbsKernel n) (Set.pi univ fun _ : Fin n ↦ Set.Ioo 0 1)",
            json.dumps(["IntegrableOn", "Set.pi"]),
            "paperlib",
        ),
        (
            2,
            "setIntegral_le_of_integrableOn",
            "Probability",
            "Probability/RandomMatrix/Moments.lean",
            1,
            500,
            "{}",
            "theorem setIntegral_le_of_integrableOn (h : IntegrableOn f s) : MeasureTheory.integral s f ≤ 1",
            json.dumps(["IntegrableOn", "MeasureTheory.integral"]),
            "paperlib",
        ),
        (
            3,
            "integrableOn_orderPolytope_iff",
            "NumberTheory",
            "NumberTheory/MultipleZeta/PosetIntegral.lean",
            1,
            120,
            "{}",
            "theorem integrableOn_orderPolytope_iff [PartialOrder P] (hU : IsUpperSet U) : IntegrableOn f (MultipleZeta.orderPolytope P) ↔ 0 < a",
            json.dumps(["IntegrableOn", "IsUpperSet", "MultipleZeta.orderPolytope"]),
            "paperlib",
        ),
        (
            4,
            "already_has_iff_target",
            "Analysis",
            "Analysis/SpecialFunctions/AlreadyDone.lean",
            1,
            90,
            "{}",
            "theorem already_has_iff_target (h : 0 < x) : IntegrableOn f s",
            json.dumps(["IntegrableOn"]),
            "paperlib",
        ),
        (
            5,
            "already_has_iff_target_iff",
            "Analysis",
            "Analysis/SpecialFunctions/AlreadyDone.lean",
            1,
            95,
            "{}",
            "theorem already_has_iff_target_iff : IntegrableOn f s ↔ 0 < x",
            json.dumps(["IntegrableOn"]),
            "paperlib",
        ),
        # Multiple IsLowerSet hits to test per_concept_cap in StrengthenMiner
        (
            6,
            "lower_hit_1",
            "Probability",
            "Probability/A.lean",
            1,
            80,
            "{}",
            "theorem lower_hit_1 (h : IsLowerSet A) : True",
            json.dumps(["IsLowerSet"]),
            "paperlib",
        ),
        (
            7,
            "lower_hit_2",
            "GroupTheory",
            "GroupTheory/B.lean",
            1,
            75,
            "{}",
            "theorem lower_hit_2 (h : IsLowerSet A) : True",
            json.dumps(["IsLowerSet"]),
            "paperlib",
        ),
        (
            8,
            "lower_hit_3",
            "Combinatorics",
            "Combinatorics/C.lean",
            1,
            70,
            "{}",
            "theorem lower_hit_3 (h : IsLowerSet A) : True",
            json.dumps(["IsLowerSet"]),
            "paperlib",
        ),
        (
            9,
            "lower_hit_4",
            "Order",
            "Order/D.lean",
            1,
            65,
            "{}",
            "theorem lower_hit_4 (h : IsLowerSet A) : True",
            json.dumps(["IsLowerSet"]),
            "paperlib",
        ),
    ]
    conn.executemany(
        "INSERT INTO main_theorems VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
        theorems,
    )
    for tid, *_rest, cjson, _src in theorems:
        for c in json.loads(cjson):
            conn.execute("INSERT INTO main_concepts VALUES (?, ?)", (tid, c))

    conn.execute(
        "INSERT INTO definitions VALUES (1, 'paperlib', 'NumberTheory', 'NumberTheory/MultipleZeta/PosetIntegral.lean', 'orderPolytope', 'MultipleZeta.orderPolytope', ?)",
        (json.dumps(["PartialOrder", "Set.Ioo"]),),
    )
    conn.execute("INSERT INTO core_concepts VALUES ('IntegrableOn', 600)")
    conn.commit()
    conn.close()


class TestMathGraphQuery(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.db_path = Path(self._tmp.name) / "main.db"
        _build_fixture_db(self.db_path)
        self.gq = MathGraphQuery(self.db_path)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_search_separates_premise_from_conclusion(self) -> None:
        # `setIntegral_le_of_integrableOn` has IntegrableOn ONLY in premise, NOT conclusion.
        concl_hits = self.gq.search_theorems(conclusion="IntegrableOn")
        concl_names = [h["name"] for h in concl_hits]
        self.assertIn("integrableOn_selbergAbsKernel", concl_names)
        self.assertIn("integrableOn_orderPolytope_iff", concl_names)
        self.assertNotIn("setIntegral_le_of_integrableOn", concl_names)

        # `integrableOn_selbergAbsKernel` has IntegrableOn ONLY in conclusion, NOT premise.
        prem_hits = self.gq.search_theorems(premise="IntegrableOn")
        prem_names = [h["name"] for h in prem_hits]
        self.assertIn("setIntegral_le_of_integrableOn", prem_names)
        self.assertNotIn("integrableOn_selbergAbsKernel", prem_names)
        # Filtering by shape="implication" isolates pure one-way premise usage.
        pure_prem = self.gq.search_theorems(premise="IntegrableOn", shape="implication")
        self.assertEqual([h["name"] for h in pure_prem], ["setIntegral_le_of_integrableOn"])

    def test_upgrade_targets_filters_out_existing_iff_counterpart(self) -> None:
        targets = self.gq.find_upgrade_targets(conclusion="IntegrableOn", min_lines=30)
        names = [t["name"] for t in targets]
        self.assertIn("integrableOn_selbergAbsKernel", names)
        self.assertNotIn("already_has_iff_target", names)
        self.assertNotIn("integrableOn_orderPolytope_iff", names)

    def test_module_profile_and_defs(self) -> None:
        prof = self.gq.module_profile("PosetIntegral")
        self.assertEqual(prof["total_theorems"], 1)
        self.assertEqual(prof["iff_count"], 1)
        self.assertEqual(len(prof["definitions"]), 1)
        self.assertEqual(prof["definitions"][0]["full_name"], "MultipleZeta.orderPolytope")

        defs = self.gq.find_defs("orderPolytope")
        self.assertEqual(len(defs), 1)
        self.assertEqual(defs[0]["name"], "orderPolytope")

    def test_bridge_and_concept_stats(self) -> None:
        bridge = self.gq.find_bridge("PosetIntegral", "SelbergIntegral")
        self.assertEqual(bridge["direct_overlap"], [])
        self.assertIn("IntegrableOn", bridge["shared_conclusion_predicates"])

        stats = self.gq.concept_stats("IntegrableOn")
        self.assertEqual(stats["mathlib_df"], 600)
        self.assertEqual(stats["as_conclusion_in_sample"], 4)
        self.assertEqual(stats["as_premise_in_sample"], 3)  # 1 pure premise + 2 bidirectional iff

    def test_strengthen_miner_per_concept_cap(self) -> None:
        target = Path(self._tmp.name) / "target.lean"
        target.write_text(
            "theorem my_thm (h : IsLowerSet A) : IsLowerSet A := h\n",
            encoding="utf-8",
        )
        miner = StrengthenMiner(self.db_path)
        res = miner.search(target, min_proof_lines=10, per_direction=6, per_concept_cap=2)
        down_hits = [h for h in res["hits"] if h["direction"] == "DOWNSTREAM"]
        self.assertLessEqual(len(down_hits), 2)


if __name__ == "__main__":
    unittest.main()
