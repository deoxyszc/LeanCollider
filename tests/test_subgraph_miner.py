from __future__ import annotations

import sqlite3
import tempfile
import unittest
from pathlib import Path

from src.application.symbolic.subgraph_miner import (
    SubgraphMiner,
    is_valid_bridge_concept,
    split_signature_directed,
)


class SubgraphMinerTests(unittest.TestCase):
    def test_is_valid_bridge_concept_filters_noise(self) -> None:
        self.assertFalse(is_valid_bridge_concept("M"))
        self.assertFalse(is_valid_bridge_concept("Z.Nonempty"))
        self.assertFalse(is_valid_bridge_concept("Matrix.replicateCol"))
        self.assertFalse(is_valid_bridge_concept("Fin.castAdd"))
        self.assertFalse(is_valid_bridge_concept("List.IsChain"))
        self.assertTrue(is_valid_bridge_concept("Metric.upperBoxDim"))
        self.assertTrue(is_valid_bridge_concept("SpectralRadius"))

    def test_split_signature_directed_separates_premises_and_conclusion(self) -> None:
        sig = "theorem foo (h : Metric.upperBoxDim S ≤ 1) : SpectralRadius T = 0 → Metric.packingDim S ≤ 1"
        prem, concl = split_signature_directed(sig)
        self.assertIn("Metric.upperBoxDim", prem)
        self.assertIn("SpectralRadius", prem)
        self.assertIn("Metric.packingDim", concl)
        self.assertNotIn("Metric.packingDim", prem)

        iff_sig = "theorem bar : Metric.upperBoxDim S = 1 ↔ Metric.packingDim S = 1"
        p2, c2 = split_signature_directed(iff_sig)
        self.assertEqual(p2, {"Metric.upperBoxDim", "Metric.packingDim"})
        self.assertEqual(c2, {"Metric.upperBoxDim", "Metric.packingDim"})

    def test_mine_finds_directed_3chain_and_one_hole_bridge(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "main.db"
            conn = sqlite3.connect(db)
            conn.execute(
                """
                CREATE TABLE main_theorems (
                    id INTEGER PRIMARY KEY, name TEXT, domain TEXT, rel_file TEXT,
                    in_main_doc INTEGER, proof_lines INTEGER, roles_json TEXT,
                    signature TEXT, concepts_json TEXT
                )
                """
            )
            rows = [
                # Directed 3-chain across 3 domains: Analysis -> Dynamics -> MeasureTheory
                (1, "t1", "Analysis", "a.lean", 1, 30, "[]", "theorem t1 : Foo.alpha X → Foo.beta X", "[]"),
                (2, "t2", "Analysis", "a2.lean", 1, 25, "[]", "theorem t2 : Foo.alpha Y → Foo.beta Y", "[]"),
                (3, "t3", "Dynamics", "b.lean", 1, 40, "[]", "theorem t3 : Foo.beta X → Foo.gamma X", "[]"),
                (4, "t4", "Dynamics", "b2.lean", 1, 20, "[]", "theorem t4 : Foo.beta Y → Foo.gamma Y", "[]"),
                (5, "t5", "MeasureTheory", "c.lean", 1, 35, "[]", "theorem t5 : Foo.gamma X → Foo.delta X", "[]"),
                (6, "t6", "MeasureTheory", "c2.lean", 1, 22, "[]", "theorem t6 : Foo.gamma Y → Foo.delta Y", "[]"),
                # Extra consumer for delta in a 4th domain to enable 1-hole (Foo.alpha -> Foo.gamma has no direct edge)
                (7, "t7", "Topology", "d.lean", 1, 28, "[]", "theorem t7 : Foo.delta X → Foo.alpha X", "[]"),
                (8, "t8", "Topology", "d2.lean", 1, 26, "[]", "theorem t8 : Foo.delta Y → Foo.alpha Y", "[]"),
            ]
            conn.executemany("INSERT INTO main_theorems VALUES (?,?,?,?,?,?,?,?,?)", rows)
            conn.commit()
            conn.close()

            miner = SubgraphMiner(db)
            cands = miner.mine(min_proof_lines=10, max_df=20, min_df=2, limit=10)
            self.assertTrue(cands)
            patterns = {c.pattern for c in cands}
            self.assertTrue(patterns & {"DIRECTED_3CHAIN", "CONVERGENT_TRIANGLE"})
            self.assertTrue(all(len(set(c.domains)) == 3 for c in cands))

            # Verify configurable hops=4 finds 4-domain directed chains/cycles
            cands4 = miner.mine(min_proof_lines=10, max_df=20, min_df=2, hops=4, limit=10)
            self.assertTrue(cands4)
            self.assertTrue(all(len(set(c.domains)) == 4 for c in cands4))

            # Verify explored_file records and skips previously surfaced top candidates
            explored = Path(td) / "explored.txt"
            first_run = miner.mine(
                min_proof_lines=10, max_df=20, min_df=2, limit=10,
                jitter=0.3, seed=42, explored_file=explored, record_top=1,
            )
            self.assertTrue(explored.exists())
            first_fp = SubgraphMiner.fingerprint(first_run[0])
            second_run = miner.mine(
                min_proof_lines=10, max_df=20, min_df=2, limit=10,
                jitter=0.3, seed=42, explored_file=explored, record_top=1,
            )
            if len(first_run) > 1:
                self.assertNotEqual(SubgraphMiner.fingerprint(second_run[0]), first_fp)


if __name__ == "__main__":
    unittest.main()
