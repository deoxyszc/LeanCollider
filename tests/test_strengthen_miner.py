from __future__ import annotations

import json
import sqlite3
import tempfile
import unittest
from pathlib import Path

from src.application.symbolic.strengthen_miner import StrengthenMiner, extract_target_profile


class StrengthenMinerTests(unittest.TestCase):
    def test_strengthen_search_finds_upstream_downstream_and_conjectures(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            target = Path(td) / "D003_sample.lean"
            target.write_text(
                """
theorem main_target : OrderPolytope.Alpha X → OrderPolytope.Beta X := by
  sorry
""",
                encoding="utf-8",
            )
            prof = extract_target_profile(target)
            self.assertIn("OrderPolytope.Alpha", prof["premise_concepts"])
            self.assertIn("OrderPolytope.Beta", prof["conclusion_concepts"])

            main_db = Path(td) / "main.db"
            con = sqlite3.connect(main_db)
            con.executescript(
                """
                CREATE TABLE main_theorems (
                    id INTEGER PRIMARY KEY, name TEXT, domain TEXT, rel_file TEXT,
                    in_main_doc INTEGER, proof_lines INTEGER, roles_json TEXT,
                    signature TEXT, concepts_json TEXT, source TEXT
                );
                CREATE TABLE main_concepts (thm_id INTEGER, concept TEXT);
                """
            )
            con.executemany(
                "INSERT INTO main_theorems VALUES (?,?,?,?,?,?,?,?,?,?)",
                [
                    (1, "up_thm", "Geometry", "Geometry/Up.lean", 1, 40, "[]", "theorem up_thm : Foo.Start X → OrderPolytope.Alpha X", "[]", "paperlib"),
                    (2, "down_thm", "Probability", "Probability/Down.lean", 1, 50, "[]", "theorem down_thm : OrderPolytope.Beta X → Bar.End X", "[]", "paperlib"),
                ],
            )
            con.executemany(
                "INSERT INTO main_concepts VALUES (?, ?)",
                [(1, "OrderPolytope.Alpha"), (2, "OrderPolytope.Beta")],
            )
            con.commit()
            con.close()

            frontier_db = Path(td) / "frontier.db"
            fcon = sqlite3.connect(frontier_db)
            fcon.executescript(
                """
                CREATE TABLE open_conjectures (id INTEGER PRIMARY KEY, name TEXT, rel_file TEXT, signature TEXT, concepts_json TEXT);
                CREATE TABLE conjecture_concepts (conjecture_id INTEGER, concept TEXT);
                """
            )
            fcon.execute(
                "INSERT INTO open_conjectures VALUES (1, 'conj_beta', 'Conj.lean', 'theorem conj_beta : OrderPolytope.Beta X', ?)",
                (json.dumps(["OrderPolytope.Beta"]),),
            )
            fcon.execute("INSERT INTO conjecture_concepts VALUES (1, 'OrderPolytope.Beta')")
            fcon.commit()
            fcon.close()

            miner = StrengthenMiner(main_db, frontier_db)
            rep = miner.search(target, min_proof_lines=10, max_df=50, per_direction=5)
            dirs = {h["direction"] for h in rep["hits"]}
            self.assertIn("UPSTREAM", dirs)
            self.assertIn("DOWNSTREAM", dirs)
            self.assertIn("OPEN_CONJECTURE", dirs)


if __name__ == "__main__":
    unittest.main()
