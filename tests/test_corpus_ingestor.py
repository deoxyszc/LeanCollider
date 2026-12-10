from __future__ import annotations

import sqlite3
import tempfile
import unittest
from pathlib import Path

from src.application.symbolic.corpus_ingestor import CorpusIngestor, normalize_with_open_context
from src.application.symbolic.subgraph_miner import SubgraphMiner


class CorpusIngestorTests(unittest.TestCase):
    def test_normalize_with_open_context_adds_qualified_aliases(self) -> None:
        sig = "theorem foo : UpperBoxDim S ≤ PackingDim S"
        enriched = normalize_with_open_context(sig, ["Metric"], "CustomNS")
        self.assertIn("Metric.UpperBoxDim", enriched)
        self.assertIn("CustomNS.UpperBoxDim", enriched)

    def test_idempotent_ingest_and_definitions_and_core_scoring(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / "repo" / "NumberTheory"
            root.mkdir(parents=True)
            lean_file = root / "Sample.lean"
            lean_file.write_text(
                """
namespace NumberTheory
open Metric

structure SpecialSpace where
  carrier : Metric.UpperBoxDim

theorem main_result (h : Metric.UpperBoxDim X ≤ 1) :
    SpectralRadius X ≤ 1 := by
  have h1 := h
  have h2 := h1
  have h3 := h2
  have h4 := h3
  exact h4
""",
                encoding="utf-8",
            )

            db = Path(td) / "main.db"
            ing = CorpusIngestor(db)
            s1 = ing.ingest_directory("sample-repo", Path(td) / "repo", min_proof_lines=4)
            self.assertEqual(s1["theorems_ingested"], 1)
            self.assertEqual(s1["definitions_ingested"], 1)

            # Re-ingest should replace idempotently without duplicating rows
            s2 = ing.ingest_directory("sample-repo", Path(td) / "repo", min_proof_lines=4)
            self.assertEqual(s2["theorems_ingested"], 1)

            con = sqlite3.connect(db)
            self.assertEqual(con.execute("SELECT COUNT(*) FROM main_theorems").fetchone()[0], 1)
            self.assertEqual(con.execute("SELECT COUNT(*) FROM definitions").fetchone()[0], 1)
            con.execute("INSERT INTO core_concepts (concept, mathlib_df) VALUES ('SpectralRadius', 10)")
            con.commit()
            con.close()

            # SubgraphMiner should read v3 schema cleanly
            miner = SubgraphMiner(db)
            self.assertEqual(miner.mine(min_proof_lines=1, limit=5), [])


if __name__ == "__main__":
    unittest.main()
