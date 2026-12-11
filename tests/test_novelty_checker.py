from __future__ import annotations

import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from src.application.symbolic.novelty_checker import NoveltyChecker


class NoveltyCheckerTests(unittest.TestCase):
    def test_all_api_failures_return_unknown_not_zero(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            checker = NoveltyChecker(cache_dir=Path(tmp))
            with (
                patch.object(checker, "_search_arxiv", side_effect=RuntimeError("HTTP 429")),
                patch.object(checker, "_search_openalex", side_effect=RuntimeError("HTTP 503")),
            ):
                rep = checker.check(["Selberg integral", "order polytope"], use_cache=False)
        self.assertIsNone(rep.arxiv_total)
        self.assertIsNone(rep.openalex_total)
        self.assertIn("UNKNOWN", rep.signal)
        self.assertNotIn("0 co-occurring", rep.signal)
        self.assertIn("429", rep.arxiv_error or "")
        self.assertIn("503", rep.openalex_error or "")

    def test_partial_failure_with_zero_other_returns_unknown_partial(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            checker = NoveltyChecker(cache_dir=Path(tmp))
            with (
                patch.object(checker, "_search_arxiv", side_effect=RuntimeError("HTTP 429")),
                patch.object(checker, "_search_openalex", return_value=(0, [])),
            ):
                rep = checker.check(["Selberg integral", "order polytope"], use_cache=False)
        self.assertIsNone(rep.arxiv_total)
        self.assertEqual(rep.openalex_total, 0)
        self.assertTrue(rep.signal.startswith("UNKNOWN_PARTIAL"))


if __name__ == "__main__":
    unittest.main()
