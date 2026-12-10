from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

from src.application.symbolic.candidate_meta import (
    extract_terms_from_prompt,
    load_candidate_meta,
    normalize_novelty_terms,
    resolve_novelty_terms,
)


class CandidateMetaTests(unittest.TestCase):
    def test_normalize_nested_and_string_lists(self) -> None:
        self.assertEqual(
            normalize_novelty_terms([["abelian sandpile", "chip-firing"], ["shannon entropy", "transition entropy"]]),
            ["abelian sandpile,chip-firing", "shannon entropy,transition entropy"],
        )
        self.assertEqual(
            normalize_novelty_terms([" quantum query , las vegas ", "fourier tail"]),
            ["quantum query,las vegas", "fourier tail"],
        )
        # Generic single-word terms are stripped when specific phrases exist in the same OR-group
        self.assertEqual(
            normalize_novelty_terms([["truncated degenerate Stirling", "nonnegative", "positive"], ["Pringsheim"]]),
            ["truncated degenerate Stirling", "Pringsheim"],
        )

    def test_load_candidate_meta_accepts_terms_alias_and_caps_groups(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            meta = Path(td) / "candidate_meta.json"
            meta.write_text(
                json.dumps({"terms": [["a", "b"], ["c"], ["d"], ["e"]]}),
                encoding="utf-8",
            )
            terms, data = load_candidate_meta(meta, min_groups=2, max_groups=3)
            self.assertEqual(terms, ["a,b", "c", "d"])
            self.assertIn("terms", data)

    def test_load_candidate_meta_rejects_insufficient_or_invalid_json(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            meta = Path(td) / "candidate_meta.json"
            meta.write_text(json.dumps({"novelty_terms": [["only one"]]}), encoding="utf-8")
            with self.assertRaises(ValueError):
                load_candidate_meta(meta, min_groups=2)

            meta.write_text("{bad json", encoding="utf-8")
            with self.assertRaises(ValueError):
                load_candidate_meta(meta, min_groups=2)

    def test_resolve_prefers_meta_file_and_falls_back_to_prompt(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            meta = Path(td) / "candidate_meta.json"
            prompt = 'Please check --term "quantum query,las vegas" --term "fourier tail"'

            terms, source, err = resolve_novelty_terms(meta, prompt=prompt)
            self.assertEqual(terms, ["quantum query,las vegas", "fourier tail"])
            self.assertEqual(source, "prompt_fallback")
            self.assertIsNotNone(err)

            meta.write_text(
                json.dumps({"novelty_terms": [["sandpile"], ["entropy"]]}),
                encoding="utf-8",
            )
            terms, source, err = resolve_novelty_terms(meta, prompt=prompt)
            self.assertEqual(terms, ["sandpile", "entropy"])
            self.assertEqual(source, "candidate_meta.json")
            self.assertIsNone(err)

    def test_extract_terms_from_json_code_block_in_prompt(self) -> None:
        prompt = 'Keywords:\n```json\n{"novelty_terms": [["kummer polynomial"], ["real root"]]}\n```'
        self.assertEqual(extract_terms_from_prompt(prompt), ["kummer polynomial", "real root"])

    def test_resolve_returns_missing_when_both_absent(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            meta = Path(td) / "candidate_meta.json"
            terms, source, err = resolve_novelty_terms(meta, prompt="no terms here")
            self.assertEqual(terms, [])
            self.assertEqual(source, "missing")
            self.assertIn("candidate_meta.json", err or "")


if __name__ == "__main__":
    unittest.main()
