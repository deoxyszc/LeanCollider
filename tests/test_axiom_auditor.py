from __future__ import annotations

import unittest

from src.application.symbolic.axiom_auditor import (
    evaluate_axiom_map,
    extract_public_theorems,
    parse_print_axioms_output,
)


class AxiomAuditorTests(unittest.TestCase):
    def test_extract_public_theorems_tracks_namespaces_and_skips_private(self) -> None:
        code = """
/-!
theorem proved via something
-/
namespace Discovery
private lemma helper : True := trivial
theorem main_one : True := trivial
lemma main_two : True := trivial
end Discovery
theorem top_level : True := trivial
"""
        self.assertEqual(
            extract_public_theorems(code),
            ["Discovery.main_one", "Discovery.main_two", "top_level"],
        )

    def test_parse_and_evaluate_axioms_rejects_sorry_and_custom_axioms(self) -> None:
        clean_out = (
            "'Discovery.main_one' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'Discovery.pure' does not depend on any axioms\n"
        )
        amap = parse_print_axioms_output(clean_out)
        ok, bad = evaluate_axiom_map(amap)
        self.assertTrue(ok)
        self.assertEqual(bad, [])

        dirty_out = "'Discovery.sneaky' depends on axioms: [propext, sorryAx, Custom.magic]\n"
        ok2, bad2 = evaluate_axiom_map(parse_print_axioms_output(dirty_out))
        self.assertFalse(ok2)
        self.assertTrue(any("sorryAx" in b and "Custom.magic" in b for b in bad2))


if __name__ == "__main__":
    unittest.main()
