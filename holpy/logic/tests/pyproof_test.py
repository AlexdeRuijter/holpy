"""Tests for the plain-Python proof front end."""

from __future__ import annotations

import unittest

from holpy.kernel import theory
from holpy.logic import basic, context
from holpy.logic.pyproof import PyProofError, compile_source
from holpy.logic.pyproof_example import mult_2, resolution_left

HEADER = "def f(A: bool, B: bool):\n"


class PyProofTest(unittest.TestCase):
    def setUp(self) -> None:
        basic.load_theory("logic_base")
        context.set_context("logic_base")

    def src(self, body: str, **kw):  # type: ignore[no-untyped-def]
        return compile_source(HEADER + body, filename="t.py", **kw)

    def test_examples_check_and_match_library(self) -> None:
        for lazy, thy in ((resolution_left, "logic_base"), (mult_2, "nat")):
            ct = lazy.compile()
            thm = ct.check()
            basic.load_theory(thy)
            self.assertEqual(thm.prop, theory.get_theorem(lazy.__name__, svar=False).prop)
            self.assertEqual(thm.hyps, ())

    def test_step_counts(self) -> None:
        self.assertEqual(resolution_left.compile().steps, 3)
        self.assertEqual(mult_2.compile().steps, 1)

    def test_error_lines_are_file_lines(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            compile_source("\n\n" + HEADER + "    given(A | B, ~A)\n    show(B)\n"
                           "    assert B, by(disjEE)\n", filename="t.py")
        self.assertIn("t.py:6", str(cm.exception))
        self.assertIn("nearest", str(cm.exception))
        self.assertIn("disjE", str(cm.exception))

    def test_missing_premise_is_named(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            self.src("    given(A | B)\n    show(B)\n    assert B, by(disjE)\n")
        msg = str(cm.exception)
        self.assertIn("premise 2 of 3", msg)
        self.assertIn("facts in scope", msg)

    def test_given_show_only_at_start(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            self.src("    given(A)\n    show(A)\n    given(B)\n    assert A\n")
        self.assertIn("only allowed at the start", str(cm.exception))
        with self.assertRaises(PyProofError):
            self.src("    show(A)\n    given(A)\n    assert A\n")

    def test_bare_lemma_names_still_work(self) -> None:
        ct = self.src("    given(A | B, ~A)\n    show(B)\n    if A:\n"
                      "        assert B, by(negE_gen)\n    if B:\n        assert B\n"
                      "    assert B, by(disjE)\n")
        self.assertEqual(ct.check().hyps, ())

    def test_keep_going_gives_conditional_result(self) -> None:
        ct = self.src("    given(A | B, ~A)\n    show(B)\n    if A:\n        assert B\n"
                      "    if B:\n        assert B\n    assert B, by(disjE)\n",
                      keep_going=True)
        self.assertTrue(ct.conditional)
        self.assertEqual(len(ct.gaps), 1)
        self.assertEqual(ct.check().prop, ct.prop)
        with self.assertRaises(Exception):
            theory.check_proof(ct.export(), no_gaps=True)

    def test_wrong_chain_link_is_reported(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            compile_source("def f(n: nat):\n    show(2 * n == n + n)\n"
                           "    assert 2 * n == (1 + 1) * n == n + n, by(\n"
                           "        (L.bit0_def, L.nat_of_nat_def), L.mult_1_left)\n",
                           filename="t.py", theory_name="nat")
        self.assertIn("link 2", str(cm.exception))

    def test_oracle_must_be_named_and_is_not_silent(self) -> None:
        with self.assertRaises(PyProofError):
            self.src("    given(A)\n    show(A)\n    assert A, by(z3)\n")


if __name__ == "__main__":
    unittest.main()
