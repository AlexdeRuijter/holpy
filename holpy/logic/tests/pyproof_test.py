"""Tests for the plain-Python proof front end."""

from __future__ import annotations

import unittest

from holpy.kernel import theory
from holpy.logic import basic, context
from holpy.logic.pyproof import PyProofError, compile_function
from holpy.logic.pyproof_example import resolution_left_source


class PyProofTest(unittest.TestCase):
    def setUp(self) -> None:
        basic.load_theory("logic_base")
        context.set_context("logic_base")

    def test_resolution_left_checks_and_matches_library(self) -> None:
        ct = compile_function(resolution_left_source)
        self.assertFalse(ct.conditional)
        thm = ct.check()
        # Same statement as the library theorem, which keeps its old proof.
        self.assertEqual(thm.prop, theory.get_theorem("resolution_left", svar=False).prop)
        self.assertEqual(thm.hyps, ())
        self.assertEqual(ct.steps, 3)

    def test_unknown_lemma_suggests_nearest(self) -> None:
        def bad(A: bool, B: bool):
            given(A | B, ~A)  # noqa: F821
            show(B)  # noqa: F821
            assert B, by(disjEE)  # noqa: F821
        with self.assertRaises(PyProofError) as cm:
            compile_function(bad)
        self.assertIn("nearest", str(cm.exception))
        self.assertIn("disjE", str(cm.exception))

    def test_missing_premise_lists_facts(self) -> None:
        def bad(A: bool, B: bool):
            given(A | B)  # noqa: F821
            show(B)  # noqa: F821
            assert B, by(disjE)  # noqa: F821
        with self.assertRaises(PyProofError) as cm:
            compile_function(bad)
        self.assertIn("facts in scope", str(cm.exception))

    def test_keep_going_gives_conditional_result(self) -> None:
        def broken(A: bool, B: bool):
            given(A | B, ~A)  # noqa: F821
            show(B)  # noqa: F821
            if A:
                assert B  # no by(...) and not a fact: fails
            if B:
                assert B
            assert B, by(disjE)  # noqa: F821
        ct = compile_function(broken, keep_going=True)
        self.assertTrue(ct.conditional)
        self.assertEqual(len(ct.gaps), 1)
        # The rest still goes through: the kernel accepts it with one gap.
        self.assertEqual(ct.check().prop, ct.prop)
        with self.assertRaises(Exception):
            theory.check_proof(ct.export(), no_gaps=True)

    def test_oracle_must_be_named_and_is_not_silent(self) -> None:
        def f(A: bool):
            given(A)  # noqa: F821
            show(A)  # noqa: F821
            assert A, by(z3)  # noqa: F821
        with self.assertRaises(PyProofError):
            compile_function(f)


if __name__ == "__main__":
    unittest.main()
