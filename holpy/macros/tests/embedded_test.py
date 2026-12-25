"""Arithmetic on int and rat through the reals: what is proved and what is refused."""

from __future__ import annotations

import unittest

from holpy.kernel import theory
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.logic import basic, context
from holpy.macros.linarith import LinarithException
from holpy.macros.semiring import SemiringException
from holpy.syntax import parser

VARS = {"i": "int", "j": "int", "x": "rat", "y": "rat", "n": "nat"}


class EmbeddedTest(unittest.TestCase):
    def setUp(self) -> None:
        context.set_context("rat", vars=VARS)

    def step(self, rule: str, goal: str, *facts: str) -> None:
        pts = [ProofTerm.assume(parser.parse_term(h)) for h in facts]
        pt = ProofTerm(rule, parser.parse_term(goal), pts)
        rpt = ProofReport()
        pt.check(rpt=rpt)
        self.assertEqual(pt.prop, parser.parse_term(goal))
        self.assertLessEqual(set(pt.hyps), {p.prop for p in pts})
        self.assertEqual(rpt.macros_eval, set())  # expanded, not evaluated

    def test_int_comparisons(self) -> None:
        self.step("int_linarith", "i < j + 1", "i <= j")
        self.step("int_linarith", "i + 1 <= j", "i < j")  # nothing between i and i + 1
        self.step("int_linarith", "i = j", "i <= j", "i >= j")
        self.step("int_linarith", "~(i < j)", "j < i + 1")
        self.step("int_linarith", "false", "i < j", "j < i + 1")
        self.step("int_linarith", "i * (j + 1) <= i * j + 3", "i <= 3")

    def test_facts_on_nat(self) -> None:
        self.step("int_linarith", "i < 5", "n < 3", "i = 2 * of_nat n")
        self.step("int_linarith", "-(1::int) < of_nat n")

    def test_rat_comparisons(self) -> None:
        self.step("rat_linarith", "x < rat_divide (x + y) 2", "x < y")
        self.step("rat_linarith", "rat_of_int i < x + 1", "i <= j", "rat_of_int j <= x")
        with self.assertRaises(LinarithException):  # unlike int
            self.step("rat_linarith", "x + 1 <= y", "x < y")

    def test_ring(self) -> None:
        self.step("int_ring", "(i + j) * (i - j) = i ^ (2::nat) - j * j")
        self.step("int_ring", "i - -j = j + i")
        self.step("rat_ring", "(x + y) * (x + y) = x * x + 2 * x * y + y * y")
        with self.assertRaises(SemiringException):
            self.step("int_ring", "i * j = i + j")

    def test_what_is_refused(self) -> None:
        with self.assertRaises(LinarithException):
            self.step("int_linarith", "i <= j", "j <= i")
        with self.assertRaises(LinarithException):  # true, but by divisibility
            self.step("int_linarith", "~(2 * i = 1)")
        with self.assertRaises(LinarithException):  # another type
            self.step("int_linarith", "x <= x + 1")

    def test_basis_is_in_the_library(self) -> None:
        for rule in ("int_linarith", "int_ring", "rat_linarith", "rat_ring"):
            for home, names in theory.get_macro(rule).basis.items():
                basic.load_theory(home)
                missing = [n for n in names if not theory.thy.has_theorem(n)]
                self.assertEqual(missing, [], (rule, home))


if __name__ == "__main__":
    unittest.main()
