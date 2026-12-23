"""Tests for the ``compute`` macro: evaluation of closed terms, checked by the kernel.

The theory is ``sums`` with the extended reals of ``mp_arith_test`` and, on top of them, a
bounded maximum and two concrete matrices, defined the way the max-plus library defines its
own.  The evaluator knows none of these names.
"""

from __future__ import annotations

import copy
import unittest
from fractions import Fraction
from itertools import product
from unittest import mock

from holpy.kernel import theory
from holpy.kernel.report import ProofReport
from holpy.kernel.term import Real, Term
from holpy.logic import basic, context
from holpy.macros import compute as C
from holpy.macros.tests.mp_arith_test import ITEMS
from holpy.pyproof.basis import step_cites
from holpy.server import items
from holpy.syntax import parser

EXTRA = [
    {"ty": "def.ind", "name": "bigmax", "type": "nat ⇒ (nat ⇒ ereal) ⇒ ereal", "rules": [
        {"prop": "bigmax 0 f = ereal_bot"},
        {"prop": "bigmax (Suc n) f = ereal_max (bigmax n f) (f n)"}]},
    {"ty": "def", "name": "mul",
     "type": "nat ⇒ (nat ⇒ nat ⇒ ereal) ⇒ (nat ⇒ nat ⇒ ereal) ⇒ nat ⇒ nat ⇒ ereal",
     "prop": "mul n A B = (λi. λj. bigmax n (λk. A i k + B k j))"},
    {"ty": "def", "name": "star2", "type": "nat ⇒ nat ⇒ ereal",
     "prop": "star2 = (λi. λj. if i = j then ereal_real 0 else "
             "if i = 0 then ereal_real (-(1/2)) else ereal_real (-(2/3)))"},
    {"ty": "def.ax", "name": "mystery", "type": "nat ⇒ nat"},
    {"ty": "thm.ax", "name": "mystery_run", "vars": {"n": "nat"}, "prop": "mystery n = n + 1",
     "attributes": ["compute_row"]},
]


def setUpModule() -> None:
    basic.load_theory("sums")
    for data in ITEMS + EXTRA:
        item = items.parse_item(copy.deepcopy(data))
        assert item.error is None, (data["name"], item.error)
        theory.thy.unchecked_extend(item.get_extension())


def tearDownModule() -> None:
    basic.load_theory("sums")


def term(s: str) -> Term:
    with context.fresh_context():
        return parser.parse_term(s)


class ComputeTest(unittest.TestCase):
    def proves(self, *goals: str) -> None:
        for s in goals:
            with self.subTest(goal=s):
                goal = term(s)
                rpt = ProofReport()
                th = theory.check_proof(C.compute_step(goal).export(), rpt, no_gaps=True)
                self.assertEqual((th.prop, th.hyps), (goal, ()))
                self.assertEqual(rpt.macros_eval, set())  # expanded by the kernel, not trusted

    def refuses(self, s: str, kind: str, *words: str) -> None:
        with self.assertRaises(C.ComputeFailure) as cm:
            C.compute_step(term(s))
        self.assertEqual(cm.exception.kind, kind)
        for w in words:
            self.assertIn(w, str(cm.exception))

    def test_rationals(self):
        self.proves("(1::real)/2 + -(7/3) = -(11/6)", "(1::real)/2 - 7/3 < -1",
                    "(3::real)/6 = 1/2", "(1::real)/0 = 0", "real_inverse (-(2/3)::real) = -(3/2)",
                    "max (1/2::real) (1/3) = 1/2", "min (1/2::real) (1/3) = 1/3",
                    "abs (-(5/4)::real) = 5/4", "(2/3::real) ^ (3::nat) = 8/27",
                    "¬((1::real)/2 = 1/3)", "(1/2::real) ≥ 1/3 ∧ 1 > (1/3::real)")

    def test_rational_operations_agree_with_fraction(self):
        values = [Fraction(0), Fraction(1), Fraction(-1), Fraction(2), Fraction(1, 2),
                  Fraction(-2, 3), Fraction(5, 6)]
        ev = C.Evaluator()
        for a, b in product(values, repeat=2):
            x, y = Real(a), Real(b)
            for t, want in [(x + y, a + b), (x - y, a - b), (x * y, a * b),
                            (x / y, a / b if b else Fraction(0))]:
                pt = ev.eval(t)
                self.assertEqual((pt.lhs, pt.rhs), (t, Real(want)))
            for t, want in [(x < y, a < b), (x <= y, a <= b)]:
                self.assertEqual(str(ev.eval(t).rhs), str(want).lower())

    def test_nat(self):
        self.proves("(7::nat) - 3 = 4 ∧ (3::nat) - 7 = 0", "(12::nat) * 12 = 144",
                    "(3::nat) < 5", "¬((3::nat) = 5)")

    def test_logic_is_lazy(self):
        # the part that has no value is not reached
        self.proves("(0::nat) = 1 ⟶ sqrt 2 = 1", "(1::nat) = 1 ∨ sqrt 2 = 1",
                    "¬((0::nat) = 1 ∧ sqrt 2 = 1)", "(if (1::nat) < 2 then 3 else sqrt 2) = 3")

    def test_bounded_quantifiers(self):
        self.proves("∀i::nat. i < 5 ⟶ i * i ≤ 16", "∀i::nat. i ≤ 5 ⟶ i * i ≤ 25",
                    "∀i::nat. i < 0 ⟶ i = 7", "∀i::nat. ∀j::nat. i < 3 ⟶ j < i ⟶ j ≤ 1",
                    "∃i::nat. i < 5 ∧ i * i = 9", "¬(∃i::nat. i * i = 7 ∧ i < 5)",
                    "¬(∀i::nat. ∀j::nat. j < 3 ⟶ i < 3 ⟶ i = j)")

    def test_sums(self):
        self.proves("sum {i. i < 4} (λi. of_nat i / 2) = (3::real)",
                    "sum {i. i < 0} (λi. of_nat i) = (0::real)",
                    "sum {i. i < 3} (λi. sum {j. j < 3} (λj. of_nat (i * j))) = (9::real)")

    def test_datatypes_and_definitions(self):
        self.proves("ereal_real (1/2) + ereal_real (1/3) = ereal_real (5/6)",
                    "ereal_bot + ereal_real 1 = ereal_bot", "¬(ereal_real 1 = ereal_bot)",
                    "¬(ereal_real 1 = ereal_real 2)", "ereal_bot < ereal_real (-5)",
                    "epow (ereal_real (1/2)) 3 = ereal_real (3/2)",
                    "bigmax 4 (λi. ereal_real (of_nat i / 3)) = ereal_real 1",
                    "bigmax 0 (λi. ereal_real 1) = ereal_bot")

    def test_matrix_witness(self):
        """A Kleene star certificate: star2 is idempotent with unit diagonal."""
        self.proves("∀i. ∀j. i < 2 ⟶ j < 2 ⟶ mul 2 star2 star2 i j = star2 i j",
                    "∀i. i < 2 ⟶ star2 i i = one")

    def test_compute_row_attribute(self):
        self.proves("mystery 4 = 5")

    def test_false_goal_names_the_values(self):
        self.refuses("∀i::nat. i < 9 ⟶ i * i < 25", "false", "i = 5", "25")
        self.refuses("(1::real)/2 = 1/3", "false")

    def test_stuck_goal_names_the_term(self):
        self.refuses("x + 1 = (2::nat)", "stuck", "variable")
        self.refuses("sqrt 2 = (1::real)", "stuck", "SOME")
        self.refuses("∀i::nat. i * 0 = 0", "stuck", "bound")

    def test_step_limit(self):
        with C.max_steps(20):
            self.refuses("∀i::nat. i < 9 ⟶ i * i < 100", "limit")
        self.proves("∀i::nat. i < 9 ⟶ i * i < 100")

    def test_long_range_and_deep_recursion(self):
        """A long range is a shallow proof; what nests too deeply is refused with a message."""
        self.proves("∀i::nat. i < 250 ⟶ i ≤ 300")
        with mock.patch.object(C.sys, "getrecursionlimit", return_value=1000):
            self.refuses("(2::real) ^ (400::nat) > 1", "limit", "nested too deeply")

    def test_a_theorem_named_like_a_definition_is_no_row(self):
        saved = theory.thy
        try:
            theory.thy = copy.deepcopy(saved)
            item = items.parse_item({"ty": "thm.ax", "name": "halve_def", "vars": {},
                                     "prop": "(7::nat) DIV 2 = 5"})
            theory.thy.unchecked_extend(item.get_extension())
            names = {row.name for rows in C.rows_for_theory().values() for row in rows}
            self.assertNotIn("halve_def", names)
        finally:
            theory.thy = saved

    def test_citations_stay_inside_the_declared_basis(self):
        for goal in ("(1::real)/2 + 1/3 = 5/6", "∀i::nat. i < 5 ⟶ i * i ≤ 16",
                     "ereal_max (ereal_real 1) ereal_bot = ereal_real 1",
                     "star2 0 1 = ereal_real (-(1/2))"):
            report = step_cites(1, "compute", C.prove(term(goal)), set())
            self.assertEqual(report.outside, [], goal)

    def test_result_is_not_reused_in_another_theory(self):
        """A goal evaluated with one theory's definitions is evaluated again in another."""
        saved = theory.thy
        try:
            for value, holds in ((1, True), (2, False)):
                basic.load_theory("sums")
                item = items.parse_item({"ty": "def", "name": "cst", "type": "nat",
                                         "prop": "cst = (%d::nat)" % value})
                theory.thy.unchecked_extend(item.get_extension())
                if holds:
                    self.proves("cst + 1 = 2")
                else:
                    self.refuses("cst + 1 = 2", "false")
        finally:
            theory.thy = saved


if __name__ == "__main__":
    unittest.main()
