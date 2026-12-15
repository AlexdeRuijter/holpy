"""Premise discharge: index bounds by linear arithmetic from the comparisons in scope."""

from __future__ import annotations

import unittest

from holpy.kernel import theory
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.logic import basic, context
from holpy.logic.pyproof.discharge import DEPTH, _Discharge, linear_bound, linear_bound_from
from holpy.syntax import parser


class _Search(_Discharge):
    def __init__(self) -> None:
        self.uses = []


def _checked(pt: ProofTerm):
    return theory.check_proof(pt.export(), rpt=ProofReport(), no_gaps=True)


class LinearBoundTest(unittest.TestCase):
    def setUp(self) -> None:
        basic.load_theory("real")
        self.ctx = context.fresh_context(vars={"i": "nat", "j": "nat", "n": "nat", "x": "real", "y": "real",
                                               "P": "nat => bool"})
        self.ctx.__enter__()

    def tearDown(self) -> None:
        self.ctx.__exit__(None, None, None)

    def fact(self, s: str) -> ProofTerm:
        return ProofTerm.assume(parser.parse_term(s))

    def test_index_bound_follows_from_the_comparisons_in_scope(self) -> None:
        facts = [self.fact("j + 1 < n"), self.fact("i <= j"), self.fact("P i")]
        pt = linear_bound(parser.parse_term("i < n"), facts)
        self.assertIsNotNone(pt)
        self.assertEqual(_checked(pt).prop, parser.parse_term("i < n"))

    def test_stored_step_names_only_the_facts_it_uses(self) -> None:
        facts = [self.fact("j + 1 < n"), self.fact("i <= j"), self.fact("n <= 100"), self.fact("0 < j")]
        goal = parser.parse_term("i < n")
        pt, used = linear_bound_from(goal, facts)
        self.assertEqual([f.prop for f in used], [facts[0].prop, facts[1].prop])
        self.assertEqual(set(pt.hyps), {f.prop for f in used})
        rpt = ProofReport()
        self.assertEqual(theory.check_proof(pt.export(), rpt=rpt, no_gaps=True).prop, goal)
        self.assertEqual(rpt.macros_eval, set())  # expanded by the kernel, nothing trusted
        # the step is in the stored proof as a named macro step over those two facts
        steps = [it for it in pt.export().items if "linarith" in it.rule]
        self.assertTrue(steps)

    def test_premise_proved_by_arithmetic_is_reported_like_an_auto_step(self) -> None:
        inv = self.fact("!k. k < n --> P k")
        search = _Search()
        search.auto_steps, search.step_line = [], 7
        pt = search.discharge(parser.parse_term("P i"), [inv, self.fact("i + 2 <= n"), self.fact("j < n")],
                              DEPTH, [])
        self.assertIsNotNone(pt)
        bound = parser.parse_term("i + 2 <= n")
        self.assertIn(f"{parser.parse_term('i < n')} by linear arithmetic from {bound}", search.uses)
        self.assertEqual(search.auto_steps, [(7, "linarith (premise)")])

    def test_real_comparison(self) -> None:
        pt = linear_bound(parser.parse_term("x < y + 1"), [self.fact("x <= y")])
        self.assertEqual(_checked(pt).prop, parser.parse_term("x < y + 1"))

    def test_no_proof_and_other_goals_give_none(self) -> None:
        self.assertIsNone(linear_bound(parser.parse_term("i < n"), [self.fact("i <= n")]))
        self.assertIsNone(linear_bound(parser.parse_term("P i"), [self.fact("i < n")]))

    def test_discharge_instantiates_a_guarded_fact_with_a_derived_bound(self) -> None:
        inv = self.fact("!k. k < n --> P k")
        search, trace = _Search(), []
        # `i < n` is not a fact in scope; it follows from `i + 2 <= n`
        pt = search.discharge(parser.parse_term("P i"), [inv, self.fact("i + 2 <= n")], DEPTH, trace)
        self.assertIsNotNone(pt, trace)
        self.assertEqual(_checked(pt).prop, parser.parse_term("P i"))
        self.assertTrue(any("linear arithmetic" in u for u in search.uses))
        # without a bound in scope the premise is reported, not proved
        trace = []
        self.assertIsNone(_Search().discharge(parser.parse_term("P i"), [inv], DEPTH, trace))
        self.assertTrue(any("i < n" in line for line in trace))


if __name__ == "__main__":
    unittest.main()
