"""``real_poly_cert``: replayed plans, refused plans, and the search that writes them."""

import unittest

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.kernel.term import false
from holpy.logic import context
from holpy.macros import polyarith as PA
from holpy.syntax import parser

VARS = {"x": "real", "y": "real", "z": "real"}


class PolyCertTest(unittest.TestCase):
    def setUp(self) -> None:
        context.set_context("real", vars=VARS)

    def cert(self, plan: str, goal: str, *facts: str) -> ProofTerm:
        pts = [ProofTerm.assume(parser.parse_term(h)) for h in facts]
        pt = ProofTerm("real_poly_cert", (plan, parser.parse_term(goal)), pts)
        rpt = ProofReport()
        pt.check(rpt=rpt)
        self.assertEqual(pt.prop, parser.parse_term(goal))
        self.assertEqual(rpt.macros_eval, set())  # expanded, not evaluated
        self.assertEqual(set(pt.hyps), {p.prop for p in pts})
        return pt

    def test_products_of_facts(self) -> None:
        self.cert("1:0*1 1:2", "0 <= x * y", "0 <= x", "0 <= y")
        self.cert("1:0 1:1*2", "false", "x * y < 0", "0 <= x", "0 <= y")

    def test_equation_counts_as_two_facts(self) -> None:
        # x = y gives 0 <= y - x (0) and 0 <= x - y (1); y is not below x (2)
        self.cert("1:0 1:2", "x <= y", "x = y")
        self.cert("1:1 1:2", "y <= x", "x = y")

    def test_negated_goals(self) -> None:
        self.cert("1:0 1:1", "~(x <= y)", "y < x")
        self.cert("1:0 1:1", "~(x = y)", "y < x")

    def test_compound_atoms_and_powers(self) -> None:
        self.cert("1:0*0 1:1", "0 <= (1 / x) ^ (2::nat)", "0 <= 1 / x")

    def test_rational_coefficients(self) -> None:
        """A division by a positive numeral is a coefficient, also inside a product, and the
        plan's multipliers are those of the facts as they are written."""
        self.cert("1:0", "3 / 2 <= (1::real) + 1 / 2")
        self.cert("2:0 1:2", "x <= y + 2 * z", "(x - y) / 2 = z")
        self.cert("1:0 2:1", "x / 3 * (7 * y / 2) <= 5 / 2 + x * y", "x * y / 3 <= 5 / 7")
        self.cert("1:0 1:1", "(x / 2 - y / 3) ^ (2::nat) <= z",
                  "x * x / 4 - x * y / 3 + y * y / 9 <= z")
        self.cert("1:0*1 1:2", "0 <= x / 2 * y / 3", "0 <= x", "0 <= y / 6")

    def test_search_finds_rational_plans(self) -> None:
        for goal, facts in (("3 / 2 <= (1::real) + 1 / 2", ()),
                            ("x <= y + 2 * z", ("(x - y) / 2 = z",)),
                            ("(x - y) / 2 <= z * y", ("x = y + 2 * z * y",)),
                            ("x / 3 * (7 * y / 2) <= 5 / 2 + x * y", ("x * y / 3 <= 5 / 7",)),
                            ("x / 2 * (1 / y) / 3 <= z", ("x * (1 / y) <= 6 * z",))):
            pts = [ProofTerm.assume(parser.parse_term(h)) for h in facts]
            with self.subTest(goal=goal):
                PA.prove_by_plan(parser.parse_term(goal), pts).check(rpt=ProofReport())

    def test_wrong_plans_fail(self) -> None:
        for plan, goal, facts in (
                ("1:0 1:1", "0 <= x * y", ("0 <= x", "0 <= y")),  # does not cancel
                ("1:0 1:1", "y <= x", ("x <= y",)),  # false claim
                ("1:7", "x <= y", ("x <= y",)),  # no such fact
                ("", "x <= y", ("x <= y",)), ("0:0", "x <= y", ("x <= y",)),
                ("-1:0", "x <= y", ("x <= y",)), ("1:0+1", "x <= y", ("x <= y",)),
                ("1:0", "x = y", ("x = y",))):  # equations are not proved
            with self.assertRaises(Exception, msg=(plan, goal)):
                self.cert(plan, goal, *facts)

    def test_search_cites_only_the_facts_it_needs(self) -> None:
        facts = [ProofTerm.assume(parser.parse_term(h)) for h in ("z <= x", "0 <= x", "z < 5",
                                                                  "0 <= y")]
        pt = PA.prove_by_plan(parser.parse_term("0 <= x * y"), facts,
                              [(i, j) for i in range(5) for j in range(i, 5)])
        self.assertEqual([p.prop for p in pt.prevs], [facts[1].prop, facts[3].prop])
        pt.check(rpt=ProofReport())

    def test_assume_last_moves_the_negated_goal(self) -> None:
        goal = parser.parse_term("0 <= x * y")
        neg = ProofTerm.assume(PA.negated(goal))
        eq, hx, hy = (ProofTerm.assume(parser.parse_term(h)) for h in ("y = z", "0 <= x", "0 <= z"))
        # sign facts: 0 the negated goal, 1 and 2 the equation, 3 x, 4 z
        bot = ProofTerm("real_poly_cert", ("1:0 1:3*4 1:2*3", false), [neg, eq, hx, hy])
        pt = PA.assume_last(bot, goal)
        self.assertEqual(pt.prop, goal)
        self.assertEqual(pt.prevs, [eq, hx, hy])
        self.assertNotIn(neg.prop, pt.hyps)
        pt.check(rpt=ProofReport())

    def test_plan_text(self) -> None:
        plan = [(1, 0, 1), (12, 3, None)]
        self.assertEqual(PA.print_plan(plan), "1:0*1 12:3")
        self.assertEqual(PA.parse_plan("1:0*1 12:3"), plan)


if __name__ == "__main__":
    unittest.main()
