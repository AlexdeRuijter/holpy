"""Unit test for inequality module."""

import unittest

from holpy.kernel.type import RealType
from holpy.kernel import term
from holpy.kernel.proofterm import ProofTerm, TacticException
from holpy.logic import context
from holpy.data import set as hol_set
from holpy.data import nat
from holpy.integral.parser import parse_expr, parse_interval
from holpy.integral import inequality
# Registers the sin/cos/log/exp normalisations that tighten the bounds below.
from holpy.integral import proof  # noqa: F401
from holpy.integral.convert import expr_to_holpy
from holpy.integral.inequality import get_bounds_proof, interval_to_holpy, IntervalInequalityMacro
from holpy.syntax import parser


class InequalityTest(unittest.TestCase):
    def testParity(self):
        context.set_context('interval_arith')
        test_data = [0,1,2,3,10,11]
        for n in test_data:
            if n % 2 == 0:
                self.assertEqual(inequality.nat_as_even(n).prop, nat.even(term.Nat(n)))
            else:
                self.assertEqual(inequality.nat_as_odd(n).prop, nat.odd(term.Nat(n)))

    def testGetBoundsProof(self):
        test_data = [
            ("x + 3", "[0, 1]", "[3, 4]"),
            ("x + 3", "(0, 1)", "(3, 4)"),
            ("3 + x", "(0, 1)", "(3, 4)"),
            ("x + x", "(0, 1)", "(0, 2)"),
            ("-x", "[0, 2]", "[-2, 0]"),
            ("-x", "(1, 3)", "(-3, -1)"),
            ("-x", "(-1, 1)", "(-1, 1)"),
            ("x - 3", "[0, 1]", "[-3, -2]"),
            ("3 - x", "(0, 1)", "(2, 3)"),
            ("2 * x", "[0, 1]", "[0, 2]"),
            ("1 / x", "[1, 2]", "[1/2, 1]"),
            ("x ^ 2", "[1, 2]", "[1, 4]"),
            ("x ^ 2", "(-1, 0)", "(0, 1)"),
            ("x ^ 3", "(-1, 0)", "(-1, 0)"),
            ("sin(x)", "(0, pi/2)", "(0, 1)"),
            ("sin(x)", "(-pi/2, 0)", "(-1, 0)"),
            ("cos(x)", "(0, pi/2)", "(0, 1)"),
            ("cos(x)", "(-pi/2, pi/2)", "(0, 1]"),
            ("x ^ (1/2)", "(0, 4)", "(0, 2)"),
            ("log(x)", "(1, exp(2))", "(0, 2)"),
        ]

        context.set_context('interval_arith')
        for s, i1, i2 in test_data:
            t = expr_to_holpy(parse_expr(s))
            cond = hol_set.mk_mem(term.Var('x', RealType), interval_to_holpy(parse_interval(i1)))
            var_range = {'x': ProofTerm.assume(cond)}
            res = hol_set.mk_mem(t, interval_to_holpy(parse_interval(i2)))
            pt = get_bounds_proof(t, var_range)
            self.assertEqual(pt.prop, res)

    def testIntervalUnionSubset(self):
        test_data = [
            ("[0, 1]", "[0, 1]", "[0, 1]"),
        ]

        context.set_context('interval_arith')
        for i1, i2, res in test_data:
            i1 = interval_to_holpy(parse_interval(i1))
            i2 = interval_to_holpy(parse_interval(i2))
            res = interval_to_holpy(parse_interval(res))
            pt = inequality.interval_union_subset(hol_set.mk_union(i1, i2))
            self.assertEqual(pt.prop, hol_set.mk_subset(hol_set.mk_union(i1, i2), res))

    def testGetBoundsProofSplit(self):
        test_data = [
            ("x ^ 2", "[-1, 1]", "[0, 1]"),
            ("x ^ 2", "(-1, 1)", "[0, 1)"),
            ("2 + -1 * x ^ 2", "(-1, 1)", "(1, 2]"),
        ]

        context.set_context('interval_arith')
        for s, i1, i2 in test_data:
            t = expr_to_holpy(parse_expr(s))
            cond = hol_set.mk_mem(term.Var('x', RealType), interval_to_holpy(parse_interval(i1)))
            var_range = {'x': ProofTerm.assume(cond)}
            res = hol_set.mk_mem(t, interval_to_holpy(parse_interval(i2)))
            pt = get_bounds_proof(t, var_range)
            self.assertEqual(pt.prop, res)

    def checkMemBounds(self, test_data):
        """Check the interval found for each term, given intervals for x and y."""
        context.set_context('interval_arith', vars={'x': 'real', 'y': 'real'})
        for s, conds, res in test_data:
            with self.subTest(s, conds=conds):
                assms = [ProofTerm.assume(parser.parse_term(cond)) for cond in conds]
                var_range = {assm.prop.arg1.name: assm for assm in assms}
                pt = get_bounds_proof(parser.parse_term(s), var_range)
                self.assertEqual(pt.prop, parser.parse_term("(%s) Mem %s" % (s, res)))

    def testGetBoundsProofBoundary(self):
        """The factor or exponent 0 collapses an interval to one point, so the
        result must not be an open interval."""
        self.checkMemBounds([
            ("0 * x", ["x Mem real_open_interval 1 2"], "real_closed_interval 0 0"),
            ("0 * x", ["x Mem real_lopen_interval 1 2"], "real_closed_interval 0 0"),
            ("0 * x", ["x Mem real_ropen_interval 1 2"], "real_closed_interval 0 0"),
            ("x ^ (0::nat)", ["x Mem real_open_interval 1 2"], "real_closed_interval 1 1"),
            ("x ^ (0::nat)", ["x Mem real_lopen_interval 1 2"], "real_closed_interval 1 1"),
            ("x ^ (0::nat)", ["x Mem real_ropen_interval 1 2"], "real_closed_interval 1 1"),
            ("x ^ (0::nat)", ["x Mem real_open_interval (-2) (-1)"], "real_closed_interval 1 1"),
            ("x ^ (0::nat)", ["x Mem real_open_interval (-1) 1"], "real_closed_interval 1 1"),
            ("x ^ (0::real)", ["x Mem real_open_interval 1 2"], "real_closed_interval 1 1"),
            # x = 1, y = 0 gives 0, so the lower bound is attained
            ("x * y", ["x Mem real_lopen_interval 0 1", "y Mem real_ropen_interval 0 1"],
             "real_ropen_interval 0 1"),
        ])

    def testGetBoundsProofPositive(self):
        """Away from the boundary values the bounds stay strict."""
        self.checkMemBounds([
            ("2 * x", ["x Mem real_open_interval 1 2"], "real_open_interval 2 4"),
            ("2 * x", ["x Mem real_lopen_interval 1 2"], "real_lopen_interval 2 4"),
            ("2 * x", ["x Mem real_ropen_interval 1 2"], "real_ropen_interval 2 4"),
            ("x ^ (2::nat)", ["x Mem real_open_interval 1 2"], "real_open_interval 1 4"),
            ("x ^ (2::nat)", ["x Mem real_lopen_interval 1 2"], "real_lopen_interval 1 4"),
            ("x ^ (2::nat)", ["x Mem real_ropen_interval 1 2"], "real_ropen_interval 1 4"),
            ("x ^ (2::nat)", ["x Mem real_open_interval (-2) (-1)"], "real_open_interval 1 4"),
            ("x ^ (1 / 2)", ["x Mem real_open_interval 0 4"], "real_open_interval 0 2"),
            ("x ^ (-(1::real))", ["x Mem real_open_interval 1 2"], "real_open_interval (1 / 2) 1"),
            ("x ^ (-(1::real))", ["x Mem real_lopen_interval 1 2"], "real_ropen_interval (1 / 2) 1"),
            ("log x", ["x Mem real_open_interval 1 (exp 2)"], "real_open_interval 0 2"),
            ("x * y", ["x Mem real_lopen_interval 0 1", "y Mem real_ropen_interval 1 2"],
             "real_open_interval 0 2"),
        ])

    def testGetBoundsProofUnbounded(self):
        """log x and x ^ p with p < 0 are unbounded near 0, so no interval is returned."""
        test_data = [
            ("log x", "x Mem real_open_interval 0 1"),
            ("x ^ (-(1::real))", "x Mem real_open_interval 0 1"),
            ("x ^ (-(1::real))", "x Mem real_lopen_interval 0 1"),
        ]

        context.set_context('interval_arith', vars={'x': 'real'})
        for s, cond in test_data:
            with self.subTest(s, cond=cond):
                var_range = {'x': ProofTerm.assume(parser.parse_term(cond))}
                with self.assertRaises(TacticException):
                    get_bounds_proof(parser.parse_term(s), var_range)

    def testInequalityMacro(self):
        test_data = [
            ("x < 2", "x Mem real_closed_interval 0 1"),
            ("x > 0", "x Mem real_closed_interval 1 2"),
            ("-1 + x >= 0", "x Mem real_closed_interval 1 2"),
            ("1 + -(x ^ (2::nat)) > 0", "x Mem real_open_interval (1 / 2 * 2 ^ (1 / 2)) 1"),
            ("1 + x > 0", "x Mem real_open_interval (-1 / 2) (1 / 2)"),
        ]

        context.set_context('interval_arith', vars={'x': 'real'})
        macro = IntervalInequalityMacro()
        for goal, cond in test_data:
            goal = parser.parse_term(goal)
            cond = parser.parse_term(cond)
            pt = macro.get_proof_term(goal, [ProofTerm.assume(cond)])
            self.assertEqual(pt.prop, goal)


if __name__ == "__main__":
    unittest.main()
