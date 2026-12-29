"""Exchanging an integral with a limit, derivative or sum, principal values, and splitting rules."""

import json
import unittest

from holpy.integral import compstate, latex, norm, rules
from holpy.integral.context import Context
from holpy.integral.parser import parse_expr
from holpy.integral.tests.numeric import same_value


def context(*conds):
    ctx = Context()
    ctx.load_book("base")
    for cond in conds:
        ctx.add_condition(parse_expr(cond))
    return ctx


class ExchangeTest(unittest.TestCase):
    def checkAccepted(self, rule, cases):
        for s, *conds in cases:
            with self.subTest(s=s, conds=conds):
                e = parse_expr(s)
                self.assertNotEqual(rule.eval(e, context(*conds)), e)

    def checkRefused(self, rule, cases):
        for s, *conds in cases:
            with self.subTest(s=s, conds=conds):
                with self.assertRaises(AssertionError):
                    rule.eval(parse_expr(s), context(*conds))

    def testDerivative(self):
        self.checkAccepted(rules.DerivIntExchange(), (
            ("D b. INT x:[1,2]. x * b ^ 2",),
            ("D a. INT x:[0,oo]. exp(-a * x)", "a > 0"),
            ("D a. INT x:[0,oo]. exp(-x ^ 2) * cos(a * x)",),
            ("D a. INT x:[0,1]. x ^ a", "a > 0"),
        ))

    def testDerivativeRefused(self):
        self.checkRefused(rules.DerivIntExchange(), (
            # The value is pi / 2 for a > 0, but the integral of cos(a * x) does not converge
            ("D a. INT x:[0,oo]. sin(a * x) / x", "a > 0"),
            # Nothing is said about a, and the integral diverges for a <= 0
            ("D a. INT x:[0,oo]. exp(-a * x)",),
            # The value is pi * abs(a), without a derivative at a = 0
            ("D a. INT x:[-oo,oo]. (1 - cos(a * x)) / x ^ 2",),
        ))

    def testSum(self):
        self.checkAccepted(rules.IntSumExchange(), (
            ("INT x:[0,1]. SUM(n, 0, 5, x ^ n)",),
            ("INT x:[0,1/2]. SUM(n, 0, oo, x ^ n)",),
            ("INT x:[0,oo]. SUM(n, 1, oo, exp(-n * x) / n ^ 2)",),
        ))

    def testSumRefused(self):
        # The terms n ^ 2 * x * exp(-n * x) - (n + 1) ^ 2 * x * exp(-(n + 1) * x) add up to
        # x * exp(-x), with the integral 1. Each of their integrals is 0.
        self.checkRefused(rules.IntSumExchange(), (
            ("INT x:[0,oo]. SUM(n, 1, oo, n ^ 2 * x * exp(-n * x) - (n + 1) ^ 2 * x * exp(-(n + 1) * x))",),
        ))

    def testLimit(self):
        simp = rules.FullSimplify()
        # The integral of n * exp(-n * x) is 1 for each n > 0, and the limit of the body is 0
        for s, *conds in (("LIM {n -> oo}. INT x:[0,oo]. n * exp(-n * x)",),
                          ("LIM {a -> 0+}. INT x:[-oo,oo]. a / (x ^ 2 + a ^ 2)",),
                          ("LIM {a -> 0+}. INT x:[0,1]. a * x ^ (a - 1)",)):
            with self.subTest(s=s):
                self.assertNotEqual(str(simp.eval(parse_expr(s), context(*conds))), "0")
        e = parse_expr("LIM {a -> oo}. INT x:[0,1]. exp(-x) / a")
        self.assertEqual(str(simp.eval(e, context())), "0")


class PrincipalValueTest(unittest.TestCase):
    def testNotation(self):
        e = parse_expr("PV INT x:[0,8]. 1 / (x - 2)")
        self.assertTrue(e.is_pv_integral())
        self.assertFalse(e.is_integral())
        self.assertEqual(str(e), "PV INT x:[0,8]. 1 / (x - 2)")
        self.assertEqual(parse_expr(str(e)), e)
        self.assertNotEqual(e, parse_expr("INT x:[0,8]. 1 / (x - 2)"))
        self.assertIn(r"\mathrm{PV}", latex.convert_expr(e))

    def testSplit(self):
        """Only a principal value may be split at a point where the integral diverges."""
        rule = rules.SplitRegion(parse_expr("2"))
        with self.assertRaises(AssertionError):
            rule.eval(parse_expr("INT x:[0,8]. 1 / (x - 2)"), context())
        res = rule.eval(parse_expr("PV INT x:[0,8]. 1 / (x - 2)"), context())
        self.assertIn("LIM", str(res))
        # A singularity where the integral converges is not a problem
        e = parse_expr("INT x:[-1,1]. abs(x) ^ (-1/2)")
        self.assertNotEqual(rules.SplitRegion(parse_expr("0")).eval(e, context()), e)

    def testConvergent(self):
        """The principal value of an integral that converges is that integral."""
        res = rules.FullSimplify().eval(parse_expr("PV INT x:[0,1]. exp(x)"), context())
        self.assertNotIn("PV", str(res))

    def testOddFunction(self):
        for s, zero in (("INT x:[-1,1]. 1 / x", False), ("PV INT x:[-1,1]. 1 / x", True),
                        ("INT x:[-1,1]. x ^ 3", True), ("INT x:[-oo,oo]. x", False),
                        ("PV INT x:[-oo,oo]. x", False)):
            with self.subTest(s=s):
                e = parse_expr(s)
                self.assertEqual(norm.simp_definite_integral(e, context().get_conds()),
                                 parse_expr("0") if zero else e)

    def testNonlinearSubstitution(self):
        """The interval that is cut out is no longer symmetric after u = x ^ 2."""
        e = parse_expr("PV INT x:[0,2]. x / (x ^ 2 - 1)")
        try:
            res = rules.Substitution("u", parse_expr("x ^ 2")).eval(e, context())
        except AssertionError:
            return
        self.assertEqual(res, e)


class BoundVariableTest(unittest.TestCase):
    def testOutsideCondition(self):
        """x > 0 for a free variable x says nothing about the integration variable x."""
        e = parse_expr("INT x:[-1,1]. abs(x)")
        self.assertEqual(rules.FullSimplify().eval(e, context("x > 0")), e)

    def testUnknownOrder(self):
        """For b < 0 the variable is negative in INT x:[0,b]."""
        simp = rules.FullSimplify()
        e = parse_expr("INT x:[0,b]. log(x ^ 2)")
        self.assertEqual(simp.eval(e, context()), e)
        self.assertEqual(str(simp.eval(e, context("b > 0"))), "2 * (INT x:[0,b]. log(x))")


class LimitPowerTest(unittest.TestCase):
    def testBase(self):
        for s, res, *conds in (("LIM {n -> oo}. (1/2) ^ n", "0"), ("LIM {n -> oo}. 2 ^ n", "oo"),
                               ("LIM {n -> -oo}. (1/2) ^ n", "oo"), ("LIM {n -> -oo}. 2 ^ n", "0"),
                               ("LIM {n -> oo}. a ^ n", "0", "a > 0", "a < 1"),
                               ("LIM {n -> oo}. a ^ n", "oo", "a > 1"),
                               ("LIM {n -> oo}. a ^ n", "LIM {n -> oo}. a ^ n", "a > 0")):
            with self.subTest(s=s, conds=conds):
                self.assertEqual(str(rules.FullSimplify().eval(parse_expr(s), context(*conds))), res)


class NewRulesTest(unittest.TestCase):
    def checkValue(self, rule, cases):
        for s, env, *conds in cases:
            with self.subTest(s=s, conds=conds):
                e = parse_expr(s)
                res = rule.eval(e, context(*conds))
                self.assertNotEqual(res, e)
                self.assertTrue(same_value(e, res, env, tol=1e-6), "%s => %s" % (e, res))

    def testPolynomialDivision(self):
        rule = rules.PolynomialDivision()
        self.checkValue(rule, (
            ("INT x:[0,1]. x ^ 3 / (x + 1)", {}),
            ("INT x:[0,1]. x ^ 2 / (2 * x ^ 2 + 1)", {}),
            ("INT x:[0,1]. x ^ 4 / (x ^ 2 + 1) ^ 2", {}),
            ("INT x:[1,2]. (x + 1) * x ^ (-1)", {}),
            ("INT x:[0,1]. x ^ 2 / (a * x + 1)", {"a": 1.7}, "a > 0"),
            ("3 + INT x:[1,2]. (x ^ 2 + 1) / x", {}),
        ))
        for s in ("INT x:[0,1]. x / (x ^ 2 + 1)", "INT x:[0,1]. x ^ 2 / (a * x + 1)",
                  "INT x:[0,1]. x * sin(x)", "INT x:[0,1]. x ^ 2 * (1 + x) ^ (-1/2)"):
            with self.subTest(s=s):
                self.assertEqual(rule.eval(parse_expr(s), context()), parse_expr(s))

    def testElimAbs(self):
        rule = rules.ElimAbs()
        # With the values, since quadrature is not precise where abs has a corner
        cases = (
            ("INT x:[-1,1]. abs(x)", "1", {}),
            ("INT x:[-2,3]. abs(x ^ 2 - 1)", "28/3", {}),
            ("INT x:[-1,2]. abs(x) * abs(x - 1)", "11/6", {}),
            ("INT x:[0,2 * pi]. abs(sin(x))", "4", {}),
            ("INT x:[-1,1]. abs(x ^ 3 - x / 4)", "5/16", {}),
            ("INT x:[1/2,2]. abs(log(x))", "3/2 * log(2) - 1/2", {}),
            ("INT x:[-1,1]. abs(exp(x) - 1)", "exp(1) - 2 + exp(-1)", {}),
            ("INT x:[-1,1]. abs(abs(x) - 1/2)", "1/2", {}),
            ("INT x:[-oo,oo]. exp(-abs(x))", "2", {}),
            ("INT x:[0,1]. abs(x - a)", "(a ^ 2 + (1 - a) ^ 2) / 2", {"a": 0.3}, "a > 0", "a < 1"),
            ("INT x:[0,1]. abs(a * x)", "-a / 2", {"a": -0.7}, "a < 0"),
        )
        for s, value, env, *conds in cases:
            with self.subTest(s=s, conds=conds):
                res = rule.eval(parse_expr(s), context(*conds))
                self.assertNotIn("abs", str(res))
                self.assertTrue(same_value(res, parse_expr(value), env), str(res))

    def testElimAbsRefused(self):
        for s in ("INT x:[1,-1]. abs(x)", "INT x:[0,b]. abs(x)", "INT x:[-1,1]. abs(1 / x)",
                  "INT x:[0,pi]. abs(tan(x))", "INT x:[0,1]. abs(cos(x) - x)", "INT x:[0,1]. abs(x - a)",
                  "INT x:[-3,3]. abs(x ^ 5 - x - 1)"):
            with self.subTest(s=s):
                with self.assertRaises(AssertionError):
                    rules.ElimAbs().eval(parse_expr(s), context())

    def testExport(self):
        for rule in (rules.PolynomialDivision(), rules.ElimAbs()):
            item = json.loads(json.dumps(rule.export()))
            self.assertIs(type(compstate.parse_rule(item)), type(rule))

    def testReplacePower(self):
        for s, old, res in (("x ^ 4", "x ^ 2", "u ^ 2"), ("x ^ (-2)", "x ^ 2", "u ^ -1"),
                            ("x ^ 3", "x ^ 2", "x ^ 3"),
                            # x ^ 2 has a value for x < 0, and x ^ (1/2) has none
                            ("x ^ 2", "x ^ (1/2)", "x ^ 2")):
            with self.subTest(s=s, old=old):
                self.assertEqual(parse_expr(s).replace(parse_expr(old), parse_expr("u")), parse_expr(res))


if __name__ == "__main__":
    unittest.main()
