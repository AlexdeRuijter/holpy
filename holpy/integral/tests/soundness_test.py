"""Rules that once gave a wrong value or accepted a condition that does not hold."""

import unittest

from holpy.integral import rules
from holpy.integral.conditions import Conditions
from holpy.integral.context import Context
from holpy.integral.expr import Var
from holpy.integral.interval import Interval, get_bounds_for_expr
from holpy.integral.parser import parse_expr, parse_interval
from holpy.integral.poly import normalize
from holpy.integral.tests.numeric import same_value


def base_context(*conds):
    ctx = Context()
    ctx.load_book("base")
    for cond in conds:
        ctx.add_condition(parse_expr(cond))
    return ctx


class NormalizeSoundnessTest(unittest.TestCase):
    def checkValue(self, s, env=None, conds=()):
        with self.subTest(s=s, env=env):
            e = parse_expr(s)
            res = normalize(e, Conditions([parse_expr(c) for c in conds]))
            self.assertTrue(same_value(e, res, env), "%s => %s" % (e, res))

    def testRootOfNegativeCoefficient(self):
        # The coefficient was dropped: (-2 * x) ^ (1/2) became (-x) ^ (1/2)
        self.checkValue("(-2 * x) ^ (1/2)", {"x": -1.3})
        self.checkValue("(-3 * x * y) ^ (3/2)", {"x": -1.3, "y": 0.7})
        self.checkValue("(-2 * x ^ 3) ^ (1/2)", {"x": -1.3})

    def testLogOfPower(self):
        self.checkValue("log(exp(pi) ^ 2)")
        # log(x ^ 2) = 2 * log(x) only where x is not negative
        self.checkValue("log(x ^ 2)", {"x": -1.3})
        self.checkValue("log(x ^ 2)", {"x": 1.3}, ["x > 0"])
        self.checkValue("log(x ^ 3)", {"x": 1.3})

    def testInverseOfPeriodic(self):
        # atan(tan(x)) = x only between -pi / 2 and pi / 2
        self.checkValue("atan(tan(x))", {"x": 2.5})
        self.checkValue("acot(cot(x))", {"x": 4.0})
        conds = Conditions([parse_expr("x > -1"), parse_expr("x < 1")])
        self.assertEqual(str(normalize(parse_expr("atan(tan(x))"), conds)), "x")

    def testTrigOfMultipleOfPi(self):
        for func in ("sin", "cos", "tan", "cot", "sec", "csc"):
            for n in range(-19, 20):
                if n % 7 != 0:
                    self.checkValue("%s(%d * pi / 7)" % (func, n))


class ConditionsSoundnessTest(unittest.TestCase):
    def testNonzero(self):
        test_data = [
            ("x - 1", "x != 1", True),
            ("2 * x - 2", "x != 1", True),
            ("x ^ 2 - 1", "x != 1", False),  # 0 at x = -1
            ("b ^ 2 - x ^ 2", "b != x", False),  # 0 at x = -b
            ("log(x)", "x > 1", True),
            ("log(x)", "x > 0", False),  # 0 at x = 1
        ]
        for s, cond, res in test_data:
            with self.subTest(s=s):
                conds = Conditions([parse_expr(cond)])
                self.assertEqual(conds.is_nonzero(parse_expr(s)), res)

    def testAbsCondition(self):
        e, interval = Interval.from_condition(parse_expr("abs(x) <= 2"))
        self.assertEqual((str(e), str(interval)), ("x", "[-2, 2]"))

    def testBounds(self):
        """The interval found for an expression contains every value it takes."""
        test_data = [
            ("x * y", "[0, 1)", "(-1, 2)", "(-1, 2)"),
            ("x * y", "[0, 1]", "(0, oo)", "[0, oo)"),
            ("1 / x", "(-1, 2)", None, "(-oo, oo)"),
            ("x ^ 2", "(-3, 2)", None, "[0, 9)"),
            ("x ^ 4", "(-3, -2)", None, "(16, 81)"),
            ("x ^ 3", "(-3, 2)", None, "(-27, 8)"),
            ("x ^ y", "(1/2, 2)", "(1, 2)", "(1/4, 4)"),
        ]
        for s, x, y, res in test_data:
            with self.subTest(s=s, x=x, y=y):
                var_range = {Var("x"): parse_interval(x)}
                if y is not None:
                    var_range[Var("y")] = parse_interval(y)
                bounds = get_bounds_for_expr(parse_expr(s), var_range)
                self.assertEqual(str(bounds), res)


class RulesSoundnessTest(unittest.TestCase):
    def testIdentityConditions(self):
        """An identity is used only where its conditions hold."""
        indef = rules.DefiniteIntegralIdentity()
        for s in ("INT x:[1,2]. x ^ (-1)", "INT x:[1,2]. 1 / x", "INT x:[1,2]. 1 / x ^ 3"):
            with self.subTest(s=s):
                e = parse_expr(s)
                res = indef.eval(e, base_context())
                self.assertNotEqual(res, e)
                self.assertTrue(same_value(e, res))
        # The antiderivative of x ^ n divides by n + 1
        e = parse_expr("INT x:[1,2]. x ^ n")
        self.assertEqual(indef.eval(e, base_context()), e)
        res = indef.eval(e, base_context("n != -1"))
        self.assertTrue(same_value(e, res, {"n": 1.7}))

    def testProductOfSines(self):
        source, target = "sin(a) * sin(b)", "1/2 * (cos(a - b) - cos(a + b))"
        res = rules.ApplyIdentity(source, target).eval(parse_expr(source), base_context())
        self.assertTrue(same_value(parse_expr(source), res, {"a": 0.7, "b": 1.9}))
        with self.assertRaises(AssertionError):
            rules.ApplyIdentity(source, "-(%s)" % target).eval(parse_expr(source), base_context())

    def testSubstitutionBranch(self):
        """x ^ 2 = u has the solutions sqrt(u) and -sqrt(u); the one used must be x on the range."""
        for s, subst in (("INT x:[-1,0]. x ^ 2 * exp(x)", "x ^ 2"),
                         ("INT x:[-1,1]. x ^ 2", "x ^ 2"),
                         ("INT x:[0,pi]. x * sin(x)", "sin(x)")):
            with self.subTest(s=s):
                rule = rules.Substitution("u", parse_expr(subst))
                with self.assertRaises(AssertionError):
                    rule.eval(parse_expr(s), base_context())
        e = parse_expr("INT x:[-3,-1]. x ^ 2 * exp(x ^ 3)")
        res = rules.Substitution("u", parse_expr("x ^ 3")).eval(e, base_context())
        self.assertTrue(same_value(e, res))

    def testDerivIntExchange(self):
        e = parse_expr("D b. INT x:[1,2]. x * b ^ 2")
        res = rules.DerivIntExchange().eval(e, base_context())
        self.assertTrue(same_value(e, res, {"b": 1.3}, tol=1e-6))

    def testElimInfIntervalNegative(self):
        """An upper limit -oo is approached from above."""
        e = parse_expr("INT x:[3,-oo]. exp(x)")
        res = rules.ElimInfInterval().eval(e, base_context())
        self.assertEqual(str(res), "LIM {t -> -oo}. INT x:[3,t]. exp(x)")


if __name__ == "__main__":
    unittest.main()
