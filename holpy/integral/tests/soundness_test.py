"""Rules that once gave a wrong value or accepted a condition that does not hold."""

import unittest

from holpy.integral import compstate, rules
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

    def testInteger(self):
        conds = Conditions([parse_expr("isInt(n)")])
        for s, res in (("n", True), ("2 * n + 1", True), ("-n - 3", True), ("n / 2", False), ("x", False)):
            with self.subTest(s=s):
                self.assertEqual(conds.is_integer(parse_expr(s)), res)

    def testBoundsOfFunctions(self):
        test_data = [
            ("sqrt(x)", "[-1, 4]", "[0, 2]"),  # 0 is reached at x = 0
            ("log(x)", "[0, 1]", "(-oo, 0]"),
            ("cos(x)", "(-pi/2, pi/2)", "(0, 1]"),
            ("cos(x)", "[0, pi/2]", "[0, 1]"),
            ("tan(x)", "[0, pi/2)", "[0, oo)"),
            ("tan(x)", "[0, pi]", "(-oo, oo)"),
        ]
        for s, x, expected in test_data:
            with self.subTest(s=s, x=x):
                self.assertEqual(str(get_bounds_for_expr(parse_expr(s), {Var("x"): parse_interval(x)})), expected)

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

    def testIntegralAcrossSingularity(self):
        """The antiderivative needs a value everywhere between the bounds."""
        rule = rules.DefiniteIntegralIdentity()
        # All of these diverge, or it is not known that they do not
        for s, *conds in (("INT x:[-1,1]. 1 / x ^ 2",), ("INT x:[-1,1]. 1 / x",),
                          ("INT x:[-1,1]. 1 / x ^ 2", "x != 0"),
                          ("INT x:[0,pi]. sec(x) ^ 2",), ("INT x:[a,b]. 1 / x", "a > 0"),
                          ("INT x:[-oo,oo]. 1 / x ^ 2",)):
            with self.subTest(s=s, conds=conds):
                e = parse_expr(s)
                self.assertEqual(rule.eval(e, base_context(*conds)), e)
        for s, env, *conds in (("INT x:[-2,-1]. 1 / x", {}), ("INT x:[a,b]. 1 / x", {"a": 1.3, "b": 2.7}, "a > 0", "b > 0"),
                               ("INT x:[0,pi/4]. sec(x) ^ 2", {}), ("INT x:[1,oo]. 1 / x ^ 2", {}),
                               ("INT x:[0,1]. x ^ (-1/2)", {})):  # improper at a bound
            with self.subTest(s=s, conds=conds):
                e = parse_expr(s)
                ctx = base_context(*conds)
                res = rule.eval(e, ctx)
                self.assertNotEqual(res, e)
                self.assertTrue(same_value(e, rules.FullSimplify().eval(res, ctx), env))

    def testLHopital(self):
        rule = rules.LHopital()
        for s in ("LIM {x -> 0}. (x + 1) / (x + 2)", "LIM {x -> oo}. (1 + 1 / x) / (2 + 1 / x)",
                  "LIM {x -> 0}. x / (x + 1)"):
            with self.subTest(s=s), self.assertRaises(AssertionError):
                rule.eval(parse_expr(s), base_context())
        for s, expected in (("LIM {x -> 0}. sin(x) / x", "1"), ("LIM {x -> oo}. log(x) / x", "0"),
                            ("LIM {x -> 0 +}. log(x) / (1 / x)", "0")):
            with self.subTest(s=s):
                res = rule.eval(parse_expr(s), base_context())
                self.assertEqual(str(rules.FullSimplify().eval(res, base_context())), expected)

    def testSeriesConvergence(self):
        rule = rules.SeriesExpansionIdentity()
        for s in ("atan(3)", "log(1 + 5)", "atan(x)"):
            with self.subTest(s=s), self.assertRaises(AssertionError):
                rule.eval(parse_expr(s), base_context())
        res = rule.eval(parse_expr("atan(x)"), base_context("abs(x) < 1"))
        self.assertTrue(same_value(parse_expr("atan(x)"), res, {"x": 0.4}))

    def testApplyIdentityConditions(self):
        """Both sides must have a value, and the conditions of the identity must hold."""
        test_data = [
            ("log(x * y)", "log(x) + log(y)", ["x > 0", "y > 0"]),
            ("(x * y) ^ (1/2)", "x ^ (1/2) * y ^ (1/2)", ["x > 0", "y > 0"]),
            ("x ^ 2 ^ (1/2)", "x ^ (2 * (1/2))", ["x >= 0"]),
            ("atan(x ^ -1)", "pi/2 - atan(x)", ["x > 0"]),
            ("Gamma(x)", "factorial(x - 1)", ["x > 0"]),
        ]
        for source, target, conds in test_data:
            with self.subTest(source=source):
                rule = rules.ApplyIdentity(source, target)
                with self.assertRaises(AssertionError):
                    rule.eval(parse_expr(source), base_context())
                res = rule.eval(parse_expr(source), base_context(*conds))
                self.assertTrue(same_value(parse_expr(source), res, {"x": 1.3, "y": 0.7}))

    def testLemmaConditions(self):
        eq = parse_expr("f(a) = a")
        rule = rules.ApplyEquation(eq)
        for cond, term, holds in (("a > 0", "f(2)", True), ("a > 0", "f(-2)", False), ("a > 0", "f(b)", False)):
            with self.subTest(term=term):
                ctx = base_context()
                ctx.add_lemma(eq, Conditions([parse_expr(cond)]))
                if holds:
                    self.assertEqual(str(rule.eval(parse_expr(term), ctx)), "2")
                else:
                    with self.assertRaises(AssertionError):
                        rule.eval(parse_expr(term), ctx)

    def testFiniteLimit(self):
        """The limit is the value at the point only if there is one: 0 * oo and 0 ^ 0 are not."""
        rule = rules.FullSimplify()
        # The limits are 1, oo, 1 and 1
        for s in ("LIM {x -> 0}. x * cot(x)", "LIM {x -> 0 +}. x * exp(log(x) ^ 2)",
                  "LIM {x -> pi/2}. cos(x) * tan(x)", "LIM {x -> 0 +}. x ^ x"):
            with self.subTest(s=s):
                self.assertTrue(rule.eval(parse_expr(s), base_context()).is_limit())
        for s, expected in (("LIM {x -> 0}. x / x", "1"), ("LIM {x -> 0 -}. x + 2", "2"),
                            ("LIM {x -> 1}. log(x) + x ^ 2", "1")):
            with self.subTest(s=s):
                self.assertEqual(str(rule.eval(parse_expr(s), base_context())), expected)

    def testUnknownFunctionValue(self):
        """f(0) has no known value, so f(0) > 0 is not a bound on numbers."""
        self.assertFalse(parse_expr("f(0)").is_evaluable())
        self.assertFalse(Conditions().check_condition(parse_expr("f(0) > 0")))

    def testOneSidedLimitKept(self):
        e = parse_expr("LIM {x -> 0 +}. 2 * (1 / x)")
        for rule in (rules.OnSubterm(rules.Simplify()), rules.Linearity()):
            with self.subTest(rule=str(rule)):
                self.assertIn("0 +", str(rule.eval(e, base_context())))


class GoalSoundnessTest(unittest.TestCase):
    def testWellformed(self):
        """Parts without a value are found inside functions and powers too."""
        test_data = [
            ("exp(1 / x)", "x != 0"), ("sin(log(x))", "x > 0"), ("x ^ (1/2)", "x >= 0"),
            ("x ^ (-1/2)", "x > 0"), ("x ^ (-2)", "x != 0"), ("asin(x)", "abs(x) <= 1"),
            ("tan(x)", "cos(x) != 0"), ("sqrt(x) + exp(1 / y)", "x >= 0", "y != 0"),
            ("x ^ y", "x > 0"), ("SUM(n, 0, oo, 1 / x ^ n)", "x != 0"),
        ]
        for s, *conds in test_data:
            with self.subTest(s=s):
                e = parse_expr(s)
                ok, bad_parts = rules.check_wellformed(e, Conditions())
                self.assertFalse(ok)
                self.assertTrue(bad_parts)
                self.assertTrue(rules.check_wellformed(e, Conditions([parse_expr(c) for c in conds]))[0])
        for s in ("x ^ (1/3)", "x ^ 2", "SUM(n, 0, oo, x ^ n)", "(-1) ^ n", "INT x:[0,1]. 1 / x"):
            with self.subTest(s=s):
                self.assertTrue(rules.check_wellformed(parse_expr(s), Conditions())[0])

    def testRewriteGoalConditions(self):
        """An equation that is known for x > 0 does not prove the same equation for every x."""
        file = compstate.CompFile("base", "standard")
        begin = file.add_goal("sqrt(x) ^ 2 = x", conds=["x > 0"])
        for conds, finished in (([], False), (["x > 0"], True), (["x > 1"], True)):
            with self.subTest(conds=conds):
                proof = file.add_goal("sqrt(x) ^ 2 = x", conds=conds).proof_by_rewrite_goal(begin=begin)
                self.assertEqual(proof.is_finished(), finished)


if __name__ == "__main__":
    unittest.main()
