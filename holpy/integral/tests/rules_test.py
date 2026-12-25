"""Unit test for rules."""

import unittest
from fractions import Fraction

from holpy.integral import parser, context
from holpy.integral.expr import Const
from holpy.integral.parser import parse_expr
from holpy.integral.poly import normalize
from holpy.integral import rules
from holpy.integral.context import Context
from holpy.integral.tests.numeric import same_value

# Values used to compare expressions numerically
VALUES = {"a": 1.3, "b": 2.7, "c": 1.9, "k": 3, "n": 2, "u": 0.3, "x": 0.7, "y": 0.4, "z": 0.6}


def base_context(*conds):
    ctx = Context()
    ctx.load_book('base')
    for cond in conds:
        ctx.add_condition(parse_expr(cond))
    return ctx


class RulesTest(unittest.TestCase):
    def checkRule(self, rule, s, expected, *conds):
        """Under conds, the rule gives exactly the printed result, with the value of the input."""
        with self.subTest(s=s):
            e = parse_expr(s)
            res = rule.eval(e, base_context(*conds))
            self.assertEqual(str(res), expected)
            self.assertTrue(same_value(e, res, VALUES))

    def evalSteps(self, s, *steps):
        """Apply the rules in order, checking that no step changes the value."""
        e = parse_expr(s)
        for rule in steps:
            res = rule.eval(e, base_context())
            self.assertTrue(same_value(e, res, VALUES), "%s: %s => %s" % (rule, e, res))
            e = res
        return e

    def testIndefiniteIntegralIdentity(self):
        test_data = [
            ("INT x. x ^ -1", 'log(abs(x)) + SKOLEM_CONST(C)'),
            ("INT x [a, y]. a / (1 + y^2)", "a / (1 + y ^ 2) * (1 * x) + SKOLEM_FUNC(C(a, y))"),
        ]

        ctx = Context()
        ctx.load_book('base')
        for s, res in test_data:
            e = parse_expr(s)
            e = rules.IndefiniteIntegralIdentity().eval(e, ctx=ctx)
            self.assertEqual(str(e), res)

    def testSimplify(self):
        # Note simplification does not expand products and powers.
        test_data = [
            ("INT x:[a,b]. x^(1/2) * x^(1/2)",
             "INT x:[a,b]. x"),
            ("INT x:[4,9]. x^(1/2)*(1+x^(1/2))",
             "INT x:[4,9]. sqrt(x) * (sqrt(x) + 1)"),
            ("INT x:[0,pi/2]. (cos(x)^4 * sin(x) ^ 2) /  -(sin(x))",
             "INT x:[0,pi / 2]. -(cos(x) ^ 4 * sin(x))"),
            ('(sqrt(x) - 2) * (sqrt(x) + 2)','(sqrt(x) + 2) * (sqrt(x) - 2)'),
            ('(-1)^n*x^(2*n+1)/(2*n+1)/x', "x ^ (2 * n) * (-1) ^ n / (2 * n + 1)", "x > 0"),
            # x / x is not cancelled where x may be 0
            ('(-1)^n*x^(2*n+1)/(2*n+1)/x', "x ^ (2 * n + 1) * (-1) ^ n / (x * (2 * n + 1))"),
        ]
        for row in test_data:
            self.checkRule(rules.Simplify(), *row)

    def testLinearity(self):
        test_data = [
            ("INT x:[a,b]. 1 + 2 * x + x ^ 2",
             "(INT x:[a,b]. 1) + 2 * (INT x:[a,b]. x) + (INT x:[a,b]. x ^ 2)"),
            ("(INT u:[1,-1]. -1 * u ^ 2 + 1)",
             "-1 * (INT u:[1,-1]. u ^ 2) + (INT u:[1,-1]. 1)"),
            ("INT t:[-pi / 4,pi / 4]. 8 ^ (1/2)",
             "8 ^ (1/2) * (INT t:[-pi / 4,pi / 4]. 1)"),
            ("(INT t:[0,-1/2]. (-2)*exp(t))",
             "-2 * (INT t:[0,-1/2]. exp(t))"),
            ("INT x:[-1, 1]. u / (u^2 + 1) + 1 / (u^2 + 1)",
             "u / (u ^ 2 + 1) * (INT x:[-1,1]. 1) + 1 / (u ^ 2 + 1) * (INT x:[-1,1]. 1)"),
            ("INT x:[0,1]. 1/2 * x ^ 2 * (1 + x ^ 2) ^ -1",
             "1/2 * (INT x:[0,1]. x ^ 2 * (1 + x ^ 2) ^ (-1))"),
            ('SUM(k,0,oo,(-1) ^ k * x ^ (k + 1) / (k + 1)) / x',
             'SUM(k, 0, oo, (-1) ^ k * x ^ (k + 1) / (k + 1)) / x'),
            ("SUM(k,0,oo,(-1) ^ k * x ^ (k + 1) / (k + 1) * (1/x))",
             'SUM(k, 0, oo, x ^ (k + 1) * (-1) ^ k / (k + 1)) / x'),
        ]

        for s, s2 in test_data:
            self.checkRule(rules.Linearity(), s, s2)

    def testCommonIntegral(self):
        test_data = [
            ("INT x:[a,b]. 1", "[x]_x=a,b"),
            ("INT x:[a,b]. 2", "2 * ([x]_x=a,b)"),
            ("INT x:[a,b]. x", "[1/2 * x ^ 2]_x=a,b"),
            ("INT x:[a,b]. x ^ 2", "[1/3 * x ^ 3]_x=a,b"),
            ("INT x:[a,b]. x ^ 3", "[1/4 * x ^ 4]_x=a,b"),
            # Not across 0, where the integrand has no value
            ("INT x:[a,b]. x ^ -1", "[log(abs(x))]_x=a,b", "a > 0", "b > 0"),
            ("INT x:[a,b]. 1 / x", "[log(abs(x))]_x=a,b", "a > 0", "b > 0"),
            ("INT x:[a,b]. 1 / x ^ 2", "[-(1 / x)]_x=a,b", "a > 0", "b > 0"),
            ("INT x:[a,b]. sin(x)", "[-cos(x)]_x=a,b"),
            ("INT x:[a,b]. cos(x)", "[sin(x)]_x=a,b"),
            ("INT x:[a,b]. 1 / (x ^ 2 + 1)", "[atan(x)]_x=a,b"),
            ("INT t:[a,b]. 8 ^ (1/2)", "2 * sqrt(2) * ([t]_t=a,b)"),
            ("INT x:[a,b]. (1 + x^2)^(-1)", "[atan(x)]_x=a,b"),
            # Not from 0, where the integral diverges
            ("INT x:[pi/6, pi/4]. csc(x) ^ 2", "[-cot(x)]_x=pi / 6,pi / 4"),
        ]

        for s, s2, *conds in test_data:
            with self.subTest(s=s):
                ctx = base_context(*conds)
                e = parse_expr(s)
                res = rules.DefiniteIntegralIdentity().eval(normalize(e, ctx.get_conds()), ctx)
                self.assertEqual(str(res), s2)
                self.assertTrue(same_value(e, res, VALUES))

    def testTrigSimplify(self):
        test_data = [
            ("sin(1/2 * pi - x)", "cos(x)"),
            ("cos(1/2 * pi - x)", "sin(x)"),
        ]

        for s, s2 in test_data:
            self.checkRule(rules.FullSimplify(), s, s2)

    def testOnSubterm(self):
        test_data = [
            ("(INT x:[a,b]. 1) + 2 * (INT x:[a,b]. x) + (INT x:[a,b]. x ^ 2)",
             "([x]_x=a,b) + 2 * ([1/2 * x ^ 2]_x=a,b) + ([1/3 * x ^ 3]_x=a,b)"),
            ("INT x:[0,pi]. cos(x) ^ 4", "INT x:[0,pi]. cos(x) ^ 4"),
            ("(INT x:[0,pi]. cos(x) ^ 2) - (INT x:[0,pi]. cos(x) ^ 4)",
             "([1/4 * sin(2 * x) + 1/2 * x]_x=0,pi) - (INT x:[0,pi]. cos(x) ^ 4)"),
        ]

        for s, s2 in test_data:
            self.checkRule(rules.OnSubterm(rules.DefiniteIntegralIdentity()), s, s2)

    def testIntegral1(self):
        e = self.evalSteps("INT x:[2,3]. 2 * x + x ^ 2", rules.Linearity(),
                           rules.OnSubterm(rules.DefiniteIntegralIdentity()), rules.Simplify())
        self.assertEqual(e, Const(Fraction(34, 3)))

    def testSubstitution(self):
        e = self.evalSteps("INT x:[0,1]. (3 * x + 1) ^ (-2)",
                           rules.Substitution("u", parse_expr("3 * x + 1")), rules.Linearity(),
                           rules.OnSubterm(rules.DefiniteIntegralIdentity()), rules.Simplify())
        self.assertEqual(e, Const(Fraction("1/4")))

    def testSubstitution2(self):
        e = self.evalSteps("INT x:[0,1]. exp(6*x)",
                           rules.Substitution("u", parse_expr("6 * x")), rules.Linearity(),
                           rules.OnSubterm(rules.DefiniteIntegralIdentity()), rules.Simplify())
        self.assertEqual(str(e), "exp(6) / 6 - 1/6")

    def testSubstitution3(self):
        rule = rules.Substitution("u", parse_expr("cos(x)"))
        self.checkRule(rule, "INT x:[0, pi/2].sqrt(cos(x))*sin(x)", "INT u:[0,1]. sqrt(u)")

    def testSubstitution4(self):
        rule = rules.Substitution("u", parse_expr("sqrt(x)"))
        self.checkRule(rule, "INT x:[1, 4]. 1/(1+sqrt(x))", "INT u:[1,2]. 2 * (u / (u + 1))")

    def testSubstitution5(self):
        rule = rules.Substitution("u", parse_expr("-t^2/2"))
        self.checkRule(rule, "INT t:[0, 1]. t * exp(-(t^2/2))", "INT u:[-1/2,0]. exp(u)")

    def testSubstitution6(self):
        rewrite = rules.Equation(parse_expr("(x + 2)/(x^2 + 2*x + 2)"),
                                 parse_expr("((x+1) + 1)/((x+1)*(x+1) + 1)"))
        e = self.evalSteps("INT x:[-2, 0]. (x + 2)/(x^2 + 2*x + 2)", rules.OnLocation(rewrite, "0"),
                           rules.Substitution("u", parse_expr("x+1")))
        self.assertEqual(str(e), "INT u:[-1,1]. (u + 1) / (u ^ 2 + 1)")

    def testSubstitution7(self):
        # The integrand is rewritten before the range of u is known, so abs(u) stays until the
        # integral is simplified.
        e = self.evalSteps("INT x:[3/4, 1]. 1/(sqrt(1-x) - 1)",
                           rules.Substitution("u", parse_expr("sqrt(1 - x)")))
        self.assertEqual(str(e), "INT u:[0,1/2]. 2 * (u / (abs(u) - 1))")
        e = self.evalSteps(str(e), rules.FullSimplify())
        self.assertEqual(str(e), "2 * (INT u:[0,1/2]. u / (u - 1))")

    def testSubstitution8(self):
        rule = rules.Substitution("u", parse_expr("log(x)"))
        self.checkRule(rule, "INT x:[1, exp(1)]. sin(log(x))", "INT u:[0,1]. exp(u) * sin(u)")

    def testSubstitution9(self):
        rule = rules.Substitution("u", parse_expr("1 + log(x)"))
        self.checkRule(rule, "INT x:[1, exp(2)]. 1/(x * sqrt(1 + log(x)))", "INT u:[1,3]. 1 / sqrt(u)")

    def testSubstitution10(self):
        e = parse_expr("INT x:[0, 441]. (pi * sin(pi*sqrt(x))) / sqrt(x)")
        e = rules.Substitution("u", parse_expr("pi * sqrt(x)")).eval(e, ctx=Context())
        self.assertEqual(e, parse_expr("INT u:[0,21 * pi]. 2 * sin(u)"))

    def testSustitution11(self):
        e = parser.parse_expr("INT x:[0,1]. sqrt(-log(x))")
        r = rules.Substitution("y", "-log(x)")
        ctx = context.Context()
        res = r.eval(e, ctx)
        self.assertEqual(res, parser.parse_expr("INT y:[0,oo]. sqrt(y) * exp(-y)"))
        
    # Caused by there is no default simplification for fraction in rules.py, Line 291
    # def testSubstitution11(self):
    #     e = parse_expr("INT x:[0, 1]. (2 * x + 1)/(2 * x ^ 2 + 2 * x + 1)")
    #     res = rules.Substitution("u", parse_expr("2 * x ^ 2 + 2 * x + 1")).eval(e, ctx=Context())
    #     self.assertEqual(str(res), "INT u:[1,5]. 1/2 * u ^ -1")

    # def testSubstitution12(self):
    #     e = parse_expr("INT x:[0, 1]. x ^ 3 / (1 + x ^ 4) ^ (1/4)")
    #     res = rules.Substitution("u", parse_expr("1 + x ^ 4")).eval(e, ctx=Context())
    #     self.assertEqual(str(res), "INT u:[1,2]. 1/4 * u ^ (-1/4)")

    def testSubstitution13(self):
        e = parse_expr('INT t:[pi / 2,pi]. 1/2 * log(a * sin(t))')
        res = rules.SubstitutionInverse('x', parse_expr('pi-x')).eval(e, ctx=Context())
        self.assertEqual(str(res), "-(INT x:[0,pi / 2]. 1/2 * log(a * sin(pi - x)) * -1)")

    def testEquation(self):
        test_data = [
            ("sin(x) ^ 3", "sin(x)^2 * sin(x)","sin(x) ^ 2 * sin(x)"),
            ("5 * x ^ 2 + 4 * x ^ 4 + x ^ 6 + 2", "(1+x^2)^2 * (2+x^2)","(1 + x ^ 2) ^ 2 * (2 + x ^ 2)")
        ]
        for a, b, c in test_data:
            e = parse_expr(a)
            ee = parse_expr(b)
            res = rules.Equation(old_expr=e, new_expr=ee).eval(e, ctx=Context())
            self.assertEqual(str(res), c)

    def testSubstitutionInverse(self):
        e = parse_expr("INT x:[0, sqrt(2)]. sqrt(2 - x^2)")
        e = rules.SubstitutionInverse("u", parse_expr("sqrt(2) * sin(u)")).eval(e, ctx=Context())

    # def testTrigSubstitution(self):
    #     test_data = [
    #         ("INT x:[0, pi]. $sin(x) ^ 2$ * sin(x)",
    #             {"INT x:[0,pi]. (1 - cos(x) ^ 2) * sin(x)",
    #             "INT x:[0,pi]. sin(x) ^ 2 * sin(x)",
    #             "INT x:[0,pi]. (1/2 - cos(2 * x) / 2) * sin(x)"}
    #         ),
    #         ("INT x:[0, pi]. $sin(3*x)*cos(2*x)$",
    #             {"INT x:[0,pi]. sin(x) / 2 + sin(5 * x) / 2",
    #             "INT x:[0,pi]. sin(3 * x) * cos(2 * x)",
    #             "INT x:[0,pi]. (-sin(x) ^ 2 + cos(x) ^ 2) * sin(3 * x)"}
    #         )
    #     ]
    #     for s, s2 in test_data:
    #         s = parse_expr(s)
    #         result = rules.TrigSubstitution().eval(s, ctx=Context())
    #         for i in range(len(result)):
    #             result[i] = str(result[i][0])
    #         self.assertEqual(set(result), s2)
    
    def testIntegrationByParts(self):
        e = self.evalSteps("INT x:[-1,2]. x * exp(x)",
                           rules.IntegrationByParts(parse_expr("x"), parse_expr("exp(x)")),
                           rules.Simplify(), rules.Linearity(),
                           rules.OnSubterm(rules.DefiniteIntegralIdentity()), rules.Simplify())
        self.assertEqual(str(e), "2 * exp(-1) + exp(2)")

    def testApplyEquation(self):
        test_data = [("U = (INT x:[0, h/a]. (f(a*x) - f(0)) / x)", "U", "INT x:[0,h / a]. (f(a * x) - f(0)) / x"),
                     ("f(a,b) = a + b + 3", "f(a,2)", "a + 2 + 3"),
                     ("a = 3", "a", "3"),]
        for eq, e, res in test_data:
            with self.subTest(eq=eq):
                r = rules.ApplyEquation(parser.parse_expr(eq))
                e = parser.parse_expr(e)
                # Only equations known in the context may be used
                with self.assertRaises(AssertionError):
                    r.eval(e, Context())
                ctx = Context()
                ctx.add_lemma(parser.parse_expr(eq))
                self.assertEqual(str(r.eval(e, ctx)), res)

    def testIntegrateByEquation(self):
        test_data = [
            ("INT x:[0,pi / 2]. exp(2 * x) * cos(x)",
             "(-2) + exp(pi) + (-4) * (INT x:[0,pi / 2]. cos(x) * exp(2 * x))",
             "exp(pi) / 5 - 2/5"),
            ("INT u:[0,1]. exp(u) * sin(u)",
             "1 + (-1) * cos(1) * exp(1) + sin(1) * exp(1) + (-1) * (INT u:[0,1]. exp(u) * sin(u))",
             "-(cos(1) * exp(1) / 2) + exp(1) * sin(1) / 2 + 1/2"),
            ("INT x:[0,pi / 2]. exp(2 * x) * cos(x)",
             "(-2 + exp(pi)) - 4 * (INT x:[0,pi / 2]. cos(x) * exp(2 * x))",
             "exp(pi) / 5 - 2/5")
        ]

        for s, s1, s2 in test_data:
            with self.subTest(s1=s1):
                e = parse_expr(s)
                res = rules.IntegrateByEquation(e).eval(parse_expr(s1), ctx=Context())
                self.assertEqual(str(res), s2)
                self.assertTrue(same_value(e, res))

    def testTrigSubstitution1(self):
        rule = rules.SubstitutionInverse("u", parse_expr("sqrt(2) * sin(u)"))
        self.checkRule(rule, "INT x:[0, 1]. sqrt(2 - x^2)",
                       "INT u:[0,pi / 4]. sqrt(2 - (sqrt(2) * sin(u)) ^ 2) * (sqrt(2) * cos(u))")

    def testElimInfInterval(self):
        test_data = [
            ("INT x:[-inf, inf]. 1/x",Const(2),"(LIM {t -> -oo}. INT x:[t,2]. 1 / x) + (LIM {t -> oo}. INT x:[2,t]. 1 / x)"),
            ("INT x:[inf, -inf]. 1/x",Const(3),"(LIM {t -> oo}. INT x:[t,3]. 1 / x) + (LIM {t -> -oo}. INT x:[3,t]. 1 / x)")
        ]
        for s1,a,s2 in test_data:
            e = parse_expr(s1)
            e = rules.ElimInfInterval(a).eval(e, ctx=Context())
            self.assertEqual(str(e), s2)

    def testElimInfInterval2(self):
        test_data = [
            ("INT x:[1, inf]. 1/x", "LIM {t -> oo}. INT x:[1,t]. 1 / x"),
            ('INT x:[-inf,inf]. 1/x', "(LIM {t -> -oo}. INT x:[t,0]. (1) / (x)) + (LIM {t -> oo}. INT x:[0,t]. (1) / (x))"),
            ('INT x:[-inf,3]. log(x) + sin(x) + x^2',"LIM {t -> -oo}. INT x:[t,3]. ((log(x)) + (sin(x))) + ((x) ^ (2))"),

        ]
        for s1, s2 in test_data:
            e1 = parse_expr(s1)
            e1 = rules.ElimInfInterval().eval(e1, ctx=Context())
            e2 = parse_expr(s2)
            self.assertEqual(e1, e2)

    def testDerivativeSimplify(self):
        test_data = [
            ("D x. x", '1'),
            ("D x. log(x)", '1 / x'),
            ("D x. sin(x^2)", '2 * x * cos(x ^ 2)'),
            ("D x. sin(x+y) * y + 3", 'y * cos(x + y)'),
            ("D y. tan(log(x)+y) * y^2 + cos(y) - y + 3",
             'y ^ 2 * sec(log(x) + y) ^ 2 + 2 * y * tan(log(x) + y) - sin(y) - 1'),
            ('D z. exp(2*z) + 1/cos(z) + 1/z * z', 'sin(z) / cos(z) ^ 2 + 2 * exp(2 * z)', 'z != 0'),
            ('D x. (2*x +x^2 + cos(x)) / (sin(x) + tan(x))',
             '(-((sec(x) ^ 2 + cos(x)) * (x ^ 2 + cos(x) + 2 * x)) + (sin(x) + tan(x)) * (-sin(x) + 2 * x + 2)) / (sin(x) + tan(x)) ^ 2'),
        ]
        for row in test_data:
            self.checkRule(rules.DerivativeSimplify(), *row)

    # def testLimitCompute1(self):
    #     t = 'LIM {x -> oo}. (x+3) / sqrt(9*x*x - 5 * x)'
    #     res = "1/3"
    #
    #
    # def testLimitCompute2(self):
    #     t = 'LIM {x -> -oo}. (x+3) / sqrt(9*x*x - 5 * x)'
    #     res = "-1/3"

    def testComputeLimit1(self):
        s = 'LIM {t -> oo}. exp(1/2 * t ^ 2 * (-(y ^ 2) - 1)) * (y ^ 2 + 1) ^ -1'
        e = parser.parse_expr(s)
        # TODO: fix answer
        # print(rules.LimitSimplify().eval(e, ctx=Context()))

    def testFullSimplify(self):
        test_data = [
            ('LIM {x -> 1 }. (x ^ 2 - 1) / (x ^ 2 + 3 * x - 4)', "LIM {x -> 1 }. (x ^ 2 - 1) / (x ^ 2 + 3 * x - 4)"),
            ('LIM {x -> 1 }. (x-1) * tan(pi/2 * x)', "LIM {x -> 1 }. (x - 1) * tan(pi / 2 * x)"),
            ('LIM {x -> 0 }. sin(x) / x', "LIM {x -> 0 }. sin(x) / x"),
        ]
        for s, res in test_data:
            e = rules.FullSimplify().eval(parse_expr(s), ctx=Context())
            self.assertEqual(str(e), res)

        test_data = [
            ('SUM(k,0,oo,(-1) ^ k * x ^ (k + 1) / (k + 1) * (1/x))',
             'SUM(k, 0, oo, x ^ (k + 1) * (-1) ^ k / (k + 1)) / x'),
            ('SUM(k,0,oo,(-1) ^ k * x ^ (k + 1) / (k + 1)) / x',
             "SUM(k, 0, oo, x ^ (k + 1) * (-1) ^ k / (k + 1)) / x"),
            ("SUM(k, 0, oo, (-1) ^ (2*k+1) * x ^ (k + 1) / (k+1))",
             "-SUM(k, 0, oo, x ^ (k + 1) / (k + 1))"),
            ("(c * x ^ a) ^ k * log(x) ^ k", "log(x) ^ k * (c * x ^ a) ^ k"),
        ]
        for s, res in test_data:
            self.checkRule(rules.FullSimplify(), s, res)

    def testFullSimplify2(self):
        test_data = [
            ("INT x:[0,oo]. D b. (x ^ 2 + b) ^ (-m - 1)", "INT x:[0,oo]. D b. (x ^ 2 + b) ^ (-m - 1)"),
        ]
        for s,res in test_data:
            s = parse_expr(s)
            rules.FullSimplify().eval(s, ctx=Context())
            self.assertEqual(str(s), res)


    def testExpandSeries(self):
        test_data = [
            ('exp(x)', 'SUM(n, 0, oo, x ^ n / factorial(n))'),
            ('sin(x)', 'SUM(n, 0, oo, (-1) ^ n * x ^ (2 * n + 1) / factorial(2 * n + 1))'),
            ('atan(x)', 'SUM(n, 0, oo, (-1) ^ n * x ^ (2 * n + 1) / (2 * n + 1))', 'abs(x) <= 1')
        ]

        for a, b, *conds in test_data:
            ctx = base_context(*conds)
            e = parser.parse_expr(a)
            res = rules.SeriesExpansionIdentity().eval(e, ctx=ctx)
            self.assertEqual(str(res), b)

    def testExpandPolynomial(self):
        test_data = [
            ('x ^ 3 * (x ^ (-2) + 1)', 'x ^ 3 + x', 'x != 0'),
            ('x ^ 3 * (x ^ (-2) + 1)', 'x ^ 3 / x ^ 2 + x ^ 3'),
        ]

        for row in test_data:
            self.checkRule(rules.ExpandPolynomial(), *row)

    def testSolveEquation(self):
        test_data = [
            ("a + I(1) = b - I(1)", "I(1)", "I(1) = -1/2 * a + 1/2 * b"),
            ("factorial(2 * z + 1) = 2/sqrt(pi) * (1/2)^(-2*z)*(factorial(z) * factorial(z+1/2))", "factorial(z) * factorial(z + 1/2)","factorial(z) * factorial(z + 1/2) = sqrt(pi) / 2 * (1/2) ^ (2 * z) * factorial(2 * z + 1)")
        ]
        ctx = context.Context()
        for a, b, c in test_data:
            e = parse_expr(a)
            res = rules.SolveEquation(parse_expr(b)).eval(e, ctx)
            self.assertEqual(str(res), c)

    def testDefiniteIntegralIdentity(self):
        test_data = [("(INT x:[1,oo]. log(x) / (x^2+1))", "G"),]
        ctx = context.Context()
        ctx.load_book("interesting", upto="xxx")
        r = rules.DefiniteIntegralIdentity()
        for e, res in test_data:
            e = parse_expr(e)
            self.assertEqual(str(r.eval(e, ctx)), str(res))


if __name__ == "__main__":
    unittest.main()
