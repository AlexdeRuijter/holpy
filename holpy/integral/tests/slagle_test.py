"""Unit test for Slagle."""

import unittest

from holpy.integral.parser import parse_expr
from holpy.integral import slagle, rules
from holpy.integral.tests.numeric import same_value


def simplify(e):
    """Simplify e the way slagle.OrNode.expand does after each rule."""
    return rules.FullSimplify().eval(e, slagle.ctx)


class SlagleTest(unittest.TestCase):
    def checkAlgorithm(self, rule, test_data):
        """The rule gives exactly the printed result, which has the value of the input."""
        for v, v_res in test_data:
            with self.subTest(v=v):
                v = parse_expr(v)
                res = rule.eval(v)[0]
                self.assertEqual(str(res), v_res)
                self.assertTrue(same_value(v, res))

    def checkHeuristic(self, rule, test_data):
        """After simplification the rule gives exactly the printed results, all with the value of
        the input."""
        for v, v_res in test_data:
            with self.subTest(v=v):
                v = parse_expr(v)
                res = [simplify(r) for r, _ in rule.eval(v)]
                self.assertEqual([str(r) for r in res], v_res)
                for r in res:
                    self.assertTrue(same_value(v, r))

    def testCommonIntegral(self):
        test_data = [
            ('INT y:[tan(2),tan(1)]. 1 / (y ^ 2 + 1)', '[atan(y)]_y=tan(2),tan(1)'),
            ('INT y:[tan(2),tan(1)]. 1', '[y]_y=tan(2),tan(1)'),
        ]

        self.checkAlgorithm(slagle.CommonIntegral(), test_data)

    @unittest.expectedFailure  # missing feature: rules.PolynomialDivision (divide a polynomial by a polynomial)
    def testDividePolynomial(self):
        v = parse_expr('INT y:[tan(2),tan(1)]. -y ^ 4 * (1 + y ^ 2) ^ -1')
        v_res = parse_expr('INT y:[tan(2),tan(1)]. 1 - y ^ 2 - 1 / (y ^ 2 + 1)')
        res = slagle.DividePolynomial().eval(v)[0]
        self.assertEqual(simplify(res), simplify(v_res))

    def testHalfAngleIdentity(self):
        test_data = [
            ('INT x:[0, pi/2]. sin(2*x) * cos(2*x)', 'INT x:[0,pi / 2]. 1/2 * sin(2 * (2 * x))'),
            ('INT x:[0, pi/2]. sin(x) ^ 2', 'INT x:[0,pi / 2]. 1/2 - 1/2 * cos(2 * x)'),
            ('INT x:[0, pi/2]. cos(x) ^ 2', 'INT x:[0,pi / 2]. 1/2 + 1/2 * cos(2 * x)')
        ]

        self.checkAlgorithm(slagle.HalfAngleIdentity(), test_data)

    def testLinearity(self):
        test_data = [
            ('INT x:[1, 2]. 3*x', '3 * (INT x:[1,2]. x)'),
            ('INT x:[1, 2]. 3*x + exp(x)', '3 * (INT x:[1,2]. x) + (INT x:[1,2]. exp(x))'),
            ('INT x:[1, 2]. x*exp(x)', 'INT x:[1,2]. x * exp(x)'),
            ('INT x:[1, 2]. 4*exp(x) - sin(x)', '4 * (INT x:[1,2]. exp(x)) - (INT x:[1,2]. sin(x))')
        ]

        self.checkAlgorithm(slagle.Linearity(), test_data)

    def testTrigIdentity(self):
        test_data = [
            ('INT u:[0,1/2 * pi]. cos(u) * (1 + -1 * sin(u) ^ 2) ^ (1/2)',
             'INT u:[0,1/2 * pi]. cos(u) * (1 * cos(u) ^ 2) ^ (1/2)'),
            ('INT u:[0,1/2 * pi]. cos(u) * (1 + -1 * cos(u) ^ 2) ^ (1/2)',
             'INT u:[0,1/2 * pi]. cos(u) * (1 * sin(u) ^ 2) ^ (1/2)'),
            ('INT u:[0,1/2 * pi]. 6 + (-6) * sin(u) ^ 2', 'INT u:[0,1/2 * pi]. 6 * cos(u) ^ 2'),
            ('INT u:[0,1/2 * pi]. 6 + (-5) * sin(u) ^ 2', 'INT u:[0,1/2 * pi]. 6 + -5 * sin(u) ^ 2')
        ]

        self.checkAlgorithm(slagle.TrigIdentity(), test_data)

    @unittest.expectedFailure  # missing feature: rules.ElimAbs (find where the argument of abs changes sign)
    def testElimAbs(self):
        test_data = [
            ("INT x:[0, 1]. abs(-x)", "INT x:[0,1]. x"),
            ("INT x:[0, pi/2]. abs(sin(x)) + 1", "INT x:[0,pi / 2]. sin(x) + 1"),
            ("INT x:[-pi/2, pi/2]. abs(sin(x))", "(INT x:[0,pi / 2]. sin(x)) + (INT x:[-pi / 2,0]. -sin(x))"),
        ]
        for v, v_res in test_data:
            res = slagle.ElimAbsRule().eval(parse_expr(v))[0]
            self.assertEqual(simplify(res), simplify(parse_expr(v_res)))

    def testElimAbsSplit(self):
        """abs is eliminated once the region is split where its argument changes sign."""
        v = parse_expr("INT x:[-pi/2, pi/2]. abs(sin(x))")
        self.assertIn("abs", str(simplify(v)))
        res = simplify(rules.SplitRegion(parse_expr("0")).eval(v, slagle.ctx))
        self.assertEqual(str(res), "-(INT x:[-(pi / 2),0]. sin(x)) + (INT x:[0,pi / 2]. sin(x))")
        self.assertTrue(same_value(res, parse_expr("2")))

    # def testTrigFunction(self):
    #     test_data = [
    #         ('INT x:[1,2]. $sin(x)^4/cos(x)^4$',
    #          ['INT x:[1,2]. tan(x)^4', 'INT x:[1,2]. cot(x)^(-4)'])
    #     ]

    #     for v, v_res in test_data:
    #         v = parse_expr(v)
    #         v_res = [parse_expr(v2) for v2 in v_res]
    #         self.assertEqual([r for r, _ in slagle.TrigFunction().eval(v)], v_res)

    def testHeuristicTrigonometricSubstitution(self):
        test_data = [
            ('INT x:[0,1].sin(x)*cos(x)^3', 'INT s:[0,sin(1)]. s + -1 * s ^ 3'),
            ('INT x:[0,1].sin(x)^5*cos(x)', 'INT j:[cos(1),1]. j * (1 + -1 * j ^ 2) ^ 2'),
            ('INT x:[0,1].tan(x)', 'INT c:[0,tan(1)]. c * (1 + c ^ 2) ^ -1'),
        ]

    def testHeuristicSubstitution(self):
        test_data = [
            ('INT x:[0,1]. tan(x)^4', ['INT u:[0,tan(1)]. u ^ 4 / (u ^ 2 + 1)']),
        ]

        self.checkHeuristic(slagle.HeuristicSubstitution(), test_data)

    def testHeuristicSubstitutionPole(self):
        """tan has a pole at pi / 2, so the integral diverges and u = tan(x) must not be used."""
        v = parse_expr('INT x:[1,2]. tan(x)^4')
        self.assertEqual(slagle.HeuristicSubstitution().eval(v), [])

    def testHeuristicElimQuadratic(self):
        test_data = [
            ('INT x:[0,1]. x / (sqrt(5 + 2 * x + x ^ 2))',
             ['INT u:[1,2]. (u - 1) / sqrt(u ^ 2 + 4)']),
        ]

        self.checkHeuristic(slagle.HeuristicElimQuadratic(), test_data)

    def testHeuristicTrigSubstitution(self):
        test_data = [
            ('INT x:[-1/2,1/2]. x^4/(1-x^2)^(5/2)',
             ['INT u:[-(pi / 6),pi / 6]. cos(u) * sin(u) ^ 4 / (-(sin(u) ^ 2) + 1) ^ (5/2)']),
        ]

        self.checkHeuristic(slagle.HeuristicTrigSubstitution(), test_data)

    def testHeuristicExpandPower(self):
        test_data = [
            ('INT x:[0,1]. x * (x ^ (1/2) + x ^ (-1/2)) ^ 2',
             ['INT x:[0,1]. x * (1 / x + x + 2)']),
        ]

        self.checkHeuristic(slagle.HeuristicExpandPower(), test_data)

    # def testHeuristicExponentBase(self):
    #     test_data = [
    #         ('INT x:[0,1]. exp(6*x)/(exp(4*x)+1)',
    #         ['INT u:[1,exp(2)]. u ^ 2 * (2 + 2 * u ^ 2) ^ -1']),
    #     ]

    #     for v, v_res in test_data:
    #         v = parse_expr(v)
    #         self.assertEqual([str(r)
    #                           for r, _ in slagle.HeuristicExponentBase().eval(v)], v_res)
    
    def testBFS(self):
        test_data = [
            # 'INT x:[1,2]. sin(x)^4/cos(x)^4',
            # 'INT x:[0, 1]. (2*x + 5)*(x^2+5*x)^7',
            # 'INT x:[1,2]. sqrt(7*x+9)',
            # 'INT x:[0, 1]. x^3/(1+x^4)^(1/4)',
            # 'INT x:[0, 1].exp(5*x+2)',
            # 'INT x:[exp(1),exp(2)].3/(x*log(x))',
            # 'INT x:[0,1].cos(5*x)/exp(sin(5*x))',
            # 'INT x:[0,1]. x * (x ^ (1/2) + x ^ (-1/2)) ^ 2',
            # 'INT x:[0, 4]. (2 * x + 1)/(2 * x ^ 2 + 2 * x + 1)',
            # 'INT x:[0,1]. exp(6*x)/(exp(4*x)+1)',
        ]

        for v in test_data:
            node = slagle.OrNode(v)
            slagle.timeout(10)(slagle.bfs)(node)
            self.assertTrue(node.resolved)
            # print(node)
            # print(node.resolved_steps)
            # for step in node.resolved_steps:
            #     print(step.info())


if __name__ == "__main__":
    unittest.main()
