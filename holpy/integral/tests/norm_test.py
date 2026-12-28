import unittest

from holpy.integral import expr
from holpy.integral.parser import parse_expr
from holpy.integral import norm
from holpy.integral.norm import eq_power, eq_quotient, normalize_exp
from holpy.integral.conditions import Conditions
from holpy.integral.tests.numeric import same_value

class NormalizeTest(unittest.TestCase):
    def testQuotientNormalize(self):
        test_data = [
            "(x ^ 2 + 2) ^ (-1)",
            "x ^ 2 * (x ^ 2 + 2) ^ (-1)",
            "x ^ 2 * (x ^ 2 + 2) ^ (-1) + 1",
            "(x ^ 2 * (x ^ 2 + 2) ^ (-1) + 1) ^ (-1)",
            "(-(x ^ 2 * (x ^ 2 + 2) ^ (-1/2)) + sqrt(x ^ 2 + 2))",
            "(x ^ 2 * (x ^ 2 + 2) ^ (-1) + 1) ^ (-1) * (-(x ^ 2 * (x ^ 2 + 2) ^ (-1/2)) + sqrt(x ^ 2 + 2))",
        ]

        conds = Conditions()
        for t in test_data:
            t = parse_expr(t)
            print(t)
            print(norm.normalize_quotient(t, conds))

    def testNormalize(self):
        test_data = [
            ("(x ^ 2 + 2) ^ (-1) * (x ^ 2 * (x ^ 2 + 2) ^ (-1) + 1) ^ (-1) * (-(x ^ 2 * (x ^ 2 + 2) ^ (-1/2)) + sqrt(x ^ 2 + 2))",
             "(x ^ 2 + 1) ^ (-1) * (x ^ 2 + 2) ^ (-1/2)"),
        ]

        conds = Conditions()
        for s, t in test_data:
            s = parse_expr(s)
            t = parse_expr(t)
            self.assertTrue(eq_quotient(s, t, conds))

    def testNormalizeExp(self):
        test_data = [
            ("exp(-(log(2) / 2) + log(pi) / 2 - 1/2 * t ^ 2)",
             "2 ^ (1/2) ^ (-1) * pi ^ (1/2) / exp(1/2 * t ^ 2)")
        ]

        for s, t in test_data:
            s = parse_expr(s)
            res = normalize_exp(s)
            self.assertEqual(str(res), t)
            self.assertTrue(same_value(s, res, {"t": 0.5}))


if __name__ == "__main__":
    unittest.main()
