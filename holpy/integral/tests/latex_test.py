import unittest

from holpy.integral import latex, expr
from holpy.integral.parser import parse_expr


class LatexTest(unittest.TestCase):
    def testConvertExpr(self):
        test_data = [
            ("I(t) ^ -1", r"I{(t)} ^ {-1}"),
            ("sqrt(2)", r"\sqrt{2}"),
            ("1/3", r"\frac{1}{3}"),
            ("x^-2", r"x ^ {-2}"),
            ("-t^2", r"-t ^ {2}"),
            ("exp(-1)", r"e^{-1}"),
            ("-(x + y)", r"-(x + y)"),
            ("[3 * x]_x=1,2", r"\left. 3 x \right\vert_{x=1}^{2}"),
            ("INT x:[2,3]. 2 * x + x ^ 2", r"\int_{2}^{3} 2 x + x ^ {2} \,dx"),
            ("(3 * x + 1) ^ -2", r"(3 x + 1) ^ {-2}"),
            ("INT x:[0,pi / 4]. sin(x)", r"\int_{0}^{\pi/4} \sin{x} \,dx"),
            ("x^(1/2)", r"\sqrt{x}"),
            ("x * (1 + x)", r"x (1 + x)"),
            ("INT x:[4,9]. x^(1/2) * (1 + x^(1/2))", r"\int_{4}^{9} \sqrt{x} (1 + \sqrt{x}) \,dx"),
            ("cos(x) ^ 2", r"\cos^{2}(x)"),
            ("exp(-(t^2/2))", r"e^{-t ^ {2}/2}"),
            ("2 * 2 ^ (1/2)", r"2 \sqrt{2}"),
            ("(-1) * exp((-1))", r"-1 e^{-1}"),
            ("abs(u) ^ -1", r"\left| u \right| ^ {-1}"),
            ("(3 + x) ^ (3/2)", r"(3 + x) ^ {3/2}"),
            ("sin(x) ^ (-1)", r"\sin{x} ^ {-1}"),
            ("asin(x)", r"\sin^{-1}{x}"),
            ("exp(x)^2", r"(e^{x}) ^ {2}"),
            ("cos(t*x)", r"\cos{(t x)}"),
        ]

        for e, res in test_data:
            e = parse_expr(e)
            self.assertEqual(latex.convert_expr(e), res)


if __name__ == "__main__":
    unittest.main()
