"""``holpy.macros.polynorm``: normal forms, ring equations and refutation by a sum of facts."""

import random
import unittest

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.kernel.term import Real, Term
from holpy.logic import context
from holpy.macros.linarith import LinarithException
from holpy.macros.polynorm import PolyNorm, num_less, refute, ring_denom, ring_equation
from holpy.syntax import parser

T = parser.parse_term
VARS = {"x": "real", "y": "real", "z": "real", "f": "real => real"}


class PolyNormTest(unittest.TestCase):
    def setUp(self) -> None:
        context.set_context("real", vars=VARS)

    def checked(self, pt: ProofTerm) -> ProofTerm:
        rpt = ProofReport()
        pt.check(rpt=rpt)
        self.assertEqual((rpt.gaps, rpt.macros_eval), ([], set()))
        return pt

    def norm(self, t: str, ring: bool = True) -> str:
        """The normal form as text, after checking the proof that it equals ``t``."""
        norm, s = PolyNorm(ring), T(t)
        eq, ms = norm.norm(s)
        if eq is not None:
            self.checked(eq)
            self.assertEqual((eq.lhs, eq.rhs), (s, norm._sum(ms)))
        else:
            self.assertEqual(s, norm._sum(ms))
        return str(norm._sum(ms))

    def test_sums(self) -> None:
        for t, nf in (("x + y + x", "2 * x + y"), ("(x::real) - x", "(0::real)"), ("x + 0", "x"),
                      ("y + (x + 3) - y + 2 * y", "3 + (2 * y + x)"), ("-(-x)", "x"),
                      ("2 * x + -1 * x", "x"), ("0 * x + (1::real)", "(1::real)"),
                      ("-(x - 2 * y)", "-1 * x + 2 * y")):
            with self.subTest(t):
                self.assertEqual(T(self.norm(t, ring=False)), T(nf))

    def test_products(self) -> None:
        for t, nf in (("(x + 1) * (x - 1)", "-1 + x * x"), ("y * x - x * y", "(0::real)"),
                      ("(x + y) ^ (2::nat)", "x * x + (2 * (x * y) + y * y)"),
                      ("2 * x * (3 * y) * 0", "(0::real)"), ("x * (y * z) * f x", "x * (y * (z * f x))")):
            with self.subTest(t):
                self.assertEqual(T(self.norm(t)), T(nf))

    def test_products_are_atoms_without_ring(self) -> None:
        self.assertEqual(T(self.norm("(x + x) * y + 1", ring=False)), T("1 + 2 * x * y"))

    def test_ring_equation(self) -> None:
        for a, b in (("(x - y) * (x + y)", "x ^ (2::nat) - y ^ (2::nat)"),
                     ("x / 2 + x / 3", "5 * x / 6"), ("(x / 2) * (y / 3)", "x * y / 6"),
                     ("(x / 2 - 1) ^ (2::nat)", "x * x / 4 - x + 1"), ("x", "x")):
            with self.subTest(a):
                eq = self.checked(ring_equation(T(a), T(b)))
                self.assertEqual((eq.lhs, eq.rhs, eq.hyps), (T(a), T(b), ()))
        self.assertIsNone(ring_equation(T("x / 2"), T("x / 3")))
        self.assertIsNone(ring_equation(T("x * y"), T("x + y")))

    def test_ring_denom_clears_products(self) -> None:
        self.assertEqual(ring_denom(T("x / 2 * (y / 3) + z / 4")), 12)

    def test_random_polynomials(self) -> None:
        rnd = random.Random(7)

        def poly(depth: int) -> tuple[Term, object]:
            """A term and the function it denotes."""
            if depth == 0:
                n = rnd.randint(-3, 3)
                v = rnd.choice("xyz")
                return rnd.choice(((Real(n), lambda env: n), (T(v), lambda env: env[v])))
            (a, fa), (b, fb) = poly(depth - 1), poly(depth - 1)
            return rnd.choice(((a + b, lambda env: fa(env) + fb(env)),
                               (a - b, lambda env: fa(env) - fb(env)),
                               (a * b, lambda env: fa(env) * fb(env)),
                               (-a, lambda env: -fa(env))))

        for _ in range(40):
            t, val = poly(3)
            norm = PolyNorm(ring=True)
            eq, ms = norm.norm(t)
            if eq is not None:
                self.checked(eq)
                self.assertEqual((eq.lhs, eq.rhs), (t, norm._sum(ms)))
            env = {v: rnd.randint(-5, 5) for v in "xyz"}
            total = 0
            for c, key in ms:
                for i in key:
                    c *= env[norm.atoms[i].name]
                total += c
            self.assertEqual(total, val(env), str(t))

    def test_refute(self) -> None:
        for ks, facts in (([1, 1], ("x < y", "y <= x")), ([1], ("x < x",)),
                          ([2, 1], ("x <= y / 2 - 1", "y <= 2 * x + 1")),
                          ([3, 2], ("2 * x < 1", "2 <= 3 * x")),
                          ([1, 5], ("5 * x + 5 < 5 * y", "y < x + 1")),
                          ([1, 1, 1], ("x + z < y", "y <= 0 - z", "0 <= x + 2 * z"))):
            with self.subTest(facts):
                pts = [ProofTerm.assume(T(h)) for h in facts]
                pt = self.checked(refute(pts, ks))
                self.assertEqual(pt.prop, T("false"))
                self.assertEqual(set(pt.hyps), {T(h) for h in facts})

    def test_refute_trusts_no_multipliers(self) -> None:
        pts = [ProofTerm.assume(T(h)) for h in ("x < y", "y <= x")]
        for ks in ([1, 2], [1], [0, 1], [-1, 1]):
            with self.subTest(ks), self.assertRaises(LinarithException):
                refute(pts, ks)
        with self.assertRaises(LinarithException):  # adds up to 0 <= 1
            refute([ProofTerm.assume(T("x <= x + 1"))], [1])

    def test_num_less(self) -> None:
        for a, b in ((0, 3), (2, 5), (-4, -1), (-2, 0), (-3, 2)):
            self.assertEqual(self.checked(num_less(a, b)).prop.args, [Real(a), Real(b)])


if __name__ == "__main__":
    unittest.main()
