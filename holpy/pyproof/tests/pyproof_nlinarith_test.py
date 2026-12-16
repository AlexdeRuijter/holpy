"""by(nlinarith), by(linarith) on facts with products, and the simplex certificate search."""

import random
import unittest
from fractions import Fraction

from holpy.macros import linarith as LA
from holpy.pyproof import PyProofError, compile_source


def _prove(stmt: str, how: str, args: str = "x: real, y: real", given: str = "",
           steps: str = ""):
    src = (f"def f({args}):\n" + (f"    given({given})\n" if given else "")
           + f"    show({stmt})\n{steps}    assert {stmt}, by({how})\n")
    return compile_source(src, filename="t.py", theory_name="real")


class NlinarithTest(unittest.TestCase):
    CLOSED = (  # (claim, given)
        ("power(x, 2) >= 0", ""),
        ("x * x >= 0", ""),
        ("x * y <= x * x + y * y", ""),
        ("x * y >= 0", "hx=0 <= x, hy=0 <= y"),
        ("x * y > 0", "hx=0 < x, hy=0 < y"),
        ("x * x <= y * y", "hx=0 <= x, h=x <= y"),
        ("x * x * x >= 0", "hx=0 <= x"),
        ("x <= power(x, 2)", "h=1 <= x"),
        ("x * x <= x", "h0=0 <= x, h1=x <= 1"),
    )

    def test_closed_by_nlinarith_and_auto_without_oracles(self) -> None:
        for stmt, given in self.CLOSED:
            for how in ("nlinarith", "auto"):
                ct = _prove(stmt, how, given=given)
                self.assertEqual(ct.check().hyps, (), (how, stmt))
                self.assertEqual(set(ct.oracles), set(), (how, stmt))

    def test_auto_reaches_nlinarith_only_after_the_other_solvers(self) -> None:
        ct = _prove("x * y >= 0", "auto", given="hx=0 <= x, hy=0 <= y")
        self.assertEqual([s for _, s in ct.auto_steps], ["nlinarith"])
        ct = _prove("x <= x + 1", "auto")
        self.assertNotIn("nlinarith", [s for _, s in ct.auto_steps])

    def test_more_facts_than_elimination_handles(self) -> None:
        src = ("def f(a: real, b: real, c: real, d: real):\n"
               "    given(h1=0 <= a, h2=a <= b, h3=0 <= c, h4=c <= d, h5=b <= 1, h6=d <= 1)\n"
               "    show(a * c <= 1)\n"
               "    k: a * c <= b * d = by(nlinarith)\n"
               "    assert a * c <= 1, by(nlinarith)\n")
        ct = compile_source(src, filename="t.py", theory_name="real")
        self.assertEqual(ct.check().hyps, ())

    def test_false_claims_fail_with_a_hint(self) -> None:
        for stmt, given in (("x * y <= x * x", ""), ("x * x <= x", "h=0 <= x"),
                            ("2 * x * y <= x * x + y * y", "")):  # needs (x - y)^2
            with self.assertRaises(PyProofError, msg=stmt) as cm:
                _prove(stmt, "nlinarith", given=given)
            self.assertIn("by(nlinarith) failed", str(cm.exception))
            self.assertIn("real_le_square", str(cm.exception))

    def test_nat_is_refused(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            _prove("n * n >= 0", "nlinarith", args="n: nat")
        self.assertIn("real", str(cm.exception))


class LinarithMultipliesOutTest(unittest.TestCase):
    def test_square_fact_is_multiplied_out(self) -> None:
        ct = _prove("2 * x * y <= x * x + y * y", "linarith, a",
                    steps="    a: 0 <= (x - y) * (x - y) = L.real_le_square\n")
        self.assertEqual(ct.check().hyps, ())

    def test_linear_consequence_only(self) -> None:
        # x*y <= x*x + y*y also needs x*x + y*y >= 0, which (x - y)^2 alone does not give
        with self.assertRaises(PyProofError):
            _prove("x * y <= x * x + y * y", "linarith, a",
                   steps="    a: 0 <= (x - y) * (x - y) = L.real_le_square\n")


class SimplexTest(unittest.TestCase):
    def test_simplex_agrees_with_elimination(self) -> None:
        rnd = random.Random(1)
        for _ in range(300):
            atoms = [f"a{i}" for i in range(rnd.randint(1, 4))]
            facts = []
            for _ in range(rnd.randint(2, 7)):
                c = {a: Fraction(rnd.randint(-3, 3)) for a in atoms if rnd.random() < 0.6}
                facts.append(({a: v for a, v in c.items() if v}, Fraction(rnd.randint(-3, 3)),
                              rnd.random() < 0.3))
            try:
                LA.find_certificate(facts)
                fm = True
            except LA.LinarithException:
                fm = False
            ks = LA.simplex_certificate(facts)
            self.assertEqual(fm, ks is not None, facts)
            if ks is not None:  # the multipliers really refute the facts
                tot: dict = {}
                k, strict = Fraction(0), False
                for m, (c, kk, s) in zip(ks, facts):
                    for a, v in c.items():
                        tot[a] = tot.get(a, 0) + m * v
                    k += m * kk
                    strict = strict or (s and m > 0)
                self.assertTrue(all(v == 0 for v in tot.values()))
                self.assertTrue(k < 0 or (k == 0 and strict))


if __name__ == "__main__":
    unittest.main()
