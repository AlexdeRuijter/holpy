"""Rewriting with equation facts: several at once, inside applications, under binders."""

from __future__ import annotations

import unittest

from holpy.logic import basic
from holpy.pyproof import CompiledTheorem, PyProofError, compile_source
from holpy.syntax.settings import settings

FG = "f: Fn[nat, real], g: Fn[nat, real], n: nat"
SUM = "sum(nat_interval(0, n), lambda i: {}(i) + 1)"
SUMS = f"{SUM.format('f')} == {SUM.format('g')}"


class RewritingTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)
        basic.load_theory("realanalysis")

    def compile(self, params: str, given: str, goal: str, *lines: str) -> CompiledTheorem:
        src = [f"def t({params}):", f"    given({given})", f"    show({goal})",
               *("    " + line for line in lines)]
        ct = compile_source("\n".join(src) + "\n", filename="t.py", theory_name="realanalysis",
                            namespace={})
        self.assertEqual(ct.gaps, [])
        ct.check()
        return ct

    def test_an_equation_rewrites_another(self) -> None:
        P = "f: Fn[real, real], x: real, y: real, z: real"
        self.compile(P, "e=x == y, h=f(x) == z", "f(y) == z", "return by(e, h)")
        self.compile(P, "e=all(f(u) == u for u in real), h=f(x) == z", "x == z",
                     "return by(e, h)")

    def test_equations_among_the_facts_of_auto(self) -> None:
        self.compile("f: Fn[real, real], x: real, y: real, z: real", "e=x == y, d=y == z",
                     "f(x) == f(z)", "return auto")

    def test_under_a_binder(self) -> None:
        e = "e=all(f(i) == g(i) for i in nat)"
        self.compile(FG, e, SUMS, "return by(e)")
        self.compile(FG + ", c: real", e + ", h=all(g(i) <= c for i in nat)",
                     "all(f(i) <= c for i in nat)", "return by(e, h)")
        self.compile("f: Fn[nat, Fn[real, real]], w: real, z: real, n: nat", "e=w == z",
                     "sum(nat_interval(0, n), lambda i: f(i, w)) == "
                     "sum(nat_interval(0, n), lambda i: f(i, z))", "return by(e)")

    def test_places_outside_binders_come_first(self) -> None:
        # with `in_image` used under the ∃ as well, the claim would not be the fact `h`
        self.compile("f: Fn[real, real], g: Fn[real, real], S: Set[real], y: real",
                     "h=any(y == f(x) and x in image(g, S) for x in real)",
                     "y in image(f, image(g, S))", "return by(L.in_image, h)")

    def test_the_bound_name_occurs_in_a_hypothesis(self) -> None:
        self.compile(FG, "h=all(implies(f(i) == 0, all(f(k) == g(k) for k in nat)) for i in nat)",
                     f"all(implies(f(i) == 0, {SUMS}) for i in nat)",
                     "for i in nat:", "    if f(i) == 0:",
                     "        e: all(f(k) == g(k) for k in nat) = h(i)",
                     f"        r: {SUMS} = by(e)", "return r")

    def test_a_condition_under_a_binder_is_explained(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            self.compile(FG, "e=all(implies(i <= n, f(i) == g(i)) for i in nat)", SUMS,
                         "return by(e)")
        self.assertIn("it fits `f i` under a binder, where an equation with a condition is not "
                      "used", str(cm.exception))


if __name__ == "__main__":
    unittest.main()
