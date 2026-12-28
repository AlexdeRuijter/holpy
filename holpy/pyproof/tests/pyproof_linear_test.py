"""``by(linarith)`` on negations, conjunctions, disequalities and casts of nats to the reals."""

from __future__ import annotations

import unittest

from holpy.logic import basic
from holpy.pyproof import CompiledTheorem, PyProofError, compile_source
from holpy.syntax.settings import settings

XY = "x: real, y: real"
MN = "m: nat, n: nat, x: real"


class LinearTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)
        basic.load_theory("int")

    def prove(self, params: str, given: str, goal: str, reason: str = "") -> CompiledTheorem:
        names = [part.split("=")[0].strip() for part in given.split("; ") if part]
        facts = ", ".join(given.split("; "))
        src = (f"def t({params}):\n" + (f"    given({facts})\n" if given else "")
               + f"    show({goal})\n    return {reason or f'by(linarith, {chr(44).join(names)})'}\n")
        ct = compile_source(src.replace("(linarith, )", "(linarith)"), filename="t.py",
                            theory_name="int", namespace={})
        self.assertEqual(ct.gaps, [])
        ct.check()
        return ct

    def test_negations(self) -> None:
        self.prove(XY, "h=0 < x", "~(x == 0)")
        self.prove(XY, "h=x < y", "~(y <= x)")
        self.prove(XY, "h=1 < x", "~(abs(x) == 0)")
        self.prove(XY, "h=~(x == y)", "~(y == x)")
        self.prove("n: nat", "", "~(n + 1 == 0)")
        self.prove("n: nat", "", "~(n + 1 == 0)", "auto")
        self.prove("n: nat", "h=1 <= n", "~(n == 0)")
        self.prove("n: nat", "h=1 <= n", "~(n == 0)", "by(arith, h)")
        self.prove("a: int, b: int", "h=a < b", "~(a == b)")

    def test_a_negation_as_a_condition(self) -> None:
        self.prove(MN, "h=m < n; k=all(implies(~(i == n), x <= real(i)) for i in nat)",
                   "x <= real(m)", "k(m)")

    def test_disequalities_as_facts(self) -> None:
        self.prove(XY, "h=0 <= x; k=~(x == 0)", "0 < x")
        self.prove(XY, "h=x <= y; k=y <= x + 1; d=~(x == y); e=~(y == x + 1)",
                   "x < y and y < x + 1")
        self.prove(XY, "h=x <= y; k=y <= x; d=~(x == y)", "False")

    def test_conjunctions(self) -> None:
        self.prove(XY, "h=0 < x and x < y", "0 < y and x < y + 1 and ~(y == 0)")

    def test_casts(self) -> None:
        self.prove(MN, "", "0 <= real(n)")
        self.prove(MN, "", "real(n + 1) == real(n) + 1")
        self.prove(MN, "", "real(n + 1) == real(n) + 1", "auto")
        self.prove(MN, "h=m <= n", "real(m) <= real(n)")
        self.prove(MN, "h=1 <= n", "1 <= real(n)")
        self.prove(MN, "h=~(n == 0)", "0 < real(n)")
        self.prove(MN, "h=m < n; k=x <= real(m)", "x + 1 <= real(n)")
        self.prove(MN, "h=m <= n", "real(n - m) == real(n) - real(m)")
        self.prove(MN, "h=m < n; k=real(n) <= real(m)", "False")
        self.prove(MN, "h=x <= real(2 * m + n)", "x <= 2 * real(m) + real(n)")

    def test_what_does_not_follow(self) -> None:
        for params, given, goal in ((XY, "h=x <= y", "~(x == y)"), (XY, "h=~(x == 0)", "0 < x"),
                                    (MN, "h=m <= n", "real(m) < real(n)"),
                                    (MN, "", "real(n - m) == real(n) - real(m)")):
            with self.subTest(goal), self.assertRaises(PyProofError) as cm:
                self.prove(params, given, goal)
            self.assertIn("by(linarith) failed on", str(cm.exception))
            self.assertNotIn("unsupported", str(cm.exception))


if __name__ == "__main__":
    unittest.main()
