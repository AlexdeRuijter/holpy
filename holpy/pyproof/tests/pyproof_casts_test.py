"""Numeric casts nat ⊂ int ⊂ rat ⊂ real: up automatically at the leaves, explicitly with
``real(...)``/``int(...)`` as a whole value, never down."""

from __future__ import annotations

import unittest

from holpy.pyproof import PyProofError, compile_source
from holpy.syntax.settings import settings


def compiles(src: str, theory: str = "real"):
    return compile_source(src, filename="t.py", theory_name=theory, namespace={})


class CastsTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)

    def prop(self, src: str, theory: str = "real") -> str:
        return str(compiles(src, theory).prop)

    def test_leaves_are_cast(self) -> None:
        # real subtraction, not nat's truncated one
        self.assertEqual(self.prop("def t(x: real, m: nat):\n    given(h=x <= m - 1)\n"
                                   "    show(x <= m - 1)\n    return h\n"),
                         "x <= of_nat m - 1 --> x <= of_nat m - 1")

    def test_explicit_cast_is_of_the_whole_value(self) -> None:
        self.assertEqual(self.prop("def t(x: real, m: nat):\n    given(h=x <= real(m - 1))\n"
                                   "    show(x <= real(m - 1))\n    return h\n"),
                         "x <= of_nat (m - 1) --> x <= of_nat (m - 1)")

    def test_typed_numeral(self) -> None:
        self.assertEqual(self.prop("def t(m: nat, n: nat):\n"
                                   "    show(of_nat(m - n) == IF(n <= m, real(m) - real(n),"
                                   " real(0)))\n    ...\n"),
                         "of_nat (m - n) = (if n <= m then of_nat m - of_nat n else (0::real))")

    def test_function_argument(self) -> None:
        self.assertEqual(self.prop("def t(f: Fn[real, real], n: nat):\n"
                                   "    show(f(n + 1) == f(n + 1))\n    return auto\n"),
                         "f (of_nat n + 1) = f (of_nat n + 1)")

    def test_int_to_real_and_nat_to_int(self) -> None:
        self.assertEqual(self.prop("def t(x: real, k: int):\n    show(x + k == k + x)\n"
                                   "    return auto\n", "int"), "x + of_int k = of_int k + x")
        self.assertEqual(self.prop("def t(k: int, m: nat):\n    show(k + m == m + k)\n"
                                   "    ...\n", "int"), "k + of_nat m = of_nat m + k")

    def test_nat_stays_nat(self) -> None:
        self.assertEqual(self.prop("def t(m: nat, n: nat):\n    show(m - n <= m)\n    ...\n"),
                         "m - n <= m")

    def test_solvers_see_the_cast(self) -> None:
        compiles("def t(x: real, m: nat):\n    given(h=x < m)\n    show(x <= m)\n"
                 "    return by(linarith, h)\n")

    def test_no_cast_down(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            compiles("def t(x: real):\n    show(int(x) == int(x))\n    ...\n", "int")
        self.assertIn("would cast real down to int, which needs a choice of rounding; write "
                      "it with `floor`, `ceil` or `round`", str(cm.exception))


if __name__ == "__main__":
    unittest.main()
