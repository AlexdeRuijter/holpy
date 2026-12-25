"""pyproof on ``int`` and ``rat``: the arithmetic tactics, casts, chains and side conditions."""

from __future__ import annotations

import unittest

from holpy.pyproof import PyProofError, compile_source


def compiles(src: str, theory: str = "rat"):
    pt = compile_source(src, filename="t.py", theory_name=theory, namespace={})
    pt.check()
    return pt


class IntRatTest(unittest.TestCase):
    def test_linarith(self) -> None:
        compiles("def t(a: int, b: int):\n    given(h=a < b)\n    show(a + 1 <= b)\n"
                 "    return linarith\n")
        compiles("def t(x: rat, y: rat):\n    given(h=x < y)\n    show((x + y) / 2 < y)\n"
                 "    return by(linarith, h)\n")

    def test_facts_of_narrower_types(self) -> None:
        compiles("def t(x: rat, k: int, n: nat):\n    given(h1=x <= k, h2=k <= n, h3=n < 3)\n"
                 "    show(x <= 2)\n    return linarith\n")
        compiles("def t(k: int, n: nat):\n    given(h1=~(n == 0), h2=n <= k)\n"
                 "    show(0 < k)\n    return linarith\n")

    def test_abs_is_split(self) -> None:
        compiles("def t(a: int):\n    show(a <= abs(a))\n    return linarith\n")
        compiles("def t(a: rat, b: rat):\n    show(min(a, b) <= max(a, b))\n    return linarith\n")

    def test_contradiction(self) -> None:
        compiles("def t(a: int, b: int):\n    given(h1=a < b, h2=b < a + 1)\n    show(False)\n"
                 "    return linarith\n")

    def test_products(self) -> None:
        compiles("def t(a: int, b: int, c: int):\n    given(h1=0 < c, h2=a < b)\n"
                 "    show(c * a < c * b)\n    return nlinarith\n")
        compiles("def t(x: rat):\n    show(0 <= x * x)\n    return auto\n")

    def test_ring(self) -> None:
        compiles("def t(a: int, b: int):\n    show((a - b) * (a + b) == a * a - b * b)\n"
                 "    return ring\n")
        with self.assertRaises(PyProofError) as cm:
            compiles("def t(a: int, b: int):\n    show(a * b == a + b)\n    return ring\n")
        self.assertIn("the two sides are different polynomials", str(cm.exception))

    def test_chain(self) -> None:
        compiles("def t(a: int, b: int, c: int):\n    given(h1=a <= b, h2=b < c)\n"
                 "    show(a < c)\n    return chain((a <= b, h1), (... < c, h2))\n")

    def test_casts(self) -> None:
        pt = compiles("def t(x: rat, k: int, r: real):\n    show(x + k <= r)\n    ...\n")
        self.assertEqual([c.name for c in pt.prop.get_consts() if c.name.startswith(("of_", "rat_of"))
                          ], ["of_rat", "of_int"])
        pt = compiles("def t(x: rat, k: int):\n    show(x == k / x)\n    ...\n")
        names = {c.name for c in pt.prop.get_consts()}
        self.assertLessEqual({"rat_divide", "rat_of_int"}, names)

    def test_a_claim_that_needs_divisibility_is_refused(self) -> None:
        with self.assertRaises(PyProofError):
            compiles("def t(a: int):\n    given(h=2 * a == 1)\n    show(False)\n"
                     "    return linarith\n")

    def test_congruence_from_a_cited_equation(self) -> None:
        """``by(e)`` with ``e: a == b`` gives ``f(a) == f(b)``."""
        compiles("def t(f: Fn[nat, nat], a: nat, b: nat):\n    given(e=a == b)\n"
                 "    show(f(a) == f(b))\n    return by(e)\n", "nat")


if __name__ == "__main__":
    unittest.main()
