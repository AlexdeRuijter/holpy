"""pyproof on ``int``: the arithmetic tactics, chains and side conditions."""

from __future__ import annotations

import unittest

from holpy.pyproof import PyProofError, compile_source


def compiles(src: str, theory: str = "int"):
    pt = compile_source(src, filename="t.py", theory_name=theory, namespace={})
    pt.check()
    return pt


class IntTest(unittest.TestCase):
    def test_linarith(self) -> None:
        compiles("def t(a: int, b: int):\n    given(h=a < b)\n    show(a + 1 <= b)\n"
                 "    return linarith\n")

    def test_facts_of_narrower_types(self) -> None:
        compiles("def t(k: int, n: nat):\n    given(h1=~(n == 0), h2=n <= k)\n"
                 "    show(0 < k)\n    return linarith\n")

    def test_abs_is_split(self) -> None:
        compiles("def t(a: int):\n    show(a <= abs(a))\n    return linarith\n")

    def test_contradiction(self) -> None:
        compiles("def t(a: int, b: int):\n    given(h1=a < b, h2=b < a + 1)\n    show(False)\n"
                 "    return linarith\n")

    def test_products(self) -> None:
        compiles("def t(a: int, b: int, c: int):\n    given(h1=0 < c, h2=a < b)\n"
                 "    show(c * a < c * b)\n    return nlinarith\n")

    def test_ring(self) -> None:
        compiles("def t(a: int, b: int):\n    show((a - b) * (a + b) == a * a - b * b)\n"
                 "    return ring\n")
        with self.assertRaises(PyProofError) as cm:
            compiles("def t(a: int, b: int):\n    show(a * b == a + b)\n    return ring\n")
        self.assertIn("the two sides are different polynomials", str(cm.exception))

    def test_chain(self) -> None:
        compiles("def t(a: int, b: int, c: int):\n    given(h1=a <= b, h2=b < c)\n"
                 "    show(a < c)\n    return chain((a <= b, h1), (... < c, h2))\n")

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
