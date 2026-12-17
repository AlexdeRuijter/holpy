"""A fact matches a claim that states the same up to ``~A`` / ``A ⟶ false`` and eta."""

from __future__ import annotations

import unittest

from holpy.pyproof import PyProofError, compile_source


def compiles(src: str, theory: str = "real"):
    return compile_source(src, filename="t.py", theory_name=theory, namespace={})


class DefEqTest(unittest.TestCase):
    def test_negation_both_ways(self) -> None:
        compiles("def t(x: real, y: real):\n    given(h=~(x < y))\n"
                 "    show(implies(x < y, False))\n    return h\n")
        compiles("def t(x: real, y: real):\n    given(h=implies(x < y, False))\n"
                 "    show(~(x < y))\n    return h\n")

    def test_negation_inside_a_term(self) -> None:
        compiles("def t(x: real, y: real):\n    given(h=all(~(x < z) for z in real))\n"
                 "    show(all(implies(x < z, False) for z in real))\n    return h\n")

    def test_eta(self) -> None:
        compiles("def t(f: Fn[real, real], f1: real, x: real):\n"
                 "    given(hf=has_real_derivative(f, f1, atreal(x)))\n"
                 "    show(has_real_derivative(lambda b: f(b), f1, atreal(x)))\n    return hf\n",
                 "realderivative")

    def test_fact_in_scope_without_reason(self) -> None:
        compiles("def t(x: real, y: real):\n    given(h=~(x < y))\n"
                 "    show(implies(x < y, False))\n    k: implies(x < y, False)\n    return k\n")

    def test_different_statements_still_fail(self) -> None:
        with self.assertRaises(PyProofError):
            compiles("def t(x: real, y: real):\n    given(h=~(x < y))\n"
                     "    show(implies(y < x, False))\n    return h\n")


if __name__ == "__main__":
    unittest.main()
