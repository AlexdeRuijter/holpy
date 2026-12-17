"""``by(e, h)`` with an equation fact ``e``: the equation rewrites the claim (or the
cited fact) until it is a fact, as Lean's ``e ▸ h``."""

from __future__ import annotations

import unittest

from holpy.pyproof import PyProofError, compile_source


def compiles(src: str, theory: str = "floor"):
    return compile_source(src, filename="t.py", theory_name=theory, namespace={})


class RewriteFactsTest(unittest.TestCase):
    def test_equation_rewrites_the_claim(self) -> None:
        for e in ("a == n0", "n0 == a"):  # either direction
            compiles(f"def t(a: real, n0: real):\n    given(e={e}, hn0=integer(n0))\n"
                     "    show(integer(a))\n    return by(e, hn0)\n")

    def test_result_may_be_a_fact_in_scope(self) -> None:
        compiles("def t(a: real, n0: real):\n    given(e=a == n0, hn0=integer(n0))\n"
                 "    show(integer(a))\n    return by(e)\n")

    def test_inside_a_larger_term(self) -> None:
        compiles("def t(S: Set[real], a: real, b: real):\n"
                 "    given(e=max(b - a, 0) == b - a, m=has_real_measure(S, b - a))\n"
                 "    show(has_real_measure(S, max(b - a, 0)))\n    return by(e, m)\n",
                 "realintegral")

    def test_no_match_is_still_an_error(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            compiles("def t(a: real, n0: real):\n    given(e=a == n0, hn0=integer(a + 1))\n"
                     "    show(integer(a))\n    return by(e, hn0)\n")
        self.assertIn("none of the cited facts", str(cm.exception))


if __name__ == "__main__":
    unittest.main()
