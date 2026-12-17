"""Python's conditional expression ``x if c else y`` is the term ``if c then x else y``."""

from __future__ import annotations

import unittest

from holpy.pyproof import PyProofError, compile_source
from holpy.syntax.settings import settings


def compiles(src: str, theory: str = "real"):
    return compile_source(src, filename="t.py", theory_name=theory, namespace={})


class TernaryTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)

    def test_ternary_is_if(self) -> None:
        a = compiles("def t(x: real):\n    show((x if 0 <= x else -x) == abs(x))\n    ...\n")
        b = compiles("def t(x: real):\n    show(IF(0 <= x, x, -x) == abs(x))\n    ...\n")
        self.assertEqual(a.prop, b.prop)
        self.assertEqual(str(a.prop), "(if 0 <= x then x else -x) = abs x")

    def test_numeral_branch_takes_the_other_branch_type(self) -> None:
        ct = compiles("def t(x: real):\n    show((x if 0 <= x else 0) == max(x, 0))\n    ...\n")
        self.assertEqual(str(ct.prop), "(if 0 <= x then x else 0) = max x 0")

    def test_stored_statement_with_if_reproves(self) -> None:
        # closed_real_segment_interval is stored with an `if` term
        compiles("def t(a: real, b: real):\n"
                 "    show(closed_real_segment(a, b) == (real_closed_interval(a, b) if a <= b"
                 " else real_closed_interval(b, a)))\n    ...\n", "realseries")

    def test_branches_of_different_types(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            compiles("def t(x: real, n: Set[real]):\n    show((x if 0 <= x else n) == x)\n"
                     "    ...\n")
        self.assertIn("the branches of `x if 0 <= x else n` have different types", str(cm.exception))


if __name__ == "__main__":
    unittest.main()
