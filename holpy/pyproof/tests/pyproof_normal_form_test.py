"""``>=``/``>`` are kept as ``<=``/``<``; library statements with the constants
``greater_eq``/``greater`` are matched in that form without the author's help."""

from __future__ import annotations

import unittest

from holpy.pyproof import compile_source
from holpy.syntax.settings import settings


def compiles(src: str, theory: str = "real"):
    return compile_source(src, filename="t.py", theory_name=theory, namespace={})


class NormalFormTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)

    def test_ge_and_greater_eq_read_the_same(self) -> None:
        ct = compiles("def t(x: real, y: real):\n    given(h=greater_eq(x, y))\n"
                      "    show(x >= y)\n    return h\n")
        self.assertEqual(str(ct.prop), "y <= x --> y <= x")

    def test_lemma_with_ge_premises_matches_le_facts(self) -> None:
        # real_ge_add: x >= 0 --> y >= 0 --> x + y >= 0
        compiles("def t(x: real, y: real):\n    given(0 <= x, 0 <= y)\n"
                 "    show(x + y >= 0)\n    return L.real_ge_add\n")

    def test_lemma_with_greater_conclusion(self) -> None:
        # real_gt_add: x > 0 --> y > 0 --> x + y > 0
        compiles("def t(x: real, y: real):\n    given(h1=x > 0, h2=0 < y)\n"
                 "    show(0 < x + y)\n    k = L.real_gt_add(h1, h2)\n    return k\n")


if __name__ == "__main__":
    unittest.main()
