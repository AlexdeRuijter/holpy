"""A HolPy constant whose name is a Python keyword (``from``) is written with a trailing
underscore (``from_``), as PEP 8 suggests. Proof agents could not write ``from n`` before
(2026-12-22)."""

from __future__ import annotations

import unittest

from holpy.pyproof import PyProofError, compile_source
from holpy.syntax.settings import settings


def compiles(src: str, theory: str):
    return compile_source(src, filename="t.py", theory_name=theory, namespace={})


class KeywordConstTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)

    def test_from_underscore_is_the_constant_from(self) -> None:
        ct = compiles("def t(f: Fn[nat, real], l: real):\n"
                      "    given(h=real_sums(f, l, from_(0)))\n"
                      "    show(real_sums(f, l, from_(0)))\n"
                      "    return h\n", "realanalysis")
        self.assertEqual(str(ct.pt.prop), "real_sums f l (from 0) --> real_sums f l (from 0)")

    def test_misspelling_suggests_the_underscore_form(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            compiles("def t(f: Fn[nat, real], l: real):\n"
                     "    show(real_sums(f, l, frm(0)))\n"
                     "    ...\n", "realanalysis")
        self.assertIn("from_", str(cm.exception))


if __name__ == "__main__":
    unittest.main()
