"""`pm = other(u, v, j)`: another theorem at chosen arguments, as a named fact."""

from __future__ import annotations

import unittest

from holpy.logic import basic
from holpy.pyproof import PyProofError, compile_module, compile_source
from holpy.pyproof.tests import pyproof_fixture_cite as fx
from holpy.syntax.settings import settings


class CiteInstanceTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)
        basic.load_theory("nat")

    def test_module_theorem_at_arguments(self) -> None:
        self.assertEqual(str(fx.uses_module_theorem.compile().prop),
                         "u <= v --> j + u <= j + v")

    def test_library_theorem_at_arguments(self) -> None:
        self.assertEqual(str(fx.uses_library_theorem.compile().prop), "u + v = v + u")

    def test_keyword_arguments(self) -> None:
        self.assertEqual(str(fx.keyword_arguments.compile().prop),
                         "u <= v --> j + u <= j + v")

    def test_in_a_module_the_stored_proofs_recheck(self) -> None:
        cm = compile_module(fx)
        for name in ("uses_module_theorem", "uses_library_theorem", "keyword_arguments"):
            self.assertEqual(cm.report[name].status, "proved", name)
        cm.check()

    def test_a_premise_not_in_scope_is_named(self) -> None:
        src = ("def f(u: nat, v: nat):\n    show(u + v == v + u)\n"
               "    pm = L.le_add2(u, v, u, v)\n    assert u + v == v + u, by(L.add_comm)\n")
        with self.assertRaisesRegex(PyProofError, r"needs u <= v"):
            compile_source(src, filename="t.py", theory_name="nat", namespace={})


if __name__ == "__main__":
    unittest.main()
