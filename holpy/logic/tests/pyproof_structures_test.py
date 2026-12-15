"""Structure classes in plain-Python proofs: axioms, inheritance, export and re-check."""

from __future__ import annotations

import os
import tempfile
import unittest
from unittest import mock

from holpy import _paths
from holpy.logic.pyproof import compile_module, recheck_theory
from holpy.logic.tests import pyproof_fixture_struct as fixture
from holpy.logic.tests import pyproof_fixture_struct_bad as bad
from holpy.syntax.settings import settings


class StructureTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)
        self.cm = compile_module(fixture, theory="nat", name="pp_struct")

    def prop(self, name: str) -> str:
        with self.cm.active():
            return str(self.cm[name].result.prop)

    def test_everything_is_proved_and_kernel_checked(self) -> None:
        bad_items = {i.name: (i.status, i.error) for i in self.cm.items
                     if i.status not in ("proved", "defined")}
        self.assertEqual(bad_items, {})
        verdicts = self.cm.check()
        self.assertFalse(any(v.trusted for v in verdicts.values()), verdicts)

    def test_predicate_and_axiom_projections(self) -> None:
        self.assertEqual(self.prop("IdemSemiring"),
                         "IdemSemiring add mul zero_ <--> (!x. add x x = x) & "
                         "(!x. !y. add x y = add y x)")
        self.assertEqual(self.prop("IdemSemiring_add_idem"),
                         "IdemSemiring add mul zero_ --> add x x = x")

    def test_class_level_definition_is_cited_not_unfolded(self) -> None:
        self.assertEqual(self.prop("IdemSemiring_le"),
                         "IdemSemiring_le add mul zero_ x y <--> add x y = y")
        self.assertEqual(self.prop("IdemSemiring_le_refl"),
                         "IdemSemiring add mul zero_ --> IdemSemiring_le add mul zero_ x x")

    def test_operator_dunder_binds_plus(self) -> None:
        self.assertEqual(self.prop("IdemSemiring_plus_idem"),
                         "IdemSemiring add mul zero_ --> add x x = x")

    def test_inheritance_links_and_inherited_members(self) -> None:
        self.assertEqual(self.prop("Dioid"),
                         "Dioid add mul zero_ <--> IdemSemiring add mul zero_ & "
                         "(!x. !y. mul x y = mul y x)")
        self.assertEqual(self.prop("Dioid_to_IdemSemiring"),
                         "Dioid add mul zero_ --> IdemSemiring add mul zero_")
        self.assertEqual(self.prop("Dioid_inherited_theorem_and_own_axiom"),
                         "Dioid add mul zero_ --> add (add x x) x = x")

    def test_diamond_shares_the_ancestor(self) -> None:
        self.assertEqual(self.prop("Tricky"),
                         "Tricky add mul zero_ <--> Dioid add mul zero_ & Lattice add mul zero_")
        self.assertEqual(self.prop("Tricky_from_both"),
                         "Tricky add mul zero_ --> add x x = x")

    def test_export_and_recheck(self) -> None:
        d = tempfile.mkdtemp()
        self.cm.save(d, allow_unproved=True)
        with mock.patch.dict(os.environ, {"HOLPY_THEORY_PATH": d}):
            for listener in list(_paths._path_listeners):
                listener()
            verdicts = recheck_theory("pp_struct")
        self.assertTrue(verdicts)
        self.assertEqual({v.status for v in verdicts.values()}, {"checked"})
        self.assertEqual({o for v in verdicts.values() for o in v.oracles}, set())


class DeepChainTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)

    def test_depth_four_chain_and_a_diamond(self) -> None:
        from holpy.logic.tests import pyproof_fixture_chain as chain
        cm = compile_module(chain, theory="nat", name="pp_chain")
        bad = {i.name: (i.status, i.error) for i in cm.items
               if i.status not in ("proved", "defined")}
        self.assertEqual(bad, {})
        with cm.active():
            self.assertEqual(str(cm["WellOrder_at_depth_four"].result.prop),
                             "WellOrder le --> le x x")
            self.assertIn("le x y | le y x", str(cm["TotalOrder"].result.prop))
        verdicts = cm.check()
        self.assertFalse(any(v.trusted for v in verdicts.values()), verdicts)


class ChainMessageTest(unittest.TestCase):
    def test_missing_reason_names_the_links(self) -> None:
        from holpy.logic.pyproof import compile_source
        src = ("def f(x: nat):\n    show(x + 0 == x)\n"
               "    assert x + 0 == x + 0 == x, by(add_zero_right)\n")
        ct = compile_source(src, filename="t.py", theory_name="nat", keep_going=True,
                            namespace=globals())
        msg = ct.gaps[0].message
        self.assertIn("needs one reason per link", msg)
        self.assertIn("link 2", msg)
        self.assertIn("(no reason given)", msg)


class BadStructureTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)

    def test_missing_dunder_error_names_the_stub(self) -> None:
        cm = compile_module(bad, theory="nat", name="pp_struct_bad")
        item = next(i for i in cm.items if i.name.endswith("uses_plus"))
        self.assertNotEqual(item.status, "proved")
        self.assertIn("__add__", item.error)


if __name__ == "__main__":
    unittest.main()
