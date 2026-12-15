"""Derived instances (the order of an idempotent semiring) and their application."""

from __future__ import annotations

import os
import tempfile
import unittest
from unittest import mock

from holpy import _paths
from holpy.logic.pyproof import compile_module, recheck_theory
from holpy.logic.tests import pyproof_fixture_derived as fixture
from holpy.syntax.settings import settings


class DerivedTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)
        self.cm = compile_module(fixture, theory="nat", name="pp_der")

    def prop(self, name: str) -> str:
        with self.cm.active():
            return str(self.cm[name].result.prop)

    def test_everything_is_proved_and_kernel_checked(self) -> None:
        bad = {i.name: (i.status, i.error) for i in self.cm.items
               if i.status not in ("proved", "defined")}
        self.assertEqual(bad, {})
        verdicts = self.cm.check()
        self.assertFalse(any(v.trusted for v in verdicts.values()), verdicts)

    def test_derived_instance_is_a_theorem_under_the_base_structure(self) -> None:
        self.assertEqual(self.prop("IdemSemiringOrder"),
                         "IdemSemiring add mul zero_ --> "
                         "PartialOrder (IdemSemiring_le add mul zero_)")
        self.assertEqual(self.prop("IdemSemiringOrder_refl"),
                         "IdemSemiring add mul zero_ --> IdemSemiring_le add mul zero_ x x")

    def test_application_to_a_concrete_instance(self) -> None:
        self.assertEqual(self.prop("BoolOrder"),
                         "PartialOrder (IdemSemiring_le disj conj false)")
        # a theorem of PartialOrder, specialised at the order of BoolOrAnd
        self.assertEqual(self.prop("BoolOrder_le_refl_again"),
                         "IdemSemiring_le disj conj false x x")

    def test_export_and_recheck(self) -> None:
        d = tempfile.mkdtemp()
        self.cm.save(d, allow_unproved=True)
        with mock.patch.dict(os.environ, {"HOLPY_THEORY_PATH": d}):
            for listener in list(_paths._path_listeners):
                listener()
            verdicts = recheck_theory("pp_der")
        self.assertIn("BoolOrder", verdicts)
        self.assertEqual({v.status for v in verdicts.values()}, {"checked"})


class BadDerivedTest(unittest.TestCase):
    SRC = open(fixture.__file__).read().split("class IdemSemiringOrder")[0]

    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)

    def compile(self, tail: str, name: str):  # type: ignore[no-untyped-def]
        import importlib.util
        import sys
        d = tempfile.mkdtemp()
        path = os.path.join(d, f"{name}.py")
        with open(path, "w") as f:
            f.write(self.SRC + tail)
        spec = importlib.util.spec_from_file_location(name, path)
        assert spec and spec.loader
        mod = importlib.util.module_from_spec(spec)
        sys.modules[name] = mod
        self.addCleanup(sys.modules.pop, name, None)
        spec.loader.exec_module(mod)
        return compile_module(mod, theory="nat", name="pp_" + name)

    def test_unknown_of_name_is_an_error(self) -> None:
        cm = self.compile("""class D(PartialOrder[T], of=IdemSemiring[T]):
    le = of.nonsense

    def refl(x: T):
        show(le(x, x))
        ...

    def antisym(x: T, y: T):
        given(le(x, y), le(y, x))
        show(x == y)
        ...

    def trans(x: T, y: T, z: T):
        given(le(x, y), le(y, z))
        show(le(x, z))
        ...
""", "bad_of")
        errors = [i.error for i in cm.items if i.name.startswith("D")]
        self.assertTrue(any("has no definition or operation 'nonsense'" in e for e in errors))

    def test_axiom_that_does_not_match_is_rejected(self) -> None:
        cm = self.compile("""class D(PartialOrder[T], of=IdemSemiring[T]):
    le = of.le

    def refl(x: T):
        show(add(x, x) == x)
        assert add(x, x) == x, by(add_idem)

    def antisym(x: T, y: T):
        given(le(x, y), le(y, x))
        show(x == y)
        ...

    def trans(x: T, y: T, z: T):
        given(le(x, y), le(y, z))
        show(le(x, z))
        ...
""", "bad_axiom")
        item = next(i for i in cm.items if i.name == "D_refl")
        self.assertNotEqual(item.status, "proved")
        self.assertIn("at this derived instance says", item.error)


if __name__ == "__main__":
    unittest.main()
