"""Concrete structure instances: axioms checked against the structure, instance theorem."""

from __future__ import annotations

import importlib.util
import os
import sys
import tempfile
import textwrap
import unittest
from unittest import mock

from holpy import _paths
from holpy.logic.pyproof import PyProofError, compile_module, recheck_theory
from holpy.logic.tests import pyproof_fixture_inst as fixture
from holpy.syntax.settings import settings

PRELUDE = '''
from typing import TypeVar
from holpy.logic.pyproof import Structure, by, show, theorem
T = TypeVar("T")


class IdemSemiring(Structure[T]):
    def add(x: T, y: T) -> T: ...
    def mul(x: T, y: T) -> T: ...
    zero: T

    def add_idem(x: T):
        show(add(x, x) == x)
        ...

    def add_comm(x: T, y: T):
        show(add(x, y) == add(y, x))
        ...
'''


def module_from(src: str, name: str):  # type: ignore[no-untyped-def]
    d = tempfile.mkdtemp()
    path = os.path.join(d, f"{name}.py")
    with open(path, "w") as f:
        f.write(PRELUDE + textwrap.dedent(src))
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


class InstanceTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)

    def prop(self, cm, name: str) -> str:  # type: ignore[no-untyped-def]
        with cm.active():
            return str(cm[name].result.prop)

    def test_instance_theorem_is_kernel_checked(self) -> None:
        cm = compile_module(fixture, theory="nat", name="pp_inst")
        bad = {i.name: (i.status, i.error) for i in cm.items
               if i.status not in ("proved", "defined")}
        self.assertEqual(bad, {})
        verdicts = cm.check()
        self.assertFalse(any(v.trusted for v in verdicts.values()), verdicts)
        self.assertEqual(self.prop(cm, "BoolOrAnd"), "IdemSemiring disj conj false")
        self.assertEqual(self.prop(cm, "BoolOrAnd_add_idem"), "x | x <--> x")

    def test_instance_of_a_derived_structure(self) -> None:
        cm = compile_module(fixture, theory="nat", name="pp_inst")
        self.assertEqual(self.prop(cm, "BoolDioid"), "Dioid disj conj false")

    def test_export_and_recheck(self) -> None:
        cm = compile_module(fixture, theory="nat", name="pp_inst")
        d = tempfile.mkdtemp()
        cm.save(d, allow_unproved=True)
        with mock.patch.dict(os.environ, {"HOLPY_THEORY_PATH": d}):
            for listener in list(_paths._path_listeners):
                listener()
            verdicts = recheck_theory("pp_inst")
        self.assertIn("BoolOrAnd", verdicts)
        self.assertEqual({v.status for v in verdicts.values()}, {"checked"})

    def test_unproved_axiom_makes_the_instance_conditional(self) -> None:
        m = module_from('''
            class Lax(IdemSemiring[bool]):
                add = disj
                mul = conj
                zero = false

                def add_idem(x: bool):
                    show(x | x == x)
                    ...

                def add_comm(x: bool, y: bool):
                    show(x | y == y | x)
                    assert x | y == y | x, by(disj_comm)
        ''', "inst_lax")
        cm = compile_module(m, theory="nat", name="pp_lax")
        status = {i.name: i.status for i in cm.items}
        self.assertEqual(status["Lax_add_idem"], "unproved")
        self.assertEqual(status["Lax"], "conditional")
        self.assertIn("Lax_add_idem", cm["Lax"].result.rests_on)

    def test_wrong_axiom_statement_is_rejected_with_both_statements(self) -> None:
        m = module_from('''
            class Wrong(IdemSemiring[bool]):
                add = disj
                mul = conj
                zero = false

                def add_idem(x: bool):
                    show(x & x == x)
                    assert x & x == x, by(conj_same_atom)

                def add_comm(x: bool, y: bool):
                    show(x | y == y | x)
                    assert x | y == y | x, by(disj_comm)
        ''', "inst_wrong")
        cm = compile_module(m, theory="nat", name="pp_wrong")
        item = next(i for i in cm.items if i.name == "Wrong_add_idem")
        self.assertNotEqual(item.status, "proved")
        self.assertIn("x & x <--> x", item.error)
        self.assertIn("x | x <--> x", item.error)
        self.assertNotEqual(next(i for i in cm.items if i.name == "Wrong").status, "proved")

    def test_missing_operation_and_axiom_are_errors(self) -> None:
        m = module_from('''
            class NoOp(IdemSemiring[bool]):
                add = disj
                zero = false

                def add_idem(x: bool):
                    show(x | x == x)
                    ...

                def add_comm(x: bool, y: bool):
                    show(x | y == y | x)
                    ...
        ''', "inst_noop")
        cm = compile_module(m, theory="nat", name="pp_noop")
        item = next(i for i in cm.items if i.name == "NoOp")
        self.assertIn("does not define the operation 'mul'", item.error)
        m = module_from('''
            class NoAxiom(IdemSemiring[bool]):
                add = disj
                mul = conj
                zero = false

                def add_idem(x: bool):
                    show(x | x == x)
                    ...
        ''', "inst_noaxiom")
        with self.assertRaises(PyProofError) as cx:
            compile_module(m, theory="nat", name="pp_noaxiom")
        self.assertIn("add_comm", str(cx.exception))

    def test_operation_of_the_wrong_type_is_an_error(self) -> None:
        m = module_from('''
            class BadType(IdemSemiring[bool]):
                add = disj
                mul = Suc
                zero = false

                def add_idem(x: bool):
                    show(x | x == x)
                    ...

                def add_comm(x: bool, y: bool):
                    show(x | y == y | x)
                    ...
        ''', "inst_badtype")
        cm = compile_module(m, theory="nat", name="pp_badtype")
        item = next(i for i in cm.items if i.name == "BadType_add_idem")
        self.assertIn("BadType.mul = `Suc` has type", item.error)
        self.assertIn("needs bool", item.error)


if __name__ == "__main__":
    unittest.main()
