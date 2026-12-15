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

    def test_generic_theorem_specialised_at_the_instance(self) -> None:
        cm = compile_module(fixture, theory="nat", name="pp_inst")
        bad = {i.name: (i.status, i.error) for i in cm.items
               if i.status not in ("proved", "defined")}
        self.assertEqual(bad, {})
        self.assertEqual(self.prop(cm, "BoolOrAnd_twice"), "(x | x) | x <--> x")
        # the derived structure's instance gets the inherited theorem too
        self.assertEqual(self.prop(cm, "ReusingDioid_twice"), "(x | x) | x <--> x")
        # cited from an ordinary theorem, dotted and underscore spelling
        self.assertEqual(self.prop(cm, "uses_specialised"), "(x | x) | x <--> x")
        self.assertEqual(self.prop(cm, "uses_underscore_spelling"), "(x | x) | x <--> x")
        verdicts = cm.check()
        self.assertFalse(any(v.trusted for v in verdicts.values()), verdicts)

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
                    assert x | y == y | x, by(L.disj_comm)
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
                    assert x & x == x, by(L.conj_same_atom)

                def add_comm(x: bool, y: bool):
                    show(x | y == y | x)
                    assert x | y == y | x, by(L.disj_comm)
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
        item = next(i for i in cm.items if i.name == "NoOp_add_idem")
        self.assertIn("does not define the operation 'mul'", item.error)
        # the error is reported once, on the first member
        errs = [i.name for i in cm.items if i.status == "error" and i.name.startswith("NoOp")]
        self.assertEqual(sum("does not define" in i.error for i in cm.items), 1, errs)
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


class TwoModuleTest(unittest.TestCase):
    """Structures in one module, instances in another (the normal layout)."""

    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)
        self.dir = tempfile.mkdtemp()
        self.names: list[str] = []
        self.addCleanup(lambda: [sys.modules.pop(n, None) for n in self.names])
        sys.path.insert(0, self.dir)
        self.addCleanup(sys.path.remove, self.dir)

    def write(self, name: str, src: str) -> object:
        with open(os.path.join(self.dir, f"{name}.py"), "w") as f:
            f.write(textwrap.dedent(src))
        self.names.append(name)
        return importlib.import_module(name)

    def base(self) -> None:
        self.write("tm_base", PRELUDE + '''
class Dioid(IdemSemiring[T]):
    def mul_comm(x: T, y: T):
        show(mul(x, y) == mul(y, x))
        ...

    @theorem
    def twice(x: T):
        show(add(add(x, x), x) == x)
        assert add(add(x, x), x) == add(x, x) == x, by(add_idem, add_idem)
''')

    def test_instance_in_another_module(self) -> None:
        self.base()
        m = self.write("tm_inst", '''
            from tm_base import *

            class B(IdemSemiring[bool]):
                add = disj
                mul = conj
                zero = false

                def add_idem(x: bool):
                    show(x | x == x)
                    assert x | x == x, by(L.disj_same_atom)

                def add_comm(x: bool, y: bool):
                    show(x | y == y | x)
                    assert x | y == y | x, by(L.disj_comm)
        ''')
        cm = compile_module(m, theory="nat", name="pp_tm")
        self.assertEqual({i.name: i.status for i in cm.items if i.status != "proved"},
                         {"IdemSemiring": "defined", "Dioid": "defined"})
        with cm.active():
            self.assertEqual(str(cm["B"].result.prop), "IdemSemiring disj conj false")
        cm.check()

    def test_mismatch_extra_method_and_reuse(self) -> None:
        self.base()
        m = self.write("tm_inst2", '''
            from tm_base import *

            class A(IdemSemiring[bool]):
                add = disj
                mul = conj
                zero = false

                def add_idem(x: bool):
                    show(x | x == x)
                    assert x | x == x, by(L.disj_same_atom)

                def add_comm(x: bool, y: bool):
                    show(x | y == y | x)
                    assert x | y == y | x, by(L.disj_comm)

            class B(Dioid[bool], A):
                def mul_comm(x: bool, y: bool):
                    show(x | y == y | x)
                    assert x | y == y | x, by(L.disj_comm)

                @theorem
                def twice_again(x: bool):
                    show(x | x == x)
                    assert x | x == x, by(add_idem)

            class C(Dioid[bool], A):
                def mul_comm(x: bool, y: bool):
                    show(x & y == y & x)
                    assert x & y == y & x, by(L.conj_comm)
        ''')
        cm = compile_module(m, theory="nat", name="pp_tm2")
        st = {i.name: i for i in cm.items}
        self.assertEqual(st["B_twice_again"].status, "proved")  # a plain theorem of B
        self.assertNotEqual(st["B_mul_comm"].status, "proved")
        self.assertIn("x | y <--> y | x", st["B_mul_comm"].error)
        self.assertIn("x & y <--> y & x", st["B_mul_comm"].error)
        self.assertNotEqual(st["B"].status, "proved")
        # C reuses A's operations and its add_idem/add_comm, proving only mul_comm
        self.assertNotIn("C_add_idem", st)
        self.assertEqual(st["C_mul_comm"].status, "proved")
        self.assertEqual(st["C"].status, "proved")
        with cm.active():
            self.assertEqual(str(cm["C"].result.prop), "Dioid disj conj false")

    def test_definition_in_an_instance_is_an_error(self) -> None:
        self.base()
        m = self.write("tm_inst3", '''
            from tm_base import *

            class B(IdemSemiring[bool]):
                add = disj
                mul = conj
                zero = false

                def le(x: bool, y: bool) -> bool:
                    return x | y == y

                def add_idem(x: bool):
                    show(x | x == x)
                    ...

                def add_comm(x: bool, y: bool):
                    show(x | y == y | x)
                    ...
        ''')
        with self.assertRaises(PyProofError) as cx:
            compile_module(m, theory="nat", name="pp_tm3")
        self.assertIn("definitions belong in the structure", str(cx.exception))


if __name__ == "__main__":
    unittest.main()
