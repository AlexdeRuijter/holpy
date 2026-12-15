"""``limit(...) == l``, ``sup(...) == s``, ``inf(...) == s``: relations, never values."""

import unittest

from holpy.logic.pyproof import PyProofError, compile_module, compile_source
from holpy.logic.pyproof import registries
from holpy.logic.tests import pyproof_fixture_limits as fx
from holpy.logic.tests import pyproof_fixture_limits_bad as bad


def build(src: str, theory: str = "limits"):
    return compile_source(src, filename="t.py", theory_name=theory)


class LimitNotationTest(unittest.TestCase):
    def test_same_kernel_statement_as_the_predicate(self) -> None:
        a = build('''
def f(u: Fn[nat, real], v: Fn[nat, real], a: real, b: real):
    given(limit(u(n) for n in nat) == a, limit(v(n) for n in nat) == b)
    show(limit(u(n) + v(n) for n in nat) == a + b)
    ...
''')
        b = build('''
def f(u: Fn[nat, real], v: Fn[nat, real], a: real, b: real):
    given(has_limit(lambda n: u(n), a), has_limit(lambda n: v(n), b))
    show(has_limit(lambda n: u(n) + v(n), a + b))
    ...
''')
        self.assertEqual(a.prop, b.prop)

    def test_proof_of_a_limit_from_the_definition_in_the_notation(self) -> None:
        ct = build('''
def const_limit(c: real):
    show(limit(c for n in nat) == c)
    for e in real:
        if 0 < e:
            for n in nat:
                if 0 <= n:
                    assert abs(c - c) < e, by(linarith)
            assert any(all(abs(c - c) < e for n in nat if N <= n) for N in nat), by(witness=0)
    assert limit(c for n in nat) == c, by(L.has_limit_def)
''')
        self.assertEqual(str(ct.prop), "has_limit (%n. c) c")
        self.assertEqual(ct.check().hyps, ())

    def test_misuse_says_to_name_the_limit_first(self) -> None:
        for src, want in [
            ("show(limit(u(n) for n in nat) <= b)", "not a value"),
            ("show(limit(u(n) for n in nat) + 1 == b)", "not a value"),
            ("show(not (limit(u(n) for n in nat) != b))", "`!=` with a limit is refused"),
            ("show(b == limit(u(n) for n in nat))", "write the limit on the left"),
            ("show(limit(u(n) for n in nat) == limit(u(n) for n in nat))", "both sides"),
            ("show(limit(u(n) for n in range(3)) == b)", "one generator over nat"),
        ]:
            with self.assertRaises(PyProofError, msg=src) as cm:
                build(f"def f(u: Fn[nat, real], b: real):\n    {src}\n    ...\n")
            self.assertIn(want, str(cm.exception), src)

    def test_a_type_with_no_registration_is_refused(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build("def f(u: Fn[nat, nat], b: nat):\n    show(limit(u(n) for n in nat) == b)\n"
                  "    ...\n")
        self.assertIn("no limit is registered for values of type nat", str(cm.exception))
        self.assertIn("real", str(cm.exception))

    def test_a_registration_needs_its_uniqueness_theorem_and_is_unique(self) -> None:
        with self.assertRaises(ValueError) as cm:
            registries.register_limit("int", "has_limit", "")
        self.assertIn("uniqueness theorem", str(cm.exception))
        with self.assertRaises(ValueError) as cm:
            registries.register_limit("real", "other_tendsto", "other_unique")
        self.assertIn("already registered", str(cm.exception))
        # a registered type whose uniqueness theorem is not in the theory is refused at use
        with self.assertRaises(PyProofError) as cm:
            build("def f(u: Fn[nat, real], b: real):\n    show(limit(u(n) for n in nat) == b)\n"
                  "    ...\n", theory="real")  # theory real has no has_limit_unique
        self.assertTrue("uniqueness theorem" in str(cm.exception)
                        or "has_limit" in str(cm.exception))


class SupInfNotationTest(unittest.TestCase):
    def test_module_proves_uniqueness_then_uses_the_notation(self) -> None:
        mod = compile_module(fx)
        self.assertEqual([i.status for i in mod.items], ["proved"] * 4)
        mod.check()  # the kernel re-checks every proof, the uniqueness theorems too
        with mod.active():
            self.assertEqual(str(mod["inf_notation"].result.prop),
                             "has_inf S s --> has_inf S s")  # the given is has_inf S s

    def test_a_registered_sup_is_not_a_value(self) -> None:
        mod = compile_module(bad)
        err = next(i.error for i in mod.items if i.name == "bad_sup_value")
        self.assertIn("is not a value", err)
        self.assertIn("given(sup(x for x in S) == l)", err)


if __name__ == "__main__":
    unittest.main()
