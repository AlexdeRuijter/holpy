"""Functions as values: lambda, beta, pointwise equality, operator sorts, inline facts."""

import importlib
import unittest

from holpy.logic.pyproof import PyProofError, compile_module, compile_source


def build(src: str, theory: str = "real"):
    return compile_source(src, filename="t.py", theory_name=theory)


class FunctionTermsTest(unittest.TestCase):
    def test_beta_redex_by_auto(self) -> None:
        ct = build('''
def f(f: Fn[real, real], g: Fn[real, real], x: real):
    show((lambda y: f(g(y)))(x) == f(g(x)))
    assert (lambda y: f(g(y)))(x) == f(g(x)), by(auto)
''')
        self.assertEqual(ct.check().hyps, ())
        self.assertEqual([s for _, s in ct.auto_steps], ["beta"])

    def test_pointwise_equality_introduced_from_for(self) -> None:
        ct = build('''
def f(f: Fn[real, real], g: Fn[real, real], h: Fn[real, real]):
    given(a=all(f(x) == g(x) for x in real), b=all(g(x) == h(x) for x in real))
    show(f == h)
    for x in real:
        assert f(x) == g(x) == h(x), by(a, b)
''')
        self.assertEqual(ct.check().hyps, ())

    def test_condition_in_a_generator(self) -> None:
        ct = build('''
def f(f: Fn[real, real], x: real, y: real):
    given(all(all(f(a) <= f(b) for b in real if a <= b) for a in real), x <= y)
    show(f(x) <= f(y))
    assert f(x) <= f(y), by(all(all(f(a) <= f(b) for b in real if a <= b) for a in real))
''')
        self.assertEqual(ct.check().hyps, ())

    def test_inline_fact_in_a_chain_link(self) -> None:
        ct = build('''
def f(f: Fn[real, real], g: Fn[real, real], x: real, y: real):
    given(all(f(a) == g(a) for a in real))
    show(f(x) == g(x))
    assert f(x) == g(x), by(all(f(a) == g(a) for a in real))
''')
        self.assertEqual(ct.check().hyps, ())
        ct = build('''
def f(f: Fn[real, real], g: Fn[real, real], x: real):
    given(all(f(a) == g(a) for a in real))
    show(f(x) == g(x))
    assert f(x) == g(x) == g(x), by(all(f(a) == g(a) for a in real), auto)
''')
        self.assertEqual(ct.check().hyps, ())

    def test_inline_fact_that_is_not_in_scope_says_so(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build('''
def f(f: Fn[real, real], g: Fn[real, real], x: real):
    given(all(f(a) == g(a) for a in real))
    show(f(x) == g(x))
    assert f(x) == g(x), by(all(g(a) == f(a) for a in real))
''')
        self.assertIn("is not a fact in scope", str(cm.exception))
        self.assertIn("facts in scope", str(cm.exception))

    def test_chain_as_a_statement_explains_the_brackets(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build('''
def f(x: real, y: real):
    show(x == y == x)
    assert x == y == x
''')
        self.assertIn("(a == b) == (c == d)", str(cm.exception))

    def test_bracketed_iff_reads_as_iff(self) -> None:
        ct = build('''
def f(x: real, y: real):
    show((x == y) == (y == x))
    ...
''')
        self.assertTrue(ct.prop.is_equals())
        self.assertTrue(ct.prop.arg1.is_equals())


class OperatorSortTest(unittest.TestCase):
    def test_monotone_maps_and_composition(self) -> None:
        mod = importlib.import_module("holpy.logic.tests.pyproof_fixture_functions")
        cm = compile_module(mod)
        verdicts = cm.check()  # exported proofs are parsed back and kernel-checked
        self.assertEqual(set(verdicts), {"monotone_apply", "monotone_comp_apply",
                                         "monotone_comp", "beta_step", "pointwise_comp",
                                         "pointwise_inline"})
        self.assertEqual({v.status for v in verdicts.values()}, {"checked"})

    def test_invariant_is_a_hypothesis_over_the_type_argument(self) -> None:
        mod = importlib.import_module("holpy.logic.tests.pyproof_fixture_functions")
        ct = mod.monotone_apply.compile()
        self.assertEqual(str(ct.prop.arg1), "!a. !b. a <= b --> f a <= f b")

    def test_sort_shows_its_type_argument(self) -> None:
        from holpy.logic.pyproof.classes import SortInst, type_arg
        from holpy.kernel.type import NatType
        mod = importlib.import_module("holpy.logic.tests.pyproof_fixture_functions")
        self.assertEqual(str(SortInst(mod.Monotone, (type_arg(NatType),))), "Monotone[nat]")


if __name__ == "__main__":
    unittest.main()
