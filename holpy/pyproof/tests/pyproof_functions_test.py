"""Functions as values: lambda, beta, pointwise equality, operator sorts, inline facts."""

import importlib
import unittest

from holpy.pyproof import PyProofError, compile_module, compile_source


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


class LambdaTest(unittest.TestCase):
    def test_nested_lambda_is_a_term(self) -> None:
        ct = build('''
def f(g: Fn[real, Fn[real, real]], x: real, y: real):
    show((lambda x: (lambda y: g(x)(y)))(y)(x) == g(y)(x))
    assert (lambda x: (lambda y: g(x)(y)))(y)(x) == g(y)(x), by(auto)
''')
        self.assertEqual(ct.check().hyps, ())

    def test_eta_pointwise(self) -> None:
        ct = build('''
def f(g: Fn[real, real]):
    show(g == (lambda y: g(y)))
    for x in real:
        assert g(x) == (lambda y: g(y))(x), by(auto)
''')
        self.assertEqual(ct.check().hyps, ())

    def test_equation_between_two_lambdas_infers_the_parameter(self) -> None:
        ct = build('''
def f(a: Fn[real, real], b: Fn[real, real]):
    show((lambda x: a(b(x))) == (lambda y: a(b(y))))
    for x in real:
        assert (lambda x: a(b(x)))(x) == (lambda y: a(b(y)))(x), by(auto)
''')
        self.assertEqual(ct.check().hyps, ())

    def test_untypable_lambda_says_why(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build('''
def f(a: Fn[real, real]):
    show((lambda x: x) == (lambda y: y))
    ...
''')
        self.assertIn("cannot infer the type of `x`", str(cm.exception))
        self.assertIn("Fn[T, U](lambda ...)", str(cm.exception))  # the way out

    def test_lambda_with_its_type_written_out(self) -> None:
        ct = build('''
def f(x: real):
    show(Pred[real](lambda z: True)(x) and Fn[real, real](lambda y: y)(x) == x)
    assert Pred[real](lambda z: True)(x) and Fn[real, real](lambda y: y)(x) == x, by(auto)
''')
        self.assertEqual(ct.check().hyps, ())

    def test_a_polymorphic_function_types_the_parameter_through_its_other_arguments(self) -> None:
        # `insert` alone says only that `z` has the element type; `s` says which
        ct = build('''
def f(s: Set[real]):
    show((lambda z: insert(z, s)) == (lambda y: insert(y, s)))
    for x in real:
        assert (lambda z: insert(z, s))(x) == (lambda y: insert(y, s))(x), by(auto)
''')
        self.assertEqual(ct.check().hyps, ())

    def test_a_polymorphic_function_alone_does_not_type_the_parameter(self) -> None:
        # `{y}` cannot be read outside its generator, so nothing says what `z` is
        with self.assertRaises(PyProofError) as cm:
            build('''
def f():
    show((lambda z: any(insert(z, {y}) == {y} for y in real)) == (lambda z: any(insert(z, {y}) == {y} for y in real)))
    ...
''')
        self.assertIn("cannot infer the type of `z`", str(cm.exception))

    def test_an_equation_between_two_lambdas_rewrites(self) -> None:
        ct = build('''
def f(a: Fn[real, real], P: Fn[Fn[real, real], bool]):
    given(h=P(lambda x: a(x) + 1))
    show(P(lambda x: 1 + a(x)))
    for x in real:
        e: a(x) + 1 == 1 + a(x) = ring
    fe: (lambda x: a(x) + 1) == (lambda x: 1 + a(x)) = L.extension
    return by(fe, h)
''')
        self.assertEqual(ct.check().hyps, ())


class SorryNameTest(unittest.TestCase):
    def test_sorry_with_name_can_be_cited(self) -> None:
        ct = compile_source('''
def f(x: real):
    show(x + 0 == x)
    assert x + 0 == x, by(sorry, name="e")
    assert x + 0 == x, by(e)
''', filename="t.py", theory_name="real")
        self.assertEqual([g.kind for g in ct.gaps], ["sorry"])

    def test_sorry_as_one_link_of_a_chain(self) -> None:
        ct = compile_source('''
def f(x: real, y: real):
    given(x == y)
    show(x + 0 == y)
    assert x + 0 == x == y, by(sorry, auto)
''', filename="t.py", theory_name="real")
        self.assertEqual([g.kind for g in ct.gaps], ["sorry"])
        self.assertEqual(ct.status, "conditional")


class NatSubtractionTest(unittest.TestCase):
    def test_truncated_subtraction_is_split(self) -> None:
        for src in ("show(t - 1 <= t)\n    assert t - 1 <= t, by(linarith)",
                    "given(~(t == 0))\n    show(t - 1 < t)\n    assert t - 1 < t, by(linarith)",
                    "show(t - u - 1 <= t)\n    assert t - u - 1 <= t, by(linarith)",
                    "given(u <= t)\n    show(u + (t - u) == t)\n"
                    "    assert u + (t - u) == t, by(linarith)"):
            ct = build(f"def f(t: nat, u: nat):\n    {src}\n")
            self.assertEqual(ct.check().hyps, (), src)

    def test_false_claim_is_still_refused(self) -> None:
        with self.assertRaises(PyProofError):
            build("def f(t: nat, u: nat):\n    show(u + (t - u) == t)\n"
                  "    assert u + (t - u) == t, by(linarith)\n")


class OperatorSortTest(unittest.TestCase):
    def test_monotone_maps_and_composition(self) -> None:
        mod = importlib.import_module("holpy.pyproof.tests.pyproof_fixture_functions")
        cm = compile_module(mod)
        verdicts = cm.check()  # exported proofs are parsed back and kernel-checked
        self.assertEqual(set(verdicts), {"monotone_apply", "monotone_comp_apply",
                                         "monotone_comp", "beta_step", "pointwise_comp",
                                         "pointwise_inline"})
        self.assertEqual({v.status for v in verdicts.values()}, {"checked"})

    def test_invariant_is_a_hypothesis_over_the_type_argument(self) -> None:
        mod = importlib.import_module("holpy.pyproof.tests.pyproof_fixture_functions")
        ct = mod.monotone_apply.compile()
        self.assertEqual(str(ct.prop.arg1), "!a. !b. a <= b --> f a <= f b")

    def test_sort_shows_its_type_argument(self) -> None:
        from holpy.pyproof.classes import SortInst, type_arg
        from holpy.kernel.type import NatType
        mod = importlib.import_module("holpy.pyproof.tests.pyproof_fixture_functions")
        self.assertEqual(str(SortInst(mod.Monotone, (type_arg(NatType),))), "Monotone[nat]")


if __name__ == "__main__":
    unittest.main()
