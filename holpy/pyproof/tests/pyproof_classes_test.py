# ruff: noqa: F821
"""Tests for sorts (classes with shapes, operators and invariants) in proofs."""

from __future__ import annotations

import unittest

from holpy.syntax.settings import settings
from holpy.logic import basic
from holpy.pyproof import L, PyProofError, Sort, closure, compile_source, inv  # noqa: F401


def plain(x: object) -> str:
    """ASCII spelling of a printed term (the arrow/quantifier style is a global setting)."""
    out = str(x)
    for a, b in (("⟷", "<-->"), ("⟶", "-->"), ("∀", "!"), ("¬", "~"), ("≠", "~="), ("≤", "<=")):
        out = out.replace(a, b)
    return out


class Seq(Sort):
    holpy_type = "nat list"
    params = ("n",)

    def invariant(self: Seq[n]):
        return length(self) == n

    @closure(L.length_append)
    def __add__(self: Seq[m], other: Seq[n]) -> Seq[m + n]:
        return append(self, other)

    def __getitem__(self: Seq[n], i: nat) -> nat:
        return nth(self, i)

    def __rmul__(self: Seq[n], k: nat) -> nat:  # `k * xs`: reflected, left has no sort
        return k * length(self)

    def __le__(self: Seq[n], other: Seq[n]) -> bool:
        return length(self) <= length(other)

    def __or__(self: Seq[n], other: Seq[n]) -> Seq[n + n]:  # same shape required
        return append(self, other)


class NonEmptySeq(Seq):
    def invariant(self: NonEmptySeq[n]):
        return n > 0

    def first(self: NonEmptySeq[n]) -> nat:
        return nth(self, 0)


class PosSeq(Seq):
    def invariant_pos(self: PosSeq[n]):  # a quantified invariant; several per class
        return all(nth(self, i) > 0 for i in range(n))

    def invariant_nonempty(self: PosSeq[n]):
        return n > 0


class A1(Seq):
    def foo(self: A1[n]) -> nat:
        return n


class A2(Seq):
    def foo(self: A2[n]) -> nat:
        return n + 1


class Rep(Sort):
    holpy_type = "nat list"
    __source__ = """
class Rep(Sort):
    holpy_type = "nat list"
    def size(self: Rep) -> nat:
        return length(self)
"""


class Grid(Sort):
    holpy_type = "nat list list"
    params = ("m", "n")

    def __getitem__(self: Grid[m, n], i: nat, j: nat) -> nat:
        return nth(nth(self, i), j)


def build(sig: str, body: str):  # type: ignore[no-untyped-def]
    return compile_source(f"def f({sig}):\n{body}", filename="t.py", theory_name="list",
                          namespace=globals())


class SortTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode  # message texts are compared: print ASCII whatever ran before
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)
        basic.load_theory("list")

    def test_operator_shapes_and_invariants_in_a_proof(self) -> None:
        ct = build("m: nat, n: nat, xs: Seq[m], ys: Seq[n]",
                   "    show(length(xs + ys) == m + n)\n"
                   "    assert length(xs + ys) == length(xs) + length(ys) == m + n, "
                   "by(L.length_append, (inv(xs), inv(ys)))\n")
        self.assertEqual(plain(ct.prop), "length xs = m --> length ys = n --> "
                         "length (xs @ ys) = m + n")
        self.assertEqual(ct.check().hyps, ())

    def test_subclass_adds_invariants_to_the_base_ones(self) -> None:
        ct = build("n: nat, xs: NonEmptySeq[n]",
                   "    show(n > 0)\n    assert n > 0, by(inv(xs))\n")
        self.assertIn("length xs = n", plain(ct.prop))
        self.assertEqual(ct.check().hyps, ())
        ct = build("n: nat, xs: NonEmptySeq[n]",
                   "    show(length(xs) == n)\n    assert length(xs) == n, by(inv(xs, Seq))\n")
        self.assertEqual(ct.check().hyps, ())

    def test_shape_mismatch_message(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build("m: nat, n: nat, xs: Seq[m], ys: Seq[n]",
                  "    show(length(xs | ys) == m + m)\n    assert length(xs | ys) == m + m\n")
        self.assertIn("`xs | ys`: xs is Seq[m], ys is Seq[n]; expected Seq[m]",
                      plain(cm.exception))

    def test_undefined_operator_message(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build("m: nat, n: nat, xs: Seq[m], ys: Seq[n]",
                  "    show(length(xs - ys) == m)\n    assert length(xs - ys) == m\n")
        self.assertIn("Seq[m] does not define `__sub__`; sorts defining it: (none)",
                      plain(cm.exception))

    def test_missing_invariant_message_and_discharge(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build("n: nat, xs: Seq[n]",
                  "    show(xs.first() == nth(xs, 0))\n    assert xs.first() == nth(xs, 0)\n")
        msg = str(cm.exception)
        self.assertIn("needs `xs` (Seq[n]) to be a NonEmptySeq, i.e. the fact `0 < n`", msg)
        self.assertIn("length xs = n", msg)  # facts in scope are listed
        ok = build("n: nat, xs: Seq[n]",
                   "    given(h=n > 0)\n    show(xs.first() == nth(xs, 0))\n"
                   "    assert xs.first() == nth(xs, 0), by(auto)\n")
        self.assertEqual(ok.check().hyps, ())

    def test_dunder_syntax_subscript_comparison_reflected(self) -> None:
        ct = build("n: nat, xs: Seq[n], ys: Seq[n]",
                   "    given(xs <= ys)\n    show(length(xs) <= length(ys))\n"
                   "    assert length(xs) <= length(ys)\n")
        self.assertIn("length xs <= length ys", plain(ct.prop))
        ct = build("n: nat, xs: Seq[n]",
                   "    show(xs[0] == nth(xs, 0))\n    assert xs[0] == nth(xs, 0), by(auto)\n")
        self.assertEqual(ct.check().hyps, ())
        ct = build("m: nat, n: nat, g: Grid[m, n]",
                   "    show(g[0, 1] == nth(nth(g, 0), 1))\n"
                   "    assert g[0, 1] == nth(nth(g, 0), 1), by(auto)\n")
        self.assertEqual(ct.check().hyps, ())
        ct = build("n: nat, xs: Seq[n]",
                   "    show(2 * xs == 2 * length(xs))\n"
                   "    assert 2 * xs == 2 * length(xs), by(auto)\n")
        self.assertEqual(ct.check().hyps, ())

    def test_shapes_agree_up_to_normalisation(self) -> None:
        with self.assertRaises(PyProofError) as cm:  # reads fine; fails only at the end
            build("m: nat, n: nat, xs: Seq[m], ys: Seq[n]",
                  "    show(length((xs + ys) | (ys + xs)) == (m + n) + (n + m))\n"
                  "    assert n == n, by(auto)\n")
        self.assertIn("ends without showing its claim", plain(cm.exception))
        with self.assertRaises(PyProofError) as cm:
            build("m: nat, n: nat, xs: Seq[m], ys: Seq[n]",
                  "    show(length(xs | ys) == m + m)\n    assert length(xs | ys) == m + m\n")
        self.assertIn("m and n are not equal by normalisation", plain(cm.exception))

    def test_ambiguous_subclass_method_is_an_error(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build("n: nat, xs: Seq[n]", "    show(xs.foo() == n)\n    assert xs.foo() == n\n")
        self.assertIn("defined by several subclasses: A1, A2", plain(cm.exception))

    def test_sorts_resolve_through_the_given_namespace(self) -> None:
        with self.assertRaises(PyProofError) as cm:  # Seq is not in this namespace
            compile_source("def f(n: nat, xs: Seq[n]):\n    show(n == n)\n    assert n == n\n",
                           theory_name="list", namespace={})
        self.assertIn("annotation", plain(cm.exception))

    def test_closure_lemma_derives_the_invariant_of_a_compound_value(self) -> None:
        ct = build("m: nat, n: nat, xs: Seq[m], ys: Seq[n]",
                   "    show(length(xs + ys) == m + n)\n"
                   "    assert length(xs + ys) == m + n, by(inv(xs + ys))\n")
        self.assertEqual(ct.check().hyps, ())
        ct = build("m: nat, n: nat, xs: Seq[m], ys: Seq[n]",  # nested: inner closure first
                   "    show(length(xs + ys + xs) == m + n + m)\n"
                   "    assert length(xs + ys + xs) == m + n + m, by(inv(xs + ys + xs))\n")
        self.assertEqual(ct.check().hyps, ())
        ct = build("m: nat, n: nat, xs: Seq[m], ys: Seq[n]",  # shapes compared up to nat_norm
                   "    show(length(xs + (ys + xs)) == m + (n + m))\n"
                   "    assert length(xs + (ys + xs)) == m + (n + m), by(inv(xs + (ys + xs)))\n")
        self.assertEqual(ct.check().hyps, ())
        with self.assertRaises(PyProofError) as cm:  # no @closure on __or__
            build("n: nat, xs: Seq[n], ys: Seq[n]",
                  "    show(length(xs | ys) == n + n)\n"
                  "    assert length(xs | ys) == n + n, by(inv(xs | ys))\n")
        self.assertIn("no closure lemma declared for Seq.__or__", plain(cm.exception))

    def test_quantified_and_several_invariants(self) -> None:
        ct = build("n: nat, xs: PosSeq[n], i: nat",
                   "    given(i < n)\n    show(0 < nth(xs, i))\n"
                   "    assert 0 < n, by(inv(xs, PosSeq))\n"
                   "    assert 0 < nth(xs, i), by(inv(xs, PosSeq))\n")
        self.assertEqual(ct.check().hyps, ())

    def test_source_attribute_for_sorts_without_a_file(self) -> None:
        ct = build("xs: Rep", "    show(xs.size() == length(xs))\n"
                   "    assert xs.size() == length(xs), by(auto)\n")
        self.assertEqual(ct.check().hyps, ())

    def test_multiple_generators_and_inequality(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build("n: nat, P: Fn[nat, nat, bool]",
                  "    show(all(P(i)(j) != ~P(i)(j) for i in range(n) for j in range(n)))\n"
                  "    assert n == n, by(auto)\n")
        self.assertIn("!i. !j. i < n --> j < n --> ~(P i j <--> ~(P i j))", plain(cm.exception))

    def test_eq_is_not_overloadable(self) -> None:
        with self.assertRaises(TypeError):
            class Bad(Sort):
                holpy_type = "nat list"

                def __eq__(self, other):  # type: ignore[no-untyped-def]
                    return True


if __name__ == "__main__":
    unittest.main()
