# ruff: noqa: F821
"""Tests for sorts (classes with shapes, operators and invariants) in proofs."""

from __future__ import annotations

import unittest

from holpy.logic import basic
from holpy.logic.pyproof import PyProofError, Sort, compile_source


class Seq(Sort):
    holpy_type = "nat list"
    params = ("n",)

    def invariant(self: Seq[n]):
        return length(self) == n

    def __add__(self: Seq[m], other: Seq[n]) -> Seq[m + n]:
        return append(self, other)

    def __or__(self: Seq[n], other: Seq[n]) -> Seq[n + n]:  # same shape required
        return append(self, other)


class NonEmptySeq(Seq):
    def invariant(self: NonEmptySeq[n]):
        return n > 0

    def first(self: NonEmptySeq[n]) -> nat:
        return nth(self, 0)


def build(sig: str, body: str):  # type: ignore[no-untyped-def]
    return compile_source(f"def f({sig}):\n{body}", filename="t.py", theory_name="list")


class SortTest(unittest.TestCase):
    def setUp(self) -> None:
        basic.load_theory("list")

    def test_operator_shapes_and_invariants_in_a_proof(self) -> None:
        ct = build("m: nat, n: nat, xs: Seq[m], ys: Seq[n]",
                   "    show(length(xs + ys) == m + n)\n"
                   "    assert length(xs + ys) == length(xs) + length(ys) == m + n, "
                   "by(L.length_append, (inv_xs, inv_ys))\n")
        self.assertEqual(str(ct.prop).replace("⟶", "-->"),  # printing depends on global setting
                         "length xs = m --> length ys = n --> length (xs @ ys) = m + n")
        self.assertEqual(ct.check().hyps, ())

    def test_subclass_adds_invariants_to_the_base_ones(self) -> None:
        ct = build("n: nat, xs: NonEmptySeq[n]",
                   "    show(n > 0)\n    assert n > 0, by(inv_xs)\n")
        self.assertIn("length xs = n", str(ct.prop))
        self.assertEqual(ct.check().hyps, ())
        ct = build("n: nat, xs: NonEmptySeq[n]",
                   "    show(length(xs) == n)\n    assert length(xs) == n, by(inv_xs_Seq)\n")
        self.assertEqual(ct.check().hyps, ())

    def test_shape_mismatch_message(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build("m: nat, n: nat, xs: Seq[m], ys: Seq[n]",
                  "    show(length(xs | ys) == m + m)\n    assert length(xs | ys) == m + m\n")
        self.assertIn("`xs | ys`: xs is Seq[m], ys is Seq[n]; expected Seq[m]",
                      str(cm.exception))

    def test_undefined_operator_message(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build("m: nat, n: nat, xs: Seq[m], ys: Seq[n]",
                  "    show(length(xs - ys) == m)\n    assert length(xs - ys) == m\n")
        self.assertIn("Seq[m] does not define `__sub__`; sorts defining it: (none)",
                      str(cm.exception))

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

    def test_eq_is_not_overloadable(self) -> None:
        with self.assertRaises(TypeError):
            class Bad(Sort):
                holpy_type = "nat list"

                def __eq__(self, other):  # type: ignore[no-untyped-def]
                    return True


if __name__ == "__main__":
    unittest.main()
