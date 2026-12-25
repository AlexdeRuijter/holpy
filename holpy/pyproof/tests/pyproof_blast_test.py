"""``by(blast)``: first-order reasoning with sets and arithmetic, without an oracle."""

from __future__ import annotations

import unittest

from holpy.kernel import theory
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.logic import context
from holpy.pyproof import PyProofError, compile_source, quotients, tableau
from holpy.syntax import parser

VARS = {"s": "real set", "t": "real set", "a": "real", "b": "real", "c": "real", "x": "real",
        "f": "real => real", "m": "nat", "n": "nat", "k": "nat", "i": "int", "P": "nat => bool",
        "g": "nat => nat"}


def prove(goal: str, *facts: str) -> ProofTerm:
    """A checked proof of ``goal`` from ``facts``, with no gap and no oracle."""
    claim = parser.parse_term(goal)
    pt = tableau.prove(claim, [ProofTerm.assume(parser.parse_term(f)) for f in facts])
    rpt = ProofReport()
    th = theory.check_proof(pt.export(), rpt)
    assert th.prop == claim, th
    assert set(th.hyps) <= {parser.parse_term(f) for f in facts}, th
    assert not rpt.gaps, rpt.gaps
    evaluated = rpt.macros_eval - {"nat_const_less_eq", "nat_const_ineq", "nat_const_less"}
    assert not any(theory.global_macros[name].level == 0 for name in evaluated), evaluated
    return pt


class BlastTest(unittest.TestCase):
    def setUp(self) -> None:
        context.set_context("rat", vars=VARS)

    def test_connectives_and_quantifiers(self) -> None:
        prove("(∀y. P y ⟶ P (g y)) ⟶ P m ⟶ P (g (g m))")
        prove("¬(∀y. P y) ⟷ (∃y. ¬P y)")
        prove("(∃y. ∀z::nat. y = z ⟶ P z) ⟶ (∃z. P z)")
        prove("∃y. P y ⟶ (∀z. P z)")  # the drinker

    def test_sets(self) -> None:
        prove("s ∩ t ⊆ s ∪ t")
        prove("insert x s = s ⟷ x ∈ s")
        prove("s ⊆ t", "s ∪ t = t")
        prove("c ∈ s ∪ t", "∀a. ∀b. ∀c. a ∈ s ⟶ b ∈ s ⟶ a ≤ c ⟶ c ≤ b ⟶ c ∈ s", "a ∈ s", "b ∈ s",
              "a ≤ c", "c ≤ b")

    def test_equations_are_used_as_congruences(self) -> None:
        prove("f a = f b", "a = b")
        prove("f (a + b) = f (b + a)")
        prove("¬(a = b)", "¬(f a = f b)")

    def test_arithmetic_on_the_number_types(self) -> None:
        prove("∃y. a < y ∧ y < b", "a < b")
        prove("m < n ⟶ (∃k. n = m + k ∧ 0 < k)")
        prove("m - n + n = (if n ≤ m then m else n)")
        prove("max a b = a ∨ max a b = b")
        prove("abs (a - c) ≤ abs (a - b) + abs (b - c)")
        prove("i < 1 ⟶ i ≤ 0")

    def test_products_and_quotients(self) -> None:
        prove("0 ≤ a * a + b * b")
        prove("a / b * b = a", "¬(b = 0)")
        prove("a / c < b / c", "0 < c", "a < b")
        prove("a = 0", "a * a = 0")

    def test_no_proof_is_an_error(self) -> None:
        for goal in ("a < b ⟶ b < a", "∃n::nat. n < 0", "∃y. P y", "s ∪ t ⊆ s"):
            with self.subTest(goal), self.assertRaises(tableau.BlastFail):
                prove(goal)

    def test_by_blast(self) -> None:
        src = ("def t(a: real, b: real, s: Set[real]):\n"
               "    given(h=a in s, h2=all(x <= b for x in s))\n    show(a <= b)\n"
               "    return by(blast, h, h2)\n")
        pt = compile_source(src, filename="t.py", theory_name="rat", namespace={})
        self.assertFalse(pt.oracles)
        pt.check()
        with self.assertRaises(PyProofError) as cm:
            compile_source(src.replace("a <= b)", "a < b)"), filename="t.py", theory_name="rat",
                           namespace={})
        self.assertIn("t.py:4: by(blast) found no proof of `a < b`", str(cm.exception))


class QuotientsTest(unittest.TestCase):
    def setUp(self) -> None:
        context.set_context("rat", vars=VARS)

    def test_a_denominator_that_can_be_zero_stays(self) -> None:
        """``a / b * b = a`` is false for ``b = 0``, since ``a / 0 = 0``."""
        with self.assertRaises(tableau.BlastFail):
            prove("a / b * b = a")
        self.assertTrue(quotients.has_quotient(parser.parse_term("a / b * b = a")))


if __name__ == "__main__":
    unittest.main()
