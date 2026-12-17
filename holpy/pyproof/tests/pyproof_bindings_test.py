"""Steps as bindings: ``k: P = reason``, ``k = L.lemma(h)``, ``return reason``."""

from __future__ import annotations

import unittest

from holpy.logic import basic
from holpy.pyproof import PyProofError, compile_source
from holpy.pyproof.tests import pyproof_fixture_bindings as fx
from holpy.syntax.settings import settings

HEAD = "def f(x: real, y: real):\n    given(h=x < y)\n    show({goal})\n"


class BindingsTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)
        basic.load_theory("real")

    def compile(self, goal: str, body: str):  # type: ignore[no-untyped-def]
        return compile_source(HEAD.format(goal=goal) + body, filename="t.py",
                              theory_name="real", namespace={})

    def fails(self, goal: str, body: str) -> str:
        with self.assertRaises(PyProofError) as cm:
            self.compile(goal, body)
        return str(cm.exception)

    # --- the fixture proofs are kernel-checked -----------------------------------------

    def test_fixture_proofs_check(self) -> None:
        for name, prop in (
                ("real_le_lt_b", "x <= y <--> x < y | x = y"),
                ("has_limit_D2_b", "has_limit f x --> 0 < e --> (?n. abs (f n - x) < e)"),
                ("has_limit_add_b", "has_limit f x --> has_limit g y --> "
                                    "has_limit (%n. f n + g n) (x + y)"),
                ("add_zero_b", "n + 0 = n")):
            with self.subTest(name):
                th = getattr(fx, name).check()
                self.assertEqual(str(th.prop), prop)
                self.assertEqual(getattr(fx, name).compile().gaps, [])

    # --- typed binding ------------------------------------------------------------------

    def test_typed_binding_names_the_fact(self) -> None:
        ct = self.compile("x <= y", "    k: x <= y = L.real_lt_imp_le(h)\n    return k\n")
        self.assertEqual(str(ct.prop), "x < y --> x <= y")

    def test_typed_binding_is_the_assert_step(self) -> None:
        a = self.compile("x <= y", "    assert x <= y, by(L.real_lt_imp_le, h)\n")
        b = self.compile("x <= y", "    k: x <= y = L.real_lt_imp_le(h)\n")
        c = self.compile("x <= y", "    k: x <= y = by(L.real_lt_imp_le, h)\n")
        self.assertEqual(a.prop, b.prop)
        self.assertEqual(a.prop, c.prop)

    def test_typed_binding_fixes_what_the_facts_leave_open(self) -> None:
        ct = self.compile("(x < y) | (x == y)",
                          "    k: (x < y) | (x == y) = L.disjI1(h)\n    return k\n")
        self.assertEqual(str(ct.prop), "x < y --> x < y | x = y")

    def test_typed_binding_without_reason_is_a_fact_in_scope(self) -> None:
        self.compile("x < y", "    k: x < y\n    return k\n")
        self.assertIn("claim is not a fact in scope", self.fails("x <= y", "    k: x <= y\n"))

    def test_typed_binding_chain(self) -> None:
        ct = self.compile("x <= y",
                          "    k: x == x + 0 <= y = by(auto, linarith)\n    return k\n")
        self.assertEqual(str(ct.prop), "x < y --> x <= y")

    def test_underscore_is_not_a_name(self) -> None:
        self.assertIn("`_` marks a step that is not cited", self.fails(
            "x <= y", "    _: x <= y = L.real_lt_imp_le(h)\n    return _\n"))

    def test_wrong_statement_is_reported_at_its_line(self) -> None:
        msg = self.fails("x <= y", "    k: y <= x = L.real_lt_imp_le(h)\n")
        self.assertIn("t.py:4: cannot show `y <= x`", msg)
        self.assertIn("real_lt_imp_le applied to the facts given does not state the claim\n"
                      "    claim: y <= x\n    gives: x <= y", msg)

    def test_target_must_be_a_name(self) -> None:
        self.assertIn("is not a name", self.fails(
            "x <= y", "    a.b: x <= y = L.real_lt_imp_le(h)\n"))

    # --- the statement left out ---------------------------------------------------------

    def test_inferred_statement(self) -> None:
        ct = self.compile("x <= y", "    k = L.real_lt_imp_le(h)\n    return k\n")
        self.assertEqual(str(ct.prop), "x < y --> x <= y")

    def test_inferred_through_an_iff_and_a_nested_call(self) -> None:
        ct = self.compile("x <= y", "    k = L.conjD1(L.real_lt_le(h))\n    return k\n")
        self.assertEqual(str(ct.prop), "x < y --> x <= y")

    def test_proposition_in_scope_is_a_premise(self) -> None:
        ct = self.compile("x <= y", "    k = L.real_lt_imp_le(x < y)\n    return k\n")
        self.assertEqual(str(ct.prop), "x < y --> x <= y")

    def test_values_fill_variables_as_before(self) -> None:
        ct = self.compile("x <= x", "    k = L.real_le_refl(x)\n    return k\n")
        self.assertEqual(str(ct.prop), "x < y --> x <= x")
        ct = self.compile("(x < y) | (x == y)", "    k = L.disjI1(x < y, x == y)\n    return k\n")
        self.assertEqual(str(ct.prop), "x < y --> x < y | x = y")

    def test_undetermined_statement_asks_for_it(self) -> None:
        msg = self.fails("(x < y) | (x == y)", "    k = L.disjI1(h)\n")
        self.assertIn("do not fix ?B", msg)
        self.assertIn("name: <statement> = L.disjI1(h)", msg)

    def test_lemma_that_does_not_apply(self) -> None:
        msg = self.fails("x <= y", "    k = L.conjD1(h)\n")
        self.assertIn("does not apply to the facts given", msg)

    # --- return -------------------------------------------------------------------------

    def test_return_proves_the_statement_shown(self) -> None:
        for body in ("    return L.real_lt_imp_le(h)\n", "    return L.real_lt_imp_le\n",
                     "    return by(L.real_lt_imp_le, h)\n"):
            self.assertEqual(str(self.compile("x <= y", body).prop), "x < y --> x <= y")
        self.assertEqual(str(self.compile("x < y", "    return h\n").prop), "x < y --> x < y")

    def test_return_in_both_branches(self) -> None:
        ct = self.compile("x <= y", "    if x == y:\n"
                                    "        return by(x == y, L.real_le_refl)\n"
                                    "    else:\n        return L.real_lt_imp_le(h)\n")
        self.assertEqual(str(ct.prop), "x < y --> x <= y")

    def test_return_wrong_reason(self) -> None:
        msg = self.fails("x <= y", "    return L.real_le_refl\n")
        self.assertIn("t.py:4: cannot show `x <= y`", msg)

    def test_return_only_where_the_statement_is_shown(self) -> None:
        self.assertIn("`return` gives the proof of the statement being shown", self.fails(
            "x <= y", "    if x == y:\n        return L.real_le_refl\n"))
        self.assertIn("nothing can follow `return`", self.fails(
            "x <= y", "    return L.real_lt_imp_le(h)\n    k: x <= y\n"))

    # --- what a block hands back --------------------------------------------------------

    def test_if_else_hands_back_the_name_both_branches_bind(self) -> None:
        ct = self.compile("x <= y", "    if x == y:\n"
                                    "        r: x <= y = by(x == y, L.real_le_refl)\n"
                                    "    else:\n        r = L.real_lt_imp_le(h)\n"
                                    "    return r\n")
        self.assertEqual(str(ct.prop), "x < y --> x <= y")

    def test_if_hands_back_an_implication(self) -> None:
        ct = self.compile("implies(x == y, x <= y)",
                          "    if x == y:\n"
                          "        r: x <= y = by(x == y, L.real_le_refl)\n"
                          "    return r\n")
        self.assertEqual(str(ct.prop), "x < y --> x = y --> x <= y")

    # --- reader-review fixes ------------------------------------------------------------

    def src(self, body: str, given: str = "A | B, ~A", goal: str = "B"):  # type: ignore[no-untyped-def]
        return compile_source(f"def f(A: bool, B: bool):\n    given({given})\n"
                              f"    show({goal})\n" + body, filename="t.py",
                              theory_name="real", namespace={})

    def test_a_conditional_fact_closes_a_claim_when_its_condition_holds(self) -> None:
        for body in ("    return ha\n", "    b: B = ha\n", "    assert B, by(ha, a)\n"):
            with self.subTest(body):
                ct = self.src(body, given="ha=implies(A, B), a=A")
                self.assertEqual(ct.gaps, [])

    def test_a_conditional_fact_with_a_missing_condition_is_reported(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            self.src("    return ha\n", given="ha=implies(A, B)")
        self.assertIn("a conditional fact whose conditions hold", str(cm.exception))

    def test_a_named_assert_at_the_end_of_an_if_block_is_handed_back(self) -> None:
        ct = self.src("    if A:\n        assert B, by(L.negE_gen, name='from_a')\n"
                      "    if B:\n        assert B, by(auto, name='from_b')\n"
                      "    return L.disjE(from_a, from_b)\n")
        self.assertEqual(ct.gaps, [])

    def test_a_reason_without_a_statement_says_what_to_write(self) -> None:
        for rhs in ("auto", "L.negE_gen", "by(auto)"):
            with self.subTest(rhs):
                with self.assertRaises(PyProofError) as cm:
                    self.src(f"    k = {rhs}\n")
                msg = str(cm.exception)
                self.assertIn(f"k: <statement> = {rhs}", msg)

    def test_a_step_may_reuse_the_name_of_a_variable_or_hypothesis(self) -> None:
        # allowed (the author's choice), though the docs call it bad practice
        self.assertEqual(self.src("    A: A = a\n", given="a=A", goal="A").gaps, [])
        self.assertEqual(self.src("    a: A & A = L.conjI(a, a)\n    return L.conjD1(a)\n",
                                  given="a=A", goal="A").gaps, [])


if __name__ == "__main__":
    unittest.main()
