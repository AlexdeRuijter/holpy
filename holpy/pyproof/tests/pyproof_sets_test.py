"""Sets in plain-Python proofs: Set[T], membership, displays, comprehensions, set domains."""

from __future__ import annotations

import unittest

from holpy.kernel import theory
from holpy.logic import basic
from holpy.pyproof import (PyProofError, compile_module, compile_source,
                                 register_aggregate)
from holpy.pyproof.registries import AGGREGATES
from holpy.pyproof.tests import pyproof_fixture_set as fixture
from holpy.syntax.settings import settings


def plain(x: object) -> str:
    return str(x)


class SetTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)
        basic.load_theory("set")

    def src(self, sig: str, body: str, **kw):  # type: ignore[no-untyped-def]
        return compile_source(f"def f({sig}):\n{body}", filename="t.py", theory_name="set",
                              namespace=globals() | {"T": __import__("typing").TypeVar("T")},
                              **kw)

    def prop(self, sig: str, claim: str) -> str:
        ct = self.src(sig, f"    show({claim})\n    ...\n")
        return plain(ct.prop)

    # -- the library facts, re-proved ------------------------------------------------
    def test_library_facts_are_reproved_and_kernel_checked(self) -> None:
        mod = compile_module(fixture, name="pp_set")
        self.assertEqual({i.name: i.status for i in mod.items},
                         {"my_subset_trans": "proved", "my_subset_antisym": "proved",
                          "my_image_subset": "proved", "my_subset_diff": "proved"})
        verdicts = mod.check()
        self.assertEqual(len(verdicts), 4)
        self.assertFalse(any(v.trusted for v in verdicts.values()), verdicts)

    def test_statements_match_the_library(self) -> None:
        mod = compile_module(fixture, name="pp_set")
        with mod.active():
            lib = {n: theory.get_theorem(n, svar=False).prop
                   for n in ("subset_trans", "subset_diff", "image_subset", "subset_antisym")}
            from holpy.pyproof.tyvars import equal_up_to_tyvars
            pairs = {"my_subset_trans": "subset_trans", "my_subset_diff": "subset_diff",
                     "my_image_subset": "image_subset", "my_subset_antisym": "subset_antisym"}
            for mine, theirs in pairs.items():
                ok = equal_up_to_tyvars(mod[mine].result.prop, lib[theirs])
                self.assertTrue(ok, f"{mine}: {mod[mine].result.prop}  vs  {lib[theirs]}")

    # -- syntax ----------------------------------------------------------------------
    def test_membership_and_negation(self) -> None:
        self.assertEqual(self.prop("S: Set[nat], x: nat", "x in S"), "x Mem S")
        self.assertEqual(self.prop("S: Set[nat], x: nat", "x not in S"), "~(x Mem S)")
        self.assertEqual(self.prop("S: Set[nat]", "0 in S"), "0 Mem S")  # a literal takes the element type

    def test_display_and_empty_set(self) -> None:
        self.assertEqual(self.prop("a: nat", "a in {a, 1}"), "a Mem {a, 1}")
        self.assertEqual(self.prop("S: Set[nat]", "S == set()"), "S = {}")
        self.assertEqual(self.prop("", "Set[nat]() <= {1}"), "{} Sub {(1::nat)}")

    def test_universal_set_at_a_type(self) -> None:
        # ``univ`` alone has no element type where nothing else fixes it; ``Set[T].univ`` names it.
        self.assertEqual(self.prop("", "finite(Set[bool].univ)"), "finite (univ::bool set)")
        self.assertEqual(self.prop("x: nat", "x in Set[nat].univ"), "x Mem univ")

    def test_set_operators_and_subset(self) -> None:
        self.assertEqual(self.prop("S: Set[nat], U: Set[nat]", "S | U <= S & U"),
                         "S Un U Sub S Int U")
        self.assertEqual(self.prop("S: Set[nat], U: Set[nat]", "S - U >= set()"),
                         "{} Sub diff S U")

    def test_comprehension(self) -> None:
        self.assertEqual(self.prop("S: Set[nat], k: nat", "{x for x in S} == S"), "S = S")
        self.assertEqual(self.prop("S: Set[nat], k: nat", "{x for x in S if x < k} <= S"),
                         "{x. x Mem S & x < k} Sub S")
        self.assertEqual(self.prop("S: Set[nat]", "{x + 1 for x in S} <= S"),
                         "image (%x. x + 1) S Sub S")
        self.assertEqual(self.prop("n: nat", "{i for i in range(n)} <= {1}"),
                         "{i. i < n} Sub {1}")

    def test_set_domain_in_quantifiers(self) -> None:
        self.assertEqual(self.prop("S: Set[nat]", "all(x <= 3 for x in S)"),
                         "!x. x Mem S --> x <= 3")
        self.assertEqual(self.prop("S: Set[nat]", "any(x == 3 for x in S)"),
                         "?x. x Mem S & x = 3")

    def test_for_block_over_a_set_assumes_membership(self) -> None:
        ct = self.src("S: Set[nat]", "    show(S <= S)\n    for x in S:\n"
                      "        assert x in S\n    assert S <= S, by(L.subsetI)\n")
        self.assertEqual(ct.status, "proved")
        ct.check()

    # -- errors ----------------------------------------------------------------------
    def test_braces_mean_a_dict_and_are_refused(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            self.prop("", "{} == {}")
        self.assertIn("set()", str(cm.exception))

    def test_untyped_empty_set_asks_for_an_annotation(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            self.prop("", "set() == set()")
        self.assertIn("Set[T]()", str(cm.exception))

    def test_wrong_element_type_and_non_set(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            self.prop("S: Set[nat], b: bool", "b in S")
        self.assertIn("is a set of", str(cm.exception))
        with self.assertRaises(PyProofError) as cm:
            self.prop("n: nat", "1 in n")
        self.assertIn("is not a set", str(cm.exception))
        with self.assertRaises(PyProofError) as cm:
            self.prop("S: Set[nat], a: nat, b: bool", "{a, b} <= S")
        self.assertIn("different types", str(cm.exception))

    def test_strict_subset_and_set_of_iterable_are_refused(self) -> None:
        with self.assertRaises(PyProofError):
            self.prop("S: Set[nat]", "S < S")
        with self.assertRaises(PyProofError):
            self.prop("S: Set[nat]", "S == set([1])")

    # -- aggregates over sets -----------------------------------------------------------
    def test_aggregate_over_a_set_uses_the_registered_constant(self) -> None:
        register_aggregate("size_of", "set", "card")
        try:
            self.assertEqual(self.prop("S: Set[nat]", "size_of(x for x in S) == 0"),
                             "card S = 0")
            self.assertEqual(self.prop("S: Set[nat]", "size_of(x + 1 for x in S if x < 3) == 0"),
                             "card {x + 1 for x. x Mem S & x < 3} = 0")
        finally:
            del AGGREGATES[("size_of", "set", None)]

    def test_unregistered_aggregate_over_a_set_says_how_to_register(self) -> None:
        register_aggregate("size_of", "range", "card")  # a name known for another domain
        try:
            with self.assertRaises(PyProofError) as cm:
                self.prop("S: Set[nat]", "size_of(x for x in S) == 0")
            self.assertIn("register_aggregate", str(cm.exception))
        finally:
            del AGGREGATES[("size_of", "range", None)]

    # -- introduction forms (register_intro) ----------------------------------------------
    def test_subset_is_introduced_from_the_pointwise_proof(self) -> None:
        ct = self.src("A: Set[T], B: Set[T]", "    show(A & B <= A)\n    for x in A & B:\n"
                      "        assert x in A, by(auto)\n")
        self.assertEqual(ct.status, "proved")
        ct.check()

    def test_equality_from_two_pointwise_inclusions(self) -> None:
        both = ("    show(A & B == B & A)\n    for x in A & B:\n        assert x in B & A, by(auto)\n"
                "    for y in B & A:\n        assert y in A & B, by(auto)\n")
        ct = self.src("A: Set[T], B: Set[T]", both)
        self.assertEqual(ct.status, "proved")
        ct.check()

    def test_case_split_over_a_union(self) -> None:
        ct = self.src("A: Set[T], B: Set[T], C: Set[T]",
                      "    given(A <= C, B <= C)\n    show(A | B <= C)\n    for x in A | B:\n"
                      "        assert (x in A) | (x in B), by(L.member_union_iff)\n"
                      "        if x in A:\n            assert x in C, by(L.subsetE)\n"
                      "        if x in B:\n            assert x in C, by(L.subsetE)\n"
                      "        assert x in C, by(L.disjE)\n")
        self.assertEqual(ct.status, "proved")
        ct.check()

    def test_assert_without_by_is_closed_by_an_introduction(self) -> None:
        ct = self.src("A: Set[T], B: Set[T]", "    show(A & B <= A)\n    for x in A & B:\n"
                      "        assert x in A, by(auto)\n    assert A & B <= A\n")
        self.assertEqual(ct.status, "proved")

    def test_nothing_matches_lists_the_forms_tried_and_both_spellings(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            self.src("A: Set[T], B: Set[T]", "    show(A & B == B & A)\n    for x in A & B:\n"
                     "        assert x in B & A, by(auto)\n")
        msg = str(cm.exception)
        self.assertIn("(`A & B == B & A`)", msg)  # the source form
        self.assertIn("A Int B = B Int A", msg)  # the kernel form
        self.assertIn("introduction forms tried", msg)
        for name in ("subset_antisym", "set_equal_iff"):  # the forms that conclude `A = B`
            self.assertIn(name, msg)
        self.assertNotIn("subsetI", msg)  # concludes `A ⊆ B`: not a form of this claim

    def test_a_false_claim_reports_the_failing_step_not_the_ending(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            self.src("A: Set[T], B: Set[T]", "    show(A <= A & B)\n    for x in A:\n"
                     "        assert x in A & B, by(auto)\n")
        self.assertIn("cannot show `x in A & B`", str(cm.exception))

    def test_register_intro_is_a_registry(self) -> None:
        from holpy.pyproof.registries import INTROS, register_intro
        self.assertIn("subsetI", INTROS)
        n = len(INTROS)
        register_intro("subsetI")  # idempotent
        self.assertEqual(len(INTROS), n)


if __name__ == "__main__":
    unittest.main()
