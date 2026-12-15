"""Tests for the plain-Python proof front end."""

from __future__ import annotations

import unittest
from typing import TypeVar

from holpy.kernel import theory
from holpy.kernel.thm import Thm
from holpy.syntax.settings import settings
from holpy.logic import basic, context
from holpy.pyproof import (RESOLVERS, PyProofError, compile_source, equal_up_to_tyvars,
                                 register_resolver)
from holpy.pyproof.example import (all_conj_distrib, all_conj_range, cases_example,
                                         exists_mono, mult_2, resolution_left)

T = TypeVar("T")
HEADER = "def f(A: bool, B: bool):\n"


def plain(x: object) -> str:
    """ASCII spelling of a printed term (the arrow/quantifier style is a global setting)."""
    out = str(x)
    for a, b in (("⟷", "<-->"), ("⟶", "-->"), ("∀", "!"), ("¬", "~"), ("≠", "~="), ("≤", "<=")):
        out = out.replace(a, b)
    return out


class PyProofTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode  # message texts are compared: print ASCII whatever ran before
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)
        basic.load_theory("logic_base")
        context.set_context("logic_base")

    def src(self, body: str, **kw):  # type: ignore[no-untyped-def]
        return compile_source(HEADER + body, filename="t.py", **kw)

    def test_examples_check_and_match_library(self) -> None:
        for lazy, thy in ((resolution_left, "logic_base"), (mult_2, "nat"),
                           (all_conj_distrib, "logic")):
            ct = lazy.compile()
            thm = ct.check()
            basic.load_theory(thy)
            lib = theory.get_theorem(lazy.__name__, svar=False).prop
            self.assertTrue(equal_up_to_tyvars(thm.prop, lib), lazy.__name__)
            self.assertEqual(thm.hyps, ())

    def test_new_construct_examples_check(self) -> None:
        for lazy in (exists_mono, cases_example):
            ct = lazy.compile()
            self.assertEqual(ct.check().hyps, (), lazy.__name__)
            self.assertEqual(ct.oracles, set())

    def test_equal_up_to_tyvars_distinguishes_structure(self) -> None:
        basic.load_theory("logic")
        lib = theory.get_theorem("all_conj_distrib", svar=False).prop
        other = theory.get_theorem("forall_elim", svar=False).prop
        self.assertTrue(equal_up_to_tyvars(lib, lib))
        self.assertFalse(equal_up_to_tyvars(lib, other))

    def test_step_counts(self) -> None:
        self.assertEqual(resolution_left.compile().steps, 3)
        self.assertEqual(mult_2.compile().steps, 1)
        ct = all_conj_distrib.compile()
        self.assertEqual((ct.steps, len(ct.export().items)), (5, 8))  # library proof: 13

    def test_named_fact_and_forall_instance(self) -> None:
        ct = compile_source(
            "def f(P: Pred[T], a: T):\n    given(h=all(P(x) for x in T))\n"
            "    show(P(a) & P(a))\n    assert P(a), by(h, name=\"k\")\n"
            "    assert P(a) & P(a), by(L.conjI, k)\n", filename="t.py", theory_name="logic")
        self.assertEqual(ct.check().hyps, ())

    def test_range_domain_and_auto(self) -> None:
        ct = all_conj_range.compile()
        self.assertEqual(ct.check().prop, ct.prop)
        self.assertIn("i < n", plain(ct.prop))

    def test_auto_closes_nat_ring_identity_and_reports_failure(self) -> None:
        ok = compile_source("def f(n: nat):\n    show((n+1)*(n+1) == n*n + 2*n + 1)\n"
                            "    assert (n+1)*(n+1) == n*n + 2*n + 1, by(auto)\n",
                            filename="t.py", theory_name="nat")
        self.assertEqual(ok.check().hyps, ())
        with self.assertRaises(PyProofError) as cm:
            compile_source("def f(n: nat):\n    show(n == n + 1)\n"
                           "    assert n == n + 1, by(auto)\n", filename="t.py",
                           theory_name="nat")
        self.assertIn("by(auto) could not close", plain(cm.exception))

    def test_no_trusted_macros_or_oracles_in_any_example(self) -> None:
        """Every example is accepted with zero evaluated (trusted) macros and no gaps."""
        from holpy.kernel.report import ProofReport
        ring = compile_source("def f(n: nat):\n    show((n+1)*(n+1) == n*n + 2*n + 1)\n"
                              "    assert (n+1)*(n+1) == n*n + 2*n + 1, by(auto)\n",
                              filename="t.py", theory_name="nat")
        cts = [t.compile() for t in (resolution_left, mult_2, all_conj_distrib,
                                     all_conj_range)] + [ring]
        for ct in cts:
            rpt = ProofReport()
            ct.check(rpt)
            self.assertEqual(rpt.macros_eval, set(), ct.name)
            self.assertEqual(rpt.gaps, [], ct.name)
            self.assertNotIn("z3", {i.rule for i in ct.export().items}, ct.name)

    def test_mixed_relation_chains(self) -> None:
        from holpy.kernel.report import ProofReport
        cases = {
            "n + 0 <= n + m": "n + 0 == n <= n + m, by(L.add_0_right, L.le_add)",
            "n <= n + m + k": "n <= n + m <= n + m + k, by(L.le_add, L.le_add)",
            "n <= m + n": "n <= n + m == m + n, by(L.le_add, L.add_comm)",
        }
        for claim, step in cases.items():
            ct = compile_source(
                f"def f(n: nat, m: nat, k: nat):\n    show({claim})\n    assert {step}\n",
                filename="t.py", theory_name="nat")
            rpt = ProofReport()
            self.assertEqual(ct.check(rpt).hyps, (), claim)
            self.assertEqual(rpt.macros_eval, set(), claim)

    def test_chain_with_fact_reason_and_failing_chain_reports_line(self) -> None:
        ct = compile_source(
            "def f(n: nat, m: nat, k: nat):\n    given(h=n == m)\n    show(n <= m + k)\n"
            "    assert n == m <= m + k, by(h, L.le_add)\n",
            filename="t.py", theory_name="nat")
        self.assertEqual(ct.check().prop, ct.prop)
        with self.assertRaises(PyProofError) as cm:
            compile_source("def f(n: nat, m: nat):\n    show(n < m)\n"
                           "    assert n <= n + m < n + m + 1, by(L.le_add, auto)\n",
                           filename="t.py", theory_name="nat")
        self.assertIn("t.py:3", plain(cm.exception))

    def test_case_splits(self) -> None:
        elif_ = self.src("    given(A | B, implies(A, A & B | ~B), implies(B, A | B))\n"
                         "    show(A | B)\n    if A:\n        assert A | B, by(auto)\n"
                         "    elif B:\n        assert A | B, by(auto)\n")
        self.assertEqual(elif_.check().hyps, ())
        else_ = self.src("    given(B)\n    show(B)\n    if A:\n        assert B\n"
                         "    else:\n        assert B\n")
        self.assertEqual(else_.check().hyps, ())
        with self.assertRaises(PyProofError) as cm:  # no fact A | B in scope
            self.src("    given(implies(A, B), implies(B, B))\n    show(B)\n    if A:\n"
                     "        assert B, by(auto)\n    elif B:\n        assert B, by(auto)\n")
        self.assertIn("needs the fact", plain(cm.exception))
        with self.assertRaises(PyProofError) as cm:  # branches disagree
            self.src("    given(A, B)\n    show(A)\n    if A:\n        assert A\n"
                     "    else:\n        assert B\n")
        self.assertIn("different claims", plain(cm.exception))

    def test_exists_intro_and_choose(self) -> None:
        intro = compile_source(
            "def f(P: Pred[T], a: T):\n    given(h=P(a))\n    show(any(P(x) for x in T))\n"
            "    assert any(P(x) for x in T), by(witness=a)\n",
            filename="t.py", theory_name="logic")
        self.assertEqual(intro.check().hyps, ())
        elim = compile_source(
            "def f(P: Pred[T], Q: Pred[T]):\n    given(h=any(P(x) for x in T),\n"
            "          hp=all(implies(P(x), Q(x)) for x in T))\n"
            "    show(any(Q(x) for x in T))\n    k = choose(h)\n"
            "    assert Q(k), by(hp)\n"
            "    assert any(Q(x) for x in T), by(witness=k)\n",
            filename="t.py", theory_name="logic")
        self.assertEqual(elim.check().hyps, ())
        with self.assertRaises(PyProofError) as cm:  # the claim may not mention k
            compile_source(
                "def f(P: Pred[T]):\n    given(h=any(P(x) for x in T))\n"
                "    show(any(P(x) for x in T))\n    k = choose(h)\n    assert P(k)\n",
                filename="t.py", theory_name="logic")
        self.assertIn("mentions the chosen", plain(cm.exception))

    def test_oracle_resolver_is_recorded_and_named(self) -> None:
        from holpy.kernel.proofterm import ProofTerm
        from holpy.pyproof import RESOLVERS, register_resolver

        @register_resolver("dummy_oracle", oracle=True)
        def _dummy(c, st, claim, cited, facts):  # type: ignore[no-untyped-def]
            return ProofTerm.sorry(Thm(claim, ()))
        try:
            ct = self.src("    given(A)\n    show(A)\n    assert A, by(dummy_oracle)\n")
            self.assertEqual(ct.oracles, {"dummy_oracle"})
            ok = self.src("    given(A)\n    show(A)\n    assert A\n")
            self.assertEqual(ok.oracles, set())
        finally:
            del RESOLVERS["dummy_oracle"]

    def test_unknown_domain_lists_known(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            compile_source("def f(n: nat):\n    show(n == n)\n    for i in Fin(n):\n"
                           "        assert i == i, by(auto)\n", filename="t.py", theory_name="nat")
        self.assertIn("range", plain(cm.exception))

    def test_register_domain_extends_for(self) -> None:
        from holpy.kernel.type import NatType
        from holpy.pyproof import DOMAINS, Domain, register_domain
        register_domain("Pos")(lambda c, e: Domain(NatType))
        try:
            ct = compile_source("def f(n: nat):\n    show(all(i == i for i in Pos))\n"
                                "    for i in Pos:\n        assert i == i, by(auto)\n",
                                filename="t.py", theory_name="nat")
            self.assertEqual(ct.check().prop, ct.prop)
        finally:
            del DOMAINS["Pos"]

    def test_for_variable_must_be_fresh(self) -> None:
        with self.assertRaises(PyProofError):
            compile_source(
                "def f(P: Pred[T], a: T):\n    given(P(a))\n"
                "    show(all(P(a) for a in T))\n    for a in T:\n"
                "        assert P(a)\n", filename="t.py", theory_name="logic")

    def test_error_lines_are_file_lines(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            compile_source("\n\n" + HEADER + "    given(A | B, ~A)\n    show(B)\n"
                           "    assert B, by(disjEE)\n", filename="t.py")
        self.assertIn("t.py:6", plain(cm.exception))
        self.assertIn("nearest", plain(cm.exception))
        self.assertIn("disjE", plain(cm.exception))

    def test_missing_premise_is_named(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            self.src("    given(A | B)\n    show(B)\n    assert B, by(L.disjE)\n")
        msg = str(cm.exception)
        self.assertIn("premise 2 of 3", msg)
        self.assertIn("facts in scope", msg)

    def test_given_show_only_at_start(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            self.src("    given(A)\n    show(A)\n    given(B)\n    assert A\n")
        self.assertIn("only allowed at the start", plain(cm.exception))
        with self.assertRaises(PyProofError):
            self.src("    show(A)\n    given(A)\n    assert A\n")

    def test_library_facts_are_cited_as_L_name(self) -> None:
        ct = self.src("    given(A | B, ~A)\n    show(B)\n    if A:\n"
                      "        assert B, by(L.negE_gen)\n    if B:\n        assert B\n"
                      "    assert B, by(L.disjE)\n")
        self.assertEqual(ct.check().hyps, ())

    def test_equation_closes_by_symmetry(self) -> None:
        ct = compile_source("def f(n: nat):\n    show(n == n + 0)\n"
                            "    assert n + 0 == n, by(L.add_0_right)\n", filename="t.py",
                            theory_name="nat")
        self.assertEqual(ct.check().hyps, ())

    def test_and_or_not_are_read_as_terms(self) -> None:
        ct = self.src("    given(A and B)\n    show(not (not A) or B)\n    ...\n")
        self.assertEqual(plain(ct.prop), "A & B --> ~~A | B")

    def test_bare_library_name_is_rejected_with_the_L_spelling(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            self.src("    given(A | B)\n    show(B)\n    assert B, by(disjE)\n")
        self.assertIn("cite library facts as `L.disjE`", str(cm.exception))

    def test_keep_going_gives_conditional_result(self) -> None:
        ct = self.src("    given(A | B, ~A)\n    show(B)\n    if A:\n        assert B\n"
                      "    if B:\n        assert B\n    assert B, by(L.disjE)\n",
                      keep_going=True)
        self.assertTrue(ct.conditional)
        self.assertEqual(len(ct.gaps), 1)
        self.assertEqual(ct.check().prop, ct.prop)
        with self.assertRaises(Exception):
            theory.check_proof(ct.export(), no_gaps=True)

    def test_wrong_chain_link_is_reported(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            compile_source("def f(n: nat):\n    show(2 * n == n + n)\n"
                           "    assert 2 * n == (1 + 1) * n == n + n, by(\n"
                           "        (L.bit0_def, L.nat_of_nat_def), L.mult_1_left)\n",
                           filename="t.py", theory_name="nat")
        self.assertIn("link 2", plain(cm.exception))

    def test_oracle_must_be_named_and_is_not_silent(self) -> None:
        from holpy.prover import z3wrapper
        if not z3wrapper.z3_loaded:
            self.skipTest("z3-solver is not installed")
        ct = self.src("    given(A)\n    show(A)\n    assert A, by(z3)\n")
        self.assertEqual((ct.oracles, ct.oracle_steps), ({"z3"}, [(4, "z3")]))
        self.assertEqual(self.src("    given(A)\n    show(A)\n    assert A\n").oracles, set())

    def test_product_is_the_flat_form_and_nested_for_is_not(self) -> None:
        head = "def f(P: Fn[nat, nat, bool], n: nat, m: nat):\n"
        flat = ("    given(h=all(P(i, j) for i in range(m) for j in range(n)))\n"
                "    show(all(P(i, j) for i in range(m) for j in range(n)))\n")
        ct = compile_source(head + flat + "    for i, j in product(range(m), range(n)):\n"
                            "        assert P(i, j), by(h)\n", filename="t.py",
                            theory_name="nat")
        self.assertEqual(ct.check().hyps, ())
        self.assertIn("!i. !j. i < m --> j < n -->", plain(ct.prop))
        with self.assertRaises(PyProofError) as cm:  # nested for: a different shape
            compile_source(head + flat + "    for i in range(m):\n        for j in range(n):\n"
                           "            assert P(i, j), by(h)\n", filename="t.py",
                           theory_name="nat")
        self.assertIn("differs only in quantifier order", plain(cm.exception))
        self.assertIn("product(D, E)", plain(cm.exception))

    def test_for_block_exports_every_claim(self) -> None:
        ct = compile_source(
            "def f(P: Pred[nat], Q: Pred[nat], n: nat):\n"
            "    given(h=all(P(i) & Q(i) for i in range(n)))\n"
            "    show(all(P(i) for i in range(n)))\n"
            "    for i in range(n):\n"
            "        assert P(i) & Q(i), by(h)\n"
            "        assert P(i), by(L.conjD1)\n"
            "        assert Q(i), by(L.conjD2, name=\"q\")\n"
            "    assert all(P(i) for i in range(n))\n", filename="t.py", theory_name="nat")
        self.assertEqual(ct.check().hyps, ())

    def test_premise_search_chains_forall_facts_and_reports_dead_ends(self) -> None:
        head = ("def f(P: Pred[T], Q: Pred[T], R: Pred[T], a: T):\n"
                "    given(h=all(implies(P(x), Q(x)) for x in T), g=all(implies(Q(x), R(x)) for x in T),"
                " pa=P(a))\n    show(R(a) & Q(a))\n")
        ct = compile_source(head + "    assert R(a) & Q(a), by(L.conjI)\n", filename="t.py",
                            theory_name="logic")
        self.assertEqual(ct.check().hyps, ())
        self.assertTrue(any("R a" in u for u in ct.uses))
        bad = head.replace(", pa=P(a)", "") + "    assert R(a) & Q(a), by(L.conjI)\n"
        with self.assertRaises(PyProofError) as cm:
            compile_source(bad, filename="t.py", theory_name="logic")
        self.assertIn("search for it, to the first dead end", str(cm.exception))

    def test_rewriting_both_directions_instances_and_rewrite_then_close(self) -> None:
        head = "def f(n: nat, m: nat):\n"
        for body in ("    show(n == 1 * n)\n    assert n == 1 * n, by(L.mult_1_left)\n",  # backward
                     "    show(n == 1 * n)\n    assert n == 1 * n, by(L.mult_1_left(n=n))\n",
                     "    given(h=1 * n <= m)\n    show(n <= m)\n"
                     "    assert n <= m, by(L.mult_1_left, h)\n"):  # rewrite the claim, then close
            ct = compile_source(head + body, filename="t.py", theory_name="nat")
            self.assertEqual(ct.check().hyps, ())
        with self.assertRaises(PyProofError) as cm:
            compile_source(head + "    show(n == m * 1)\n    assert n == m * 1, by(L.mult_1_left)\n",
                           filename="t.py", theory_name="nat")
        self.assertIn("mult_1_left does not rewrite n in either direction", str(cm.exception))

    def test_notation_registries_unary_unit_and_literal_error(self) -> None:
        from holpy.pyproof import registries
        registries.register_unary("-", "nat", "Suc")  # `-n` is `Suc n`, just to see the hook
        registries.register_unit("nat", "zero", "(0::nat)")
        try:
            ct = compile_source("def f(n: nat):\n    show(-n == Suc(n))\n"
                                "    assert -n == Suc(n), by(auto)\n", filename="t.py",
                                theory_name="nat")
            self.assertEqual(ct.check().hyps, ())
            ct = compile_source("def f(n: nat):\n    show(n + zero == n)\n"
                                "    assert n + zero == n, by(auto)\n", filename="t.py",
                                theory_name="nat")
            self.assertEqual(ct.check().hyps, ())
        finally:
            registries.UNARY.clear()
            registries.UNITS.clear()

    def test_annotation_names_are_typevars_theory_types_or_errors(self) -> None:
        basic.load_theory("real")
        ct = compile_source("def f(x: real, u: Fn[nat, real]):\n    given(h=u(0) == x)\n"
                            "    show(u(0) == x)\n    assert u(0) == x\n", filename="t.py",
                            theory_name="real")
        self.assertEqual({str(v.T) for v in ct.prop.get_vars()}, {"real", "nat => real"})
        self.assertEqual(ct.check().hyps, ())
        with self.assertRaises(PyProofError) as cm:  # misspelt, and not a TypeVar
            compile_source("def f(x: raal):\n    show(x == x)\n    assert x == x, by(auto)\n",
                           filename="t.py", theory_name="real")
        self.assertIn("unknown type 'raal'", str(cm.exception))
        self.assertIn("real", str(cm.exception).split("nearest:")[1])
        with self.assertRaises(PyProofError) as cm:  # a type variable must be declared
            compile_source("def f(x: S):\n    show(x == x)\n    assert x == x, by(auto)\n",
                           filename="t.py", theory_name="real", namespace={})
        self.assertIn('S = TypeVar("S")', str(cm.exception))

    def test_integer_literals_take_the_type_of_their_neighbour(self) -> None:
        basic.load_theory("real")
        ct = compile_source(
            "def f(u: Fn[nat, real], v: Fn[nat, real], x: real):\n"
            "    given(h=2 * x <= x + x, k=0 <= u(0) * v(1) - u(1) * v(0))\n"
            "    show(2 * x <= x + x)\n    assert 2 * x <= x + x\n", filename="t.py",
            theory_name="real")
        self.assertEqual(ct.check().hyps, ())
        types = {str(v.T) for v in ct.prop.get_vars()}
        self.assertEqual(types, {"real", "nat => real"})
        ct = compile_source(
            "def f(u: Fn[nat, real], v: Fn[nat, real]):\n"
            "    show(0 <= (u(0) * v(1) - u(1) * v(0)) * (u(0) * v(1) - u(1) * v(0)))\n"
            "    assert 0 <= (u(0) * v(1) - u(1) * v(0)) * (u(0) * v(1) - u(1) * v(0)), "
            "by(L.real_le_square)\n", filename="t.py", theory_name="real")
        self.assertEqual(ct.check().hyps, ())
        self.assertIn("u 0", str(ct.prop))  # the index stays a nat

    def test_cauchy_schwarz_with_a_named_oracle_and_two_spellings(self) -> None:
        from holpy.logic import auto as hauto
        basic.load_theory("real")

        @register_resolver("real_arith_test", oracle=True)
        def _arith(c, st, claim, cited, facts):  # type: ignore[no-untyped-def]
            return hauto.auto_solve(claim)
        X = "(u(0) * u(0) + u(1) * u(1)) * (v(0) * v(0) + v(1) * v(1))"
        Y = "(u(0) * v(0) + u(1) * v(1)) * (u(0) * v(0) + u(1) * v(1))"
        C = "(u(0) * v(1) - u(1) * v(0)) * (u(0) * v(1) - u(1) * v(0))"
        head = (f"def f(u: Fn[nat, real], v: Fn[nat, real]):\n    show({Y} <= {X})\n"
                f"    assert {C} == {X} - {Y}, by(real_arith_test, name=\"lagrange\")\n")
        tail = f"    assert {Y} <= {X}, by(L.real_sub_le)\n"  # an iff lemma, used one way
        try:
            for mid in (f"    assert 0 <= {X} - {Y}, by(lagrange, L.real_le_square)\n",
                        f"    assert 0 <= {C} == {X} - {Y}, by(L.real_le_square, lagrange)\n"):
                ct = compile_source(head + mid + tail, filename="t.py", theory_name="real")
                self.assertEqual(ct.oracles, {"real_arith_test"})
                ct.check()
        finally:
            RESOLVERS.pop("real_arith_test", None)

    def test_instantiating_a_forall_fact_is_recorded(self) -> None:
        ct = compile_source(
            "def f(P: Pred[nat], n: nat):\n    given(h=all(P(i) for i in range(n)))\n"
            "    show(all(P(i) for i in range(n)))\n    for i in range(n):\n"
            "        assert P(i), by(h)\n", filename="t.py", theory_name="nat")
        self.assertTrue(any(u.startswith("P i by fact") for u in ct.uses))

    def test_rule_form_strips_forall_and_curries_conjunctions(self) -> None:
        from holpy.kernel.proofterm import ProofTerm
        from holpy.logic import matcher
        from holpy.pyproof.rules import as_rule
        from holpy.syntax import parser
        basic.load_theory("nat")
        context.set_context("nat", vars={"a": "nat", "b": "nat", "c": "nat"})
        trans = ProofTerm.assume(parser.parse_term(
            "!u::nat. !v. !w. u <= v & v <= w --> u <= w"))
        rule = as_rule(trans, curry=True)
        self.assertEqual(len(rule.pats), 2)
        ab = ProofTerm.assume(parser.parse_term("a <= b"))
        bc = ProofTerm.assume(parser.parse_term("b <= c"))
        inst = matcher.first_order_match(rule.pats[0], ab.prop)
        inst = matcher.first_order_match(rule.pats[1], bc.prop, inst)
        got = rule.apply(inst, [ab, bc])
        self.assertEqual(got.prop, parser.parse_term("a <= c"))
        self.assertEqual(len(as_rule(trans).pats), 1)  # as a fact: one conjunctive premise

    def test_internal_errors_become_step_errors(self) -> None:
        from holpy.pyproof import register_resolver
        @register_resolver("boom_test")
        def _boom(c, st, claim, cited, facts):  # type: ignore[no-untyped-def]
            raise AssertionError("raw")
        try:
            with self.assertRaises(PyProofError) as cm:
                self.src("    show(A | ~A)\n    assert A | ~A, by(boom_test)\n")
        finally:
            RESOLVERS.pop("boom_test", None)
        self.assertIn("internal error: AssertionError: raw", str(cm.exception))


if __name__ == "__main__":
    unittest.main()
