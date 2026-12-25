# ruff: noqa: F821, F841, F842  (F841, F842: a step that only states a fact is a local name in pyproof)
"""Proofs of ``probability`` theorems from the axioms of a probability space, without Lean.

In order: events; limits of real sequences; probabilities (union bound, continuity along monotone
sequences); random variables; simple variables (``simple_var``, finite sums of ``c i`` on ``A i``);
the expectation of a nonnegative variable up to monotone convergence; expectations of any sign."""

from __future__ import annotations

from typing import TypeVar

from holpy.kernel.type import NatType, RealType, TConst, TFun, TVar
from holpy.pyproof import (Domain, Fn, L, Pred, arith, auto, by, choose, decreasing, given, linarith, nat, real,
                           register_domain, ring, show, theorem)
from holpy.pyproof.library import (expect_pos, has_expect, lower_sum, prob_space, psum, random_var, seq_lim,
                                   sigma_algebra, simple_var)

a = TypeVar("a")


@theorem(theory="probability")
def expect_pos_unique(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], p: real, q: real):
    h, k = given(expect_pos(M, P, X, p), expect_pos(M, P, X, q))
    show(p == q)

    def bound(b: real):
        return all(implies(lower_sum(M, P, X, s), s <= b) for s in real)

    hp: bound(p) and all(implies(bound(b), p <= b) for b in real) = L.expect_pos_def(h)
    kq: bound(q) and all(implies(bound(b), q <= b) for b in real) = L.expect_pos_def(k)
    pq: p <= q = by(auto, hp, kq)
    qp: q <= p = by(auto, hp, kq)
    return linarith(pq, qp)


@theorem(theory="probability")
def expect_unique(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], p: real, q: real):
    h, k = given(has_expect(M, P, X, p), has_expect(M, P, X, q))
    show(p == q)

    def up(w):
        return X(w) if 0 <= X(w) else 0

    def down(w):
        return 0 if 0 <= X(w) else -X(w)

    all_p: (prob_space(M, P) and random_var(M, X)
            and any(any(expect_pos(M, P, up, r) and expect_pos(M, P, down, s) and p == r - s
                        for s in real) for r in real)) = L.has_expect_def(h)
    more_p = L.conjD2(all_p)
    ex_p = L.conjD2(more_p)
    all_q: (prob_space(M, P) and random_var(M, X)
            and any(any(expect_pos(M, P, up, r) and expect_pos(M, P, down, s) and q == r - s
                        for s in real) for r in real)) = L.has_expect_def(k)
    more_q = L.conjD2(all_q)
    ex_q = L.conjD2(more_q)
    r1, rest1 = choose(ex_p)
    s1, all1 = choose(rest1)
    u1 = L.conjD1(all1)
    rest1b = L.conjD2(all1)
    d1 = L.conjD1(rest1b)
    e1 = L.conjD2(rest1b)
    r2, rest2 = choose(ex_q)
    s2, all2 = choose(rest2)
    u2 = L.conjD1(all2)
    rest2b = L.conjD2(all2)
    d2 = L.conjD1(rest2b)
    e2 = L.conjD2(rest2b)
    same_up: r1 == r2 = L.expect_pos_unique(u1, u2)
    same_down: s1 == s2 = L.expect_pos_unique(d1, d2)
    return linarith(e1, e2, same_up, same_down)


@register_domain("event_sequences")
def _event_sequences(_compiler, _node):
    """``A in event_sequences``: ``A`` ranges over the sequences of sets of ``'a``."""
    return Domain(TFun(NatType, TConst("set", TVar("a"))))


@register_domain("coefficients")
def _coefficients(_compiler, _node):
    """``c in coefficients``: ``c`` ranges over the sequences of reals."""
    return Domain(TFun(NatType, RealType))


@register_domain("variables")
def _variables(_compiler, _node):
    """``X in variables``: ``X`` ranges over the real functions on ``'a``."""
    return Domain(TFun(TVar("a"), RealType))


# Statements added to the theory: (what each follows, item without proof).
NEW = [
    ('joint_event', {"name": 'prob_space_sigma', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real"},
      "prop": "prob_space M P ⟶ sigma_algebra M"}),
    ('prob_space_sigma', {"name": 'event_same', "ty": 'thm',
      "vars": {"M": "'a set set", "Q": "'a ⇒ bool", "R": "'a ⇒ bool"},
      "prop": "{w. Q w} ∈ M ⟶ (∀w. Q w ⟷ R w) ⟶ {w. R w} ∈ M"}),
    ('event_same', {"name": 'event_member', "ty": 'thm',
      "vars": {"M": "'a set set", "A": "'a set"},
      "prop": "A ∈ M ⟶ {w. w ∈ A} ∈ M"}),
    ('event_member', {"name": 'event_set', "ty": 'thm',
      "vars": {"M": "'a set set", "A": "'a set"},
      "prop": "{w. w ∈ A} ∈ M ⟶ A ∈ M"}),
    ('event_set', {"name": 'event_eq', "ty": 'thm',
      "vars": {"M": "'a set set", "A": "'a set", "B": "'a set"},
      "prop": "A ∈ M ⟶ (∀w. w ∈ A ⟷ w ∈ B) ⟶ B ∈ M"}),
    ('event_eq', {"name": 'event_not', "ty": 'thm',
      "vars": {"M": "'a set set", "Q": "'a ⇒ bool"},
      "prop": "sigma_algebra M ⟶ {w. Q w} ∈ M ⟶ {w. ¬(Q w)} ∈ M"}),
    ('event_not', {"name": 'event_ex', "ty": 'thm',
      "vars": {"M": "'a set set", "Q": "nat ⇒ 'a ⇒ bool"},
      "prop": "sigma_algebra M ⟶ (∀n. {w. Q n w} ∈ M) ⟶ {w. ∃n. Q n w} ∈ M"}),
    ('event_ex', {"name": 'event_all', "ty": 'thm',
      "vars": {"M": "'a set set", "Q": "nat ⇒ 'a ⇒ bool"},
      "prop": "sigma_algebra M ⟶ (∀n. {w. Q n w} ∈ M) ⟶ {w. ∀n. Q n w} ∈ M"}),
    ('event_all', {"name": 'event_const', "ty": 'thm',
      "vars": {"M": "'a set set", "c": "bool"},
      "prop": "sigma_algebra M ⟶ {w. c} ∈ M"}),
    ('event_const', {"name": 'event_or', "ty": 'thm',
      "vars": {"M": "'a set set", "Q": "'a ⇒ bool", "R": "'a ⇒ bool"},
      "prop": "sigma_algebra M ⟶ {w. Q w} ∈ M ⟶ {w. R w} ∈ M ⟶ {w. Q w ∨ R w} ∈ M"}),
    ('event_or', {"name": 'event_and', "ty": 'thm',
      "vars": {"M": "'a set set", "Q": "'a ⇒ bool", "R": "'a ⇒ bool"},
      "prop": "sigma_algebra M ⟶ {w. Q w} ∈ M ⟶ {w. R w} ∈ M ⟶ {w. Q w ∧ R w} ∈ M"}),
    ('event_and', {"name": 'seq_lim_near', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "l": "real", "e": "real"},
      "prop": "seq_lim u l ⟶ 0 < e ⟶ (∃N. ∀n. N ≤ n ⟶ abs (u n - l) < e)"}),
    ('seq_lim_near', {"name": 'seq_lim_unique', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "x": "real", "y": "real"},
      "prop": "seq_lim u x ⟶ seq_lim u y ⟶ x = y"}),
    ('seq_lim_unique', {"name": 'seq_lim_eventually', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "l": "real", "K": "nat"},
      "prop": "(∀n. K ≤ n ⟶ u n = l) ⟶ seq_lim u l"}),
    ('seq_lim_eventually', {"name": 'seq_lim_add', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "v": "nat ⇒ real", "x": "real", "y": "real"},
      "prop": "seq_lim u x ⟶ seq_lim v y ⟶ seq_lim (λn. u n + v n) (x + y)"}),
    ('seq_lim_add', {"name": 'seq_lim_scale', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "x": "real", "c": "real"},
      "prop": "seq_lim u x ⟶ seq_lim (λn. c * u n) (c * x)"}),
    ('seq_lim_scale', {"name": 'seq_lim_le', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "v": "nat ⇒ real", "x": "real", "y": "real"},
      "prop": "seq_lim u x ⟶ seq_lim v y ⟶ (∀n. u n ≤ v n) ⟶ x ≤ y"}),
    ('seq_lim_le', {"name": 'seq_lim_const', "ty": 'thm',
      "vars": {"c": "real"},
      "prop": "seq_lim (λn. c) c"}),
    ('seq_lim_const', {"name": 'seq_lim_Suc', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "x": "real"},
      "prop": "seq_lim u x ⟶ seq_lim (λn. u (Suc n)) x"}),
    ('seq_lim_Suc', {"name": 'seq_lim_const_zero', "ty": 'thm',
      "vars": {"c": "real", "l": "real"},
      "prop": "seq_lim (psum (λn. c)) l ⟶ c = 0"}),
    ('seq_lim_const_zero', {"name": 'seq_lim_same', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "v": "nat ⇒ real", "l": "real"},
      "prop": "seq_lim u l ⟶ (∀n. u n = v n) ⟶ seq_lim v l"}),
    ('seq_lim_same', {"name": 'seq_lim_value', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "x": "real", "y": "real"},
      "prop": "seq_lim u x ⟶ x = y ⟶ seq_lim u y"}),
    ('seq_lim_value', {"name": 'increasing_sets', "ty": 'thm',
      "vars": {"A": "nat ⇒ 'a set", "m": "nat", "n": "nat", "w": "'a"},
      "prop": "(∀n1. ∀w1. w1 ∈ A n1 ⟶ w1 ∈ A (Suc n1)) ⟶ m ≤ n ⟶ w ∈ A m ⟶ w ∈ A n"}),
    ('increasing_sets', {"name": 'seq_lim_one_minus', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "x": "real"},
      "prop": "seq_lim u x ⟶ seq_lim (λn. 1 - u n) (1 - x)"}),
    ('seq_lim_one_minus', {"name": 'prob_same', "ty": 'thm',
      "vars": {"P": "'a set ⇒ real", "A": "'a set", "B": "'a set"},
      "prop": "(∀w. w ∈ A ⟷ w ∈ B) ⟶ P A = P B"}),
    ('prob_same', {"name": 'prob_nonneg', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "'a set"},
      "prop": "prob_space M P ⟶ A ∈ M ⟶ 0 ≤ P A"}),
    ('prob_nonneg', {"name": 'prob_countable', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "nat ⇒ 'a set", "C": "'a set"},
      "prop": "prob_space M P ⟶ (∀n. A n ∈ M) ⟶ (∀m. ∀n. ∀w. w ∈ A m ⟶ w ∈ A n ⟶ m = n) ⟶ (∀w. w ∈ C ⟷ (∃n. w ∈ A n)) ⟶ seq_lim (psum (λn. P (A n))) (P C)"}),
    ('prob_countable', {"name": 'prob_none', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "'a set"},
      "prop": "prob_space M P ⟶ (∀w. ¬(w ∈ A)) ⟶ P A = 0"}),
    ('prob_none', {"name": 'psum_two', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "n": "nat"},
      "prop": "(∀n1. 2 ≤ n1 ⟶ u n1 = 0) ⟶ 2 ≤ n ⟶ psum u n = u 0 + u 1"}),
    ('psum_two', {"name": 'prob_two', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "'a set", "B": "'a set", "C": "'a set"},
      "prop": "prob_space M P ⟶ A ∈ M ⟶ B ∈ M ⟶ (∀w. ¬(w ∈ A ∧ w ∈ B)) ⟶ (∀w. w ∈ C ⟷ w ∈ A ∨ w ∈ B) ⟶ P C = P A + P B"}),
    ('prob_two', {"name": 'prob_split', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "'a set", "B": "'a set"},
      "prop": "prob_space M P ⟶ A ∈ M ⟶ B ∈ M ⟶ P A = P ({w. w ∈ A ∧ w ∈ B}) + P ({w. w ∈ A ∧ ¬(w ∈ B)})"}),
    ('prob_split', {"name": 'prob_mono', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "'a set", "B": "'a set"},
      "prop": "prob_space M P ⟶ A ∈ M ⟶ B ∈ M ⟶ (∀w. w ∈ A ⟶ w ∈ B) ⟶ P A ≤ P B"}),
    ('prob_mono', {"name": 'prob_all', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "'a set"},
      "prop": "prob_space M P ⟶ (∀w. w ∈ A) ⟶ P A = 1"}),
    ('prob_all', {"name": 'prob_compl', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "'a set"},
      "prop": "prob_space M P ⟶ A ∈ M ⟶ P ({w. ¬(w ∈ A)}) = 1 - P A"}),
    ('prob_compl', {"name": 'prob_le_1', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "'a set"},
      "prop": "prob_space M P ⟶ A ∈ M ⟶ P A ≤ 1"}),
    ('prob_le_1', {"name": 'prob_union_le', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "'a set", "B": "'a set", "C": "'a set"},
      "prop": "prob_space M P ⟶ A ∈ M ⟶ B ∈ M ⟶ C ∈ M ⟶ (∀w. w ∈ C ⟶ w ∈ A ∨ w ∈ B) ⟶ P C ≤ P A + P B"}),
    ('prob_union_le', {"name": 'first_index', "ty": 'thm',
      "vars": {"Q": "nat ⇒ bool", "n": "nat"},
      "prop": "Q n ⟶ (∃k. Q k ∧ ¬(∃m. m < k ∧ Q m))"}),
    ('first_index', {"name": 'event_before', "ty": 'thm',
      "vars": {"M": "'a set set", "A": "nat ⇒ 'a set", "n": "nat"},
      "prop": "sigma_algebra M ⟶ (∀n1. A n1 ∈ M) ⟶ {w. ∃m. m < n ∧ w ∈ A m} ∈ M"}),
    ('event_before', {"name": 'event_new', "ty": 'thm',
      "vars": {"M": "'a set set", "A": "nat ⇒ 'a set", "n": "nat"},
      "prop": "sigma_algebra M ⟶ (∀n1. A n1 ∈ M) ⟶ {w. w ∈ A n ∧ ¬(∃m. m < n ∧ w ∈ A m)} ∈ M"}),
    ('event_new', {"name": 'prob_new_sum', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "nat ⇒ 'a set", "n": "nat"},
      "prop": "prob_space M P ⟶ (∀n1. A n1 ∈ M) ⟶ psum (λn1. P ({w. w ∈ A n1 ∧ ¬(∃m. m < n1 ∧ w ∈ A m)})) n = P ({w. ∃m. m < n ∧ w ∈ A m})"}),
    ('prob_new_sum', {"name": 'prob_unions_limit', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "nat ⇒ 'a set", "C": "'a set"},
      "prop": "prob_space M P ⟶ (∀n. A n ∈ M) ⟶ (∀w. w ∈ C ⟷ (∃n. w ∈ A n)) ⟶ seq_lim (λn. P ({w. ∃m. m < n ∧ w ∈ A m})) (P C)"}),
    ('prob_unions_limit', {"name": 'prob_increasing', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "nat ⇒ 'a set", "C": "'a set"},
      "prop": "prob_space M P ⟶ (∀n. A n ∈ M) ⟶ (∀n. ∀w. w ∈ A n ⟶ w ∈ A (Suc n)) ⟶ (∀w. w ∈ C ⟷ (∃n. w ∈ A n)) ⟶ seq_lim (λn. P (A n)) (P C)"}),
    ('prob_increasing', {"name": 'prob_decreasing', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "nat ⇒ 'a set", "C": "'a set"},
      "prop": "prob_space M P ⟶ (∀n. A n ∈ M) ⟶ (∀n. ∀w. w ∈ A (Suc n) ⟶ w ∈ A n) ⟶ (∀w. w ∈ C ⟷ (∀n. w ∈ A n)) ⟶ seq_lim (λn. P (A n)) (P C)"}),
    ('prob_decreasing', {"name": 'prob_before_le', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "nat ⇒ 'a set", "n": "nat"},
      "prop": "prob_space M P ⟶ (∀n1. A n1 ∈ M) ⟶ P ({w. ∃m. m < n ∧ w ∈ A m}) ≤ psum (λn1. P (A n1)) n"}),
    ('prob_before_le', {"name": 'prob_union_bound', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "nat ⇒ 'a set", "C": "'a set", "b": "real"},
      "prop": "prob_space M P ⟶ (∀n. A n ∈ M) ⟶ (∀w. w ∈ C ⟷ (∃n. w ∈ A n)) ⟶ (∀n. psum (λn1. P (A n1)) n ≤ b) ⟶ P C ≤ b"}),
    ('prob_union_bound', {"name": 'psum_zero', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "n": "nat"},
      "prop": "(∀k. u k = 0) ⟶ psum u n = 0"}),
    ('psum_zero', {"name": 'prob_null_union', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "nat ⇒ 'a set", "C": "'a set"},
      "prop": "prob_space M P ⟶ (∀n. A n ∈ M) ⟶ (∀n. P (A n) = 0) ⟶ (∀w. w ∈ C ⟷ (∃n. w ∈ A n)) ⟶ P C = 0"}),
    ('prob_null_union', {"name": 'small_inverse', "ty": 'thm',
      "vars": {"e": "real"},
      "prop": "0 < e ⟶ (∃N. ∀n. N ≤ n ⟶ 1 / (of_nat n + 1) < e)"}),
    ('small_inverse', {"name": 'small_inverse_pos', "ty": 'thm',
      "vars": {"n": "nat"},
      "prop": "0 < 1 / (of_nat n + 1)"}),
    ('small_inverse_pos', {"name": 'rv_le', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real", "c": "real"},
      "prop": "random_var M X ⟶ {w. X w ≤ c} ∈ M"}),
    ('rv_le', {"name": 'rv_gt', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real", "c": "real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ {w. c < X w} ∈ M"}),
    ('rv_gt', {"name": 'rv_lt', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real", "c": "real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ {w. X w < c} ∈ M"}),
    ('rv_lt', {"name": 'rv_ge', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real", "c": "real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ {w. c ≤ X w} ∈ M"}),
    ('rv_ge', {"name": 'rv_const', "ty": 'thm',
      "vars": {"M": "'a set set", "c": "real"},
      "prop": "sigma_algebra M ⟶ random_var M (λw. c)"}),
    ('rv_const', {"name": 'rv_neg', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ random_var M (λw. -(X w))"}),
    ('rv_neg', {"name": 'rv_scale', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real", "c": "real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ random_var M (λw. c * X w)"}),
    ('rv_scale', {"name": 'rv_max', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real", "Y": "'a ⇒ real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ random_var M Y ⟶ random_var M (λw. max (X w) (Y w))"}),
    ('rv_max', {"name": 'rv_min', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real", "Y": "'a ⇒ real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ random_var M Y ⟶ random_var M (λw. min (X w) (Y w))"}),
    ('rv_min', {"name": 'rv_indicator', "ty": 'thm',
      "vars": {"M": "'a set set", "A": "'a set"},
      "prop": "sigma_algebra M ⟶ A ∈ M ⟶ random_var M (λw. if w ∈ A then 1 else 0)"}),
    ('rv_indicator', {"name": 'fraction_between', "ty": 'thm',
      "vars": {"x": "real", "y": "real"},
      "prop": "x < y ⟶ (∃n. ∃i. ∃j. x < of_nat i / (of_nat n + 1) - of_nat j / (of_nat n + 1) ∧ of_nat i / (of_nat n + 1) - of_nat j / (of_nat n + 1) < y)"}),
    ('fraction_between', {"name": 'event_rv_lt', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real", "Y": "'a ⇒ real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ random_var M Y ⟶ {w. X w < Y w} ∈ M"}),
    ('event_rv_lt', {"name": 'event_rv_le', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real", "Y": "'a ⇒ real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ random_var M Y ⟶ {w. X w ≤ Y w} ∈ M"}),
    ('event_rv_le', {"name": 'rv_add_const', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real", "c": "real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ random_var M (λw. X w + c)"}),
    ('rv_add_const', {"name": 'rv_add', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real", "Y": "'a ⇒ real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ random_var M Y ⟶ random_var M (λw. X w + Y w)"}),
    ('rv_add', {"name": 'rv_same', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real", "Y": "'a ⇒ real"},
      "prop": "random_var M X ⟶ (∀w. X w = Y w) ⟶ random_var M Y"}),
    ('rv_same', {"name": 'rv_limit', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "nat ⇒ 'a ⇒ real", "Y": "'a ⇒ real"},
      "prop": "sigma_algebra M ⟶ (∀n. random_var M (X n)) ⟶ (∀w. seq_lim (λn. X n w) (Y w)) ⟶ random_var M Y"}),
    ('rv_limit', {"name": 'psum_cong', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "v": "nat ⇒ real", "n": "nat"},
      "prop": "(∀i. i < n ⟶ u i = v i) ⟶ psum u n = psum v n"}),
    ('psum_cong', {"name": 'psum_nonneg', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "n": "nat"},
      "prop": "(∀i. 0 ≤ u i) ⟶ 0 ≤ psum u n"}),
    ('psum_nonneg', {"name": 'psum_add', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "v": "nat ⇒ real", "n": "nat"},
      "prop": "psum (λi. u i + v i) n = psum u n + psum v n"}),
    ('psum_add', {"name": 'psum_scale', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "c": "real", "n": "nat"},
      "prop": "psum (λi. c * u i) n = c * psum u n"}),
    ('psum_scale', {"name": 'psum_concat', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "v": "nat ⇒ real", "m": "nat", "n": "nat"},
      "prop": "psum (λi. if i < m then u i else v (i - m)) (m + n) = psum u m + psum v n"}),
    ('psum_concat', {"name": 'simple_nonneg', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "nat ⇒ 'a set", "c": "nat ⇒ real", "s": "real", "E": "'a set", "n": "nat"},
      "prop": "prob_space M P ⟶ (∀i. A i ∈ M) ⟶ E ∈ M ⟶ (∀w. w ∈ E ⟶ 0 ≤ s + psum (λi. if w ∈ A i then c i else 0) n) ⟶ 0 ≤ s * P E + psum (λi. c i * P ({w. w ∈ A i ∧ w ∈ E})) n"}),
    ('simple_nonneg', {"name": 'simple_var', "ty": 'def',
      "type": "'a set set \u21d2 ('a set \u21d2 real) \u21d2 ('a \u21d2 real) \u21d2 real \u21d2 bool",
      "prop": "simple_var M P Z s ⟷ (∃n. ∃c. ∃A. (∀i. 0 ≤ c i) ∧ (∀i. A i ∈ M) ∧ (∀w. Z w = psum (λi. if w ∈ A i then c i else 0) n) ∧ s = psum (λi. c i * P (A i)) n)"}),
    ('simple_var', {"name": 'simple_varI', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "Z": "'a ⇒ real", "s": "real", "n": "nat", "c": "nat ⇒ real", "A": "nat ⇒ 'a set"},
      "prop": "(∀i. 0 ≤ c i) ⟶ (∀i. A i ∈ M) ⟶ (∀w. Z w = psum (λi. if w ∈ A i then c i else 0) n) ⟶ s = psum (λi. c i * P (A i)) n ⟶ simple_var M P Z s"}),
    ('simple_varI', {"name": 'simple_pos', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "Z": "'a ⇒ real", "s": "real"},
      "prop": "prob_space M P ⟶ simple_var M P Z s ⟶ (∀w. 0 ≤ Z w) ⟶ 0 ≤ s"}),
    ('simple_pos', {"name": 'simple_le', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "Y": "'a ⇒ real", "s": "real", "t": "real", "d": "real"},
      "prop": "prob_space M P ⟶ simple_var M P X s ⟶ simple_var M P Y t ⟶ (∀w. X w ≤ Y w + d) ⟶ s ≤ t + d"}),
    ('simple_le', {"name": 'simple_same', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "Y": "'a ⇒ real", "s": "real", "t": "real"},
      "prop": "simple_var M P X s ⟶ (∀w. X w = Y w) ⟶ s = t ⟶ simple_var M P Y t"}),
    ('simple_same', {"name": 'simple_indicator', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "'a set", "c": "real"},
      "prop": "A ∈ M ⟶ 0 ≤ c ⟶ simple_var M P (λw. if w ∈ A then c else 0) (c * P A)"}),
    ('simple_indicator', {"name": 'simple_const', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "c": "real"},
      "prop": "prob_space M P ⟶ 0 ≤ c ⟶ simple_var M P (λw. c) c"}),
    ('simple_const', {"name": 'simple_scale', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "s": "real", "d": "real"},
      "prop": "simple_var M P X s ⟶ 0 ≤ d ⟶ simple_var M P (λw. d * X w) (d * s)"}),
    ('simple_scale', {"name": 'simple_add', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "Y": "'a ⇒ real", "s": "real", "t": "real"},
      "prop": "simple_var M P X s ⟶ simple_var M P Y t ⟶ simple_var M P (λw. X w + Y w) (s + t)"}),
    ('simple_add', {"name": 'rv_case', "ty": 'thm',
      "vars": {"M": "'a set set", "A": "'a set", "c": "real"},
      "prop": "sigma_algebra M ⟶ A ∈ M ⟶ random_var M (λw. if w ∈ A then c else 0)"}),
    ('rv_case', {"name": 'rv_psum', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "nat ⇒ 'a ⇒ real", "n": "nat"},
      "prop": "sigma_algebra M ⟶ (∀i. random_var M (X i)) ⟶ random_var M (λw. psum (λi. X i w) n)"}),
    ('rv_psum', {"name": 'simple_rv', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "s": "real"},
      "prop": "prob_space M P ⟶ simple_var M P X s ⟶ random_var M X"}),
    ('simple_rv', {"name": 'psum_mono', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "v": "nat ⇒ real", "n": "nat"},
      "prop": "(∀i. u i ≤ v i) ⟶ psum u n ≤ psum v n"}),
    ('psum_mono', {"name": 'simple_bounds', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "s": "real"},
      "prop": "simple_var M P X s ⟶ (∃K. ∀w. 0 ≤ X w ∧ X w ≤ K)"}),
    ('simple_bounds', {"name": 'lower_sum_simple', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "Z": "'a ⇒ real", "s": "real"},
      "prop": "simple_var M P Z s ⟶ (∀w. Z w ≤ X w) ⟶ lower_sum M P X s"}),
    ('lower_sum_simple', {"name": 'simple_lower_sum', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "s": "real"},
      "prop": "lower_sum M P X s ⟶ (∃Z. simple_var M P Z s ∧ (∀w. Z w ≤ X w))"}),
    ('simple_lower_sum', {"name": 'expect_pos_ge', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "Z": "'a ⇒ real", "m": "real", "s": "real"},
      "prop": "expect_pos M P X m ⟶ simple_var M P Z s ⟶ (∀w. Z w ≤ X w) ⟶ s ≤ m"}),
    ('expect_pos_ge', {"name": 'expect_pos_least', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "m": "real", "b": "real"},
      "prop": "expect_pos M P X m ⟶ (∀Z. ∀s. simple_var M P Z s ∧ (∀w. Z w ≤ X w) ⟶ s ≤ b) ⟶ m ≤ b"}),
    ('expect_pos_least', {"name": 'expect_pos_exists', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "b": "real"},
      "prop": "prob_space M P ⟶ (∀w. 0 ≤ X w) ⟶ (∀Z. ∀s. simple_var M P Z s ∧ (∀w. Z w ≤ X w) ⟶ s ≤ b) ⟶ (∃m. expect_pos M P X m)"}),
    ('expect_pos_exists', {"name": 'expect_pos_simple', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "Z": "'a ⇒ real", "s": "real"},
      "prop": "prob_space M P ⟶ simple_var M P Z s ⟶ expect_pos M P Z s"}),
    ('expect_pos_simple', {"name": 'expect_pos_nonneg', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "m": "real"},
      "prop": "prob_space M P ⟶ expect_pos M P X m ⟶ (∀w. 0 ≤ X w) ⟶ 0 ≤ m"}),
    ('expect_pos_nonneg', {"name": 'expect_pos_mono', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "Y": "'a ⇒ real", "p": "real", "q": "real"},
      "prop": "expect_pos M P X p ⟶ expect_pos M P Y q ⟶ (∀w. X w ≤ Y w) ⟶ p ≤ q"}),
    ('expect_pos_mono', {"name": 'expect_pos_below', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "Y": "'a ⇒ real", "q": "real"},
      "prop": "prob_space M P ⟶ expect_pos M P Y q ⟶ (∀w. 0 ≤ X w) ⟶ (∀w. X w ≤ Y w) ⟶ (∃m. expect_pos M P X m)"}),
    ('expect_pos_below', {"name": 'expect_pos_same', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "Y": "'a ⇒ real", "p": "real", "q": "real"},
      "prop": "expect_pos M P X p ⟶ (∀w. X w = Y w) ⟶ p = q ⟶ expect_pos M P Y q"}),
    ('expect_pos_same', {"name": 'layers', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "d": "real", "N": "nat"},
      "prop": "prob_space M P ⟶ random_var M X ⟶ (∀w. 0 ≤ X w) ⟶ 0 < d ⟶ (∃Z. ∃s. simple_var M P Z s ∧ (∀w. of_nat N * d ≤ X w ∧ Z w = of_nat N * d ∨ X w < of_nat N * d ∧ Z w ≤ X w ∧ X w ≤ Z w + d))"}),
    ('layers', {"name": 'layer_le', "ty": 'thm',
      "vars": {"T": "real", "x": "real", "z": "real", "d": "real"},
      "prop": "T ≤ x ∧ z = T ∨ x < T ∧ z ≤ x ∧ x ≤ z + d ⟶ z ≤ x"}),
    ('layer_le', {"name": 'layer_sum', "ty": 'thm',
      "vars": {"T": "real", "x": "real", "y": "real", "x1": "real", "y1": "real", "d": "real", "v": "real", "K": "real"},
      "prop": "T ≤ x ∧ x1 = T ∨ x < T ∧ x1 ≤ x ∧ x ≤ x1 + d ⟶ T ≤ y ∧ y1 = T ∨ y < T ∧ y1 ≤ y ∧ y ≤ y1 + d ⟶ 0 ≤ x ⟶ 0 ≤ y ⟶ v ≤ x + y ⟶ v ≤ K ⟶ K < T ⟶ 0 < d ⟶ 0 ≤ T ⟶ v ≤ x1 + y1 + 2 * d"}),
    ('layer_sum', {"name": 'expect_pos_add', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "Y": "'a ⇒ real", "p": "real", "q": "real"},
      "prop": "prob_space M P ⟶ random_var M X ⟶ random_var M Y ⟶ (∀w. 0 ≤ X w) ⟶ (∀w. 0 ≤ Y w) ⟶ expect_pos M P X p ⟶ expect_pos M P Y q ⟶ expect_pos M P (λw. X w + Y w) (p + q)"}),
    ('expect_pos_add', {"name": 'expect_pos_scale', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "p": "real", "c": "real"},
      "prop": "prob_space M P ⟶ expect_pos M P X p ⟶ (∀w. 0 ≤ X w) ⟶ 0 ≤ c ⟶ expect_pos M P (λw. c * X w) (c * p)"}),
    ('expect_pos_scale', {"name": 'event_monotone_gap', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "nat ⇒ 'a ⇒ real", "Z": "'a ⇒ real", "Y": "'a ⇒ real", "d": "real"},
      "prop": "prob_space M P ⟶ (∀n. random_var M (X n)) ⟶ random_var M Z ⟶ (∀n. ∀w. X n w ≤ X (Suc n) w) ⟶ (∀w. seq_lim (λn. X n w) (Y w)) ⟶ (∀w. Z w ≤ Y w) ⟶ 0 < d ⟶ seq_lim (λn. P ({w. X n w + d < Z w})) 0"}),
    ('event_monotone_gap', {"name": 'nonneg_bound', "ty": 'thm',
      "vars": {"Z": "'a ⇒ real", "K": "real"},
      "prop": "(∀w. 0 ≤ Z w ∧ Z w ≤ K) ⟶ (∃k. 0 ≤ k ∧ (∀w. Z w ≤ k))"}),
    ('nonneg_bound', {"name": 'increasing_steps', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "n": "nat", "m": "nat"},
      "prop": "(∀n1. u n1 ≤ u (Suc n1)) ⟶ u n ≤ u (n + m)"}),
    ('increasing_steps', {"name": 'expect_pos_limit_le', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "nat ⇒ 'a ⇒ real", "p": "nat ⇒ real", "Y": "'a ⇒ real", "Z": "'a ⇒ real", "s": "real", "b": "real"},
      "prop": "prob_space M P ⟶ (∀n. random_var M (X n)) ⟶ (∀n. ∀w. 0 ≤ X n w) ⟶ (∀n. expect_pos M P (X n) (p n)) ⟶ (∀n. ∀w. X n w ≤ X (Suc n) w) ⟶ (∀w. seq_lim (λn. X n w) (Y w)) ⟶ (∀w. Z w ≤ Y w) ⟶ simple_var M P Z s ⟶ (∀n. p n ≤ b) ⟶ s ≤ b"}),
    ('expect_pos_limit_le', {"name": 'increasing_le_limit', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "l": "real", "n": "nat"},
      "prop": "seq_lim u l ⟶ (∀n1. u n1 ≤ u (Suc n1)) ⟶ u n ≤ l"}),
    ('increasing_le_limit', {"name": 'expect_pos_monotone', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "nat ⇒ 'a ⇒ real", "p": "nat ⇒ real", "Y": "'a ⇒ real", "m": "real"},
      "prop": "prob_space M P ⟶ (∀n. random_var M (X n)) ⟶ (∀n. ∀w. 0 ≤ X n w) ⟶ (∀n. expect_pos M P (X n) (p n)) ⟶ (∀n. ∀w. X n w ≤ X (Suc n) w) ⟶ (∀w. seq_lim (λn. X n w) (Y w)) ⟶ seq_lim p m ⟶ expect_pos M P Y m"}),
    ('expect_pos_monotone', {"name": 'rv_up', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ random_var M (λw. if 0 ≤ X w then X w else 0)"}),
    ('rv_up', {"name": 'rv_down', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ random_var M (λw. if 0 ≤ X w then 0 else -(X w))"}),
    ('rv_down', {"name": 'part_bounds', "ty": 'thm',
      "vars": {"x": "real"},
      "prop": "(0 ≤ (if 0 ≤ x then x else 0) ∧ 0 ≤ (if 0 ≤ x then 0 else -x)) ∧ x = (if 0 ≤ x then x else 0) - (if 0 ≤ x then 0 else -x)"}),
    ('part_bounds', {"name": 'part_least', "ty": 'thm',
      "vars": {"x": "real", "u": "real", "v": "real"},
      "prop": "x = u - v ⟶ 0 ≤ u ⟶ 0 ≤ v ⟶ (if 0 ≤ x then x else 0) ≤ u ∧ (if 0 ≤ x then 0 else -x) ≤ v"}),
    ('part_least', {"name": 'expect_difference', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "U": "'a ⇒ real", "V": "'a ⇒ real", "p": "real", "q": "real"},
      "prop": "prob_space M P ⟶ random_var M U ⟶ random_var M V ⟶ (∀w. 0 ≤ U w) ⟶ (∀w. 0 ≤ V w) ⟶ expect_pos M P U p ⟶ expect_pos M P V q ⟶ (∀w. X w = U w - V w) ⟶ has_expect M P X (p - q)"}),
    ('expect_difference', {"name": 'expect_parts', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "m": "real"},
      "prop": "has_expect M P X m ⟶ (∃p. ∃q. expect_pos M P (λw. if 0 ≤ X w then X w else 0) p ∧ expect_pos M P (λw. if 0 ≤ X w then 0 else -(X w)) q ∧ m = p - q)"}),
    ('expect_parts', {"name": 'expect_space', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "m": "real"},
      "prop": "has_expect M P X m ⟶ prob_space M P"}),
    ('expect_space', {"name": 'expect_rv', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "m": "real"},
      "prop": "has_expect M P X m ⟶ random_var M X"}),
    ('expect_rv', {"name": 'expect_of_pos', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "p": "real"},
      "prop": "prob_space M P ⟶ random_var M X ⟶ (∀w. 0 ≤ X w) ⟶ expect_pos M P X p ⟶ has_expect M P X p"}),
    ('expect_of_pos', {"name": 'pos_of_expect', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "p": "real"},
      "prop": "has_expect M P X p ⟶ (∀w. 0 ≤ X w) ⟶ expect_pos M P X p"}),
    ('pos_of_expect', {"name": 'expect_nonneg', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "p": "real"},
      "prop": "has_expect M P X p ⟶ (∀w. 0 ≤ X w) ⟶ 0 ≤ p"}),
    ('expect_mono', {"name": 'expect_same', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "Y": "'a ⇒ real", "p": "real", "q": "real"},
      "prop": "has_expect M P X p ⟶ (∀w. X w = Y w) ⟶ p = q ⟶ has_expect M P Y q"}),
]



@theorem(theory="probability")
def prob_space_sigma(M: Set[Set[a]], P: Fn[Set[a], real]):
    h = given(prob_space(M, P))
    show(sigma_algebra(M))
    p0 = L.prob_space_def(h)
    u = L.conjD1(p0)
    p1 = L.conjD2(p0)
    c = L.conjD1(p1)
    p2 = L.conjD2(p1)
    n = L.conjD1(p2)
    return by(L.sigma_algebra_def, u, c, n)


@theorem(theory="probability")
def event_same(M: Set[Set[a]], Q: Fn[a, bool], R: Fn[a, bool]):
    e, s = given({w for w in a if Q(w)} in M, all(Q(w) == R(w) for w in a))
    show({w for w in a if R(w)} in M)
    for w in a:
        f: Q(w) == R(w) = s
        i: (w in {w for w in a if Q(w)}) == Q(w) == R(w) == (w in {w for w in a if R(w)}) = by(L.member_collect, f, L.member_collect)
    t: {w for w in a if Q(w)} == {w for w in a if R(w)} = L.member_ext(i)
    return by(t, e)


@theorem(theory="probability")
def event_member(M: Set[Set[a]], A: Set[a]):
    e = given(A in M)
    show({w for w in a if w in A} in M)
    for w in a:
        i: (w in {w for w in a if w in A}) == (w in A) = L.member_collect
        j: (w in A) == (w in {w for w in a if w in A}) = by(auto, i)
    t: A == {w for w in a if w in A} = L.member_ext(j)
    return by(t, e)


@theorem(theory="probability")
def event_set(M: Set[Set[a]], A: Set[a]):
    e = given({w for w in a if w in A} in M)
    show(A in M)
    for w in a:
        i: (w in {w for w in a if w in A}) == (w in A) = L.member_collect
        j: (w in A) == (w in {w for w in a if w in A}) = by(auto, i)
    t: A == {w for w in a if w in A} = L.member_ext(j)
    return by(t, e)


@theorem(theory="probability")
def event_eq(M: Set[Set[a]], A: Set[a], B: Set[a]):
    e, h = given(A in M, all((w in A) == (w in B) for w in a))
    show(B in M)
    t: A == B = L.member_ext(h)
    return by(t, e)


@theorem(theory="probability")
def event_not(M: Set[Set[a]], Q: Fn[a, bool]):
    h, e = given(sigma_algebra(M), {w for w in a if Q(w)} in M)
    show({w for w in a if ~Q(w)} in M)
    parts = L.conjD1(L.conjD2(L.sigma_algebra_def(h)))
    d: diff(univ, {w for w in a if Q(w)}) in M = parts
    m = event_member(d)
    for w in a:
        m1: member(w, univ) = L.member_univ
        m2: (w in {w for w in a if Q(w)}) == Q(w) = L.member_collect
        m3: (w in diff(univ, {w for w in a if Q(w)})) == (member(w, univ) and ~(w in {w for w in a if Q(w)})) = L.member_diff
        i: (w in diff(univ, {w for w in a if Q(w)})) == ~Q(w) = by(auto, m1, m2, m3)
    return event_same(m, i)


@theorem(theory="probability")
def event_ex(M: Set[Set[a]], Q: Fn[nat, a, bool]):
    h, e = given(sigma_algebra(M), all({w for w in a if Q(n, w)} in M for n in nat))
    show({w for w in a if any(Q(n, w) for n in nat)} in M)
    u = L.conjD2(L.conjD2(L.sigma_algebra_def(h)))
    r: {x for x in a if any(x in {w for w in a if Q(n, w)} for n in nat)} in M = by(u, e)
    for w in a:
        if any(w in {w for w in a if Q(n, w)} for n in nat):
            ex: any(w in {w for w in a if Q(n, w)} for n in nat)
            n = choose(ex)
            m0: w in {w for w in a if Q(n, w)}
            m: (w in {w for w in a if Q(n, w)}) == Q(n, w) = L.member_collect
            c1: Q(n, w) = by(auto, m, m0)
            one: any(Q(n, w) for n in nat) = by(witness=n)
        if any(Q(n, w) for n in nat):
            ex: any(Q(n, w) for n in nat)
            n = choose(ex)
            m0: Q(n, w)
            m: (w in {w for w in a if Q(n, w)}) == Q(n, w) = L.member_collect
            c1: w in {w for w in a if Q(n, w)} = by(auto, m, m0)
            two: any(w in {w for w in a if Q(n, w)} for n in nat) = by(witness=n)
        i: any(w in {w for w in a if Q(n, w)} for n in nat) == any(Q(n, w) for n in nat) = L.iffI
    return event_same(r, i)


@theorem(theory="probability")
def event_all(M: Set[Set[a]], Q: Fn[nat, a, bool]):
    h, e = given(sigma_algebra(M), all({w for w in a if Q(n, w)} in M for n in nat))
    show({w for w in a if all(Q(n, w) for n in nat)} in M)
    for n in nat:
        q: {w for w in a if Q(n, w)} in M = e
        c: {w for w in a if ~Q(n, w)} in M = event_not(h, q)
    r: {w for w in a if any(~Q(n, w) for n in nat)} in M = event_ex(h, c)
    s: {w for w in a if ~any(~Q(n, w) for n in nat)} in M = event_not(h, r)
    for w in a:
        if ~any(~Q(n, w) for n in nat):
            no: ~any(~Q(n, w) for n in nat)
            for n in nat:
                if ~Q(n, w):
                    yes: any(~Q(n, w) for n in nat) = by(witness=n)
                    bad: False = by(auto, yes, no)
                q: Q(n, w) = auto
        if all(Q(n, w) for n in nat):
            every: all(Q(n, w) for n in nat)
            if any(~Q(n, w) for n in nat):
                ex: any(~Q(n, w) for n in nat)
                n = choose(ex)
                q: Q(n, w) = every
                bad: False = auto
            none: ~any(~Q(n, w) for n in nat) = auto
        i: ~any(~Q(n, w) for n in nat) == all(Q(n, w) for n in nat) = L.iffI
    return event_same(s, i)


@theorem(theory="probability")
def event_const(M: Set[Set[a]], c: bool):
    h = given(sigma_algebra(M))
    show({w for w in a if c} in M)
    u = L.conjD1(L.sigma_algebra_def(h))
    t = event_member(u)
    n = event_not(h, t)
    if c:
        yes: c
        for w in a:
            i: member(w, univ) == c = by(auto, L.member_univ(x=w), yes)
        r: {w for w in a if c} in M = event_same(t, i)
    else:
        no: ~c
        for w in a:
            j: ~member(w, univ) == c = by(auto, L.member_univ(x=w), no)
        r: {w for w in a if c} in M = event_same(n, j)
    return auto


@theorem(theory="probability")
def event_or(M: Set[Set[a]], Q: Fn[a, bool], R: Fn[a, bool]):
    h, e, f = given(sigma_algebra(M), {w for w in a if Q(w)} in M, {w for w in a if R(w)} in M)
    show({w for w in a if Q(w) or R(w)} in M)

    def pick(n: nat, w):
        return (n == 0 and Q(w)) or (~(n == 0) and R(w))

    for n in nat:
        if n == 0:
            z: n == 0
            for w in a:
                i: Q(w) == pick(n, w) = by(auto, z)
            r: {w for w in a if pick(n, w)} in M = event_same(e, i)
        else:
            z: ~(n == 0)
            for w in a:
                j: R(w) == pick(n, w) = by(auto, z)
            r: {w for w in a if pick(n, w)} in M = event_same(f, j)
        g: {w for w in a if pick(n, w)} in M = auto
    u: {w for w in a if any(pick(n, w) for n in nat)} in M = event_ex(h, g)
    for w in a:
        if any(pick(n, w) for n in nat):
            ex: any(pick(n, w) for n in nat)
            n = choose(ex)
            one: Q(w) or R(w) = auto
        if Q(w) or R(w):
            z0: nat(0) == 0 = auto
            if nat(1) == 0:
                bad: False = linarith
            z1: ~(nat(1) == 0) = auto
            if Q(w):
                q: Q(w)
                z: pick(0, w) = by(auto, q, z0)
                two: any(pick(n, w) for n in nat) = by(witness=0)
            elif R(w):
                q: R(w)
                z: pick(1, w) = by(auto, q, z1)
                two: any(pick(n, w) for n in nat) = by(witness=1)
        k: any(pick(n, w) for n in nat) == (Q(w) or R(w)) = L.iffI
    return event_same(u, k)


@theorem(theory="probability")
def event_and(M: Set[Set[a]], Q: Fn[a, bool], R: Fn[a, bool]):
    h, e, f = given(sigma_algebra(M), {w for w in a if Q(w)} in M, {w for w in a if R(w)} in M)
    show({w for w in a if Q(w) and R(w)} in M)
    u: {w for w in a if ~Q(w) or ~R(w)} in M = event_or(h, event_not(h, e), event_not(h, f))
    v: {w for w in a if ~(~Q(w) or ~R(w))} in M = event_not(h, u)
    for w in a:
        i: ~(~Q(w) or ~R(w)) == (Q(w) and R(w)) = auto
    return event_same(v, i)


# Limits of real sequences.

@theorem(theory="probability")
def seq_lim_near(u: Fn[nat, real], l: real, e: real):
    h, p = given(seq_lim(u, l), 0 < e)
    show(any(all(implies(N <= n, abs(u(n) - l) < e) for n in nat) for N in nat))
    f = L.seq_lim_def(h)
    return f


@theorem(theory="probability")
def seq_lim_unique(u: Fn[nat, real], x: real, y: real):
    hx, hy = given(seq_lim(u, x), seq_lim(u, y))
    show(x == y)
    if x != y:
        apart: x - y != 0 = L.real_sub_0
        half: 0 < abs(x - y) / 2 = linarith(L.real_abs_nz(apart))
        N1, near_x = choose(seq_lim_near(hx, half))
        N2, near_y = choose(seq_lim_near(hy, half))
        _: False = linarith(near_x(N1 + N2), near_y(N1 + N2))
    return auto


@theorem(theory="probability")
def seq_lim_eventually(u: Fn[nat, real], l: real, K: nat):
    h = given(all(implies(K <= n, u(n) == l) for n in nat))
    show(seq_lim(u, l))
    for e in real:
        if 0 < e:
            pos: 0 < e
            for n in nat:
                if K <= n:
                    s: u(n) == l = h
                    _: abs(u(n) - l) < e = by(arith, s, pos)
            _: any(all(implies(N <= n, abs(u(n) - l) < e) for n in nat) for N in nat) = by(witness=K)
    return L.seq_lim_def


@theorem(theory="probability")
def seq_lim_add(u: Fn[nat, real], v: Fn[nat, real], x: real, y: real):
    hx, hy = given(seq_lim(u, x), seq_lim(v, y))
    show(seq_lim(lambda n: u(n) + v(n), x + y))
    for e in real:
        if 0 < e:
            half: 0 < e / 2 = linarith
            N1, near_x = choose(seq_lim_near(hx, half))
            N2, near_y = choose(seq_lim_near(hy, half))
            for n in nat:
                if N1 + N2 <= n:
                    _: abs(u(n) + v(n) - (x + y)) < e = linarith(near_x(n), near_y(n))
            _: any(all(implies(N <= n, abs(u(n) + v(n) - (x + y)) < e) for n in nat) for N in nat) = by(witness=N1 + N2)
    return L.seq_lim_def


@theorem(theory="probability")
def seq_lim_scale(u: Fn[nat, real], x: real, c: real):
    h = given(seq_lim(u, x))
    show(seq_lim(lambda n: c * u(n), c * x))
    for e in real:
        if 0 < e:
            pos: 0 < e
            ac: 0 <= abs(c) = L.real_abs_pos
            d: 0 < abs(c) + 1 = linarith
            nz: ~(abs(c) + 1 == 0) = by(arith, d)
            q: 0 < e / (abs(c) + 1) = L.real_lt_div(pos, d)
            m: e / (abs(c) + 1) * (abs(c) + 1) == e = L.real_div_rmul
            N1, near = choose(seq_lim_near(h, q))
            for n in nat:
                if N1 <= n:
                    k: abs(u(n) - x) < e / (abs(c) + 1) = near
                    r: c * u(n) - c * x == c * (u(n) - x) = ring
                    s: abs(c * u(n) - c * x) == abs(c * (u(n) - x)) == abs(c) * abs(u(n) - x) = by(r, L.real_abs_mul)
                    t: abs(c) * abs(u(n) - x) <= abs(c) * (e / (abs(c) + 1)) = L.real_le_lmul(ac, L.real_lt_imp_le(k))
                    v: e / (abs(c) + 1) * (abs(c) + 1) == abs(c) * (e / (abs(c) + 1)) + e / (abs(c) + 1) = ring
                    _: abs(c * u(n) - c * x) < e = linarith(s, t, v, m, q)
            _: any(all(implies(N <= n, abs(c * u(n) - c * x) < e) for n in nat) for N in nat) = by(witness=N1)
    return L.seq_lim_def


@theorem(theory="probability")
def seq_lim_le(u: Fn[nat, real], v: Fn[nat, real], x: real, y: real):
    hx, hy, le = given(seq_lim(u, x), seq_lim(v, y), all(u(n) <= v(n) for n in nat))
    show(x <= y)
    if y < x:
        half: 0 < (x - y) / 2 = linarith
        N1, near_x = choose(seq_lim_near(hx, half))
        N2, near_y = choose(seq_lim_near(hy, half))
        _: False = linarith(near_x(N1 + N2), near_y(N1 + N2), le(N1 + N2))
    n: ~(y < x) = auto
    return arith(n)


@theorem(theory="probability")
def seq_lim_const(c: real):
    show(seq_lim(lambda n: c, c))
    for n in nat:
        if nat(0) <= n:
            _: c == c = L.eq_refl
    return seq_lim_eventually


@theorem(theory="probability")
def seq_lim_Suc(u: Fn[nat, real], x: real):
    h = given(seq_lim(u, x))
    show(seq_lim(lambda n: u(Suc(n)), x))
    for e in real:
        if 0 < e:
            pos: 0 < e
            N1, near = choose(seq_lim_near(h, pos))
            for n in nat:
                if N1 <= n:
                    o: N1 <= Suc(n) = linarith
                    _: abs(u(Suc(n)) - x) < e = near
            _: any(all(implies(N <= n, abs(u(Suc(n)) - x) < e) for n in nat) for N in nat) = by(witness=N1)
    return L.seq_lim_def


@theorem(theory="probability")
def seq_lim_const_zero(c: real, l: real):
    "The multiples of ``c`` converge only if ``c`` is 0."
    h = given(seq_lim(psum(lambda n: c), l))
    show(c == 0)
    s = seq_lim_Suc(h)
    for n in nat:
        r: psum(lambda n: c, Suc(n)) == psum(lambda n: c, n) + c = L.psum_def_2
    k = seq_lim_add(h, seq_lim_const(c=c))
    for n in nat:
        le1: psum(lambda n: c, Suc(n)) <= psum(lambda n: c, n) + c = linarith(r(n))
        le2: psum(lambda n: c, n) + c <= psum(lambda n: c, Suc(n)) = linarith(r(n))
    p: l <= l + c = seq_lim_le(s, k, le1)
    q: l + c <= l = seq_lim_le(k, s, le2)
    return linarith(p, q)


@theorem(theory="probability")
def seq_lim_same(u: Fn[nat, real], v: Fn[nat, real], l: real):
    h, s = given(seq_lim(u, l), all(u(n) == v(n) for n in nat))
    show(seq_lim(v, l))
    for n in nat:
        e: u(n) == v(n) = s
    f: u == v = L.extension(e)
    return by(f, h)


@theorem(theory="probability")
def seq_lim_value(u: Fn[nat, real], x: real, y: real):
    h, s = given(seq_lim(u, x), x == y)
    show(seq_lim(u, y))
    return by(s, h)


@theorem(theory="probability")
def increasing_sets(A: Fn[nat, Set[a]], m: nat, n: nat, w: a):
    i, l, e = given(all(all(implies(w in A(n), w in A(Suc(n))) for w in a) for n in nat), m <= n, w in A(m))
    show(w in A(n))
    match n:
        case 0:
            z: m == 0 = linarith
            t: A(m) == A(0) == A(0) = by(z, L.eq_refl)
            return by(t, e)
        case Suc(k):
            if m <= k:
                le: m <= k
                ih: w in A(k) = increasing_sets(A, m, k, w)
                r0: w in A(k + 1) = i
                sk: Suc(k) == k + 1 = linarith
                r: w in A(Suc(k)) = by(sk, r0)
            else:
                no: ~(m <= k)
                eq: m == Suc(k) = linarith(no, l)
                t: A(m) == A(Suc(k)) == A(Suc(k)) = by(eq, L.eq_refl)
                r: w in A(Suc(k)) = by(t, e)


@theorem(theory="probability")
def seq_lim_one_minus(u: Fn[nat, real], x: real):
    h = given(seq_lim(u, x))
    show(seq_lim(lambda n: 1 - u(n), 1 - x))
    for e in real:
        if 0 < e:
            pos: 0 < e
            N1, near = choose(seq_lim_near(h, pos))
            for n in nat:
                if N1 <= n:
                    k: abs(u(n) - x) < e = near
                    _: abs(1 - u(n) - (1 - x)) < e = linarith(k)
            _: any(all(implies(N <= n, abs(1 - u(n) - (1 - x)) < e) for n in nat) for N in nat) = by(witness=N1)
    return L.seq_lim_def


# Rules for a probability. Sets that are built from others are named by a variable ``C`` with a
# hypothesis on its members, so that a rule applies to any way of writing the set.

@theorem(theory="probability")
def prob_same(P: Fn[Set[a], real], A: Set[a], B: Set[a]):
    h = given(all((w in A) == (w in B) for w in a))
    show(P(A) == P(B))
    e: A == B = L.member_ext(h)
    c: P(A) == P(B) == P(B) = by(e, L.eq_refl)


@theorem(theory="probability")
def prob_nonneg(M: Set[Set[a]], P: Fn[Set[a], real], A: Set[a]):
    h, e = given(prob_space(M, P), A in M)
    show(0 <= P(A))
    p0 = L.prob_space_def(h)
    f = L.conjD1(L.conjD2(L.conjD2(L.conjD2(p0))))
    return f


@theorem(theory="probability")
def prob_countable(M: Set[Set[a]], P: Fn[Set[a], real], A: Fn[nat, Set[a]], C: Set[a]):
    h, e, d, c = given(prob_space(M, P), all(A(n) in M for n in nat),
                       all(all(all(implies(w in A(m), implies(w in A(n), m == n)) for w in a) for n in nat) for m in nat),
                       all((w in C) == any(w in A(n) for n in nat) for w in a))
    show(seq_lim(psum(lambda n: P(A(n))), P(C)))
    f = L.conjD2(L.conjD2(L.conjD2(L.conjD2(L.conjD2(L.prob_space_def(h))))))
    for m in nat:
        for n in nat:
            if ~(m == n):
                ne: ~(m == n)
                for w in a:
                    if w in A(m):
                        if w in A(n):
                            d0: m == n = d
                            bad: False = auto
                        d2: ~(w in A(n)) = auto
                    d1: implies(w in A(m), ~(w in A(n))) = auto
                    i1: (w in A(m) & A(n)) == (w in A(m) and w in A(n)) = L.member_inter_iff
                    i2: ~(w in Set[a]()) = L.member_empty
                    i: (w in A(m) & A(n)) == (w in Set[a]()) = by(auto, d1, i1, i2)
                z: A(m) & A(n) == Set[a]() = L.member_ext(i)
    r = f(e, z)
    for w in a:
        c1: (w in C) == any(w in A(n) for n in nat) = c
        c2: (w in {x for x in a if any(x in A(n) for n in nat)}) == any(w in A(n) for n in nat) = L.member_collect
        g: (w in {x for x in a if any(x in A(n) for n in nat)}) == (w in C) = by(auto, c1, c2)
    s: P({x for x in a if any(x in A(n) for n in nat)}) == P(C) = prob_same(g)
    return by(s, r)


@theorem(theory="probability")
def prob_none(M: Set[Set[a]], P: Fn[Set[a], real], A: Set[a]):
    h, e = given(prob_space(M, P), all(~(w in A) for w in a))
    show(P(A) == 0)
    k: {w for w in a if False} in M = event_const(prob_space_sigma(h))
    for w in a:
        i1: ~(w in A) = e
        i2: (w in {w for w in a if False}) == False = L.member_collect
        i: (w in {w for w in a if False}) == (w in A) = by(auto, i1, i2)
    t: {w for w in a if False} == A = L.member_ext(i)
    am: A in M = by(t, k)
    for n in nat:
        an: A in M = am
    for m in nat:
        for n in nat:
            for w in a:
                j1: ~(w in A) = e
                j: implies(w in A, implies(w in A, m == n)) = by(auto, j1)
    for w in a:
        j1: ~(w in A) = e
        if any(w in A for n in nat):
            hx: any(w in A for n in nat)
            n = choose(hx)
            bad: False = auto
        x2: ~any(w in A for n in nat) = auto
        u: (w in A) == any(w in A for n in nat) = by(auto, j1, x2)
    r: seq_lim(psum(lambda n: P(A)), P(A)) = prob_countable(h, an, j, u)
    return seq_lim_const_zero(r)


@theorem(theory="probability")
def psum_two(u: Fn[nat, real], n: nat):
    z, k = given(all(implies(2 <= n, u(n) == 0) for n in nat), 2 <= n)
    show(psum(u, n) == u(0) + u(1))
    match n:
        case 0:
            bad: False = linarith
            return auto
        case Suc(m):
            s: psum(u, Suc(m)) == psum(u, m) + u(m) = L.psum_def_2
            if m == 1:
                q: m == 1
                a0: psum(u, 0) == 0 = L.psum_def_1
                a1: psum(u, Suc(0)) == psum(u, 0) + u(0) = L.psum_def_2
                o: m == Suc(0) = linarith
                a2: psum(u, m) == psum(u, Suc(0)) == psum(u, Suc(0)) = by(o, L.eq_refl)
                a3: u(m) == u(1) == u(1) = by(q, L.eq_refl)
                r: psum(u, Suc(m)) == u(0) + u(1) = linarith(s, a0, a1, a2, a3)
            else:
                q: ~(m == 1)
                if m < 2:
                    e1: m == 1 = linarith
                    bad: False = auto
                k1: ~(m < 2) = auto
                k2: 2 <= m = linarith(k1)
                ih: psum(u, m) == u(0) + u(1) = psum_two(u, m)
                zm: u(m) == 0 = z
                r: psum(u, Suc(m)) == u(0) + u(1) = linarith(s, ih, zm)
            f: psum(u, Suc(m)) == u(0) + u(1) = auto


@theorem(theory="probability")
def prob_two(M: Set[Set[a]], P: Fn[Set[a], real], A: Set[a], B: Set[a], C: Set[a]):
    h, ea, eb, d, c = given(prob_space(M, P), A in M, B in M, all(~(w in A and w in B) for w in a),
                            all((w in C) == (w in A or w in B) for w in a))
    show(P(C) == P(A) + P(B))

    def S(n: nat):
        return {w for w in a if (n == 0 and w in A) or (n == 1 and w in B)}

    o: nat(0) == 0 = auto
    if nat(1) == 0:
        bad: False = linarith
    o1: ~(nat(1) == 0) = auto
    o2: ~(nat(0) == 1) = auto
    o3: nat(1) == 1 = auto
    for n in nat:
        for w in a:
            mem: (w in S(n)) == ((n == 0 and w in A) or (n == 1 and w in B)) = L.member_collect
    for w in a:
        i0: (w in A) == (w in S(0)) = by(auto, mem(0, w), o, o2)
        i1: (w in B) == (w in S(1)) = by(auto, mem(1, w), o1, o3)
    p0: P(A) == P(S(0)) = prob_same(i0)
    p1: P(B) == P(S(1)) = prob_same(i1)
    s0: A == S(0) = L.member_ext(i0)
    s1: B == S(1) = L.member_ext(i1)
    for n in nat:
        if 2 <= n:
            k: 2 <= n
            if n == 0:
                bad: False = linarith
            if n == 1:
                bad: False = linarith
            n0: ~(n == 0) = auto
            n1: ~(n == 1) = auto
            for w in a:
                v: ~(w in S(n)) = by(auto, mem(n, w), n0, n1)
            z: P(S(n)) == 0 = prob_none(h, v)
    sg = prob_space_sigma(h)
    for n in nat:
        if n == 0:
            q: n == 0
            if n == 1:
                bad: False = linarith
            q1: ~(n == 1) = auto
            for w in a:
                v: (w in A) == (w in S(n)) = by(auto, mem(n, w), q, q1)
            en: S(n) in M = event_eq(ea, v)
        else:
            q: ~(n == 0)
            if n == 1:
                q1: n == 1
                for w in a:
                    v: (w in B) == (w in S(n)) = by(auto, mem(n, w), q, q1)
                en: S(n) in M = event_eq(eb, v)
            else:
                q1: ~(n == 1)
                k0: {w for w in a if False} in M = event_const(sg)
                for w in a:
                    v0: (w in {w for w in a if False}) == False = L.member_collect
                    v: (w in {w for w in a if False}) == (w in S(n)) = by(auto, mem(n, w), v0, q, q1)
                en: S(n) in M = event_eq(k0, v)
            en: S(n) in M = auto
        eN: S(n) in M = auto
    for m in nat:
        for n in nat:
            for w in a:
                dw: ~(w in A and w in B) = d
                if w in S(m):
                    y1: w in S(m)
                    x1: (m == 0 and w in A) or (m == 1 and w in B) = by(auto, mem(m, w), y1)
                    if w in S(n):
                        y2: w in S(n)
                        x2: (n == 0 and w in A) or (n == 1 and w in B) = by(auto, mem(n, w), y2)
                        x3: (m == 0 and n == 0) or (m == 1 and n == 1) = by(auto, x1, x2, dw)
                        if m == 0 and n == 0:
                            mn: m == n = auto
                        elif m == 1 and n == 1:
                            mn: m == n = auto
    for w in a:
        cw: (w in C) == (w in A or w in B) = c
        if w in C:
            wc: w in C
            t0: w in A or w in B = by(auto, cw, wc)
            j0: (w in A) == (w in S(0)) = i0
            j1: (w in B) == (w in S(1)) = i1
            t1: w in S(0) or w in S(1) = by(auto, j0, j1, t0)
            if w in S(0):
                x: w in S(0)
                y: any(w in S(n) for n in nat) = by(x, witness=nat(0))
            elif w in S(1):
                x: w in S(1)
                y: any(w in S(n) for n in nat) = by(x, witness=nat(1))
        if any(w in S(n) for n in nat):
            hx: any(w in S(n) for n in nat)
            n = choose(hx)
            y: w in S(n)
            t2: w in C = by(auto, mem(n, w), y, cw)
        u: (w in C) == any(w in S(n) for n in nat) = L.iffI
    r: seq_lim(psum(lambda n: P(S(n))), P(C)) = prob_countable(h, eN, u)
    for n in nat:
        if 2 <= n:
            fin: psum(lambda n: P(S(n)), n) == P(S(0)) + P(S(1)) = psum_two(z)
    r2: seq_lim(psum(lambda n: P(S(n))), P(S(0)) + P(S(1))) = seq_lim_eventually(fin)
    e = seq_lim_unique(r, r2)
    return linarith(e, p0, p1)


@theorem(theory="probability")
def prob_split(M: Set[Set[a]], P: Fn[Set[a], real], A: Set[a], B: Set[a]):
    h, ea, eb = given(prob_space(M, P), A in M, B in M)
    show(P(A) == P({w for w in a if w in A and w in B}) + P({w for w in a if w in A and ~(w in B)}))
    sg = prob_space_sigma(h)
    ma = event_member(ea)
    mb = event_member(eb)
    e1: {w for w in a if w in A and w in B} in M = event_and(sg, ma, mb)
    nb: {w for w in a if ~(w in B)} in M = event_not(sg, mb)
    e2: {w for w in a if w in A and ~(w in B)} in M = event_and(sg, ma, nb)
    for w in a:
        i1: (w in {w for w in a if w in A and w in B}) == (w in A and w in B) = L.member_collect
        i2: (w in {w for w in a if w in A and ~(w in B)}) == (w in A and ~(w in B)) = L.member_collect
        d: ~(w in {w for w in a if w in A and w in B} and w in {w for w in a if w in A and ~(w in B)}) = by(auto, i1, i2)
        c: (w in A) == (w in {w for w in a if w in A and w in B} or w in {w for w in a if w in A and ~(w in B)}) = by(auto, i1, i2)
    return prob_two(h, e1, e2, d, c)


@theorem(theory="probability")
def prob_mono(M: Set[Set[a]], P: Fn[Set[a], real], A: Set[a], B: Set[a]):
    h, ea, eb, s = given(prob_space(M, P), A in M, B in M, all(implies(w in A, w in B) for w in a))
    show(P(A) <= P(B))
    sg = prob_space_sigma(h)
    e: P(B) == P({w for w in a if w in B and w in A}) + P({w for w in a if w in B and ~(w in A)}) = prob_split(h, eb, ea)
    for w in a:
        if w in A:
            i00: w in B = s
        i0: implies(w in A, w in B) = auto
        i1: (w in {w for w in a if w in B and w in A}) == (w in B and w in A) = L.member_collect
        i: (w in {w for w in a if w in B and w in A}) == (w in A) = by(auto, i0, i1)
    q: P({w for w in a if w in B and w in A}) == P(A) = prob_same(i)
    nb: {w for w in a if ~(w in A)} in M = event_not(sg, event_member(ea))
    r: {w for w in a if w in B and ~(w in A)} in M = event_and(sg, event_member(eb), nb)
    p: 0 <= P({w for w in a if w in B and ~(w in A)}) = prob_nonneg(h, r)
    return linarith(e, q, p)


@theorem(theory="probability")
def prob_all(M: Set[Set[a]], P: Fn[Set[a], real], A: Set[a]):
    h, e = given(prob_space(M, P), all(w in A for w in a))
    show(P(A) == 1)
    u = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(L.prob_space_def(h))))))
    for w in a:
        i1: w in A = e
        i: member(w, univ) == (w in A) = by(auto, i1, L.member_univ(x=w))
    q = prob_same(i, P=P)
    return linarith(q, u)


@theorem(theory="probability")
def prob_compl(M: Set[Set[a]], P: Fn[Set[a], real], A: Set[a]):
    h, ea = given(prob_space(M, P), A in M)
    show(P({w for w in a if ~(w in A)}) == 1 - P(A))
    sg = prob_space_sigma(h)
    e2: {w for w in a if ~(w in A)} in M = event_not(sg, event_member(ea))
    for w in a:
        i1: (w in {w for w in a if ~(w in A)}) == ~(w in A) = L.member_collect
        i3: (w in {w for w in a if True}) == True = L.member_collect
        d: ~(w in A and w in {w for w in a if ~(w in A)}) = by(auto, i1)
        c: (w in {w for w in a if True}) == (w in A or w in {w for w in a if ~(w in A)}) = by(auto, i1, i3)
        f: w in {w for w in a if True} = by(auto, i3)
    s: P({w for w in a if True}) == P(A) + P({w for w in a if ~(w in A)}) = prob_two(h, ea, e2, d, c)
    o: P({w for w in a if True}) == 1 = prob_all(h, f)
    return linarith(s, o)


@theorem(theory="probability")
def prob_le_1(M: Set[Set[a]], P: Fn[Set[a], real], A: Set[a]):
    h, ea = given(prob_space(M, P), A in M)
    show(P(A) <= 1)
    e2: {w for w in a if ~(w in A)} in M = event_not(prob_space_sigma(h), event_member(ea))
    p: 0 <= P({w for w in a if ~(w in A)}) = prob_nonneg(h, e2)
    c = prob_compl(h, ea)
    return linarith(p, c)


@theorem(theory="probability")
def prob_union_le(M: Set[Set[a]], P: Fn[Set[a], real], A: Set[a], B: Set[a], C: Set[a]):
    h, ea, eb, ec, s = given(prob_space(M, P), A in M, B in M, C in M,
                             all(implies(w in C, w in A or w in B) for w in a))
    show(P(C) <= P(A) + P(B))
    sg = prob_space_sigma(h)
    e: P(C) == P({w for w in a if w in C and w in A}) + P({w for w in a if w in C and ~(w in A)}) = prob_split(h, ec, ea)
    e1: {w for w in a if w in C and w in A} in M = event_and(sg, event_member(ec), event_member(ea))
    na: {w for w in a if ~(w in A)} in M = event_not(sg, event_member(ea))
    e2: {w for w in a if w in C and ~(w in A)} in M = event_and(sg, event_member(ec), na)
    for w in a:
        if w in C:
            i00: w in A or w in B = s
        i0: implies(w in C, w in A or w in B) = auto
        i1: (w in {w for w in a if w in C and w in A}) == (w in C and w in A) = L.member_collect
        i2: (w in {w for w in a if w in C and ~(w in A)}) == (w in C and ~(w in A)) = L.member_collect
        j1: implies(w in {w for w in a if w in C and w in A}, w in A) = by(auto, i1)
        j2: implies(w in {w for w in a if w in C and ~(w in A)}, w in B) = by(auto, i0, i2)
    p1: P({w for w in a if w in C and w in A}) <= P(A) = prob_mono(h, e1, ea, j1)
    p2: P({w for w in a if w in C and ~(w in A)}) <= P(B) = prob_mono(h, e2, eb, j2)
    return linarith(e, p1, p2)


@theorem(theory="probability")
def first_index(Q: Pred[nat], n: nat):
    h = given(Q(n))
    show(any(Q(k) and ~any(m < k and Q(m) for m in nat) for k in nat))
    decreasing(n)
    if any(m < n and Q(m) for m in nat):
        ex: any(m < n and Q(m) for m in nat)
        m, r = choose(ex)
        lt: m < n = L.conjD1(r)
        qm: Q(m) = L.conjD2(r)
        return first_index(Q, m)
    else:
        none: ~any(m < n and Q(m) for m in nat)
        c: Q(n) and ~any(m < n and Q(m) for m in nat) = L.conjI(h, none)
        return by(c, witness=n)


@theorem(theory="probability")
def event_before(M: Set[Set[a]], A: Fn[nat, Set[a]], n: nat):
    s, e = given(sigma_algebra(M), all(A(n) in M for n in nat))
    show({w for w in a if any(m < n and w in A(m) for m in nat)} in M)
    for m in nat:
        am: A(m) in M = e
        c: {w for w in a if m < n} in M = event_const(s)
        b: {w for w in a if m < n and w in A(m)} in M = event_and(s, c, event_member(am))
    return event_ex(s, b)


@theorem(theory="probability")
def event_new(M: Set[Set[a]], A: Fn[nat, Set[a]], n: nat):
    s, e = given(sigma_algebra(M), all(A(n) in M for n in nat))
    show({w for w in a if w in A(n) and ~any(m < n and w in A(m) for m in nat)} in M)
    an: A(n) in M = e
    b: {w for w in a if any(m < n and w in A(m) for m in nat)} in M = event_before(s, e)
    return event_and(s, event_member(an), event_not(s, b))


@theorem(theory="probability")
def prob_new_sum(M: Set[Set[a]], P: Fn[Set[a], real], A: Fn[nat, Set[a]], n: nat):
    h, e = given(prob_space(M, P), all(A(n) in M for n in nat))
    show(psum(lambda n: P({w for w in a if w in A(n) and ~any(m < n and w in A(m) for m in nat)}), n)
         == P({w for w in a if any(m < n and w in A(m) for m in nat)}))

    match n:
        case 0:
            def new(n: nat):
                return {w for w in a if w in A(n) and ~any(m < n and w in A(m) for m in nat)}

            def old(n: nat):
                return {w for w in a if any(m < n and w in A(m) for m in nat)}

            z: psum(lambda n: P(new(n)), 0) == 0 = L.psum_def_1
            for w in a:
                m0: (w in old(0)) == any(m < 0 and w in A(m) for m in nat) = L.member_collect
                if any(m < 0 and w in A(m) for m in nat):
                    ex: any(m < 0 and w in A(m) for m in nat)
                    m, r = choose(ex)
                    lt: m < 0 = L.conjD1(r)
                    bad: False = linarith(lt)
                no: ~any(m < 0 and w in A(m) for m in nat) = auto
                n0: ~(w in old(0)) = by(auto, m0, no)
            q: P(old(0)) == 0 = prob_none(h, n0)
            f: psum(lambda n: P(new(n)), 0) == P(old(0)) = linarith(z, q)
        case Suc(k):
            def new(n: nat):
                return {w for w in a if w in A(n) and ~any(m < n and w in A(m) for m in nat)}

            def old(n: nat):
                return {w for w in a if any(m < n and w in A(m) for m in nat)}

            s: psum(lambda n: P(new(n)), Suc(k)) == psum(lambda n: P(new(n)), k) + P(new(k)) = L.psum_def_2
            ih: psum(lambda n: P(new(n)), k) == P(old(k)) = prob_new_sum(M, P, A, k)
            sg = prob_space_sigma(h)
            e1: old(k) in M = event_before(sg, e)
            e2: new(k) in M = event_new(sg, e)
            for w in a:
                m1: (w in old(k)) == any(m < k and w in A(m) for m in nat) = L.member_collect
                m2: (w in new(k)) == (w in A(k) and ~any(m < k and w in A(m) for m in nat)) = L.member_collect
                m3: (w in old(Suc(k))) == any(m < Suc(k) and w in A(m) for m in nat) = L.member_collect
                d: ~(w in old(k) and w in new(k)) = by(auto, m1, m2)
                if any(m < Suc(k) and w in A(m) for m in nat):
                    ex: any(m < Suc(k) and w in A(m) for m in nat)
                    m, r = choose(ex)
                    lt: m < Suc(k) = L.conjD1(r)
                    wm: w in A(m) = L.conjD2(r)
                    if m < k:
                        lk: m < k
                        c: m < k and w in A(m) = L.conjI(lk, wm)
                        t: any(m < k and w in A(m) for m in nat) = by(c, witness=m)
                        t1: any(m < k and w in A(m) for m in nat) or w in A(k) = by(auto, t)
                    else:
                        nl: ~(m < k)
                        eq: m == k = linarith(nl, lt)
                        wk: w in A(k) = by(eq, wm)
                        t1: any(m < k and w in A(m) for m in nat) or w in A(k) = by(auto, wk)
                    t2: any(m < k and w in A(m) for m in nat) or w in A(k) = auto
                if any(m < k and w in A(m) for m in nat):
                    ex: any(m < k and w in A(m) for m in nat)
                    m, r = choose(ex)
                    lt: m < k = L.conjD1(r)
                    wm: w in A(m) = L.conjD2(r)
                    lk: m < Suc(k) = linarith(lt)
                    c: m < Suc(k) and w in A(m) = L.conjI(lk, wm)
                    t: any(m < Suc(k) and w in A(m) for m in nat) = by(c, witness=m)
                if w in A(k):
                    wk: w in A(k)
                    lk: k < Suc(k) = linarith
                    c: k < Suc(k) and w in A(k) = L.conjI(lk, wk)
                    u: any(m < Suc(k) and w in A(m) for m in nat) = by(c, witness=k)
                v: (w in old(Suc(k))) == (w in old(k) or w in new(k)) = by(auto, m1, m2, m3, t2, t, u)
            p: P(old(Suc(k))) == P(old(k)) + P(new(k)) = prob_two(h, e1, e2, d, v)
            f: psum(lambda n: P(new(n)), Suc(k)) == P(old(Suc(k))) = linarith(s, ih, p)


@theorem(theory="probability")
def prob_unions_limit(M: Set[Set[a]], P: Fn[Set[a], real], A: Fn[nat, Set[a]], C: Set[a]):
    h, e, c = given(prob_space(M, P), all(A(n) in M for n in nat), all((w in C) == any(w in A(n) for n in nat) for w in a))
    show(seq_lim(lambda n: P({w for w in a if any(m < n and w in A(m) for m in nat)}), P(C)))

    def new(n: nat):
        return {w for w in a if w in A(n) and ~any(m < n and w in A(m) for m in nat)}

    def old(n: nat):
        return {w for w in a if any(m < n and w in A(m) for m in nat)}

    sg = prob_space_sigma(h)
    for n in nat:
        en: new(n) in M = event_new(sg, e)
    for n in nat:
        for w in a:
            mem: (w in new(n)) == (w in A(n) and ~any(m < n and w in A(m) for m in nat)) = L.member_collect
    for m in nat:
        for n in nat:
            for w in a:
                if w in new(m):
                    y1: w in new(m)
                    x1: w in A(m) and ~any(k < m and w in A(k) for k in nat) = by(auto, mem(m, w), y1)
                    if w in new(n):
                        y2: w in new(n)
                        x2: w in A(n) and ~any(k < n and w in A(k) for k in nat) = by(auto, mem(n, w), y2)
                        if m < n:
                            lt: m < n
                            c1: m < n and w in A(m) = L.conjI(lt, L.conjD1(x1))
                            t: any(k < n and w in A(k) for k in nat) = by(c1, witness=m)
                            bad: False = by(auto, t, x2)
                        n1: ~(m < n) = auto
                        if n < m:
                            lt: n < m
                            c1: n < m and w in A(n) = L.conjI(lt, L.conjD1(x2))
                            t: any(k < m and w in A(k) for k in nat) = by(c1, witness=n)
                            bad: False = by(auto, t, x1)
                        n2: ~(n < m) = auto
                        eq: m == n = linarith(n1, n2)
    for w in a:
        cw: (w in C) == any(w in A(n) for n in nat) = c
        if w in C:
            wc: w in C
            ex: any(w in A(n) for n in nat) = by(auto, cw, wc)
            n, wn = choose(ex)
            f: any(w in A(k) and ~any(m < k and w in A(m) for m in nat) for k in nat) = first_index(lambda k: w in A(k), n)
            k, r = choose(f)
            wk: w in new(k) = by(auto, mem(k, w), r)
            t: any(w in new(n) for n in nat) = by(wk, witness=k)
        if any(w in new(n) for n in nat):
            hx: any(w in new(n) for n in nat)
            n, y = choose(hx)
            wa: w in A(n) = by(auto, mem(n, w), y)
            x: any(w in A(n) for n in nat) = by(wa, witness=n)
            t2: w in C = by(auto, cw, x)
        u: (w in C) == any(w in new(n) for n in nat) = L.iffI
    r: seq_lim(psum(lambda n: P(new(n))), P(C)) = prob_countable(h, en, u)
    for n in nat:
        s: psum(lambda n: P(new(n)), n) == P(old(n)) = prob_new_sum(h, e)
    return seq_lim_same(r, s)


@theorem(theory="probability")
def prob_increasing(M: Set[Set[a]], P: Fn[Set[a], real], A: Fn[nat, Set[a]], C: Set[a]):
    h, e, i, c = given(prob_space(M, P), all(A(n) in M for n in nat),
                       all(all(implies(w in A(n), w in A(Suc(n))) for w in a) for n in nat),
                       all((w in C) == any(w in A(n) for n in nat) for w in a))
    show(seq_lim(lambda n: P(A(n)), P(C)))

    def old(n: nat):
        return {w for w in a if any(m < n and w in A(m) for m in nat)}

    r: seq_lim(lambda n: P(old(n)), P(C)) = prob_unions_limit(h, e, c)
    r2: seq_lim(lambda n: P(old(Suc(n))), P(C)) = seq_lim_Suc(r, u=lambda n: P(old(n)))
    for n in nat:
        for w in a:
            m1: (w in old(Suc(n))) == any(m < Suc(n) and w in A(m) for m in nat) = L.member_collect
            if any(m < Suc(n) and w in A(m) for m in nat):
                ex: any(m < Suc(n) and w in A(m) for m in nat)
                m, q = choose(ex)
                lt: m <= n = linarith(L.conjD1(q))
                t: w in A(n) = increasing_sets(i, lt, L.conjD2(q))
            if w in A(n):
                wn: w in A(n)
                lt: n < Suc(n) = linarith
                b: n < Suc(n) and w in A(n) = L.conjI(lt, wn)
                t2: any(m < Suc(n) and w in A(m) for m in nat) = by(b, witness=n)
            u: (w in old(Suc(n))) == (w in A(n)) = by(auto, m1, t, t2)
        s: P(old(Suc(n))) == P(A(n)) = prob_same(u)
    return seq_lim_same(r2, s)


@theorem(theory="probability")
def prob_decreasing(M: Set[Set[a]], P: Fn[Set[a], real], A: Fn[nat, Set[a]], C: Set[a]):
    h, e, i, c = given(prob_space(M, P), all(A(n) in M for n in nat),
                       all(all(implies(w in A(Suc(n)), w in A(n)) for w in a) for n in nat),
                       all((w in C) == all(w in A(n) for n in nat) for w in a))
    show(seq_lim(lambda n: P(A(n)), P(C)))

    def no(n: nat):
        return {w for w in a if ~(w in A(n))}

    sg = prob_space_sigma(h)
    for n in nat:
        an: A(n) in M = e
        bn: no(n) in M = event_not(sg, event_member(an))
        pn: P(no(n)) == 1 - P(A(n)) = prob_compl(h, an)
        for w in a:
            m0: (w in no(n)) == ~(w in A(n)) = L.member_collect
            m1: (w in no(Suc(n))) == ~(w in A(Suc(n))) = L.member_collect
            if w in A(Suc(n)):
                x: w in A(n) = i
            j: implies(w in no(n), w in no(Suc(n))) = by(auto, m0, m1, x)
    for n in nat:
        mem: {w for w in a if w in A(n)} in M = event_member
    all_in: {w for w in a if all(w in A(n) for n in nat)} in M = event_all(sg, mem)
    for w in a:
        k0: (w in {w for w in a if all(w in A(n) for n in nat)}) == all(w in A(n) for n in nat) = L.member_collect
        k1: (w in C) == all(w in A(n) for n in nat) = c
        k: (w in {w for w in a if all(w in A(n) for n in nat)}) == (w in C) = by(auto, k0, k1)
    ec: C in M = event_eq(all_in, k)
    for w in a:
        c0: (w in {w for w in a if ~(w in C)}) == ~(w in C) = L.member_collect
        c1: (w in C) == all(w in A(n) for n in nat) = c
        if any(w in no(n) for n in nat):
            hx: any(w in no(n) for n in nat)
            n, y = choose(hx)
            y0: (w in no(n)) == ~(w in A(n)) = L.member_collect
            if all(w in A(n) for n in nat):
                every: all(w in A(n) for n in nat)
                yes: w in A(n) = every
                bad: False = by(auto, yes, y0, y)
            t1: ~all(w in A(n) for n in nat) = auto
        if ~all(w in A(n) for n in nat):
            na: ~all(w in A(n) for n in nat)
            ex: any(~(w in A(n)) for n in nat) = by(auto, L.not_all(P=lambda n: w in A(n)), na)
            n, y = choose(ex)
            y0: (w in no(n)) == ~(w in A(n)) = L.member_collect
            y1: w in no(n) = by(auto, y0, y)
            t2: any(w in no(n) for n in nat) = by(y1, witness=n)
        u: (w in {w for w in a if ~(w in C)}) == any(w in no(n) for n in nat) = by(auto, c0, c1, t1, t2)
    r: seq_lim(lambda n: P(no(n)), P({w for w in a if ~(w in C)})) = prob_increasing(h, bn, j, u)
    pc: P({w for w in a if ~(w in C)}) == 1 - P(C) = prob_compl(h, ec)
    r1: seq_lim(lambda n: 1 - P(no(n)), 1 - P({w for w in a if ~(w in C)})) = seq_lim_one_minus(r)
    for n in nat:
        q: 1 - P(no(n)) == P(A(n)) = linarith(pn(n))
    q2: 1 - P({w for w in a if ~(w in C)}) == P(C) = linarith(pc)
    r2: seq_lim(lambda n: P(A(n)), 1 - P({w for w in a if ~(w in C)})) = seq_lim_same(r1, q)
    return seq_lim_value(r2, q2)


@theorem(theory="probability")
def prob_before_le(M: Set[Set[a]], P: Fn[Set[a], real], A: Fn[nat, Set[a]], n: nat):
    h, e = given(prob_space(M, P), all(A(n) in M for n in nat))
    show(P({w for w in a if any(m < n and w in A(m) for m in nat)}) <= psum(lambda n: P(A(n)), n))
    match n:
        case 0:
            z: psum(lambda n: P(A(n)), 0) == 0 = L.psum_def_1
            s: psum(lambda n: P({w for w in a if w in A(n) and ~any(m < n and w in A(m) for m in nat)}), 0) == P({w for w in a if any(m < 0 and w in A(m) for m in nat)}) = prob_new_sum(h, e)
            z2: psum(lambda n: P({w for w in a if w in A(n) and ~any(m < n and w in A(m) for m in nat)}), 0) == 0 = L.psum_def_1
            f: P({w for w in a if any(m < 0 and w in A(m) for m in nat)}) <= psum(lambda n: P(A(n)), 0) = linarith(z, s, z2)
        case Suc(k):
            sg = prob_space_sigma(h)
            ih: P({w for w in a if any(m < k and w in A(m) for m in nat)}) <= psum(lambda n: P(A(n)), k) = prob_before_le(M, P, A, k)
            z: psum(lambda n: P(A(n)), Suc(k)) == psum(lambda n: P(A(n)), k) + P(A(k)) = L.psum_def_2
            s: psum(lambda n: P({w for w in a if w in A(n) and ~any(m < n and w in A(m) for m in nat)}), Suc(k)) == P({w for w in a if any(m < Suc(k) and w in A(m) for m in nat)}) = prob_new_sum(h, e)
            s1: psum(lambda n: P({w for w in a if w in A(n) and ~any(m < n and w in A(m) for m in nat)}), k) == P({w for w in a if any(m < k and w in A(m) for m in nat)}) = prob_new_sum(h, e)
            z2: psum(lambda n: P({w for w in a if w in A(n) and ~any(m < n and w in A(m) for m in nat)}), Suc(k)) == psum(lambda n: P({w for w in a if w in A(n) and ~any(m < n and w in A(m) for m in nat)}), k) + P({w for w in a if w in A(k) and ~any(m < k and w in A(m) for m in nat)}) = L.psum_def_2
            en: {w for w in a if w in A(k) and ~any(m < k and w in A(m) for m in nat)} in M = event_new(sg, e)
            ek: A(k) in M = e
            for w in a:
                m0: (w in {w for w in a if w in A(k) and ~any(m < k and w in A(m) for m in nat)}) == (w in A(k) and ~any(m < k and w in A(m) for m in nat)) = L.member_collect
                j: implies(w in {w for w in a if w in A(k) and ~any(m < k and w in A(m) for m in nat)}, w in A(k)) = by(auto, m0)
            le: P({w for w in a if w in A(k) and ~any(m < k and w in A(m) for m in nat)}) <= P(A(k)) = prob_mono(h, en, ek, j)
            f: P({w for w in a if any(m < Suc(k) and w in A(m) for m in nat)}) <= psum(lambda n: P(A(n)), Suc(k)) = linarith(ih, z, s, s1, z2, le)


@theorem(theory="probability")
def prob_union_bound(M: Set[Set[a]], P: Fn[Set[a], real], A: Fn[nat, Set[a]], C: Set[a], b: real):
    h, e, c, l = given(prob_space(M, P), all(A(n) in M for n in nat),
                       all((w in C) == any(w in A(n) for n in nat) for w in a), all(psum(lambda n: P(A(n)), n) <= b for n in nat))
    show(P(C) <= b)
    r: seq_lim(lambda n: P({w for w in a if any(m < n and w in A(m) for m in nat)}), P(C)) = prob_unions_limit(h, e, c)
    for n in nat:
        k1: P({w for w in a if any(m < n and w in A(m) for m in nat)}) <= psum(lambda n: P(A(n)), n) = prob_before_le(h, e)
        k2: psum(lambda n: P(A(n)), n) <= b = l
        k: P({w for w in a if any(m < n and w in A(m) for m in nat)}) <= b = linarith(k1, k2)
    return seq_lim_le(r, seq_lim_const(c=b), k)


@theorem(theory="probability")
def psum_zero(u: Fn[nat, real], n: nat):
    z = given(all(u(k) == 0 for k in nat))
    show(psum(u, n) == 0)
    match n:
        case 0:
            return L.psum_def_1
        case Suc(k):
            s: psum(u, Suc(k)) == psum(u, k) + u(k) = L.psum_def_2
            ih: psum(u, k) == 0 = psum_zero(u, k)
            q: u(k) == 0 = z
            f: psum(u, Suc(k)) == 0 = linarith(s, ih, q)


@theorem(theory="probability")
def prob_null_union(M: Set[Set[a]], P: Fn[Set[a], real], A: Fn[nat, Set[a]], C: Set[a]):
    "Countably many events of probability 0 together have probability 0."
    h, e, z, c = given(prob_space(M, P), all(A(n) in M for n in nat), all(P(A(n)) == 0 for n in nat),
                       all((w in C) == any(w in A(n) for n in nat) for w in a))
    show(P(C) == 0)
    for n in nat:
        s: psum(lambda n: P(A(n)), n) == 0 = psum_zero(z)
        l: psum(lambda n: P(A(n)), n) <= 0 = linarith(s)
    up: P(C) <= 0 = prob_union_bound(h, e, c, l)
    r: seq_lim(lambda n: P({w for w in a if any(m < n and w in A(m) for m in nat)}), P(C)) = prob_unions_limit(h, e, c)
    sg = prob_space_sigma(h)
    for n in nat:
        ev: {w for w in a if any(m < n and w in A(m) for m in nat)} in M = event_before(sg, e)
        k: 0 <= P({w for w in a if any(m < n and w in A(m) for m in nat)}) = prob_nonneg(h, ev)
    down: 0 <= P(C) = seq_lim_le(seq_lim_const(c=real(0)), r, k)
    return linarith(up, down)


# Random variables.

@theorem(theory="probability")
def small_inverse(e: real):
    p = given(0 < e)
    show(any(all(implies(N <= n, real(1) / (real(n) + 1) < e) for n in nat) for N in nat))
    al: all(any(y < real(n) * e for n in nat) for y in real) = L.real_arch(p)
    ex: any(1 < real(n) * e for n in nat) = al
    N, big = choose(ex)
    for n in nat:
        if N <= n:
            le: N <= n
            lr: real(N) <= real(n) = L.real_of_nat_le(le)
            m0: e * real(N) <= e * real(n) = L.real_le_lmul(L.real_lt_imp_le(p), lr)
            m1: e * real(N) == real(N) * e = ring
            m2: e * real(n) == real(n) * e = ring
            m: real(N) * e <= real(n) * e = linarith(m0, m1, m2)
            z: 0 <= real(n) = L.real_pos
            d: 0 < real(n) + 1 = linarith(z)
            r: e * (real(n) + 1) == real(n) * e + e = ring
            t: 1 < e * (real(n) + 1) = linarith(r, m, big, p)
            f: real(1) / (real(n) + 1) < e = by(L.real_lt_ldiv_eq, d, t)
    return by(witness=N)


@theorem(theory="probability")
def small_inverse_pos(n: nat):
    show(0 < real(1) / (real(n) + 1))
    z: 0 <= real(n) = L.real_pos
    d: 0 < real(n) + 1 = linarith(z)
    o: 0 < real(1) = linarith
    return L.real_lt_div(o, d)


@theorem(theory="probability")
def rv_le(M: Set[Set[a]], X: Fn[a, real], c: real):
    h = given(random_var(M, X))
    show({w for w in a if X(w) <= c} in M)
    f = L.random_var_def(h)
    return f


@theorem(theory="probability")
def rv_gt(M: Set[Set[a]], X: Fn[a, real], c: real):
    s, h = given(sigma_algebra(M), random_var(M, X))
    show({w for w in a if c < X(w)} in M)
    e: {w for w in a if ~(X(w) <= c)} in M = event_not(s, rv_le(h, c=c))
    for w in a:
        i: ~(X(w) <= c) == (c < X(w)) = L.real_not_leq
    return event_same(e, i)


@theorem(theory="probability")
def rv_lt(M: Set[Set[a]], X: Fn[a, real], c: real):
    s, h = given(sigma_algebra(M), random_var(M, X))
    show({w for w in a if X(w) < c} in M)
    for n in nat:
        e: {w for w in a if X(w) <= c - real(1) / (real(n) + 1)} in M = rv_le(h)
    u: {w for w in a if any(X(w) <= c - real(1) / (real(n) + 1) for n in nat)} in M = event_ex(s, e)
    for w in a:
        if any(X(w) <= c - real(1) / (real(n) + 1) for n in nat):
            ex: any(X(w) <= c - real(1) / (real(n) + 1) for n in nat)
            n, l = choose(ex)
            p: 0 < real(1) / (real(n) + 1) = small_inverse_pos
            one: X(w) < c = linarith(l, p)
        if X(w) < c:
            lt: X(w) < c
            d: 0 < c - X(w) = linarith(lt)
            N, near = choose(small_inverse(d))
            r: N <= N = L.less_eq_refl
            q: real(1) / (real(N) + 1) < c - X(w) = near(N)
            t: X(w) <= c - real(1) / (real(N) + 1) = linarith(q)
            two: any(X(w) <= c - real(1) / (real(n) + 1) for n in nat) = by(t, witness=N)
        i: any(X(w) <= c - real(1) / (real(n) + 1) for n in nat) == (X(w) < c) = L.iffI
    return event_same(u, i)


@theorem(theory="probability")
def rv_ge(M: Set[Set[a]], X: Fn[a, real], c: real):
    s, h = given(sigma_algebra(M), random_var(M, X))
    show({w for w in a if c <= X(w)} in M)
    e: {w for w in a if ~(X(w) < c)} in M = event_not(s, rv_lt(s, h, c=c))
    for w in a:
        i: ~(X(w) < c) == (c <= X(w)) = L.real_not_lt
    return event_same(e, i)


@theorem(theory="probability")
def rv_const(M: Set[Set[a]], c: real):
    s = given(sigma_algebra(M))
    show(random_var(M, lambda w: c))
    for d in real:
        e: {w for w in a if c <= d} in M = event_const(s)
    return L.random_var_def


@theorem(theory="probability")
def rv_neg(M: Set[Set[a]], X: Fn[a, real]):
    s, h = given(sigma_algebra(M), random_var(M, X))
    show(random_var(M, lambda w: -X(w)))
    for d in real:
        e: {w for w in a if -d <= X(w)} in M = rv_ge(s, h)
        for w in a:
            i: (-d <= X(w)) == (-X(w) <= d) = arith
        f: {w for w in a if -X(w) <= d} in M = event_same(e, i)
    return L.random_var_def


@theorem(theory="probability")
def rv_scale(M: Set[Set[a]], X: Fn[a, real], c: real):
    s, h = given(sigma_algebra(M), random_var(M, X))
    show(random_var(M, lambda w: c * X(w)))
    for d in real:
        if 0 < c:
            p: 0 < c
            e: {w for w in a if X(w) <= d / c} in M = rv_le(h)
            for w in a:
                j: (X(w) <= d / c) == (X(w) * c <= d) = L.real_le_rdiv_eq(p)
                k: X(w) * c == c * X(w) = ring
                i: (X(w) <= d / c) == (X(w) * c <= d) == (c * X(w) <= d) = by(j, k)
            f: {w for w in a if c * X(w) <= d} in M = event_same(e, i)
        else:
            np: ~(0 < c)
            if c == 0:
                z: c == 0
                e: {w for w in a if 0 <= d} in M = event_const(s)
                for w in a:
                    k: c * X(w) == 0 = by(arith, z)
                    i0: (c * X(w) <= d) == (0 <= d) == (0 <= d) = by(k, L.eq_refl)
                    i: (0 <= d) == (c * X(w) <= d) = by(auto, i0)
                f: {w for w in a if c * X(w) <= d} in M = event_same(e, i)
            else:
                nz: ~(c == 0)
                p: 0 < -c = by(arith, np, nz)
                e: {w for w in a if -d / -c <= X(w)} in M = rv_ge(s, h)
                for w in a:
                    j: (-d / -c <= X(w)) == (-d <= X(w) * -c) = L.real_le_ldiv_eq(p)
                    k: X(w) * -c == -(c * X(w)) = ring
                    k2: (-d <= -(c * X(w))) == (c * X(w) <= d) = arith
                    i: (-d / -c <= X(w)) == (-d <= X(w) * -c) == (-d <= -(c * X(w))) == (c * X(w) <= d) = by(j, k, k2)
                f: {w for w in a if c * X(w) <= d} in M = event_same(e, i)
            f: {w for w in a if c * X(w) <= d} in M = auto
        g: {w for w in a if c * X(w) <= d} in M = auto
    return L.random_var_def


@theorem(theory="probability")
def rv_max(M: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real]):
    s, h, k = given(sigma_algebra(M), random_var(M, X), random_var(M, Y))
    show(random_var(M, lambda w: max(X(w), Y(w))))
    for d in real:
        e: {w for w in a if X(w) <= d and Y(w) <= d} in M = event_and(s, rv_le(h, c=d), rv_le(k, c=d))
        for w in a:
            j: (max(X(w), Y(w)) <= d) == (X(w) <= d and Y(w) <= d) = L.real_max_le
            i: (X(w) <= d and Y(w) <= d) == (max(X(w), Y(w)) <= d) = by(auto, j)
        f: {w for w in a if max(X(w), Y(w)) <= d} in M = event_same(e, i)
    return L.random_var_def


@theorem(theory="probability")
def rv_min(M: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real]):
    s, h, k = given(sigma_algebra(M), random_var(M, X), random_var(M, Y))
    show(random_var(M, lambda w: min(X(w), Y(w))))
    for d in real:
        e: {w for w in a if X(w) <= d or Y(w) <= d} in M = event_or(s, rv_le(h, c=d), rv_le(k, c=d))
        for w in a:
            j: (min(X(w), Y(w)) <= d) == (X(w) <= d or Y(w) <= d) = L.real_min_le
            i: (X(w) <= d or Y(w) <= d) == (min(X(w), Y(w)) <= d) = by(auto, j)
        f: {w for w in a if min(X(w), Y(w)) <= d} in M = event_same(e, i)
    return L.random_var_def


@theorem(theory="probability")
def rv_indicator(M: Set[Set[a]], A: Set[a]):
    s, h = given(sigma_algebra(M), A in M)
    show(random_var(M, lambda w: real(1) if w in A else 0))
    for d in real:
        na: {w for w in a if ~(w in A)} in M = event_not(s, event_member(h))
        c1: {w for w in a if 1 <= d} in M = event_const(s)
        c0: {w for w in a if 0 <= d} in M = event_const(s)
        e: {w for w in a if 1 <= d or (0 <= d and ~(w in A))} in M = event_or(s, c1, event_and(s, c0, na))
        for w in a:
            if w in A:
                x: w in A
                v: (real(1) if w in A else 0) == 1 = L.if_P1(x)
                q: (1 <= d) == (1 <= d or (0 <= d and ~(w in A))) = by(auto, x)
                i: (1 <= d or (0 <= d and ~(w in A))) == (1 <= d) == ((real(1) if w in A else 0) <= d) = by(q, v)
            else:
                x: ~(w in A)
                v: (real(1) if w in A else 0) == 0 = L.if_not_P1(x)
                if 1 <= d or (0 <= d and ~(w in A)):
                    if 1 <= d:
                        o: 1 <= d
                        r: 0 <= d = linarith(o)
                    elif 0 <= d and ~(w in A):
                        r: 0 <= d = auto
                if 0 <= d:
                    y: 0 <= d
                    r2: 1 <= d or (0 <= d and ~(w in A)) = by(auto, x, y)
                q: (1 <= d or (0 <= d and ~(w in A))) == (0 <= d) = L.iffI
                i: (1 <= d or (0 <= d and ~(w in A))) == (0 <= d) == ((real(1) if w in A else 0) <= d) = by(q, v)
            i0: (1 <= d or (0 <= d and ~(w in A))) == ((real(1) if w in A else 0) <= d) = auto
        f: {w for w in a if (real(1) if w in A else 0) <= d} in M = event_same(e, i0)
    return L.random_var_def


@theorem(theory="probability")
def fraction_between(x: real, y: real):
    "The numbers ``i / (n + 1) - j / (n + 1)`` are dense."
    h = given(x < y)
    show(any(any(any(x < real(i) / (real(n) + 1) - real(j) / (real(n) + 1)
                     and real(i) / (real(n) + 1) - real(j) / (real(n) + 1) < y for j in nat) for i in nat) for n in nat))
    d: 0 < y - x = linarith(h)
    n, near = choose(small_inverse(d))
    s: real(1) / (real(n) + 1) < y - x = near(n)
    q: 0 < real(1) / (real(n) + 1) = small_inverse_pos
    al: all(any(z < real(k) * (real(1) / (real(n) + 1)) for k in nat) for z in real) = L.real_arch(q)
    ex: any(-x < real(k) * (real(1) / (real(n) + 1)) for k in nat) = al
    j, hj = choose(ex)
    ex2: any(x + real(j) * (real(1) / (real(n) + 1)) < real(k) * (real(1) / (real(n) + 1)) for k in nat) = al
    i0, hi = choose(ex2)

    def far(k: nat):
        return x + real(j) * (real(1) / (real(n) + 1)) < real(k) * (real(1) / (real(n) + 1))

    f: any(x + real(j) * (real(1) / (real(n) + 1)) < real(k) * (real(1) / (real(n) + 1)) and ~any(m < k and x + real(j) * (real(1) / (real(n) + 1)) < real(m) * (real(1) / (real(n) + 1)) for m in nat) for k in nat) = first_index(hi, Q=far)
    i, hf = choose(f)
    lo = L.conjD1(hf)
    first = L.conjD2(hf)
    if i == 0:
        z: i == 0
        r0: real(i) == real(nat(0)) == 0 = by(z, L.real_zero_def)
        e0: real(i) * (real(1) / (real(n) + 1)) == 0 * (real(1) / (real(n) + 1)) == 0 = by(r0, ring)
        bad: False = linarith(lo, e0, hj)
    pos: ~(i == 0) = auto
    ps: i == Suc(i - 1) = auto
    ex3: any(i == Suc(m) for m in nat) = by(ps, witness=i - 1)
    k, hk = choose(ex3)
    lt: k < i = linarith(hk)
    if x + real(j) * (real(1) / (real(n) + 1)) < real(k) * (real(1) / (real(n) + 1)):
        y1: x + real(j) * (real(1) / (real(n) + 1)) < real(k) * (real(1) / (real(n) + 1))
        c: k < i and x + real(j) * (real(1) / (real(n) + 1)) < real(k) * (real(1) / (real(n) + 1)) = L.conjI(lt, y1)
        t: any(m < i and x + real(j) * (real(1) / (real(n) + 1)) < real(m) * (real(1) / (real(n) + 1)) for m in nat) = by(c, witness=k)
        bad: False = by(auto, t, first)
    no: ~(x + real(j) * (real(1) / (real(n) + 1)) < real(k) * (real(1) / (real(n) + 1))) = auto
    hk1: i == k + 1 = linarith(hk)
    ri: real(i) == real(k + 1) == real(k) + real(nat(1)) == real(k) + 1 = by(hk1, L.real_of_nat_add, L.real_one_def)
    ri2: real(i) * (real(1) / (real(n) + 1)) == (real(k) + 1) * (real(1) / (real(n) + 1)) == real(k) * (real(1) / (real(n) + 1)) + real(1) / (real(n) + 1) = by(ri, ring)
    d1: real(i) / (real(n) + 1) == real(i) * real_inverse(real(n) + 1) == real(i) * (1 * real_inverse(real(n) + 1)) == real(i) * (real(1) / (real(n) + 1)) = by(L.real_divide_def, ring, L.real_divide_def)
    d2: real(j) / (real(n) + 1) == real(j) * real_inverse(real(n) + 1) == real(j) * (1 * real_inverse(real(n) + 1)) == real(j) * (real(1) / (real(n) + 1)) = by(L.real_divide_def, ring, L.real_divide_def)
    g1: x < real(i) / (real(n) + 1) - real(j) / (real(n) + 1) = linarith(lo, d1, d2)
    g2: real(i) / (real(n) + 1) - real(j) / (real(n) + 1) < y = linarith(no, ri2, s, d1, d2)
    g = L.conjI(g1, g2)
    w1: any(x < real(i) / (real(n) + 1) - real(j) / (real(n) + 1) and real(i) / (real(n) + 1) - real(j) / (real(n) + 1) < y for j in nat) = by(g, witness=j)
    w2: any(any(x < real(i) / (real(n) + 1) - real(j) / (real(n) + 1) and real(i) / (real(n) + 1) - real(j) / (real(n) + 1) < y for j in nat) for i in nat) = by(w1, witness=i)
    return by(w2, witness=n)


@theorem(theory="probability")
def event_rv_lt(M: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real]):
    s, h, k = given(sigma_algebra(M), random_var(M, X), random_var(M, Y))
    show({w for w in a if X(w) < Y(w)} in M)

    def q(n: nat, i: nat, j: nat):
        return real(i) / (real(n) + 1) - real(j) / (real(n) + 1)

    for n in nat:
        for i in nat:
            for j in nat:
                e: {w for w in a if X(w) < q(n, i, j) and q(n, i, j) < Y(w)} in M = event_and(s, rv_lt(s, h, c=q(n, i, j)), rv_gt(s, k, c=q(n, i, j)))
            e1: {w for w in a if any(X(w) < q(n, i, j) and q(n, i, j) < Y(w) for j in nat)} in M = event_ex(s, e)
        e2: {w for w in a if any(any(X(w) < q(n, i, j) and q(n, i, j) < Y(w) for j in nat) for i in nat)} in M = event_ex(s, e1)
    e3: {w for w in a if any(any(any(X(w) < q(n, i, j) and q(n, i, j) < Y(w) for j in nat) for i in nat) for n in nat)} in M = event_ex(s, e2)
    for w in a:
        if any(any(any(X(w) < q(n, i, j) and q(n, i, j) < Y(w) for j in nat) for i in nat) for n in nat):
            x3: any(any(any(X(w) < q(n, i, j) and q(n, i, j) < Y(w) for j in nat) for i in nat) for n in nat)
            n, x2 = choose(x3)
            i, x1 = choose(x2)
            j, x0 = choose(x1)
            one: X(w) < Y(w) = linarith(L.conjD1(x0), L.conjD2(x0))
        if X(w) < Y(w):
            lt: X(w) < Y(w)
            two = fraction_between(lt)
        i: any(any(any(X(w) < q(n, i, j) and q(n, i, j) < Y(w) for j in nat) for i in nat) for n in nat) == (X(w) < Y(w)) = L.iffI
    return event_same(e3, i)


@theorem(theory="probability")
def event_rv_le(M: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real]):
    s, h, k = given(sigma_algebra(M), random_var(M, X), random_var(M, Y))
    show({w for w in a if X(w) <= Y(w)} in M)
    e: {w for w in a if ~(Y(w) < X(w))} in M = event_not(s, event_rv_lt(s, k, h))
    for w in a:
        i: ~(Y(w) < X(w)) == (X(w) <= Y(w)) = L.real_not_lt
    return event_same(e, i)


@theorem(theory="probability")
def rv_add_const(M: Set[Set[a]], X: Fn[a, real], c: real):
    s, h = given(sigma_algebra(M), random_var(M, X))
    show(random_var(M, lambda w: X(w) + c))
    for d in real:
        e: {w for w in a if X(w) <= d - c} in M = rv_le(h)
        for w in a:
            i: (X(w) <= d - c) == (X(w) + c <= d) = arith
        f: {w for w in a if X(w) + c <= d} in M = event_same(e, i)
    return L.random_var_def


@theorem(theory="probability")
def rv_add(M: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real]):
    s, h, k = given(sigma_algebra(M), random_var(M, X), random_var(M, Y))
    show(random_var(M, lambda w: X(w) + Y(w)))
    n: random_var(M, lambda w: -Y(w)) = rv_neg(s, k)
    for d in real:
        nd: random_var(M, lambda w: -Y(w) + d) = rv_add_const(s, n)
        e: {w for w in a if X(w) <= -Y(w) + d} in M = event_rv_le(s, h, nd)
        for w in a:
            i: (X(w) <= -Y(w) + d) == (X(w) + Y(w) <= d) = arith
        f: {w for w in a if X(w) + Y(w) <= d} in M = event_same(e, i)
    return L.random_var_def


@theorem(theory="probability")
def rv_same(M: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real]):
    h, e = given(random_var(M, X), all(X(w) == Y(w) for w in a))
    show(random_var(M, Y))
    f: X == Y = L.extension(e)
    return by(f, h)


@theorem(theory="probability")
def rv_limit(M: Set[Set[a]], X: Fn[nat, a, real], Y: Fn[a, real]):
    s, h, l = given(sigma_algebra(M), all(random_var(M, X(n)) for n in nat), all(seq_lim(lambda n: X(n, w), Y(w)) for w in a))
    show(random_var(M, Y))
    for d in real:
        for k in nat:
            for N in nat:
                for n in nat:
                    rn: random_var(M, X(n)) = h
                    e0: {w for w in a if X(n, w) <= d + real(1) / (real(k) + 1)} in M = rv_le(rn)
                    c0: {w for w in a if ~(N <= n)} in M = event_const(s)
                    e1: {w for w in a if ~(N <= n) or X(n, w) <= d + real(1) / (real(k) + 1)} in M = event_or(s, c0, e0)
                e2: {w for w in a if all(~(N <= n) or X(n, w) <= d + real(1) / (real(k) + 1) for n in nat)} in M = event_all(s, e1)
            e3: {w for w in a if any(all(~(N <= n) or X(n, w) <= d + real(1) / (real(k) + 1) for n in nat) for N in nat)} in M = event_ex(s, e2)
        e4: {w for w in a if all(any(all(~(N <= n) or X(n, w) <= d + real(1) / (real(k) + 1) for n in nat) for N in nat) for k in nat)} in M = event_all(s, e3)
        for w in a:
            lw: seq_lim(lambda n: X(n, w), Y(w)) = l
            if all(any(all(~(N <= n) or X(n, w) <= d + real(1) / (real(k) + 1) for n in nat) for N in nat) for k in nat):
                al: all(any(all(~(N <= n) or X(n, w) <= d + real(1) / (real(k) + 1) for n in nat) for N in nat) for k in nat)
                if d < Y(w):
                    lt: d < Y(w)
                    p: 0 < (Y(w) - d) / 2 = linarith(lt)
                    k, sm = choose(small_inverse(p))
                    sk: real(1) / (real(k) + 1) < (Y(w) - d) / 2 = sm(k)
                    ex: any(all(~(N <= n) or X(n, w) <= d + real(1) / (real(k) + 1) for n in nat) for N in nat) = al
                    N1, a1 = choose(ex)
                    N2, a2 = choose(seq_lim_near(lw, p))
                    o1: N1 <= N1 + N2 = linarith
                    o2: N2 <= N1 + N2 = linarith
                    b1: ~(N1 <= N1 + N2) or X(N1 + N2, w) <= d + real(1) / (real(k) + 1) = a1
                    b2: X(N1 + N2, w) <= d + real(1) / (real(k) + 1) = by(auto, b1, o1)
                    b3: abs(X(N1 + N2, w) - Y(w)) < (Y(w) - d) / 2 = a2
                    bad: False = linarith(b2, b3, sk)
                nl: ~(d < Y(w)) = auto
                one: Y(w) <= d = arith(nl)
            if Y(w) <= d:
                le: Y(w) <= d
                for k in nat:
                    p: 0 < real(1) / (real(k) + 1) = small_inverse_pos
                    N, near = choose(seq_lim_near(lw, p))
                    for n in nat:
                        if N <= n:
                            b: abs(X(n, w) - Y(w)) < real(1) / (real(k) + 1) = near
                            b0: X(n, w) <= d + real(1) / (real(k) + 1) = linarith(b, le)
                        b1: ~(N <= n) or X(n, w) <= d + real(1) / (real(k) + 1) = auto
                    two: any(all(~(N <= n) or X(n, w) <= d + real(1) / (real(k) + 1) for n in nat) for N in nat) = by(b1, witness=N)
            i: all(any(all(~(N <= n) or X(n, w) <= d + real(1) / (real(k) + 1) for n in nat) for N in nat) for k in nat) == (Y(w) <= d) = L.iffI
        f: {w for w in a if Y(w) <= d} in M = event_same(e4, i)
    return L.random_var_def


# Finite sums.

@theorem(theory="probability")
def psum_cong(u: Fn[nat, real], v: Fn[nat, real], n: nat):
    e = given(all(implies(i < n, u(i) == v(i)) for i in nat))
    show(psum(u, n) == psum(v, n))
    match n:
        case 0:
            z1: psum(u, 0) == 0 = L.psum_def_1
            z2: psum(v, 0) == 0 = L.psum_def_1
            f: psum(u, 0) == psum(v, 0) = linarith(z1, z2)
        case Suc(k):
            for i in nat:
                if i < k:
                    lt: i < k
                    l2: i < k + 1 = linarith(lt)
                    e1: u(i) == v(i) = by(e, l2)
            ih: psum(u, k) == psum(v, k) = psum_cong(u, v, k)
            s1: psum(u, Suc(k)) == psum(u, k) + u(k) = L.psum_def_2
            s2: psum(v, Suc(k)) == psum(v, k) + v(k) = L.psum_def_2
            l3: k < k + 1 = linarith
            q: u(k) == v(k) = by(e, l3)
            f: psum(u, Suc(k)) == psum(v, Suc(k)) = linarith(ih, s1, s2, q)


@theorem(theory="probability")
def psum_nonneg(u: Fn[nat, real], n: nat):
    e = given(all(0 <= u(i) for i in nat))
    show(0 <= psum(u, n))
    match n:
        case 0:
            z1: psum(u, 0) == 0 = L.psum_def_1
            f: 0 <= psum(u, 0) = linarith(z1)
        case Suc(k):
            ih: 0 <= psum(u, k) = psum_nonneg(u, k)
            s1: psum(u, Suc(k)) == psum(u, k) + u(k) = L.psum_def_2
            q: 0 <= u(k) = e
            f: 0 <= psum(u, Suc(k)) = linarith(ih, s1, q)


@theorem(theory="probability")
def psum_add(u: Fn[nat, real], v: Fn[nat, real], n: nat):
    show(psum(lambda i: u(i) + v(i), n) == psum(u, n) + psum(v, n))
    match n:
        case 0:
            z1: psum(u, 0) == 0 = L.psum_def_1
            z2: psum(v, 0) == 0 = L.psum_def_1
            z3: psum(lambda i: u(i) + v(i), 0) == 0 = L.psum_def_1
            f: psum(lambda i: u(i) + v(i), 0) == psum(u, 0) + psum(v, 0) = linarith(z1, z2, z3)
        case Suc(k):
            ih: psum(lambda i: u(i) + v(i), k) == psum(u, k) + psum(v, k) = psum_add(u, v, k)
            s1: psum(u, Suc(k)) == psum(u, k) + u(k) = L.psum_def_2
            s2: psum(v, Suc(k)) == psum(v, k) + v(k) = L.psum_def_2
            s3: psum(lambda i: u(i) + v(i), Suc(k)) == psum(lambda i: u(i) + v(i), k) + (u(k) + v(k)) = L.psum_def_2
            f: psum(lambda i: u(i) + v(i), Suc(k)) == psum(u, Suc(k)) + psum(v, Suc(k)) = linarith(ih, s1, s2, s3)


@theorem(theory="probability")
def psum_scale(u: Fn[nat, real], c: real, n: nat):
    show(psum(lambda i: c * u(i), n) == c * psum(u, n))
    match n:
        case 0:
            z1: psum(u, 0) == 0 = L.psum_def_1
            z3: psum(lambda i: c * u(i), 0) == 0 = L.psum_def_1
            q: c * psum(u, 0) == c * 0 == 0 = by(z1, ring)
            f: psum(lambda i: c * u(i), 0) == c * psum(u, 0) = linarith(q, z3)
        case Suc(k):
            ih: psum(lambda i: c * u(i), k) == c * psum(u, k) = psum_scale(u, c, k)
            s1: psum(u, Suc(k)) == psum(u, k) + u(k) = L.psum_def_2
            s3: psum(lambda i: c * u(i), Suc(k)) == psum(lambda i: c * u(i), k) + c * u(k) = L.psum_def_2
            q: c * psum(u, Suc(k)) == c * (psum(u, k) + u(k)) == c * psum(u, k) + c * u(k) = by(s1, ring)
            f: psum(lambda i: c * u(i), Suc(k)) == c * psum(u, Suc(k)) = linarith(ih, s3, q)


@theorem(theory="probability")
def psum_concat(u: Fn[nat, real], v: Fn[nat, real], m: nat, n: nat):
    show(psum(lambda i: u(i) if i < m else v(i - m), m + n) == psum(u, m) + psum(v, n))
    match n:
        case 0:
            z: psum(v, 0) == 0 = L.psum_def_1
            for i in nat:
                if i < m:
                    lt: i < m
                    e: (u(i) if i < m else v(i - m)) == u(i) = L.if_P1(lt)
            c: psum(lambda i: u(i) if i < m else v(i - m), m) == psum(u, m) = psum_cong(e)
            t: m + 0 == m = linarith
            q: psum(lambda i: u(i) if i < m else v(i - m), m + 0) == psum(lambda i: u(i) if i < m else v(i - m), m) == psum(u, m) = by(t, c)
            f: psum(lambda i: u(i) if i < m else v(i - m), m + 0) == psum(u, m) + psum(v, 0) = linarith(q, z)
        case Suc(k):
            ih: psum(lambda i: u(i) if i < m else v(i - m), m + k) == psum(u, m) + psum(v, k) = psum_concat(u, v, m, k)
            s1: psum(v, Suc(k)) == psum(v, k) + v(k) = L.psum_def_2
            s2: psum(lambda i: u(i) if i < m else v(i - m), Suc(m + k)) == psum(lambda i: u(i) if i < m else v(i - m), m + k) + (u(m + k) if m + k < m else v(m + k - m)) = L.psum_def_2
            if m + k < m:
                bad: False = linarith
            no: ~(m + k < m) = auto
            t: m + k - m == k = linarith
            q: (u(m + k) if m + k < m else v(m + k - m)) == v(m + k - m) == v(k) = by(L.if_not_P1(no), t)
            t2: m + Suc(k) == Suc(m + k) = linarith
            q2: psum(lambda i: u(i) if i < m else v(i - m), m + Suc(k)) == psum(lambda i: u(i) if i < m else v(i - m), Suc(m + k)) == psum(lambda i: u(i) if i < m else v(i - m), Suc(m + k)) = by(t2, L.eq_refl)
            f: psum(lambda i: u(i) if i < m else v(i - m), m + Suc(k)) == psum(u, m) + psum(v, Suc(k)) = linarith(ih, s1, s2, q, q2)


# Simple random variables.

@theorem(theory="probability")
def simple_nonneg(M: Set[Set[a]], P: Fn[Set[a], real], A: Fn[nat, Set[a]], c: Fn[nat, real], s: real, E: Set[a], n: nat):
    h, e, eE, pos = given(prob_space(M, P), all(A(i) in M for i in nat), E in M,
                          all(implies(w in E, 0 <= s + psum(lambda i: c(i) if w in A(i) else 0, n)) for w in a))
    show(0 <= s * P(E) + psum(lambda i: c(i) * P({w for w in a if w in A(i) and w in E}), n))
    match n:
        case 0:
            z: psum(lambda i: c(i) * P({w for w in a if w in A(i) and w in E}), 0) == 0 = L.psum_def_1
            pe: 0 <= P(E) = prob_nonneg(h, eE)
            if any(w in E for w in a):
                ex: any(w in E for w in a)
                w, we = choose(ex)
                z2: psum(lambda i: c(i) if w in A(i) else 0, 0) == 0 = L.psum_def_1
                q: 0 <= s + psum(lambda i: c(i) if w in A(i) else 0, 0) = by(pos, we)
                s0: 0 <= s = linarith(q, z2)
                m: 0 <= s * P(E) = L.real_le_mul(s0, pe)
            else:
                no: ~any(w in E for w in a)
                for w in a:
                    if w in E:
                        we: w in E
                        ex: any(w in E for w in a) = by(we, witness=w)
                        bad: False = auto
                    nw: ~(w in E) = auto
                p0: P(E) == 0 = prob_none(h, nw)
                m1: s * P(E) == s * 0 == 0 = by(p0, ring)
                m: 0 <= s * P(E) = linarith(m1)
            f: 0 <= s * P(E) + psum(lambda i: c(i) * P({w for w in a if w in A(i) and w in E}), 0) = linarith(m, z)
        case Suc(k):
            sk: Suc(k) == k + 1 = linarith
            sg = prob_space_sigma(h)
            ak: A(k) in M = e
            mE = event_member(eE)
            mA = event_member(ak)
            e1: {w for w in a if w in E and w in A(k)} in M = event_and(sg, mE, mA)
            nA: {w for w in a if ~(w in A(k))} in M = event_not(sg, mA)
            e2: {w for w in a if w in E and ~(w in A(k))} in M = event_and(sg, mE, nA)
            for w in a:
                r0: psum(lambda i: c(i) if w in A(i) else 0, Suc(k)) == psum(lambda i: c(i) if w in A(i) else 0, k) + (c(k) if w in A(k) else 0) = L.psum_def_2
                i1: (w in {w for w in a if w in E and w in A(k)}) == (w in E and w in A(k)) = L.member_collect
                i2: (w in {w for w in a if w in E and ~(w in A(k))}) == (w in E and ~(w in A(k))) = L.member_collect
                if w in {w for w in a if w in E and w in A(k)}:
                    x: w in {w for w in a if w in E and w in A(k)}
                    we: w in E = by(auto, i1, x)
                    wa: w in A(k) = by(auto, i1, x)
                    q0: 0 <= s + psum(lambda i: c(i) if w in A(i) else 0, k + 1) = by(pos, we)
                    q: 0 <= s + psum(lambda i: c(i) if w in A(i) else 0, Suc(k)) = by(sk, q0)
                    v: (c(k) if w in A(k) else 0) == c(k) = L.if_P1(wa)
                    g1: 0 <= s + c(k) + psum(lambda i: c(i) if w in A(i) else 0, k) = linarith(q, r0, v)
                if w in {w for w in a if w in E and ~(w in A(k))}:
                    x: w in {w for w in a if w in E and ~(w in A(k))}
                    we: w in E = by(auto, i2, x)
                    wa: ~(w in A(k)) = by(auto, i2, x)
                    q0: 0 <= s + psum(lambda i: c(i) if w in A(i) else 0, k + 1) = by(pos, we)
                    q: 0 <= s + psum(lambda i: c(i) if w in A(i) else 0, Suc(k)) = by(sk, q0)
                    v: (c(k) if w in A(k) else 0) == 0 = L.if_not_P1(wa)
                    g2: 0 <= s + psum(lambda i: c(i) if w in A(i) else 0, k) = linarith(q, r0, v)
            ih1: 0 <= (s + c(k)) * P({w for w in a if w in E and w in A(k)}) + psum(lambda i: c(i) * P({w for w in a if w in A(i) and w in {w for w in a if w in E and w in A(k)}}), k) = simple_nonneg(M, P, A, c, s + c(k), {w for w in a if w in E and w in A(k)}, k)
            ih2: 0 <= s * P({w for w in a if w in E and ~(w in A(k))}) + psum(lambda i: c(i) * P({w for w in a if w in A(i) and w in {w for w in a if w in E and ~(w in A(k))}}), k) = simple_nonneg(M, P, A, c, s, {w for w in a if w in E and ~(w in A(k))}, k)
            t: P(E) == P({w for w in a if w in E and w in A(k)}) + P({w for w in a if w in E and ~(w in A(k))}) = prob_split(h, eE, ak)
            for i in nat:
                if i < k:
                    ai: A(i) in M = e
                    ae: {w for w in a if w in A(i) and w in E} in M = event_and(sg, event_member(ai), mE)
                    sp: P({w for w in a if w in A(i) and w in E}) == P({w for w in a if w in {w for w in a if w in A(i) and w in E} and w in A(k)}) + P({w for w in a if w in {w for w in a if w in A(i) and w in E} and ~(w in A(k))}) = prob_split(h, ae, ak)
                    for w in a:
                        j0: (w in {w for w in a if w in A(i) and w in E}) == (w in A(i) and w in E) = L.member_collect
                        j1: (w in {w for w in a if w in {w for w in a if w in A(i) and w in E} and w in A(k)}) == (w in {w for w in a if w in A(i) and w in E} and w in A(k)) = L.member_collect
                        j2: (w in {w for w in a if w in {w for w in a if w in A(i) and w in E} and ~(w in A(k))}) == (w in {w for w in a if w in A(i) and w in E} and ~(w in A(k))) = L.member_collect
                        j3: (w in {w for w in a if w in E and w in A(k)}) == (w in E and w in A(k)) = L.member_collect
                        j4: (w in {w for w in a if w in E and ~(w in A(k))}) == (w in E and ~(w in A(k))) = L.member_collect
                        j5: (w in {w for w in a if w in A(i) and w in {w for w in a if w in E and w in A(k)}}) == (w in A(i) and w in {w for w in a if w in E and w in A(k)}) = L.member_collect
                        j6: (w in {w for w in a if w in A(i) and w in {w for w in a if w in E and ~(w in A(k))}}) == (w in A(i) and w in {w for w in a if w in E and ~(w in A(k))}) = L.member_collect
                        k1: (w in {w for w in a if w in {w for w in a if w in A(i) and w in E} and w in A(k)}) == (w in {w for w in a if w in A(i) and w in {w for w in a if w in E and w in A(k)}}) = by(auto, j0, j1, j3, j5)
                        k2: (w in {w for w in a if w in {w for w in a if w in A(i) and w in E} and ~(w in A(k))}) == (w in {w for w in a if w in A(i) and w in {w for w in a if w in E and ~(w in A(k))}}) = by(auto, j0, j2, j4, j6)
                    p1: P({w for w in a if w in {w for w in a if w in A(i) and w in E} and w in A(k)}) == P({w for w in a if w in A(i) and w in {w for w in a if w in E and w in A(k)}}) = prob_same(k1)
                    p2: P({w for w in a if w in {w for w in a if w in A(i) and w in E} and ~(w in A(k))}) == P({w for w in a if w in A(i) and w in {w for w in a if w in E and ~(w in A(k))}}) = prob_same(k2)
                    sp2: P({w for w in a if w in A(i) and w in E}) == P({w for w in a if w in A(i) and w in {w for w in a if w in E and w in A(k)}}) + P({w for w in a if w in A(i) and w in {w for w in a if w in E and ~(w in A(k))}}) = linarith(sp, p1, p2)
                    m: c(i) * P({w for w in a if w in A(i) and w in E}) == c(i) * (P({w for w in a if w in A(i) and w in {w for w in a if w in E and w in A(k)}}) + P({w for w in a if w in A(i) and w in {w for w in a if w in E and ~(w in A(k))}})) == c(i) * P({w for w in a if w in A(i) and w in {w for w in a if w in E and w in A(k)}}) + c(i) * P({w for w in a if w in A(i) and w in {w for w in a if w in E and ~(w in A(k))}}) = by(sp2, ring)
            c1: psum(lambda i: c(i) * P({w for w in a if w in A(i) and w in E}), k) == psum(lambda i: c(i) * P({w for w in a if w in A(i) and w in {w for w in a if w in E and w in A(k)}}) + c(i) * P({w for w in a if w in A(i) and w in {w for w in a if w in E and ~(w in A(k))}}), k) = psum_cong(m)
            c2: psum(lambda i: c(i) * P({w for w in a if w in A(i) and w in {w for w in a if w in E and w in A(k)}}) + c(i) * P({w for w in a if w in A(i) and w in {w for w in a if w in E and ~(w in A(k))}}), k) == psum(lambda i: c(i) * P({w for w in a if w in A(i) and w in {w for w in a if w in E and w in A(k)}}), k) + psum(lambda i: c(i) * P({w for w in a if w in A(i) and w in {w for w in a if w in E and ~(w in A(k))}}), k) = psum_add
            r: psum(lambda i: c(i) * P({w for w in a if w in A(i) and w in E}), Suc(k)) == psum(lambda i: c(i) * P({w for w in a if w in A(i) and w in E}), k) + c(k) * P({w for w in a if w in A(k) and w in E}) = L.psum_def_2
            for w in a:
                o1: (w in {w for w in a if w in A(k) and w in E}) == (w in A(k) and w in E) = L.member_collect
                o2: (w in {w for w in a if w in E and w in A(k)}) == (w in E and w in A(k)) = L.member_collect
                o: (w in {w for w in a if w in A(k) and w in E}) == (w in {w for w in a if w in E and w in A(k)}) = by(auto, o1, o2)
            pk: P({w for w in a if w in A(k) and w in E}) == P({w for w in a if w in E and w in A(k)}) = prob_same(o)
            x1: s * P(E) == s * (P({w for w in a if w in E and w in A(k)}) + P({w for w in a if w in E and ~(w in A(k))})) == s * P({w for w in a if w in E and w in A(k)}) + s * P({w for w in a if w in E and ~(w in A(k))}) = by(t, ring)
            x2: c(k) * P({w for w in a if w in A(k) and w in E}) == c(k) * P({w for w in a if w in E and w in A(k)}) == c(k) * P({w for w in a if w in E and w in A(k)}) = by(pk, L.eq_refl)
            x3: (s + c(k)) * P({w for w in a if w in E and w in A(k)}) == s * P({w for w in a if w in E and w in A(k)}) + c(k) * P({w for w in a if w in E and w in A(k)}) = ring
            f: 0 <= s * P(E) + psum(lambda i: c(i) * P({w for w in a if w in A(i) and w in E}), Suc(k)) = linarith(ih1, ih2, c1, c2, r, x1, x2, x3)


@theorem(theory="probability")
def simple_varI(M: Set[Set[a]], P: Fn[Set[a], real], Z: Fn[a, real], s: real, n: nat, c: Fn[nat, real], A: Fn[nat, Set[a]]):
    h1, h2, h3, h4 = given(all(0 <= c(i) for i in nat), all(A(i) in M for i in nat),
                           all(Z(w) == psum(lambda i: c(i) if w in A(i) else 0, n) for w in a), s == psum(lambda i: c(i) * P(A(i)), n))
    show(simple_var(M, P, Z, s))
    c1 = L.conjI(h3, h4)
    c2 = L.conjI(h2, c1)
    c3: all(0 <= c(i) for i in nat) and (all(A(i) in M for i in nat) and (all(Z(w) == psum(lambda i: c(i) if w in A(i) else 0, n) for w in a) and s == psum(lambda i: c(i) * P(A(i)), n))) = L.conjI(h1, c2)
    w1: any(all(0 <= c(i) for i in nat) and (all(A(i) in M for i in nat) and (all(Z(w) == psum(lambda i: c(i) if w in A(i) else 0, n) for w in a) and s == psum(lambda i: c(i) * P(A(i)), n))) for A in event_sequences) = by(c3, witness=A)
    w2: any(any(all(0 <= c(i) for i in nat) and (all(A(i) in M for i in nat) and (all(Z(w) == psum(lambda i: c(i) if w in A(i) else 0, n) for w in a) and s == psum(lambda i: c(i) * P(A(i)), n))) for A in event_sequences) for c in coefficients) = by(w1, witness=c)
    w3: any(any(any(all(0 <= c(i) for i in nat) and (all(A(i) in M for i in nat) and (all(Z(w) == psum(lambda i: c(i) if w in A(i) else 0, n) for w in a) and s == psum(lambda i: c(i) * P(A(i)), n))) for A in event_sequences) for c in coefficients) for n in nat) = by(w2, witness=n)
    return by(L.simple_var_def, w3)


@theorem(theory="probability")
def simple_pos(M: Set[Set[a]], P: Fn[Set[a], real], Z: Fn[a, real], s: real):
    h, z, p = given(prob_space(M, P), simple_var(M, P, Z, s), all(0 <= Z(w) for w in a))
    show(0 <= s)
    x0 = L.simple_var_def(z)
    n, x1 = choose(x0)
    c, x2 = choose(x1)
    A, x3 = choose(x2)
    c0 = L.conjD1(x3)
    y1 = L.conjD2(x3)
    ea = L.conjD1(y1)
    y2 = L.conjD2(y1)
    val = L.conjD1(y2)
    sv = L.conjD2(y2)
    for i in nat:
        t1: 0 <= c(i) = c0
        t2: 0 <= P(A(i)) = prob_nonneg(h, ea)
        t: 0 <= c(i) * P(A(i)) = L.real_le_mul(t1, t2)
    q: 0 <= psum(lambda i: c(i) * P(A(i)), n) = psum_nonneg(t)
    return linarith(q, sv)


@theorem(theory="probability")
def simple_le(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Y: Fn[a, real], s: real, t: real, d: real):
    "A pointwise bound between simple variables, up to a constant, holds for their values."
    h, x, y, le = given(prob_space(M, P), simple_var(M, P, X, s), simple_var(M, P, Y, t), all(X(w) <= Y(w) + d for w in a))
    show(s <= t + d)
    x0 = L.simple_var_def(x)
    n, x1 = choose(x0)
    c, x2 = choose(x1)
    A, x3 = choose(x2)
    x4 = L.conjD2(x3)
    ea = L.conjD1(x4)
    x5 = L.conjD2(x4)
    xv = L.conjD1(x5)
    xs = L.conjD2(x5)
    y0 = L.simple_var_def(y)
    m, y1 = choose(y0)
    b, y2 = choose(y1)
    B, y3 = choose(y2)
    y4 = L.conjD2(y3)
    eb = L.conjD1(y4)
    y5 = L.conjD2(y4)
    yv = L.conjD1(y5)
    ys = L.conjD2(y5)

    def G(i: nat):
        return A(i) if i < n else B(i - n)

    def g(i: nat):
        return -1 * c(i) if i < n else b(i - n)

    for i in nat:
        if i < n:
            q: i < n
            e1: G(i) == A(i) = L.if_P1(q)
            e2: A(i) in M = ea
            e3: G(i) in M = by(e1, e2)
        else:
            q: ~(i < n)
            e1: G(i) == B(i - n) = L.if_not_P1(q)
            e2: B(i - n) in M = eb
            e3: G(i) in M = by(e1, e2)
        eg: G(i) in M = auto
    sg = prob_space_sigma(h)
    all_in: {w for w in a if True} in M = event_const(sg)
    for w in a:
        for i in nat:
            if i < n:
                q: i < n
                e1: G(i) == A(i) = L.if_P1(q)
                e2: g(i) == -1 * c(i) = L.if_P1(q)
                e3: (-1 * (c(i) if w in A(i) else 0) if i < n else (b(i - n) if w in B(i - n) else 0)) == -1 * (c(i) if w in A(i) else 0) = L.if_P1(q)
                e4: (g(i) if w in G(i) else 0) == (-1 * c(i) if w in A(i) else 0) == (-1 * c(i) if w in A(i) else 0) = by((e1, e2), L.eq_refl)
                if w in A(i):
                    wa: w in A(i)
                    e5: (-1 * c(i) if w in A(i) else 0) == -1 * c(i) = L.if_P1(wa)
                    e6: (c(i) if w in A(i) else 0) == c(i) = L.if_P1(wa)
                    e7: (g(i) if w in G(i) else 0) == (-1 * (c(i) if w in A(i) else 0) if i < n else (b(i - n) if w in B(i - n) else 0)) = linarith(e3, e4, e5, e6)
                else:
                    wa: ~(w in A(i))
                    e5: (-1 * c(i) if w in A(i) else 0) == 0 = L.if_not_P1(wa)
                    e6: (c(i) if w in A(i) else 0) == 0 = L.if_not_P1(wa)
                    e7: (g(i) if w in G(i) else 0) == (-1 * (c(i) if w in A(i) else 0) if i < n else (b(i - n) if w in B(i - n) else 0)) = linarith(e3, e4, e5, e6)
                e8: (g(i) if w in G(i) else 0) == (-1 * (c(i) if w in A(i) else 0) if i < n else (b(i - n) if w in B(i - n) else 0)) = auto
            else:
                q: ~(i < n)
                e1: G(i) == B(i - n) = L.if_not_P1(q)
                e2: g(i) == b(i - n) = L.if_not_P1(q)
                e3: (-1 * (c(i) if w in A(i) else 0) if i < n else (b(i - n) if w in B(i - n) else 0)) == (b(i - n) if w in B(i - n) else 0) = L.if_not_P1(q)
                e4: (g(i) if w in G(i) else 0) == (b(i - n) if w in B(i - n) else 0) == (b(i - n) if w in B(i - n) else 0) = by((e1, e2), L.eq_refl)
                e8: (g(i) if w in G(i) else 0) == (-1 * (c(i) if w in A(i) else 0) if i < n else (b(i - n) if w in B(i - n) else 0)) = linarith(e3, e4)
            e9: (g(i) if w in G(i) else 0) == (-1 * (c(i) if w in A(i) else 0) if i < n else (b(i - n) if w in B(i - n) else 0)) = auto
        s1: psum(lambda i: g(i) if w in G(i) else 0, n + m) == psum(lambda i: -1 * (c(i) if w in A(i) else 0) if i < n else (b(i - n) if w in B(i - n) else 0), n + m) = psum_cong(e9)
        s2: psum(lambda i: -1 * (c(i) if w in A(i) else 0) if i < n else (b(i - n) if w in B(i - n) else 0), n + m) == psum(lambda i: -1 * (c(i) if w in A(i) else 0), n) + psum(lambda i: b(i) if w in B(i) else 0, m) = psum_concat(u=lambda i: -1 * (c(i) if w in A(i) else 0), v=lambda i: b(i) if w in B(i) else 0)
        s3: psum(lambda i: -1 * (c(i) if w in A(i) else 0), n) == -1 * psum(lambda i: c(i) if w in A(i) else 0, n) = psum_scale
        s4: X(w) <= Y(w) + d = le
        s5: X(w) == psum(lambda i: c(i) if w in A(i) else 0, n) = xv
        s6: Y(w) == psum(lambda i: b(i) if w in B(i) else 0, m) = yv
        s7: 0 <= d + psum(lambda i: g(i) if w in G(i) else 0, n + m) = linarith(s1, s2, s3, s4, s5, s6)
        i3: (w in {w for w in a if True}) == True = L.member_collect
        i4: w in {w for w in a if True} = by(auto, i3)
    r: 0 <= d * P({w for w in a if True}) + psum(lambda i: g(i) * P({w for w in a if w in G(i) and w in {w for w in a if True}}), n + m) = simple_nonneg(h, eg, all_in, s7)
    one: P({w for w in a if True}) == 1 = prob_all(h, i4)
    for i in nat:
        for w in a:
            o1: (w in {w for w in a if w in G(i) and w in {w for w in a if True}}) == (w in G(i) and w in {w for w in a if True}) = L.member_collect
            o2: w in {w for w in a if True} = i4
            o: (w in {w for w in a if w in G(i) and w in {w for w in a if True}}) == (w in G(i)) = by(auto, o1, o2)
        o3: P({w for w in a if w in G(i) and w in {w for w in a if True}}) == P(G(i)) = prob_same(o)
        if i < n:
            q: i < n
            e1: G(i) == A(i) = L.if_P1(q)
            e2: g(i) == -1 * c(i) = L.if_P1(q)
            e3: (-1 * (c(i) * P(A(i))) if i < n else b(i - n) * P(B(i - n))) == -1 * (c(i) * P(A(i))) = L.if_P1(q)
            e4: g(i) * P({w for w in a if w in G(i) and w in {w for w in a if True}}) == g(i) * P(G(i)) == -1 * c(i) * P(A(i)) == -1 * (c(i) * P(A(i))) = by(o3, (e1, e2), ring)
            e5: g(i) * P({w for w in a if w in G(i) and w in {w for w in a if True}}) == (-1 * (c(i) * P(A(i))) if i < n else b(i - n) * P(B(i - n))) = linarith(e3, e4)
        else:
            q: ~(i < n)
            e1: G(i) == B(i - n) = L.if_not_P1(q)
            e2: g(i) == b(i - n) = L.if_not_P1(q)
            e3: (-1 * (c(i) * P(A(i))) if i < n else b(i - n) * P(B(i - n))) == b(i - n) * P(B(i - n)) = L.if_not_P1(q)
            e4: g(i) * P({w for w in a if w in G(i) and w in {w for w in a if True}}) == g(i) * P(G(i)) == b(i - n) * P(B(i - n)) = by(o3, (e1, e2))
            e5: g(i) * P({w for w in a if w in G(i) and w in {w for w in a if True}}) == (-1 * (c(i) * P(A(i))) if i < n else b(i - n) * P(B(i - n))) = linarith(e3, e4)
        e6: g(i) * P({w for w in a if w in G(i) and w in {w for w in a if True}}) == (-1 * (c(i) * P(A(i))) if i < n else b(i - n) * P(B(i - n))) = auto
    t1: psum(lambda i: g(i) * P({w for w in a if w in G(i) and w in {w for w in a if True}}), n + m) == psum(lambda i: -1 * (c(i) * P(A(i))) if i < n else b(i - n) * P(B(i - n)), n + m) = psum_cong(e6)
    t2: psum(lambda i: -1 * (c(i) * P(A(i))) if i < n else b(i - n) * P(B(i - n)), n + m) == psum(lambda i: -1 * (c(i) * P(A(i))), n) + psum(lambda i: b(i) * P(B(i)), m) = psum_concat(u=lambda i: -1 * (c(i) * P(A(i))), v=lambda i: b(i) * P(B(i)))
    t3: psum(lambda i: -1 * (c(i) * P(A(i))), n) == -1 * psum(lambda i: c(i) * P(A(i)), n) = psum_scale
    t4: d * P({w for w in a if True}) == d * 1 == d = by(one, ring)
    return linarith(r, t1, t2, t3, t4, xs, ys)


@theorem(theory="probability")
def simple_same(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Y: Fn[a, real], s: real, t: real):
    h, e, f = given(simple_var(M, P, X, s), all(X(w) == Y(w) for w in a), s == t)
    show(simple_var(M, P, Y, t))
    g: X == Y = L.extension(e)
    return by(g, f, h)


@theorem(theory="probability")
def simple_indicator(M: Set[Set[a]], P: Fn[Set[a], real], A: Set[a], c: real):
    e, p = given(A in M, 0 <= c)
    show(simple_var(M, P, lambda w: c if w in A else 0, c * P(A)))
    for w in a:
        z: psum(lambda i: c if w in A else 0, 0) == 0 = L.psum_def_1
        s: psum(lambda i: c if w in A else 0, Suc(0)) == psum(lambda i: c if w in A else 0, 0) + (c if w in A else 0) = L.psum_def_2
        v: (c if w in A else 0) == psum(lambda i: c if w in A else 0, Suc(0)) = linarith(z, s)
    z1: psum(lambda i: c * P(A), 0) == 0 = L.psum_def_1
    s1: psum(lambda i: c * P(A), Suc(0)) == psum(lambda i: c * P(A), 0) + c * P(A) = L.psum_def_2
    v1: c * P(A) == psum(lambda i: c * P(A), Suc(0)) = linarith(z1, s1)
    for i in nat:
        p1: 0 <= c = p
        e1: A in M = e

    def coeff(i: nat):
        return c

    def event(i: nat):
        return A

    return simple_varI(p1, e1, v, v1, c=coeff, A=event, n=Suc(0))


@theorem(theory="probability")
def simple_const(M: Set[Set[a]], P: Fn[Set[a], real], c: real):
    h, p = given(prob_space(M, P), 0 <= c)
    show(simple_var(M, P, lambda w: c, c))
    e: {w for w in a if True} in M = event_const(prob_space_sigma(h))
    s: simple_var(M, P, lambda w: c if w in {w for w in a if True} else 0, c * P({w for w in a if True})) = simple_indicator(e, p)
    for w in a:
        i: (w in {w for w in a if True}) == True = L.member_collect
        i1: w in {w for w in a if True} = by(auto, i)
        v: (c if w in {w for w in a if True} else 0) == c = L.if_P1(i1)
    one: P({w for w in a if True}) == 1 = prob_all(h, i1)
    q: c * P({w for w in a if True}) == c * 1 == c = by(one, ring)
    return simple_same(s, v, q)


@theorem(theory="probability")
def simple_scale(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], s: real, d: real):
    x, p = given(simple_var(M, P, X, s), 0 <= d)
    show(simple_var(M, P, lambda w: d * X(w), d * s))
    x0 = L.simple_var_def(x)
    n, x1 = choose(x0)
    c, x2 = choose(x1)
    A, x3 = choose(x2)
    c0 = L.conjD1(x3)
    x4 = L.conjD2(x3)
    ea = L.conjD1(x4)
    x5 = L.conjD2(x4)
    xv = L.conjD1(x5)
    xs = L.conjD2(x5)
    for i in nat:
        c1: 0 <= c(i) = c0
        c2: 0 <= d * c(i) = L.real_le_mul(p, c1)
    for w in a:
        for i in nat:
            if w in A(i):
                q: w in A(i)
                e1: (c(i) if w in A(i) else 0) == c(i) = L.if_P1(q)
                e2: (d * c(i) if w in A(i) else 0) == d * c(i) = L.if_P1(q)
                e3: d * (c(i) if w in A(i) else 0) == d * c(i) == (d * c(i) if w in A(i) else 0) = by(e1, e2)
            else:
                q: ~(w in A(i))
                e1: (c(i) if w in A(i) else 0) == 0 = L.if_not_P1(q)
                e2: (d * c(i) if w in A(i) else 0) == 0 = L.if_not_P1(q)
                e3: d * (c(i) if w in A(i) else 0) == d * 0 == 0 == (d * c(i) if w in A(i) else 0) = by(e1, ring, e2)
            e4: d * (c(i) if w in A(i) else 0) == (d * c(i) if w in A(i) else 0) = auto
        s1: psum(lambda i: d * (c(i) if w in A(i) else 0), n) == psum(lambda i: d * c(i) if w in A(i) else 0, n) = psum_cong(e4)
        s2: psum(lambda i: d * (c(i) if w in A(i) else 0), n) == d * psum(lambda i: c(i) if w in A(i) else 0, n) = psum_scale
        s3: X(w) == psum(lambda i: c(i) if w in A(i) else 0, n) = xv
        s4: d * X(w) == d * psum(lambda i: c(i) if w in A(i) else 0, n) == psum(lambda i: d * (c(i) if w in A(i) else 0), n) == psum(lambda i: d * c(i) if w in A(i) else 0, n) = by(s3, s2, s1)
    for i in nat:
        r: d * (c(i) * P(A(i))) == d * c(i) * P(A(i)) = ring
    t1: psum(lambda i: d * (c(i) * P(A(i))), n) == psum(lambda i: d * c(i) * P(A(i)), n) = psum_cong(r)
    t2: psum(lambda i: d * (c(i) * P(A(i))), n) == d * psum(lambda i: c(i) * P(A(i)), n) = psum_scale
    t3: d * s == d * psum(lambda i: c(i) * P(A(i)), n) == psum(lambda i: d * (c(i) * P(A(i))), n) == psum(lambda i: d * c(i) * P(A(i)), n) = by(xs, t2, t1)
    return simple_varI(c2, ea, s4, t3, c=lambda i: d * c(i), A=A, n=n)


@theorem(theory="probability")
def simple_add(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Y: Fn[a, real], s: real, t: real):
    x, y = given(simple_var(M, P, X, s), simple_var(M, P, Y, t))
    show(simple_var(M, P, lambda w: X(w) + Y(w), s + t))
    x0 = L.simple_var_def(x)
    n, x1 = choose(x0)
    c, x2 = choose(x1)
    A, x3 = choose(x2)
    c0 = L.conjD1(x3)
    x4 = L.conjD2(x3)
    ea = L.conjD1(x4)
    x5 = L.conjD2(x4)
    xv = L.conjD1(x5)
    xs = L.conjD2(x5)
    y0 = L.simple_var_def(y)
    m, y1 = choose(y0)
    b, y2 = choose(y1)
    B, y3 = choose(y2)
    b0 = L.conjD1(y3)
    y4 = L.conjD2(y3)
    eb = L.conjD1(y4)
    y5 = L.conjD2(y4)
    yv = L.conjD1(y5)
    ys = L.conjD2(y5)

    def G(i: nat):
        return A(i) if i < n else B(i - n)

    def g(i: nat):
        return c(i) if i < n else b(i - n)

    for i in nat:
        if i < n:
            q: i < n
            e1: G(i) == A(i) = L.if_P1(q)
            e2: A(i) in M = ea
            e3: G(i) in M = by(e1, e2)
        else:
            q: ~(i < n)
            e1: G(i) == B(i - n) = L.if_not_P1(q)
            e2: B(i - n) in M = eb
            e3: G(i) in M = by(e1, e2)
        eg: G(i) in M = auto
    for i in nat:
        if i < n:
            q: i < n
            e1: g(i) == c(i) = L.if_P1(q)
            e2: 0 <= c(i) = c0
            e3: 0 <= g(i) = linarith(e1, e2)
        else:
            q: ~(i < n)
            e1: g(i) == b(i - n) = L.if_not_P1(q)
            e2: 0 <= b(i - n) = b0
            e3: 0 <= g(i) = linarith(e1, e2)
        g0: 0 <= g(i) = auto
    for w in a:
        for i in nat:
            if i < n:
                q: i < n
                e1: G(i) == A(i) = L.if_P1(q)
                e2: g(i) == c(i) = L.if_P1(q)
                e3: ((c(i) if w in A(i) else 0) if i < n else (b(i - n) if w in B(i - n) else 0)) == (c(i) if w in A(i) else 0) = L.if_P1(q)
                e4: (g(i) if w in G(i) else 0) == (c(i) if w in A(i) else 0) == (c(i) if w in A(i) else 0) = by((e1, e2), L.eq_refl)
                e8: (g(i) if w in G(i) else 0) == ((c(i) if w in A(i) else 0) if i < n else (b(i - n) if w in B(i - n) else 0)) = linarith(e3, e4)
            else:
                q: ~(i < n)
                e1: G(i) == B(i - n) = L.if_not_P1(q)
                e2: g(i) == b(i - n) = L.if_not_P1(q)
                e3: ((c(i) if w in A(i) else 0) if i < n else (b(i - n) if w in B(i - n) else 0)) == (b(i - n) if w in B(i - n) else 0) = L.if_not_P1(q)
                e4: (g(i) if w in G(i) else 0) == (b(i - n) if w in B(i - n) else 0) == (b(i - n) if w in B(i - n) else 0) = by((e1, e2), L.eq_refl)
                e8: (g(i) if w in G(i) else 0) == ((c(i) if w in A(i) else 0) if i < n else (b(i - n) if w in B(i - n) else 0)) = linarith(e3, e4)
            e9: (g(i) if w in G(i) else 0) == ((c(i) if w in A(i) else 0) if i < n else (b(i - n) if w in B(i - n) else 0)) = auto
        s1: psum(lambda i: g(i) if w in G(i) else 0, n + m) == psum(lambda i: (c(i) if w in A(i) else 0) if i < n else (b(i - n) if w in B(i - n) else 0), n + m) = psum_cong
        s2: psum(lambda i: (c(i) if w in A(i) else 0) if i < n else (b(i - n) if w in B(i - n) else 0), n + m) == psum(lambda i: c(i) if w in A(i) else 0, n) + psum(lambda i: b(i) if w in B(i) else 0, m) = psum_concat(u=lambda i: c(i) if w in A(i) else 0, v=lambda i: b(i) if w in B(i) else 0)
        s5: X(w) == psum(lambda i: c(i) if w in A(i) else 0, n) = xv
        s6: Y(w) == psum(lambda i: b(i) if w in B(i) else 0, m) = yv
        s7: X(w) + Y(w) == psum(lambda i: g(i) if w in G(i) else 0, n + m) = linarith(s1, s2, s5, s6)
    for i in nat:
        if i < n:
            q: i < n
            e1: G(i) == A(i) = L.if_P1(q)
            e2: g(i) == c(i) = L.if_P1(q)
            e3: (c(i) * P(A(i)) if i < n else b(i - n) * P(B(i - n))) == c(i) * P(A(i)) = L.if_P1(q)
            e4: g(i) * P(G(i)) == c(i) * P(A(i)) == c(i) * P(A(i)) = by((e1, e2), L.eq_refl)
            e5: g(i) * P(G(i)) == (c(i) * P(A(i)) if i < n else b(i - n) * P(B(i - n))) = linarith(e3, e4)
        else:
            q: ~(i < n)
            e1: G(i) == B(i - n) = L.if_not_P1(q)
            e2: g(i) == b(i - n) = L.if_not_P1(q)
            e3: (c(i) * P(A(i)) if i < n else b(i - n) * P(B(i - n))) == b(i - n) * P(B(i - n)) = L.if_not_P1(q)
            e4: g(i) * P(G(i)) == b(i - n) * P(B(i - n)) == b(i - n) * P(B(i - n)) = by((e1, e2), L.eq_refl)
            e5: g(i) * P(G(i)) == (c(i) * P(A(i)) if i < n else b(i - n) * P(B(i - n))) = linarith(e3, e4)
        e6: g(i) * P(G(i)) == (c(i) * P(A(i)) if i < n else b(i - n) * P(B(i - n))) = auto
    t1: psum(lambda i: g(i) * P(G(i)), n + m) == psum(lambda i: c(i) * P(A(i)) if i < n else b(i - n) * P(B(i - n)), n + m) = psum_cong
    t2: psum(lambda i: c(i) * P(A(i)) if i < n else b(i - n) * P(B(i - n)), n + m) == psum(lambda i: c(i) * P(A(i)), n) + psum(lambda i: b(i) * P(B(i)), m) = psum_concat(u=lambda i: c(i) * P(A(i)), v=lambda i: b(i) * P(B(i)))
    t4: s + t == psum(lambda i: g(i) * P(G(i)), n + m) = linarith(t1, t2, xs, ys)
    return simple_varI(g0, eg, s7, t4, c=lambda i: g(i), A=lambda i: G(i), n=n + m)


@theorem(theory="probability")
def rv_case(M: Set[Set[a]], A: Set[a], c: real):
    s, h = given(sigma_algebra(M), A in M)
    show(random_var(M, lambda w: c if w in A else 0))
    i: random_var(M, lambda w: real(1) if w in A else 0) = rv_indicator(s, h)
    j: random_var(M, lambda w: c * (real(1) if w in A else 0)) = rv_scale(s, i)
    for w in a:
        if w in A:
            q: w in A
            e1: (real(1) if w in A else 0) == 1 = L.if_P1(q)
            e2: (c if w in A else 0) == c = L.if_P1(q)
            e3: c * (real(1) if w in A else 0) == c * 1 == c == (c if w in A else 0) = by(e1, ring, e2)
        else:
            q: ~(w in A)
            e1: (real(1) if w in A else 0) == 0 = L.if_not_P1(q)
            e2: (c if w in A else 0) == 0 = L.if_not_P1(q)
            e3: c * (real(1) if w in A else 0) == c * 0 == 0 == (c if w in A else 0) = by(e1, ring, e2)
        e4: c * (real(1) if w in A else 0) == (c if w in A else 0) = auto
    return rv_same(j, e4)


@theorem(theory="probability")
def rv_psum(M: Set[Set[a]], X: Fn[nat, a, real], n: nat):
    s, h = given(sigma_algebra(M), all(random_var(M, X(i)) for i in nat))
    show(random_var(M, lambda w: psum(lambda i: X(i, w), n)))
    match n:
        case 0:
            z: random_var(M, lambda w: real(0)) = rv_const(s)
            for w in a:
                e0: psum(lambda i: X(i, w), 0) == 0 = L.psum_def_1
                e: real(0) == psum(lambda i: X(i, w), 0) = linarith(e0)
            f: random_var(M, lambda w: psum(lambda i: X(i, w), 0)) = rv_same(z, e)
        case Suc(k):
            ih: random_var(M, lambda w: psum(lambda i: X(i, w), k)) = rv_psum(M, X, k)
            x: random_var(M, X(k)) = h
            t: random_var(M, lambda w: psum(lambda i: X(i, w), k) + X(k, w)) = rv_add(s, ih, x)
            for w in a:
                e0: psum(lambda i: X(i, w), Suc(k)) == psum(lambda i: X(i, w), k) + X(k, w) = L.psum_def_2
                e: psum(lambda i: X(i, w), k) + X(k, w) == psum(lambda i: X(i, w), Suc(k)) = linarith(e0)
            f: random_var(M, lambda w: psum(lambda i: X(i, w), Suc(k))) = rv_same(t, e)


@theorem(theory="probability")
def simple_rv(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], s: real):
    h, x = given(prob_space(M, P), simple_var(M, P, X, s))
    show(random_var(M, X))
    x0 = L.simple_var_def(x)
    n, x1 = choose(x0)
    c, x2 = choose(x1)
    A, x3 = choose(x2)
    x4 = L.conjD2(x3)
    ea = L.conjD1(x4)
    xv = L.conjD1(L.conjD2(x4))
    sg = prob_space_sigma(h)

    def term(i: nat, w: a):
        return c(i) if w in A(i) else 0

    for i in nat:
        ai: A(i) in M = ea
        r: random_var(M, lambda w: c(i) if w in A(i) else 0) = rv_case(sg, ai)
    t: random_var(M, lambda w: psum(lambda i: c(i) if w in A(i) else 0, n)) = rv_psum(sg, r, X=term)
    for w in a:
        e0: X(w) == psum(lambda i: c(i) if w in A(i) else 0, n) = xv
        e: psum(lambda i: c(i) if w in A(i) else 0, n) == X(w) = by(auto, e0)
    return rv_same(t, e)


@theorem(theory="probability")
def psum_mono(u: Fn[nat, real], v: Fn[nat, real], n: nat):
    e = given(all(u(i) <= v(i) for i in nat))
    show(psum(u, n) <= psum(v, n))
    match n:
        case 0:
            z1: psum(u, 0) == 0 = L.psum_def_1
            z2: psum(v, 0) == 0 = L.psum_def_1
            f: psum(u, 0) <= psum(v, 0) = linarith(z1, z2)
        case Suc(k):
            ih: psum(u, k) <= psum(v, k) = psum_mono(u, v, k)
            s1: psum(u, Suc(k)) == psum(u, k) + u(k) = L.psum_def_2
            s2: psum(v, Suc(k)) == psum(v, k) + v(k) = L.psum_def_2
            q: u(k) <= v(k) = e
            f: psum(u, Suc(k)) <= psum(v, Suc(k)) = linarith(ih, s1, s2, q)


@theorem(theory="probability")
def simple_bounds(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], s: real):
    x = given(simple_var(M, P, X, s))
    show(any(all(0 <= X(w) and X(w) <= K for w in a) for K in real))
    x0 = L.simple_var_def(x)
    n, x1 = choose(x0)
    c, x2 = choose(x1)
    A, x3 = choose(x2)
    c0 = L.conjD1(x3)
    xv = L.conjD1(L.conjD2(L.conjD2(x3)))
    for w in a:
        for i in nat:
            p: 0 <= c(i) = c0
            if w in A(i):
                q: w in A(i)
                e1: (c(i) if w in A(i) else 0) == c(i) = L.if_P1(q)
                l1: 0 <= (c(i) if w in A(i) else 0) = linarith(e1, p)
                l2: (c(i) if w in A(i) else 0) <= c(i) = linarith(e1)
                l3 = L.conjI(l1, l2)
            else:
                q: ~(w in A(i))
                e1: (c(i) if w in A(i) else 0) == 0 = L.if_not_P1(q)
                l1: 0 <= (c(i) if w in A(i) else 0) = linarith(e1)
                l2: (c(i) if w in A(i) else 0) <= c(i) = linarith(e1, p)
                l3 = L.conjI(l1, l2)
            l4: 0 <= (c(i) if w in A(i) else 0) and (c(i) if w in A(i) else 0) <= c(i) = auto
            m1: 0 <= (c(i) if w in A(i) else 0) = L.conjD1(l4)
            m2: (c(i) if w in A(i) else 0) <= c(i) = L.conjD2(l4)
        q1: 0 <= psum(lambda i: c(i) if w in A(i) else 0, n) = psum_nonneg(m1)
        q2: psum(lambda i: c(i) if w in A(i) else 0, n) <= psum(c, n) = psum_mono(m2)
        q3: X(w) == psum(lambda i: c(i) if w in A(i) else 0, n) = xv
        q4: 0 <= X(w) = linarith(q1, q3)
        q5: X(w) <= psum(c, n) = linarith(q2, q3)
        q6 = L.conjI(q4, q5)
    return by(q6, witness=psum(c, n))


# The expectation of a nonnegative variable is approached by simple variables below it.

@theorem(theory="probability")
def lower_sum_simple(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Z: Fn[a, real], s: real):
    z, le = given(simple_var(M, P, Z, s), all(Z(w) <= X(w) for w in a))
    show(lower_sum(M, P, X, s))
    x0 = L.simple_var_def(z)
    n, x1 = choose(x0)
    c, x2 = choose(x1)
    A, x3 = choose(x2)
    c0 = L.conjD1(x3)
    x4 = L.conjD2(x3)
    ea = L.conjD1(x4)
    x5 = L.conjD2(x4)
    xv = L.conjD1(x5)
    xs = L.conjD2(x5)
    for w in a:
        e: Z(w) == psum(lambda i: c(i) if w in A(i) else 0, n) = xv
        l: Z(w) <= X(w) = le
        r: psum(lambda i: c(i) if w in A(i) else 0, n) <= X(w) = linarith(e, l)
    c1 = L.conjI(r, xs)
    c2 = L.conjI(ea, c1)
    c3: all(0 <= c(i) for i in nat) and (all(A(i) in M for i in nat) and (all(psum(lambda i: c(i) if w in A(i) else 0, n) <= X(w) for w in a) and s == psum(lambda i: c(i) * P(A(i)), n))) = L.conjI(c0, c2)
    w1: any(all(0 <= c(i) for i in nat) and (all(A(i) in M for i in nat) and (all(psum(lambda i: c(i) if w in A(i) else 0, n) <= X(w) for w in a) and s == psum(lambda i: c(i) * P(A(i)), n))) for A in event_sequences) = by(c3, witness=A)
    w2: any(any(all(0 <= c(i) for i in nat) and (all(A(i) in M for i in nat) and (all(psum(lambda i: c(i) if w in A(i) else 0, n) <= X(w) for w in a) and s == psum(lambda i: c(i) * P(A(i)), n))) for A in event_sequences) for c in coefficients) = by(w1, witness=c)
    w3: any(any(any(all(0 <= c(i) for i in nat) and (all(A(i) in M for i in nat) and (all(psum(lambda i: c(i) if w in A(i) else 0, n) <= X(w) for w in a) and s == psum(lambda i: c(i) * P(A(i)), n))) for A in event_sequences) for c in coefficients) for n in nat) = by(w2, witness=n)
    return by(L.lower_sum_def, w3)


@theorem(theory="probability")
def simple_lower_sum(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], s: real):
    l = given(lower_sum(M, P, X, s))
    show(any(simple_var(M, P, Z, s) and all(Z(w) <= X(w) for w in a) for Z in variables))
    x0 = L.lower_sum_def(l)
    n, x1 = choose(x0)
    c, x2 = choose(x1)
    A, x3 = choose(x2)
    c0 = L.conjD1(x3)
    x4 = L.conjD2(x3)
    ea = L.conjD1(x4)
    x5 = L.conjD2(x4)
    xv = L.conjD1(x5)
    xs = L.conjD2(x5)
    for w in a:
        r: psum(lambda i: c(i) if w in A(i) else 0, n) == psum(lambda i: c(i) if w in A(i) else 0, n) = L.eq_refl
    z: simple_var(M, P, lambda w: psum(lambda i: c(i) if w in A(i) else 0, n), s) = simple_varI(c0, ea, r, xs)
    b: simple_var(M, P, lambda w: psum(lambda i: c(i) if w in A(i) else 0, n), s) and all(psum(lambda i: c(i) if w in A(i) else 0, n) <= X(w) for w in a) = L.conjI(z, xv)
    return by(b, witness=lambda w: psum(lambda i: c(i) if w in A(i) else 0, n))


@theorem(theory="probability")
def expect_pos_ge(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Z: Fn[a, real], m: real, s: real):
    h, z, le = given(expect_pos(M, P, X, m), simple_var(M, P, Z, s), all(Z(w) <= X(w) for w in a))
    show(s <= m)
    up = L.conjD1(L.expect_pos_def(h))
    l: lower_sum(M, P, X, s) = lower_sum_simple(z, le)
    return by(up, l)


@theorem(theory="probability")
def expect_pos_least(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], m: real, b: real):
    h, u = given(expect_pos(M, P, X, m), all(all(implies(simple_var(M, P, Z, s) and all(Z(w) <= X(w) for w in a), s <= b) for s in real) for Z in variables))
    show(m <= b)
    least = L.conjD2(L.expect_pos_def(h))
    for s in real:
        if lower_sum(M, P, X, s):
            l: lower_sum(M, P, X, s)
            Z, q = choose(simple_lower_sum(l))
            r: s <= b = by(u, q)
    return by(least, r)


@theorem(theory="probability")
def expect_pos_exists(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], b: real):
    h, p, u = given(prob_space(M, P), all(0 <= X(w) for w in a), all(all(implies(simple_var(M, P, Z, s) and all(Z(w) <= X(w) for w in a), s <= b) for s in real) for Z in variables))
    show(any(expect_pos(M, P, X, m) for m in real))
    z: 0 <= real(0) = linarith
    zero: simple_var(M, P, lambda w: real(0), 0) = simple_const(h, z)
    l0: lower_sum(M, P, X, 0) = lower_sum_simple(zero, p)
    for s in real:
        i: (s in {s for s in real if lower_sum(M, P, X, s)}) == lower_sum(M, P, X, s) = L.member_collect
        if lower_sum(M, P, X, s):
            l: lower_sum(M, P, X, s)
            Z, q = choose(simple_lower_sum(l))
            r: s <= b = by(u, q)
        if s in {s for s in real if lower_sum(M, P, X, s)}:
            x: s in {s for s in real if lower_sum(M, P, X, s)}
            l: lower_sum(M, P, X, s) = by(auto, i, x)
            r2: s <= b = r
    bd: any(all(implies(s in {s for s in real if lower_sum(M, P, X, s)}, s <= b) for s in real) for b in real) = by(r2, witness=b)
    m0: real(0) in {s for s in real if lower_sum(M, P, X, s)} = by(auto, i(0), l0)
    if {s for s in real if lower_sum(M, P, X, s)} == Set[real]():
        e: {s for s in real if lower_sum(M, P, X, s)} == Set[real]()
        m1: real(0) in Set[real]() = by(e, m0)
        m2: ~(real(0) in Set[real]()) = L.member_empty
        bad: False = auto
    ne: ~({s for s in real if lower_sum(M, P, X, s)} == Set[real]()) = auto
    t = L.sup(ne, bd)
    t1 = L.conjD1(t)
    t2 = L.conjD2(t)
    for s in real:
        if lower_sum(M, P, X, s):
            l: lower_sum(M, P, X, s)
            x: s in {s for s in real if lower_sum(M, P, X, s)} = by(auto, i(s), l)
            up: s <= sup({s for s in real if lower_sum(M, P, X, s)}) = by(t1, x)
    for d in real:
        if all(implies(lower_sum(M, P, X, s), s <= d) for s in real):
            hd: all(implies(lower_sum(M, P, X, s), s <= d) for s in real)
            for s in real:
                if s in {s for s in real if lower_sum(M, P, X, s)}:
                    x: s in {s for s in real if lower_sum(M, P, X, s)}
                    l: lower_sum(M, P, X, s) = by(auto, i(s), x)
                    y: s <= d = by(hd, l)
            least: sup({s for s in real if lower_sum(M, P, X, s)}) <= d = by(t2, y)
    c = L.conjI(up, least)
    f: expect_pos(M, P, X, sup({s for s in real if lower_sum(M, P, X, s)})) = by(L.expect_pos_def, c)
    return by(f, witness=sup({s for s in real if lower_sum(M, P, X, s)}))


@theorem(theory="probability")
def expect_pos_simple(M: Set[Set[a]], P: Fn[Set[a], real], Z: Fn[a, real], s: real):
    h, z = given(prob_space(M, P), simple_var(M, P, Z, s))
    show(expect_pos(M, P, Z, s))
    for t in real:
        if lower_sum(M, P, Z, t):
            l: lower_sum(M, P, Z, t)
            Y, q = choose(simple_lower_sum(l))
            y = L.conjD1(q)
            le = L.conjD2(q)
            for w in a:
                l0: Y(w) <= Z(w) = le
                l1: Y(w) <= Z(w) + real(0) = linarith(l0)
            r0: t <= s + real(0) = simple_le(h, y, z, l1)
            up: t <= s = linarith(r0)
    for w in a:
        rf: Z(w) <= Z(w) = L.real_le_refl
    own: lower_sum(M, P, Z, s) = lower_sum_simple(z, rf)
    for d in real:
        if all(implies(lower_sum(M, P, Z, t), t <= d) for t in real):
            hd: all(implies(lower_sum(M, P, Z, t), t <= d) for t in real)
            least: s <= d = by(hd, own)
    c = L.conjI(up, least)
    return by(L.expect_pos_def, c)


@theorem(theory="probability")
def expect_pos_nonneg(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], m: real):
    h, e, p = given(prob_space(M, P), expect_pos(M, P, X, m), all(0 <= X(w) for w in a))
    show(0 <= m)
    z: 0 <= real(0) = linarith
    zero: simple_var(M, P, lambda w: real(0), 0) = simple_const(h, z)
    return expect_pos_ge(e, zero, p)


@theorem(theory="probability")
def expect_pos_mono(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Y: Fn[a, real], p: real, q: real):
    h, k, le = given(expect_pos(M, P, X, p), expect_pos(M, P, Y, q), all(X(w) <= Y(w) for w in a))
    show(p <= q)
    for Z in variables:
        for s in real:
            if simple_var(M, P, Z, s) and all(Z(w) <= X(w) for w in a):
                c: simple_var(M, P, Z, s) and all(Z(w) <= X(w) for w in a)
                z = L.conjD1(c)
                b = L.conjD2(c)
                for w in a:
                    l1: Z(w) <= X(w) = b
                    l2: X(w) <= Y(w) = le
                    l3: Z(w) <= Y(w) = linarith(l1, l2)
                r: s <= q = expect_pos_ge(k, z, l3)
    return expect_pos_least(h, r)


@theorem(theory="probability")
def expect_pos_below(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Y: Fn[a, real], q: real):
    h, k, p, le = given(prob_space(M, P), expect_pos(M, P, Y, q), all(0 <= X(w) for w in a), all(X(w) <= Y(w) for w in a))
    show(any(expect_pos(M, P, X, m) for m in real))
    for Z in variables:
        for s in real:
            if simple_var(M, P, Z, s) and all(Z(w) <= X(w) for w in a):
                c: simple_var(M, P, Z, s) and all(Z(w) <= X(w) for w in a)
                z = L.conjD1(c)
                b = L.conjD2(c)
                for w in a:
                    l1: Z(w) <= X(w) = b
                    l2: X(w) <= Y(w) = le
                    l3: Z(w) <= Y(w) = linarith(l1, l2)
                r: s <= q = expect_pos_ge(k, z, l3)
    return expect_pos_exists(h, p, r)


@theorem(theory="probability")
def expect_pos_same(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Y: Fn[a, real], p: real, q: real):
    h, e, f = given(expect_pos(M, P, X, p), all(X(w) == Y(w) for w in a), p == q)
    show(expect_pos(M, P, Y, q))
    g: X == Y = L.extension(e)
    return by(g, f, h)


@theorem(theory="probability")
def layers(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], d: real, N: nat):
    "A bounded variable is within ``d`` of a simple variable below it."
    h, x, p, dp = given(prob_space(M, P), random_var(M, X), all(0 <= X(w) for w in a), 0 < d)
    show(any(any(simple_var(M, P, Z, s) and all((real(N) * d <= X(w) and Z(w) == real(N) * d) or (X(w) < real(N) * d and (Z(w) <= X(w) and X(w) <= Z(w) + d)) for w in a) for s in real) for Z in variables))
    match N:
        case 0:
            z: 0 <= real(0) = linarith
            zero: simple_var(M, P, lambda w: real(0), 0) = simple_const(h, z)
            for w in a:
                x0: 0 <= X(w) = p
                e0: real(nat(0)) * d == 0 * d == 0 = by(L.real_zero_def, ring)
                e1: real(nat(0)) * d <= X(w) = linarith(x0, e0)
                e2: real(0) == real(nat(0)) * d = linarith(e0)
                c: (real(nat(0)) * d <= X(w) and real(0) == real(nat(0)) * d) or (X(w) < real(nat(0)) * d and (real(0) <= X(w) and X(w) <= real(0) + d)) = by(auto, e1, e2)
            b: simple_var(M, P, lambda w: real(0), 0) and all((real(nat(0)) * d <= X(w) and real(0) == real(nat(0)) * d) or (X(w) < real(nat(0)) * d and (real(0) <= X(w) and X(w) <= real(0) + d)) for w in a) = L.conjI(zero, c)
            w1: any(simple_var(M, P, lambda w: real(0), s) and all((real(nat(0)) * d <= X(w) and real(0) == real(nat(0)) * d) or (X(w) < real(nat(0)) * d and (real(0) <= X(w) and X(w) <= real(0) + d)) for w in a) for s in real) = by(b, witness=real(0))
            w2: any(any(simple_var(M, P, Z, s) and all((real(nat(0)) * d <= X(w) and Z(w) == real(nat(0)) * d) or (X(w) < real(nat(0)) * d and (Z(w) <= X(w) and X(w) <= Z(w) + d)) for w in a) for s in real) for Z in variables) = by(w1, witness=lambda w: real(0))
        case Suc(k):
            ih: any(any(simple_var(M, P, Z, s) and all((real(k) * d <= X(w) and Z(w) == real(k) * d) or (X(w) < real(k) * d and (Z(w) <= X(w) and X(w) <= Z(w) + d)) for w in a) for s in real) for Z in variables) = layers(M, P, X, d, k)
            Z, i1 = choose(ih)
            s, i2 = choose(i1)
            z = L.conjD1(i2)
            zc = L.conjD2(i2)
            sg = prob_space_sigma(h)
            ev: {w for w in a if real(k + 1) * d <= X(w)} in M = rv_ge(sg, x)
            d0: 0 <= d = linarith(dp)
            t: simple_var(M, P, lambda w: d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0, d * P({w for w in a if real(k + 1) * d <= X(w)})) = simple_indicator(ev, d0)
            u: simple_var(M, P, lambda w: Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0), s + d * P({w for w in a if real(k + 1) * d <= X(w)})) = simple_add(z, t)
            rk: real(k + 1) * d == (real(k) + real(nat(1))) * d == (real(k) + 1) * d == real(k) * d + d = by(L.real_of_nat_add, L.real_one_def, ring)
            for w in a:
                m: (w in {w for w in a if real(k + 1) * d <= X(w)}) == (real(k + 1) * d <= X(w)) = L.member_collect
                old: (real(k) * d <= X(w) and Z(w) == real(k) * d) or (X(w) < real(k) * d and (Z(w) <= X(w) and X(w) <= Z(w) + d)) = zc
                if real(k + 1) * d <= X(w):
                    g: real(k + 1) * d <= X(w)
                    mg: w in {w for w in a if real(k + 1) * d <= X(w)} = by(auto, m, g)
                    v: (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) == d = L.if_P1(mg)
                    n1: ~(X(w) < real(k) * d) = by(arith, g, rk, dp)
                    o1: Z(w) == real(k) * d = by(auto, old, n1)
                    o2: Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) == real(k + 1) * d = linarith(o1, v, rk)
                    c: (real(k + 1) * d <= X(w) and Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) == real(k + 1) * d) or (X(w) < real(k + 1) * d and (Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) <= X(w) and X(w) <= Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) + d)) = by(auto, g, o2)
                else:
                    g: ~(real(k + 1) * d <= X(w))
                    mg: ~(w in {w for w in a if real(k + 1) * d <= X(w)}) = by(auto, m, g)
                    v: (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) == 0 = L.if_not_P1(mg)
                    g1: X(w) < real(k + 1) * d = arith(g)
                    if real(k) * d <= X(w) and Z(w) == real(k) * d:
                        y: real(k) * d <= X(w) and Z(w) == real(k) * d
                        y1: Z(w) == real(k) * d = L.conjD2(y)
                        y2: real(k) * d <= X(w) = L.conjD1(y)
                        r1: Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) <= X(w) = linarith(y1, y2, v)
                        r2: X(w) <= Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) + d = linarith(y1, g1, v, rk)
                        r3 = L.conjI(r1, r2)
                    elif X(w) < real(k) * d and (Z(w) <= X(w) and X(w) <= Z(w) + d):
                        y: X(w) < real(k) * d and (Z(w) <= X(w) and X(w) <= Z(w) + d)
                        y1: Z(w) <= X(w) = L.conjD1(L.conjD2(y))
                        y2: X(w) <= Z(w) + d = L.conjD2(L.conjD2(y))
                        r1: Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) <= X(w) = linarith(y1, v)
                        r2: X(w) <= Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) + d = linarith(y2, v)
                        r3 = L.conjI(r1, r2)
                    r4: Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) <= X(w) and X(w) <= Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) + d = auto
                    c: (real(k + 1) * d <= X(w) and Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) == real(k + 1) * d) or (X(w) < real(k + 1) * d and (Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) <= X(w) and X(w) <= Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) + d)) = by(auto, g1, r4)
                cc: (real(k + 1) * d <= X(w) and Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) == real(k + 1) * d) or (X(w) < real(k + 1) * d and (Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) <= X(w) and X(w) <= Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) + d)) = auto
            b = L.conjI(u, cc)
            w1: any(simple_var(M, P, lambda w: Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0), s) and all((real(k + 1) * d <= X(w) and Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) == real(k + 1) * d) or (X(w) < real(k + 1) * d and (Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) <= X(w) and X(w) <= Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0) + d)) for w in a) for s in real) = by(b, witness=s + d * P({w for w in a if real(k + 1) * d <= X(w)}))
            w2: any(any(simple_var(M, P, Z, s) and all((real(k + 1) * d <= X(w) and Z(w) == real(k + 1) * d) or (X(w) < real(k + 1) * d and (Z(w) <= X(w) and X(w) <= Z(w) + d)) for w in a) for s in real) for Z in variables) = by(w1, witness=lambda w: Z(w) + (d if w in {w for w in a if real(k + 1) * d <= X(w)} else 0))


@theorem(theory="probability")
def layer_le(T: real, x: real, z: real, d: real):
    h = given((T <= x and z == T) or (x < T and (z <= x and x <= z + d)))
    show(z <= x)
    if T <= x and z == T:
        c: T <= x and z == T
        return linarith(L.conjD1(c), L.conjD2(c))
    elif x < T and (z <= x and x <= z + d):
        c: x < T and (z <= x and x <= z + d)
        return L.conjD1(L.conjD2(c))


@theorem(theory="probability")
def layer_sum(T: real, x: real, y: real, x1: real, y1: real, d: real, v: real, K: real):
    h, k, xp, yp, le, vK, big, dp, Tp = given((T <= x and x1 == T) or (x < T and (x1 <= x and x <= x1 + d)), (T <= y and y1 == T) or (y < T and (y1 <= y and y <= y1 + d)),
                                  0 <= x, 0 <= y, v <= x + y, v <= K, K < T, 0 < d, 0 <= T)
    show(v <= x1 + y1 + 2 * d)
    if T <= x and x1 == T:
        c: T <= x and x1 == T
        c1 = L.conjD2(c)
        if T <= y and y1 == T:
            e: T <= y and y1 == T
            e1 = L.conjD2(e)
            r1: v <= x1 + y1 + 2 * d = linarith(big, vK, c1, e1, dp, Tp)
        elif y < T and (y1 <= y and y <= y1 + d):
            e: y < T and (y1 <= y and y <= y1 + d)
            r1: v <= x1 + y1 + 2 * d = linarith(big, vK, c1, L.conjD2(L.conjD2(e)), yp, dp)
        r2: v <= x1 + y1 + 2 * d = auto
    elif x < T and (x1 <= x and x <= x1 + d):
        c: x < T and (x1 <= x and x <= x1 + d)
        c1 = L.conjD2(L.conjD2(c))
        if T <= y and y1 == T:
            e: T <= y and y1 == T
            r1: v <= x1 + y1 + 2 * d = linarith(big, vK, c1, L.conjD2(e), xp, dp)
        elif y < T and (y1 <= y and y <= y1 + d):
            e: y < T and (y1 <= y and y <= y1 + d)
            r1: v <= x1 + y1 + 2 * d = linarith(c1, L.conjD2(L.conjD2(e)), le)
        r2: v <= x1 + y1 + 2 * d = auto


@theorem(theory="probability")
def expect_pos_add(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Y: Fn[a, real], p: real, q: real):
    h, x, y, px, py, ex, ey = given(prob_space(M, P), random_var(M, X), random_var(M, Y), all(0 <= X(w) for w in a), all(0 <= Y(w) for w in a),
                                    expect_pos(M, P, X, p), expect_pos(M, P, Y, q))
    show(expect_pos(M, P, lambda w: X(w) + Y(w), p + q))
    for Z in variables:
        for s in real:
            if simple_var(M, P, Z, s) and all(Z(w) <= X(w) + Y(w) for w in a):
                hz: simple_var(M, P, Z, s) and all(Z(w) <= X(w) + Y(w) for w in a)
                z = L.conjD1(hz)
                zl = L.conjD2(hz)
                if p + q < s:
                    lt: p + q < s
                    dp: 0 < (s - p - q) / 3 = linarith(lt)
                    K, bd = choose(simple_bounds(z))
                    al: all(any(v < real(n) * ((s - p - q) / 3) for n in nat) for v in real) = L.real_arch(dp)
                    exN: any(K < real(n) * ((s - p - q) / 3) for n in nat) = al
                    N, big = choose(exN)
                    X1, lx1 = choose(layers(h, x, px, dp, N=N))
                    s1, lx = choose(lx1)
                    Y1, ly1 = choose(layers(h, y, py, dp, N=N))
                    s2, ly = choose(ly1)
                    zx = L.conjD1(lx)
                    cx = L.conjD2(lx)
                    zy = L.conjD1(ly)
                    cy = L.conjD2(ly)
                    for w in a:
                        a1: (real(N) * ((s - p - q) / 3) <= X(w) and X1(w) == real(N) * ((s - p - q) / 3)) or (X(w) < real(N) * ((s - p - q) / 3) and (X1(w) <= X(w) and X(w) <= X1(w) + (s - p - q) / 3)) = cx
                        a2: (real(N) * ((s - p - q) / 3) <= Y(w) and Y1(w) == real(N) * ((s - p - q) / 3)) or (Y(w) < real(N) * ((s - p - q) / 3) and (Y1(w) <= Y(w) and Y(w) <= Y1(w) + (s - p - q) / 3)) = cy
                        a3: 0 <= X(w) = px
                        a4: 0 <= Y(w) = py
                        a5: Z(w) <= X(w) + Y(w) = zl
                        a6: 0 <= Z(w) and Z(w) <= K = bd
                        a7: Z(w) <= K = L.conjD2(a6)
                        Tp: 0 <= real(N) * ((s - p - q) / 3) = linarith(a6, big)
                        b1: X1(w) <= X(w) = layer_le(a1)
                        b2: Y1(w) <= Y(w) = layer_le(a2)
                        b3: Z(w) <= X1(w) + Y1(w) + 2 * ((s - p - q) / 3) = layer_sum(a1, a2, a3, a4, a5, a7, big, dp, Tp)
                    zs: simple_var(M, P, lambda w: X1(w) + Y1(w), s1 + s2) = simple_add(zx, zy)
                    r1: s <= s1 + s2 + 2 * ((s - p - q) / 3) = simple_le(h, z, zs, b3)
                    r2: s1 <= p = expect_pos_ge(ex, zx, b1)
                    r3: s2 <= q = expect_pos_ge(ey, zy, b2)
                    bad: False = linarith(r1, r2, r3, dp)
                nl: ~(p + q < s) = auto
                up: s <= p + q = arith(nl)
    for w in a:
        u1: 0 <= X(w) = px
        u2: 0 <= Y(w) = py
        u3: 0 <= X(w) + Y(w) = linarith(u1, u2)
    m, em = choose(expect_pos_exists(h, u3, up))
    m1: m <= p + q = expect_pos_least(em, up)
    for Z in variables:
        for s in real:
            if simple_var(M, P, Z, s) and all(Z(w) <= Y(w) for w in a):
                hz: simple_var(M, P, Z, s) and all(Z(w) <= Y(w) for w in a)
                z = L.conjD1(hz)
                zl = L.conjD2(hz)
                for V in variables:
                    for t in real:
                        if simple_var(M, P, V, t) and all(V(w) <= X(w) for w in a):
                            hv: simple_var(M, P, V, t) and all(V(w) <= X(w) for w in a)
                            v = L.conjD1(hv)
                            vl = L.conjD2(hv)
                            j: simple_var(M, P, lambda w: V(w) + Z(w), t + s) = simple_add(v, z)
                            for w in a:
                                c1: V(w) <= X(w) = vl
                                c2: Z(w) <= Y(w) = zl
                                c3: V(w) + Z(w) <= X(w) + Y(w) = linarith(c1, c2)
                            r: t + s <= m = expect_pos_ge(em, j, c3)
                            r1: t <= m - s = linarith(r)
                k: p <= m - s = expect_pos_least(ex, r1)
                k1: s <= m - p = linarith(k)
    m2: q <= m - p = expect_pos_least(ey, k1)
    eq: m == p + q = linarith(m1, m2)
    for w in a:
        rf: X(w) + Y(w) == X(w) + Y(w) = L.eq_refl
    return expect_pos_same(em, rf, eq)


@theorem(theory="probability")
def expect_pos_scale(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], p: real, c: real):
    h, ex, px, cp = given(prob_space(M, P), expect_pos(M, P, X, p), all(0 <= X(w) for w in a), 0 <= c)
    show(expect_pos(M, P, lambda w: c * X(w), c * p))
    if c == 0:
        z: c == 0
        z0: 0 <= real(0) = linarith
        zero: simple_var(M, P, lambda w: real(0), 0) = simple_const(h, z0)
        e0: expect_pos(M, P, lambda w: real(0), 0) = expect_pos_simple(h, zero)
        for w in a:
            r: real(0) == c * X(w) = arith(z)
        q: real(0) == c * p = arith(z)
        f: expect_pos(M, P, lambda w: c * X(w), c * p) = expect_pos_same(e0, r, q)
    else:
        nz: ~(c == 0)
        pos: 0 < c = by(arith, cp, nz)
        i0: 0 < real_inverse(c) = L.real_lt_inv(pos)
        i1: 0 <= real_inverse(c) = linarith(i0)
        inv: real_inverse(c) * c == 1 = L.real_mul_linv(nz)
        for Z in variables:
            for s in real:
                if simple_var(M, P, Z, s) and all(Z(w) <= c * X(w) for w in a):
                    hz: simple_var(M, P, Z, s) and all(Z(w) <= c * X(w) for w in a)
                    z = L.conjD1(hz)
                    zl = L.conjD2(hz)
                    y: simple_var(M, P, lambda w: real_inverse(c) * Z(w), real_inverse(c) * s) = simple_scale(z, i1)
                    for w in a:
                        l0: Z(w) <= c * X(w) = zl
                        l1: real_inverse(c) * Z(w) <= real_inverse(c) * (c * X(w)) = L.real_le_lmul(i1, l0)
                        l2: real_inverse(c) * (c * X(w)) == real_inverse(c) * c * X(w) == 1 * X(w) == X(w) = by(ring, inv, ring)
                        l3: real_inverse(c) * Z(w) <= X(w) = linarith(l1, l2)
                    r0: real_inverse(c) * s <= p = expect_pos_ge(ex, y, l3)
                    r1: c * (real_inverse(c) * s) <= c * p = L.real_le_lmul(cp, r0)
                    r2: c * (real_inverse(c) * s) == real_inverse(c) * c * s == 1 * s == s = by(ring, inv, ring)
                    up: s <= c * p = linarith(r1, r2)
        for w in a:
            u1: 0 <= X(w) = px
            u3: 0 <= c * X(w) = L.real_le_mul(cp, u1)
        m, em = choose(expect_pos_exists(h, u3, up))
        m1: m <= c * p = expect_pos_least(em, up)
        for Z in variables:
            for s in real:
                if simple_var(M, P, Z, s) and all(Z(w) <= X(w) for w in a):
                    hz: simple_var(M, P, Z, s) and all(Z(w) <= X(w) for w in a)
                    z = L.conjD1(hz)
                    zl = L.conjD2(hz)
                    y: simple_var(M, P, lambda w: c * Z(w), c * s) = simple_scale(z, cp)
                    for w in a:
                        l0: Z(w) <= X(w) = zl
                        l1: c * Z(w) <= c * X(w) = L.real_le_lmul(cp, l0)
                    r0: c * s <= m = expect_pos_ge(em, y, l1)
                    r1: real_inverse(c) * (c * s) <= real_inverse(c) * m = L.real_le_lmul(i1, r0)
                    r2: real_inverse(c) * (c * s) == real_inverse(c) * c * s == 1 * s == s = by(ring, inv, ring)
                    k1: s <= real_inverse(c) * m = linarith(r1, r2)
        k2: p <= real_inverse(c) * m = expect_pos_least(ex, k1)
        k3: c * p <= c * (real_inverse(c) * m) = L.real_le_lmul(cp, k2)
        k4: c * (real_inverse(c) * m) == real_inverse(c) * c * m == 1 * m == m = by(ring, inv, ring)
        eq: m == c * p = linarith(m1, k3, k4)
        for w in a:
            rf: c * X(w) == c * X(w) = L.eq_refl
        f: expect_pos(M, P, lambda w: c * X(w), c * p) = expect_pos_same(em, rf, eq)
    return auto


@theorem(theory="probability")
def event_monotone_gap(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], Z: Fn[a, real], Y: Fn[a, real], d: real):
    "The variables come within ``d`` of anything below their limit, except on events of small probability."
    h, x, z, i, l, le, dp = given(prob_space(M, P), all(random_var(M, X(n)) for n in nat), random_var(M, Z),
                                  all(all(X(n, w) <= X(Suc(n), w) for w in a) for n in nat), all(seq_lim(lambda n: X(n, w), Y(w)) for w in a),
                                  all(Z(w) <= Y(w) for w in a), 0 < d)
    show(seq_lim(lambda n: P({w for w in a if X(n, w) + d < Z(w)}), 0))
    sg = prob_space_sigma(h)

    def bad(n: nat):
        return {w for w in a if X(n, w) + d < Z(w)}

    for n in nat:
        xn: random_var(M, X(n)) = x
        x1: random_var(M, lambda w: X(n, w) + d) = rv_add_const(sg, xn)
        e: bad(n) in M = event_rv_lt(sg, x1, z)
    for n in nat:
        for w in a:
            m1: (w in bad(n)) == (X(n, w) + d < Z(w)) = L.member_collect
            m2: (w in bad(Suc(n))) == (X(Suc(n), w) + d < Z(w)) = L.member_collect
            if w in bad(Suc(n)):
                y: w in bad(Suc(n))
                y1: X(Suc(n), w) + d < Z(w) = by(auto, m2, y)
                y2: X(n, w) <= X(Suc(n), w) = i
                y3: X(n, w) + d < Z(w) = linarith(y1, y2)
                y4: w in bad(n) = by(auto, m1, y3)
    for w in a:
        f0: (w in {w for w in a if False}) == False = L.member_collect
        if all(w in bad(n) for n in nat):
            every: all(w in bad(n) for n in nat)
            lw: seq_lim(lambda n: X(n, w), Y(w)) = l
            N, near = choose(seq_lim_near(lw, dp))
            c1: abs(X(N, w) - Y(w)) < d = near(N)
            m1: (w in bad(N)) == (X(N, w) + d < Z(w)) = L.member_collect
            c2: w in bad(N) = every
            c3: X(N, w) + d < Z(w) = by(auto, m1, c2)
            c4: Z(w) <= Y(w) = le
            no: False = linarith(c1, c3, c4)
        n1: ~all(w in bad(n) for n in nat) = auto
        q: (w in {w for w in a if False}) == all(w in bad(n) for n in nat) = by(auto, f0, n1)
        n0: ~(w in {w for w in a if False}) = by(auto, f0)
    r: seq_lim(lambda n: P(bad(n)), P({w for w in a if False})) = prob_decreasing(h, e, y4, q)
    zero: P({w for w in a if False}) == 0 = prob_none(h, n0)
    return seq_lim_value(r, zero)


@theorem(theory="probability")
def nonneg_bound(Z: Fn[a, real], K: real):
    h = given(all(0 <= Z(w) and Z(w) <= K for w in a))
    show(any(0 <= k and all(Z(w) <= k for w in a) for k in real))
    b0: 0 <= abs(K) = L.real_abs_pos
    for w in a:
        c: 0 <= Z(w) and Z(w) <= K = h
        d: Z(w) <= abs(K) = arith(L.conjD2(c))
    e = L.conjI(b0, d)
    return by(e, witness=abs(K))


@theorem(theory="probability")
def increasing_steps(u: Fn[nat, real], n: nat, m: nat):
    i = given(all(u(n) <= u(Suc(n)) for n in nat))
    show(u(n) <= u(n + m))
    match m:
        case 0:
            e: n + 0 == n = linarith
            f: u(n + 0) == u(n) == u(n) = by(e, L.eq_refl)
            g: u(n) <= u(n + 0) = linarith(f)
        case Suc(k):
            ih: u(n) <= u(n + k) = increasing_steps(u, n, k)
            s: u(n + k) <= u(n + k + 1) = i
            e: n + Suc(k) == n + k + 1 = linarith
            f: u(n + Suc(k)) == u(n + k + 1) == u(n + k + 1) = by(e, L.eq_refl)
            g: u(n) <= u(n + Suc(k)) = linarith(ih, s, f)


@theorem(theory="probability")
def expect_pos_limit_le(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], p: Fn[nat, real], Y: Fn[a, real], Z: Fn[a, real], s: real, b: real):
    "The value of a simple variable below the limit is at most any bound for the expectations."
    h, x, px, ex, i, l, le, z, pb = given(prob_space(M, P), all(random_var(M, X(n)) for n in nat), all(all(0 <= X(n, w) for w in a) for n in nat),
                                          all(expect_pos(M, P, X(n), p(n)) for n in nat),
                                          all(all(X(n, w) <= X(Suc(n), w) for w in a) for n in nat), all(seq_lim(lambda n: X(n, w), Y(w)) for w in a),
                                          all(Z(w) <= Y(w) for w in a), simple_var(M, P, Z, s), all(p(n) <= b for n in nat))
    show(s <= b)
    sg = prob_space_sigma(h)
    zr: random_var(M, Z) = simple_rv(h, z)
    K0, bd = choose(simple_bounds(z))
    K1: any(0 <= K and all(Z(w) <= K for w in a) for K in real) = nonneg_bound(bd)
    K, hK = choose(K1)
    Kp = L.conjD1(hK)
    Kb = L.conjD2(hK)
    if b < s:
        lt: b < s
        dp: 0 < (s - b) / 3 = linarith(lt)
        d0: 0 <= (s - b) / 3 = linarith(lt)

        def bad(n: nat):
            return {w for w in a if X(n, w) + (s - b) / 3 < Z(w)}

        r: seq_lim(lambda n: P(bad(n)), 0) = event_monotone_gap(h, x, zr, i, l, le, dp)
        r2: seq_lim(lambda n: K * P(bad(n)), K * 0) = seq_lim_scale(r)
        N, near = choose(seq_lim_near(r2, dp))
        c1: abs(K * P(bad(N)) - K * 0) < (s - b) / 3 = near(N)
        xn: random_var(M, X(N)) = x
        x1: random_var(M, lambda w: X(N, w) + (s - b) / 3) = rv_add_const(sg, xn)
        eb: bad(N) in M = event_rv_lt(sg, x1, zr)
        kb: simple_var(M, P, lambda w: K if w in bad(N) else 0, K * P(bad(N))) = simple_indicator(eb, Kp)
        kc: simple_var(M, P, lambda w: (s - b) / 3, (s - b) / 3) = simple_const(h, d0)
        ks: simple_var(M, P, lambda w: (K if w in bad(N) else 0) + (s - b) / 3, K * P(bad(N)) + (s - b) / 3) = simple_add(kb, kc)
        ke: expect_pos(M, P, lambda w: (K if w in bad(N) else 0) + (s - b) / 3, K * P(bad(N)) + (s - b) / 3) = expect_pos_simple(h, ks)
        kr: random_var(M, lambda w: (K if w in bad(N) else 0) + (s - b) / 3) = simple_rv(h, ks)
        for w in a:
            m: (w in bad(N)) == (X(N, w) + (s - b) / 3 < Z(w)) = L.member_collect
            t0: 0 <= X(N, w) = px
            t1: Z(w) <= K = Kb
            if w in bad(N):
                q: w in bad(N)
                v: (K if w in bad(N) else 0) == K = L.if_P1(q)
                u1: 0 <= (K if w in bad(N) else 0) + (s - b) / 3 = linarith(v, Kp, d0)
                u2: Z(w) <= X(N, w) + ((K if w in bad(N) else 0) + (s - b) / 3) = linarith(v, t0, t1, d0)
                u3 = L.conjI(u1, u2)
            else:
                q: ~(w in bad(N))
                v: (K if w in bad(N) else 0) == 0 = L.if_not_P1(q)
                q1: ~(X(N, w) + (s - b) / 3 < Z(w)) = by(auto, m, q)
                u1: 0 <= (K if w in bad(N) else 0) + (s - b) / 3 = linarith(v, d0)
                u2: Z(w) <= X(N, w) + ((K if w in bad(N) else 0) + (s - b) / 3) = by(arith, v, q1)
                u3 = L.conjI(u1, u2)
            u: 0 <= (K if w in bad(N) else 0) + (s - b) / 3 and Z(w) <= X(N, w) + ((K if w in bad(N) else 0) + (s - b) / 3) = auto
            v1: 0 <= (K if w in bad(N) else 0) + (s - b) / 3 = L.conjD1(u)
            v2: Z(w) <= X(N, w) + ((K if w in bad(N) else 0) + (s - b) / 3) = L.conjD2(u)
        exn: expect_pos(M, P, X(N), p(N)) = ex
        for w in a:
            t0: 0 <= X(N, w) = px
        tot: expect_pos(M, P, lambda w: X(N, w) + ((K if w in bad(N) else 0) + (s - b) / 3), p(N) + (K * P(bad(N)) + (s - b) / 3)) = expect_pos_add(h, xn, kr, t0, v1, exn, ke)
        g1: s <= p(N) + (K * P(bad(N)) + (s - b) / 3) = expect_pos_ge(tot, z, v2)
        g2: p(N) <= b = pb
        g3: K * 0 == 0 = ring
        no: False = linarith(g1, g2, g3, c1, lt)
    nl: ~(b < s) = auto
    return arith(nl)


@theorem(theory="probability")
def increasing_le_limit(u: Fn[nat, real], l: real, n: nat):
    h, i = given(seq_lim(u, l), all(u(n) <= u(Suc(n)) for n in nat))
    show(u(n) <= l)
    if l < u(n):
        lt: l < u(n)
        d: 0 < u(n) - l = linarith(lt)
        N, near = choose(seq_lim_near(h, d))
        o: N <= n + N = linarith
        c: abs(u(n + N) - l) < u(n) - l = by(near, o)
        m: u(n) <= u(n + N) = increasing_steps(i)
        no: False = linarith(c, m)
    nl: ~(l < u(n)) = auto
    return arith(nl)


@theorem(theory="probability")
def expect_pos_monotone(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], p: Fn[nat, real], Y: Fn[a, real], m: real):
    "Monotone convergence for nonnegative variables."
    h, x, px, ex, i, l, pl = given(prob_space(M, P), all(random_var(M, X(n)) for n in nat), all(all(0 <= X(n, w) for w in a) for n in nat),
                                   all(expect_pos(M, P, X(n), p(n)) for n in nat),
                                   all(all(X(n, w) <= X(Suc(n), w) for w in a) for n in nat), all(seq_lim(lambda n: X(n, w), Y(w)) for w in a),
                                   seq_lim(p, m))
    show(expect_pos(M, P, Y, m))
    for n in nat:
        e1: expect_pos(M, P, X(n), p(n)) = ex
        e2: expect_pos(M, P, X(Suc(n)), p(Suc(n))) = ex
        for w in a:
            j: X(n, w) <= X(Suc(n), w) = i
        s1: p(n) <= p(Suc(n)) = expect_pos_mono(e1, e2, j)
    for n in nat:
        s2: p(n) <= m = increasing_le_limit(pl, s1)
    for n in nat:
        for w in a:
            for k in nat:
                j1: X(k, w) <= X(Suc(k), w) = i
            lw: seq_lim(lambda n: X(n, w), Y(w)) = l
            y1: X(n, w) <= Y(w) = increasing_le_limit(lw, j1, u=lambda k: X(k, w), n=n)
    for w in a:
        z0: X(0, w) <= Y(w) = y1
        z1: 0 <= X(0, w) = px
        y0: 0 <= Y(w) = linarith(z0, z1)
    for Z in variables:
        for s in real:
            if simple_var(M, P, Z, s) and all(Z(w) <= Y(w) for w in a):
                hz: simple_var(M, P, Z, s) and all(Z(w) <= Y(w) for w in a)
                z = L.conjD1(hz)
                zl = L.conjD2(hz)
                up: s <= m = expect_pos_limit_le(h, x, px, ex, i, l, zl, z, s2)
    k, ek = choose(expect_pos_exists(h, y0, up))
    m1: k <= m = expect_pos_least(ek, up)
    for n in nat:
        e1: expect_pos(M, P, X(n), p(n)) = ex
        for w in a:
            y2: X(n, w) <= Y(w) = y1
        s3: p(n) <= k = expect_pos_mono(e1, ek, y2)
    m2: m <= k = seq_lim_le(pl, seq_lim_const(c=k), s3)
    eq: k == m = linarith(m1, m2)
    for w in a:
        rf: Y(w) == Y(w) = L.eq_refl
    return expect_pos_same(ek, rf, eq)


# Expectations of variables of either sign.

@theorem(theory="probability")
def rv_up(M: Set[Set[a]], X: Fn[a, real]):
    s, x = given(sigma_algebra(M), random_var(M, X))
    show(random_var(M, lambda w: X(w) if 0 <= X(w) else 0))
    z: random_var(M, lambda w: real(0)) = rv_const(s)
    m: random_var(M, lambda w: max(X(w), real(0))) = rv_max(s, x, z)
    for w in a:
        if 0 <= X(w):
            q: 0 <= X(w)
            e: (X(w) if 0 <= X(w) else 0) == X(w) = L.if_P1(q)
            f: max(X(w), 0) == (X(w) if 0 <= X(w) else 0) = arith(e, q)
        else:
            q: ~(0 <= X(w))
            e: (X(w) if 0 <= X(w) else 0) == 0 = L.if_not_P1(q)
            f: max(X(w), 0) == (X(w) if 0 <= X(w) else 0) = arith(e, q)
        g: max(X(w), 0) == (X(w) if 0 <= X(w) else 0) = auto
    return rv_same(m, g)


@theorem(theory="probability")
def rv_down(M: Set[Set[a]], X: Fn[a, real]):
    s, x = given(sigma_algebra(M), random_var(M, X))
    show(random_var(M, lambda w: 0 if 0 <= X(w) else -X(w)))
    z: random_var(M, lambda w: real(0)) = rv_const(s)
    n: random_var(M, lambda w: -X(w)) = rv_neg(s, x)
    m: random_var(M, lambda w: max(-X(w), real(0))) = rv_max(s, n, z)
    for w in a:
        if 0 <= X(w):
            q: 0 <= X(w)
            e: (0 if 0 <= X(w) else -X(w)) == 0 = L.if_P1(q)
            f: max(-X(w), 0) == (0 if 0 <= X(w) else -X(w)) = arith(e, q)
        else:
            q: ~(0 <= X(w))
            e: (0 if 0 <= X(w) else -X(w)) == -X(w) = L.if_not_P1(q)
            f: max(-X(w), 0) == (0 if 0 <= X(w) else -X(w)) = arith(e, q)
        g: max(-X(w), 0) == (0 if 0 <= X(w) else -X(w)) = auto
    return rv_same(m, g)


@theorem(theory="probability")
def part_bounds(x: real):
    show((0 <= (x if 0 <= x else 0) and 0 <= (0 if 0 <= x else -x)) and x == (x if 0 <= x else 0) - (0 if 0 <= x else -x))
    if 0 <= x:
        q: 0 <= x
        e1: (x if 0 <= x else 0) == x = L.if_P1(q)
        e2: (0 if 0 <= x else -x) == 0 = L.if_P1(q)
        a1: 0 <= (x if 0 <= x else 0) = linarith(e1, q)
        a2: 0 <= (0 if 0 <= x else -x) = linarith(e2)
        a3: x == (x if 0 <= x else 0) - (0 if 0 <= x else -x) = linarith(e1, e2)
        r = L.conjI(L.conjI(a1, a2), a3)
    else:
        q: ~(0 <= x)
        e1: (x if 0 <= x else 0) == 0 = L.if_not_P1(q)
        e2: (0 if 0 <= x else -x) == -x = L.if_not_P1(q)
        a1: 0 <= (x if 0 <= x else 0) = linarith(e1)
        a2: 0 <= (0 if 0 <= x else -x) = arith(e2, q)
        a3: x == (x if 0 <= x else 0) - (0 if 0 <= x else -x) = linarith(e1, e2)
        r = L.conjI(L.conjI(a1, a2), a3)
    return auto


@theorem(theory="probability")
def part_least(x: real, u: real, v: real):
    e, hu, hv = given(x == u - v, 0 <= u, 0 <= v)
    show((x if 0 <= x else 0) <= u and (0 if 0 <= x else -x) <= v)
    if 0 <= x:
        q: 0 <= x
        e1: (x if 0 <= x else 0) == x = L.if_P1(q)
        e2: (0 if 0 <= x else -x) == 0 = L.if_P1(q)
        a1: (x if 0 <= x else 0) <= u = linarith(e1, e, hv)
        a2: (0 if 0 <= x else -x) <= v = linarith(e2, hv)
        r = L.conjI(a1, a2)
    else:
        q: ~(0 <= x)
        e1: (x if 0 <= x else 0) == 0 = L.if_not_P1(q)
        e2: (0 if 0 <= x else -x) == -x = L.if_not_P1(q)
        a1: (x if 0 <= x else 0) <= u = linarith(e1, hu)
        a2: (0 if 0 <= x else -x) <= v = linarith(e2, e, hu)
        r = L.conjI(a1, a2)
    return auto


@theorem(theory="probability")
def expect_difference(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], U: Fn[a, real], V: Fn[a, real], p: real, q: real):
    "The expectation from any way of writing a variable as a difference of nonnegative ones."
    h, u, v, pu, pv, eu, ev, e = given(prob_space(M, P), random_var(M, U), random_var(M, V), all(0 <= U(w) for w in a), all(0 <= V(w) for w in a),
                                       expect_pos(M, P, U, p), expect_pos(M, P, V, q), all(X(w) == U(w) - V(w) for w in a))
    show(has_expect(M, P, X, p - q))
    sg = prob_space_sigma(h)

    def up(w):
        return X(w) if 0 <= X(w) else 0

    def down(w):
        return 0 if 0 <= X(w) else -X(w)

    nv: random_var(M, lambda w: -V(w)) = rv_neg(sg, v)
    x0: random_var(M, lambda w: U(w) + -V(w)) = rv_add(sg, u, nv)
    for w in a:
        e0: X(w) == U(w) - V(w) = e
        e1: U(w) + -V(w) == X(w) = linarith(e0)
        u0: 0 <= U(w) = pu
        v0: 0 <= V(w) = pv
        b: (0 <= up(w) and 0 <= down(w)) and X(w) == up(w) - down(w) = part_bounds
        b1: 0 <= up(w) = L.conjD1(L.conjD1(b))
        b2: 0 <= down(w) = L.conjD2(L.conjD1(b))
        b3: X(w) == up(w) - down(w) = L.conjD2(b)
        c: up(w) <= U(w) and down(w) <= V(w) = part_least(e0, u0, v0)
        c1: up(w) <= U(w) = L.conjD1(c)
        c2: down(w) <= V(w) = L.conjD2(c)
        d: up(w) + V(w) == down(w) + U(w) = linarith(b3, e0)
    x: random_var(M, X) = rv_same(x0, e1)
    r1: random_var(M, lambda w: up(w)) = rv_up(sg, x)
    r2: random_var(M, lambda w: down(w)) = rv_down(sg, x)
    p1, ep = choose(expect_pos_below(h, eu, b1, c1))
    q1, eq = choose(expect_pos_below(h, ev, b2, c2))
    s1: expect_pos(M, P, lambda w: up(w) + V(w), p1 + q) = expect_pos_add(h, r1, v, b1, pv, ep, ev)
    s2: expect_pos(M, P, lambda w: down(w) + U(w), q1 + p) = expect_pos_add(h, r2, u, b2, pu, eq, eu)
    rf: p1 + q == p1 + q = L.eq_refl
    s3: expect_pos(M, P, lambda w: down(w) + U(w), p1 + q) = expect_pos_same(s1, d, rf)
    t: p1 + q == q1 + p = L.expect_pos_unique(s3, s2)
    val: p - q == p1 - q1 = linarith(t)
    c5 = L.conjI(eq, val)
    c6: expect_pos(M, P, lambda w: up(w), p1) and (expect_pos(M, P, lambda w: down(w), q1) and p - q == p1 - q1) = L.conjI(ep, c5)
    w1: any(expect_pos(M, P, lambda w: up(w), p1) and (expect_pos(M, P, lambda w: down(w), j) and p - q == p1 - j) for j in real) = by(c6, witness=q1)
    w2: any(any(expect_pos(M, P, lambda w: up(w), i) and (expect_pos(M, P, lambda w: down(w), j) and p - q == i - j) for j in real) for i in real) = by(w1, witness=p1)
    c7 = L.conjI(x, w2)
    c8 = L.conjI(h, c7)
    return by(L.has_expect_def, c8)


@theorem(theory="probability")
def expect_parts(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], m: real):
    h = given(has_expect(M, P, X, m))
    show(any(any(expect_pos(M, P, lambda w: X(w) if 0 <= X(w) else 0, p) and (expect_pos(M, P, lambda w: 0 if 0 <= X(w) else -X(w), q) and m == p - q) for q in real) for p in real))
    return L.conjD2(L.conjD2(L.has_expect_def(h)))


@theorem(theory="probability")
def expect_space(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], m: real):
    h = given(has_expect(M, P, X, m))
    show(prob_space(M, P))
    return L.conjD1(L.has_expect_def(h))


@theorem(theory="probability")
def expect_rv(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], m: real):
    h = given(has_expect(M, P, X, m))
    show(random_var(M, X))
    return L.conjD1(L.conjD2(L.has_expect_def(h)))


@theorem(theory="probability")
def expect_of_pos(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], p: real):
    h, x, px, ex = given(prob_space(M, P), random_var(M, X), all(0 <= X(w) for w in a), expect_pos(M, P, X, p))
    show(has_expect(M, P, X, p))
    z: 0 <= real(0) = linarith
    zs: simple_var(M, P, lambda w: real(0), 0) = simple_const(h, z)
    ze: expect_pos(M, P, lambda w: real(0), 0) = expect_pos_simple(h, zs)
    zr: random_var(M, lambda w: real(0)) = simple_rv(h, zs)
    for w in a:
        z1: 0 <= real(0) = z
        e: X(w) == X(w) - 0 = linarith
    r: has_expect(M, P, X, p - 0) = expect_difference(h, x, zr, px, z1, ex, ze, e)
    s: p - 0 == p = linarith
    return by(s, r)


@theorem(theory="probability")
def pos_of_expect(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], p: real):
    k, px = given(has_expect(M, P, X, p), all(0 <= X(w) for w in a))
    show(expect_pos(M, P, X, p))
    h = expect_space(k)
    x = expect_rv(k)
    r, r0 = choose(expect_parts(k))
    s, r1 = choose(r0)
    er = L.conjD1(r1)
    for w in a:
        q: 0 <= X(w) = px
        e: (X(w) if 0 <= X(w) else 0) == X(w) = L.if_P1(q)
    rf: r == r = L.eq_refl
    ex: expect_pos(M, P, X, r) = expect_pos_same(er, e, rf)
    kx: has_expect(M, P, X, r) = expect_of_pos(h, x, px, ex)
    t: r == p = L.expect_unique(kx, k)
    return by(t, ex)


@theorem(theory="probability")
def expect_indicator(M: Set[Set[a]], P: Fn[Set[a], real], A: Set[a]):
    h, e = given(prob_space(M, P), A in M)
    show(has_expect(M, P, lambda w: real(1) if w in A else 0, P(A)))
    o: 0 <= real(1) = linarith
    s: simple_var(M, P, lambda w: real(1) if w in A else 0, 1 * P(A)) = simple_indicator(e, o)
    ex: expect_pos(M, P, lambda w: real(1) if w in A else 0, 1 * P(A)) = expect_pos_simple(h, s)
    x: random_var(M, lambda w: real(1) if w in A else 0) = simple_rv(h, s)
    K, bd = choose(simple_bounds(s))
    for w in a:
        b: 0 <= (real(1) if w in A else 0) and (real(1) if w in A else 0) <= K = bd
        p: 0 <= (real(1) if w in A else 0) = L.conjD1(b)
    r: has_expect(M, P, lambda w: real(1) if w in A else 0, 1 * P(A)) = expect_of_pos(h, x, p, ex)
    v: 1 * P(A) == P(A) = ring
    return by(v, r)


@theorem(theory="probability")
def expect_add(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Y: Fn[a, real], p: real, q: real):
    k, l = given(has_expect(M, P, X, p), has_expect(M, P, Y, q))
    show(has_expect(M, P, lambda w: X(w) + Y(w), p + q))
    h = expect_space(k)
    sg = prob_space_sigma(h)
    x = expect_rv(k)
    y = expect_rv(l)
    p1, a0 = choose(expect_parts(k))
    p2, a1 = choose(a0)
    q1, b0 = choose(expect_parts(l))
    q2, b1 = choose(b0)
    e1 = L.conjD1(a1)
    e2 = L.conjD1(L.conjD2(a1))
    e3 = L.conjD2(L.conjD2(a1))
    f1 = L.conjD1(b1)
    f2 = L.conjD1(L.conjD2(b1))
    f3 = L.conjD2(L.conjD2(b1))

    def xu(w):
        return X(w) if 0 <= X(w) else 0

    def xd(w):
        return 0 if 0 <= X(w) else -X(w)

    def yu(w):
        return Y(w) if 0 <= Y(w) else 0

    def yd(w):
        return 0 if 0 <= Y(w) else -Y(w)

    for w in a:
        c: (0 <= xu(w) and 0 <= xd(w)) and X(w) == xu(w) - xd(w) = part_bounds
        d: (0 <= yu(w) and 0 <= yd(w)) and Y(w) == yu(w) - yd(w) = part_bounds
        c1: 0 <= xu(w) = L.conjD1(L.conjD1(c))
        c2: 0 <= xd(w) = L.conjD2(L.conjD1(c))
        c3: X(w) == xu(w) - xd(w) = L.conjD2(c)
        d1: 0 <= yu(w) = L.conjD1(L.conjD1(d))
        d2: 0 <= yd(w) = L.conjD2(L.conjD1(d))
        d3: Y(w) == yu(w) - yd(w) = L.conjD2(d)
        s1: 0 <= xu(w) + yu(w) = linarith(c1, d1)
        s2: 0 <= xd(w) + yd(w) = linarith(c2, d2)
        s3: X(w) + Y(w) == xu(w) + yu(w) - (xd(w) + yd(w)) = linarith(c3, d3)
    r1: random_var(M, lambda w: xu(w)) = rv_up(sg, x)
    r2: random_var(M, lambda w: xd(w)) = rv_down(sg, x)
    r3: random_var(M, lambda w: yu(w)) = rv_up(sg, y)
    r4: random_var(M, lambda w: yd(w)) = rv_down(sg, y)
    u: expect_pos(M, P, lambda w: xu(w) + yu(w), p1 + q1) = expect_pos_add(h, r1, r3, c1, d1, e1, f1)
    v: expect_pos(M, P, lambda w: xd(w) + yd(w), p2 + q2) = expect_pos_add(h, r2, r4, c2, d2, e2, f2)
    ru: random_var(M, lambda w: xu(w) + yu(w)) = rv_add(sg, r1, r3)
    rv: random_var(M, lambda w: xd(w) + yd(w)) = rv_add(sg, r2, r4)
    r: has_expect(M, P, lambda w: X(w) + Y(w), p1 + q1 - (p2 + q2)) = expect_difference(h, ru, rv, s1, s2, u, v, s3)
    val: p1 + q1 - (p2 + q2) == p + q = linarith(e3, f3)
    return by(val, r)


@theorem(theory="probability")
def expect_scale(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], p: real, c: real):
    k = given(has_expect(M, P, X, p))
    show(has_expect(M, P, lambda w: c * X(w), c * p))
    h = expect_space(k)
    sg = prob_space_sigma(h)
    x = expect_rv(k)
    p1, a0 = choose(expect_parts(k))
    p2, a1 = choose(a0)
    e1 = L.conjD1(a1)
    e2 = L.conjD1(L.conjD2(a1))
    e3 = L.conjD2(L.conjD2(a1))

    def xu(w):
        return X(w) if 0 <= X(w) else 0

    def xd(w):
        return 0 if 0 <= X(w) else -X(w)

    for w in a:
        b: (0 <= xu(w) and 0 <= xd(w)) and X(w) == xu(w) - xd(w) = part_bounds
        c1: 0 <= xu(w) = L.conjD1(L.conjD1(b))
        c2: 0 <= xd(w) = L.conjD2(L.conjD1(b))
        c3: X(w) == xu(w) - xd(w) = L.conjD2(b)
    r1: random_var(M, lambda w: xu(w)) = rv_up(sg, x)
    r2: random_var(M, lambda w: xd(w)) = rv_down(sg, x)
    if 0 <= c:
        cp: 0 <= c
        u: expect_pos(M, P, lambda w: c * xu(w), c * p1) = expect_pos_scale(h, e1, c1, cp)
        v: expect_pos(M, P, lambda w: c * xd(w), c * p2) = expect_pos_scale(h, e2, c2, cp)
        for w in a:
            d1: 0 <= c * xu(w) = L.real_le_mul(cp, c1(w))
            d2: 0 <= c * xd(w) = L.real_le_mul(cp, c2(w))
            c4: X(w) == xu(w) - xd(w) = c3
            d3: c * X(w) == c * (xu(w) - xd(w)) == c * xu(w) - c * xd(w) = by(c4, ring)
        ru: random_var(M, lambda w: c * xu(w)) = rv_scale(sg, r1)
        rv: random_var(M, lambda w: c * xd(w)) = rv_scale(sg, r2)
        r: has_expect(M, P, lambda w: c * X(w), c * p1 - c * p2) = expect_difference(h, ru, rv, d1, d2, u, v, d3)
        val: c * p == c * (p1 - p2) == c * p1 - c * p2 = by(e3, ring)
        f: has_expect(M, P, lambda w: c * X(w), c * p) = by(val, r)
    else:
        no: ~(0 <= c)
        cp: 0 <= -c = arith(no)
        u: expect_pos(M, P, lambda w: -c * xu(w), -c * p1) = expect_pos_scale(h, e1, c1, cp)
        v: expect_pos(M, P, lambda w: -c * xd(w), -c * p2) = expect_pos_scale(h, e2, c2, cp)
        for w in a:
            d1: 0 <= -c * xu(w) = L.real_le_mul(cp, c1(w))
            d2: 0 <= -c * xd(w) = L.real_le_mul(cp, c2(w))
            c4: X(w) == xu(w) - xd(w) = c3
            d3: c * X(w) == c * (xu(w) - xd(w)) == -c * xd(w) - -c * xu(w) = by(c4, ring)
        ru: random_var(M, lambda w: -c * xu(w)) = rv_scale(sg, r1)
        rv: random_var(M, lambda w: -c * xd(w)) = rv_scale(sg, r2)
        r: has_expect(M, P, lambda w: c * X(w), -c * p2 - -c * p1) = expect_difference(h, rv, ru, d2, d1, v, u, d3)
        val: c * p == c * (p1 - p2) == -c * p2 - -c * p1 = by(e3, ring)
        f: has_expect(M, P, lambda w: c * X(w), c * p) = by(val, r)
    return auto


@theorem(theory="probability")
def expect_nonneg(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], p: real):
    k, px = given(has_expect(M, P, X, p), all(0 <= X(w) for w in a))
    show(0 <= p)
    return expect_pos_nonneg(expect_space(k), pos_of_expect(k, px), px)


@theorem(theory="probability")
def expect_mono(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Y: Fn[a, real], p: real, q: real):
    k, l, le = given(has_expect(M, P, X, p), has_expect(M, P, Y, q), all(X(w) <= Y(w) for w in a))
    show(p <= q)
    n: has_expect(M, P, lambda w: -real(1) * X(w), -real(1) * p) = expect_scale(k)
    d: has_expect(M, P, lambda w: Y(w) + -real(1) * X(w), q + -real(1) * p) = expect_add(l, n)
    for w in a:
        e: X(w) <= Y(w) = le
        f: 0 <= Y(w) + -real(1) * X(w) = linarith(e)
    g: 0 <= q + -real(1) * p = expect_nonneg(d, f)
    return linarith(g)


# After the rules for sums, multiples and order.

@theorem(theory="probability")
def expect_same(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Y: Fn[a, real], p: real, q: real):
    h, e, f = given(has_expect(M, P, X, p), all(X(w) == Y(w) for w in a), p == q)
    show(has_expect(M, P, Y, q))
    g: X == Y = L.extension(e)
    return by(g, f, h)
