# ruff: noqa: F821, F841, F842  (F841, F842: a step that only states a fact is a local name in pyproof)
"""Proofs of ``probability`` theorems from the axioms of a probability space, without Lean.

In order: events; limits of real sequences; probabilities (union bound, continuity along monotone
sequences); random variables; simple variables (``simple_var``, finite sums of ``c i`` on ``A i``);
the expectation of a nonnegative variable up to monotone convergence; expectations of any sign;
almost sure equality; products of variables; Beppo Levi and dominated convergence."""

from __future__ import annotations

from typing import TypeVar

from holpy.kernel.type import NatType, RealType, TConst, TFun, TVar
from holpy.pyproof import (Domain, Fn, L, Pred, arith, auto, by, choose, decreasing, given, linarith, nat, real,
                           register_domain, ring, show, theorem)
from holpy.pyproof.library import (expect_pos, has_expect, lower_sum, prob_space, psum, random_var, seq_lim,
                                   sigma_algebra, simple_var, subadditive, submartingale, martingale, filtration, upcross_held, upcrossings)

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


@register_domain("processes")
def _processes(_compiler, _node):
    """``X in processes``: ``X`` ranges over the sequences of real functions on ``'a``."""
    return Domain(TFun(NatType, TVar("a"), RealType))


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
    ('expect_same', {"name": 'expect_const', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "c": "real"},
      "prop": "prob_space M P ⟶ has_expect M P (λw. c) c"}),
    ('expect_const', {"name": 'expect_dominated', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "Y": "'a ⇒ real", "q": "real"},
      "prop": "random_var M X ⟶ has_expect M P Y q ⟶ (∀w. -(Y w) ≤ X w) ⟶ (∀w. X w ≤ Y w) ⟶ (∃p. has_expect M P X p)"}),
    ('expect_dominated', {"name": 'expect_bounded', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "K": "real"},
      "prop": "prob_space M P ⟶ random_var M X ⟶ (∀w. -K ≤ X w) ⟶ (∀w. X w ≤ K) ⟶ (∃p. has_expect M P X p)"}),
    ('expect_bounded', {"name": 'markov', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "p": "real", "c": "real"},
      "prop": "has_expect M P X p ⟶ (∀w. 0 ≤ X w) ⟶ 0 ≤ c ⟶ c * P ({w. c ≤ X w}) ≤ p"}),
    ('markov', {"name": 'increasing_order', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "m": "nat", "n": "nat"},
      "prop": "(∀k. u k ≤ u (Suc k)) ⟶ m ≤ n ⟶ u m ≤ u n"}),
    ('increasing_order', {"name": 'seq_lim_increasing', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "b": "real"},
      "prop": "(∀n. u n ≤ u (Suc n)) ⟶ (∀n. u n ≤ b) ⟶ (∃l. seq_lim u l ∧ l ≤ b)"}),
    ('seq_lim_increasing', {"name": 'prob_null_below', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "A": "'a set", "B": "'a set"},
      "prop": "prob_space M P ⟶ A ∈ M ⟶ B ∈ M ⟶ P B = 0 ⟶ (∀w. w ∈ A ⟶ w ∈ B) ⟶ P A = 0"}),
    ('prob_null_below', {"name": 'prob_one_not', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "Q": "'a ⇒ bool"},
      "prop": "prob_space M P ⟶ {w. Q w} ∈ M ⟶ P ({w. ¬(Q w)}) = 1 - P ({w. Q w})"}),
    ('prob_one_not', {"name": 'event_rv_eq', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real", "Y": "'a ⇒ real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ random_var M Y ⟶ {w. X w = Y w} ∈ M"}),
    ('event_rv_eq', {"name": 'expect_pos_null', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real"},
      "prop": "prob_space M P ⟶ random_var M X ⟶ (∀w. 0 ≤ X w) ⟶ P ({w. X w = 0}) = 1 ⟶ expect_pos M P X 0"}),
    ('expect_pos_null', {"name": 'expect_null', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real"},
      "prop": "prob_space M P ⟶ random_var M X ⟶ P ({w. X w = 0}) = 1 ⟶ has_expect M P X 0"}),
    ('expect_null', {"name": 'expect_sub', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "Y": "'a ⇒ real", "p": "real", "q": "real"},
      "prop": "has_expect M P X p ⟶ has_expect M P Y q ⟶ has_expect M P (λw. X w - Y w) (p - q)"}),
    ('expect_sub', {"name": 'rv_sub', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real", "Y": "'a ⇒ real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ random_var M Y ⟶ random_var M (λw. X w - Y w)"}),
    ('rv_sub', {"name": 'expect_ae_same', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "Y": "'a ⇒ real", "p": "real"},
      "prop": "has_expect M P X p ⟶ random_var M Y ⟶ P ({w. X w = Y w}) = 1 ⟶ has_expect M P Y p"}),
    ('expect_ae_same', {"name": 'expect_zero_ae', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real"},
      "prop": "has_expect M P X 0 ⟶ (∀w. 0 ≤ X w) ⟶ P ({w. X w = 0}) = 1"}),
    ('expect_zero_ae', {"name": 'expect_monotone', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "nat ⇒ 'a ⇒ real", "p": "nat ⇒ real", "Y": "'a ⇒ real", "m": "real"},
      "prop": "(∀n. has_expect M P (X n) (p n)) ⟶ (∀n. ∀w. X n w ≤ X (Suc n) w) ⟶ (∀w. seq_lim (λn. X n w) (Y w)) ⟶ seq_lim p m ⟶ has_expect M P Y m"}),
    ('expect_monotone', {"name": 'rv_restrict', "ty": 'thm',
      "vars": {"M": "'a set set", "A": "'a set", "X": "'a ⇒ real"},
      "prop": "sigma_algebra M ⟶ A ∈ M ⟶ random_var M X ⟶ random_var M (λw. if w ∈ A then X w else 0)"}),
    ('rv_restrict', {"name": 'rv_abs', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ random_var M (λw. abs (X w))"}),
    ('rv_abs', {"name": 'rv_increasing', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real", "g": "real ⇒ real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ (∀u. ∀v. u ≤ v ⟶ g u ≤ g v) ⟶ random_var M (λw. g (X w))"}),
    ('rv_increasing', {"name": 'rv_square', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ random_var M (λw. X w * X w)"}),
    ('rv_square', {"name": 'rv_mult', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "'a ⇒ real", "Y": "'a ⇒ real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ random_var M Y ⟶ random_var M (λw. X w * Y w)"}),
    ('rv_mult', {"name": 'seq_lim_cauchy', "ty": 'thm',
      "vars": {"u": "nat ⇒ real"},
      "prop": "(∀k. ∃N. ∀n. N ≤ n ⟶ abs (u n - u N) ≤ 1 / (of_nat k + 1)) ⟶ (∃l. seq_lim u l)"}),
    ('seq_lim_cauchy', {"name": 'event_converges', "ty": 'thm',
      "vars": {"M": "'a set set", "X": "nat ⇒ 'a ⇒ real"},
      "prop": "sigma_algebra M ⟶ (∀n. random_var M (X n)) ⟶ {w. ∃l. seq_lim (λn. X n w) l} ∈ M"}),
    ('event_converges', {"name": 'prob_diverges', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "nat ⇒ 'a ⇒ real", "p": "nat ⇒ real", "l": "real"},
      "prop": "(∀n. has_expect M P (X n) (p n)) ⟶ (∀n. ∀w. X n w ≤ X (Suc n) w) ⟶ seq_lim p l ⟶ P ({w. ∃b. seq_lim (λn. X n w) b}) = 1"}),
    ('prob_diverges', {"name": 'beppo_levi', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "nat ⇒ 'a ⇒ real", "p": "nat ⇒ real", "l": "real"},
      "prop": "(∀n. has_expect M P (X n) (p n)) ⟶ (∀n. ∀w. X n w ≤ X (Suc n) w) ⟶ seq_lim p l ⟶ (∃Y. has_expect M P Y l ∧ P ({w. seq_lim (λn. X n w) (Y w)}) = 1)"}),
    ('beppo_levi', {"name": 'tail_sup', "ty": 'thm',
      "vars": {"v": "nat ⇒ real", "n": "nat", "b": "real"},
      "prop": "(∀k. v k ≤ b) ⟶ (∃s. (∀k. n ≤ k ⟶ v k ≤ s) ∧ (∀c. (∀k. n ≤ k ⟶ v k ≤ c) ⟶ s ≤ c))"}),
    ('tail_sup', {"name": 'dominated_convergence', "ty": 'thm',
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "nat ⇒ 'a ⇒ real", "p": "nat ⇒ real", "Y": "'a ⇒ real", "q": "real", "Z": "'a ⇒ real"},
      "prop": "(∀n. has_expect M P (X n) (p n)) ⟶ has_expect M P Y q ⟶ (∀n. ∀w. abs (X n w) ≤ Y w) ⟶ (∀w. seq_lim (λn. X n w) (Z w)) ⟶ (∃z. has_expect M P Z z ∧ seq_lim p z)"}),
    ('expect_nonneg', {"name": 'prefix_bounded', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "N": "nat"},
      "prop": "∃C. ∀r. r < N ⟶ u r ≤ C"}),
    ('prefix_bounded', {"name": 'subadditive_blocks', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "N": "nat", "q": "nat", "r": "nat"},
      "prop": "subadditive u ⟶ u (q * N + r) ≤ of_nat q * u N + u r"}),
    ('subadditive_blocks', {"name": 'subadditive_line', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "N": "nat", "s": "real", "B": "real", "n": "nat"},
      "prop": "subadditive u ⟶ 0 < N ⟶ u N = of_nat N * s ⟶ (∀r. r < N ⟶ u r ≤ B) ⟶ u n ≤ of_nat n * s + (B + of_nat N * abs s)"}),
    ('subadditive_line', {"name": 'subadditive_slope', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "N": "nat", "s": "real"},
      "prop": "subadditive u ⟶ 0 < N ⟶ u N = of_nat N * s ⟶ (∃C. ∀n. u n ≤ of_nat n * s + C)"}),
    ('subadditive_slope', {"name": 'rate_index', "ty": 'thm',
      "vars": {"n": "nat"},
      "prop": "(0::real) < of_nat (Suc n)"}),
    ('rate_index', {"name": 'rate_near', "ty": 'thm',
      "vars": {"u": "nat ⇒ real", "l": "real", "s": "real", "C": "real", "e": "real", "K": "nat", "n": "nat"},
      "prop": "(∀n1. l ≤ u (Suc n1) / of_nat (Suc n1)) ⟶ (∀n1. u n1 ≤ of_nat n1 * s + C) ⟶ s < l + e / 2 ⟶ 0 < e ⟶ abs C / (e / 2) ≤ of_nat K ⟶ Suc K ≤ n ⟶ abs (u n / of_nat n - l) < e"}),
    ('rate_near', {"name": 'greatest_bound', "ty": 'thm',
      "vars": {"v": "nat ⇒ real", "b": "real"},
      "prop": "(∀n. b ≤ v n) ⟶ (∃l. (∀n. l ≤ v n) ∧ (∀e. 0 < e ⟶ (∃n. v n < l + e)))"}),
    ("dominated_convergence", {"name": "convex_weights", "ty": "thm",
      "vars": {"u": "real", "x": "real", "p": "real", "y": "real", "g0": "real", "g1": "real", "g2": "real"},
      "prop": "u * (y - x) = y - p ⟶ (y - x) * g0 ≤ (y - x) * (u * g1 + (1 - u) * g2) ⟶ (y - x) * g0 ≤ (y - p) * g1 + (p - x) * g2"}),
    ("convex_weights", {"name": "convex_split", "ty": "thm",
      "vars": {"x": "real", "p": "real", "y": "real", "g0": "real", "g1": "real", "g2": "real"},
      "prop": "(y - x) * g1 - ((y - p) * g0 + (p - x) * g2) = (y - p) * (g1 - g0) - (p - x) * (g2 - g1)"}),
    ("convex_split", {"name": "cross_slopes", "ty": "thm",
      "vars": {"s1": "real", "s2": "real", "c": "real", "d": "real", "a1": "real", "a2": "real"},
      "prop": "s1 * a1 = c ⟶ s2 * a2 = d ⟶ a2 * c ≤ a1 * d ⟶ 0 < a1 ⟶ 0 < a2 ⟶ s1 ≤ s2"}),
    ("cross_slopes", {"name": "convex_slopes", "ty": "thm",
      "vars": {"g": "real ⇒ real", "x": "real", "p": "real", "y": "real"},
      "prop": "(∀x1. ∀y1. ∀u. ∀v. 0 ≤ u ⟶ 0 ≤ v ⟶ u + v = 1 ⟶ g (u * x1 + v * y1) ≤ u * g x1 + v * g y1) ⟶ x < p ⟶ p < y ⟶ (g p - g x) / (p - x) ≤ (g y - g p) / (y - p)"}),
    ("convex_slopes", {"name": "left_below_right", "ty": "thm",
      "vars": {"g": "real ⇒ real", "p": "real", "y": "real"},
      "prop": "(∀x. ∀y1. ∀u. ∀v. 0 ≤ u ⟶ 0 ≤ v ⟶ u + v = 1 ⟶ g (u * x + v * y1) ≤ u * g x + v * g y1) ⟶ p < y ⟶ (∀s. s ∈ {s1. ∃x. x < p ∧ s1 = (g p - g x) / (p - x)} ⟶ s ≤ (g y - g p) / (y - p))"}),
    ("left_below_right", {"name": "convex_support", "ty": "thm",
      "vars": {"g": "real ⇒ real", "p": "real"},
      "prop": "(∀x. ∀y. ∀u. ∀v. 0 ≤ u ⟶ 0 ≤ v ⟶ u + v = 1 ⟶ g (u * x + v * y) ≤ u * g x + v * g y) ⟶ (∃m. ∀x. g p + m * (x - p) ≤ g x)"}),
    ("convex_support", {"name": "expect_psum", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "nat ⇒ 'a ⇒ real", "p": "nat ⇒ real", "n": "nat"},
      "prop": "prob_space M P ⟶ (∀i. has_expect M P (X i) (p i)) ⟶ has_expect M P (λw. psum (λi. X i w) n) (psum p n)"}),
    ("expect_psum", {"name": "filtration_sub", "ty": "thm",
      "vars": {"M": "'a set set", "F": "nat ⇒ 'a set set", "k": "nat", "A": "'a set"},
      "prop": "filtration M F ⟶ A ∈ F k ⟶ A ∈ M"}),
    ("filtration_sub", {"name": "filtration_sigma", "ty": "thm",
      "vars": {"M": "'a set set", "F": "nat ⇒ 'a set set", "k": "nat"},
      "prop": "filtration M F ⟶ sigma_algebra (F k)"}),
    ("filtration_sigma", {"name": "filtration_later", "ty": "thm",
      "vars": {"M": "'a set set", "F": "nat ⇒ 'a set set", "k": "nat", "n": "nat", "A": "'a set"},
      "prop": "filtration M F ⟶ A ∈ F k ⟶ k ≤ n ⟶ A ∈ F n"}),
    ("filtration_later", {"name": "expect_restrict", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "p": "real", "A": "'a set"},
      "prop": "has_expect M P X p ⟶ A ∈ M ⟶ (∃r. has_expect M P (λw. if w ∈ A then X w else 0) r)"}),
    ("expect_restrict", {"name": "psum_stop", "ty": "thm",
      "vars": {"x": "nat ⇒ real", "t": "nat", "n": "nat"},
      "prop": "psum (λk. if t ≤ k then x (Suc k) - x k else 0) n = (if t ≤ n then x n - x t else 0)"}),
    ("psum_stop", {"name": "psum_first", "ty": "thm",
      "vars": {"Q": "nat ⇒ bool", "v": "real", "n": "nat"},
      "prop": "psum (λk. if Q k ∧ ¬(∃m. m < k ∧ Q m) then v else 0) n = (if ∃m. m < n ∧ Q m then v else 0)"}),
    ("psum_first", {"name": "submart_later", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "A": "'a set", "k": "nat", "n": "nat", "r": "real"},
      "prop": "submartingale M P F X ⟶ A ∈ F k ⟶ has_expect M P (λw. if w ∈ A then X k w else 0) r ⟶ (∀s. k ≤ n ⟶ has_expect M P (λw. if w ∈ A then X n w else 0) s ⟶ r ≤ s)"}),
    ("submart_later", {"name": "martingale_mean", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "p": "real", "n": "nat"},
      "prop": "martingale M P F X ⟶ has_expect M P (X 0) p ⟶ has_expect M P (X n) p"}),
    ("martingale_mean", {"name": "martingale_step_zero", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "A": "'a set", "k": "nat"},
      "prop": "martingale M P F X ⟶ A ∈ F k ⟶ has_expect M P (λw. (if w ∈ A then X (Suc k) w else 0) - (if w ∈ A then X k w else 0)) 0"}),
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


# Constants, dominated variables, Markov's inequality.

@theorem(theory="probability")
def expect_const(M: Set[Set[a]], P: Fn[Set[a], real], c: real):
    h = given(prob_space(M, P))
    show(has_expect(M, P, lambda w: c, c))
    sg = L.prob_space_sigma(h)

    def positive(b: real):
        return implies(0 <= b, has_expect(M, P, lambda w: b, b))

    for b in real:
        if 0 <= b:
            hb: 0 <= b
            s = L.expect_pos_simple(h, L.simple_const(h, hb))
            for w in a:
                bw: 0 <= b = hb
            pos: has_expect(M, P, lambda w: b, b) = L.expect_of_pos(h, L.rv_const(sg, c=b), bw, s)
    if 0 <= c:
        yes: 0 <= c
        r1: has_expect(M, P, lambda w: c, c) = by(auto, pos, yes)
    else:
        no: ~(0 <= c)
        n: 0 <= -c = arith(no)
        r2: has_expect(M, P, lambda w: -c, -c) = by(auto, pos, n)
        r3: has_expect(M, P, lambda w: -real(1) * -c, -real(1) * -c) = L.expect_scale(r2)
        e: -real(1) * -c == c = ring
        for w in a:
            ew: -real(1) * -c == c = e
        r4: has_expect(M, P, lambda w: c, c) = L.expect_same(r3, ew, e)
    return auto


@theorem(theory="probability")
def expect_dominated(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Y: Fn[a, real], q: real):
    "A random variable between ``-Y`` and ``Y`` has an expectation if ``Y`` has one."
    x, y, lo, up = given(random_var(M, X), has_expect(M, P, Y, q), all(-Y(w) <= X(w) for w in a), all(X(w) <= Y(w) for w in a))
    show(any(has_expect(M, P, X, p) for p in real))
    h = L.expect_space(y)
    sg = L.prob_space_sigma(h)

    def xu(w):
        return X(w) if 0 <= X(w) else 0

    def xd(w):
        return 0 if 0 <= X(w) else -X(w)

    for w in a:
        l1: -Y(w) <= X(w) = lo
        l2: X(w) <= Y(w) = up
        y0: 0 <= Y(w) = linarith(l1, l2)
        c: (0 <= xu(w) and 0 <= xd(w)) and X(w) == xu(w) - xd(w) = L.part_bounds
        c1: 0 <= xu(w) = L.conjD1(L.conjD1(c))
        c2: 0 <= xd(w) = L.conjD2(L.conjD1(c))
        c3: X(w) == xu(w) - xd(w) = L.conjD2(c)
        s: 0 <= Y(w) - X(w) = linarith(l2)
        t: 0 <= Y(w) + X(w) = linarith(l1)
        v: X(w) == Y(w) - (Y(w) - X(w)) = ring
        d: xu(w) <= Y(w) = L.conjD1(L.part_least(v, y0, s))
        v2: X(w) == Y(w) + X(w) - Y(w) = ring
        e: xd(w) <= Y(w) = L.conjD2(L.part_least(v2, t, y0))
    py = L.pos_of_expect(y, y0)
    p1, e1 = choose(L.expect_pos_below(h, py, c1, d))
    p2, e2 = choose(L.expect_pos_below(h, py, c2, e))
    r1: random_var(M, lambda w: xu(w)) = L.rv_up(sg, x)
    r2: random_var(M, lambda w: xd(w)) = L.rv_down(sg, x)
    r: has_expect(M, P, X, p1 - p2) = L.expect_difference(h, r1, r2, c1, c2, e1, e2, c3)
    return by(r, witness=p1 - p2)


@theorem(theory="probability")
def expect_bounded(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], K: real):
    h, x, lo, up = given(prob_space(M, P), random_var(M, X), all(-K <= X(w) for w in a), all(X(w) <= K for w in a))
    show(any(has_expect(M, P, X, p) for p in real))
    k: has_expect(M, P, lambda w: K, K) = L.expect_const(h)
    return L.expect_dominated(x, k, lo, up)


@theorem(theory="probability")
def markov(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], p: real, c: real):
    x, x0, c0 = given(has_expect(M, P, X, p), all(0 <= X(w) for w in a), 0 <= c)
    show(c * P({w for w in a if c <= X(w)}) <= p)
    h = L.expect_space(x)
    sg = L.prob_space_sigma(h)
    A = {w for w in a if c <= X(w)}
    m: A in M = L.rv_ge(sg, L.expect_rv(x))
    i: has_expect(M, P, lambda w: real(1) if w in A else real(0), P(A)) = L.expect_indicator(h, m)
    j: has_expect(M, P, lambda w: c * (real(1) if w in A else real(0)), c * P(A)) = L.expect_scale(i)
    for w in a:
        mw: (w in A) == (c <= X(w)) = L.member_collect
        z: 0 <= X(w) = x0
        if w in A:
            i1: w in A
            o: c <= X(w) = by(auto, mw, i1)
            v: (real(1) if w in A else real(0)) == 1 = L.if_P(i1)
            e: c * (real(1) if w in A else real(0)) == c * 1 == c = by(v, ring)
            g: c * (real(1) if w in A else real(0)) <= X(w) = linarith(e, o)
        else:
            i2: ~(w in A)
            v2: (real(1) if w in A else real(0)) == 0 = L.if_not_P(i2)
            e: c * (real(1) if w in A else real(0)) == c * 0 == 0 = by(v2, ring)
            g: c * (real(1) if w in A else real(0)) <= X(w) = linarith(e, z)
        g2: c * (real(1) if w in A else real(0)) <= X(w) = auto
    return L.expect_mono(j, x, g2)


# Monotone sequences.

@theorem(theory="probability")
def increasing_order(u: Fn[nat, real], m: nat, n: nat):
    s, h = given(all(u(k) <= u(Suc(k)) for k in nat), m <= n)
    show(u(m) <= u(n))
    k, e = choose(L.less_eq_exist(h))
    r: u(m) <= u(m + k) = L.increasing_steps(s)
    return by(e, r)


@theorem(theory="probability")
def seq_lim_increasing(u: Fn[nat, real], b: real):
    "A bounded increasing sequence of reals converges."
    s, h = given(all(u(n) <= u(Suc(n)) for n in nat), all(u(n) <= b for n in nat))
    show(any(seq_lim(u, l) and l <= b for l in real))

    def value(x: real):
        return any(x == u(n) for n in nat)

    for x in real:
        i: (x in {x for x in real if value(x)}) == value(x) = L.member_collect
        if x in {x for x in real if value(x)}:
            x1: x in {x for x in real if value(x)}
            ex: value(x) = by(auto, i, x1)
            n, en = choose(ex)
            bn: u(n) <= b = h
            bx: x <= b = linarith(en, bn)
    for n in nat:
        r0: u(n) == u(n) = L.eq_refl
        v0: value(u(n)) = by(r0, witness=n)
        v1: u(n) in {x for x in real if value(x)} = by(auto, i(u(n)), v0)
    bd: any(all(implies(x in {x for x in real if value(x)}, x <= b) for x in real) for b in real) = by(bx, witness=b)
    if {x for x in real if value(x)} == Set[real]():
        e: {x for x in real if value(x)} == Set[real]()
        v2: u(0) in {x for x in real if value(x)} = v1
        m1: u(0) in Set[real]() = by(e, v2)
        m2: ~(u(0) in Set[real]()) = L.member_empty
        bad: False = auto
    ne: ~({x for x in real if value(x)} == Set[real]()) = auto
    t = L.sup(ne, bd)
    t1 = L.conjD1(t)
    t2 = L.conjD2(t)
    l = sup({x for x in real if value(x)})
    for n in nat:
        v3: u(n) in {x for x in real if value(x)} = v1
        up: u(n) <= l = by(t1, v3)
    lb: l <= b = by(t2, bx)
    for d in real:
        if 0 < d:
            pos: 0 < d
            if ~any(l - d < u(n) for n in nat):
                no: ~any(l - d < u(n) for n in nat)
                for x in real:
                    if x in {x for x in real if value(x)}:
                        x1: x in {x for x in real if value(x)}
                        ex: value(x) = by(auto, i, x1)
                        n, en = choose(ex)
                        if l - d < u(n):
                            lt: l - d < u(n)
                            yes: any(l - d < u(n) for n in nat) = by(lt, witness=n)
                            bad: False = auto
                        nl: ~(l - d < u(n)) = auto
                        le: u(n) <= l - d = arith(nl)
                        xle: x <= l - d = linarith(en, le)
                small: l <= l - d = by(t2, xle)
                bad: False = linarith(small, pos)
            ex2: any(l - d < u(n) for n in nat) = auto
            N, near = choose(ex2)
            for n in nat:
                if N <= n:
                    o: N <= n
                    g1: u(N) <= u(n) = L.increasing_order(s, o)
                    g2: u(n) <= l = up
                    g: abs(u(n) - l) < d = by(arith, near, g1, g2, pos)
            _: any(all(implies(N <= n, abs(u(n) - l) < d) for n in nat) for N in nat) = by(g, witness=N)
    lim: seq_lim(u, l) = L.seq_lim_def
    both = L.conjI(lim, lb)
    return by(both, witness=l)


# Events of probability zero and one.

@theorem(theory="probability")
def prob_null_below(M: Set[Set[a]], P: Fn[Set[a], real], A: Set[a], B: Set[a]):
    h, m, n, z, s = given(prob_space(M, P), A in M, B in M, P(B) == 0, all(implies(w in A, w in B) for w in a))
    show(P(A) == 0)
    u: P(A) <= P(B) = L.prob_mono(h, m, n, s)
    v: 0 <= P(A) = L.prob_nonneg(h, m)
    return linarith(u, v, z)


@theorem(theory="probability")
def prob_one_not(M: Set[Set[a]], P: Fn[Set[a], real], Q: Pred[a]):
    h, m = given(prob_space(M, P), {w for w in a if Q(w)} in M)
    show(P({w for w in a if ~Q(w)}) == 1 - P({w for w in a if Q(w)}))
    c: P({w for w in a if ~(w in {w for w in a if Q(w)})}) == 1 - P({w for w in a if Q(w)}) = L.prob_compl(h, m)
    for w in a:
        m1: (w in {w for w in a if ~(w in {w for w in a if Q(w)})}) == ~(w in {w for w in a if Q(w)}) = L.member_collect
        m2: (w in {w for w in a if Q(w)}) == Q(w) = L.member_collect
        m3: (w in {w for w in a if ~Q(w)}) == ~Q(w) = L.member_collect
        e: (w in {w for w in a if ~(w in {w for w in a if Q(w)})}) == (w in {w for w in a if ~Q(w)}) = by(auto, m1, m2, m3)
    s: P({w for w in a if ~(w in {w for w in a if Q(w)})}) == P({w for w in a if ~Q(w)}) = L.prob_same(e)
    return linarith(c, s)


@theorem(theory="probability")
def event_rv_eq(M: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real]):
    s, x, y = given(sigma_algebra(M), random_var(M, X), random_var(M, Y))
    show({w for w in a if X(w) == Y(w)} in M)
    u: {w for w in a if X(w) <= Y(w) and Y(w) <= X(w)} in M = L.event_and(s, L.event_rv_le(s, x, y), L.event_rv_le(s, y, x))
    for w in a:
        e: (X(w) <= Y(w) and Y(w) <= X(w)) == (X(w) == Y(w)) = arith
    return L.event_same(u, e)


# Almost sure equality.

@theorem(theory="probability")
def expect_pos_null(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real]):
    "A nonnegative variable that is almost surely zero has expectation zero."
    h, x, x0, z = given(prob_space(M, P), random_var(M, X), all(0 <= X(w) for w in a), P({w for w in a if X(w) == 0}) == 1)
    show(expect_pos(M, P, X, 0))
    sg = L.prob_space_sigma(h)
    c0: random_var(M, lambda w: real(0)) = L.rv_const(sg)
    me: {w for w in a if X(w) == 0} in M = L.event_rv_eq(sg, x, c0)
    E = {w for w in a if ~(X(w) == 0)}
    ne: E in M = L.event_not(sg, me)
    q: P(E) == 1 - P({w for w in a if X(w) == 0}) = L.prob_one_not(h, me)
    q0: P(E) == 0 = linarith(q, z)
    for Z in variables:
        for s in real:
            if simple_var(M, P, Z, s) and all(Z(w) <= X(w) for w in a):
                hz: simple_var(M, P, Z, s) and all(Z(w) <= X(w) for w in a)
                z1 = L.conjD1(hz)
                z2 = L.conjD2(hz)
                K, b = choose(L.simple_bounds(z1))
                K0, b0 = choose(L.nonneg_bound(b))
                k0: 0 <= K0 = L.conjD1(b0)
                k1 = L.conjD2(b0)
                i: simple_var(M, P, lambda w: K0 if w in E else real(0), K0 * P(E)) = L.simple_indicator(ne, k0)
                for w in a:
                    m: (w in E) == ~(X(w) == 0) = L.member_collect
                    zx: Z(w) <= X(w) = z2
                    zk: Z(w) <= K0 = k1
                    if w in E:
                        w1: w in E
                        v: (K0 if w in E else real(0)) == K0 = L.if_P(w1)
                        g: Z(w) <= (K0 if w in E else real(0)) + 0 = linarith(v, zk)
                    else:
                        w2: ~(w in E)
                        v: (K0 if w in E else real(0)) == 0 = L.if_not_P(w2)
                        xz: X(w) == 0 = by(auto, m, w2)
                        g: Z(w) <= (K0 if w in E else real(0)) + 0 = linarith(v, zx, xz)
                    g1: Z(w) <= (K0 if w in E else real(0)) + 0 = auto
                r: s <= K0 * P(E) + 0 = L.simple_le(h, z1, i, g1)
                r1: K0 * P(E) == K0 * 0 == 0 = by(q0, ring)
                up: s <= 0 = linarith(r, r1)
    k, ek = choose(L.expect_pos_exists(h, x0, up))
    m1: k <= 0 = L.expect_pos_least(ek, up)
    m2: 0 <= k = L.expect_pos_nonneg(h, ek, x0)
    eq: k == 0 = linarith(m1, m2)
    for w in a:
        rf: X(w) == X(w) = L.eq_refl
    return L.expect_pos_same(ek, rf, eq)


@theorem(theory="probability")
def expect_null(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real]):
    h, x, z = given(prob_space(M, P), random_var(M, X), P({w for w in a if X(w) == 0}) == 1)
    show(has_expect(M, P, X, 0))
    sg = L.prob_space_sigma(h)
    c0: random_var(M, lambda w: real(0)) = L.rv_const(sg)
    me: {w for w in a if X(w) == 0} in M = L.event_rv_eq(sg, x, c0)

    def xu(w):
        return X(w) if 0 <= X(w) else 0

    def xd(w):
        return 0 if 0 <= X(w) else -X(w)

    r1: random_var(M, lambda w: xu(w)) = L.rv_up(sg, x)
    r2: random_var(M, lambda w: xd(w)) = L.rv_down(sg, x)
    m1: {w for w in a if xu(w) == 0} in M = L.event_rv_eq(sg, r1, c0)
    m2: {w for w in a if xd(w) == 0} in M = L.event_rv_eq(sg, r2, c0)
    for w in a:
        c: (0 <= xu(w) and 0 <= xd(w)) and X(w) == xu(w) - xd(w) = L.part_bounds
        c1: 0 <= xu(w) = L.conjD1(L.conjD1(c))
        c2: 0 <= xd(w) = L.conjD2(L.conjD1(c))
        c3: X(w) == xu(w) - xd(w) = L.conjD2(c)
        i0: (w in {w for w in a if X(w) == 0}) == (X(w) == 0) = L.member_collect
        i1: (w in {w for w in a if xu(w) == 0}) == (xu(w) == 0) = L.member_collect
        i2: (w in {w for w in a if xd(w) == 0}) == (xd(w) == 0) = L.member_collect
        if w in {w for w in a if X(w) == 0}:
            y: w in {w for w in a if X(w) == 0}
            y1: X(w) == 0 = by(auto, i0, y)
            z0: 0 <= real(0) = linarith
            v: X(w) == real(0) - real(0) = linarith(y1)
            pl = L.part_least(v, z0, z0)
            p1: xu(w) <= 0 = L.conjD1(pl)
            p2: xd(w) <= 0 = L.conjD2(pl)
            e1: xu(w) == 0 = linarith(p1, c1)
            e2: xd(w) == 0 = linarith(p2, c2)
            f1: w in {w for w in a if xu(w) == 0} = by(auto, i1, e1)
            f2: w in {w for w in a if xd(w) == 0} = by(auto, i2, e2)
            both = L.conjI(f1, f2)
        g1: implies(w in {w for w in a if X(w) == 0}, w in {w for w in a if xu(w) == 0}) = by(auto, both)
        g2: implies(w in {w for w in a if X(w) == 0}, w in {w for w in a if xd(w) == 0}) = by(auto, both)
    s1: P({w for w in a if X(w) == 0}) <= P({w for w in a if xu(w) == 0}) = L.prob_mono(h, me, m1, g1)
    s2: P({w for w in a if X(w) == 0}) <= P({w for w in a if xd(w) == 0}) = L.prob_mono(h, me, m2, g2)
    t1: P({w for w in a if xu(w) == 0}) <= 1 = L.prob_le_1(h, m1)
    t2: P({w for w in a if xd(w) == 0}) <= 1 = L.prob_le_1(h, m2)
    q1: P({w for w in a if xu(w) == 0}) == 1 = linarith(s1, t1, z)
    q2: P({w for w in a if xd(w) == 0}) == 1 = linarith(s2, t2, z)
    u: expect_pos(M, P, lambda w: xu(w), 0) = L.expect_pos_null(h, r1, c1, q1)
    d: expect_pos(M, P, lambda w: xd(w), 0) = L.expect_pos_null(h, r2, c2, q2)
    r: has_expect(M, P, X, real(0) - real(0)) = L.expect_difference(h, r1, r2, c1, c2, u, d, c3)
    e: real(0) - real(0) == 0 = ring
    return by(e, r)


@theorem(theory="probability")
def expect_sub(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Y: Fn[a, real], p: real, q: real):
    x, y = given(has_expect(M, P, X, p), has_expect(M, P, Y, q))
    show(has_expect(M, P, lambda w: X(w) - Y(w), p - q))
    n: has_expect(M, P, lambda w: -real(1) * Y(w), -real(1) * q) = L.expect_scale(y)
    s: has_expect(M, P, lambda w: X(w) + -real(1) * Y(w), p + -real(1) * q) = L.expect_add(x, n)
    for w in a:
        e: X(w) + -real(1) * Y(w) == X(w) - Y(w) = ring
    v: p + -real(1) * q == p - q = ring
    return L.expect_same(s, e, v)


@theorem(theory="probability")
def rv_sub(M: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real]):
    s, x, y = given(sigma_algebra(M), random_var(M, X), random_var(M, Y))
    show(random_var(M, lambda w: X(w) - Y(w)))
    n: random_var(M, lambda w: -Y(w)) = L.rv_neg(s, y)
    r: random_var(M, lambda w: X(w) + -Y(w)) = L.rv_add(s, x, n)
    for w in a:
        e: X(w) + -Y(w) == X(w) - Y(w) = ring
    return L.rv_same(r, e)


@theorem(theory="probability")
def expect_ae_same(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Y: Fn[a, real], p: real):
    "Variables that are almost surely equal have the same expectation."
    x, y, z = given(has_expect(M, P, X, p), random_var(M, Y), P({w for w in a if X(w) == Y(w)}) == 1)
    show(has_expect(M, P, Y, p))
    h = L.expect_space(x)
    sg = L.prob_space_sigma(h)
    d: random_var(M, lambda w: Y(w) - X(w)) = L.rv_sub(sg, y, L.expect_rv(x))
    for w in a:
        i: (w in {w for w in a if X(w) == Y(w)}) == (X(w) == Y(w)) = L.member_collect
        j: (w in {w for w in a if Y(w) - X(w) == 0}) == (Y(w) - X(w) == 0) = L.member_collect
        k: (X(w) == Y(w)) == (Y(w) - X(w) == 0) = arith
        e: (w in {w for w in a if X(w) == Y(w)}) == (w in {w for w in a if Y(w) - X(w) == 0}) = by(auto, i, j, k)
    s: P({w for w in a if X(w) == Y(w)}) == P({w for w in a if Y(w) - X(w) == 0}) = L.prob_same(e)
    q: P({w for w in a if Y(w) - X(w) == 0}) == 1 = linarith(s, z)
    n: has_expect(M, P, lambda w: Y(w) - X(w), 0) = L.expect_null(h, d, q)
    r: has_expect(M, P, lambda w: X(w) + (Y(w) - X(w)), p + 0) = L.expect_add(x, n)
    for w in a:
        f: X(w) + (Y(w) - X(w)) == Y(w) = ring
    v: p + 0 == p = ring
    return L.expect_same(r, f, v)


@theorem(theory="probability")
def expect_zero_ae(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real]):
    "A nonnegative variable with expectation zero is almost surely zero."
    x, x0 = given(has_expect(M, P, X, 0), all(0 <= X(w) for w in a))
    show(P({w for w in a if X(w) == 0}) == 1)
    h = L.expect_space(x)
    sg = L.prob_space_sigma(h)
    xr = L.expect_rv(x)

    def level(n: nat):
        return {w for w in a if real(1) / (real(n) + 1) <= X(w)}

    for n in nat:
        m: level(n) in M = L.rv_ge(sg, xr)
        c: 0 < real(1) / (real(n) + 1) = L.small_inverse_pos
        c1: 0 <= real(1) / (real(n) + 1) = linarith(c)
        k: real(1) / (real(n) + 1) * P(level(n)) <= 0 = L.markov(x, x0, c1)
        g: 0 <= P(level(n)) = L.prob_nonneg(h, m)
        if 0 < P(level(n)):
            y: 0 < P(level(n))
            y1: 0 < real(1) / (real(n) + 1) * P(level(n)) = L.real_lt_mul(c, y)
            bad: False = linarith(k, y1)
        nl: ~(0 < P(level(n))) = auto
        z: P(level(n)) == 0 = by(arith, nl, g)
    c0: random_var(M, lambda w: real(0)) = L.rv_const(sg)
    me: {w for w in a if X(w) == 0} in M = L.event_rv_eq(sg, xr, c0)
    for w in a:
        i: (w in {w for w in a if ~(X(w) == 0)}) == ~(X(w) == 0) = L.member_collect
        z0: 0 <= X(w) = x0
        if ~(X(w) == 0):
            y: ~(X(w) == 0)
            p: 0 < X(w) = by(arith, y, z0)
            N, sm = choose(L.small_inverse(p))
            s1: real(1) / (real(N) + 1) < X(w) = sm(N)
            s2: real(1) / (real(N) + 1) <= X(w) = linarith(s1)
            i1: (w in level(N)) == (real(1) / (real(N) + 1) <= X(w)) = L.member_collect
            s3: w in level(N) = by(auto, i1, s2)
            one: any(w in level(n) for n in nat) = by(s3, witness=N)
        if any(w in level(n) for n in nat):
            hx: any(w in level(n) for n in nat)
            n, y2 = choose(hx)
            i1: (w in level(n)) == (real(1) / (real(n) + 1) <= X(w)) = L.member_collect
            s4: real(1) / (real(n) + 1) <= X(w) = by(auto, i1, y2)
            c: 0 < real(1) / (real(n) + 1) = L.small_inverse_pos
            two: ~(X(w) == 0) = by(arith, s4, c)
        u: (w in {w for w in a if ~(X(w) == 0)}) == any(w in level(n) for n in nat) = by(auto, i, one, two)
    r: P({w for w in a if ~(X(w) == 0)}) == 0 = L.prob_null_union(h, m, z, u)
    q: P({w for w in a if ~(X(w) == 0)}) == 1 - P({w for w in a if X(w) == 0}) = L.prob_one_not(h, me)
    return linarith(r, q)


# Monotone convergence and series.

@theorem(theory="probability")
def expect_monotone(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], p: Fn[nat, real], Y: Fn[a, real], m: real):
    "Monotone convergence for variables of any sign."
    h, i, l, q = given(all(has_expect(M, P, X(n), p(n)) for n in nat), all(all(X(n, w) <= X(Suc(n), w) for w in a) for n in nat),
                       all(seq_lim(lambda n: X(n, w), Y(w)) for w in a), seq_lim(p, m))
    show(has_expect(M, P, Y, m))
    x0: has_expect(M, P, X(0), p(0)) = h
    sp = L.expect_space(x0)
    sg = L.prob_space_sigma(sp)
    for w in a:
        for k in nat:
            j0: X(k, w) <= X(Suc(k), w) = i
        for n in nat:
            z: 0 <= n = linarith
            j1: X(0, w) <= X(n, w) = L.increasing_order(j0, z, u=lambda k: X(k, w))
    for n in nat:
        xn: has_expect(M, P, X(n), p(n)) = h
        d: has_expect(M, P, lambda w: X(n, w) - X(0, w), p(n) - p(0)) = L.expect_sub(xn, x0)
        dr: random_var(M, lambda w: X(n, w) - X(0, w)) = L.expect_rv(d)
        for w in a:
            j2: X(0, w) <= X(n, w) = j1
            j3: X(n, w) <= X(Suc(n), w) = i
            d0: 0 <= X(n, w) - X(0, w) = linarith(j2)
            d1: X(n, w) - X(0, w) <= X(Suc(n), w) - X(0, w) = linarith(j3)
        e: expect_pos(M, P, lambda w: X(n, w) - X(0, w), p(n) - p(0)) = L.pos_of_expect(d, d0)
    for w in a:
        lw: seq_lim(lambda n: X(n, w), Y(w)) = l
        l1: seq_lim(lambda n: X(n, w) + -X(0, w), Y(w) + -X(0, w)) = L.seq_lim_add(lw, L.seq_lim_const(c=-X(0, w)))
        for n in nat:
            s1: X(n, w) + -X(0, w) == X(n, w) - X(0, w) = ring
        s2: Y(w) + -X(0, w) == Y(w) - X(0, w) = ring
        l2: seq_lim(lambda n: X(n, w) - X(0, w), Y(w) - X(0, w)) = L.seq_lim_value(L.seq_lim_same(l1, s1), s2)
    q1: seq_lim(lambda n: p(n) + -p(0), m + -p(0)) = L.seq_lim_add(q, L.seq_lim_const(c=-p(0)))
    for n in nat:
        t1: p(n) + -p(0) == p(n) - p(0) = ring
    t2: m + -p(0) == m - p(0) = ring
    q2: seq_lim(lambda n: p(n) - p(0), m - p(0)) = L.seq_lim_value(L.seq_lim_same(q1, t1), t2)
    r: expect_pos(M, P, lambda w: Y(w) - X(0, w), m - p(0)) = L.expect_pos_monotone(sp, dr, d0, e, d1, l2, q2, X=lambda n, w: X(n, w) - X(0, w), p=lambda n: p(n) - p(0))
    lr: random_var(M, lambda w: Y(w) - X(0, w)) = L.rv_limit(sg, dr, l2, X=lambda n, w: X(n, w) - X(0, w))
    for w in a:
        lw: seq_lim(lambda n: X(n, w), Y(w)) = l
        for k in nat:
            j4: X(k, w) <= X(Suc(k), w) = i
        y0: X(0, w) <= Y(w) = L.increasing_le_limit(lw, j4, u=lambda k: X(k, w), n=0)
        y1: 0 <= Y(w) - X(0, w) = linarith(y0)
        f: Y(w) - X(0, w) + X(0, w) == Y(w) = ring
    r1: has_expect(M, P, lambda w: Y(w) - X(0, w), m - p(0)) = L.expect_of_pos(sp, lr, y1, r)
    r2: has_expect(M, P, lambda w: Y(w) - X(0, w) + X(0, w), m - p(0) + p(0)) = L.expect_add(r1, x0)
    v: m - p(0) + p(0) == m = ring
    return L.expect_same(r2, f, v)


# Restrictions, absolute values, monotone functions and products.

@theorem(theory="probability")
def rv_restrict(M: Set[Set[a]], A: Set[a], X: Fn[a, real]):
    s, m, x = given(sigma_algebra(M), A in M, random_var(M, X))
    show(random_var(M, lambda w: X(w) if w in A else 0))
    m0: {w for w in a if w in A} in M = L.event_member(m)
    m1: {w for w in a if ~(w in A)} in M = L.event_not(s, m0)
    for d in real:
        x1: {w for w in a if X(w) <= d} in M = L.rv_le(x)
        c1: {w for w in a if 0 <= d} in M = L.event_const(s)
        e: {w for w in a if (w in A and X(w) <= d) or (~(w in A) and 0 <= d)} in M = L.event_or(s, L.event_and(s, m0, x1), L.event_and(s, m1, c1))
        for w in a:
            if w in A:
                y: w in A
                v: (X(w) if w in A else real(0)) == X(w) = L.if_P(y)
                r: ((X(w) if w in A else 0) <= d) == (X(w) <= d) = by(arith, v)
                i: ((w in A and X(w) <= d) or (~(w in A) and 0 <= d)) == ((X(w) if w in A else 0) <= d) = by(auto, r, y)
            else:
                n: ~(w in A)
                v: (X(w) if w in A else real(0)) == 0 = L.if_not_P(n)
                r: ((X(w) if w in A else 0) <= d) == (0 <= d) = by(arith, v)
                i: ((w in A and X(w) <= d) or (~(w in A) and 0 <= d)) == ((X(w) if w in A else 0) <= d) = by(auto, r, n)
            j: ((w in A and X(w) <= d) or (~(w in A) and 0 <= d)) == ((X(w) if w in A else 0) <= d) = auto
        f: {w for w in a if (X(w) if w in A else 0) <= d} in M = L.event_same(e, j)
    return L.random_var_def


@theorem(theory="probability")
def rv_abs(M: Set[Set[a]], X: Fn[a, real]):
    s, x = given(sigma_algebra(M), random_var(M, X))
    show(random_var(M, lambda w: abs(X(w))))
    for d in real:
        e1: {w for w in a if -d <= X(w)} in M = L.rv_ge(s, x)
        e2: {w for w in a if X(w) <= d} in M = L.rv_le(x)
        e: {w for w in a if -d <= X(w) and X(w) <= d} in M = L.event_and(s, e1, e2)
        for w in a:
            i: (-d <= X(w) and X(w) <= d) == (abs(X(w)) <= d) = by(auto, L.real_abs_bounds(x=X(w), k=d))
        f: {w for w in a if abs(X(w)) <= d} in M = L.event_same(e, i)
    return L.random_var_def


@theorem(theory="probability")
def rv_increasing(M: Set[Set[a]], X: Fn[a, real], g: Fn[real, real]):
    "An increasing function of a random variable is a random variable."
    s, x, inc = given(sigma_algebra(M), random_var(M, X), all(all(implies(u <= v, g(u) <= g(v)) for v in real) for u in real))
    show(random_var(M, lambda w: g(X(w))))
    for d in real:
        for u in real:
            i: (u in {u for u in real if g(u) <= d}) == (g(u) <= d) = L.member_collect
        if all(g(u) <= d for u in real):
            every: all(g(u) <= d for u in real)
            c1: {w for w in a if True} in M = L.event_const(s)
            for w in a:
                e1: g(X(w)) <= d = every
                e2: True == (g(X(w)) <= d) = by(auto, e1)
            f: {w for w in a if g(X(w)) <= d} in M = L.event_same(c1, e2)
        else:
            na: ~all(g(u) <= d for u in real)
            if {u for u in real if g(u) <= d} == Set[real]():
                em: {u for u in real if g(u) <= d} == Set[real]()
                c1: {w for w in a if False} in M = L.event_const(s)
                for w in a:
                    if g(X(w)) <= d:
                        y: g(X(w)) <= d
                        y1: X(w) in {u for u in real if g(u) <= d} = by(auto, i(X(w)), y)
                        y2: X(w) in Set[real]() = by(em, y1)
                        y3: ~(X(w) in Set[real]()) = L.member_empty
                        bad: False = auto
                    e2: False == (g(X(w)) <= d) = auto
                f: {w for w in a if g(X(w)) <= d} in M = L.event_same(c1, e2)
            else:
                ne: ~({u for u in real if g(u) <= d} == Set[real]())
                ex: any(~(g(u) <= d) for u in real) = by(auto, L.not_all(P=lambda u: g(u) <= d), na)
                B, hb = choose(ex)
                for u in real:
                    if g(u) <= d:
                        y: g(u) <= d
                        if B <= u:
                            z: B <= u
                            z1: g(B) <= g(u) = inc
                            bad: False = linarith(y, z1, hb)
                        nb: ~(B <= u) = auto
                        ub: u <= B = arith(nb)
                    if u in {u for u in real if g(u) <= d}:
                        z2: u in {u for u in real if g(u) <= d}
                        z3: g(u) <= d = by(auto, i, z2)
                        ub2: u <= B = ub
                bd: any(all(implies(u in {u for u in real if g(u) <= d}, u <= b) for u in real) for b in real) = by(ub2, witness=B)
                t = L.sup(ne, bd)
                t1 = L.conjD1(t)
                t2 = L.conjD2(t)
                S = sup({u for u in real if g(u) <= d})
                for u in real:
                    if g(u) <= d:
                        y: g(u) <= d
                        y1: u in {u for u in real if g(u) <= d} = by(auto, i, y)
                        up: u <= S = by(t1, y1)
                    if u < S:
                        lt: u < S
                        if ~(g(u) <= d):
                            no: ~(g(u) <= d)
                            for v in real:
                                if v in {u for u in real if g(u) <= d}:
                                    z2: v in {u for u in real if g(u) <= d}
                                    z3: g(v) <= d = by(auto, i(v), z2)
                                    if u <= v:
                                        z4: u <= v
                                        z5: g(u) <= g(v) = inc
                                        bad: False = linarith(z3, z5, no)
                                    nb: ~(u <= v) = auto
                                    vb: v <= u = arith(nb)
                            le: S <= u = by(t2, vb)
                            bad: False = linarith(le, lt)
                        dn: g(u) <= d = auto
                if g(S) <= d:
                    at: g(S) <= d
                    c2: {w for w in a if X(w) <= S} in M = L.rv_le(x)
                    for w in a:
                        if X(w) <= S:
                            y: X(w) <= S
                            y1: g(X(w)) <= g(S) = inc
                            o1: g(X(w)) <= d = linarith(y1, at)
                        o2: implies(g(X(w)) <= d, X(w) <= S) = up(X(w))
                        e2: (X(w) <= S) == (g(X(w)) <= d) = by(auto, o1, o2)
                    f: {w for w in a if g(X(w)) <= d} in M = L.event_same(c2, e2)
                else:
                    at: ~(g(S) <= d)
                    c2: {w for w in a if X(w) < S} in M = L.rv_lt(s, x)
                    for w in a:
                        o1: implies(X(w) < S, g(X(w)) <= d) = dn(X(w))
                        if g(X(w)) <= d:
                            y: g(X(w)) <= d
                            y1: X(w) <= S = up
                            if X(w) == S:
                                q: X(w) == S
                                q1: g(S) <= d = by(q, y)
                                bad: False = auto
                            nq: ~(X(w) == S) = auto
                            o2: X(w) < S = by(arith, y1, nq)
                        e2: (X(w) < S) == (g(X(w)) <= d) = by(auto, o1, o2)
                    f: {w for w in a if g(X(w)) <= d} in M = L.event_same(c2, e2)
                f: {w for w in a if g(X(w)) <= d} in M = auto
            f: {w for w in a if g(X(w)) <= d} in M = auto
        f: {w for w in a if g(X(w)) <= d} in M = auto
    return L.random_var_def


@theorem(theory="probability")
def rv_square(M: Set[Set[a]], X: Fn[a, real]):
    s, x = given(sigma_algebra(M), random_var(M, X))
    show(random_var(M, lambda w: X(w) * X(w)))

    def g(u: real):
        return u * u if 0 <= u else real(0)

    for u in real:
        for v in real:
            if u <= v:
                le: u <= v
                if 0 <= u:
                    p: 0 <= u
                    q: 0 <= v = linarith(p, le)
                    g1: g(u) == u * u = L.if_P(p)
                    g2: g(v) == v * v = L.if_P(q)
                    m1: u * u <= u * v = L.real_le_lmul(p, le)
                    m2: v * u <= v * v = L.real_le_lmul(q, le)
                    m3: v * u == u * v = ring
                    r: g(u) <= g(v) = linarith(g1, g2, m1, m2, m3)
                else:
                    p: ~(0 <= u)
                    g1: g(u) == 0 = L.if_not_P(p)
                    if 0 <= v:
                        q: 0 <= v
                        g2: g(v) == v * v = L.if_P(q)
                        m1: 0 <= v * v = L.real_le_mul(q, q)
                        r: g(u) <= g(v) = linarith(g1, g2, m1)
                    else:
                        q: ~(0 <= v)
                        g2: g(v) == 0 = L.if_not_P(q)
                        r: g(u) <= g(v) = linarith(g1, g2)
                    r: g(u) <= g(v) = auto
                r: g(u) <= g(v) = auto
    ab: random_var(M, lambda w: abs(X(w))) = L.rv_abs(s, x)
    k: random_var(M, lambda w: g(abs(X(w)))) = L.rv_increasing(s, ab, r, g=g)
    for w in a:
        p: 0 <= abs(X(w)) = L.real_abs_pos
        g1: g(abs(X(w))) == abs(X(w)) * abs(X(w)) = L.if_P(p)
        if 0 <= X(w):
            y: 0 <= X(w)
            y1: abs(X(w)) == X(w) = by(arith, y)
            y2: abs(X(w)) * abs(X(w)) == X(w) * X(w) == X(w) * X(w) = by(y1, ring)
        else:
            y: ~(0 <= X(w))
            y1: abs(X(w)) == -X(w) = by(arith, y)
            y2: abs(X(w)) * abs(X(w)) == -X(w) * -X(w) == X(w) * X(w) = by(y1, ring)
        y3: abs(X(w)) * abs(X(w)) == X(w) * X(w) = auto
        e: g(abs(X(w))) == X(w) * X(w) = linarith(g1, y3)
    return L.rv_same(k, e)


@theorem(theory="probability")
def rv_mult(M: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real]):
    s, x, y = given(sigma_algebra(M), random_var(M, X), random_var(M, Y))
    show(random_var(M, lambda w: X(w) * Y(w)))
    p: random_var(M, lambda w: X(w) + Y(w)) = L.rv_add(s, x, y)
    m: random_var(M, lambda w: X(w) - Y(w)) = L.rv_sub(s, x, y)
    p2: random_var(M, lambda w: (X(w) + Y(w)) * (X(w) + Y(w))) = L.rv_square(s, p)
    m2: random_var(M, lambda w: (X(w) - Y(w)) * (X(w) - Y(w))) = L.rv_square(s, m)
    d: random_var(M, lambda w: (X(w) + Y(w)) * (X(w) + Y(w)) - (X(w) - Y(w)) * (X(w) - Y(w))) = L.rv_sub(s, p2, m2)
    q: random_var(M, lambda w: real(1) / 4 * ((X(w) + Y(w)) * (X(w) + Y(w)) - (X(w) - Y(w)) * (X(w) - Y(w)))) = L.rv_scale(s, d)
    for w in a:
        e: real(1) / 4 * ((X(w) + Y(w)) * (X(w) + Y(w)) - (X(w) - Y(w)) * (X(w) - Y(w))) == X(w) * Y(w) = ring
    return L.rv_same(q, e)


# Where a sequence of variables converges.

@theorem(theory="probability")
def seq_lim_cauchy(u: Fn[nat, real]):
    "A Cauchy sequence of reals converges."
    h = given(all(any(all(implies(N <= n, abs(u(n) - u(N)) <= real(1) / (real(k) + 1)) for n in nat) for N in nat) for k in nat))
    show(any(seq_lim(u, l) for l in real))

    def low(x: real):
        return any(all(implies(N <= n, x <= u(n)) for n in nat) for N in nat)

    for x in real:
        i: (x in {x for x in real if low(x)}) == low(x) = L.member_collect
    for k in nat:
        for N in nat:
            if all(implies(N <= n, abs(u(n) - u(N)) <= real(1) / (real(k) + 1)) for n in nat):
                near: all(implies(N <= n, abs(u(n) - u(N)) <= real(1) / (real(k) + 1)) for n in nat)
                for n in nat:
                    if N <= n:
                        c: abs(u(n) - u(N)) <= real(1) / (real(k) + 1) = near
                        c1: u(N) - real(1) / (real(k) + 1) <= u(n) = by(arith, c)
                c2: low(u(N) - real(1) / (real(k) + 1)) = by(c1, witness=N)
                below: u(N) - real(1) / (real(k) + 1) in {x for x in real if low(x)} = by(auto, i(u(N) - real(1) / (real(k) + 1)), c2)
                for x in real:
                    if x in {x for x in real if low(x)}:
                        y: x in {x for x in real if low(x)}
                        y1: low(x) = by(auto, i, y)
                        K, y2 = choose(y1)
                        o1: K <= N + K = linarith
                        o2: N <= N + K = linarith
                        y3: x <= u(N + K) = y2
                        y4: abs(u(N + K) - u(N)) <= real(1) / (real(k) + 1) = near
                        above: x <= u(N) + real(1) / (real(k) + 1) = by(arith, y3, y4)
                both = L.conjI(below, above)
    j, _ = choose(L.real_arch_simple(x=real(0)))
    ex0: any(all(implies(N <= n, abs(u(n) - u(N)) <= real(1) / (real(j) + 1)) for n in nat) for N in nat) = h
    N0, n0 = choose(ex0)
    b0: u(N0) - real(1) / (real(j) + 1) in {x for x in real if low(x)} and all(implies(x in {x for x in real if low(x)}, x <= u(N0) + real(1) / (real(j) + 1)) for x in real) = both
    b1 = L.conjD1(b0)
    b2 = L.conjD2(b0)
    bd: any(all(implies(x in {x for x in real if low(x)}, x <= b) for x in real) for b in real) = by(b2, witness=u(N0) + real(1) / (real(j) + 1))
    if {x for x in real if low(x)} == Set[real]():
        e: {x for x in real if low(x)} == Set[real]()
        m1: u(N0) - real(1) / (real(j) + 1) in Set[real]() = by(e, b1)
        m2: ~(u(N0) - real(1) / (real(j) + 1) in Set[real]()) = L.member_empty
        bad: False = auto
    ne: ~({x for x in real if low(x)} == Set[real]()) = auto
    t = L.sup(ne, bd)
    t1 = L.conjD1(t)
    t2 = L.conjD2(t)
    l = sup({x for x in real if low(x)})
    for d in real:
        if 0 < d:
            pos: 0 < d
            half: 0 < d / 2 = linarith(pos)
            k, sm = choose(L.small_inverse(half))
            sk: real(1) / (real(k) + 1) < d / 2 = sm(k)
            ex: any(all(implies(N <= n, abs(u(n) - u(N)) <= real(1) / (real(k) + 1)) for n in nat) for N in nat) = h
            N, near = choose(ex)
            z0: u(N) - real(1) / (real(k) + 1) in {x for x in real if low(x)} and all(implies(x in {x for x in real if low(x)}, x <= u(N) + real(1) / (real(k) + 1)) for x in real) = both
            z1 = L.conjD1(z0)
            z2 = L.conjD2(z0)
            z3: u(N) - real(1) / (real(k) + 1) <= l = by(t1, z1)
            z4: l <= u(N) + real(1) / (real(k) + 1) = by(t2, z2)
            for n in nat:
                if N <= n:
                    c: abs(u(n) - u(N)) <= real(1) / (real(k) + 1) = near
                    g: abs(u(n) - l) < d = by(arith, c, z3, z4, sk)
            _: any(all(implies(N <= n, abs(u(n) - l) < d) for n in nat) for N in nat) = by(g, witness=N)
    lim: seq_lim(u, l) = L.seq_lim_def
    return by(lim, witness=l)


@theorem(theory="probability")
def event_converges(M: Set[Set[a]], X: Fn[nat, a, real]):
    "The set where a sequence of random variables converges is an event."
    s, h = given(sigma_algebra(M), all(random_var(M, X(n)) for n in nat))
    show({w for w in a if any(seq_lim(lambda n: X(n, w), l) for l in real)} in M)
    for k in nat:
        for N in nat:
            for n in nat:
                xn: random_var(M, X(n)) = h
                xk: random_var(M, X(N)) = h
                d: random_var(M, lambda w: abs(X(n, w) - X(N, w))) = L.rv_abs(s, L.rv_sub(s, xn, xk))
                e0: {w for w in a if abs(X(n, w) - X(N, w)) <= real(1) / (real(k) + 1)} in M = L.rv_le(d)
                c0: {w for w in a if ~(N <= n)} in M = L.event_const(s)
                e1: {w for w in a if ~(N <= n) or abs(X(n, w) - X(N, w)) <= real(1) / (real(k) + 1)} in M = L.event_or(s, c0, e0)
            e2: {w for w in a if all(~(N <= n) or abs(X(n, w) - X(N, w)) <= real(1) / (real(k) + 1) for n in nat)} in M = L.event_all(s, e1)
        e3: {w for w in a if any(all(~(N <= n) or abs(X(n, w) - X(N, w)) <= real(1) / (real(k) + 1) for n in nat) for N in nat)} in M = L.event_ex(s, e2)
    e4: {w for w in a if all(any(all(~(N <= n) or abs(X(n, w) - X(N, w)) <= real(1) / (real(k) + 1) for n in nat) for N in nat) for k in nat)} in M = L.event_all(s, e3)
    for w in a:
        if all(any(all(~(N <= n) or abs(X(n, w) - X(N, w)) <= real(1) / (real(k) + 1) for n in nat) for N in nat) for k in nat):
            al: all(any(all(~(N <= n) or abs(X(n, w) - X(N, w)) <= real(1) / (real(k) + 1) for n in nat) for N in nat) for k in nat)
            for k in nat:
                ex: any(all(~(N <= n) or abs(X(n, w) - X(N, w)) <= real(1) / (real(k) + 1) for n in nat) for N in nat) = al
                N, near = choose(ex)
                for n in nat:
                    if N <= n:
                        o: N <= n
                        b: ~(N <= n) or abs(X(n, w) - X(N, w)) <= real(1) / (real(k) + 1) = near
                        b1: abs(X(n, w) - X(N, w)) <= real(1) / (real(k) + 1) = by(auto, b, o)
                c: any(all(implies(N <= n, abs(X(n, w) - X(N, w)) <= real(1) / (real(k) + 1)) for n in nat) for N in nat) = by(b1, witness=N)
            one: any(seq_lim(lambda n: X(n, w), l) for l in real) = L.seq_lim_cauchy(u=lambda n: X(n, w))
        if any(seq_lim(lambda n: X(n, w), l) for l in real):
            hl: any(seq_lim(lambda n: X(n, w), l) for l in real)
            l, lw = choose(hl)
            for k in nat:
                p: 0 < real(1) / (real(k) + 1) = L.small_inverse_pos
                q: 0 < real(1) / (real(k) + 1) / 2 = linarith(p)
                N, near = choose(L.seq_lim_near(lw, q))
                r: N <= N = linarith
                b0: abs(X(N, w) - l) < real(1) / (real(k) + 1) / 2 = near
                for n in nat:
                    if N <= n:
                        b: abs(X(n, w) - l) < real(1) / (real(k) + 1) / 2 = near
                        b1: abs(X(n, w) - X(N, w)) <= real(1) / (real(k) + 1) = by(arith, b, b0)
                    b2: ~(N <= n) or abs(X(n, w) - X(N, w)) <= real(1) / (real(k) + 1) = auto
                two: any(all(~(N <= n) or abs(X(n, w) - X(N, w)) <= real(1) / (real(k) + 1) for n in nat) for N in nat) = by(b2, witness=N)
        j: all(any(all(~(N <= n) or abs(X(n, w) - X(N, w)) <= real(1) / (real(k) + 1) for n in nat) for N in nat) for k in nat) == any(seq_lim(lambda n: X(n, w), l) for l in real) = L.iffI
    return L.event_same(e4, j)


# Series of variables and dominated convergence.

@theorem(theory="probability")
def prob_diverges(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], p: Fn[nat, real], l: real):
    "An increasing sequence of variables with bounded expectations converges almost surely."
    h, i, q = given(all(has_expect(M, P, X(n), p(n)) for n in nat), all(all(X(n, w) <= X(Suc(n), w) for w in a) for n in nat), seq_lim(p, l))
    show(P({w for w in a if any(seq_lim(lambda n: X(n, w), b) for b in real)}) == 1)
    x0: has_expect(M, P, X(0), p(0)) = h
    sp = L.expect_space(x0)
    sg = L.prob_space_sigma(sp)
    for n in nat:
        xn: has_expect(M, P, X(n), p(n)) = h
        rn: random_var(M, X(n)) = L.expect_rv(xn)
    cm: {w for w in a if any(seq_lim(lambda n: X(n, w), b) for b in real)} in M = L.event_converges(sg, rn)
    for w in a:
        for k in nat:
            j0: X(k, w) <= X(Suc(k), w) = i
        for n in nat:
            z: 0 <= n = linarith
            j1: X(0, w) <= X(n, w) = L.increasing_order(j0, z, u=lambda k: X(k, w))
    for n in nat:
        e1: has_expect(M, P, X(Suc(n)), p(Suc(n))) = h
        xn: has_expect(M, P, X(n), p(n)) = h
        for w in a:
            j2: X(n, w) <= X(Suc(n), w) = i
        s1: p(n) <= p(Suc(n)) = L.expect_mono(xn, e1, j2)
    for n in nat:
        s2: p(n) <= l = L.increasing_le_limit(q, s1)
    B = l - p(0)

    def far(k: nat, n: nat):
        return {w for w in a if real(k) <= X(n, w) - X(0, w)}

    N = {w for w in a if ~any(seq_lim(lambda n: X(n, w), b) for b in real)}
    nm: N in M = L.event_not(sg, cm)
    for k in nat:
        k0: 0 <= real(k) = L.real_pos
        for n in nat:
            xn: has_expect(M, P, X(n), p(n)) = h
            d: has_expect(M, P, lambda w: X(n, w) - X(0, w), p(n) - p(0)) = L.expect_sub(xn, x0)
            for w in a:
                j3: X(0, w) <= X(n, w) = j1
                d0: 0 <= X(n, w) - X(0, w) = linarith(j3)
            fm: far(k, n) in M = L.rv_ge(sg, L.expect_rv(d))
            mk: real(k) * P(far(k, n)) <= p(n) - p(0) = L.markov(d, d0, k0)
            mb: real(k) * P(far(k, n)) <= B = linarith(mk, s2(n))
        for n in nat:
            for w in a:
                m1: (w in far(k, n)) == (real(k) <= X(n, w) - X(0, w)) = L.member_collect
                m2: (w in far(k, Suc(n))) == (real(k) <= X(Suc(n), w) - X(0, w)) = L.member_collect
                if w in far(k, n):
                    y: w in far(k, n)
                    y1: real(k) <= X(n, w) - X(0, w) = by(auto, m1, y)
                    y2: X(n, w) <= X(Suc(n), w) = i
                    y3: real(k) <= X(Suc(n), w) - X(0, w) = linarith(y1, y2)
                    y4: w in far(k, Suc(n)) = by(auto, m2, y3)
            fu: {w for w in a if w in far(k, n)} in M = L.event_member(fm(n))
        um: {w for w in a if any(w in far(k, n) for n in nat)} in M = L.event_ex(sg, fu)
        for w in a:
            c0: (w in {w for w in a if any(w in far(k, n) for n in nat)}) == any(w in far(k, n) for n in nat) = L.member_collect
        li: seq_lim(lambda n: P(far(k, n)), P({w for w in a if any(w in far(k, n) for n in nat)})) = L.prob_increasing(sp, fm, y4, c0)
        l2: seq_lim(lambda n: real(k) * P(far(k, n)), real(k) * P({w for w in a if any(w in far(k, n) for n in nat)})) = L.seq_lim_scale(li)
        lb: real(k) * P({w for w in a if any(w in far(k, n) for n in nat)}) <= B = L.seq_lim_le(l2, L.seq_lim_const(c=B), mb)
        for w in a:
            nn: (w in N) == ~any(seq_lim(lambda n: X(n, w), b) for b in real) = L.member_collect
            if w in N:
                y: w in N
                y1: ~any(seq_lim(lambda n: X(n, w), b) for b in real) = by(auto, nn, y)
                if ~any(w in far(k, n) for n in nat):
                    no: ~any(w in far(k, n) for n in nat)
                    for n in nat:
                        m1: (w in far(k, n)) == (real(k) <= X(n, w) - X(0, w)) = L.member_collect
                        if real(k) <= X(n, w) - X(0, w):
                            g: real(k) <= X(n, w) - X(0, w)
                            g1: w in far(k, n) = by(auto, m1, g)
                            g2: any(w in far(k, n) for n in nat) = by(g1, witness=n)
                            bad: False = auto
                        ng: ~(real(k) <= X(n, w) - X(0, w)) = auto
                        ub: X(n, w) <= real(k) + X(0, w) = arith(ng)
                    for n in nat:
                        j5: X(n, w) <= X(Suc(n), w) = i
                    ex: any(seq_lim(lambda n: X(n, w), b) and b <= real(k) + X(0, w) for b in real) = L.seq_lim_increasing(j5, ub, u=lambda n: X(n, w))
                    b, hb = choose(ex)
                    b1: seq_lim(lambda n: X(n, w), b) = L.conjD1(hb)
                    b2: any(seq_lim(lambda n: X(n, w), b) for b in real) = by(b1, witness=b)
                    bad: False = auto
                g3: any(w in far(k, n) for n in nat) = auto
                g4: w in {w for w in a if any(w in far(k, n) for n in nat)} = by(auto, c0, g3)
        le: P(N) <= P({w for w in a if any(w in far(k, n) for n in nat)}) = L.prob_mono(sp, nm, um, g4)
        le2: real(k) * P(N) <= real(k) * P({w for w in a if any(w in far(k, n) for n in nat)}) = L.real_le_lmul(k0, le)
        fin: real(k) * P(N) <= B = linarith(le2, lb)
    n0: 0 <= P(N) = L.prob_nonneg(sp, nm)
    if 0 < P(N):
        y: 0 < P(N)
        ar: all(any(b < real(k) * P(N) for k in nat) for b in real) = L.real_arch(y)
        ar1: any(B < real(k) * P(N) for k in nat) = ar
        k, hk = choose(ar1)
        f1: real(k) * P(N) <= B = fin
        bad: False = linarith(hk, f1)
    nz: ~(0 < P(N)) = auto
    z0: P(N) == 0 = by(arith, nz, n0)
    r: P(N) == 1 - P({w for w in a if any(seq_lim(lambda n: X(n, w), b) for b in real)}) = L.prob_one_not(sp, cm)
    return linarith(r, z0)


@theorem(theory="probability")
def beppo_levi(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], p: Fn[nat, real], l: real):
    "Beppo Levi: the almost sure limit exists and its expectation is the limit of the expectations."
    h, i, q = given(all(has_expect(M, P, X(n), p(n)) for n in nat), all(all(X(n, w) <= X(Suc(n), w) for w in a) for n in nat), seq_lim(p, l))
    show(any(has_expect(M, P, Y, l) and P({w for w in a if seq_lim(lambda n: X(n, w), Y(w))}) == 1 for Y in variables))
    x0: has_expect(M, P, X(0), p(0)) = h
    sp = L.expect_space(x0)
    sg = L.prob_space_sigma(sp)
    for n in nat:
        xn: has_expect(M, P, X(n), p(n)) = h
        rn: random_var(M, X(n)) = L.expect_rv(xn)
    C = {w for w in a if any(seq_lim(lambda n: X(n, w), b) for b in real)}
    cm: C in M = L.event_converges(sg, rn)
    one: P(C) == 1 = L.prob_diverges(h, i, q)

    def cut(n: nat, w: a):
        return X(n, w) if w in C else real(0)

    for n in nat:
        xn: has_expect(M, P, X(n), p(n)) = h
        r1: random_var(M, lambda w: cut(n, w)) = L.rv_restrict(sg, cm, rn(n))
        me: {w for w in a if X(n, w) == cut(n, w)} in M = L.event_rv_eq(sg, rn(n), r1)
        for w in a:
            m1: (w in {w for w in a if X(n, w) == cut(n, w)}) == (X(n, w) == cut(n, w)) = L.member_collect
            if w in C:
                y: w in C
                v: cut(n, w) == X(n, w) = L.if_P(y)
                v1: X(n, w) == cut(n, w) = linarith(v)
                v2: w in {w for w in a if X(n, w) == cut(n, w)} = by(auto, m1, v1)
        u1: P(C) <= P({w for w in a if X(n, w) == cut(n, w)}) = L.prob_mono(sp, cm, me, v2)
        u2: P({w for w in a if X(n, w) == cut(n, w)}) <= 1 = L.prob_le_1(sp, me)
        u3: P({w for w in a if X(n, w) == cut(n, w)}) == 1 = linarith(u1, u2, one)
        e: has_expect(M, P, lambda w: cut(n, w), p(n)) = L.expect_ae_same(xn, r1, u3)
        for w in a:
            if w in C:
                y: w in C
                v: cut(n, w) == X(n, w) = L.if_P(y)
                v1: cut(Suc(n), w) == X(Suc(n), w) = L.if_P(y)
                v2: X(n, w) <= X(Suc(n), w) = i
                g: cut(n, w) <= cut(Suc(n), w) = linarith(v, v1, v2)
            else:
                y: ~(w in C)
                v: cut(n, w) == 0 = L.if_not_P(y)
                v1: cut(Suc(n), w) == 0 = L.if_not_P(y)
                g: cut(n, w) <= cut(Suc(n), w) = linarith(v, v1)
            g1: cut(n, w) <= cut(Suc(n), w) = auto
    for w in a:
        mc: (w in C) == any(seq_lim(lambda n: X(n, w), b) for b in real) = L.member_collect
        if w in C:
            y: w in C
            ex: any(seq_lim(lambda n: X(n, w), b) for b in real) = by(auto, mc, y)
            b, hb = choose(ex)
            for n in nat:
                v: cut(n, w) == X(n, w) = L.if_P(y)
                v1: X(n, w) == cut(n, w) = linarith(v)
            t: seq_lim(lambda n: cut(n, w), b) = L.seq_lim_same(hb, v1)
            t1: any(seq_lim(lambda n: cut(n, w), b) for b in real) = by(t, witness=b)
        else:
            y: ~(w in C)
            c0: seq_lim(lambda n: real(0), real(0)) = L.seq_lim_const
            for n in nat:
                v: cut(n, w) == 0 = L.if_not_P(y)
                v1: real(0) == cut(n, w) = linarith(v)
            t: seq_lim(lambda n: cut(n, w), 0) = L.seq_lim_same(c0, v1)
            t1: any(seq_lim(lambda n: cut(n, w), b) for b in real) = by(t, witness=real(0))
        t2: any(seq_lim(lambda n: cut(n, w), b) for b in real) = auto
    ys: any(all(seq_lim(lambda n: cut(n, w), Y(w)) for w in a) for Y in variables) = by(L.skolem_thm, t2)
    Y, hy = choose(ys)
    r: has_expect(M, P, Y, l) = L.expect_monotone(e, g1, hy, q, X=lambda n, w: cut(n, w))
    for w in a:
        mc: (w in C) == any(seq_lim(lambda n: X(n, w), b) for b in real) = L.member_collect
        mz: (w in {w for w in a if seq_lim(lambda n: X(n, w), Y(w))}) == seq_lim(lambda n: X(n, w), Y(w)) = L.member_collect
        if w in C:
            y: w in C
            yw: seq_lim(lambda n: cut(n, w), Y(w)) = hy
            for n in nat:
                v: cut(n, w) == X(n, w) = L.if_P(y)
            f1: seq_lim(lambda n: X(n, w), Y(w)) = L.seq_lim_same(yw, v)
        if seq_lim(lambda n: X(n, w), Y(w)):
            y2: seq_lim(lambda n: X(n, w), Y(w))
            f2: any(seq_lim(lambda n: X(n, w), b) for b in real) = by(y2, witness=Y(w))
        eq: (w in C) == (w in {w for w in a if seq_lim(lambda n: X(n, w), Y(w))}) = by(auto, mc, mz, f1, f2)
    ps: P(C) == P({w for w in a if seq_lim(lambda n: X(n, w), Y(w))}) = L.prob_same(eq)
    pf: P({w for w in a if seq_lim(lambda n: X(n, w), Y(w))}) == 1 = linarith(ps, one)
    both = L.conjI(r, pf)
    return by(both, witness=Y)


@theorem(theory="probability")
def tail_sup(v: Fn[nat, real], n: nat, b: real):
    "The least upper bound of a sequence from the index ``n`` on."
    h = given(all(v(k) <= b for k in nat))
    show(any(all(implies(n <= k, v(k) <= s) for k in nat) and all(implies(all(implies(n <= k, v(k) <= c) for k in nat), s <= c) for c in real) for s in real))

    def value(x: real):
        return any(n <= k and x == v(k) for k in nat)

    for x in real:
        i: (x in {x for x in real if value(x)}) == value(x) = L.member_collect
        if x in {x for x in real if value(x)}:
            x1: x in {x for x in real if value(x)}
            ex: value(x) = by(auto, i, x1)
            k, hk = choose(ex)
            e = L.conjD2(hk)
            bk: v(k) <= b = h
            bx: x <= b = linarith(e, bk)
    for k in nat:
        if n <= k:
            o: n <= k
            r0: v(k) == v(k) = L.eq_refl
            r1 = L.conjI(o, r0)
            v0: value(v(k)) = by(r1, witness=k)
            v1: v(k) in {x for x in real if value(x)} = by(auto, i(v(k)), v0)
    bd: any(all(implies(x in {x for x in real if value(x)}, x <= b) for x in real) for b in real) = by(bx, witness=b)
    if {x for x in real if value(x)} == Set[real]():
        e: {x for x in real if value(x)} == Set[real]()
        o: n <= n = linarith
        v2: v(n) in {x for x in real if value(x)} = v1
        m1: v(n) in Set[real]() = by(e, v2)
        m2: ~(v(n) in Set[real]()) = L.member_empty
        bad: False = auto
    ne: ~({x for x in real if value(x)} == Set[real]()) = auto
    t = L.sup(ne, bd)
    t1 = L.conjD1(t)
    t2 = L.conjD2(t)
    for k in nat:
        if n <= k:
            o: n <= k
            v3: v(k) in {x for x in real if value(x)} = v1
            up: v(k) <= sup({x for x in real if value(x)}) = by(t1, v3)
    for c in real:
        if all(implies(n <= k, v(k) <= c) for k in nat):
            hc: all(implies(n <= k, v(k) <= c) for k in nat)
            for x in real:
                if x in {x for x in real if value(x)}:
                    x1: x in {x for x in real if value(x)}
                    ex: value(x) = by(auto, i, x1)
                    k, hk = choose(ex)
                    o = L.conjD1(hk)
                    e = L.conjD2(hk)
                    bk: v(k) <= c = hc
                    cx: x <= c = linarith(e, bk)
            least: sup({x for x in real if value(x)}) <= c = by(t2, cx)
    both = L.conjI(up, least)
    return by(both, witness=sup({x for x in real if value(x)}))


@theorem(theory="probability")
def dominated_convergence(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], p: Fn[nat, real], Y: Fn[a, real], q: real, Z: Fn[a, real]):
    "Lebesgue's dominated convergence theorem."
    h, y, d, l = given(all(has_expect(M, P, X(n), p(n)) for n in nat), has_expect(M, P, Y, q),
                       all(all(abs(X(n, w)) <= Y(w) for w in a) for n in nat), all(seq_lim(lambda n: X(n, w), Z(w)) for w in a))
    show(any(has_expect(M, P, Z, z) and seq_lim(p, z) for z in real))
    sp = L.expect_space(y)
    sg = L.prob_space_sigma(sp)
    for n in nat:
        xn: has_expect(M, P, X(n), p(n)) = h
        rn: random_var(M, X(n)) = L.expect_rv(xn)
    zr: random_var(M, Z) = L.rv_limit(sg, rn, l)
    for w in a:
        lw: seq_lim(lambda n: X(n, w), Z(w)) = l
        for n in nat:
            dn: abs(X(n, w)) <= Y(w) = d
            d1: X(n, w) <= Y(w) = by(arith, dn)
            d2: -Y(w) <= X(n, w) = by(arith, dn)
        z1: Z(w) <= Y(w) = L.seq_lim_le(lw, L.seq_lim_const(c=Y(w)), d1)
        z2: -Y(w) <= Z(w) = L.seq_lim_le(L.seq_lim_const(c=-Y(w)), lw, d2)
        zb = L.conjI(z1, z2)
    for w in a:
        zw: Z(w) <= Y(w) and -Y(w) <= Z(w) = zb
        zu: Z(w) <= Y(w) = L.conjD1(zw)
        zl: -Y(w) <= Z(w) = L.conjD2(zw)
    z, ez = choose(L.expect_dominated(zr, y, zl, zu))

    def gap(k: nat, w: a):
        return abs(X(k, w) - Z(w))

    for n in nat:
        for w in a:
            for k in nat:
                dn: abs(X(k, w)) <= Y(w) = d
                zw: Z(w) <= Y(w) and -Y(w) <= Z(w) = zb
                g1: gap(k, w) <= 2 * Y(w) = by(arith, dn, zw)
            s0: any(all(implies(n <= k, gap(k, w) <= s) for k in nat) and all(implies(all(implies(n <= k, gap(k, w) <= c) for k in nat), s <= c) for c in real) for s in real) = L.tail_sup(v=lambda k: gap(k, w))
        s1: any(all(all(implies(n <= k, gap(k, w) <= V(w)) for k in nat) and all(implies(all(implies(n <= k, gap(k, w) <= c) for k in nat), V(w) <= c) for c in real) for w in a) for V in variables) = by(L.skolem_thm, s0)
    s2: any(all(all(all(implies(n <= k, gap(k, w) <= W(n, w)) for k in nat) and all(implies(all(implies(n <= k, gap(k, w) <= c) for k in nat), W(n, w) <= c) for c in real) for w in a) for n in nat) for W in processes) = by(L.skolem_thm, s1)
    W, hw = choose(s2)
    for n in nat:
        for w in a:
            b0: all(implies(n <= k, gap(k, w) <= W(n, w)) for k in nat) and all(implies(all(implies(n <= k, gap(k, w) <= c) for k in nat), W(n, w) <= c) for c in real) = hw
            b1 = L.conjD1(b0)
    for n in nat:
        for w in a:
            b0: all(implies(n <= k, gap(k, w) <= W(n, w)) for k in nat) and all(implies(all(implies(n <= k, gap(k, w) <= c) for k in nat), W(n, w) <= c) for c in real) = hw
            b2 = L.conjD2(b0)
    for n in nat:
        for w in a:
            for k in nat:
                if n <= k:
                    o: n <= k
                    dn: abs(X(k, w)) <= Y(w) = d
                    zw: Z(w) <= Y(w) and -Y(w) <= Z(w) = zb
                    g1: gap(k, w) <= 2 * Y(w) = by(arith, dn, zw)
            b3: all(implies(all(implies(n <= k, gap(k, w) <= c) for k in nat), W(n, w) <= c) for c in real) = b2(n, w)
            wu: W(n, w) <= 2 * Y(w) = by(b3, g1)
    for n in nat:
        for w in a:
            o: n <= n = linarith
            b4: all(implies(n <= k, gap(k, w) <= W(n, w)) for k in nat) = b1(n, w)
            b5: gap(n, w) <= W(n, w) = b4
            b6: 0 <= gap(n, w) = L.real_abs_pos
            w0: 0 <= W(n, w) = linarith(b5, b6)
    for n in nat:
        for w in a:
            for k in nat:
                if Suc(n) <= k:
                    o: Suc(n) <= k
                    o1: n <= k = linarith(o)
                    b4: all(implies(n <= k, gap(k, w) <= W(n, w)) for k in nat) = b1(n, w)
                    b5: gap(k, w) <= W(n, w) = b4
            b3: all(implies(all(implies(Suc(n) <= k, gap(k, w) <= c) for k in nat), W(Suc(n), w) <= c) for c in real) = b2(Suc(n), w)
            wd: W(Suc(n), w) <= W(n, w) = by(b3, b5)
    for n in nat:
        for e in real:
            for k in nat:
                rk: random_var(M, X(k)) = rn
                gr: random_var(M, lambda w: gap(k, w)) = L.rv_abs(sg, L.rv_sub(sg, rk, zr))
                e0: {w for w in a if gap(k, w) <= e} in M = L.rv_le(gr)
                c0: {w for w in a if ~(n <= k)} in M = L.event_const(sg)
                e1: {w for w in a if ~(n <= k) or gap(k, w) <= e} in M = L.event_or(sg, c0, e0)
            e2: {w for w in a if all(~(n <= k) or gap(k, w) <= e for k in nat)} in M = L.event_all(sg, e1)
            for w in a:
                if all(~(n <= k) or gap(k, w) <= e for k in nat):
                    al: all(~(n <= k) or gap(k, w) <= e for k in nat)
                    for k in nat:
                        if n <= k:
                            o: n <= k
                            a1: ~(n <= k) or gap(k, w) <= e = al
                            a2: gap(k, w) <= e = by(auto, a1, o)
                    b3: all(implies(all(implies(n <= k, gap(k, w) <= c) for k in nat), W(n, w) <= c) for c in real) = b2(n, w)
                    one: W(n, w) <= e = by(b3, a2)
                if W(n, w) <= e:
                    le: W(n, w) <= e
                    for k in nat:
                        if n <= k:
                            o: n <= k
                            b4: all(implies(n <= k, gap(k, w) <= W(n, w)) for k in nat) = b1(n, w)
                            b5: gap(k, w) <= W(n, w) = b4
                            b6: gap(k, w) <= e = linarith(b5, le)
                        b7: ~(n <= k) or gap(k, w) <= e = auto
                    two: all(~(n <= k) or gap(k, w) <= e for k in nat) = b7
                j: all(~(n <= k) or gap(k, w) <= e for k in nat) == (W(n, w) <= e) = L.iffI
            f: {w for w in a if W(n, w) <= e} in M = L.event_same(e2, j)
        wr: random_var(M, W(n)) = L.random_var_def
    y2: has_expect(M, P, lambda w: 2 * Y(w), 2 * q) = L.expect_scale(y)
    for n in nat:
        for w in a:
            c1: 0 <= W(n, w) = w0
            c2: W(n, w) <= 2 * Y(w) = wu
            c3: -(2 * Y(w)) <= W(n, w) = linarith(c1, c2)
        we: any(has_expect(M, P, W(n), r) for r in real) = L.expect_dominated(wr(n), y2, c3, wu(n))
    rs: any(all(has_expect(M, P, W(n), r(n)) for n in nat) for r in coefficients) = by(L.skolem_thm, we)
    r, hr = choose(rs)
    for n in nat:
        r1: has_expect(M, P, W(n), r(n)) = hr
        r2: has_expect(M, P, lambda w: -real(1) * W(n, w), -real(1) * r(n)) = L.expect_scale(r1)
        for w in a:
            c2: W(Suc(n), w) <= W(n, w) = wd
            up: -real(1) * W(n, w) <= -real(1) * W(Suc(n), w) = linarith(c2)
    for n in nat:
        q1: has_expect(M, P, lambda w: -real(1) * W(n, w), -real(1) * r(n)) = r2
        q2: has_expect(M, P, lambda w: -real(1) * W(Suc(n), w), -real(1) * r(Suc(n))) = r2
        ri: -real(1) * r(n) <= -real(1) * r(Suc(n)) = L.expect_mono(q1, q2, up(n))
    for n in nat:
        q1: has_expect(M, P, W(n), r(n)) = hr
        q2: 0 <= r(n) = L.expect_nonneg(q1, w0(n))
        rb: -real(1) * r(n) <= 0 = linarith(q2)
    m, hm = choose(L.seq_lim_increasing(ri, rb, u=lambda n: -real(1) * r(n)))
    hm1: seq_lim(lambda n: -real(1) * r(n), m) = L.conjD1(hm)
    for w in a:
        lw: seq_lim(lambda n: X(n, w), Z(w)) = l
        for e in real:
            if 0 < e:
                pos: 0 < e
                half: 0 < e / 2 = linarith(pos)
                N, near = choose(L.seq_lim_near(lw, half))
                for n in nat:
                    if N <= n:
                        o: N <= n
                        for k in nat:
                            if n <= k:
                                o1: n <= k
                                o2: N <= k = linarith(o, o1)
                                t1: abs(X(k, w) - Z(w)) < e / 2 = near
                                t2: gap(k, w) <= e / 2 = linarith(t1)
                        b3: all(implies(all(implies(n <= k, gap(k, w) <= c) for k in nat), W(n, w) <= c) for c in real) = b2(n, w)
                        t3: W(n, w) <= e / 2 = by(b3, t2)
                        t4: 0 <= W(n, w) = w0
                        t5: abs(-real(1) * W(n, w) - 0) < e = by(arith, t3, t4, pos)
                _: any(all(implies(N <= n, abs(-real(1) * W(n, w) - 0) < e) for n in nat) for N in nat) = by(t5, witness=N)
        wl: seq_lim(lambda n: -real(1) * W(n, w), 0) = L.seq_lim_def
    lim0: has_expect(M, P, lambda w: real(0), m) = L.expect_monotone(r2, up, wl, hm1, X=lambda n, w: -real(1) * W(n, w), p=lambda n: -real(1) * r(n))
    zero: has_expect(M, P, lambda w: real(0), 0) = L.expect_const(sp)
    m0: m == 0 = L.expect_unique(lim0, zero)
    hm2: seq_lim(lambda n: -real(1) * r(n), 0) = L.seq_lim_value(hm1, m0)
    for n in nat:
        x1: has_expect(M, P, X(n), p(n)) = h
        x2: has_expect(M, P, W(n), r(n)) = hr
        x3: has_expect(M, P, lambda w: Z(w) + W(n, w), z + r(n)) = L.expect_add(ez, x2)
        x4: has_expect(M, P, lambda w: Z(w) - W(n, w), z - r(n)) = L.expect_sub(ez, x2)
        for w in a:
            o: n <= n = linarith
            b4: all(implies(n <= k, gap(k, w) <= W(n, w)) for k in nat) = b1(n, w)
            b5: abs(X(n, w) - Z(w)) <= W(n, w) = b4
            i1: X(n, w) <= Z(w) + W(n, w) = by(arith, b5)
            i2: Z(w) - W(n, w) <= X(n, w) = by(arith, b5)
            i3 = L.conjI(i1, i2)
        for w in a:
            i4: X(n, w) <= Z(w) + W(n, w) and Z(w) - W(n, w) <= X(n, w) = i3
            i5: X(n, w) <= Z(w) + W(n, w) = L.conjD1(i4)
        for w in a:
            i4: X(n, w) <= Z(w) + W(n, w) and Z(w) - W(n, w) <= X(n, w) = i3
            i6: Z(w) - W(n, w) <= X(n, w) = L.conjD2(i4)
        u1: p(n) <= z + r(n) = L.expect_mono(x1, x3, i5)
        u2: z - r(n) <= p(n) = L.expect_mono(x4, x1, i6)
        u3: abs(p(n) - z) <= r(n) = by(arith, u1, u2)
    for e in real:
        if 0 < e:
            pos: 0 < e
            N, near = choose(L.seq_lim_near(hm2, pos))
            for n in nat:
                if N <= n:
                    v1: abs(-real(1) * r(n) - 0) < e = near
                    v2: abs(p(n) - z) <= r(n) = u3
                    v3: abs(p(n) - z) < e = by(arith, v1, v2)
            _: any(all(implies(N <= n, abs(p(n) - z) < e) for n in nat) for N in nat) = by(v3, witness=N)
    pl: seq_lim(p, z) = L.seq_lim_def
    both = L.conjI(ez, pl)
    return by(both, witness=z)


# Fekete's lemma.

@theorem(theory="probability")
def prefix_bounded(u: Fn[nat, real], N: nat):
    show(any(all(implies(r < N, u(r) <= C) for r in nat) for C in real))
    match N:
        case 0:
            for r in nat:
                if r < 0:
                    y: r < 0
                    bad: False = linarith(y)
                a1: implies(r < 0, u(r) <= 0) = auto
            t: any(all(implies(r < 0, u(r) <= C) for r in nat) for C in real) = by(a1, witness=real(0))
        case Suc(k):
            ih: any(all(implies(r < k, u(r) <= C) for r in nat) for C in real) = prefix_bounded(u, k)
            C, h = choose(ih)
            for r in nat:
                if r < Suc(k):
                    y: r < Suc(k)
                    if k <= r:
                        y1: k <= r
                        e: r == k = linarith(y, y1)
                        f: u(r) == u(k) == u(k) = by(e, L.eq_refl)
                        g: u(r) <= max(C, u(k)) = arith(f)
                    else:
                        y1: ~(k <= r)
                        e: r < k = by(L.not_le, y1)
                        f: u(r) <= C = by(h, e)
                        g: u(r) <= max(C, u(k)) = arith(f)
                    g: u(r) <= max(C, u(k)) = auto
            t: any(all(implies(r < Suc(k), u(r) <= C) for r in nat) for C in real) = by(g, witness=max(C, u(k)))


@theorem(theory="probability")
def subadditive_blocks(u: Fn[nat, real], N: nat, q: nat, r: nat):
    s = given(subadditive(u))
    show(u(q * N + r) <= real(q) * u(N) + u(r))
    match q:
        case 0:
            e: 0 * N + r == r = ring
            e1: u(0 * N + r) == u(r) == u(r) = by(e, L.eq_refl)
            z: real(nat(0)) * u(N) == 0 * u(N) == 0 = by(L.real_zero_def, ring)
            t: u(0 * N + r) <= real(nat(0)) * u(N) + u(r) = linarith(e1, z)
        case Suc(k):
            ih: u(k * N + r) <= real(k) * u(N) + u(r) = subadditive_blocks(u, N, k, r)
            sk: Suc(k) == k + 1 = linarith
            e: Suc(k) * N + r == (k + 1) * N + r == N + (k * N + r) = by(sk, ring)
            d: all(all(u(m + n) <= u(m) + u(n) for n in nat) for m in nat) = L.subadditive_def(s)
            d1: u(N + (k * N + r)) <= u(N) + u(k * N + r) = d
            e1: u(Suc(k) * N + r) == u(N + (k * N + r)) == u(N + (k * N + r)) = by(e, L.eq_refl)
            rk: real(Suc(k)) * u(N) == real(k + 1) * u(N) == (real(k) + real(nat(1))) * u(N) == (real(k) + 1) * u(N) == real(k) * u(N) + u(N) = by(sk, L.real_of_nat_add, L.real_one_def, ring)
            t: u(Suc(k) * N + r) <= real(Suc(k)) * u(N) + u(r) = linarith(ih, d1, e1, rk)


@theorem(theory="probability")
def subadditive_line(u: Fn[nat, real], N: nat, s: real, B: real, n: nat):
    h, p, e, hb = given(subadditive(u), 0 < N, u(N) == real(N) * s, all(implies(r < N, u(r) <= B) for r in nat))
    show(u(n) <= real(n) * s + (B + real(N) * abs(s)))
    if N == 0:
        y: N == 0
        bad: False = linarith(p, y)
    n0: ~(N == 0) = auto
    ex: any(any(n == q * N + r and r < N for r in nat) for q in nat) = L.divmod_exist(n0)
    q, h1 = choose(ex)
    r, h2 = choose(h1)
    d = L.conjD1(h2)
    l = L.conjD2(h2)
    b: u(q * N + r) <= real(q) * u(N) + u(r) = subadditive_blocks(h)
    b0: u(n) == u(q * N + r) == u(q * N + r) = by(d, L.eq_refl)
    b1: u(r) <= B = by(hb, l)
    c1: real(q) * u(N) == real(q) * (real(N) * s) == real(q) * real(N) * s = by(e, ring)
    c2: real(n) == real(q * N + r) == real(q * N) + real(r) == real(q) * real(N) + real(r) = by(d, L.real_of_nat_add, L.real_of_nat_mul)
    c3: real(n) * s == (real(q) * real(N) + real(r)) * s == real(q) * real(N) * s + real(r) * s = by(c2, ring)
    l1: r <= N = linarith(l)
    r1: real(r) <= real(N) = by(L.real_of_nat_le, l1)
    r0: 0 <= real(r) = L.real_pos
    as0: 0 <= abs(s) + s = arith
    as1: 0 <= abs(s) = arith
    g0: 0 <= real(r) * (abs(s) + s) = L.real_le_mul(r0, as0)
    g1: 0 <= real(N) - real(r) = linarith(r1)
    g2: 0 <= (real(N) - real(r)) * abs(s) = L.real_le_mul(g1, as1)
    g3: real(r) * (abs(s) + s) == real(r) * abs(s) + real(r) * s = ring
    g4: (real(N) - real(r)) * abs(s) == real(N) * abs(s) - real(r) * abs(s) = ring
    t: u(n) <= real(n) * s + (B + real(N) * abs(s)) = linarith(b, b0, b1, c1, c3, g0, g2, g3, g4)


@theorem(theory="probability")
def subadditive_slope(u: Fn[nat, real], N: nat, s: real):
    "A subadditive sequence grows at most as fast as each of its rates."
    h, p, e = given(subadditive(u), 0 < N, u(N) == real(N) * s)
    show(any(all(u(n) <= real(n) * s + C for n in nat) for C in real))
    B, hb = choose(prefix_bounded(u=u, N=N))
    for n in nat:
        t: u(n) <= real(n) * s + (B + real(N) * abs(s)) = subadditive_line(h, p, e, hb)
    return by(t, witness=B + real(N) * abs(s))


@theorem(theory="probability")
def rate_index(n: nat):
    show(0 < real(Suc(n)))
    sm: Suc(n) == n + 1 = linarith
    rm: real(Suc(n)) == real(n + 1) == real(n) + real(nat(1)) == real(n) + 1 = by(sm, L.real_of_nat_add, L.real_one_def)
    z: 0 <= real(n) = L.real_pos
    return linarith(rm, z)


@theorem(theory="probability")
def rate_near(u: Fn[nat, real], l: real, s: real, C: real, e: real, K: nat, n: nat):
    lo, hc, hk, pos, hK, o = given(all(l <= u(Suc(n)) / real(Suc(n)) for n in nat), all(u(n) <= real(n) * s + C for n in nat), s < l + e / 2, 0 < e,
                                   abs(C) / (e / 2) <= real(K), Suc(K) <= n)
    show(abs(u(n) / real(n) - l) < e)
    m, hm = choose(L.less_eq_exist(o))
    sn: Suc(K + m) == n = linarith(hm)
    a1: l <= u(Suc(K + m)) / real(Suc(K + m)) = lo
    a2: l <= u(n) / real(n) = by(sn, a1)
    np0: 0 < real(Suc(K + m)) = rate_index
    np: 0 < real(n) = by(sn, np0)
    nz: ~(real(n) == 0) = arith(np)
    b1: u(n) <= real(n) * s + C = hc
    kn: K <= n = linarith(o)
    kr: real(K) <= real(n) = by(L.real_of_nat_le, kn)
    p2: 0 < e / 2 = linarith(pos)
    nz2: ~(e / 2 == 0) = arith(p2)
    c1: abs(C) / (e / 2) * (e / 2) == abs(C) = L.real_div_rmul(nz2)
    c2: 0 <= real(n) - abs(C) / (e / 2) = linarith(hK, kr)
    p3: 0 <= e / 2 = linarith(p2)
    c3: 0 <= (real(n) - abs(C) / (e / 2)) * (e / 2) = L.real_le_mul(c2, p3)
    c4: (real(n) - abs(C) / (e / 2)) * (e / 2) == real(n) * (e / 2) - abs(C) / (e / 2) * (e / 2) = ring
    c5: C <= abs(C) = arith
    c6: C <= real(n) * (e / 2) = linarith(c1, c3, c4, c5)
    d0: 0 < l + e / 2 - s = linarith(hk)
    d1: 0 < real(n) * (l + e / 2 - s) = L.real_lt_mul(np, d0)
    d2: real(n) * (l + e / 2 - s) == real(n) * l + real(n) * (e / 2) - real(n) * s = ring
    d3: real(n) * (e / 2) + real(n) * (e / 2) == real(n) * e = ring
    d4: u(n) < real(n) * l + real(n) * e = linarith(b1, c6, d1, d2, d3)
    q: u(n) / real(n) * real(n) == u(n) = L.real_div_rmul(nz)
    if l + e <= u(n) / real(n):
        y: l + e <= u(n) / real(n)
        y1: 0 <= u(n) / real(n) - (l + e) = linarith(y)
        y2: 0 <= real(n) = linarith(np)
        y3: 0 <= (u(n) / real(n) - (l + e)) * real(n) = L.real_le_mul(y1, y2)
        y4: (u(n) / real(n) - (l + e)) * real(n) == u(n) / real(n) * real(n) - (real(n) * l + real(n) * e) = ring
        bad: False = linarith(q, d4, y3, y4)
    f: ~(l + e <= u(n) / real(n)) = auto
    return arith(f, a2, pos)


@theorem(theory="probability")
def greatest_bound(v: Fn[nat, real], b: real):
    "The greatest lower bound of a sequence."
    h = given(all(b <= v(n) for n in nat))
    show(any(all(l <= v(n) for n in nat) and all(implies(0 < e, any(v(n) < l + e for n in nat)) for e in real) for l in real))

    def value(x: real):
        return any(x == -(v(n)) for n in nat)

    for x in real:
        i: (x in {x for x in real if value(x)}) == value(x) = L.member_collect
        if x in {x for x in real if value(x)}:
            x1: x in {x for x in real if value(x)}
            ex: value(x) = by(auto, i, x1)
            n, en = choose(ex)
            bn: b <= v(n) = h
            bx: x <= -b = linarith(en, bn)
    for n in nat:
        r0: -(v(n)) == -(v(n)) = L.eq_refl
        v0: value(-(v(n))) = by(r0, witness=n)
        v1: -(v(n)) in {x for x in real if value(x)} = by(auto, i(-(v(n))), v0)
    bd: any(all(implies(x in {x for x in real if value(x)}, x <= b) for x in real) for b in real) = by(bx, witness=-b)
    if {x for x in real if value(x)} == Set[real]():
        e: {x for x in real if value(x)} == Set[real]()
        v2: -(v(0)) in {x for x in real if value(x)} = v1
        m1: -(v(0)) in Set[real]() = by(e, v2)
        m2: ~(-(v(0)) in Set[real]()) = L.member_empty
        bad: False = auto
    ne: ~({x for x in real if value(x)} == Set[real]()) = auto
    t = L.sup(ne, bd)
    t1 = L.conjD1(t)
    t2 = L.conjD2(t)
    l = sup({x for x in real if value(x)})
    for n in nat:
        v3: -(v(n)) in {x for x in real if value(x)} = v1
        up: -(v(n)) <= l = by(t1, v3)
        lo: -l <= v(n) = linarith(up)
    for d in real:
        if 0 < d:
            pos: 0 < d
            if ~any(v(n) < -l + d for n in nat):
                no: ~any(v(n) < -l + d for n in nat)
                for x in real:
                    if x in {x for x in real if value(x)}:
                        x1: x in {x for x in real if value(x)}
                        ex: value(x) = by(auto, i, x1)
                        n, en = choose(ex)
                        if v(n) < -l + d:
                            lt: v(n) < -l + d
                            yes: any(v(n) < -l + d for n in nat) = by(lt, witness=n)
                            bad: False = auto
                        nl: ~(v(n) < -l + d) = auto
                        le: -l + d <= v(n) = arith(nl)
                        xle: x <= l - d = linarith(en, le)
                small: l <= l - d = by(t2, xle)
                bad: False = linarith(small, pos)
            ex2: any(v(n) < -l + d for n in nat) = auto
    both = L.conjI(lo, ex2)
    return by(both, witness=-l)


@theorem(theory="probability")
def fekete(u: Fn[nat, real]):
    "Fekete's lemma: a subadditive sequence with rates bounded below has a rate."
    h, hb = given(subadditive(u), any(all(b <= u(n) / real(n) for n in nat) for b in real))
    show(any(seq_lim(lambda n: u(n) / real(n), l) for l in real))
    b, h1 = choose(hb)
    for n in nat:
        b1: b <= u(Suc(n)) / real(Suc(n)) = h1

    def rate(n: nat):
        return u(Suc(n)) / real(Suc(n))

    l, hl = choose(greatest_bound(b1, v=rate))
    lo = L.conjD1(hl)
    near = L.conjD2(hl)
    for e in real:
        if 0 < e:
            pos: 0 < e
            pos2: 0 < e / 2 = linarith(pos)
            nx: any(u(Suc(n)) / real(Suc(n)) < l + e / 2 for n in nat) = by(near, pos2)
            k, hk = choose(nx)
            kp: 0 < Suc(k) = linarith
            rp: 0 < real(Suc(k)) = rate_index
            nz: ~(real(Suc(k)) == 0) = arith(rp)
            q: u(Suc(k)) / real(Suc(k)) * real(Suc(k)) == u(Suc(k)) = L.real_div_rmul(nz)
            q0: u(Suc(k)) / real(Suc(k)) * real(Suc(k)) == real(Suc(k)) * (u(Suc(k)) / real(Suc(k))) = ring
            q1: u(Suc(k)) == real(Suc(k)) * (u(Suc(k)) / real(Suc(k))) = linarith(q, q0)
            C, hc = choose(subadditive_slope(h, kp, q1))
            K, hK = choose(L.real_arch_simple(x=abs(C) / (e / 2)))
            for n in nat:
                if Suc(K) <= n:
                    o: Suc(K) <= n
                    r: abs(u(n) / real(n) - l) < e = rate_near(lo, hc, hk, pos, hK, o)
            _: any(all(implies(N <= n, abs(u(n) / real(n) - l) < e) for n in nat) for N in nat) = by(r, witness=Suc(K))
    s: seq_lim(lambda n: u(n) / real(n), l) = L.seq_lim_def
    return by(s, witness=l)


@theorem(theory="probability")
def borel_cantelli(M: Set[Set[a]], P: Fn[Set[a], real], A: Fn[nat, Set[a]], b: real):
    h, e, s = given(prob_space(M, P), all(A(n) in M for n in nat), all(psum(lambda i: P(A(i)), n) <= b for n in nat))
    show(P({x for x in a if all(any(N <= n and x in A(n) for n in nat) for N in nat)}) == 0)
    sg = L.prob_space_sigma(h)

    def u(i: nat):
        return P(A(i))

    for n in nat:
        q: A(n) in M = e
        u0: 0 <= u(n) = L.prob_nonneg(h, q)
    for n in nat:
        st: psum(u, Suc(n)) == psum(u, n) + u(n) = L.psum_def_2
        u1: psum(u, n) <= psum(u, Suc(n)) = linarith(st, u0(n))
    for n in nat:
        s1: psum(u, n) <= b = s
    l, hl = choose(L.seq_lim_increasing(u1, s1))
    lim: seq_lim(psum(u), l) = L.conjD1(hl)
    for n in nat:
        below: psum(u, n) <= l = L.increasing_le_limit(lim, u1)
    for N in nat:
        for n in nat:
            q: A(n) in M = e
            m0: {x for x in a if x in A(n)} in M = L.event_member(q)
            k0: {x for x in a if N <= n} in M = L.event_const(sg)
            k: {x for x in a if N <= n and x in A(n)} in M = L.event_and(sg, k0, m0)
        ex: {x for x in a if any(N <= n and x in A(n) for n in nat)} in M = L.event_ex(sg, k)
    C_in: {x for x in a if all(any(N <= n and x in A(n) for n in nat) for N in nat)} in M = L.event_all(sg, ex)
    for N in nat:

        def B(i: nat):
            return A(N + i)

        for i in nat:
            q: B(i) in M = e
        D_in: {x for x in a if any(N <= n and x in A(n) for n in nat)} in M = ex
        for w in a:
            i1: (w in {x for x in a if any(N <= n and x in A(n) for n in nat)}) == any(N <= n and w in A(n) for n in nat) = L.member_collect
            if any(N <= n and w in A(n) for n in nat):
                n, hn = choose(any(N <= n and w in A(n) for n in nat))
                n1: N <= n = L.conjD1(hn)
                n2: w in A(n) = L.conjD2(hn)
                ee: N + (n - N) == n = linarith(n1)
                w1: w in B(n - N) = by(ee, n2)
                ex2: any(w in B(i) for i in nat) = by(witness=n - N)
            if any(w in B(i) for i in nat):
                i, hi = choose(any(w in B(i) for i in nat))
                i0: N <= N + i = linarith
                i2 = L.conjI(i0, hi)
                ex3: any(N <= n and w in A(n) for n in nat) = by(i2, witness=N + i)
            back: any(N <= n and w in A(n) for n in nat) == any(w in B(i) for i in nat) = L.iffI
            mem: (w in {x for x in a if any(N <= n and x in A(n) for n in nat)}) == any(w in B(i) for i in nat) = by(auto, i1, back)
        for m in nat:
            c1: psum(lambda i: u(i) if i < N else P(B(i - N)), N + m) == psum(u, N) + psum(lambda i: P(B(i)), m) = L.psum_concat(v=lambda i: P(B(i)))
            for i in nat:
                if i < N + m:
                    if i < N:
                        lt: i < N
                        r: (u(i) if i < N else P(B(i - N))) == u(i) = L.if_P1(lt)
                    else:
                        ge: ~(i < N)
                        eq: N + (i - N) == i = linarith(ge)
                        r0: (u(i) if i < N else P(B(i - N))) == P(B(i - N)) = L.if_not_P(ge)
                        r2: u(N + (i - N)) == u(i) == u(i) = by(eq, L.eq_refl)
                        r1: P(B(i - N)) == u(i) = r2
                        r: (u(i) if i < N else P(B(i - N))) == u(i) = linarith(r0, r1)
                    rr: (u(i) if i < N else P(B(i - N))) == u(i) = auto
                rrr: implies(i < N + m, (u(i) if i < N else P(B(i - N))) == u(i)) = auto
            c2: psum(lambda i: u(i) if i < N else P(B(i - N)), N + m) == psum(u, N + m) = L.psum_cong(rrr, v=u)
            t: psum(lambda i: P(B(i)), m) <= l - psum(u, N) = linarith(c1, c2, below(N + m))
        ub: P({x for x in a if any(N <= n and x in A(n) for n in nat)}) <= l - psum(u, N) = L.prob_union_bound(h, q, mem, t)
        for w in a:
            j1: (w in {x for x in a if all(any(N <= n and x in A(n) for n in nat) for N in nat)}) == all(any(N <= n and w in A(n) for n in nat) for N in nat) = L.member_collect
            j2: (w in {x for x in a if any(N <= n and x in A(n) for n in nat)}) == any(N <= n and w in A(n) for n in nat) = L.member_collect
            if w in {x for x in a if all(any(N <= n and x in A(n) for n in nat) for N in nat)}:
                y: w in {x for x in a if all(any(N <= n and x in A(n) for n in nat) for N in nat)}
                y1: all(any(N <= n and w in A(n) for n in nat) for N in nat) = by(auto, j1, y)
                y2: any(N <= n and w in A(n) for n in nat) = y1
                sub: w in {x for x in a if any(N <= n and x in A(n) for n in nat)} = by(auto, j2, y2)
        le: P({x for x in a if all(any(N <= n and x in A(n) for n in nat) for N in nat)}) <= l - psum(u, N) = linarith(L.prob_mono(h, C_in, D_in, sub), ub)
    p0: 0 <= P({x for x in a if all(any(N <= n and x in A(n) for n in nat) for N in nat)}) = L.prob_nonneg(h, C_in)
    if 0 < P({x for x in a if all(any(N <= n and x in A(n) for n in nat) for N in nat)}):
        pos: 0 < P({x for x in a if all(any(N <= n and x in A(n) for n in nat) for N in nat)})
        N0, near = choose(L.seq_lim_near(lim, pos))
        k: abs(psum(u, N0) - l) < P({x for x in a if all(any(N <= n and x in A(n) for n in nat) for N in nat)}) = near(N0)
        bad: False = linarith(k, le(N0), below(N0))
    z: ~(0 < P({x for x in a if all(any(N <= n and x in A(n) for n in nat) for N in nat)})) = auto
    return linarith(z, p0)


@theorem(theory="probability")
def convex_weights(u: real, x: real, p: real, y: real, g0: real, g1: real, g2: real):
    q, k = given(u * (y - x) == y - p, (y - x) * g0 <= (y - x) * (u * g1 + (1 - u) * g2))
    show((y - x) * g0 <= (y - p) * g1 + (p - x) * g2)
    r1: (y - x) * (u * g1 + (1 - u) * g2) == u * (y - x) * g1 + ((y - x) - u * (y - x)) * g2 = ring
    z: u * (y - x) - (y - p) == 0 = linarith(q)
    zz: (u * (y - x) - (y - p)) * (g1 - g2) == 0 * (g1 - g2) == 0 = by(z, ring)
    r2: u * (y - x) * g1 + ((y - x) - u * (y - x)) * g2 == (y - p) * g1 + (p - x) * g2 + (u * (y - x) - (y - p)) * (g1 - g2) = ring
    return linarith(k, r1, r2, zz)


@theorem(theory="probability")
def convex_split(x: real, p: real, y: real, g0: real, g1: real, g2: real):
    show((y - x) * g1 - ((y - p) * g0 + (p - x) * g2) == (y - p) * (g1 - g0) - (p - x) * (g2 - g1))
    return ring


@theorem(theory="probability")
def cross_slopes(s1: real, s2: real, c: real, d: real, a1: real, a2: real):
    "``c / a1 <= d / a2`` from ``a2 * c <= a1 * d``, with the quotients named."
    h1, h2, k, p1, p2 = given(s1 * a1 == c, s2 * a2 == d, a2 * c <= a1 * d, 0 < a1, 0 < a2)
    show(s1 <= s2)
    if s2 < s1:
        lt: s2 < s1
        gap: 0 < s1 - s2 = linarith(lt)
        pr: 0 < a1 * a2 = L.real_lt_mul(p1, p2)
        m: 0 < a1 * a2 * (s1 - s2) = L.real_lt_mul(pr, gap)
        r: a1 * a2 * (s1 - s2) == a2 * (s1 * a1) - a1 * (s2 * a2) = ring
        z1: s1 * a1 - c == 0 = linarith(h1)
        z2: s2 * a2 - d == 0 = linarith(h2)
        zz1: a2 * (s1 * a1 - c) == a2 * 0 == 0 = by(z1, ring)
        zz2: a1 * (s2 * a2 - d) == a1 * 0 == 0 = by(z2, ring)
        r2: a2 * (s1 * a1) - a1 * (s2 * a2) == a2 * (s1 * a1 - c) - a1 * (s2 * a2 - d) + a2 * c - a1 * d = ring
        bad: False = linarith(m, r, r2, zz1, zz2, k)
    nn: ~(s2 < s1) = auto
    return arith(nn)


@theorem(theory="probability")
def convex_slopes(g: Fn[real, real], x: real, p: real, y: real):
    "The slopes of a convex function increase."
    c, lx, ly = given(all(all(all(all(implies(0 <= u, implies(0 <= v, implies(u + v == 1, g(u * x + v * y) <= u * g(x) + v * g(y)))) for v in real) for u in real) for y in real) for x in real), x < p, p < y)
    show((g(p) - g(x)) / (p - x) <= (g(y) - g(p)) / (y - p))
    d0: 0 < y - x = linarith(lx, ly)
    d1: 0 < p - x = linarith(lx)
    d2: 0 < y - p = linarith(ly)
    n0: ~(y - x == 0) = arith(d0)
    n1: ~(p - x == 0) = arith(d1)
    n2: ~(y - p == 0) = arith(d2)
    q: (y - p) / (y - x) * (y - x) == y - p = L.real_div_rmul(n0)
    u0: 0 < (y - p) / (y - x) = L.real_lt_div(d2, d0)
    if 1 - (y - p) / (y - x) < 0:
        neg: 0 < (y - p) / (y - x) - 1 = linarith
        m: 0 < ((y - p) / (y - x) - 1) * (y - x) = L.real_lt_mul(neg, d0)
        r: ((y - p) / (y - x) - 1) * (y - x) == (y - p) / (y - x) * (y - x) - (y - x) = ring
        bad: False = linarith(m, r, q, d1)
    nn: ~(1 - (y - p) / (y - x) < 0) = auto
    v0: 0 <= 1 - (y - p) / (y - x) = arith(nn)
    u0b: 0 <= (y - p) / (y - x) = linarith(u0)
    one: (y - p) / (y - x) + (1 - (y - p) / (y - x)) == 1 = ring
    k: g((y - p) / (y - x) * x + (1 - (y - p) / (y - x)) * y) <= (y - p) / (y - x) * g(x) + (1 - (y - p) / (y - x)) * g(y) = by(c, u0b, v0, one)
    pe0: (y - p) / (y - x) * x + (1 - (y - p) / (y - x)) * y == y - (y - p) / (y - x) * (y - x) = ring
    pe: (y - p) / (y - x) * x + (1 - (y - p) / (y - x)) * y == p = linarith(pe0, q)
    ga: g((y - p) / (y - x) * x + (1 - (y - p) / (y - x)) * y) == g(p) == g(p) = by(pe, L.eq_refl)
    k2: g(p) <= (y - p) / (y - x) * g(x) + (1 - (y - p) / (y - x)) * g(y) = linarith(k, ga)
    d0b: 0 <= y - x = linarith(d0)
    k3: (y - x) * g(p) <= (y - x) * ((y - p) / (y - x) * g(x) + (1 - (y - p) / (y - x)) * g(y)) = L.real_le_lmul(d0b, k2)
    k4: (y - x) * g(p) <= (y - p) * g(x) + (p - x) * g(y) = convex_weights(q, k3)
    s1: (g(p) - g(x)) / (p - x) * (p - x) == g(p) - g(x) = L.real_div_rmul(n1)
    s2: (g(y) - g(p)) / (y - p) * (y - p) == g(y) - g(p) = L.real_div_rmul(n2)
    k5: (y - p) * (g(p) - g(x)) <= (p - x) * (g(y) - g(p)) = linarith(k4, L.eq_refl(x=(y - x) * g(p)), convex_split(x, p, y, g(x), g(p), g(y)))
    return cross_slopes(s1, s2, k5, d1, d2)


@theorem(theory="probability")
def left_below_right(g: Fn[real, real], p: real, y: real):
    "Each slope to the left of ``p`` is below the slope to a point ``y`` on the right."
    c, ly = given(all(all(all(all(implies(0 <= u, implies(0 <= v, implies(u + v == 1, g(u * x + v * y1) <= u * g(x) + v * g(y1)))) for v in real) for u in real) for y1 in real) for x in real), p < y)
    show(all(implies(s in {s for s in real if any(x < p and s == (g(p) - g(x)) / (p - x) for x in real)}, s <= (g(y) - g(p)) / (y - p)) for s in real))
    for s in real:
        mem: (s in {s for s in real if any(x < p and s == (g(p) - g(x)) / (p - x) for x in real)}) == any(x < p and s == (g(p) - g(x)) / (p - x) for x in real) = L.member_collect
        if s in {s for s in real if any(x < p and s == (g(p) - g(x)) / (p - x) for x in real)}:
            y1: s in {s for s in real if any(x < p and s == (g(p) - g(x)) / (p - x) for x in real)}
            y2: any(x < p and s == (g(p) - g(x)) / (p - x) for x in real) = by(auto, mem, y1)
            x, hx = choose(y2)
            x1: x < p = L.conjD1(hx)
            x2: s == (g(p) - g(x)) / (p - x) = L.conjD2(hx)
            k = convex_slopes(c, x1, ly)
            bnd: s <= (g(y) - g(p)) / (y - p) = linarith(x2, k)
    return auto


@theorem(theory="probability")
def convex_support(g: Fn[real, real], p: real):
    "A convex function lies above a line through each of its points."
    c = given(all(all(all(all(implies(0 <= u, implies(0 <= v, implies(u + v == 1, g(u * x + v * y) <= u * g(x) + v * g(y)))) for v in real) for u in real) for y in real) for x in real))
    show(any(all(g(p) + m * (x - p) <= g(x) for x in real) for m in real))

    S = {s for s in real if any(x < p and s == (g(p) - g(x)) / (p - x) for x in real)}

    for s in real:
        mem: (s in S) == any(x < p and s == (g(p) - g(x)) / (p - x) for x in real) = L.member_collect
    x0: p - 1 < p = linarith
    for x in real:
        if x < p:
            lt: x < p
            c1: (g(p) - g(x)) / (p - x) == (g(p) - g(x)) / (p - x) = L.eq_refl
            c2 = L.conjI(lt, c1)
            ex: any(x1 < p and (g(p) - g(x)) / (p - x) == (g(p) - g(x1)) / (p - x1) for x1 in real) = by(c2, witness=x)
            inS: (g(p) - g(x)) / (p - x) in S = by(auto, mem((g(p) - g(x)) / (p - x)), ex)
    f0 = inS(p - 1)
    in0: (g(p) - g(p - 1)) / (p - (p - 1)) in S = by(f0, x0)
    if S == Set[real]():
        emp: S == Set[real]()
        gone: (g(p) - g(p - 1)) / (p - (p - 1)) in Set[real]() = by(emp, in0)
        out: ~((g(p) - g(p - 1)) / (p - (p - 1)) in Set[real]()) = L.member_empty
        bad: False = by(auto, gone, out)
    nonempty: ~(S == Set[real]()) = auto
    for x in real:
        if x < p:
            lt: x < p
            y1: p < p + 1 = linarith
            bb = left_below_right(c, y1)
            f1 = inS(x)
            xin: (g(p) - g(x)) / (p - x) in S = by(f1, lt)
            ub: any(all(implies(s in S, s <= b) for s in real) for b in real) = by(bb, witness=(g(p + 1) - g(p)) / (p + 1 - p))
            up: (g(p) - g(x)) / (p - x) <= sup(S) = L.element_le_sup(ub, xin)
            d1: 0 < p - x = linarith(lt)
            n1: ~(p - x == 0) = arith(d1)
            s1: (g(p) - g(x)) / (p - x) * (p - x) == g(p) - g(x) = L.real_div_rmul(n1)
            d2: 0 <= p - x = linarith(d1)
            m: (p - x) * ((g(p) - g(x)) / (p - x)) <= (p - x) * sup(S) = L.real_le_lmul(d2, up)
            r1: (p - x) * ((g(p) - g(x)) / (p - x)) == (g(p) - g(x)) / (p - x) * (p - x) = ring
            r2: (p - x) * sup(S) == -(sup(S) * (x - p)) = ring
            res: g(p) + sup(S) * (x - p) <= g(x) = linarith(m, r1, r2, s1)
        else:
            nl: ~(x < p)
            if x == p:
                eq: x == p
                r0: sup(S) * (p - p) == 0 = ring
                r1: g(p) + sup(S) * (p - p) <= g(p) = linarith(r0)
                z: x - p == 0 = linarith(eq)
                e1: sup(S) * (x - p) == sup(S) * 0 == 0 = by(z, ring)
                e2: g(x) == g(p) == g(p) = by(eq, L.eq_refl)
                res: g(p) + sup(S) * (x - p) <= g(x) = linarith(e1, e2)
            else:
                ne: ~(x == p)
                gt: p < x = arith(nl, ne)
                up: sup(S) <= (g(x) - g(p)) / (x - p) = L.real_sup_le(nonempty, left_below_right(c, gt))
                d1: 0 < x - p = linarith(gt)
                n1: ~(x - p == 0) = arith(d1)
                s1: (g(x) - g(p)) / (x - p) * (x - p) == g(x) - g(p) = L.real_div_rmul(n1)
                d2: 0 <= x - p = linarith(d1)
                m: (x - p) * sup(S) <= (x - p) * ((g(x) - g(p)) / (x - p)) = L.real_le_lmul(d2, up)
                r1: (x - p) * ((g(x) - g(p)) / (x - p)) == (g(x) - g(p)) / (x - p) * (x - p) = ring
                r2: (x - p) * sup(S) == sup(S) * (x - p) = ring
                res: g(p) + sup(S) * (x - p) <= g(x) = linarith(m, r1, r2, s1)
        done: g(p) + sup(S) * (x - p) <= g(x) = auto
    return by(done, witness=sup(S))


@theorem(theory="probability")
def jensen(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], g: Fn[real, real], p: real, q: real):
    c, hx, hg = given(all(all(all(all(implies(0 <= u, implies(0 <= v, implies(u + v == 1, g(u * x + v * y) <= u * g(x) + v * g(y)))) for v in real) for u in real) for y in real) for x in real),
                      has_expect(M, P, X, p), has_expect(M, P, lambda w: g(X(w)), q))
    show(g(p) <= q)
    m, line = choose(convex_support(g, p, c=c))
    sp = L.expect_space(hx)
    c1: has_expect(M, P, lambda w: g(p) - m * p, g(p) - m * p) = L.expect_const(sp)
    c2: has_expect(M, P, lambda w: m * X(w), m * p) = L.expect_scale(hx)
    c3: has_expect(M, P, lambda w: (g(p) - m * p) + m * X(w), (g(p) - m * p) + m * p) = L.expect_add(c1, c2)
    for w in a:
        l1: g(p) + m * (X(w) - p) <= g(X(w)) = line
        r: g(p) + m * (X(w) - p) == (g(p) - m * p) + m * X(w) = ring
        le: (g(p) - m * p) + m * X(w) <= g(X(w)) = linarith(l1, r)
    k: (g(p) - m * p) + m * p <= q = L.expect_mono(c3, hg, le)
    r: (g(p) - m * p) + m * p == g(p) = ring
    return linarith(k, r)


@theorem(theory="probability")
def expect_psum(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], p: Fn[nat, real], n: nat):
    h, e = given(prob_space(M, P), all(has_expect(M, P, X(i), p(i)) for i in nat))
    show(has_expect(M, P, lambda w: psum(lambda i: X(i, w), n), psum(p, n)))
    match n:
        case 0:
            z: has_expect(M, P, lambda w: real(0), 0) = L.expect_const(h)
            for w in a:
                z0: psum(lambda i: X(i, w), 0) == 0 = L.psum_def_1
                z1: real(0) == psum(lambda i: X(i, w), 0) = linarith(z0)
            z0: psum(p, 0) == 0 = L.psum_def_1
            z2: real(0) == psum(p, 0) = linarith(z0)
            r: has_expect(M, P, lambda w: psum(lambda i: X(i, w), 0), psum(p, 0)) = L.expect_same(z, z1, z2)
        case Suc(k):
            ih: has_expect(M, P, lambda w: psum(lambda i: X(i, w), k), psum(p, k)) = expect_psum(M, P, X, p, k)
            ek: has_expect(M, P, X(k), p(k)) = e
            s: has_expect(M, P, lambda w: psum(lambda i: X(i, w), k) + X(k, w), psum(p, k) + p(k)) = L.expect_add(ih, ek)
            for w in a:
                z0: psum(lambda i: X(i, w), Suc(k)) == psum(lambda i: X(i, w), k) + X(k, w) = L.psum_def_2
                z1: psum(lambda i: X(i, w), k) + X(k, w) == psum(lambda i: X(i, w), Suc(k)) = linarith(z0)
            z0: psum(p, Suc(k)) == psum(p, k) + p(k) = L.psum_def_2
            z2: psum(p, k) + p(k) == psum(p, Suc(k)) = linarith(z0)
            r: has_expect(M, P, lambda w: psum(lambda i: X(i, w), Suc(k)), psum(p, Suc(k))) = L.expect_same(s, z1, z2)


@theorem(theory="probability")
def filtration_sub(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], k: nat, A: Set[a]):
    h, e = given(filtration(M, F), A in F(k))
    show(A in M)
    u = L.conjD1(L.conjD2(L.conjD2(L.filtration_def(h))))
    return by(u, e)


@theorem(theory="probability")
def filtration_sigma(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], k: nat):
    h = given(filtration(M, F))
    show(sigma_algebra(F(k)))
    u = L.conjD1(L.conjD2(L.filtration_def(h)))
    return u


@theorem(theory="probability")
def filtration_later(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], k: nat, n: nat, A: Set[a]):
    h, e, l = given(filtration(M, F), A in F(k), k <= n)
    show(A in F(n))
    match n:
        case 0:
            z: k == 0 = linarith
            r: A in F(0) = by(z, e)
        case Suc(m):
            if k <= m:
                le: k <= m
                ih: A in F(m) = filtration_later(M, F, k, m, A)
                u = L.conjD2(L.conjD2(L.conjD2(L.filtration_def(h))))
                r: A in F(Suc(m)) = by(u, ih)
            else:
                no: ~(k <= m)
                eq: k == Suc(m) = linarith(no, l)
                r: A in F(Suc(m)) = by(eq, e)
            s: A in F(Suc(m)) = auto


@theorem(theory="probability")
def expect_restrict(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], p: real, A: Set[a]):
    "The expectation on an event."
    h, e = given(has_expect(M, P, X, p), A in M)
    show(any(has_expect(M, P, lambda w: X(w) if w in A else 0, r) for r in real))
    sp = L.expect_space(h)
    sg = L.prob_space_sigma(sp)
    x = L.expect_rv(h)

    def U(w: a):
        return X(w) if 0 <= X(w) else real(0)

    def V(w: a):
        return real(0) if 0 <= X(w) else -(X(w))

    parts = L.expect_parts(h)
    u0, hu = choose(parts)
    v0, hv = choose(hu)
    pu: expect_pos(M, P, lambda w: X(w) if 0 <= X(w) else 0, u0) = L.conjD1(hv)
    pv: expect_pos(M, P, lambda w: 0 if 0 <= X(w) else -(X(w)), v0) = L.conjD1(L.conjD2(hv))
    ru: random_var(M, U) = L.rv_up(sg, x)
    rv: random_var(M, V) = L.rv_down(sg, x)
    for w in a:
        k = L.part_bounds(x=X(w))
        b0: 0 <= U(w) = L.conjD1(L.conjD1(k))
    for w in a:
        k = L.part_bounds(x=X(w))
        c0: 0 <= V(w) = L.conjD2(L.conjD1(k))
    for w in a:
        k = L.part_bounds(x=X(w))
        d0: X(w) == U(w) - V(w) = L.conjD2(k)
    eu: has_expect(M, P, U, u0) = L.expect_of_pos(sp, ru, b0, pu)
    ev: has_expect(M, P, V, v0) = L.expect_of_pos(sp, rv, c0, pv)
    ru2: random_var(M, lambda w: U(w) if w in A else 0) = L.rv_restrict(sg, e, ru)
    rv2: random_var(M, lambda w: V(w) if w in A else 0) = L.rv_restrict(sg, e, rv)
    for w in a:
        b1: 0 <= U(w) = b0
        c1: 0 <= V(w) = c0
        if w in A:
            y: w in A
            i1: (U(w) if w in A else 0) == U(w) = L.if_P1(y)
            i2: (V(w) if w in A else 0) == V(w) = L.if_P1(y)
            a1: -(U(w)) <= (U(w) if w in A else 0) = linarith(i1, b1)
            a2: (U(w) if w in A else 0) <= U(w) = linarith(i1)
            a3: -(V(w)) <= (V(w) if w in A else 0) = linarith(i2, c1)
            a4: (V(w) if w in A else 0) <= V(w) = linarith(i2)
            r: (-(U(w)) <= (U(w) if w in A else 0) and (U(w) if w in A else 0) <= U(w)) and (-(V(w)) <= (V(w) if w in A else 0) and (V(w) if w in A else 0) <= V(w)) = L.conjI(L.conjI(a1, a2), L.conjI(a3, a4))
        else:
            n: ~(w in A)
            i1: (U(w) if w in A else 0) == 0 = L.if_not_P(n)
            i2: (V(w) if w in A else 0) == 0 = L.if_not_P(n)
            a1: -(U(w)) <= (U(w) if w in A else 0) = linarith(i1, b1)
            a2: (U(w) if w in A else 0) <= U(w) = linarith(i1, b1)
            a3: -(V(w)) <= (V(w) if w in A else 0) = linarith(i2, c1)
            a4: (V(w) if w in A else 0) <= V(w) = linarith(i2, c1)
            r: (-(U(w)) <= (U(w) if w in A else 0) and (U(w) if w in A else 0) <= U(w)) and (-(V(w)) <= (V(w) if w in A else 0) and (V(w) if w in A else 0) <= V(w)) = L.conjI(L.conjI(a1, a2), L.conjI(a3, a4))
        both: (-(U(w)) <= (U(w) if w in A else 0) and (U(w) if w in A else 0) <= U(w)) and (-(V(w)) <= (V(w) if w in A else 0) and (V(w) if w in A else 0) <= V(w)) = auto
    for w in a:
        k: (-(U(w)) <= (U(w) if w in A else 0) and (U(w) if w in A else 0) <= U(w)) and (-(V(w)) <= (V(w) if w in A else 0) and (V(w) if w in A else 0) <= V(w)) = both
        k1: (-(U(w)) <= (U(w) if w in A else 0) and (U(w) if w in A else 0) <= U(w)) = L.conjD1(k)
        l1: -(U(w)) <= (U(w) if w in A else 0) = L.conjD1(k1)
    for w in a:
        k: (-(U(w)) <= (U(w) if w in A else 0) and (U(w) if w in A else 0) <= U(w)) and (-(V(w)) <= (V(w) if w in A else 0) and (V(w) if w in A else 0) <= V(w)) = both
        k1: (-(U(w)) <= (U(w) if w in A else 0) and (U(w) if w in A else 0) <= U(w)) = L.conjD1(k)
        l2: (U(w) if w in A else 0) <= U(w) = L.conjD2(k1)
    for w in a:
        k: (-(U(w)) <= (U(w) if w in A else 0) and (U(w) if w in A else 0) <= U(w)) and (-(V(w)) <= (V(w) if w in A else 0) and (V(w) if w in A else 0) <= V(w)) = both
        k1: (-(V(w)) <= (V(w) if w in A else 0) and (V(w) if w in A else 0) <= V(w)) = L.conjD2(k)
        l3: -(V(w)) <= (V(w) if w in A else 0) = L.conjD1(k1)
    for w in a:
        k: (-(U(w)) <= (U(w) if w in A else 0) and (U(w) if w in A else 0) <= U(w)) and (-(V(w)) <= (V(w) if w in A else 0) and (V(w) if w in A else 0) <= V(w)) = both
        k1: (-(V(w)) <= (V(w) if w in A else 0) and (V(w) if w in A else 0) <= V(w)) = L.conjD2(k)
        l4: (V(w) if w in A else 0) <= V(w) = L.conjD2(k1)
    g1: any(has_expect(M, P, lambda w: U(w) if w in A else 0, z) for z in real) = L.expect_dominated(ru2, eu, l1, l2)
    g2: any(has_expect(M, P, lambda w: V(w) if w in A else 0, z) for z in real) = L.expect_dominated(rv2, ev, l3, l4)
    s, hs = choose(g1)
    t, ht = choose(g2)
    d: has_expect(M, P, lambda w: (U(w) if w in A else 0) - (V(w) if w in A else 0), s - t) = L.expect_sub(hs, ht)
    for w in a:
        d1: X(w) == U(w) - V(w) = d0
        if w in A:
            y: w in A
            i1: (U(w) if w in A else 0) == U(w) = L.if_P1(y)
            i2: (V(w) if w in A else 0) == V(w) = L.if_P1(y)
            i3: (X(w) if w in A else 0) == X(w) = L.if_P1(y)
            f: (U(w) if w in A else 0) - (V(w) if w in A else 0) == (X(w) if w in A else 0) = linarith(i1, i2, i3, d1)
        else:
            n: ~(w in A)
            i1: (U(w) if w in A else 0) == 0 = L.if_not_P(n)
            i2: (V(w) if w in A else 0) == 0 = L.if_not_P(n)
            i3: (X(w) if w in A else 0) == 0 = L.if_not_P(n)
            f: (U(w) if w in A else 0) - (V(w) if w in A else 0) == (X(w) if w in A else 0) = linarith(i1, i2, i3)
        ff: (U(w) if w in A else 0) - (V(w) if w in A else 0) == (X(w) if w in A else 0) = auto
    rr: s - t == s - t = L.eq_refl
    res: has_expect(M, P, lambda w: X(w) if w in A else 0, s - t) = L.expect_same(d, ff, rr)
    return by(res, witness=s - t)


@theorem(theory="probability")
def psum_stop(x: Fn[nat, real], t: nat, n: nat):
    "The increments of ``x`` from time ``t`` on add up to ``x n - x t``."
    show(psum(lambda k: x(Suc(k)) - x(k) if t <= k else real(0), n) == (x(n) - x(t) if t <= n else real(0)))
    match n:
        case 0:
            z: psum(lambda k: x(Suc(k)) - x(k) if t <= k else real(0), 0) == 0 = L.psum_def_1
            if t <= 0:
                y: t <= 0
                e: t == 0 = linarith(y)
                i: (x(0) - x(t) if t <= 0 else real(0)) == x(0) - x(t) = L.if_P1(y)
                e2: x(t) == x(0) == x(0) = by(e, L.eq_refl)
                r: psum(lambda k: x(Suc(k)) - x(k) if t <= k else real(0), 0) == (x(0) - x(t) if t <= 0 else real(0)) = linarith(z, i, e2)
            else:
                no: ~(t <= 0)
                i: (x(0) - x(t) if t <= 0 else real(0)) == 0 = L.if_not_P(no)
                r: psum(lambda k: x(Suc(k)) - x(k) if t <= k else real(0), 0) == (x(0) - x(t) if t <= 0 else real(0)) = linarith(z, i)
        case Suc(m):
            ih: psum(lambda k: x(Suc(k)) - x(k) if t <= k else real(0), m) == (x(m) - x(t) if t <= m else real(0)) = psum_stop(x, t, m)
            s: psum(lambda k: x(Suc(k)) - x(k) if t <= k else real(0), Suc(m)) == psum(lambda k: x(Suc(k)) - x(k) if t <= k else real(0), m) + (x(Suc(m)) - x(m) if t <= m else real(0)) = L.psum_def_2
            if t <= m:
                y: t <= m
                y2: t <= Suc(m) = linarith(y)
                i1: (x(m) - x(t) if t <= m else real(0)) == x(m) - x(t) = L.if_P1(y)
                i2: (x(Suc(m)) - x(m) if t <= m else real(0)) == x(Suc(m)) - x(m) = L.if_P1(y)
                i3: (x(Suc(m)) - x(t) if t <= Suc(m) else real(0)) == x(Suc(m)) - x(t) = L.if_P1(y2)
                r: psum(lambda k: x(Suc(k)) - x(k) if t <= k else real(0), Suc(m)) == (x(Suc(m)) - x(t) if t <= Suc(m) else real(0)) = linarith(s, ih, i1, i2, i3)
            else:
                no: ~(t <= m)
                i1: (x(m) - x(t) if t <= m else real(0)) == 0 = L.if_not_P(no)
                i2: (x(Suc(m)) - x(m) if t <= m else real(0)) == 0 = L.if_not_P(no)
                if t <= Suc(m):
                    y3: t <= Suc(m)
                    e: t == Suc(m) = linarith(no, y3)
                    e2: x(t) == x(Suc(m)) == x(Suc(m)) = by(e, L.eq_refl)
                    i3: (x(Suc(m)) - x(t) if t <= Suc(m) else real(0)) == x(Suc(m)) - x(t) = L.if_P1(y3)
                    r2: psum(lambda k: x(Suc(k)) - x(k) if t <= k else real(0), Suc(m)) == (x(Suc(m)) - x(t) if t <= Suc(m) else real(0)) = linarith(s, ih, i1, i2, i3, e2)
                else:
                    n3: ~(t <= Suc(m))
                    i3: (x(Suc(m)) - x(t) if t <= Suc(m) else real(0)) == 0 = L.if_not_P(n3)
                    r2: psum(lambda k: x(Suc(k)) - x(k) if t <= k else real(0), Suc(m)) == (x(Suc(m)) - x(t) if t <= Suc(m) else real(0)) = linarith(s, ih, i1, i2, i3)
                r: psum(lambda k: x(Suc(k)) - x(k) if t <= k else real(0), Suc(m)) == (x(Suc(m)) - x(t) if t <= Suc(m) else real(0)) = auto


@theorem(theory="probability")
def psum_first(Q: Fn[nat, bool], v: real, n: nat):
    "At most one index is the first one with ``Q``."
    show(psum(lambda k: v if Q(k) and ~any(m < k and Q(m) for m in nat) else real(0), n) == (v if any(m < n and Q(m) for m in nat) else real(0)))
    match n:
        case 0:
            z: psum(lambda k: v if Q(k) and ~any(m < k and Q(m) for m in nat) else real(0), 0) == 0 = L.psum_def_1
            if any(m < 0 and Q(m) for m in nat):
                ex: any(m < 0 and Q(m) for m in nat)
                m, hm = choose(ex)
                l: m < 0 = L.conjD1(hm)
                bad: False = linarith(l)
            no: ~any(m < 0 and Q(m) for m in nat) = auto
            i: (v if any(m < 0 and Q(m) for m in nat) else real(0)) == 0 = L.if_not_P(no)
            r: psum(lambda k: v if Q(k) and ~any(m < k and Q(m) for m in nat) else real(0), 0) == (v if any(m < 0 and Q(m) for m in nat) else real(0)) = linarith(z, i)
        case Suc(j):
            ih: psum(lambda k: v if Q(k) and ~any(m < k and Q(m) for m in nat) else real(0), j) == (v if any(m < j and Q(m) for m in nat) else real(0)) = psum_first(Q, v, j)
            s: psum(lambda k: v if Q(k) and ~any(m < k and Q(m) for m in nat) else real(0), Suc(j)) == psum(lambda k: v if Q(k) and ~any(m < k and Q(m) for m in nat) else real(0), j) + (v if Q(j) and ~any(m < j and Q(m) for m in nat) else real(0)) = L.psum_def_2
            if any(m < j and Q(m) for m in nat):
                ex: any(m < j and Q(m) for m in nat)
                m, hm = choose(ex)
                l: m < j = L.conjD1(hm)
                l2: m < Suc(j) = linarith(l)
                qm: Q(m) = L.conjD2(hm)
                ex2: any(m1 < Suc(j) and Q(m1) for m1 in nat) = by(L.conjI(l2, qm), witness=m)
                i1: (v if any(m < j and Q(m) for m in nat) else real(0)) == v = L.if_P1(ex)
                no: ~(Q(j) and ~any(m < j and Q(m) for m in nat)) = auto
                i2: (v if Q(j) and ~any(m < j and Q(m) for m in nat) else real(0)) == 0 = L.if_not_P(no)
                i3: (v if any(m < Suc(j) and Q(m) for m in nat) else real(0)) == v = L.if_P1(ex2)
                r: psum(lambda k: v if Q(k) and ~any(m < k and Q(m) for m in nat) else real(0), Suc(j)) == (v if any(m < Suc(j) and Q(m) for m in nat) else real(0)) = linarith(s, ih, i1, i2, i3)
            else:
                no: ~any(m < j and Q(m) for m in nat)
                i1: (v if any(m < j and Q(m) for m in nat) else real(0)) == 0 = L.if_not_P(no)
                if Q(j):
                    qj: Q(j)
                    y: Q(j) and ~any(m < j and Q(m) for m in nat) = L.conjI(qj, no)
                    i2: (v if Q(j) and ~any(m < j and Q(m) for m in nat) else real(0)) == v = L.if_P1(y)
                    lt: j < Suc(j) = linarith
                    ex2: any(m1 < Suc(j) and Q(m1) for m1 in nat) = by(L.conjI(lt, qj), witness=j)
                    i3: (v if any(m < Suc(j) and Q(m) for m in nat) else real(0)) == v = L.if_P1(ex2)
                    r2: psum(lambda k: v if Q(k) and ~any(m < k and Q(m) for m in nat) else real(0), Suc(j)) == (v if any(m < Suc(j) and Q(m) for m in nat) else real(0)) = linarith(s, ih, i1, i2, i3)
                else:
                    nq: ~Q(j)
                    n2: ~(Q(j) and ~any(m < j and Q(m) for m in nat)) = auto
                    i2: (v if Q(j) and ~any(m < j and Q(m) for m in nat) else real(0)) == 0 = L.if_not_P(n2)
                    if any(m < Suc(j) and Q(m) for m in nat):
                        ex3: any(m < Suc(j) and Q(m) for m in nat)
                        m, hm = choose(ex3)
                        l: m < Suc(j) = L.conjD1(hm)
                        qm: Q(m) = L.conjD2(hm)
                        if m < j:
                            lj: m < j
                            exj: any(m1 < j and Q(m1) for m1 in nat) = by(L.conjI(lj, qm), witness=m)
                            bad: False = auto
                        else:
                            nl: ~(m < j)
                            e: m == j = linarith(nl, l)
                            q2: Q(j) = by(e, qm)
                            bad: False = auto
                    n3: ~any(m < Suc(j) and Q(m) for m in nat) = auto
                    i3: (v if any(m < Suc(j) and Q(m) for m in nat) else real(0)) == 0 = L.if_not_P(n3)
                    r2: psum(lambda k: v if Q(k) and ~any(m < k and Q(m) for m in nat) else real(0), Suc(j)) == (v if any(m < Suc(j) and Q(m) for m in nat) else real(0)) = linarith(s, ih, i1, i2, i3)
                r: psum(lambda k: v if Q(k) and ~any(m < k and Q(m) for m in nat) else real(0), Suc(j)) == (v if any(m < Suc(j) and Q(m) for m in nat) else real(0)) = auto


@theorem(theory="probability")
def submart_later(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], A: Set[a], k: nat, n: nat, r: real):
    "A submartingale grows in expectation on each event of an earlier time."
    h, e, hr = given(submartingale(M, P, F, X), A in F(k), has_expect(M, P, lambda w: X(k, w) if w in A else 0, r))
    show(all(implies(k <= n, implies(has_expect(M, P, lambda w: X(n, w) if w in A else 0, s), r <= s)) for s in real))
    match n:
        case 0:
            for s in real:
                if k <= 0:
                    l: k <= 0
                    if has_expect(M, P, lambda w: X(0, w) if w in A else 0, s):
                        hs: has_expect(M, P, lambda w: X(0, w) if w in A else 0, s)
                        z: k == 0 = linarith(l)
                        z2: 0 == k = linarith(z)
                        for w in a:
                            q: (X(0, w) if w in A else 0) == (X(k, w) if w in A else 0) == (X(k, w) if w in A else 0) = by(z2, L.eq_refl)
                        rr: s == s = L.eq_refl
                        hsk: has_expect(M, P, lambda w: X(k, w) if w in A else 0, s) = L.expect_same(hs, q, rr)
                        u: r == s = L.expect_unique(hr, hsk)
                        res: r <= s = linarith(u)
        case Suc(m):
            ih: all(implies(k <= m, implies(has_expect(M, P, lambda w: X(m, w) if w in A else 0, s), r <= s)) for s in real) = submart_later(M, P, F, X, A, k, m, r)
            for s in real:
                if k <= Suc(m):
                    l: k <= Suc(m)
                    if has_expect(M, P, lambda w: X(Suc(m), w) if w in A else 0, s):
                        hs: has_expect(M, P, lambda w: X(Suc(m), w) if w in A else 0, s)
                        if k <= m:
                            le: k <= m
                            p0 = L.submartingale_def(h)
                            f: filtration(M, F) = L.conjD1(p0)
                            ex = L.conjD1(L.conjD2(L.conjD2(p0)))
                            step = L.conjD2(L.conjD2(L.conjD2(p0)))
                            exm: any(has_expect(M, P, X(m), z) for z in real) = ex
                            z, hz = choose(exm)
                            am: A in F(m) = filtration_later(f, e, le)
                            inM: A in M = filtration_sub(f, am)
                            g: any(has_expect(M, P, lambda w: X(m, w) if w in A else 0, t) for t in real) = expect_restrict(hz, inM)
                            u, hu = choose(g)
                            i0: r <= u = by(ih, le, hu)
                            st: u <= s = by(step, am, hu, hs)
                            res: r <= s = linarith(i0, st)
                        else:
                            no: ~(k <= m)
                            eq: k == Suc(m) = linarith(no, l)
                            z2: Suc(m) == k = linarith(eq)
                            for w in a:
                                q: (X(Suc(m), w) if w in A else 0) == (X(k, w) if w in A else 0) == (X(k, w) if w in A else 0) = by(z2, L.eq_refl)
                            rr: s == s = L.eq_refl
                            hsk: has_expect(M, P, lambda w: X(k, w) if w in A else 0, s) = L.expect_same(hs, q, rr)
                            u: r == s = L.expect_unique(hr, hsk)
                            res: r <= s = linarith(u)
                        fin: r <= s = auto


@theorem(theory="probability")
def doob_maximal(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], c: real, n: nat, p: real):
    h, x0, c0, hp = given(submartingale(M, P, F, X), all(all(0 <= X(k, w) for w in a) for k in nat), 0 <= c, has_expect(M, P, X(n), p))
    show(c * P({w for w in a if any(k <= n and c <= X(k, w) for k in nat)}) <= p)
    sp = L.expect_space(hp)
    sg = L.prob_space_sigma(sp)
    p0 = L.submartingale_def(h)
    f: filtration(M, F) = L.conjD1(p0)
    rvF = L.conjD1(L.conjD2(p0))
    exX = L.conjD1(L.conjD2(L.conjD2(p0)))

    def A(m: nat):
        return {w for w in a if c <= X(m, w)}

    def D(k: nat):
        return {w for w in a if w in A(k) and ~any(m < k and w in A(m) for m in nat)}

    for k in nat:
        fs: sigma_algebra(F(k)) = filtration_sigma(f)
        r: random_var(F(k), X(k)) = rvF
        am: A(k) in F(k) = L.rv_ge(fs, r)
    for k in nat:
        am2: A(k) in F(k) = am
        inM: A(k) in M = filtration_sub(f, am2)
    for k in nat:
        fs: sigma_algebra(F(k)) = filtration_sigma(f)
        for m in nat:
            if m < k:
                lt: m < k
                le: m <= k = linarith(lt)
                am2: A(m) in F(m) = am
                later: A(m) in F(k) = filtration_later(f, am2, le)
                mm: {w for w in a if w in A(m)} in F(k) = L.event_member(later)
                k0: {w for w in a if m < k} in F(k) = L.event_const(fs)
                both: {w for w in a if m < k and w in A(m)} in F(k) = L.event_and(fs, k0, mm)
            else:
                no: ~(m < k)
                k0: {w for w in a if False} in F(k) = L.event_const(fs)
                for w in a:
                    i: False == (m < k and w in A(m)) = auto
                both: {w for w in a if m < k and w in A(m)} in F(k) = L.event_same(k0, i)
            each: {w for w in a if m < k and w in A(m)} in F(k) = auto
        ex: {w for w in a if any(m < k and w in A(m) for m in nat)} in F(k) = L.event_ex(fs, each)
        nx: {w for w in a if ~any(m < k and w in A(m) for m in nat)} in F(k) = L.event_not(fs, ex)
        am3: A(k) in F(k) = am
        am4: {w for w in a if w in A(k)} in F(k) = L.event_member(am3)
        d: D(k) in F(k) = L.event_and(fs, am4, nx)
    for k in nat:
        dk: D(k) in F(k) = d
        dM: D(k) in M = filtration_sub(f, dk)
    for k in nat:
        dM2: D(k) in M = dM
        g: any(has_expect(M, P, lambda w: X(n, w) if w in D(k) else 0, s) for s in real) = expect_restrict(hp, dM2)
    sk: any(all(has_expect(M, P, lambda w: X(n, w) if w in D(k) else 0, s(k)) for k in nat) for s in coefficients) = by(L.skolem_thm, g)
    s, hs = choose(sk)
    for k in nat:
        if k <= n:
            kn: k <= n
            exk: any(has_expect(M, P, X(k), z) for z in real) = exX
            z, hz = choose(exk)
            dM2: D(k) in M = dM
            gr: any(has_expect(M, P, lambda w: X(k, w) if w in D(k) else 0, t) for t in real) = expect_restrict(hz, dM2)
            r, hr = choose(gr)
            dk: D(k) in F(k) = d
            later: all(implies(k <= n, implies(has_expect(M, P, lambda w: X(n, w) if w in D(k) else 0, t), r <= t)) for t in real) = submart_later(h, dk, hr)
            hsk: has_expect(M, P, lambda w: X(n, w) if w in D(k) else 0, s(k)) = hs
            le1: r <= s(k) = by(later, kn, hsk)
            ind: has_expect(M, P, lambda w: real(1) if w in D(k) else real(0), P(D(k))) = L.expect_indicator(sp, dM2)
            sc: has_expect(M, P, lambda w: c * (real(1) if w in D(k) else real(0)), c * P(D(k))) = L.expect_scale(ind)
            for w in a:
                if w in D(k):
                    y: w in D(k)
                    mc: (w in D(k)) == (w in A(k) and ~any(m < k and w in A(m) for m in nat)) = L.member_collect
                    mc2: w in A(k) and ~any(m < k and w in A(m) for m in nat) = by(auto, mc, y)
                    inA: w in A(k) = L.conjD1(mc2)
                    mc3: (w in A(k)) == (c <= X(k, w)) = L.member_collect
                    big: c <= X(k, w) = by(auto, mc3, inA)
                    i1: (real(1) if w in D(k) else real(0)) == 1 = L.if_P1(y)
                    i2: (X(k, w) if w in D(k) else 0) == X(k, w) = L.if_P1(y)
                    z0: c * (real(1) if w in D(k) else real(0)) == c * 1 == c = by(i1, ring)
                    q: c * (real(1) if w in D(k) else real(0)) <= (X(k, w) if w in D(k) else 0) = linarith(z0, i2, big)
                else:
                    no: ~(w in D(k))
                    i1: (real(1) if w in D(k) else real(0)) == 0 = L.if_not_P(no)
                    i2: (X(k, w) if w in D(k) else 0) == 0 = L.if_not_P(no)
                    z1: c * (real(1) if w in D(k) else real(0)) == c * 0 == 0 = by(i1, ring)
                    q: c * (real(1) if w in D(k) else real(0)) <= (X(k, w) if w in D(k) else 0) = linarith(z1, i2)
                qq: c * (real(1) if w in D(k) else real(0)) <= (X(k, w) if w in D(k) else 0) = auto
            le0: c * P(D(k)) <= r = L.expect_mono(sc, hr, qq)
            res: c * P(D(k)) <= s(k) = linarith(le0, le1)

    def u(i: nat):
        return c * P(D(i)) if i < Suc(n) else real(0)

    def v(i: nat):
        return s(i) if i < Suc(n) else real(0)

    for i in nat:
        if i < Suc(n):
            y: i < Suc(n)
            le: i <= n = linarith(y)
            i1: u(i) == c * P(D(i)) = L.if_P1(y)
            i2: v(i) == s(i) = L.if_P1(y)
            ck: c * P(D(i)) <= s(i) = res
            uv: u(i) <= v(i) = linarith(i1, i2, ck)
        else:
            no: ~(i < Suc(n))
            i1: u(i) == 0 = L.if_not_P(no)
            i2: v(i) == 0 = L.if_not_P(no)
            uv: u(i) <= v(i) = linarith(i1, i2)
        uvv: u(i) <= v(i) = auto
    m1: psum(u, Suc(n)) <= psum(v, Suc(n)) = L.psum_mono(uvv)
    for i in nat:
        if i < Suc(n):
            y: i < Suc(n)
            i2: v(i) == s(i) = L.if_P1(y)
            i1: u(i) == c * P(D(i)) = L.if_P1(y)
        eu: implies(i < Suc(n), u(i) == c * P(D(i))) = auto
    for i in nat:
        if i < Suc(n):
            y: i < Suc(n)
            i2: v(i) == s(i) = L.if_P1(y)
        ev: implies(i < Suc(n), v(i) == s(i)) = auto
    cu: psum(u, Suc(n)) == psum(lambda i: c * P(D(i)), Suc(n)) = L.psum_cong(eu)
    cv: psum(v, Suc(n)) == psum(s, Suc(n)) = L.psum_cong(ev)
    sc: psum(lambda i: c * P(D(i)), Suc(n)) == c * psum(lambda i: P(D(i)), Suc(n)) = L.psum_scale
    for m in nat:
        inM2: A(m) in M = inM
    ns: psum(lambda i: P(D(i)), Suc(n)) == P({w for w in a if any(m < Suc(n) and w in A(m) for m in nat)}) = L.prob_new_sum(sp, inM2)
    for k in nat:
        hsk: has_expect(M, P, lambda w: X(n, w) if w in D(k) else 0, s(k)) = hs

    def Y(i: nat, w: a):
        return X(n, w) if w in D(i) else real(0)

    total: has_expect(M, P, lambda w: psum(lambda i: Y(i, w), Suc(n)), psum(s, Suc(n))) = expect_psum(sp, hsk, X=Y)
    for w in a:
        for i in nat:
            mc: (w in D(i)) == (w in A(i) and ~any(m < i and w in A(m) for m in nat)) = L.member_collect
            if w in D(i):
                y: w in D(i)
                y2: w in A(i) and ~any(m < i and w in A(m) for m in nat) = by(auto, mc, y)
                i1: Y(i, w) == X(n, w) = L.if_P1(y)
                i2: (X(n, w) if w in A(i) and ~any(m < i and w in A(m) for m in nat) else real(0)) == X(n, w) = L.if_P1(y2)
                eq: Y(i, w) == (X(n, w) if w in A(i) and ~any(m < i and w in A(m) for m in nat) else real(0)) = linarith(i1, i2)
            else:
                no: ~(w in D(i))
                no2: ~(w in A(i) and ~any(m < i and w in A(m) for m in nat)) = by(auto, mc, no)
                i1: Y(i, w) == 0 = L.if_not_P(no)
                i2: (X(n, w) if w in A(i) and ~any(m < i and w in A(m) for m in nat) else real(0)) == 0 = L.if_not_P(no2)
                eq: Y(i, w) == (X(n, w) if w in A(i) and ~any(m < i and w in A(m) for m in nat) else real(0)) = linarith(i1, i2)
            eqq: Y(i, w) == (X(n, w) if w in A(i) and ~any(m < i and w in A(m) for m in nat) else real(0)) = auto
        cg: psum(lambda i: Y(i, w), Suc(n)) == psum(lambda i: X(n, w) if w in A(i) and ~any(m < i and w in A(m) for m in nat) else real(0), Suc(n)) = L.psum_cong(eqq)

        def Q(m: nat):
            return w in A(m)

        first: psum(lambda i: X(n, w) if Q(i) and ~any(m < i and Q(m) for m in nat) else real(0), Suc(n)) == (X(n, w) if any(m < Suc(n) and Q(m) for m in nat) else real(0)) = psum_first(Q, X(n, w), Suc(n))
        nn: 0 <= X(n, w) = x0
        if any(m < Suc(n) and Q(m) for m in nat):
            y: any(m < Suc(n) and Q(m) for m in nat)
            i1: (X(n, w) if any(m < Suc(n) and Q(m) for m in nat) else real(0)) == X(n, w) = L.if_P1(y)
            le: psum(lambda i: Y(i, w), Suc(n)) <= X(n, w) = linarith(cg, first, i1)
        else:
            no: ~any(m < Suc(n) and Q(m) for m in nat)
            i1: (X(n, w) if any(m < Suc(n) and Q(m) for m in nat) else real(0)) == 0 = L.if_not_P(no)
            le: psum(lambda i: Y(i, w), Suc(n)) <= X(n, w) = linarith(cg, first, i1, nn)
        bnd: psum(lambda i: Y(i, w), Suc(n)) <= X(n, w) = auto
    last: psum(s, Suc(n)) <= p = L.expect_mono(total, hp, bnd)
    cns: c * psum(lambda i: P(D(i)), Suc(n)) == c * P({w for w in a if any(m < Suc(n) and w in A(m) for m in nat)}) == c * P({w for w in a if any(m < Suc(n) and w in A(m) for m in nat)}) = by(ns, L.eq_refl)
    cP: c * P({w for w in a if any(m < Suc(n) and w in A(m) for m in nat)}) <= p = linarith(m1, cu, cv, sc, last, cns)
    for w in a:
        t1: (w in {w for w in a if any(m < Suc(n) and w in A(m) for m in nat)}) == any(m < Suc(n) and w in A(m) for m in nat) = L.member_collect
        t2: (w in {w for w in a if any(k <= n and c <= X(k, w) for k in nat)}) == any(k <= n and c <= X(k, w) for k in nat) = L.member_collect
        if any(m < Suc(n) and w in A(m) for m in nat):
            ex: any(m < Suc(n) and w in A(m) for m in nat)
            m, hm = choose(ex)
            l: m < Suc(n) = L.conjD1(hm)
            le: m <= n = linarith(l)
            inA: w in A(m) = L.conjD2(hm)
            mc3: (w in A(m)) == (c <= X(m, w)) = L.member_collect
            big: c <= X(m, w) = by(auto, mc3, inA)
            r: any(k <= n and c <= X(k, w) for k in nat) = by(L.conjI(le, big), witness=m)
        if any(k <= n and c <= X(k, w) for k in nat):
            ex: any(k <= n and c <= X(k, w) for k in nat)
            m, hm = choose(ex)
            le: m <= n = L.conjD1(hm)
            l: m < Suc(n) = linarith(le)
            big: c <= X(m, w) = L.conjD2(hm)
            mc3: (w in A(m)) == (c <= X(m, w)) = L.member_collect
            inA: w in A(m) = by(auto, mc3, big)
            r2: any(k < Suc(n) and w in A(k) for k in nat) = by(L.conjI(l, inA), witness=m)
        iff: any(m < Suc(n) and w in A(m) for m in nat) == any(k <= n and c <= X(k, w) for k in nat) = L.iffI
        mem: (w in {w for w in a if any(m < Suc(n) and w in A(m) for m in nat)}) == (w in {w for w in a if any(k <= n and c <= X(k, w) for k in nat)}) = by(auto, t1, t2, iff)
    same: P({w for w in a if any(m < Suc(n) and w in A(m) for m in nat)}) == P({w for w in a if any(k <= n and c <= X(k, w) for k in nat)}) = L.prob_same(mem)
    return by(same, cP)


@theorem(theory="probability")
def martingale_mean(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], p: real, n: nat):
    "A martingale keeps its expectation."
    h, hp = given(martingale(M, P, F, X), has_expect(M, P, X(0), p))
    show(has_expect(M, P, X(n), p))
    match n:
        case 0:
            return hp
        case Suc(m):
            ih: has_expect(M, P, X(m), p) = martingale_mean(M, P, F, X, p, m)
            p0 = L.martingale_def(h)
            f: filtration(M, F) = L.conjD1(p0)
            step = L.conjD2(L.conjD2(L.conjD2(p0)))
            fs: sigma_algebra(F(m)) = filtration_sigma(f)
            all_in: {w for w in a if True} in F(m) = L.event_const(fs)
            for w in a:
                y0: (w in {w for w in a if True}) == True = L.member_collect
                y: w in {w for w in a if True} = by(auto, y0)
            for w in a:
                y1: w in {w for w in a if True} = y
                i: (X(m, w) if w in {w for w in a if True} else 0) == X(m, w) = L.if_P1(y1)
                e: X(m, w) == (X(m, w) if w in {w for w in a if True} else 0) = linarith(i)
            rr: p == p = L.eq_refl
            h1: has_expect(M, P, lambda w: X(m, w) if w in {w for w in a if True} else 0, p) = L.expect_same(ih, e, rr)
            h2: has_expect(M, P, lambda w: X(Suc(m), w) if w in {w for w in a if True} else 0, p) = by(step, all_in, h1)
            for w in a:
                y2: w in {w for w in a if True} = y
                e2: (X(Suc(m), w) if w in {w for w in a if True} else 0) == X(Suc(m), w) = L.if_P1(y2)
            res: has_expect(M, P, X(Suc(m)), p) = L.expect_same(h2, e2, rr)


@theorem(theory="probability")
def martingale_step_zero(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], A: Set[a], k: nat):
    "The next increment of a martingale has expectation 0 on each event of the present."
    h, ak = given(martingale(M, P, F, X), A in F(k))
    show(has_expect(M, P, lambda w: (X(Suc(k), w) if w in A else 0) - (X(k, w) if w in A else 0), 0))
    p0 = L.martingale_def(h)
    f: filtration(M, F) = L.conjD1(p0)
    exX = L.conjD1(L.conjD2(L.conjD2(p0)))
    step = L.conjD2(L.conjD2(L.conjD2(p0)))
    inM: A in M = filtration_sub(f, ak)
    exk: any(has_expect(M, P, X(k), z) for z in real) = exX
    z, hz = choose(exk)
    g: any(has_expect(M, P, lambda w: X(k, w) if w in A else 0, r) for r in real) = expect_restrict(hz, inM)
    r, hr = choose(g)
    hr2: has_expect(M, P, lambda w: X(Suc(k), w) if w in A else 0, r) = by(step, ak, hr)
    d: has_expect(M, P, lambda w: (X(Suc(k), w) if w in A else 0) - (X(k, w) if w in A else 0), r - r) = L.expect_sub(hr2, hr)
    rr: r - r == real(0) = ring
    for w in a:
        e: (X(Suc(k), w) if w in A else 0) - (X(k, w) if w in A else 0) == (X(Suc(k), w) if w in A else 0) - (X(k, w) if w in A else 0) = L.eq_refl
    return L.expect_same(d, e, rr)


@theorem(theory="probability")
def optional_stopping(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], T: Fn[a, nat], N: nat, p: real):
    h, st, bd, hp = given(martingale(M, P, F, X), all({w for w in a if T(w) <= n} in F(n) for n in nat), all(T(w) <= N for w in a), has_expect(M, P, X(0), p))
    show(has_expect(M, P, lambda w: X(T(w), w), p))
    sp = L.expect_space(hp)
    p0 = L.martingale_def(h)
    f: filtration(M, F) = L.conjD1(p0)
    exX = L.conjD1(L.conjD2(L.conjD2(p0)))
    step = L.conjD2(L.conjD2(L.conjD2(p0)))

    def Z(k: nat, w: a):
        return X(Suc(k), w) - X(k, w) if T(w) <= k else real(0)

    def A(k: nat):
        return {w for w in a if T(w) <= k}

    for k in nat:
        ak: A(k) in F(k) = st
        d: has_expect(M, P, lambda w: (X(Suc(k), w) if w in A(k) else 0) - (X(k, w) if w in A(k) else 0), 0) = martingale_step_zero(h, ak)
        for w in a:
            mc: (w in A(k)) == (T(w) <= k) = L.member_collect
            if T(w) <= k:
                y: T(w) <= k
                y2: w in A(k) = by(auto, mc, y)
                i1: (X(Suc(k), w) if w in A(k) else 0) == X(Suc(k), w) = L.if_P1(y2)
                i2: (X(k, w) if w in A(k) else 0) == X(k, w) = L.if_P1(y2)
                i3: Z(k, w) == X(Suc(k), w) - X(k, w) = L.if_P1(y)
                e: (X(Suc(k), w) if w in A(k) else 0) - (X(k, w) if w in A(k) else 0) == Z(k, w) = linarith(i1, i2, i3)
            else:
                no: ~(T(w) <= k)
                no2: ~(w in A(k)) = by(auto, mc, no)
                i1: (X(Suc(k), w) if w in A(k) else 0) == 0 = L.if_not_P(no2)
                i2: (X(k, w) if w in A(k) else 0) == 0 = L.if_not_P(no2)
                i3: Z(k, w) == 0 = L.if_not_P(no)
                e: (X(Suc(k), w) if w in A(k) else 0) - (X(k, w) if w in A(k) else 0) == Z(k, w) = linarith(i1, i2, i3)
            ee: (X(Suc(k), w) if w in A(k) else 0) - (X(k, w) if w in A(k) else 0) == Z(k, w) = auto
        rr: real(0) == real(0) = L.eq_refl
        zk: has_expect(M, P, lambda w: Z(k, w), 0) = L.expect_same(d, ee, rr)

    def zero(i: nat):
        return real(0)

    total: has_expect(M, P, lambda w: psum(lambda i: Z(i, w), N), psum(zero, N)) = expect_psum(sp, zk, X=Z)
    for i in nat:
        u0: zero(i) == 0 = L.eq_refl
    sz: psum(zero, N) == 0 = L.psum_zero(u0)
    xN: has_expect(M, P, X(N), p) = martingale_mean(h, hp)
    d: has_expect(M, P, lambda w: X(N, w) - psum(lambda i: Z(i, w), N), p - psum(zero, N)) = L.expect_sub(xN, total)
    for w in a:

        s: psum(lambda k: X(Suc(k), w) - X(k, w) if T(w) <= k else real(0), N) == (X(N, w) - X(T(w), w) if T(w) <= N else real(0)) = L.psum_stop(x=lambda k: X(k, w), t=T(w), n=N)
        b: T(w) <= N = bd
        i: (X(N, w) - X(T(w), w) if T(w) <= N else real(0)) == X(N, w) - X(T(w), w) = L.if_P1(b)
        e: X(N, w) - psum(lambda i: Z(i, w), N) == X(T(w), w) = linarith(s, i)
    r2: p - psum(zero, N) == p = linarith(sz)
    return L.expect_same(d, e, r2)


# Upcrossings and martingale convergence: (what each follows, item without proof).
NEW += [
    ('upcrossings', {"name": "submart_first_entry", "ty": "thm", "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "A": "nat ⇒ 'a set", "c": "real", "n": "nat", "q": "real"}, "prop": "submartingale M P F X ⟶ (∀k. A k ∈ F k) ⟶ (∀k. ∀w. w ∈ A k ⟶ c ≤ X k w) ⟶ has_expect M P (λw. if ∃k. k ≤ n ∧ w ∈ A k then X n w else 0) q ⟶ c * P ({w. ∃k. k ≤ n ∧ w ∈ A k}) ≤ q"}),
    ('submart_first_entry', {"name": "kolmogorov_doob", "ty": "thm", "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "c": "real", "n": "nat", "q": "real"}, "prop": "submartingale M P F X ⟶ has_expect M P (λw. if ∃k. k ≤ n ∧ c ≤ X k w then X n w else 0) q ⟶ c * P ({w. ∃k. k ≤ n ∧ c ≤ X k w}) ≤ q"}),
    ('kolmogorov_doob', {"name": "kolmogorov_doob_strict", "ty": "thm", "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "c": "real", "n": "nat", "q": "real"}, "prop": "submartingale M P F X ⟶ has_expect M P (λw. if ∃k. k ≤ n ∧ c < X k w then X n w else 0) q ⟶ c * P ({w. ∃k. k ≤ n ∧ c < X k w}) ≤ q"}),
    ('kolmogorov_doob_strict', {"name": "expect_abs", "ty": "thm", "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "p": "real"}, "prop": "has_expect M P X p ⟶ (∃r. has_expect M P (λw. abs (X w)) r)"}),
    ('expect_abs', {"name": "martingale_submartingale", "ty": "thm", "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real"}, "prop": "martingale M P F X ⟶ submartingale M P F X"}),
    ('martingale_submartingale', {"name": "martingale_abs", "ty": "thm", "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real"}, "prop": "martingale M P F X ⟶ submartingale M P F (λn. λw. abs (X n w))"}),
    ('martingale_abs', {"name": "held_zero", "ty": "thm", "vars": {"u": "nat ⇒ real", "a1": "real", "b": "real"}, "prop": "upcross_held u a1 b 0 ⟷ u 0 ≤ a1 ∧ u 0 < b"}),
    ('held_zero', {"name": "held_Suc", "ty": "thm", "vars": {"u": "nat ⇒ real", "a1": "real", "b": "real", "n": "nat"}, "prop": "a1 < b ⟶ upcross_held u a1 b (Suc n) ⟷ u (Suc n) ≤ a1 ∨ upcross_held u a1 b n ∧ u (Suc n) < b"}),
    ('held_Suc', {"name": "upcrossings_zero", "ty": "thm", "vars": {"u": "nat ⇒ real", "a1": "real", "b": "real"}, "prop": "upcrossings u a1 b 0 = 0"}),
    ('upcrossings_zero', {"name": "upcrossings_Suc", "ty": "thm", "vars": {"u": "nat ⇒ real", "a1": "real", "b": "real", "n": "nat"}, "prop": "upcrossings u a1 b (Suc n) = upcrossings u a1 b n + (if upcross_held u a1 b n ∧ b ≤ u (Suc n) then 1 else 0)"}),
    ('upcrossings_Suc', {"name": "upcrossings_step_bounds", "ty": "thm", "vars": {"u": "nat ⇒ real", "a1": "real", "b": "real", "n": "nat"}, "prop": "upcrossings u a1 b n ≤ upcrossings u a1 b (Suc n) ∧ upcrossings u a1 b (Suc n) ≤ upcrossings u a1 b n + 1"}),
    ('upcrossings_step_bounds', {"name": "upcrossings_bounds", "ty": "thm", "vars": {"u": "nat ⇒ real", "a1": "real", "b": "real", "n": "nat"}, "prop": "0 ≤ upcrossings u a1 b n ∧ upcrossings u a1 b n ≤ of_nat n"}),
    ('upcrossings_bounds', {"name": "upcrossings_mono", "ty": "thm", "vars": {"u": "nat ⇒ real", "a1": "real", "b": "real", "m": "nat", "n": "nat"}, "prop": "m ≤ n ⟶ upcrossings u a1 b m ≤ upcrossings u a1 b n"}),
    ('upcrossings_mono', {"name": "upcross_shift_held", "ty": "thm", "vars": {"u": "nat ⇒ real", "y": "nat ⇒ real", "a1": "real", "b": "real", "n": "nat"}, "prop": "a1 < b ⟶ (∀k. y k = max (u k - a1) 0) ⟶ upcross_held y 0 (b - a1) n ⟷ upcross_held u a1 b n"}),
    ('upcross_shift_held', {"name": "upcross_shift", "ty": "thm", "vars": {"u": "nat ⇒ real", "y": "nat ⇒ real", "a1": "real", "b": "real", "n": "nat"}, "prop": "a1 < b ⟶ (∀k. y k = max (u k - a1) 0) ⟶ upcrossings y 0 (b - a1) n = upcrossings u a1 b n"}),
    ('upcross_shift', {"name": "upcross_gains", "ty": "thm", "vars": {"y": "nat ⇒ real", "c": "real", "n": "nat"}, "prop": "0 < c ⟶ (∀k. 0 ≤ y k) ⟶ c * upcrossings y 0 c n + (if upcross_held y 0 c n then y n else 0) ≤ psum (λk. if upcross_held y 0 c k then y (Suc k) - y k else 0) n"}),
    ('upcross_gains', {"name": "upcross_held_event", "ty": "thm", "vars": {"M": "'a set set", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "a1": "real", "b": "real", "n": "nat"}, "prop": "filtration M F ⟶ (∀k. random_var (F k) (X k)) ⟶ {w. upcross_held (λk. X k w) a1 b n} ∈ F n"}),
    ('upcross_held_event', {"name": "upcross_rv", "ty": "thm", "vars": {"M": "'a set set", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "a1": "real", "b": "real", "n": "nat"}, "prop": "filtration M F ⟶ (∀k. random_var (F k) (X k)) ⟶ random_var M (λw. upcrossings (λk. X k w) a1 b n)"}),
    ('upcross_rv', {"name": "expect_pos_part", "ty": "thm", "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "p": "real", "c": "real"}, "prop": "has_expect M P X p ⟶ (∃r. has_expect M P (λw. max (X w - c) 0) r)"}),
    ('expect_pos_part', {"name": "submart_pos_step", "ty": "thm", "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "B": "'a set", "c": "real", "n": "nat", "p": "real", "q": "real"}, "prop": "submartingale M P F X ⟶ B ∈ F n ⟶ has_expect M P (λw. if w ∈ B then max (X n w - c) 0 else 0) p ⟶ has_expect M P (λw. if w ∈ B then max (X (Suc n) w - c) 0 else 0) q ⟶ p ≤ q"}),
    ('submart_pos_step', {"name": "psum_split_if", "ty": "thm", "vars": {"y": "nat ⇒ real", "Q": "nat ⇒ bool", "n": "nat"}, "prop": "psum (λk. if Q k then y (Suc k) - y k else 0) n + psum (λk. if ¬(Q k) then y (Suc k) - y k else 0) n = y n - y 0"}),
    ('psum_split_if', {"name": "upcross_expect", "ty": "thm", "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "a1": "real", "b": "real", "n": "nat", "p": "real", "p0": "real"}, "prop": "submartingale M P F X ⟶ a1 < b ⟶ has_expect M P (λw. max (X n w - a1) 0) p ⟶ has_expect M P (λw. max (X 0 w - a1) 0) p0 ⟶ (∃e. has_expect M P (λw. upcrossings (λk. X k w) a1 b n) e ∧ (b - a1) * e ≤ p - p0)"}),
    ('upcross_expect', {"name": "upcross_total", "ty": "thm", "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "a1": "real", "b": "real", "C": "real"}, "prop": "submartingale M P F X ⟶ a1 < b ⟶ (∀n. ∀p. has_expect M P (λw. max (X n w) 0) p ⟶ p ≤ C) ⟶ P ({w. ∃v. seq_lim (λn. upcrossings (λk. X k w) a1 b n) v}) = 1 ∧ (∃U. ∃l. has_expect M P U l ∧ (b - a1) * l ≤ C + abs a1 ∧ P ({w. seq_lim (λn. upcrossings (λk. X k w) a1 b n) (U w)}) = 1)"}),
    ('upcross_total', {"name": "upcross_unbounded", "ty": "thm", "vars": {"u": "nat ⇒ real", "a1": "real", "b": "real", "k": "nat"}, "prop": "a1 < b ⟶ (∀N. ∃n. N ≤ n ∧ u n ≤ a1) ⟶ (∀N. ∃n. N ≤ n ∧ b ≤ u n) ⟶ (∃n. of_nat k ≤ upcrossings u a1 b n)"}),
    ('upcross_unbounded', {"name": "grid_between", "ty": "thm", "vars": {"x": "real", "y": "real"}, "prop": "x < y ⟶ (∃i. ∃j. ∃m. ∃k. x < of_nat i / (of_nat m + 1) - of_nat j / (of_nat m + 1) ∧ of_nat i / (of_nat m + 1) - of_nat j / (of_nat m + 1) + 1 / (of_nat k + 1) < y)"}),
    ('grid_between', {"name": "no_oscillation", "ty": "thm", "vars": {"u": "nat ⇒ real", "x": "real", "y": "real"}, "prop": "(∀i. ∀j. ∀m. ∀k. ∃B. ∀n. upcrossings u (of_nat i / (of_nat m + 1) - of_nat j / (of_nat m + 1)) (of_nat i / (of_nat m + 1) - of_nat j / (of_nat m + 1) + 1 / (of_nat k + 1)) n ≤ B) ⟶ x < y ⟶ ¬((∀N. ∃n. N ≤ n ∧ u n ≤ x) ∧ (∀N. ∃n. N ≤ n ∧ y ≤ u n))"}),
    ('no_oscillation', {"name": "seq_eventually_above", "ty": "thm", "vars": {"u": "nat ⇒ real", "c": "real"}, "prop": "¬(∀N. ∃n. N ≤ n ∧ u n ≤ c) ⟶ (∃N. ∀n. N ≤ n ⟶ c < u n)"}),
    ('seq_eventually_above', {"name": "seq_eventually_below", "ty": "thm", "vars": {"u": "nat ⇒ real", "c": "real"}, "prop": "¬(∀N. ∃n. N ≤ n ∧ c ≤ u n) ⟶ (∃N. ∀n. N ≤ n ⟶ u n < c)"}),
    ('seq_eventually_below', {"name": "real_seq_converges", "ty": "thm", "vars": {"u": "nat ⇒ real", "x0": "real", "y0": "real"}, "prop": "(∀x. ∀y. x < y ⟶ ¬((∀N. ∃n. N ≤ n ∧ u n ≤ x) ∧ (∀N. ∃n. N ≤ n ∧ y ≤ u n))) ⟶ (∀N. ∃n. N ≤ n ∧ u n ≤ x0) ⟶ (∀N. ∃n. N ≤ n ∧ y0 ≤ u n) ⟶ (∃l. seq_lim u l)"}),
    ('real_seq_converges', {"name": "null_exists", "ty": "thm", "vars": {"M": "'a set set", "P": "'a set ⇒ real", "Q": "nat ⇒ 'a ⇒ bool"}, "prop": "prob_space M P ⟶ (∀k. {w. Q k w} ∈ M) ⟶ (∀k. P ({w. Q k w}) = 0) ⟶ P ({w. ∃k. Q k w}) = 0"}),
    ('null_exists', {"name": "scaled_zero", "ty": "thm", "vars": {"p": "real", "b": "real"}, "prop": "0 ≤ p ⟶ (∀K. (of_nat K + 1) * p ≤ b) ⟶ p = 0"}),
    ('scaled_zero', {"name": "seq_not_eventually", "ty": "thm", "vars": {"u": "nat ⇒ real", "c": "real", "N": "nat"}, "prop": "¬(∃M. ∀n. M ≤ n ⟶ c < u n) ⟶ (∃n. N ≤ n ∧ u n ≤ c)"}),
    ('seq_not_eventually', {"name": "prob_tail_above", "ty": "thm", "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "nat ⇒ 'a ⇒ real", "b": "real", "c": "real"}, "prop": "prob_space M P ⟶ (∀n. ∃p. has_expect M P (λw. abs (X n w)) p) ⟶ (∀n. ∀p. has_expect M P (λw. abs (X n w)) p ⟶ p ≤ b) ⟶ 0 ≤ c ⟶ {w. ∃N. ∀n. N ≤ n ⟶ c < abs (X n w)} ∈ M ∧ c * P ({w. ∃N. ∀n. N ≤ n ⟶ c < abs (X n w)}) ≤ b"}),
    ('prob_tail_above', {"name": "null_grid", "ty": "thm", "vars": {"M": "'a set set", "P": "'a set ⇒ real", "Q": "nat ⇒ nat ⇒ nat ⇒ nat ⇒ 'a ⇒ bool"}, "prop": "prob_space M P ⟶ (∀i. ∀j. ∀m. ∀k. {w. Q i j m k w} ∈ M) ⟶ (∀i. ∀j. ∀m. ∀k. P ({w. Q i j m k w}) = 0) ⟶ {w. ∃i. ∃j. ∃m. ∃k. Q i j m k w} ∈ M ∧ P ({w. ∃i. ∃j. ∃m. ∃k. Q i j m k w}) = 0"}),
    ('submartingale_convergence', {"name": "seq_not_eventually_up", "ty": "thm", "vars": {"u": "nat ⇒ real", "c": "real", "N": "nat"}, "prop": "¬(∃M. ∀n. M ≤ n ⟶ u n < c) ⟶ (∃n. N ≤ n ∧ c ≤ u n)"}),
    ('seq_not_eventually_up', {"name": "event_seq_lim", "ty": "thm", "vars": {"M": "'a set set", "X": "nat ⇒ 'a ⇒ real", "Z": "'a ⇒ real"}, "prop": "sigma_algebra M ⟶ (∀n. random_var M (X n)) ⟶ random_var M Z ⟶ {w. seq_lim (λn. X n w) (Z w)} ∈ M"}),
    ('event_seq_lim', {"name": "seq_lim_cut", "ty": "thm", "vars": {"u": "nat ⇒ real", "l": "real", "c": "real"}, "prop": "seq_lim u l ⟶ seq_lim (λn. min (abs (u n)) c) (min (abs l) c)"}),
    ('seq_lim_cut', {"name": "submartingale_limit", "ty": "thm", "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "b": "real"}, "prop": "submartingale M P F X ⟶ (∀n. ∀p. has_expect M P (λw. abs (X n w)) p ⟶ p ≤ b) ⟶ (∃Z. random_var M Z ∧ (∃q. has_expect M P (λw. abs (Z w)) q ∧ q ≤ b) ∧ (∃z. has_expect M P Z z) ∧ P ({w. seq_lim (λn. X n w) (Z w)}) = 1)"}),
    ('submartingale_limit', {"name": "martingale_convergence", "ty": "thm", "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "b": "real"}, "prop": "martingale M P F X ⟶ (∀n. ∀p. has_expect M P (λw. abs (X n w)) p ⟶ p ≤ b) ⟶ P ({w. ∃l. seq_lim (λn. X n w) l}) = 1"}),
    ('martingale_convergence', {"name": "submart_mean_mono", "ty": "thm", "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "n": "nat", "p": "real", "q": "real"}, "prop": "submartingale M P F X ⟶ has_expect M P (X 0) p ⟶ has_expect M P (X n) q ⟶ p ≤ q"}),
    ('submart_mean_mono', {"name": "supermartingale_bounded_below_convergence", "ty": "thm", "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "K": "real"}, "prop": "submartingale M P F (λn. λw. -(X n w)) ⟶ (∀n. ∀w. -K ≤ X n w) ⟶ P ({w. ∃l. seq_lim (λn. X n w) l}) = 1"}),
    ('supermartingale_bounded_below_convergence', {"name": "nonneg_supermartingale_convergence", "ty": "thm", "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real"}, "prop": "submartingale M P F (λn. λw. -(X n w)) ⟶ (∀n. ∀w. 0 ≤ X n w) ⟶ P ({w. ∃l. seq_lim (λn. X n w) l}) = 1"}),
    ('nonneg_supermartingale_convergence', {"name": "upcrossings_extended_limit", "ty": "thm", "vars": {"u": "nat ⇒ real"}, "prop": "(∀i. ∀j. ∀m. ∀k. ∃B. ∀n. upcrossings u (of_nat i / (of_nat m + 1) - of_nat j / (of_nat m + 1)) (of_nat i / (of_nat m + 1) - of_nat j / (of_nat m + 1) + 1 / (of_nat k + 1)) n ≤ B) ⟶ (∃l. seq_lim u l) ∨ (∀x. ∃N. ∀n. N ≤ n ⟶ x < u n) ∨ (∀x. ∃N. ∀n. N ≤ n ⟶ u n < x)"}),
]


@theorem(theory="probability")
def submart_first_entry(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], A: Fn[nat, Set[a]], c: real, n: nat, q: real):
    "The maximal inequality for events that each show a value at least c."
    h, hA, hc, hq = given(submartingale(M, P, F, X), all(A(k) in F(k) for k in nat),
                          all(all(implies(w in A(k), c <= X(k, w)) for w in a) for k in nat),
                          has_expect(M, P, lambda w: X(n, w) if any(k <= n and w in A(k) for k in nat) else real(0), q))
    show(c * P({w for w in a if any(k <= n and w in A(k) for k in nat)}) <= q)
    sp = L.expect_space(hq)
    sg = L.prob_space_sigma(sp)
    p0 = L.submartingale_def(h)
    f: filtration(M, F) = L.conjD1(p0)
    exX = L.conjD1(L.conjD2(L.conjD2(p0)))

    def D(k: nat):
        return {w for w in a if w in A(k) and ~any(m < k and w in A(m) for m in nat)}

    for k in nat:
        fs: sigma_algebra(F(k)) = L.filtration_sigma(f)
        am: A(k) in F(k) = hA
    for k in nat:
        am2: A(k) in F(k) = am
        inM: A(k) in M = L.filtration_sub(f, am2)
    for k in nat:
        fs: sigma_algebra(F(k)) = L.filtration_sigma(f)
        for m in nat:
            if m < k:
                lt: m < k
                le: m <= k = linarith(lt)
                am2: A(m) in F(m) = am
                later: A(m) in F(k) = L.filtration_later(f, am2, le)
                mm: {w for w in a if w in A(m)} in F(k) = L.event_member(later)
                k0: {w for w in a if m < k} in F(k) = L.event_const(fs)
                both: {w for w in a if m < k and w in A(m)} in F(k) = L.event_and(fs, k0, mm)
            else:
                no: ~(m < k)
                k0: {w for w in a if False} in F(k) = L.event_const(fs)
                for w in a:
                    i: False == (m < k and w in A(m)) = auto
                both: {w for w in a if m < k and w in A(m)} in F(k) = L.event_same(k0, i)
            each: {w for w in a if m < k and w in A(m)} in F(k) = auto
        ex: {w for w in a if any(m < k and w in A(m) for m in nat)} in F(k) = L.event_ex(fs, each)
        nx: {w for w in a if ~any(m < k and w in A(m) for m in nat)} in F(k) = L.event_not(fs, ex)
        am3: A(k) in F(k) = am
        am4: {w for w in a if w in A(k)} in F(k) = L.event_member(am3)
        d: D(k) in F(k) = L.event_and(fs, am4, nx)
    for k in nat:
        dk: D(k) in F(k) = d
        dM: D(k) in M = L.filtration_sub(f, dk)
    for k in nat:
        dM2: D(k) in M = dM
        exk: any(has_expect(M, P, X(n), z) for z in real) = exX
        z, hz = choose(exk)
        g: any(has_expect(M, P, lambda w: X(n, w) if w in D(k) else 0, s) for s in real) = L.expect_restrict(hz, dM2)
    sk: any(all(has_expect(M, P, lambda w: X(n, w) if w in D(k) else 0, s(k)) for k in nat) for s in Fn[nat, real]) = by(L.skolem_thm, g)
    s, hs = choose(sk)
    for k in nat:
        if k <= n:
            kn: k <= n
            exk: any(has_expect(M, P, X(k), z) for z in real) = exX
            z, hz = choose(exk)
            dM2: D(k) in M = dM
            gr: any(has_expect(M, P, lambda w: X(k, w) if w in D(k) else 0, t) for t in real) = L.expect_restrict(hz, dM2)
            r, hr = choose(gr)
            dk: D(k) in F(k) = d
            later: all(implies(k <= n, implies(has_expect(M, P, lambda w: X(n, w) if w in D(k) else 0, t), r <= t)) for t in real) = L.submart_later(h, dk, hr)
            hsk: has_expect(M, P, lambda w: X(n, w) if w in D(k) else 0, s(k)) = hs
            le1: r <= s(k) = by(later, kn, hsk)
            ind: has_expect(M, P, lambda w: real(1) if w in D(k) else real(0), P(D(k))) = L.expect_indicator(sp, dM2)
            sc: has_expect(M, P, lambda w: c * (real(1) if w in D(k) else real(0)), c * P(D(k))) = L.expect_scale(ind)
            for w in a:
                if w in D(k):
                    y: w in D(k)
                    mc: (w in D(k)) == (w in A(k) and ~any(m < k and w in A(m) for m in nat)) = L.member_collect
                    mc2: w in A(k) and ~any(m < k and w in A(m) for m in nat) = by(auto, mc, y)
                    inA: w in A(k) = L.conjD1(mc2)
                    big: c <= X(k, w) = by(hc, inA)
                    i1: (real(1) if w in D(k) else real(0)) == 1 = L.if_P1(y)
                    i2: (X(k, w) if w in D(k) else 0) == X(k, w) = L.if_P1(y)
                    z0: c * (real(1) if w in D(k) else real(0)) == c * 1 == c = by(i1, ring)
                    q1: c * (real(1) if w in D(k) else real(0)) <= (X(k, w) if w in D(k) else 0) = linarith(z0, i2, big)
                else:
                    no: ~(w in D(k))
                    i1: (real(1) if w in D(k) else real(0)) == 0 = L.if_not_P(no)
                    i2: (X(k, w) if w in D(k) else 0) == 0 = L.if_not_P(no)
                    z1: c * (real(1) if w in D(k) else real(0)) == c * 0 == 0 = by(i1, ring)
                    q1: c * (real(1) if w in D(k) else real(0)) <= (X(k, w) if w in D(k) else 0) = linarith(z1, i2)
                qq: c * (real(1) if w in D(k) else real(0)) <= (X(k, w) if w in D(k) else 0) = auto
            le0: c * P(D(k)) <= r = L.expect_mono(sc, hr, qq)
            res: c * P(D(k)) <= s(k) = linarith(le0, le1)

    def u(i: nat):
        return c * P(D(i)) if i < Suc(n) else real(0)

    def v(i: nat):
        return s(i) if i < Suc(n) else real(0)

    for i in nat:
        if i < Suc(n):
            y: i < Suc(n)
            le: i <= n = linarith(y)
            i1: u(i) == c * P(D(i)) = L.if_P1(y)
            i2: v(i) == s(i) = L.if_P1(y)
            ck: c * P(D(i)) <= s(i) = res
            uv: u(i) <= v(i) = linarith(i1, i2, ck)
        else:
            no: ~(i < Suc(n))
            i1: u(i) == 0 = L.if_not_P(no)
            i2: v(i) == 0 = L.if_not_P(no)
            uv: u(i) <= v(i) = linarith(i1, i2)
        uvv: u(i) <= v(i) = auto
    m1: psum(u, Suc(n)) <= psum(v, Suc(n)) = L.psum_mono(uvv)
    for i in nat:
        if i < Suc(n):
            y: i < Suc(n)
            i1: u(i) == c * P(D(i)) = L.if_P1(y)
        eu: implies(i < Suc(n), u(i) == c * P(D(i))) = auto
    for i in nat:
        if i < Suc(n):
            y: i < Suc(n)
            i2: v(i) == s(i) = L.if_P1(y)
        ev: implies(i < Suc(n), v(i) == s(i)) = auto
    cu: psum(u, Suc(n)) == psum(lambda i: c * P(D(i)), Suc(n)) = L.psum_cong(eu)
    cv: psum(v, Suc(n)) == psum(s, Suc(n)) = L.psum_cong(ev)
    sc: psum(lambda i: c * P(D(i)), Suc(n)) == c * psum(lambda i: P(D(i)), Suc(n)) = L.psum_scale
    for m in nat:
        inM2: A(m) in M = inM
    ns: psum(lambda i: P(D(i)), Suc(n)) == P({w for w in a if any(m < Suc(n) and w in A(m) for m in nat)}) = L.prob_new_sum(sp, inM2)
    for k in nat:
        hsk: has_expect(M, P, lambda w: X(n, w) if w in D(k) else 0, s(k)) = hs

    def Y(i: nat, w: a):
        return X(n, w) if w in D(i) else real(0)

    total: has_expect(M, P, lambda w: psum(lambda i: Y(i, w), Suc(n)), psum(s, Suc(n))) = L.expect_psum(sp, hsk, X=Y)
    for w in a:
        for i in nat:
            mc: (w in D(i)) == (w in A(i) and ~any(m < i and w in A(m) for m in nat)) = L.member_collect
            if w in D(i):
                y: w in D(i)
                y2: w in A(i) and ~any(m < i and w in A(m) for m in nat) = by(auto, mc, y)
                i1: Y(i, w) == X(n, w) = L.if_P1(y)
                i2: (X(n, w) if w in A(i) and ~any(m < i and w in A(m) for m in nat) else real(0)) == X(n, w) = L.if_P1(y2)
                eq: Y(i, w) == (X(n, w) if w in A(i) and ~any(m < i and w in A(m) for m in nat) else real(0)) = linarith(i1, i2)
            else:
                no: ~(w in D(i))
                no2: ~(w in A(i) and ~any(m < i and w in A(m) for m in nat)) = by(auto, mc, no)
                i1: Y(i, w) == 0 = L.if_not_P(no)
                i2: (X(n, w) if w in A(i) and ~any(m < i and w in A(m) for m in nat) else real(0)) == 0 = L.if_not_P(no2)
                eq: Y(i, w) == (X(n, w) if w in A(i) and ~any(m < i and w in A(m) for m in nat) else real(0)) = linarith(i1, i2)
            eqq: Y(i, w) == (X(n, w) if w in A(i) and ~any(m < i and w in A(m) for m in nat) else real(0)) = auto
        cg: psum(lambda i: Y(i, w), Suc(n)) == psum(lambda i: X(n, w) if w in A(i) and ~any(m < i and w in A(m) for m in nat) else real(0), Suc(n)) = L.psum_cong(eqq)

        def Q(m: nat):
            return w in A(m)

        first: psum(lambda i: X(n, w) if Q(i) and ~any(m < i and Q(m) for m in nat) else real(0), Suc(n)) == (X(n, w) if any(m < Suc(n) and Q(m) for m in nat) else real(0)) = L.psum_first(Q, X(n, w), Suc(n))
        ex_iff: any(m < Suc(n) and w in A(m) for m in nat) == any(k <= n and w in A(k) for k in nat) = by(blast)
        if any(k <= n and w in A(k) for k in nat):
            y3: any(k <= n and w in A(k) for k in nat)
            y4: any(m < Suc(n) and Q(m) for m in nat) = by(blast, y3)
            i5: (X(n, w) if any(m < Suc(n) and Q(m) for m in nat) else real(0)) == X(n, w) = L.if_P1(y4)
            i6: (X(n, w) if any(k <= n and w in A(k) for k in nat) else real(0)) == X(n, w) = L.if_P1(y3)
            le2: psum(lambda i: Y(i, w), Suc(n)) <= (X(n, w) if any(k <= n and w in A(k) for k in nat) else real(0)) = linarith(cg, first, i5, i6)
        else:
            n3: ~any(k <= n and w in A(k) for k in nat)
            n4: ~any(m < Suc(n) and Q(m) for m in nat) = by(blast, n3)
            i5: (X(n, w) if any(m < Suc(n) and Q(m) for m in nat) else real(0)) == 0 = L.if_not_P(n4)
            i6: (X(n, w) if any(k <= n and w in A(k) for k in nat) else real(0)) == 0 = L.if_not_P(n3)
            le2: psum(lambda i: Y(i, w), Suc(n)) <= (X(n, w) if any(k <= n and w in A(k) for k in nat) else real(0)) = linarith(cg, first, i5, i6)
        bnd: psum(lambda i: Y(i, w), Suc(n)) <= (X(n, w) if any(k <= n and w in A(k) for k in nat) else real(0)) = auto
    last: psum(s, Suc(n)) <= q = L.expect_mono(total, hq, bnd)
    cns: c * psum(lambda i: P(D(i)), Suc(n)) == c * P({w for w in a if any(m < Suc(n) and w in A(m) for m in nat)}) == c * P({w for w in a if any(m < Suc(n) and w in A(m) for m in nat)}) = by(ns, L.eq_refl)
    cP: c * P({w for w in a if any(m < Suc(n) and w in A(m) for m in nat)}) <= q = linarith(m1, cu, cv, sc, last, cns)
    for w in a:
        t1: (w in {w for w in a if any(m < Suc(n) and w in A(m) for m in nat)}) == any(m < Suc(n) and w in A(m) for m in nat) = L.member_collect
        t2: (w in {w for w in a if any(k <= n and w in A(k) for k in nat)}) == any(k <= n and w in A(k) for k in nat) = L.member_collect
        iff: any(m < Suc(n) and w in A(m) for m in nat) == any(k <= n and w in A(k) for k in nat) = by(blast)
        mem: (w in {w for w in a if any(m < Suc(n) and w in A(m) for m in nat)}) == (w in {w for w in a if any(k <= n and w in A(k) for k in nat)}) = by(auto, t1, t2, iff)
    same: P({w for w in a if any(m < Suc(n) and w in A(m) for m in nat)}) == P({w for w in a if any(k <= n and w in A(k) for k in nat)}) = L.prob_same(mem)
    return by(same, cP)


@theorem(theory="probability")
def kolmogorov_doob(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], c: real, n: nat, q: real):
    "The Doob-Kolmogorov inequality over the event that the maximum reaches c."
    h, hq = given(submartingale(M, P, F, X),
                  has_expect(M, P, lambda w: X(n, w) if any(k <= n and c <= X(k, w) for k in nat) else real(0), q))
    show(c * P({w for w in a if any(k <= n and c <= X(k, w) for k in nat)}) <= q)
    p0 = L.submartingale_def(h)
    f: filtration(M, F) = L.conjD1(p0)
    rvF = L.conjD1(L.conjD2(p0))

    def A(m: nat):
        return {w for w in a if c <= X(m, w)}

    for k in nat:
        fs: sigma_algebra(F(k)) = L.filtration_sigma(f)
        r: random_var(F(k), X(k)) = rvF
        am: A(k) in F(k) = L.rv_ge(fs, r)
        for w in a:
            mc: (w in A(k)) == (c <= X(k, w)) = L.member_collect
            if w in A(k):
                y: w in A(k)
                z: c <= X(k, w) = by(auto, mc, y)
            imp: implies(w in A(k), c <= X(k, w)) = auto
    for w in a:
        for k in nat:
            mc: (w in A(k)) == (c <= X(k, w)) = L.member_collect
        ex: any(k <= n and w in A(k) for k in nat) == any(k <= n and c <= X(k, w) for k in nat) = by(blast, mc)
        if any(k <= n and c <= X(k, w) for k in nat):
            y: any(k <= n and c <= X(k, w) for k in nat)
            y2: any(k <= n and w in A(k) for k in nat) = by(auto, y, ex)
            i1: (X(n, w) if any(k <= n and c <= X(k, w) for k in nat) else real(0)) == X(n, w) = L.if_P1(y)
            i2: (X(n, w) if any(k <= n and w in A(k) for k in nat) else real(0)) == X(n, w) = L.if_P1(y2)
            e: (X(n, w) if any(k <= n and c <= X(k, w) for k in nat) else real(0)) == (X(n, w) if any(k <= n and w in A(k) for k in nat) else real(0)) = linarith(i1, i2)
        else:
            z: ~any(k <= n and c <= X(k, w) for k in nat)
            z2: ~any(k <= n and w in A(k) for k in nat) = by(auto, z, ex)
            i1: (X(n, w) if any(k <= n and c <= X(k, w) for k in nat) else real(0)) == 0 = L.if_not_P(z)
            i2: (X(n, w) if any(k <= n and w in A(k) for k in nat) else real(0)) == 0 = L.if_not_P(z2)
            e: (X(n, w) if any(k <= n and c <= X(k, w) for k in nat) else real(0)) == (X(n, w) if any(k <= n and w in A(k) for k in nat) else real(0)) = linarith(i1, i2)
        same: (X(n, w) if any(k <= n and c <= X(k, w) for k in nat) else real(0)) == (X(n, w) if any(k <= n and w in A(k) for k in nat) else real(0)) = auto
    rr: q == q = L.eq_refl
    hq2: has_expect(M, P, lambda w: X(n, w) if any(k <= n and w in A(k) for k in nat) else real(0), q) = L.expect_same(hq, same, rr)
    res: c * P({w for w in a if any(k <= n and w in A(k) for k in nat)}) <= q = submart_first_entry(M, P, F, X, A, c, n, q)
    for w in a:
        for k in nat:
            mc: (w in A(k)) == (c <= X(k, w)) = L.member_collect
        t1: (w in {w for w in a if any(k <= n and w in A(k) for k in nat)}) == any(k <= n and w in A(k) for k in nat) = L.member_collect
        t2: (w in {w for w in a if any(k <= n and c <= X(k, w) for k in nat)}) == any(k <= n and c <= X(k, w) for k in nat) = L.member_collect
        ex: any(k <= n and w in A(k) for k in nat) == any(k <= n and c <= X(k, w) for k in nat) = by(blast, mc)
        mem: (w in {w for w in a if any(k <= n and w in A(k) for k in nat)}) == (w in {w for w in a if any(k <= n and c <= X(k, w) for k in nat)}) = by(auto, t1, t2, ex)
    ps: P({w for w in a if any(k <= n and w in A(k) for k in nat)}) == P({w for w in a if any(k <= n and c <= X(k, w) for k in nat)}) = L.prob_same(mem)
    return by(ps, res)


@theorem(theory="probability")
def kolmogorov_doob_strict(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], c: real, n: nat, q: real):
    "The same over the event that the maximum passes c."
    h, hq = given(submartingale(M, P, F, X),
                  has_expect(M, P, lambda w: X(n, w) if any(k <= n and c < X(k, w) for k in nat) else real(0), q))
    show(c * P({w for w in a if any(k <= n and c < X(k, w) for k in nat)}) <= q)
    p0 = L.submartingale_def(h)
    f: filtration(M, F) = L.conjD1(p0)
    rvF = L.conjD1(L.conjD2(p0))

    def A(m: nat):
        return {w for w in a if c < X(m, w)}

    for k in nat:
        fs: sigma_algebra(F(k)) = L.filtration_sigma(f)
        r: random_var(F(k), X(k)) = rvF
        am: A(k) in F(k) = L.rv_gt(fs, r)
        for w in a:
            mc: (w in A(k)) == (c < X(k, w)) = L.member_collect
            if w in A(k):
                y: w in A(k)
                y1: c < X(k, w) = by(auto, mc, y)
                z: c <= X(k, w) = linarith(y1)
            imp: implies(w in A(k), c <= X(k, w)) = auto
    for w in a:
        for k in nat:
            mc: (w in A(k)) == (c < X(k, w)) = L.member_collect
        ex: any(k <= n and w in A(k) for k in nat) == any(k <= n and c < X(k, w) for k in nat) = by(blast, mc)
        if any(k <= n and c < X(k, w) for k in nat):
            y: any(k <= n and c < X(k, w) for k in nat)
            y2: any(k <= n and w in A(k) for k in nat) = by(auto, y, ex)
            i1: (X(n, w) if any(k <= n and c < X(k, w) for k in nat) else real(0)) == X(n, w) = L.if_P1(y)
            i2: (X(n, w) if any(k <= n and w in A(k) for k in nat) else real(0)) == X(n, w) = L.if_P1(y2)
            e: (X(n, w) if any(k <= n and c < X(k, w) for k in nat) else real(0)) == (X(n, w) if any(k <= n and w in A(k) for k in nat) else real(0)) = linarith(i1, i2)
        else:
            z: ~any(k <= n and c < X(k, w) for k in nat)
            z2: ~any(k <= n and w in A(k) for k in nat) = by(auto, z, ex)
            i1: (X(n, w) if any(k <= n and c < X(k, w) for k in nat) else real(0)) == 0 = L.if_not_P(z)
            i2: (X(n, w) if any(k <= n and w in A(k) for k in nat) else real(0)) == 0 = L.if_not_P(z2)
            e: (X(n, w) if any(k <= n and c < X(k, w) for k in nat) else real(0)) == (X(n, w) if any(k <= n and w in A(k) for k in nat) else real(0)) = linarith(i1, i2)
        same: (X(n, w) if any(k <= n and c < X(k, w) for k in nat) else real(0)) == (X(n, w) if any(k <= n and w in A(k) for k in nat) else real(0)) = auto
    rr: q == q = L.eq_refl
    hq2: has_expect(M, P, lambda w: X(n, w) if any(k <= n and w in A(k) for k in nat) else real(0), q) = L.expect_same(hq, same, rr)
    res: c * P({w for w in a if any(k <= n and w in A(k) for k in nat)}) <= q = submart_first_entry(M, P, F, X, A, c, n, q)
    for w in a:
        for k in nat:
            mc: (w in A(k)) == (c < X(k, w)) = L.member_collect
        t1: (w in {w for w in a if any(k <= n and w in A(k) for k in nat)}) == any(k <= n and w in A(k) for k in nat) = L.member_collect
        t2: (w in {w for w in a if any(k <= n and c < X(k, w) for k in nat)}) == any(k <= n and c < X(k, w) for k in nat) = L.member_collect
        ex: any(k <= n and w in A(k) for k in nat) == any(k <= n and c < X(k, w) for k in nat) = by(blast, mc)
        mem: (w in {w for w in a if any(k <= n and w in A(k) for k in nat)}) == (w in {w for w in a if any(k <= n and c < X(k, w) for k in nat)}) = by(auto, t1, t2, ex)
    ps: P({w for w in a if any(k <= n and w in A(k) for k in nat)}) == P({w for w in a if any(k <= n and c < X(k, w) for k in nat)}) = L.prob_same(mem)
    return by(ps, res)


@theorem(theory="probability")
def expect_abs(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], p: real):
    h = given(has_expect(M, P, X, p))
    show(any(has_expect(M, P, lambda w: abs(X(w)), r) for r in real))
    sp = L.expect_space(h)
    sg = L.prob_space_sigma(sp)
    x = L.expect_rv(h)
    neg: has_expect(M, P, lambda w: -(1) * X(w), -(1) * p) = L.expect_scale(h)
    A = {w for w in a if 0 <= X(w)}
    am: A in M = L.rv_ge(sg, x)
    g1: any(has_expect(M, P, lambda w: X(w) if w in A else 0, r) for r in real) = L.expect_restrict(h, am)
    r1, h1 = choose(g1)
    bm: {w for w in a if ~(0 <= X(w))} in M = L.event_not(sg, am)
    g2: any(has_expect(M, P, lambda w: -(1) * X(w) if w in {w for w in a if ~(0 <= X(w))} else 0, r) for r in real) = L.expect_restrict(neg, bm)
    r2, h2 = choose(g2)
    d: has_expect(M, P, lambda w: (X(w) if w in A else 0) + (-(1) * X(w) if w in {w for w in a if ~(0 <= X(w))} else 0), r1 + r2) = L.expect_add(h1, h2)
    for w in a:
        m1: (w in A) == (0 <= X(w)) = L.member_collect
        m2: (w in {w for w in a if ~(0 <= X(w))}) == ~(0 <= X(w)) = L.member_collect
        if 0 <= X(w):
            y: 0 <= X(w)
            y1: w in A = by(auto, m1, y)
            n2: ~(w in {w for w in a if ~(0 <= X(w))}) = by(auto, m2, y)
            i1: (X(w) if w in A else 0) == X(w) = L.if_P1(y1)
            i2: (-(1) * X(w) if w in {w for w in a if ~(0 <= X(w))} else 0) == 0 = L.if_not_P(n2)
            i3: abs(X(w)) == X(w) = by(arith, y)
            f: (X(w) if w in A else 0) + (-(1) * X(w) if w in {w for w in a if ~(0 <= X(w))} else 0) == abs(X(w)) = linarith(i1, i2, i3)
        else:
            z: ~(0 <= X(w))
            z1: ~(w in A) = by(auto, m1, z)
            z2: w in {w for w in a if ~(0 <= X(w))} = by(auto, m2, z)
            i1: (X(w) if w in A else 0) == 0 = L.if_not_P(z1)
            i2: (-(1) * X(w) if w in {w for w in a if ~(0 <= X(w))} else 0) == -(1) * X(w) = L.if_P1(z2)
            zz: X(w) < 0 = linarith(z)
            i3: abs(X(w)) == -(1) * X(w) = by(arith, zz)
            f: (X(w) if w in A else 0) + (-(1) * X(w) if w in {w for w in a if ~(0 <= X(w))} else 0) == abs(X(w)) = linarith(i1, i2, i3)
        ff: (X(w) if w in A else 0) + (-(1) * X(w) if w in {w for w in a if ~(0 <= X(w))} else 0) == abs(X(w)) = auto
    rr: r1 + r2 == r1 + r2 = L.eq_refl
    res: has_expect(M, P, lambda w: abs(X(w)), r1 + r2) = L.expect_same(d, ff, rr)
    return by(res, witness=r1 + r2)


@theorem(theory="probability")
def martingale_submartingale(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real]):
    h = given(martingale(M, P, F, X))
    show(submartingale(M, P, F, X))
    p0 = L.martingale_def(h)
    f: filtration(M, F) = L.conjD1(p0)
    rvF = L.conjD1(L.conjD2(p0))
    exX = L.conjD1(L.conjD2(L.conjD2(p0)))
    step = L.conjD2(L.conjD2(L.conjD2(p0)))
    for n in nat:
        for A in Set[a]:
            for r in real:
                for s in real:
                    if A in F(n):
                        am: A in F(n)
                        if has_expect(M, P, lambda w: X(n, w) if w in A else 0, r):
                            hr: has_expect(M, P, lambda w: X(n, w) if w in A else 0, r)
                            if has_expect(M, P, lambda w: X(Suc(n), w) if w in A else 0, s):
                                hs: has_expect(M, P, lambda w: X(Suc(n), w) if w in A else 0, s)
                                nx: has_expect(M, P, lambda w: X(Suc(n), w) if w in A else 0, r) = by(step, am, hr)
                                u: r == s = L.expect_unique(nx, hs)
                                v: r <= s = linarith(u)
    return by(L.submartingale_def, f, rvF, exX, v)


@theorem(theory="probability")
def martingale_abs(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real]):
    "The absolute value of a martingale is a submartingale."
    h = given(martingale(M, P, F, X))
    show(submartingale(M, P, F, lambda n, w: abs(X(n, w))))
    p0 = L.martingale_def(h)
    f: filtration(M, F) = L.conjD1(p0)
    rvF = L.conjD1(L.conjD2(p0))
    exX = L.conjD1(L.conjD2(L.conjD2(p0)))
    step = L.conjD2(L.conjD2(L.conjD2(p0)))
    for n in nat:
        fs: sigma_algebra(F(n)) = L.filtration_sigma(f)
        r: random_var(F(n), X(n)) = rvF
        rvn: random_var(F(n), lambda w: abs(X(n, w))) = L.rv_abs(fs, r)
    for n in nat:
        exk: any(has_expect(M, P, X(n), z) for z in real) = exX
        z, hz = choose(exk)
        exn: any(has_expect(M, P, lambda w: abs(X(n, w)), t) for t in real) = expect_abs(hz)
    for n in nat:
        for A in Set[a]:
            for r in real:
                for s in real:
                    if A in F(n):
                        am: A in F(n)
                        if has_expect(M, P, lambda w: abs(X(n, w)) if w in A else 0, r):
                            hr: has_expect(M, P, lambda w: abs(X(n, w)) if w in A else 0, r)
                            if has_expect(M, P, lambda w: abs(X(Suc(n), w)) if w in A else 0, s):
                                hs: has_expect(M, P, lambda w: abs(X(Suc(n), w)) if w in A else 0, s)
                                fs: sigma_algebra(F(n)) = L.filtration_sigma(f)
                                xr: random_var(F(n), X(n)) = rvF
                                pos: {w for w in a if 0 <= X(n, w)} in F(n) = L.rv_ge(fs, xr)
                                neg: {w for w in a if ~(0 <= X(n, w))} in F(n) = L.event_not(fs, pos)
                                am1: {w for w in a if w in A} in F(n) = L.event_member(am)
                                B = {w for w in a if w in A and 0 <= X(n, w)}
                                C = {w for w in a if w in A and ~(0 <= X(n, w))}
                                bF: B in F(n) = L.event_and(fs, am1, pos)
                                cF: C in F(n) = L.event_and(fs, am1, neg)
                                bM: B in M = L.filtration_sub(f, bF)
                                cM: C in M = L.filtration_sub(f, cF)
                                exk: any(has_expect(M, P, X(n), z) for z in real) = exX
                                z, hz = choose(exk)
                                g1: any(has_expect(M, P, lambda w: X(n, w) if w in B else 0, t) for t in real) = L.expect_restrict(hz, bM)
                                t1, h1 = choose(g1)
                                g2: any(has_expect(M, P, lambda w: X(n, w) if w in C else 0, t) for t in real) = L.expect_restrict(hz, cM)
                                t2, h2 = choose(g2)
                                n1: has_expect(M, P, lambda w: X(Suc(n), w) if w in B else 0, t1) = by(step, bF, h1)
                                n2: has_expect(M, P, lambda w: X(Suc(n), w) if w in C else 0, t2) = by(step, cF, h2)
                                d0: has_expect(M, P, lambda w: (X(n, w) if w in B else 0) - (X(n, w) if w in C else 0), t1 - t2) = L.expect_sub(h1, h2)
                                d1: has_expect(M, P, lambda w: (X(Suc(n), w) if w in B else 0) - (X(Suc(n), w) if w in C else 0), t1 - t2) = L.expect_sub(n1, n2)
                                for w in a:
                                    mb: (w in B) == (w in A and 0 <= X(n, w)) = L.member_collect
                                    mc: (w in C) == (w in A and ~(0 <= X(n, w))) = L.member_collect
                                    if w in A:
                                        ya: w in A
                                        i0: (abs(X(n, w)) if w in A else 0) == abs(X(n, w)) = L.if_P1(ya)
                                        i0s: (abs(X(Suc(n), w)) if w in A else 0) == abs(X(Suc(n), w)) = L.if_P1(ya)
                                        if 0 <= X(n, w):
                                            y: 0 <= X(n, w)
                                            yb: w in B = by(auto, mb, ya, y)
                                            nc: ~(w in C) = by(auto, mc, y)
                                            i1: (X(n, w) if w in B else 0) == X(n, w) = L.if_P1(yb)
                                            i2: (X(n, w) if w in C else 0) == 0 = L.if_not_P(nc)
                                            j1: (X(Suc(n), w) if w in B else 0) == X(Suc(n), w) = L.if_P1(yb)
                                            j2: (X(Suc(n), w) if w in C else 0) == 0 = L.if_not_P(nc)
                                            i3: abs(X(n, w)) == X(n, w) = by(arith, y)
                                            k1: X(Suc(n), w) <= abs(X(Suc(n), w)) = arith
                                            e: (X(n, w) if w in B else 0) - (X(n, w) if w in C else 0) == (abs(X(n, w)) if w in A else 0) = linarith(i0, i1, i2, i3)
                                            l: (X(Suc(n), w) if w in B else 0) - (X(Suc(n), w) if w in C else 0) <= (abs(X(Suc(n), w)) if w in A else 0) = linarith(i0s, j1, j2, k1)
                                        else:
                                            z0: ~(0 <= X(n, w))
                                            zc: w in C = by(auto, mc, ya, z0)
                                            nb: ~(w in B) = by(auto, mb, z0)
                                            i1: (X(n, w) if w in C else 0) == X(n, w) = L.if_P1(zc)
                                            i2: (X(n, w) if w in B else 0) == 0 = L.if_not_P(nb)
                                            j1: (X(Suc(n), w) if w in C else 0) == X(Suc(n), w) = L.if_P1(zc)
                                            j2: (X(Suc(n), w) if w in B else 0) == 0 = L.if_not_P(nb)
                                            zz: X(n, w) < 0 = linarith(z0)
                                            i3: abs(X(n, w)) == -(1) * X(n, w) = by(arith, zz)
                                            k1: -(1) * X(Suc(n), w) <= abs(X(Suc(n), w)) = arith
                                            e: (X(n, w) if w in B else 0) - (X(n, w) if w in C else 0) == (abs(X(n, w)) if w in A else 0) = linarith(i0, i1, i2, i3)
                                            l: (X(Suc(n), w) if w in B else 0) - (X(Suc(n), w) if w in C else 0) <= (abs(X(Suc(n), w)) if w in A else 0) = linarith(i0s, j1, j2, k1)
                                        both: (X(n, w) if w in B else 0) - (X(n, w) if w in C else 0) == (abs(X(n, w)) if w in A else 0) and (X(Suc(n), w) if w in B else 0) - (X(Suc(n), w) if w in C else 0) <= (abs(X(Suc(n), w)) if w in A else 0) = L.conjI(e, l)
                                    else:
                                        na: ~(w in A)
                                        nb: ~(w in B) = by(auto, mb, na)
                                        nc: ~(w in C) = by(auto, mc, na)
                                        i0: (abs(X(n, w)) if w in A else 0) == 0 = L.if_not_P(na)
                                        i0s: (abs(X(Suc(n), w)) if w in A else 0) == 0 = L.if_not_P(na)
                                        i1: (X(n, w) if w in B else 0) == 0 = L.if_not_P(nb)
                                        i2: (X(n, w) if w in C else 0) == 0 = L.if_not_P(nc)
                                        j1: (X(Suc(n), w) if w in B else 0) == 0 = L.if_not_P(nb)
                                        j2: (X(Suc(n), w) if w in C else 0) == 0 = L.if_not_P(nc)
                                        e: (X(n, w) if w in B else 0) - (X(n, w) if w in C else 0) == (abs(X(n, w)) if w in A else 0) = linarith(i0, i1, i2)
                                        l: (X(Suc(n), w) if w in B else 0) - (X(Suc(n), w) if w in C else 0) <= (abs(X(Suc(n), w)) if w in A else 0) = linarith(i0s, j1, j2)
                                        both: (X(n, w) if w in B else 0) - (X(n, w) if w in C else 0) == (abs(X(n, w)) if w in A else 0) and (X(Suc(n), w) if w in B else 0) - (X(Suc(n), w) if w in C else 0) <= (abs(X(Suc(n), w)) if w in A else 0) = L.conjI(e, l)
                                    bb: (X(n, w) if w in B else 0) - (X(n, w) if w in C else 0) == (abs(X(n, w)) if w in A else 0) and (X(Suc(n), w) if w in B else 0) - (X(Suc(n), w) if w in C else 0) <= (abs(X(Suc(n), w)) if w in A else 0) = auto
                                for w in a:
                                    ee: (X(n, w) if w in B else 0) - (X(n, w) if w in C else 0) == (abs(X(n, w)) if w in A else 0) = L.conjD1(bb)
                                for w in a:
                                    ll: (X(Suc(n), w) if w in B else 0) - (X(Suc(n), w) if w in C else 0) <= (abs(X(Suc(n), w)) if w in A else 0) = L.conjD2(bb)
                                rr: t1 - t2 == t1 - t2 = L.eq_refl
                                d2: has_expect(M, P, lambda w: abs(X(n, w)) if w in A else 0, t1 - t2) = L.expect_same(d0, ee, rr)
                                u: r == t1 - t2 = L.expect_unique(hr, d2)
                                v: t1 - t2 <= s = L.expect_mono(d1, hs, ll)
                                res: r <= s = linarith(u, v)
    return by(L.submartingale_def, f, rvn, exn, res)


@theorem(theory="probability")
def held_zero(u: Fn[nat, real], a1: real, b: real):
    show(upcross_held(u, a1, b, 0) == (u(0) <= a1 and u(0) < b))
    d: upcross_held(u, a1, b, 0) == any(i <= 0 and u(i) <= a1 and all(implies(i <= j, implies(j <= 0, u(j) < b)) for j in nat) for i in nat) = L.upcross_held_def
    if any(i <= 0 and u(i) <= a1 and all(implies(i <= j, implies(j <= 0, u(j) < b)) for j in nat) for i in nat):
        e: any(i <= 0 and u(i) <= a1 and all(implies(i <= j, implies(j <= 0, u(j) < b)) for j in nat) for i in nat)
        i, hi = choose(e)
        i0: i <= 0 = L.conjD1(hi)
        z: i == 0 = linarith(i0)
        rest = L.conjD2(hi)
        x: u(i) <= a1 = L.conjD1(rest)
        al = L.conjD2(rest)
        zz: 0 <= 0 = linarith
        y: u(0) < b = by(al, z, zz)
        x0: u(0) <= a1 = by(z, x)
        r: u(0) <= a1 and u(0) < b = L.conjI(x0, y)
    if u(0) <= a1 and u(0) < b:
        h: u(0) <= a1 and u(0) < b
        x: u(0) <= a1 = L.conjD1(h)
        y: u(0) < b = L.conjD2(h)
        for j in nat:
            if 0 <= j:
                if j <= 0:
                    j0: j <= 0
                    z: j == 0 = linarith(j0)
                    w: u(j) < b = by(z, y)
        zz: 0 <= 0 = linarith
        e: any(i <= 0 and u(i) <= a1 and all(implies(i <= j, implies(j <= 0, u(j) < b)) for j in nat) for i in nat) = by(blast, x, y, zz, w)
    return by(blast, d, r, e)


@theorem(theory="probability")
def held_Suc(u: Fn[nat, real], a1: real, b: real, n: nat):
    h = given(a1 < b)
    show(upcross_held(u, a1, b, Suc(n)) == (u(Suc(n)) <= a1 or upcross_held(u, a1, b, n) and u(Suc(n)) < b))
    d: upcross_held(u, a1, b, Suc(n)) == any(i <= Suc(n) and u(i) <= a1 and all(implies(i <= j, implies(j <= Suc(n), u(j) < b)) for j in nat) for i in nat) = L.upcross_held_def
    dn: upcross_held(u, a1, b, n) == any(i <= n and u(i) <= a1 and all(implies(i <= j, implies(j <= n, u(j) < b)) for j in nat) for i in nat) = L.upcross_held_def
    if upcross_held(u, a1, b, Suc(n)):
        k: upcross_held(u, a1, b, Suc(n))
        e: any(i <= Suc(n) and u(i) <= a1 and all(implies(i <= j, implies(j <= Suc(n), u(j) < b)) for j in nat) for i in nat) = by(auto, d, k)
        i, hi = choose(e)
        i0: i <= Suc(n) = L.conjD1(hi)
        rest = L.conjD2(hi)
        x: u(i) <= a1 = L.conjD1(rest)
        al = L.conjD2(rest)
        if i <= n:
            ile: i <= n
            sle: i <= Suc(n) = i0
            nn: Suc(n) <= Suc(n) = linarith
            below: u(Suc(n)) < b = by(al, sle, nn)
            for j in nat:
                if i <= j:
                    ij: i <= j
                    if j <= n:
                        jn: j <= n
                        js: j <= Suc(n) = linarith(jn)
                        w: u(j) < b = by(al, ij, js)
            ex: any(i1 <= n and u(i1) <= a1 and all(implies(i1 <= j, implies(j <= n, u(j) < b)) for j in nat) for i1 in nat) = by(blast, ile, x, w)
            hn: upcross_held(u, a1, b, n) = by(auto, dn, ex)
            c1: u(Suc(n)) <= a1 or upcross_held(u, a1, b, n) and u(Suc(n)) < b = by(auto, hn, below)
        else:
            ni: ~(i <= n)
            eq: i == Suc(n) = linarith(ni, i0)
            x2: u(Suc(n)) <= a1 = by(eq, x)
            c1: u(Suc(n)) <= a1 or upcross_held(u, a1, b, n) and u(Suc(n)) < b = by(auto, x2)
        c2: u(Suc(n)) <= a1 or upcross_held(u, a1, b, n) and u(Suc(n)) < b = auto
    if u(Suc(n)) <= a1 or upcross_held(u, a1, b, n) and u(Suc(n)) < b:
        k: u(Suc(n)) <= a1 or upcross_held(u, a1, b, n) and u(Suc(n)) < b
        if u(Suc(n)) <= a1:
            x: u(Suc(n)) <= a1
            low: u(Suc(n)) < b = linarith(x, h)
            nn: Suc(n) <= Suc(n) = linarith
            for j in nat:
                if Suc(n) <= j:
                    lj: Suc(n) <= j
                    if j <= Suc(n):
                        js: j <= Suc(n)
                        z: j == Suc(n) = linarith(lj, js)
                        w: u(j) < b = by(z, low)
            ex: any(i <= Suc(n) and u(i) <= a1 and all(implies(i <= j, implies(j <= Suc(n), u(j) < b)) for j in nat) for i in nat) = by(blast, nn, x, w)
            r1: upcross_held(u, a1, b, Suc(n)) = by(auto, d, ex)
        else:
            nx: ~(u(Suc(n)) <= a1)
            k2: upcross_held(u, a1, b, n) and u(Suc(n)) < b = by(auto, k, nx)
            hn: upcross_held(u, a1, b, n) = L.conjD1(k2)
            below: u(Suc(n)) < b = L.conjD2(k2)
            e: any(i <= n and u(i) <= a1 and all(implies(i <= j, implies(j <= n, u(j) < b)) for j in nat) for i in nat) = by(auto, dn, hn)
            i, hi = choose(e)
            i0: i <= n = L.conjD1(hi)
            rest = L.conjD2(hi)
            x: u(i) <= a1 = L.conjD1(rest)
            al = L.conjD2(rest)
            isn: i <= Suc(n) = linarith(i0)
            for j in nat:
                if i <= j:
                    ij: i <= j
                    if j <= Suc(n):
                        js: j <= Suc(n)
                        if j <= n:
                            jn: j <= n
                            w: u(j) < b = by(al, ij, jn)
                        else:
                            nj: ~(j <= n)
                            z: j == Suc(n) = linarith(nj, js)
                            w: u(j) < b = by(z, below)
                        w2: u(j) < b = auto
            ex: any(i1 <= Suc(n) and u(i1) <= a1 and all(implies(i1 <= j, implies(j <= Suc(n), u(j) < b)) for j in nat) for i1 in nat) = by(blast, isn, x, w2)
            r1: upcross_held(u, a1, b, Suc(n)) = by(auto, d, ex)
        r2: upcross_held(u, a1, b, Suc(n)) = auto
    return by(blast, c2, r2)


@theorem(theory="probability")
def upcrossings_zero(u: Fn[nat, real], a1: real, b: real):
    show(upcrossings(u, a1, b, 0) == 0)
    d: upcrossings(u, a1, b, 0) == psum(lambda k: real(1) if upcross_held(u, a1, b, k) and b <= u(Suc(k)) else real(0), 0) = L.upcrossings_def
    z: psum(lambda k: real(1) if upcross_held(u, a1, b, k) and b <= u(Suc(k)) else real(0), 0) == 0 = L.psum_def_1
    return linarith(d, z)


@theorem(theory="probability")
def upcrossings_Suc(u: Fn[nat, real], a1: real, b: real, n: nat):
    show(upcrossings(u, a1, b, Suc(n)) == upcrossings(u, a1, b, n) + (real(1) if upcross_held(u, a1, b, n) and b <= u(Suc(n)) else real(0)))
    d: upcrossings(u, a1, b, Suc(n)) == psum(lambda k: real(1) if upcross_held(u, a1, b, k) and b <= u(Suc(k)) else real(0), Suc(n)) = L.upcrossings_def
    d2: upcrossings(u, a1, b, n) == psum(lambda k: real(1) if upcross_held(u, a1, b, k) and b <= u(Suc(k)) else real(0), n) = L.upcrossings_def
    z: psum(lambda k: real(1) if upcross_held(u, a1, b, k) and b <= u(Suc(k)) else real(0), Suc(n)) == psum(lambda k: real(1) if upcross_held(u, a1, b, k) and b <= u(Suc(k)) else real(0), n) + (real(1) if upcross_held(u, a1, b, n) and b <= u(Suc(n)) else real(0)) = L.psum_def_2
    return linarith(d, d2, z)


@theorem(theory="probability")
def upcrossings_step_bounds(u: Fn[nat, real], a1: real, b: real, n: nat):
    show(upcrossings(u, a1, b, n) <= upcrossings(u, a1, b, Suc(n)) and upcrossings(u, a1, b, Suc(n)) <= upcrossings(u, a1, b, n) + 1)
    s: upcrossings(u, a1, b, Suc(n)) == upcrossings(u, a1, b, n) + (real(1) if upcross_held(u, a1, b, n) and b <= u(Suc(n)) else real(0)) = L.upcrossings_Suc
    if upcross_held(u, a1, b, n) and b <= u(Suc(n)):
        y: upcross_held(u, a1, b, n) and b <= u(Suc(n))
        i: (real(1) if upcross_held(u, a1, b, n) and b <= u(Suc(n)) else real(0)) == 1 = L.if_P1(y)
        p: upcrossings(u, a1, b, n) <= upcrossings(u, a1, b, Suc(n)) = linarith(s, i)
        q: upcrossings(u, a1, b, Suc(n)) <= upcrossings(u, a1, b, n) + 1 = linarith(s, i)
    else:
        no: ~(upcross_held(u, a1, b, n) and b <= u(Suc(n)))
        i: (real(1) if upcross_held(u, a1, b, n) and b <= u(Suc(n)) else real(0)) == 0 = L.if_not_P(no)
        p: upcrossings(u, a1, b, n) <= upcrossings(u, a1, b, Suc(n)) = linarith(s, i)
        q: upcrossings(u, a1, b, Suc(n)) <= upcrossings(u, a1, b, n) + 1 = linarith(s, i)
    return L.conjI(p, q)


@theorem(theory="probability")
def upcrossings_bounds(u: Fn[nat, real], a1: real, b: real, n: nat):
    show(0 <= upcrossings(u, a1, b, n) and upcrossings(u, a1, b, n) <= real(n))
    match n:
        case 0:
            z: upcrossings(u, a1, b, 0) == 0 = L.upcrossings_zero
            p: 0 <= upcrossings(u, a1, b, 0) = linarith(z)
            z2: real(nat(0)) == 0 = L.real_zero_def
            q: upcrossings(u, a1, b, 0) <= real(nat(0)) = linarith(z, z2)
            r: 0 <= upcrossings(u, a1, b, 0) and upcrossings(u, a1, b, 0) <= real(nat(0)) = L.conjI(p, q)
        case Suc(m):
            ih: 0 <= upcrossings(u, a1, b, m) and upcrossings(u, a1, b, m) <= real(m) = upcrossings_bounds(u, a1, b, m)
            st = L.upcrossings_step_bounds(u=u, a1=a1, b=b, n=m)
            p: 0 <= upcrossings(u, a1, b, Suc(m)) = linarith(L.conjD1(ih), L.conjD1(st))
            q: upcrossings(u, a1, b, Suc(m)) <= real(Suc(m)) = linarith(L.conjD2(ih), L.conjD2(st))
            r: 0 <= upcrossings(u, a1, b, Suc(m)) and upcrossings(u, a1, b, Suc(m)) <= real(Suc(m)) = L.conjI(p, q)


@theorem(theory="probability")
def upcrossings_mono(u: Fn[nat, real], a1: real, b: real, m: nat, n: nat):
    h = given(m <= n)
    show(upcrossings(u, a1, b, m) <= upcrossings(u, a1, b, n))
    for k in nat:
        st = L.upcrossings_step_bounds(u=u, a1=a1, b=b, n=k)
        s1: upcrossings(u, a1, b, k) <= upcrossings(u, a1, b, Suc(k)) = L.conjD1(st)
    r: upcrossings(u, a1, b, m) <= upcrossings(u, a1, b, n) = L.increasing_order(s1, h, u=lambda k: upcrossings(u, a1, b, k))


@theorem(theory="probability")
def upcross_shift_held(u: Fn[nat, real], y: Fn[nat, real], a1: real, b: real, n: nat):
    "Holding is the same for the positive part above the lower level."
    h, hy = given(a1 < b, all(y(k) == max(u(k) - a1, 0) for k in nat))
    show(upcross_held(y, 0, b - a1, n) == upcross_held(u, a1, b, n))
    match n:
        case 0:
            pos: 0 < b - a1 = linarith(h)
            for k in nat:
                e: y(k) == max(u(k) - a1, 0) = hy
                low: (y(k) <= 0) == (u(k) <= a1) = by(arith, e)
                high: (y(k) < b - a1) == (u(k) < b) = by(arith, e, h)
            zy: upcross_held(y, 0, b - a1, 0) == (y(0) <= 0 and y(0) < b - a1) = L.held_zero
            zu: upcross_held(u, a1, b, 0) == (u(0) <= a1 and u(0) < b) = L.held_zero
            r: upcross_held(y, 0, b - a1, 0) == upcross_held(u, a1, b, 0) = by(blast, zy, zu, low, high)
        case Suc(m):
            pos: 0 < b - a1 = linarith(h)
            for k in nat:
                e: y(k) == max(u(k) - a1, 0) = hy
                low: (y(k) <= 0) == (u(k) <= a1) = by(arith, e)
                high: (y(k) < b - a1) == (u(k) < b) = by(arith, e, h)
            ih: upcross_held(y, 0, b - a1, m) == upcross_held(u, a1, b, m) = upcross_shift_held(u, y, a1, b, m)
            sy: upcross_held(y, 0, b - a1, Suc(m)) == (y(Suc(m)) <= 0 or upcross_held(y, 0, b - a1, m) and y(Suc(m)) < b - a1) = L.held_Suc(pos)
            su: upcross_held(u, a1, b, Suc(m)) == (u(Suc(m)) <= a1 or upcross_held(u, a1, b, m) and u(Suc(m)) < b) = L.held_Suc(h)
            l1: (y(Suc(m)) <= 0) == (u(Suc(m)) <= a1) = low
            h1: (y(Suc(m)) < b - a1) == (u(Suc(m)) < b) = high
            r: upcross_held(y, 0, b - a1, Suc(m)) == upcross_held(u, a1, b, Suc(m)) = by(blast, sy, su, l1, h1, ih)


@theorem(theory="probability")
def upcross_shift(u: Fn[nat, real], y: Fn[nat, real], a1: real, b: real, n: nat):
    h, hy = given(a1 < b, all(y(k) == max(u(k) - a1, 0) for k in nat))
    show(upcrossings(y, 0, b - a1, n) == upcrossings(u, a1, b, n))
    match n:
        case 0:
            zy: upcrossings(y, 0, b - a1, 0) == 0 = L.upcrossings_zero
            zu: upcrossings(u, a1, b, 0) == 0 = L.upcrossings_zero
            r: upcrossings(y, 0, b - a1, 0) == upcrossings(u, a1, b, 0) = linarith(zy, zu)
        case Suc(m):
            ih: upcrossings(y, 0, b - a1, m) == upcrossings(u, a1, b, m) = upcross_shift(u, y, a1, b, m)
            sy: upcrossings(y, 0, b - a1, Suc(m)) == upcrossings(y, 0, b - a1, m) + (real(1) if upcross_held(y, 0, b - a1, m) and b - a1 <= y(Suc(m)) else real(0)) = L.upcrossings_Suc
            su: upcrossings(u, a1, b, Suc(m)) == upcrossings(u, a1, b, m) + (real(1) if upcross_held(u, a1, b, m) and b <= u(Suc(m)) else real(0)) = L.upcrossings_Suc
            e: y(Suc(m)) == max(u(Suc(m)) - a1, 0) = hy
            hi: (b - a1 <= y(Suc(m))) == (b <= u(Suc(m))) = by(arith, e, h)
            hh: upcross_held(y, 0, b - a1, m) == upcross_held(u, a1, b, m) = L.upcross_shift_held(h, hy)
            if upcross_held(u, a1, b, m) and b <= u(Suc(m)):
                c: upcross_held(u, a1, b, m) and b <= u(Suc(m))
                c2: upcross_held(y, 0, b - a1, m) and b - a1 <= y(Suc(m)) = by(auto, c, hi, hh)
                i1: (real(1) if upcross_held(u, a1, b, m) and b <= u(Suc(m)) else real(0)) == 1 = L.if_P1(c)
                i2: (real(1) if upcross_held(y, 0, b - a1, m) and b - a1 <= y(Suc(m)) else real(0)) == 1 = L.if_P1(c2)
                r: upcrossings(y, 0, b - a1, Suc(m)) == upcrossings(u, a1, b, Suc(m)) = linarith(sy, su, ih, i1, i2)
            else:
                c: ~(upcross_held(u, a1, b, m) and b <= u(Suc(m)))
                c2: ~(upcross_held(y, 0, b - a1, m) and b - a1 <= y(Suc(m))) = by(auto, c, hi, hh)
                i1: (real(1) if upcross_held(u, a1, b, m) and b <= u(Suc(m)) else real(0)) == 0 = L.if_not_P(c)
                i2: (real(1) if upcross_held(y, 0, b - a1, m) and b - a1 <= y(Suc(m)) else real(0)) == 0 = L.if_not_P(c2)
                r: upcrossings(y, 0, b - a1, Suc(m)) == upcrossings(u, a1, b, Suc(m)) = linarith(sy, su, ih, i1, i2)


@theorem(theory="probability")
def upcross_gains(y: Fn[nat, real], c: real, n: nat):
    "The pathwise inequality: holding pays at least c for each upcrossing."
    h, hy = given(0 < c, all(0 <= y(k) for k in nat))
    show(c * upcrossings(y, 0, c, n) + (y(n) if upcross_held(y, 0, c, n) else real(0)) <= psum(lambda k: y(Suc(k)) - y(k) if upcross_held(y, 0, c, k) else real(0), n))
    match n:
        case 0:
            z: upcrossings(y, 0, c, 0) == 0 = L.upcrossings_zero
            p: psum(lambda k: y(Suc(k)) - y(k) if upcross_held(y, 0, c, k) else real(0), 0) == 0 = L.psum_def_1
            cz: c * upcrossings(y, 0, c, 0) == c * 0 == 0 = by(z, ring)
            h0: upcross_held(y, 0, c, 0) == (y(0) <= 0 and y(0) < c) = L.held_zero
            n0: 0 <= y(0) = hy
            if upcross_held(y, 0, c, 0):
                k: upcross_held(y, 0, c, 0)
                i: (y(0) if upcross_held(y, 0, c, 0) else real(0)) == y(0) = L.if_P1(k)
                k2: y(0) <= 0 and y(0) < c = by(auto, h0, k)
                x: y(0) <= 0 = L.conjD1(k2)
                r: c * upcrossings(y, 0, c, 0) + (y(0) if upcross_held(y, 0, c, 0) else real(0)) <= psum(lambda k: y(Suc(k)) - y(k) if upcross_held(y, 0, c, k) else real(0), 0) = linarith(cz, i, x, p)
            else:
                k: ~upcross_held(y, 0, c, 0)
                i: (y(0) if upcross_held(y, 0, c, 0) else real(0)) == 0 = L.if_not_P(k)
                r: c * upcrossings(y, 0, c, 0) + (y(0) if upcross_held(y, 0, c, 0) else real(0)) <= psum(lambda k: y(Suc(k)) - y(k) if upcross_held(y, 0, c, k) else real(0), 0) = linarith(cz, i, p)
        case Suc(m):
            ih: c * upcrossings(y, 0, c, m) + (y(m) if upcross_held(y, 0, c, m) else real(0)) <= psum(lambda k: y(Suc(k)) - y(k) if upcross_held(y, 0, c, k) else real(0), m) = upcross_gains(y, c, m)
            ps: psum(lambda k: y(Suc(k)) - y(k) if upcross_held(y, 0, c, k) else real(0), Suc(m)) == psum(lambda k: y(Suc(k)) - y(k) if upcross_held(y, 0, c, k) else real(0), m) + (y(Suc(m)) - y(m) if upcross_held(y, 0, c, m) else real(0)) = L.psum_def_2
            us: upcrossings(y, 0, c, Suc(m)) == upcrossings(y, 0, c, m) + (real(1) if upcross_held(y, 0, c, m) and c <= y(Suc(m)) else real(0)) = L.upcrossings_Suc
            hs: upcross_held(y, 0, c, Suc(m)) == (y(Suc(m)) <= 0 or upcross_held(y, 0, c, m) and y(Suc(m)) < c) = L.held_Suc(h)
            nn: 0 <= y(Suc(m)) = hy
            if upcross_held(y, 0, c, m):
                k: upcross_held(y, 0, c, m)
                i1: (y(m) if upcross_held(y, 0, c, m) else real(0)) == y(m) = L.if_P1(k)
                i2: (y(Suc(m)) - y(m) if upcross_held(y, 0, c, m) else real(0)) == y(Suc(m)) - y(m) = L.if_P1(k)
                if c <= y(Suc(m)):
                    top: c <= y(Suc(m))
                    k3: upcross_held(y, 0, c, m) and c <= y(Suc(m)) = L.conjI(k, top)
                    i3: (real(1) if upcross_held(y, 0, c, m) and c <= y(Suc(m)) else real(0)) == 1 = L.if_P1(k3)
                    e1: upcrossings(y, 0, c, Suc(m)) == upcrossings(y, 0, c, m) + 1 = linarith(us, i3)
                    cu1: c * upcrossings(y, 0, c, Suc(m)) == c * (upcrossings(y, 0, c, m) + 1) = by(auto, e1)
                    cu2: c * (upcrossings(y, 0, c, m) + 1) == c * upcrossings(y, 0, c, m) + c = ring
                    cu: c * upcrossings(y, 0, c, Suc(m)) == c * upcrossings(y, 0, c, m) + c = linarith(cu1, cu2)
                    nh: ~upcross_held(y, 0, c, Suc(m)) = by(blast, hs, top, h, nn)
                    i4: (y(Suc(m)) if upcross_held(y, 0, c, Suc(m)) else real(0)) == 0 = L.if_not_P(nh)
                    r: c * upcrossings(y, 0, c, Suc(m)) + (y(Suc(m)) if upcross_held(y, 0, c, Suc(m)) else real(0)) <= psum(lambda k: y(Suc(k)) - y(k) if upcross_held(y, 0, c, k) else real(0), Suc(m)) = linarith(ih, ps, i1, i2, i4, cu, top)
                else:
                    nt: ~(c <= y(Suc(m)))
                    lt: y(Suc(m)) < c = linarith(nt)
                    no: ~(upcross_held(y, 0, c, m) and c <= y(Suc(m))) = by(auto, nt)
                    i3: (real(1) if upcross_held(y, 0, c, m) and c <= y(Suc(m)) else real(0)) == 0 = L.if_not_P(no)
                    uu: upcrossings(y, 0, c, Suc(m)) == upcrossings(y, 0, c, m) = linarith(us, i3)
                    cu: c * upcrossings(y, 0, c, Suc(m)) == c * upcrossings(y, 0, c, m) == c * upcrossings(y, 0, c, m) = by(uu, L.eq_refl)
                    yh: upcross_held(y, 0, c, Suc(m)) = by(blast, hs, k, lt)
                    i4: (y(Suc(m)) if upcross_held(y, 0, c, Suc(m)) else real(0)) == y(Suc(m)) = L.if_P1(yh)
                    r: c * upcrossings(y, 0, c, Suc(m)) + (y(Suc(m)) if upcross_held(y, 0, c, Suc(m)) else real(0)) <= psum(lambda k: y(Suc(k)) - y(k) if upcross_held(y, 0, c, k) else real(0), Suc(m)) = linarith(ih, ps, i1, i2, i4, cu)
                r2: c * upcrossings(y, 0, c, Suc(m)) + (y(Suc(m)) if upcross_held(y, 0, c, Suc(m)) else real(0)) <= psum(lambda k: y(Suc(k)) - y(k) if upcross_held(y, 0, c, k) else real(0), Suc(m)) = auto
            else:
                k: ~upcross_held(y, 0, c, m)
                i1: (y(m) if upcross_held(y, 0, c, m) else real(0)) == 0 = L.if_not_P(k)
                i2: (y(Suc(m)) - y(m) if upcross_held(y, 0, c, m) else real(0)) == 0 = L.if_not_P(k)
                no: ~(upcross_held(y, 0, c, m) and c <= y(Suc(m))) = by(auto, k)
                i3: (real(1) if upcross_held(y, 0, c, m) and c <= y(Suc(m)) else real(0)) == 0 = L.if_not_P(no)
                uu: upcrossings(y, 0, c, Suc(m)) == upcrossings(y, 0, c, m) = linarith(us, i3)
                cu: c * upcrossings(y, 0, c, Suc(m)) == c * upcrossings(y, 0, c, m) == c * upcrossings(y, 0, c, m) = by(uu, L.eq_refl)
                if y(Suc(m)) <= 0:
                    z: y(Suc(m)) <= 0
                    yh: upcross_held(y, 0, c, Suc(m)) = by(blast, hs, z)
                    i4: (y(Suc(m)) if upcross_held(y, 0, c, Suc(m)) else real(0)) == y(Suc(m)) = L.if_P1(yh)
                    r: c * upcrossings(y, 0, c, Suc(m)) + (y(Suc(m)) if upcross_held(y, 0, c, Suc(m)) else real(0)) <= psum(lambda k: y(Suc(k)) - y(k) if upcross_held(y, 0, c, k) else real(0), Suc(m)) = linarith(ih, ps, i1, i2, i4, cu, z)
                else:
                    nz: ~(y(Suc(m)) <= 0)
                    nh: ~upcross_held(y, 0, c, Suc(m)) = by(blast, hs, k, nz)
                    i4: (y(Suc(m)) if upcross_held(y, 0, c, Suc(m)) else real(0)) == 0 = L.if_not_P(nh)
                    r: c * upcrossings(y, 0, c, Suc(m)) + (y(Suc(m)) if upcross_held(y, 0, c, Suc(m)) else real(0)) <= psum(lambda k: y(Suc(k)) - y(k) if upcross_held(y, 0, c, k) else real(0), Suc(m)) = linarith(ih, ps, i1, i2, i4, cu)
                r2: c * upcrossings(y, 0, c, Suc(m)) + (y(Suc(m)) if upcross_held(y, 0, c, Suc(m)) else real(0)) <= psum(lambda k: y(Suc(k)) - y(k) if upcross_held(y, 0, c, k) else real(0), Suc(m)) = auto
            r3: c * upcrossings(y, 0, c, Suc(m)) + (y(Suc(m)) if upcross_held(y, 0, c, Suc(m)) else real(0)) <= psum(lambda k: y(Suc(k)) - y(k) if upcross_held(y, 0, c, k) else real(0), Suc(m)) = auto


@theorem(theory="probability")
def upcross_held_event(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], a1: real, b: real, n: nat):
    h, hr = given(filtration(M, F), all(random_var(F(k), X(k)) for k in nat))
    show({w for w in a if upcross_held(lambda k: X(k, w), a1, b, n)} in F(n))
    fs: sigma_algebra(F(n)) = L.filtration_sigma(h)
    for i in nat:
        if i <= n:
            il: i <= n
            si: sigma_algebra(F(i)) = L.filtration_sigma(h)
            ri: random_var(F(i), X(i)) = hr
            low0: {w for w in a if X(i, w) <= a1} in F(i) = L.rv_le(ri)
            low1: {w for w in a if X(i, w) <= a1} in F(n) = L.filtration_later(h, low0, il)
            for j in nat:
                if i <= j:
                    ij: i <= j
                    if j <= n:
                        jn: j <= n
                        sj: sigma_algebra(F(j)) = L.filtration_sigma(h)
                        rj: random_var(F(j), X(j)) = hr
                        u0: {w for w in a if X(j, w) < b} in F(j) = L.rv_lt(sj, rj)
                        u1: {w for w in a if X(j, w) < b} in F(n) = L.filtration_later(h, u0, jn)
                        c0: {w for w in a if i <= j and j <= n} in F(n) = L.event_const(fs)
                        for w in a:
                            q: (X(j, w) < b) == implies(i <= j, implies(j <= n, X(j, w) < b)) = by(blast, ij, jn)
                        e1: {w for w in a if implies(i <= j, implies(j <= n, X(j, w) < b))} in F(n) = L.event_same(u1, q)
                    else:
                        nj: ~(j <= n)
                        t: {w for w in a if True} in F(n) = L.event_const(fs)
                        for w in a:
                            q: True == implies(i <= j, implies(j <= n, X(j, w) < b)) = by(blast, nj)
                        e1: {w for w in a if implies(i <= j, implies(j <= n, X(j, w) < b))} in F(n) = L.event_same(t, q)
                    e2: {w for w in a if implies(i <= j, implies(j <= n, X(j, w) < b))} in F(n) = auto
                else:
                    ni: ~(i <= j)
                    t: {w for w in a if True} in F(n) = L.event_const(fs)
                    for w in a:
                        q: True == implies(i <= j, implies(j <= n, X(j, w) < b)) = by(blast, ni)
                    e2: {w for w in a if implies(i <= j, implies(j <= n, X(j, w) < b))} in F(n) = L.event_same(t, q)
                each: {w for w in a if implies(i <= j, implies(j <= n, X(j, w) < b))} in F(n) = auto
            al: {w for w in a if all(implies(i <= j, implies(j <= n, X(j, w) < b)) for j in nat)} in F(n) = L.event_all(fs, each)
            both: {w for w in a if X(i, w) <= a1 and all(implies(i <= j, implies(j <= n, X(j, w) < b)) for j in nat)} in F(n) = L.event_and(fs, low1, al)
            c0: {w for w in a if i <= n} in F(n) = L.event_const(fs)
            all3: {w for w in a if i <= n and X(i, w) <= a1 and all(implies(i <= j, implies(j <= n, X(j, w) < b)) for j in nat)} in F(n) = L.event_and(fs, c0, both)
        else:
            no: ~(i <= n)
            f: {w for w in a if False} in F(n) = L.event_const(fs)
            for w in a:
                q: False == (i <= n and X(i, w) <= a1 and all(implies(i <= j, implies(j <= n, X(j, w) < b)) for j in nat)) = by(blast, no)
            all3: {w for w in a if i <= n and X(i, w) <= a1 and all(implies(i <= j, implies(j <= n, X(j, w) < b)) for j in nat)} in F(n) = L.event_same(f, q)
        each2: {w for w in a if i <= n and X(i, w) <= a1 and all(implies(i <= j, implies(j <= n, X(j, w) < b)) for j in nat)} in F(n) = auto
    ex: {w for w in a if any(i <= n and X(i, w) <= a1 and all(implies(i <= j, implies(j <= n, X(j, w) < b)) for j in nat) for i in nat)} in F(n) = L.event_ex(fs, each2)
    for w in a:
        d: upcross_held(lambda k: X(k, w), a1, b, n) == any(i <= n and X(i, w) <= a1 and all(implies(i <= j, implies(j <= n, X(j, w) < b)) for j in nat) for i in nat) = L.upcross_held_def
        q: any(i <= n and X(i, w) <= a1 and all(implies(i <= j, implies(j <= n, X(j, w) < b)) for j in nat) for i in nat) == upcross_held(lambda k: X(k, w), a1, b, n) = by(auto, d)
    return L.event_same(ex, q)


@theorem(theory="probability")
def upcross_rv(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], a1: real, b: real, n: nat):
    h, hr = given(filtration(M, F), all(random_var(F(k), X(k)) for k in nat))
    show(random_var(M, lambda w: upcrossings(lambda k: X(k, w), a1, b, n)))
    d0: filtration(M, F) = h
    p0 = L.filtration_def(h)
    sg: sigma_algebra(M) = L.conjD1(p0)
    for k in nat:
        fk: sigma_algebra(F(k)) = L.filtration_sigma(h)
        rk: random_var(F(k), X(k)) = hr
        kk: k <= Suc(k) = linarith
        h0: {w for w in a if upcross_held(lambda m: X(m, w), a1, b, k)} in F(k) = L.upcross_held_event(h, hr, n=k, a1=a1, b=b)
        h1: {w for w in a if upcross_held(lambda m: X(m, w), a1, b, k)} in M = L.filtration_sub(h, h0)
        r1: random_var(F(Suc(k)), X(Suc(k))) = hr
        f1: sigma_algebra(F(Suc(k))) = L.filtration_sigma(h)
        t0: {w for w in a if b <= X(Suc(k), w)} in F(Suc(k)) = L.rv_ge(f1, r1)
        t1: {w for w in a if b <= X(Suc(k), w)} in M = L.filtration_sub(h, t0)
        A = {w for w in a if upcross_held(lambda m: X(m, w), a1, b, k) and b <= X(Suc(k), w)}
        am: A in M = L.event_and(sg, h1, t1)
        v0: random_var(M, lambda w: real(1) if w in A else 0) = L.rv_case(sg, am)
        for w in a:
            mc: (w in A) == (upcross_held(lambda m: X(m, w), a1, b, k) and b <= X(Suc(k), w)) = L.member_collect
            if w in A:
                y: w in A
                y2: upcross_held(lambda m: X(m, w), a1, b, k) and b <= X(Suc(k), w) = by(auto, mc, y)
                i1: (real(1) if w in A else 0) == 1 = L.if_P1(y)
                i2: (real(1) if upcross_held(lambda m: X(m, w), a1, b, k) and b <= X(Suc(k), w) else real(0)) == 1 = L.if_P1(y2)
                e: (real(1) if w in A else 0) == (real(1) if upcross_held(lambda m: X(m, w), a1, b, k) and b <= X(Suc(k), w) else real(0)) = linarith(i1, i2)
            else:
                no: ~(w in A)
                no2: ~(upcross_held(lambda m: X(m, w), a1, b, k) and b <= X(Suc(k), w)) = by(auto, mc, no)
                i1: (real(1) if w in A else 0) == 0 = L.if_not_P(no)
                i2: (real(1) if upcross_held(lambda m: X(m, w), a1, b, k) and b <= X(Suc(k), w) else real(0)) == 0 = L.if_not_P(no2)
                e: (real(1) if w in A else 0) == (real(1) if upcross_held(lambda m: X(m, w), a1, b, k) and b <= X(Suc(k), w) else real(0)) = linarith(i1, i2)
            ee: (real(1) if w in A else 0) == (real(1) if upcross_held(lambda m: X(m, w), a1, b, k) and b <= X(Suc(k), w) else real(0)) = auto
        each: random_var(M, lambda w: real(1) if upcross_held(lambda m: X(m, w), a1, b, k) and b <= X(Suc(k), w) else real(0)) = L.rv_same(v0, ee)

    def G(k: nat, w: a):
        return real(1) if upcross_held(lambda m: X(m, w), a1, b, k) and b <= X(Suc(k), w) else real(0)

    s0: random_var(M, lambda w: psum(lambda k: G(k, w), n)) = L.rv_psum(sg, each, X=G)
    for w in a:
        d: upcrossings(lambda k: X(k, w), a1, b, n) == psum(lambda k: G(k, w), n) = L.upcrossings_def
        e2: psum(lambda k: G(k, w), n) == upcrossings(lambda k: X(k, w), a1, b, n) = linarith(d)
    return L.rv_same(s0, e2)


@theorem(theory="probability")
def expect_pos_part(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], p: real, c: real):
    h = given(has_expect(M, P, X, p))
    show(any(has_expect(M, P, lambda w: max(X(w) - c, 0), r) for r in real))
    sp = L.expect_space(h)
    sg = L.prob_space_sigma(sp)
    x = L.expect_rv(h)
    ex: any(has_expect(M, P, lambda w: abs(X(w)), r) for r in real) = L.expect_abs(h)
    q, hq = choose(ex)
    k: has_expect(M, P, lambda w: abs(c), abs(c)) = L.expect_const(sp)
    d: has_expect(M, P, lambda w: abs(X(w)) + abs(c), q + abs(c)) = L.expect_add(hq, k)
    s1: random_var(M, lambda w: X(w) + -(c)) = L.rv_add_const(sg, x)
    z: random_var(M, lambda w: real(0)) = L.rv_const(sg)
    m: random_var(M, lambda w: max(X(w) + -(c), 0)) = L.rv_max(sg, s1, z)
    for w in a:
        e: max(X(w) + -(c), 0) == max(X(w) - c, 0) = by(arith)
    r: random_var(M, lambda w: max(X(w) - c, 0)) = L.rv_same(m, e)
    for w in a:
        l1: -(abs(X(w)) + abs(c)) <= max(X(w) - c, 0) = by(arith)
        l2: max(X(w) - c, 0) <= abs(X(w)) + abs(c) = by(arith)
    return L.expect_dominated(r, d, l1, l2)


@theorem(theory="probability")
def submart_pos_step(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], B: Set[a], c: real, n: nat, p: real, q: real):
    "The positive part above a level grows in expectation on each event of the present."
    h, hB, hp, hq = given(submartingale(M, P, F, X), B in F(n),
                          has_expect(M, P, lambda w: max(X(n, w) - c, 0) if w in B else real(0), p),
                          has_expect(M, P, lambda w: max(X(Suc(n), w) - c, 0) if w in B else real(0), q))
    show(p <= q)
    sp = L.expect_space(hp)
    sg = L.prob_space_sigma(sp)
    p0 = L.submartingale_def(h)
    f: filtration(M, F) = L.conjD1(p0)
    rvF = L.conjD1(L.conjD2(p0))
    exX = L.conjD1(L.conjD2(L.conjD2(p0)))
    step = L.conjD2(L.conjD2(L.conjD2(p0)))
    fs: sigma_algebra(F(n)) = L.filtration_sigma(f)
    xr: random_var(F(n), X(n)) = rvF
    up: {w for w in a if c < X(n, w)} in F(n) = L.rv_gt(fs, xr)
    bm: {w for w in a if w in B} in F(n) = L.event_member(hB)
    C = {w for w in a if w in B and c < X(n, w)}
    cF: C in F(n) = L.event_and(fs, bm, up)
    cM: C in M = L.filtration_sub(f, cF)
    exk: any(has_expect(M, P, X(n), z) for z in real) = exX
    z, hz = choose(exk)
    exk1: any(has_expect(M, P, X(Suc(n)), z1) for z1 in real) = exX
    z1, hz1 = choose(exk1)
    g1: any(has_expect(M, P, lambda w: X(n, w) if w in C else 0, t) for t in real) = L.expect_restrict(hz, cM)
    t1, h1 = choose(g1)
    g2: any(has_expect(M, P, lambda w: X(Suc(n), w) if w in C else 0, t) for t in real) = L.expect_restrict(hz1, cM)
    t2, h2 = choose(g2)
    s: t1 <= t2 = by(step, cF, h1, h2)
    ind: has_expect(M, P, lambda w: real(1) if w in C else real(0), P(C)) = L.expect_indicator(sp, cM)
    sc: has_expect(M, P, lambda w: c * (real(1) if w in C else real(0)), c * P(C)) = L.expect_scale(ind)
    d1: has_expect(M, P, lambda w: (X(n, w) if w in C else 0) - c * (real(1) if w in C else real(0)), t1 - c * P(C)) = L.expect_sub(h1, sc)
    d2: has_expect(M, P, lambda w: (X(Suc(n), w) if w in C else 0) - c * (real(1) if w in C else real(0)), t2 - c * P(C)) = L.expect_sub(h2, sc)
    for w in a:
        mc: (w in C) == (w in B and c < X(n, w)) = L.member_collect
        if w in C:
            y: w in C
            y2: w in B and c < X(n, w) = by(auto, mc, y)
            yb: w in B = L.conjD1(y2)
            gt: c < X(n, w) = L.conjD2(y2)
            i1: (X(n, w) if w in C else 0) == X(n, w) = L.if_P1(y)
            i2: (real(1) if w in C else real(0)) == 1 = L.if_P1(y)
            i3: (X(Suc(n), w) if w in C else 0) == X(Suc(n), w) = L.if_P1(y)
            j1: (max(X(n, w) - c, 0) if w in B else real(0)) == max(X(n, w) - c, 0) = L.if_P1(yb)
            j2: (max(X(Suc(n), w) - c, 0) if w in B else real(0)) == max(X(Suc(n), w) - c, 0) = L.if_P1(yb)
            m1: max(X(n, w) - c, 0) == X(n, w) - c = by(arith, gt)
            m2: X(Suc(n), w) - c <= max(X(Suc(n), w) - c, 0) = by(arith)
            k: c * (real(1) if w in C else real(0)) == c * 1 == c = by(i2, ring)
            e: (max(X(n, w) - c, 0) if w in B else real(0)) == (X(n, w) if w in C else 0) - c * (real(1) if w in C else real(0)) = linarith(i1, k, j1, m1)
            l: (X(Suc(n), w) if w in C else 0) - c * (real(1) if w in C else real(0)) <= (max(X(Suc(n), w) - c, 0) if w in B else real(0)) = linarith(i3, k, j2, m2)
            both: (max(X(n, w) - c, 0) if w in B else real(0)) == (X(n, w) if w in C else 0) - c * (real(1) if w in C else real(0)) and (X(Suc(n), w) if w in C else 0) - c * (real(1) if w in C else real(0)) <= (max(X(Suc(n), w) - c, 0) if w in B else real(0)) = L.conjI(e, l)
        else:
            no: ~(w in C)
            i1: (X(n, w) if w in C else 0) == 0 = L.if_not_P(no)
            i2: (real(1) if w in C else real(0)) == 0 = L.if_not_P(no)
            i3: (X(Suc(n), w) if w in C else 0) == 0 = L.if_not_P(no)
            k: c * (real(1) if w in C else real(0)) == c * 0 == 0 = by(i2, ring)
            if w in B:
                yb: w in B
                ng: ~(c < X(n, w)) = by(auto, mc, no, yb)
                le: X(n, w) <= c = linarith(ng)
                j1: (max(X(n, w) - c, 0) if w in B else real(0)) == max(X(n, w) - c, 0) = L.if_P1(yb)
                j2: (max(X(Suc(n), w) - c, 0) if w in B else real(0)) == max(X(Suc(n), w) - c, 0) = L.if_P1(yb)
                m1: max(X(n, w) - c, 0) == 0 = by(arith, le)
                m2: 0 <= max(X(Suc(n), w) - c, 0) = by(arith)
                e: (max(X(n, w) - c, 0) if w in B else real(0)) == (X(n, w) if w in C else 0) - c * (real(1) if w in C else real(0)) = linarith(i1, k, j1, m1)
                l: (X(Suc(n), w) if w in C else 0) - c * (real(1) if w in C else real(0)) <= (max(X(Suc(n), w) - c, 0) if w in B else real(0)) = linarith(i3, k, j2, m2)
            else:
                nb: ~(w in B)
                j1: (max(X(n, w) - c, 0) if w in B else real(0)) == 0 = L.if_not_P(nb)
                j2: (max(X(Suc(n), w) - c, 0) if w in B else real(0)) == 0 = L.if_not_P(nb)
                e: (max(X(n, w) - c, 0) if w in B else real(0)) == (X(n, w) if w in C else 0) - c * (real(1) if w in C else real(0)) = linarith(i1, k, j1)
                l: (X(Suc(n), w) if w in C else 0) - c * (real(1) if w in C else real(0)) <= (max(X(Suc(n), w) - c, 0) if w in B else real(0)) = linarith(i3, k, j2)
            both: (max(X(n, w) - c, 0) if w in B else real(0)) == (X(n, w) if w in C else 0) - c * (real(1) if w in C else real(0)) and (X(Suc(n), w) if w in C else 0) - c * (real(1) if w in C else real(0)) <= (max(X(Suc(n), w) - c, 0) if w in B else real(0)) = L.conjI(e, l)
        bb: (max(X(n, w) - c, 0) if w in B else real(0)) == (X(n, w) if w in C else 0) - c * (real(1) if w in C else real(0)) and (X(Suc(n), w) if w in C else 0) - c * (real(1) if w in C else real(0)) <= (max(X(Suc(n), w) - c, 0) if w in B else real(0)) = auto
    for w in a:
        k0: (max(X(n, w) - c, 0) if w in B else real(0)) == (X(n, w) if w in C else 0) - c * (real(1) if w in C else real(0)) and (X(Suc(n), w) if w in C else 0) - c * (real(1) if w in C else real(0)) <= (max(X(Suc(n), w) - c, 0) if w in B else real(0)) = bb
        e0: (max(X(n, w) - c, 0) if w in B else real(0)) == (X(n, w) if w in C else 0) - c * (real(1) if w in C else real(0)) = L.conjD1(k0)
        ee: (X(n, w) if w in C else 0) - c * (real(1) if w in C else real(0)) == (max(X(n, w) - c, 0) if w in B else real(0)) = linarith(e0)
    for w in a:
        k0: (max(X(n, w) - c, 0) if w in B else real(0)) == (X(n, w) if w in C else 0) - c * (real(1) if w in C else real(0)) and (X(Suc(n), w) if w in C else 0) - c * (real(1) if w in C else real(0)) <= (max(X(Suc(n), w) - c, 0) if w in B else real(0)) = bb
        ll: (X(Suc(n), w) if w in C else 0) - c * (real(1) if w in C else real(0)) <= (max(X(Suc(n), w) - c, 0) if w in B else real(0)) = L.conjD2(k0)
    rr: t1 - c * P(C) == t1 - c * P(C) = L.eq_refl
    d3: has_expect(M, P, lambda w: max(X(n, w) - c, 0) if w in B else real(0), t1 - c * P(C)) = L.expect_same(d1, ee, rr)
    u: p == t1 - c * P(C) = L.expect_unique(hp, d3)
    v: t2 - c * P(C) <= q = L.expect_mono(d2, hq, ll)
    return linarith(u, v, s)


@theorem(theory="probability")
def psum_split_if(y: Fn[nat, real], Q: Fn[nat, bool], n: nat):
    show(psum(lambda k: y(Suc(k)) - y(k) if Q(k) else real(0), n) + psum(lambda k: y(Suc(k)) - y(k) if ~Q(k) else real(0), n) == y(n) - y(0))
    match n:
        case 0:
            z1: psum(lambda k: y(Suc(k)) - y(k) if Q(k) else real(0), 0) == 0 = L.psum_def_1
            z2: psum(lambda k: y(Suc(k)) - y(k) if ~Q(k) else real(0), 0) == 0 = L.psum_def_1
            r: psum(lambda k: y(Suc(k)) - y(k) if Q(k) else real(0), 0) + psum(lambda k: y(Suc(k)) - y(k) if ~Q(k) else real(0), 0) == y(0) - y(0) = linarith(z1, z2)
        case Suc(m):
            ih: psum(lambda k: y(Suc(k)) - y(k) if Q(k) else real(0), m) + psum(lambda k: y(Suc(k)) - y(k) if ~Q(k) else real(0), m) == y(m) - y(0) = psum_split_if(y, Q, m)
            s1: psum(lambda k: y(Suc(k)) - y(k) if Q(k) else real(0), Suc(m)) == psum(lambda k: y(Suc(k)) - y(k) if Q(k) else real(0), m) + (y(Suc(m)) - y(m) if Q(m) else real(0)) = L.psum_def_2
            s2: psum(lambda k: y(Suc(k)) - y(k) if ~Q(k) else real(0), Suc(m)) == psum(lambda k: y(Suc(k)) - y(k) if ~Q(k) else real(0), m) + (y(Suc(m)) - y(m) if ~Q(m) else real(0)) = L.psum_def_2
            if Q(m):
                k: Q(m)
                i1: (y(Suc(m)) - y(m) if Q(m) else real(0)) == y(Suc(m)) - y(m) = L.if_P1(k)
                nk: ~~Q(m) = by(blast, k)
                i2: (y(Suc(m)) - y(m) if ~Q(m) else real(0)) == 0 = L.if_not_P(nk)
                r: psum(lambda k: y(Suc(k)) - y(k) if Q(k) else real(0), Suc(m)) + psum(lambda k: y(Suc(k)) - y(k) if ~Q(k) else real(0), Suc(m)) == y(Suc(m)) - y(0) = linarith(ih, s1, s2, i1, i2)
            else:
                k: ~Q(m)
                i1: (y(Suc(m)) - y(m) if Q(m) else real(0)) == 0 = L.if_not_P(k)
                i2: (y(Suc(m)) - y(m) if ~Q(m) else real(0)) == y(Suc(m)) - y(m) = L.if_P1(k)
                r: psum(lambda k: y(Suc(k)) - y(k) if Q(k) else real(0), Suc(m)) + psum(lambda k: y(Suc(k)) - y(k) if ~Q(k) else real(0), Suc(m)) == y(Suc(m)) - y(0) = linarith(ih, s1, s2, i1, i2)
            r2: psum(lambda k: y(Suc(k)) - y(k) if Q(k) else real(0), Suc(m)) + psum(lambda k: y(Suc(k)) - y(k) if ~Q(k) else real(0), Suc(m)) == y(Suc(m)) - y(0) = auto


@theorem(theory="probability")
def upcross_expect(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], a1: real, b: real, n: nat, p: real, p0: real):
    "The expected number of upcrossings of a submartingale up to time n."
    h, ab, hp, hp0 = given(submartingale(M, P, F, X), a1 < b,
                           has_expect(M, P, lambda w: max(X(n, w) - a1, 0), p),
                           has_expect(M, P, lambda w: max(X(0, w) - a1, 0), p0))
    show(any(has_expect(M, P, lambda w: upcrossings(lambda k: X(k, w), a1, b, n), e) and (b - a1) * e <= p - p0 for e in real))
    sp = L.expect_space(hp)
    sg = L.prob_space_sigma(sp)
    s0 = L.submartingale_def(h)
    f: filtration(M, F) = L.conjD1(s0)
    rvF = L.conjD1(L.conjD2(s0))
    exX = L.conjD1(L.conjD2(L.conjD2(s0)))
    for k in nat:
        rk: random_var(F(k), X(k)) = rvF
    pos: 0 < b - a1 = linarith(ab)

    def U(w: a):
        return upcrossings(lambda k: X(k, w), a1, b, n)

    ru: random_var(M, lambda w: upcrossings(lambda k: X(k, w), a1, b, n)) = L.upcross_rv(f, rk)
    for w in a:
        bd = L.upcrossings_bounds(u=lambda k: X(k, w), a1=a1, b=b, n=n)
        l0: -(real(n)) <= U(w) = linarith(L.conjD1(bd), L.real_pos(n=n))
        l1: U(w) <= real(n) = L.conjD2(bd)
    ex: any(has_expect(M, P, lambda w: upcrossings(lambda k: X(k, w), a1, b, n), e) for e in real) = L.expect_bounded(sp, ru, l0, l1)
    e, he = choose(ex)

    def Y(k: nat, w: a):
        return max(X(k, w) - a1, 0)

    def H(k: nat, w: a):
        return upcross_held(lambda m: X(m, w), a1, b, k)

    def G(k: nat, w: a):
        return Y(Suc(k), w) - Y(k, w) if ~H(k, w) else real(0)

    for k in nat:
        xk: any(has_expect(M, P, X(k), z) for z in real) = exX
        z, hz = choose(xk)
        ey: any(has_expect(M, P, lambda w: Y(k, w), r) for r in real) = L.expect_pos_part(hz, c=a1)
    for k in nat:
        fk: sigma_algebra(F(k)) = L.filtration_sigma(f)
        h0: {w for w in a if H(k, w)} in F(k) = L.upcross_held_event(f, rk, n=k, a1=a1, b=b)
        nh: {w for w in a if ~H(k, w)} in F(k) = L.event_not(fk, h0)
        nhM: {w for w in a if ~H(k, w)} in M = L.filtration_sub(f, nh)
        kk: k <= Suc(k) = linarith
        nh1: {w for w in a if ~H(k, w)} in F(Suc(k)) = L.filtration_later(f, nh, kk)
    for k in nat:
        B = {w for w in a if ~H(k, w)}
        eyk: any(has_expect(M, P, lambda w: Y(k, w), r) for r in real) = ey
        r0, hr0 = choose(eyk)
        eyk1: any(has_expect(M, P, lambda w: Y(Suc(k), w), r) for r in real) = ey
        r1, hr1 = choose(eyk1)
        bm: B in M = nhM
        bF: B in F(k) = nh
        g1: any(has_expect(M, P, lambda w: Y(k, w) if w in B else 0, t) for t in real) = L.expect_restrict(hr0, bm)
        t1, h1 = choose(g1)
        g2: any(has_expect(M, P, lambda w: Y(Suc(k), w) if w in B else 0, t) for t in real) = L.expect_restrict(hr1, bm)
        t2, h2 = choose(g2)
        st: t1 <= t2 = L.submart_pos_step(h, bF, h1, h2)
        d: has_expect(M, P, lambda w: (Y(Suc(k), w) if w in B else 0) - (Y(k, w) if w in B else 0), t2 - t1) = L.expect_sub(h2, h1)
        for w in a:
            mc: (w in B) == ~H(k, w) = L.member_collect
            if w in B:
                y: w in B
                y2: ~H(k, w) = by(auto, mc, y)
                i1: (Y(Suc(k), w) if w in B else 0) == Y(Suc(k), w) = L.if_P1(y)
                i2: (Y(k, w) if w in B else 0) == Y(k, w) = L.if_P1(y)
                i3: G(k, w) == Y(Suc(k), w) - Y(k, w) = L.if_P1(y2)
                q: (Y(Suc(k), w) if w in B else 0) - (Y(k, w) if w in B else 0) == G(k, w) = linarith(i1, i2, i3)
            else:
                no: ~(w in B)
                no2: ~~H(k, w) = by(auto, mc, no)
                i1: (Y(Suc(k), w) if w in B else 0) == 0 = L.if_not_P(no)
                i2: (Y(k, w) if w in B else 0) == 0 = L.if_not_P(no)
                i3: G(k, w) == 0 = L.if_not_P(no2)
                q: (Y(Suc(k), w) if w in B else 0) - (Y(k, w) if w in B else 0) == G(k, w) = linarith(i1, i2, i3)
            qq: (Y(Suc(k), w) if w in B else 0) - (Y(k, w) if w in B else 0) == G(k, w) = auto
        rr: t2 - t1 == t2 - t1 = L.eq_refl
        dg: has_expect(M, P, lambda w: G(k, w), t2 - t1) = L.expect_same(d, qq, rr)
        nn: 0 <= t2 - t1 = linarith(st)
        gk: any(has_expect(M, P, lambda w: G(k, w), t) and 0 <= t for t in real) = by(L.conjI(dg, nn), witness=t2 - t1)
    sk: any(all(has_expect(M, P, lambda w: G(k, w), g(k)) and 0 <= g(k) for k in nat) for g in Fn[nat, real]) = by(L.skolem_thm, gk)
    g, hg = choose(sk)
    for k in nat:
        g1: has_expect(M, P, lambda w: G(k, w), g(k)) = L.conjD1(hg)
    for k in nat:
        g2: 0 <= g(k) = L.conjD2(hg)
    gs: has_expect(M, P, lambda w: psum(lambda k: G(k, w), n), psum(g, n)) = L.expect_psum(sp, g1, X=G)
    gnn: 0 <= psum(g, n) = L.psum_nonneg(g2)
    d1: has_expect(M, P, lambda w: max(X(n, w) - a1, 0) - max(X(0, w) - a1, 0), p - p0) = L.expect_sub(hp, hp0)
    d2: has_expect(M, P, lambda w: (max(X(n, w) - a1, 0) - max(X(0, w) - a1, 0)) - psum(lambda k: G(k, w), n), (p - p0) - psum(g, n)) = L.expect_sub(d1, gs)
    sc: has_expect(M, P, lambda w: (b - a1) * upcrossings(lambda k: X(k, w), a1, b, n), (b - a1) * e) = L.expect_scale(he)
    for w in a:
        def y(k: nat):
            return Y(k, w)

        def Q(k: nat):
            return H(k, w)

        for k in nat:
            yk: y(k) == max(X(k, w) - a1, 0) = L.eq_refl
            y0: 0 <= y(k) = by(arith)
        same: upcrossings(y, 0, b - a1, n) == upcrossings(lambda k: X(k, w), a1, b, n) = L.upcross_shift(ab, yk, u=lambda k: X(k, w), n=n)
        gains: (b - a1) * upcrossings(y, 0, b - a1, n) + (y(n) if upcross_held(y, 0, b - a1, n) else real(0)) <= psum(lambda k: y(Suc(k)) - y(k) if upcross_held(y, 0, b - a1, k) else real(0), n) = L.upcross_gains(pos, y0, n=n)
        for k in nat:
            hh: upcross_held(y, 0, b - a1, k) == Q(k) = L.upcross_shift_held(ab, yk, u=lambda m: X(m, w), n=k)
            if k < n:
                if upcross_held(y, 0, b - a1, k):
                    c1: upcross_held(y, 0, b - a1, k)
                    c2: Q(k) = by(auto, c1, hh)
                    i1: (y(Suc(k)) - y(k) if upcross_held(y, 0, b - a1, k) else real(0)) == y(Suc(k)) - y(k) = L.if_P1(c1)
                    i2: (y(Suc(k)) - y(k) if Q(k) else real(0)) == y(Suc(k)) - y(k) = L.if_P1(c2)
                    q: (y(Suc(k)) - y(k) if upcross_held(y, 0, b - a1, k) else real(0)) == (y(Suc(k)) - y(k) if Q(k) else real(0)) = linarith(i1, i2)
                else:
                    c1: ~upcross_held(y, 0, b - a1, k)
                    c2: ~Q(k) = by(auto, c1, hh)
                    i1: (y(Suc(k)) - y(k) if upcross_held(y, 0, b - a1, k) else real(0)) == 0 = L.if_not_P(c1)
                    i2: (y(Suc(k)) - y(k) if Q(k) else real(0)) == 0 = L.if_not_P(c2)
                    q: (y(Suc(k)) - y(k) if upcross_held(y, 0, b - a1, k) else real(0)) == (y(Suc(k)) - y(k) if Q(k) else real(0)) = linarith(i1, i2)
                qq: (y(Suc(k)) - y(k) if upcross_held(y, 0, b - a1, k) else real(0)) == (y(Suc(k)) - y(k) if Q(k) else real(0)) = auto
        cg: psum(lambda k: y(Suc(k)) - y(k) if upcross_held(y, 0, b - a1, k) else real(0), n) == psum(lambda k: y(Suc(k)) - y(k) if Q(k) else real(0), n) = L.psum_cong(qq)
        sp2: psum(lambda k: y(Suc(k)) - y(k) if Q(k) else real(0), n) + psum(lambda k: y(Suc(k)) - y(k) if ~Q(k) else real(0), n) == y(n) - y(0) = L.psum_split_if
        gg: psum(lambda k: G(k, w), n) == psum(lambda k: y(Suc(k)) - y(k) if ~Q(k) else real(0), n) = L.eq_refl
        ynn: 0 <= y(n) = y0
        if upcross_held(y, 0, b - a1, n):
            c3: upcross_held(y, 0, b - a1, n)
            i4: (y(n) if upcross_held(y, 0, b - a1, n) else real(0)) == y(n) = L.if_P1(c3)
            hn: 0 <= (y(n) if upcross_held(y, 0, b - a1, n) else real(0)) = linarith(i4, ynn)
        else:
            c3: ~upcross_held(y, 0, b - a1, n)
            i4: (y(n) if upcross_held(y, 0, b - a1, n) else real(0)) == 0 = L.if_not_P(c3)
            hn: 0 <= (y(n) if upcross_held(y, 0, b - a1, n) else real(0)) = linarith(i4)
        prod: (b - a1) * upcrossings(y, 0, b - a1, n) == (b - a1) * upcrossings(lambda k: X(k, w), a1, b, n) = by(auto, same)
        yn: y(n) == max(X(n, w) - a1, 0) = yk
        yz: y(0) == max(X(0, w) - a1, 0) = yk
        fin: (b - a1) * upcrossings(lambda k: X(k, w), a1, b, n) <= (max(X(n, w) - a1, 0) - max(X(0, w) - a1, 0)) - psum(lambda k: G(k, w), n) = linarith(gains, hn, cg, sp2, gg, prod, yn, yz)
    m: (b - a1) * e <= (p - p0) - psum(g, n) = L.expect_mono(sc, d2, fin)
    le: (b - a1) * e <= p - p0 = linarith(m, gnn)
    return by(L.conjI(he, le), witness=e)


@theorem(theory="probability")
def upcross_total(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], a1: real, b: real, C: real):
    "The expected total number of upcrossings of a submartingale with bounded positive parts."
    h, ab, hC = given(submartingale(M, P, F, X), a1 < b,
                      all(all(implies(has_expect(M, P, lambda w: max(X(n, w), 0), p), p <= C) for p in real) for n in nat))
    show(P({w for w in a if any(seq_lim(lambda n: upcrossings(lambda k: X(k, w), a1, b, n), v) for v in real)}) == 1 and any(any(has_expect(M, P, U, l) and (b - a1) * l <= C + abs(a1) and P({w for w in a if seq_lim(lambda n: upcrossings(lambda k: X(k, w), a1, b, n), U(w))}) == 1 for l in real) for U in Fn[a, real]))
    s0 = L.submartingale_def(h)
    f: filtration(M, F) = L.conjD1(s0)
    exX = L.conjD1(L.conjD2(L.conjD2(s0)))
    pos: 0 < b - a1 = linarith(ab)
    for n in nat:
        xn: any(has_expect(M, P, X(n), z) for z in real) = exX
        z, hz = choose(xn)
        e1: any(has_expect(M, P, lambda w: max(X(n, w) - a1, 0), r) for r in real) = L.expect_pos_part(hz, c=a1)
    x0: any(has_expect(M, P, lambda w: max(X(0, w) - a1, 0), r) for r in real) = e1
    p0, hp0 = choose(x0)
    sp = L.expect_space(hp0)
    D = (C + abs(a1)) / (b - a1)
    for n in nat:
        xn: any(has_expect(M, P, lambda w: max(X(n, w) - a1, 0), r) for r in real) = e1
        p, hp = choose(xn)
        ue: any(has_expect(M, P, lambda w: upcrossings(lambda k: X(k, w), a1, b, n), e) and (b - a1) * e <= p - p0 for e in real) = L.upcross_expect(h, ab, hp, hp0)
        e, he = choose(ue)
        ee: has_expect(M, P, lambda w: upcrossings(lambda k: X(k, w), a1, b, n), e) = L.conjD1(he)
        le1: (b - a1) * e <= p - p0 = L.conjD2(he)
        xz: any(has_expect(M, P, X(n), z) for z in real) = exX
        z, hz = choose(xz)
        mp: any(has_expect(M, P, lambda w: max(X(n, w) - 0, 0), r) for r in real) = L.expect_pos_part(hz, c=real(0))
        m0, hm0 = choose(mp)
        for w in a:
            q: max(X(n, w) - 0, 0) == max(X(n, w), 0) = by(arith)
        rr: m0 == m0 = L.eq_refl
        hm: has_expect(M, P, lambda w: max(X(n, w), 0), m0) = L.expect_same(hm0, q, rr)
        bnd: m0 <= C = by(hC, hm)
        k: has_expect(M, P, lambda w: abs(a1), abs(a1)) = L.expect_const(sp)
        d: has_expect(M, P, lambda w: max(X(n, w), 0) + abs(a1), m0 + abs(a1)) = L.expect_add(hm, k)
        for w in a:
            q2: max(X(n, w) - a1, 0) <= max(X(n, w), 0) + abs(a1) = by(arith)
        pb: p <= m0 + abs(a1) = L.expect_mono(hp, d, q2)
        for w in a:
            nn: 0 <= max(X(0, w) - a1, 0) = by(arith)
        z1: 0 <= p0 = L.expect_nonneg(hp0, nn)
        le2: (b - a1) * e <= C + abs(a1) = linarith(le1, pb, bnd, z1)
        cm: e * (b - a1) == (b - a1) * e = ring
        le4: e * (b - a1) <= C + abs(a1) = linarith(cm, le2)
        iq: (e <= (C + abs(a1)) / (b - a1)) == (e * (b - a1) <= C + abs(a1)) = L.real_le_rdiv_eq(pos)
        le3: e <= D = by(auto, iq, le4)
        res: has_expect(M, P, lambda w: upcrossings(lambda k: X(k, w), a1, b, n), e) and e <= D = L.conjI(ee, le3)
        each: any(has_expect(M, P, lambda w: upcrossings(lambda k: X(k, w), a1, b, n), e2) and e2 <= D for e2 in real) = by(res, witness=e)
    sk: any(all(has_expect(M, P, lambda w: upcrossings(lambda k: X(k, w), a1, b, n), q(n)) and q(n) <= D for n in nat) for q in Fn[nat, real]) = by(L.skolem_thm, each)
    q, hq = choose(sk)
    for n in nat:
        qe: has_expect(M, P, lambda w: upcrossings(lambda k: X(k, w), a1, b, n), q(n)) = L.conjD1(hq)
    for n in nat:
        qd: q(n) <= D = L.conjD2(hq)
    for n in nat:
        for w in a:
            st = L.upcrossings_step_bounds(u=lambda k: X(k, w), a1=a1, b=b, n=n)
            mo: upcrossings(lambda k: X(k, w), a1, b, n) <= upcrossings(lambda k: X(k, w), a1, b, Suc(n)) = L.conjD1(st)
    for n in nat:
        e1n: has_expect(M, P, lambda w: upcrossings(lambda k: X(k, w), a1, b, n), q(n)) = qe
        e2n: has_expect(M, P, lambda w: upcrossings(lambda k: X(k, w), a1, b, Suc(n)), q(Suc(n))) = qe
        for w in a:
            mm: upcrossings(lambda k: X(k, w), a1, b, n) <= upcrossings(lambda k: X(k, w), a1, b, Suc(n)) = mo
        qm: q(n) <= q(Suc(n)) = L.expect_mono(e1n, e2n, mm)
    ex: any(seq_lim(q, l) and l <= D for l in real) = L.seq_lim_increasing(qm, qd)
    l, hl = choose(ex)
    lim: seq_lim(q, l) = L.conjD1(hl)
    ld: l <= D = L.conjD2(hl)
    iq: (l <= (C + abs(a1)) / (b - a1)) == (l * (b - a1) <= C + abs(a1)) = L.real_le_rdiv_eq(pos)
    lm: l * (b - a1) <= C + abs(a1) = by(auto, iq, ld)
    cm: l * (b - a1) == (b - a1) * l = ring
    bl: (b - a1) * l <= C + abs(a1) = linarith(cm, lm)
    bz: any(has_expect(M, P, Y, l) and P({w for w in a if seq_lim(lambda n: upcrossings(lambda k: X(k, w), a1, b, n), Y(w))}) == 1 for Y in Fn[a, real]) = L.beppo_levi(qe, mo, lim)
    U, hU = choose(bz)
    u1: has_expect(M, P, U, l) = L.conjD1(hU)
    u2: P({w for w in a if seq_lim(lambda n: upcrossings(lambda k: X(k, w), a1, b, n), U(w))}) == 1 = L.conjD2(hU)
    r: has_expect(M, P, U, l) and (b - a1) * l <= C + abs(a1) and P({w for w in a if seq_lim(lambda n: upcrossings(lambda k: X(k, w), a1, b, n), U(w))}) == 1 = L.conjI(u1, L.conjI(bl, u2))
    r1: any(has_expect(M, P, U, z) and (b - a1) * z <= C + abs(a1) and P({w for w in a if seq_lim(lambda n: upcrossings(lambda k: X(k, w), a1, b, n), U(w))}) == 1 for z in real) = by(r, witness=l)
    dv: P({w for w in a if any(seq_lim(lambda n: upcrossings(lambda k: X(k, w), a1, b, n), v) for v in real)}) == 1 = L.prob_diverges(qe, mo, lim)
    ex2: any(any(has_expect(M, P, V, z) and (b - a1) * z <= C + abs(a1) and P({w for w in a if seq_lim(lambda n: upcrossings(lambda k: X(k, w), a1, b, n), V(w))}) == 1 for z in real) for V in Fn[a, real]) = by(r1, witness=U)
    return L.conjI(dv, ex2)


@theorem(theory="probability")
def upcross_unbounded(u: Fn[nat, real], a1: real, b: real, k: nat):
    "A sequence that keeps returning below a and above b has ever more upcrossings."
    ab, lo, hi = given(a1 < b, all(any(N <= n and u(n) <= a1 for n in nat) for N in nat),
                       all(any(N <= n and b <= u(n) for n in nat) for N in nat))
    show(any(real(k) <= upcrossings(u, a1, b, n) for n in nat))
    match k:
        case 0:
            z: upcrossings(u, a1, b, 0) == 0 = L.upcrossings_zero
            z2: real(nat(0)) == 0 = L.real_zero_def
            r: real(nat(0)) <= upcrossings(u, a1, b, 0) = linarith(z, z2)
            return by(r, witness=0)
        case Suc(j):
            ih: any(real(j) <= upcrossings(u, a1, b, n) for n in nat) = upcross_unbounded(u, a1, b, j)
            n, hn = choose(ih)
            l0: any(n <= i and u(i) <= a1 for i in nat) = lo
            i, hi1 = choose(l0)
            ni: n <= i = L.conjD1(hi1)
            ui: u(i) <= a1 = L.conjD2(hi1)
            h0: any(i <= t and b <= u(t) for t in nat) = hi
            t0, ht0 = choose(h0)
            def Q(t: nat):
                return i <= t and b <= u(t)

            qt: Q(t0) = ht0
            fi: any(Q(t) and ~any(m < t and Q(m) for m in nat) for t in nat) = L.first_index(qt)
            t, ht = choose(fi)
            q: i <= t and b <= u(t) = L.conjD1(ht)
            least: ~any(m < t and i <= m and b <= u(m) for m in nat) = by(blast, L.conjD2(ht))
            it: i <= t = L.conjD1(q)
            bt: b <= u(t) = L.conjD2(q)
            if t == i:
                e: t == i
                c: b <= u(i) = by(e, bt)
                bad: False = linarith(c, ui, ab)
            ne: ~(t == i) = auto
            lt: i < t = linarith(it, ne)
            sx: any(t == i + Suc(d) for d in nat) = by(L.less_exist, lt)
            d, hd0 = choose(sx)
            s = i + d
            hs: t == Suc(s) = linarith(hd0)
            is1: i <= s = linarith
            for m in nat:
                if i <= m:
                    im: i <= m
                    if m <= s:
                        ms: m <= s
                        mt: m < t = linarith(ms, hs)
                        w: u(m) < b = by(blast, least, im, mt)
            held: upcross_held(u, a1, b, s) == any(i1 <= s and u(i1) <= a1 and all(implies(i1 <= m, implies(m <= s, u(m) < b)) for m in nat) for i1 in nat) = L.upcross_held_def
            ex: any(i1 <= s and u(i1) <= a1 and all(implies(i1 <= m, implies(m <= s, u(m) < b)) for m in nat) for i1 in nat) = by(blast, is1, ui, w)
            hd: upcross_held(u, a1, b, s) = by(auto, held, ex)
            bs: b <= u(Suc(s)) = by(hs, bt)
            c3: upcross_held(u, a1, b, s) and b <= u(Suc(s)) = L.conjI(hd, bs)
            us: upcrossings(u, a1, b, Suc(s)) == upcrossings(u, a1, b, s) + (real(1) if upcross_held(u, a1, b, s) and b <= u(Suc(s)) else real(0)) = L.upcrossings_Suc
            i1: (real(1) if upcross_held(u, a1, b, s) and b <= u(Suc(s)) else real(0)) == 1 = L.if_P1(c3)
            ns: n <= s = linarith(ni, is1)
            mono: upcrossings(u, a1, b, n) <= upcrossings(u, a1, b, s) = L.upcrossings_mono(ns)
            sj: real(j + 1) == real(j) + 1 = arith
            r: real(j + 1) <= upcrossings(u, a1, b, Suc(s)) = linarith(us, i1, mono, hn, sj)
            return by(r, witness=Suc(s))


@theorem(theory="probability")
def grid_between(x: real, y: real):
    "A grid interval inside any interval."
    h = given(x < y)
    show(any(any(any(any(x < real(i) / (real(m) + 1) - real(j) / (real(m) + 1) and real(i) / (real(m) + 1) - real(j) / (real(m) + 1) + 1 / (real(k) + 1) < y for k in nat) for m in nat) for j in nat) for i in nat))
    mid: x < (x + y) / 2 = linarith(h)
    f: any(any(any(x < real(i) / (real(n) + 1) - real(j) / (real(n) + 1) and real(i) / (real(n) + 1) - real(j) / (real(n) + 1) < (x + y) / 2 for j in nat) for i in nat) for n in nat) = L.fraction_between(mid)
    m, f1 = choose(f)
    i, f2 = choose(f1)
    j, f3 = choose(f2)
    g = real(i) / (real(m) + 1) - real(j) / (real(m) + 1)
    lo: x < g = L.conjD1(f3)
    up: g < (x + y) / 2 = L.conjD2(f3)
    pos: 0 < y - (x + y) / 2 = linarith(h)
    si: any(all(implies(N <= n, 1 / (real(n) + 1) < y - (x + y) / 2) for n in nat) for N in nat) = L.small_inverse(pos)
    k, hk = choose(si)
    kk: k <= k = linarith
    sm: 1 / (real(k) + 1) < y - (x + y) / 2 = by(hk, kk)
    top: g + 1 / (real(k) + 1) < y = linarith(up, sm)
    r: x < g and g + 1 / (real(k) + 1) < y = L.conjI(lo, top)
    r1: any(x < real(i) / (real(m) + 1) - real(j) / (real(m) + 1) and real(i) / (real(m) + 1) - real(j) / (real(m) + 1) + 1 / (real(q) + 1) < y for q in nat) = by(r, witness=k)
    r2: any(any(x < real(i) / (real(p) + 1) - real(j) / (real(p) + 1) and real(i) / (real(p) + 1) - real(j) / (real(p) + 1) + 1 / (real(q) + 1) < y for q in nat) for p in nat) = by(r1, witness=m)
    r3: any(any(any(x < real(i) / (real(p) + 1) - real(c) / (real(p) + 1) and real(i) / (real(p) + 1) - real(c) / (real(p) + 1) + 1 / (real(q) + 1) < y for q in nat) for p in nat) for c in nat) = by(r2, witness=j)
    return by(r3, witness=i)


@theorem(theory="probability")
def no_oscillation(u: Fn[nat, real], x: real, y: real):
    "Bounded upcrossings of every grid interval leave no oscillation."
    G, xy = given(all(all(all(all(any(all(upcrossings(u, real(i) / (real(m) + 1) - real(j) / (real(m) + 1), real(i) / (real(m) + 1) - real(j) / (real(m) + 1) + 1 / (real(k) + 1), n) <= B for n in nat) for B in real) for k in nat) for m in nat) for j in nat) for i in nat), x < y)
    show(~(all(any(N <= n and u(n) <= x for n in nat) for N in nat) and all(any(N <= n and y <= u(n) for n in nat) for N in nat)))
    if all(any(N <= n and u(n) <= x for n in nat) for N in nat) and all(any(N <= n and y <= u(n) for n in nat) for N in nat):
        both: all(any(N <= n and u(n) <= x for n in nat) for N in nat) and all(any(N <= n and y <= u(n) for n in nat) for N in nat)
        lo = L.conjD1(both)
        hi = L.conjD2(both)
        gb: any(any(any(any(x < real(i) / (real(m) + 1) - real(j) / (real(m) + 1) and real(i) / (real(m) + 1) - real(j) / (real(m) + 1) + 1 / (real(k) + 1) < y for k in nat) for m in nat) for j in nat) for i in nat) = L.grid_between(xy)
        i, g1 = choose(gb)
        j, g2 = choose(g1)
        m, g3 = choose(g2)
        k, g4 = choose(g3)
        g = real(i) / (real(m) + 1) - real(j) / (real(m) + 1)
        t = g + 1 / (real(k) + 1)
        xg: x < g = L.conjD1(g4)
        ty: t < y = L.conjD2(g4)
        sp: 0 < 1 / (real(k) + 1) = L.small_inverse_pos
        gt: g < t = linarith(sp)
        for N in nat:
            l0: any(N <= n and u(n) <= x for n in nat) = lo
            n1, h1 = choose(l0)
            a1: N <= n1 = L.conjD1(h1)
            a2: u(n1) <= x = L.conjD2(h1)
            a3: u(n1) <= g = linarith(a2, xg)
            lg: any(N <= n and u(n) <= g for n in nat) = by(L.conjI(a1, a3), witness=n1)
        for N in nat:
            h0: any(N <= n and y <= u(n) for n in nat) = hi
            n2, h2 = choose(h0)
            b1: N <= n2 = L.conjD1(h2)
            b2: y <= u(n2) = L.conjD2(h2)
            b3: t <= u(n2) = linarith(b2, ty)
            ut: any(N <= n and t <= u(n) for n in nat) = by(L.conjI(b1, b3), witness=n2)
        bx: any(all(upcrossings(u, g, t, n) <= B for n in nat) for B in real) = G
        B, hB = choose(bx)
        ar: any(B < real(c) for c in nat) = L.real_arch_lt
        c, hc = choose(ar)
        un: any(real(c) <= upcrossings(u, g, t, n) for n in nat) = L.upcross_unbounded(gt, lg, ut, k=c)
        n3, h3 = choose(un)
        h4: upcrossings(u, g, t, n3) <= B = hB
        bad: False = linarith(h3, h4, hc)
    return auto


@theorem(theory="probability")
def seq_eventually_above(u: Fn[nat, real], c: real):
    "What is not below c infinitely often is eventually above c."
    h = given(~all(any(N <= n and u(n) <= c for n in nat) for N in nat))
    show(any(all(implies(N <= n, c < u(n)) for n in nat) for N in nat))
    if ~any(all(implies(N <= n, c < u(n)) for n in nat) for N in nat):
        no: ~any(all(implies(N <= n, c < u(n)) for n in nat) for N in nat)
        for N in nat:
            if ~any(N <= n and u(n) <= c for n in nat):
                no2: ~any(N <= n and u(n) <= c for n in nat)
                for n in nat:
                    if N <= n:
                        l: N <= n
                        if u(n) <= c:
                            le: u(n) <= c
                            ex: any(N <= m and u(m) <= c for m in nat) = by(L.conjI(l, le), witness=n)
                            bad: False = auto
                        nl: ~(u(n) <= c) = auto
                        gt: c < u(n) = linarith(nl)
                ex2: any(all(implies(M <= n, c < u(n)) for n in nat) for M in nat) = by(gt, witness=N)
                bad2: False = auto
            fr: any(N <= n and u(n) <= c for n in nat) = auto
        bad3: False = by(auto, h, fr)
    return auto


@theorem(theory="probability")
def seq_eventually_below(u: Fn[nat, real], c: real):
    h = given(~all(any(N <= n and c <= u(n) for n in nat) for N in nat))
    show(any(all(implies(N <= n, u(n) < c) for n in nat) for N in nat))
    if ~any(all(implies(N <= n, u(n) < c) for n in nat) for N in nat):
        no: ~any(all(implies(N <= n, u(n) < c) for n in nat) for N in nat)
        for N in nat:
            if ~any(N <= n and c <= u(n) for n in nat):
                no2: ~any(N <= n and c <= u(n) for n in nat)
                for n in nat:
                    if N <= n:
                        l: N <= n
                        if c <= u(n):
                            le: c <= u(n)
                            ex: any(N <= m and c <= u(m) for m in nat) = by(L.conjI(l, le), witness=n)
                            bad: False = auto
                        nl: ~(c <= u(n)) = auto
                        gt: u(n) < c = linarith(nl)
                ex2: any(all(implies(M <= n, u(n) < c) for n in nat) for M in nat) = by(gt, witness=N)
                bad2: False = auto
            fr: any(N <= n and c <= u(n) for n in nat) = auto
        bad3: False = by(auto, h, fr)
    return auto


@theorem(theory="probability")
def real_seq_converges(u: Fn[nat, real], x0: real, y0: real):
    "A sequence without oscillation that returns to a bounded range converges."
    G, lo, hi = given(all(all(implies(x < y, ~(all(any(N <= n and u(n) <= x for n in nat) for N in nat) and all(any(N <= n and y <= u(n) for n in nat) for N in nat))) for y in real) for x in real),
                      all(any(N <= n and u(n) <= x0 for n in nat) for N in nat),
                      all(any(N <= n and y0 <= u(n) for n in nat) for N in nat))
    show(any(seq_lim(u, l) for l in real))
    d1: y0 - 1 < y0 = linarith
    no1: ~(all(any(N <= n and u(n) <= y0 - 1 for n in nat) for N in nat) and all(any(N <= n and y0 <= u(n) for n in nat) for N in nat)) = by(G, d1)
    nb: ~all(any(N <= n and u(n) <= y0 - 1 for n in nat) for N in nat) = by(auto, no1, hi)
    ev: any(all(implies(N <= n, y0 - 1 < u(n)) for n in nat) for N in nat) = L.seq_eventually_above(nb)
    N0, h0 = choose(ev)

    def v(k: nat):
        return -(u(k))

    pf: any(all(implies(r < N0, v(r) <= C) for r in nat) for C in real) = L.prefix_bounded
    C, hC = choose(pf)
    bound = max(C, 1 - y0)
    for k in nat:
        if k < N0:
            kl: k < N0
            c1: v(k) <= C = hC
            c2: v(k) <= bound = by(arith, c1)
        else:
            kn: ~(k < N0)
            ge: N0 <= k = linarith(kn)
            c3: y0 - 1 < u(k) = h0
            c2: v(k) <= bound = by(arith, c3)
        vb: v(k) <= bound = auto
    for N in nat:
        ts: any(all(implies(N <= k, v(k) <= s) for k in nat) and all(implies(all(implies(N <= k, v(k) <= c) for k in nat), s <= c) for c in real) for s in real) = L.tail_sup(vb, v=v, n=N, b=bound)
        s, hs = choose(ts)
        s1: all(implies(N <= k, v(k) <= s) for k in nat) = L.conjD1(hs)
        s2: all(implies(all(implies(N <= k, v(k) <= c) for k in nat), s <= c) for c in real) = L.conjD2(hs)
        for k in nat:
            if N <= k:
                l: N <= k
                a1: v(k) <= s = s1
                a2: -(s) <= u(k) = linarith(a1)
        for c in real:
            if all(implies(N <= k, c <= u(k)) for k in nat):
                al: all(implies(N <= k, c <= u(k)) for k in nat)
                for k in nat:
                    if N <= k:
                        l: N <= k
                        b1: c <= u(k) = al
                        b2: v(k) <= -(c) = linarith(b1)
                s3: s <= -(c) = by(s2, b2)
                s4: c <= -(s) = linarith(s3)
        both: all(implies(N <= k, -(s) <= u(k)) for k in nat) and all(implies(all(implies(N <= k, c <= u(k)) for k in nat), c <= -(s)) for c in real) = L.conjI(a2, s4)
        each: any(all(implies(N <= k, m <= u(k)) for k in nat) and all(implies(all(implies(N <= k, c <= u(k)) for k in nat), c <= m) for c in real) for m in real) = by(both, witness=-(s))
    sk: any(all(all(implies(N <= k, m(N) <= u(k)) for k in nat) and all(implies(all(implies(N <= k, c <= u(k)) for k in nat), c <= m(N)) for c in real) for N in nat) for m in Fn[nat, real]) = by(L.skolem_thm, each)
    m, hm = choose(sk)
    for N in nat:
        below: all(implies(N <= k, m(N) <= u(k)) for k in nat) = L.conjD1(hm)
    for N in nat:
        great: all(implies(all(implies(N <= k, c <= u(k)) for k in nat), c <= m(N)) for c in real) = L.conjD2(hm)
    for N in nat:
        for k in nat:
            if Suc(N) <= k:
                sl: Suc(N) <= k
                l: N <= k = linarith(sl)
                q: m(N) <= u(k) = below
        g2: all(implies(all(implies(Suc(N) <= k, c <= u(k)) for k in nat), c <= m(Suc(N))) for c in real) = great(Suc(N))
        inc: m(N) <= m(Suc(N)) = by(g2, q)
    for N in nat:
        ex: any(N <= k and u(k) <= x0 for k in nat) = lo
        k, hk = choose(ex)
        k1: N <= k = L.conjD1(hk)
        k2: u(k) <= x0 = L.conjD2(hk)
        k3: m(N) <= u(k) = by(below, k1)
        ub: m(N) <= x0 = linarith(k3, k2)
    exl: any(seq_lim(m, l) and l <= x0 for l in real) = L.seq_lim_increasing(inc, ub)
    l, hl = choose(exl)
    lim: seq_lim(m, l) = L.conjD1(hl)
    for N in nat:
        mle: m(N) <= l = L.increasing_le_limit(lim, inc)
    for e in real:
        if 0 < e:
            pos: 0 < e
            near: any(all(implies(N <= n, abs(m(n) - l) < e) for n in nat) for N in nat) = L.seq_lim_near(lim, pos)
            N1, h1 = choose(near)
            rf: N1 <= N1 = linarith
            n1: abs(m(N1) - l) < e = by(h1, rf)
            low: l - e < m(N1) = by(arith, n1)
            half: l + e / 2 < l + e = linarith(pos)
            for N in nat:
                if ~any(N <= k and u(k) <= l + e / 2 for k in nat):
                    no: ~any(N <= k and u(k) <= l + e / 2 for k in nat)
                    for k in nat:
                        if N <= k:
                            nk: N <= k
                            if u(k) <= l + e / 2:
                                le: u(k) <= l + e / 2
                                ex3: any(N <= j and u(j) <= l + e / 2 for j in nat) = by(L.conjI(nk, le), witness=k)
                                bad: False = auto
                            nle: ~(u(k) <= l + e / 2) = auto
                            above: l + e / 2 <= u(k) = linarith(nle)
                    g3: all(implies(all(implies(N <= k, c <= u(k)) for k in nat), c <= m(N)) for c in real) = great(N)
                    c1: l + e / 2 <= m(N) = by(g3, above)
                    c2: m(N) <= l = mle
                    bad2: False = linarith(c1, c2, pos)
                fr: any(N <= k and u(k) <= l + e / 2 for k in nat) = auto
            no2: ~(all(any(N <= n and u(n) <= l + e / 2 for n in nat) for N in nat) and all(any(N <= n and l + e <= u(n) for n in nat) for N in nat)) = by(G, half)
            nb2: ~all(any(N <= n and l + e <= u(n) for n in nat) for N in nat) = by(auto, no2, fr)
            ev2: any(all(implies(N <= n, u(n) < l + e) for n in nat) for N in nat) = L.seq_eventually_below(nb2)
            N2, h2 = choose(ev2)
            for n in nat:
                if N1 + N2 <= n:
                    big: N1 + N2 <= n
                    b1: N1 <= n = linarith(big)
                    b2: N2 <= n = linarith(big)
                    l1: m(N1) <= u(n) = by(below, b1)
                    l2: u(n) < l + e = by(h2, b2)
                    close: abs(u(n) - l) < e = by(arith, l1, l2, low)
            fin: any(all(implies(N <= n, abs(u(n) - l) < e) for n in nat) for N in nat) = by(close, witness=N1 + N2)
    ok: seq_lim(u, l) = L.seq_lim_def
    return by(ok, witness=l)


@theorem(theory="probability")
def null_exists(M: Set[Set[a]], P: Fn[Set[a], real], Q: Fn[nat, Pred[a]]):
    sp, ms, z = given(prob_space(M, P), all({w for w in a if Q(k, w)} in M for k in nat), all(P({w for w in a if Q(k, w)}) == 0 for k in nat))
    show(P({w for w in a if any(Q(k, w) for k in nat)}) == 0)

    def A(k: nat):
        return {w for w in a if Q(k, w)}

    for k in nat:
        am: A(k) in M = ms
    for k in nat:
        az: P(A(k)) == 0 = z
    for w in a:
        for k in nat:
            mc: (w in A(k)) == Q(k, w) = L.member_collect
        t: (w in {w for w in a if any(Q(k, w) for k in nat)}) == any(Q(k, w) for k in nat) = L.member_collect
        iff: (w in {w for w in a if any(Q(k, w) for k in nat)}) == any(w in A(k) for k in nat) = by(blast, t, mc)
    return L.prob_null_union(sp, am, az, iff)


@theorem(theory="probability")
def scaled_zero(p: real, b: real):
    h0, h = given(0 <= p, all((real(K) + 1) * p <= b for K in nat))
    show(p == 0)
    if 0 < p:
        pos: 0 < p
        ar: any(b / p < real(K) for K in nat) = L.real_arch_lt
        K, hK = choose(ar)
        nz: ~(p == 0) = linarith(pos)
        e: b / p * p == b = L.real_div_rmul(nz)
        m: b / p * p <= real(K) * p = by(nlinarith, hK, pos)
        k: (real(K) + 1) * p <= b = h
        d: (real(K) + 1) * p == real(K) * p + p = ring
        bad: False = linarith(e, m, k, d, pos)
    nb0: ~(0 < p) = auto
    return linarith(h0, nb0)


@theorem(theory="probability")
def seq_not_eventually(u: Fn[nat, real], c: real, N: nat):
    h = given(~any(all(implies(M <= n, c < u(n)) for n in nat) for M in nat))
    show(any(N <= n and u(n) <= c for n in nat))
    if ~any(N <= n and u(n) <= c for n in nat):
        no: ~any(N <= n and u(n) <= c for n in nat)
        for n in nat:
            if N <= n:
                l: N <= n
                if u(n) <= c:
                    le: u(n) <= c
                    ex: any(N <= m and u(m) <= c for m in nat) = by(L.conjI(l, le), witness=n)
                    bad: False = auto
                nl: ~(u(n) <= c) = auto
                gt: c < u(n) = linarith(nl)
        ex2: any(all(implies(M <= n, c < u(n)) for n in nat) for M in nat) = by(gt, witness=N)
        bad2: False = auto
    return auto


@theorem(theory="probability")
def prob_tail_above(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], b: real, c: real):
    "A sequence bounded in mean rarely stays above a high level for ever."
    sp, ex, hb, c0 = given(prob_space(M, P), all(any(has_expect(M, P, lambda w: abs(X(n, w)), p) for p in real) for n in nat),
                           all(all(implies(has_expect(M, P, lambda w: abs(X(n, w)), p), p <= b) for p in real) for n in nat), 0 <= c)
    show({w for w in a if any(all(implies(N <= n, c < abs(X(n, w))) for n in nat) for N in nat)} in M and c * P({w for w in a if any(all(implies(N <= n, c < abs(X(n, w))) for n in nat) for N in nat)}) <= b)
    sg = L.prob_space_sigma(sp)
    for n in nat:
        x1: any(has_expect(M, P, lambda w: abs(X(n, w)), p) for p in real) = ex
        p, hp = choose(x1)
        r: random_var(M, lambda w: abs(X(n, w))) = L.expect_rv(hp)
        gt: {w for w in a if c < abs(X(n, w))} in M = L.rv_gt(sg, r)

    def D(N: nat):
        return {w for w in a if all(implies(N <= n, c < abs(X(n, w))) for n in nat)}

    for N in nat:
        for n in nat:
            if N <= n:
                l: N <= n
                for w in a:
                    q: (c < abs(X(n, w))) == implies(N <= n, c < abs(X(n, w))) = by(blast, l)
                gtn: {w for w in a if c < abs(X(n, w))} in M = gt
                e1: {w for w in a if implies(N <= n, c < abs(X(n, w)))} in M = L.event_same(gtn, q)
            else:
                nl: ~(N <= n)
                t: {w for w in a if True} in M = L.event_const(sg)
                for w in a:
                    q: True == implies(N <= n, c < abs(X(n, w))) = by(blast, nl)
                e1: {w for w in a if implies(N <= n, c < abs(X(n, w)))} in M = L.event_same(t, q)
            each: {w for w in a if implies(N <= n, c < abs(X(n, w)))} in M = auto
        dm: D(N) in M = L.event_all(sg, each)
    for N in nat:
        x1: any(has_expect(M, P, lambda w: abs(X(N, w)), p) for p in real) = ex
        p, hp = choose(x1)
        for w in a:
            nn: 0 <= abs(X(N, w)) = by(arith)
        mk: c * P({w for w in a if c <= abs(X(N, w))}) <= p = L.markov(hp, nn, c0)
        pb: p <= b = by(hb, hp)
        r: random_var(M, lambda w: abs(X(N, w))) = L.expect_rv(hp)
        ge: {w for w in a if c <= abs(X(N, w))} in M = L.rv_ge(sg, r)
        dd: D(N) in M = dm
        for w in a:
            md: (w in D(N)) == all(implies(N <= n, c < abs(X(n, w))) for n in nat) = L.member_collect
            mg: (w in {w for w in a if c <= abs(X(N, w))}) == (c <= abs(X(N, w))) = L.member_collect
            if w in D(N):
                y: w in D(N)
                y2: all(implies(N <= n, c < abs(X(n, w))) for n in nat) = by(auto, md, y)
                rf: N <= N = linarith
                y3: c < abs(X(N, w)) = by(y2, rf)
                y4: c <= abs(X(N, w)) = linarith(y3)
                y5: w in {w for w in a if c <= abs(X(N, w))} = by(auto, mg, y4)
        pm: P(D(N)) <= P({w for w in a if c <= abs(X(N, w))}) = L.prob_mono(sp, dd, ge, y5)
        m2: c * P(D(N)) <= c * P({w for w in a if c <= abs(X(N, w))}) = L.real_le_lmul(c0, pm)
        le: c * P(D(N)) <= b = linarith(m2, mk, pb)
    T = {w for w in a if any(all(implies(N <= n, c < abs(X(n, w))) for n in nat) for N in nat)}
    for N in nat:
        for w in a:
            md: (w in D(N)) == all(implies(N <= n, c < abs(X(n, w))) for n in nat) = L.member_collect
            md2: (w in D(Suc(N))) == all(implies(Suc(N) <= n, c < abs(X(n, w))) for n in nat) = L.member_collect
            if w in D(N):
                y: w in D(N)
                y2: all(implies(N <= n, c < abs(X(n, w))) for n in nat) = by(auto, md, y)
                for n in nat:
                    if Suc(N) <= n:
                        sl: Suc(N) <= n
                        l: N <= n = linarith(sl)
                        z: c < abs(X(n, w)) = by(y2, l)
                y3: w in D(Suc(N)) = by(auto, md2, z)
        fu: D(N) in M = dm
    for w in a:
        mt: (w in T) == any(all(implies(N <= n, c < abs(X(n, w))) for n in nat) for N in nat) = L.member_collect
        for N in nat:
            md: (w in D(N)) == all(implies(N <= n, c < abs(X(n, w))) for n in nat) = L.member_collect
        iff: (w in T) == any(w in D(N) for N in nat) = by(blast, mt, md)
    for w in a:
        mt: (w in T) == any(all(implies(N <= n, c < abs(X(n, w))) for n in nat) for N in nat) = L.member_collect
    li: seq_lim(lambda N: P(D(N)), P(T)) = L.prob_increasing(sp, fu, y3, iff)
    l2: seq_lim(lambda N: c * P(D(N)), c * P(T)) = L.seq_lim_scale(li)
    lb: c * P(T) <= b = L.seq_lim_le(l2, L.seq_lim_const(c=b), le)
    for N in nat:
        em: {w for w in a if w in D(N)} in M = L.event_member(dm(N))
    um: {w for w in a if any(w in D(N) for N in nat)} in M = L.event_ex(sg, em)
    for w in a:
        mt: (w in T) == any(all(implies(N <= n, c < abs(X(n, w))) for n in nat) for N in nat) = L.member_collect
        for N in nat:
            md: (w in D(N)) == all(implies(N <= n, c < abs(X(n, w))) for n in nat) = L.member_collect
        iff2: any(w in D(N) for N in nat) == any(all(implies(N <= n, c < abs(X(n, w))) for n in nat) for N in nat) = by(blast, md)
    tm: T in M = L.event_same(um, iff2)
    return L.conjI(tm, lb)


@theorem(theory="probability")
def null_grid(M: Set[Set[a]], P: Fn[Set[a], real], Q: Fn[nat, nat, nat, nat, Pred[a]]):
    "Countably many null events in four indices."
    sp, ms, z = given(prob_space(M, P), all(all(all(all({w for w in a if Q(i, j, m, k, w)} in M for k in nat) for m in nat) for j in nat) for i in nat),
                      all(all(all(all(P({w for w in a if Q(i, j, m, k, w)}) == 0 for k in nat) for m in nat) for j in nat) for i in nat))
    show({w for w in a if any(any(any(any(Q(i, j, m, k, w) for k in nat) for m in nat) for j in nat) for i in nat)} in M and P({w for w in a if any(any(any(any(Q(i, j, m, k, w) for k in nat) for m in nat) for j in nat) for i in nat)}) == 0)
    sg = L.prob_space_sigma(sp)
    for i in nat:
        for j in nat:
            for m in nat:
                m1: {w for w in a if any(Q(i, j, m, k, w) for k in nat)} in M = L.event_ex(sg, ms)
                z1: P({w for w in a if any(Q(i, j, m, k, w) for k in nat)}) == 0 = L.null_exists(sp, ms, z)
            m2: {w for w in a if any(any(Q(i, j, m, k, w) for k in nat) for m in nat)} in M = L.event_ex(sg, m1)
            z2: P({w for w in a if any(any(Q(i, j, m, k, w) for k in nat) for m in nat)}) == 0 = L.null_exists(sp, m1, z1)
        m3: {w for w in a if any(any(any(Q(i, j, m, k, w) for k in nat) for m in nat) for j in nat)} in M = L.event_ex(sg, m2)
        z3: P({w for w in a if any(any(any(Q(i, j, m, k, w) for k in nat) for m in nat) for j in nat)}) == 0 = L.null_exists(sp, m2, z2)
    m4: {w for w in a if any(any(any(any(Q(i, j, m, k, w) for k in nat) for m in nat) for j in nat) for i in nat)} in M = L.event_ex(sg, m3)
    z4: P({w for w in a if any(any(any(any(Q(i, j, m, k, w) for k in nat) for m in nat) for j in nat) for i in nat)}) == 0 = L.null_exists(sp, m3, z3)
    return L.conjI(m4, z4)


@theorem(theory="probability")
def submartingale_convergence(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], b: real):
    h, hb = given(submartingale(M, P, F, X), all(all(implies(has_expect(M, P, lambda w: abs(X(n, w)), p), p <= b) for p in real) for n in nat))
    show(P({w for w in a if any(seq_lim(lambda n: X(n, w), l) for l in real)}) == 1)
    s0 = L.submartingale_def(h)
    f: filtration(M, F) = L.conjD1(s0)
    exX = L.conjD1(L.conjD2(L.conjD2(s0)))
    x0: any(has_expect(M, P, X(0), z) for z in real) = exX
    z0, hz0 = choose(x0)
    sp = L.expect_space(hz0)
    sg = L.prob_space_sigma(sp)
    for n in nat:
        xn: any(has_expect(M, P, X(n), z) for z in real) = exX
        z, hz = choose(xn)
        rm: random_var(M, X(n)) = L.expect_rv(hz)
        ab: any(has_expect(M, P, lambda w: abs(X(n, w)), r) for r in real) = L.expect_abs(hz)
    for n in nat:
        for p in real:
            if has_expect(M, P, lambda w: max(X(n, w), 0), p):
                hp: has_expect(M, P, lambda w: max(X(n, w), 0), p)
                x1: any(has_expect(M, P, lambda w: abs(X(n, w)), r) for r in real) = ab
                r, hr = choose(x1)
                for w in a:
                    le: max(X(n, w), 0) <= abs(X(n, w)) = by(arith)
                m: p <= r = L.expect_mono(hp, hr, le)
                rb: r <= b = by(hb, hr)
                pb: p <= b = linarith(m, rb)

    def g(i: nat, j: nat, m: nat):
        return real(i) / (real(m) + 1) - real(j) / (real(m) + 1)

    def t(i: nat, j: nat, m: nat, k: nat):
        return g(i, j, m) + 1 / (real(k) + 1)

    def Q(i: nat, j: nat, m: nat, k: nat, w: a):
        return ~any(seq_lim(lambda n: upcrossings(lambda q: X(q, w), g(i, j, m), t(i, j, m, k), n), v) for v in real)

    rvF = L.conjD1(L.conjD2(s0))
    for n in nat:
        r0: random_var(F(n), X(n)) = rvF
    for i in nat:
        for j in nat:
            for m in nat:
                for k in nat:
                    sp1: 0 < 1 / (real(k) + 1) = L.small_inverse_pos
                    gt: g(i, j, m) < t(i, j, m, k) = linarith(sp1)
                    for n in nat:
                        ru: random_var(M, lambda w: upcrossings(lambda q: X(q, w), g(i, j, m), t(i, j, m, k), n)) = L.upcross_rv(f, r0)
                    ut = L.upcross_total(h, gt, pb)
                    one: P({w for w in a if any(seq_lim(lambda n: upcrossings(lambda q: X(q, w), g(i, j, m), t(i, j, m, k), n), v) for v in real)}) == 1 = L.conjD1(ut)
                    cm: {w for w in a if any(seq_lim(lambda n: upcrossings(lambda q: X(q, w), g(i, j, m), t(i, j, m, k), n), v) for v in real)} in M = L.event_converges(sg, ru)
                    qm: {w for w in a if Q(i, j, m, k, w)} in M = L.event_not(sg, cm)
                    co: P({w for w in a if Q(i, j, m, k, w)}) == 1 - P({w for w in a if any(seq_lim(lambda n: upcrossings(lambda q: X(q, w), g(i, j, m), t(i, j, m, k), n), v) for v in real)}) = L.prob_one_not(sp, cm)
                    qz: P({w for w in a if Q(i, j, m, k, w)}) == 0 = linarith(co, one)
    Bad = {w for w in a if any(any(any(any(Q(i, j, m, k, w) for k in nat) for m in nat) for j in nat) for i in nat)}
    ng = L.null_grid(sp, qm, qz, Q=Q)
    bm: Bad in M = L.conjD1(ng)
    bz: P(Bad) == 0 = L.conjD2(ng)

    def T(K: nat):
        return {w for w in a if any(all(implies(N <= n, real(K) + 1 < abs(X(n, w))) for n in nat) for N in nat)}

    for K in nat:
        c0: 0 <= real(K) + 1 = linarith(L.real_pos(n=K))
        tl = L.prob_tail_above(sp, ab, hb, c0, X=X, b=b)
        tm: T(K) in M = L.conjD1(tl)
        tb: (real(K) + 1) * P(T(K)) <= b = L.conjD2(tl)
    Never = {w for w in a if all(w in T(K) for K in nat)}
    for K in nat:
        em: {w for w in a if w in T(K)} in M = L.event_member(tm)
    nm: Never in M = L.event_all(sg, em)
    for K in nat:
        for w in a:
            mn: (w in Never) == all(w in T(K1) for K1 in nat) = L.member_collect
            if w in Never:
                y: w in Never
                y2: all(w in T(K1) for K1 in nat) = by(auto, mn, y)
                y3: w in T(K) = y2
        tmk: T(K) in M = tm
        le: P(Never) <= P(T(K)) = L.prob_mono(sp, nm, tmk, y3)
        c0: 0 <= real(K) + 1 = linarith(L.real_pos(n=K))
        m2: (real(K) + 1) * P(Never) <= (real(K) + 1) * P(T(K)) = L.real_le_lmul(c0, le)
        tbk: (real(K) + 1) * P(T(K)) <= b = tb
        nb: (real(K) + 1) * P(Never) <= b = linarith(m2, tbk)
    pn0: 0 <= P(Never) = L.prob_nonneg(sp, nm)
    nz: P(Never) == 0 = L.scaled_zero(pn0, nb)
    E = {w for w in a if any(seq_lim(lambda n: X(n, w), l) for l in real)}
    cm: E in M = L.event_converges(sg, rm)
    nem: {w for w in a if ~any(seq_lim(lambda n: X(n, w), l) for l in real)} in M = L.event_not(sg, cm)
    for w in a:
        mb: (w in Bad) == any(any(any(any(Q(i, j, m, k, w) for k in nat) for m in nat) for j in nat) for i in nat) = L.member_collect
        mn: (w in Never) == all(w in T(K) for K in nat) = L.member_collect
        me: (w in {w for w in a if ~any(seq_lim(lambda n: X(n, w), l) for l in real)}) == ~any(seq_lim(lambda n: X(n, w), l) for l in real) = L.member_collect

        def u(n: nat):
            return X(n, w)

        if ~(w in Bad) and ~(w in Never):
            gd: ~(w in Bad) and ~(w in Never)
            nb1: ~(w in Bad) = L.conjD1(gd)
            nn1: ~(w in Never) = L.conjD2(gd)
            nq: ~any(any(any(any(Q(i, j, m, k, w) for k in nat) for m in nat) for j in nat) for i in nat) = by(auto, mb, nb1)
            for i in nat:
                for j in nat:
                    for m in nat:
                        for k in nat:
                            cv: any(seq_lim(lambda n: upcrossings(u, g(i, j, m), t(i, j, m, k), n), v) for v in real) = by(blast, nq)
                            v, hv = choose(cv)
                            for n in nat:
                                st = L.upcrossings_step_bounds(u=u, a1=g(i, j, m), b=t(i, j, m, k), n=n)
                                mo: upcrossings(u, g(i, j, m), t(i, j, m, k), n) <= upcrossings(u, g(i, j, m), t(i, j, m, k), Suc(n)) = L.conjD1(st)
                            for n in nat:
                                ub: upcrossings(u, g(i, j, m), t(i, j, m, k), n) <= v = L.increasing_le_limit(hv, mo, u=lambda n: upcrossings(u, g(i, j, m), t(i, j, m, k), n))
                            bdd: any(all(upcrossings(u, g(i, j, m), t(i, j, m, k), n) <= B for n in nat) for B in real) = by(ub, witness=v)
            for x in real:
                for y in real:
                    if x < y:
                        xy: x < y
                        osc: ~(all(any(N <= n and u(n) <= x for n in nat) for N in nat) and all(any(N <= n and y <= u(n) for n in nat) for N in nat)) = L.no_oscillation(bdd, xy)
            nt: any(~(w in T(K)) for K in nat) = by(blast, mn, nn1)
            K, hK = choose(nt)
            mt: (w in T(K)) == any(all(implies(N <= n, real(K) + 1 < abs(X(n, w))) for n in nat) for N in nat) = L.member_collect
            no: ~any(all(implies(N <= n, real(K) + 1 < abs(X(n, w))) for n in nat) for N in nat) = by(auto, mt, hK)
            for N in nat:
                ex: any(N <= n and abs(u(n)) <= real(K) + 1 for n in nat) = L.seq_not_eventually(no, c=real(K) + 1, u=lambda n: abs(u(n)))
                n1, hn = choose(ex)
                h1: N <= n1 = L.conjD1(hn)
                h2: abs(u(n1)) <= real(K) + 1 = L.conjD2(hn)
                up: u(n1) <= real(K) + 1 = by(arith, h2)
                dn: -(real(K) + 1) <= u(n1) = by(arith, h2)
                lo: any(N <= n and u(n) <= real(K) + 1 for n in nat) = by(L.conjI(h1, up), witness=n1)
                hi: any(N <= n and -(real(K) + 1) <= u(n) for n in nat) = by(L.conjI(h1, dn), witness=n1)
            conv: any(seq_lim(u, l) for l in real) = L.real_seq_converges(osc, lo, hi)
        if w in {w for w in a if ~any(seq_lim(lambda n: X(n, w), l) for l in real)}:
            y: w in {w for w in a if ~any(seq_lim(lambda n: X(n, w), l) for l in real)}
            y2: ~any(seq_lim(lambda n: X(n, w), l) for l in real) = by(auto, me, y)
            y3: w in Bad or w in Never = by(blast, conv, y2)
    zu: P({w for w in a if ~any(seq_lim(lambda n: X(n, w), l) for l in real)}) <= P(Bad) + P(Never) = L.prob_union_le(sp, bm, nm, nem, y3)
    z1: 0 <= P({w for w in a if ~any(seq_lim(lambda n: X(n, w), l) for l in real)}) = L.prob_nonneg(sp, nem)
    co: P({w for w in a if ~any(seq_lim(lambda n: X(n, w), l) for l in real)}) == 1 - P(E) = L.prob_one_not(sp, cm)
    return linarith(zu, z1, co, bz, nz)


@theorem(theory="probability")
def seq_not_eventually_up(u: Fn[nat, real], c: real, N: nat):
    h = given(~any(all(implies(M <= n, u(n) < c) for n in nat) for M in nat))
    show(any(N <= n and c <= u(n) for n in nat))
    if ~any(N <= n and c <= u(n) for n in nat):
        no: ~any(N <= n and c <= u(n) for n in nat)
        for n in nat:
            if N <= n:
                l: N <= n
                if c <= u(n):
                    le: c <= u(n)
                    ex: any(N <= m and c <= u(m) for m in nat) = by(L.conjI(l, le), witness=n)
                    bad: False = auto
                nl: ~(c <= u(n)) = auto
                gt: u(n) < c = linarith(nl)
        ex2: any(all(implies(M <= n, u(n) < c) for n in nat) for M in nat) = by(gt, witness=N)
        bad2: False = auto
    return auto


@theorem(theory="probability")
def event_seq_lim(M: Set[Set[a]], X: Fn[nat, a, real], Z: Fn[a, real]):
    s, h, k = given(sigma_algebra(M), all(random_var(M, X(n)) for n in nat), random_var(M, Z))
    show({w for w in a if seq_lim(lambda n: X(n, w), Z(w))} in M)

    def D(n: nat, w: a):
        return X(n, w) - Z(w)

    for n in nat:
        x: random_var(M, X(n)) = h
        d: random_var(M, lambda w: X(n, w) - Z(w)) = L.rv_sub(s, x, k)
        ad: random_var(M, lambda w: abs(X(n, w) - Z(w))) = L.rv_abs(s, d)
    for i in nat:
        for N in nat:
            for n in nat:
                a0: random_var(M, lambda w: abs(X(n, w) - Z(w))) = ad
                lt: {w for w in a if abs(X(n, w) - Z(w)) < 1 / (real(i) + 1)} in M = L.rv_lt(s, a0)
                if N <= n:
                    l: N <= n
                    for w in a:
                        q: (abs(X(n, w) - Z(w)) < 1 / (real(i) + 1)) == implies(N <= n, abs(X(n, w) - Z(w)) < 1 / (real(i) + 1)) = by(blast, l)
                    c1: {w for w in a if implies(N <= n, abs(X(n, w) - Z(w)) < 1 / (real(i) + 1))} in M = L.event_same(lt, q)
                else:
                    nl: ~(N <= n)
                    t: {w for w in a if True} in M = L.event_const(s)
                    for w in a:
                        q: True == implies(N <= n, abs(X(n, w) - Z(w)) < 1 / (real(i) + 1)) = by(blast, nl)
                    c1: {w for w in a if implies(N <= n, abs(X(n, w) - Z(w)) < 1 / (real(i) + 1))} in M = L.event_same(t, q)
                each: {w for w in a if implies(N <= n, abs(X(n, w) - Z(w)) < 1 / (real(i) + 1))} in M = auto
            al: {w for w in a if all(implies(N <= n, abs(X(n, w) - Z(w)) < 1 / (real(i) + 1)) for n in nat)} in M = L.event_all(s, each)
        ex: {w for w in a if any(all(implies(N <= n, abs(X(n, w) - Z(w)) < 1 / (real(i) + 1)) for n in nat) for N in nat)} in M = L.event_ex(s, al)
    all1: {w for w in a if all(any(all(implies(N <= n, abs(X(n, w) - Z(w)) < 1 / (real(i) + 1)) for n in nat) for N in nat) for i in nat)} in M = L.event_all(s, ex)
    for w in a:
        d: seq_lim(lambda n: X(n, w), Z(w)) == all(implies(0 < e, any(all(implies(N <= n, abs(X(n, w) - Z(w)) < e) for n in nat) for N in nat)) for e in real) = L.seq_lim_def
        if seq_lim(lambda n: X(n, w), Z(w)):
            y: seq_lim(lambda n: X(n, w), Z(w))
            for i in nat:
                pos: 0 < 1 / (real(i) + 1) = L.small_inverse_pos
                near: any(all(implies(N <= n, abs(X(n, w) - Z(w)) < 1 / (real(i) + 1)) for n in nat) for N in nat) = L.seq_lim_near(y, pos)
        if all(any(all(implies(N <= n, abs(X(n, w) - Z(w)) < 1 / (real(i) + 1)) for n in nat) for N in nat) for i in nat):
            al2: all(any(all(implies(N <= n, abs(X(n, w) - Z(w)) < 1 / (real(i) + 1)) for n in nat) for N in nat) for i in nat)
            for e in real:
                if 0 < e:
                    pos: 0 < e
                    si: any(all(implies(N <= n, 1 / (real(n) + 1) < e) for n in nat) for N in nat) = L.small_inverse(pos)
                    i, hi = choose(si)
                    rf: i <= i = linarith
                    sm: 1 / (real(i) + 1) < e = by(hi, rf)
                    ex3: any(all(implies(N <= n, abs(X(n, w) - Z(w)) < 1 / (real(i) + 1)) for n in nat) for N in nat) = al2
                    N, hN = choose(ex3)
                    for n in nat:
                        if N <= n:
                            nn: N <= n
                            d1: abs(X(n, w) - Z(w)) < 1 / (real(i) + 1) = by(hN, nn)
                            d2: abs(X(n, w) - Z(w)) < e = linarith(d1, sm)
                    fin: any(all(implies(N <= n, abs(X(n, w) - Z(w)) < e) for n in nat) for N in nat) = by(d2, witness=N)
            back: seq_lim(lambda n: X(n, w), Z(w)) = L.seq_lim_def
        iff: all(any(all(implies(N <= n, abs(X(n, w) - Z(w)) < 1 / (real(i) + 1)) for n in nat) for N in nat) for i in nat) == seq_lim(lambda n: X(n, w), Z(w)) = L.iffI
    return L.event_same(all1, iff)


@theorem(theory="probability")
def seq_lim_cut(u: Fn[nat, real], l: real, c: real):
    h = given(seq_lim(u, l))
    show(seq_lim(lambda n: min(abs(u(n)), c), min(abs(l), c)))
    for e in real:
        if 0 < e:
            pos: 0 < e
            near: any(all(implies(N <= n, abs(u(n) - l) < e) for n in nat) for N in nat) = L.seq_lim_near(h, pos)
            N, hN = choose(near)
            for n in nat:
                if N <= n:
                    nn: N <= n
                    d: abs(u(n) - l) < e = by(hN, nn)
                    res: abs(min(abs(u(n)), c) - min(abs(l), c)) < e = by(arith, d)
            fin: any(all(implies(N <= n, abs(min(abs(u(n)), c) - min(abs(l), c)) < e) for n in nat) for N in nat) = by(res, witness=N)
    ok: seq_lim(lambda n: min(abs(u(n)), c), min(abs(l), c)) = L.seq_lim_def
    return ok


@theorem(theory="probability")
def submartingale_limit(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], b: real):
    "The limit of a submartingale bounded in mean is an integrable random variable."
    h, hb = given(submartingale(M, P, F, X), all(all(implies(has_expect(M, P, lambda w: abs(X(n, w)), p), p <= b) for p in real) for n in nat))
    show(any(random_var(M, Z) and any(has_expect(M, P, lambda w: abs(Z(w)), q) and q <= b for q in real) and any(has_expect(M, P, Z, z) for z in real) and P({w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) == 1 for Z in Fn[a, real]))
    s0 = L.submartingale_def(h)
    exX = L.conjD1(L.conjD2(L.conjD2(s0)))
    x0: any(has_expect(M, P, X(0), z) for z in real) = exX
    z0, hz0 = choose(x0)
    sp = L.expect_space(hz0)
    sg = L.prob_space_sigma(sp)
    for n in nat:
        xn: any(has_expect(M, P, X(n), z) for z in real) = exX
        z, hz = choose(xn)
        rm: random_var(M, X(n)) = L.expect_rv(hz)
        ab: any(has_expect(M, P, lambda w: abs(X(n, w)), r) for r in real) = L.expect_abs(hz)
    E = {w for w in a if any(seq_lim(lambda n: X(n, w), l) for l in real)}
    em: E in M = L.event_converges(sg, rm)
    one: P(E) == 1 = submartingale_convergence(h, hb)
    for w in a:
        mc: (w in E) == any(seq_lim(lambda n: X(n, w), l) for l in real) = L.member_collect
        if w in E:
            y: w in E
            y2: any(seq_lim(lambda n: X(n, w), l) for l in real) = by(auto, mc, y)
            l, hl = choose(y2)
            y3: implies(w in E, seq_lim(lambda n: X(n, w), l)) and implies(~(w in E), l == 0) = by(blast, hl, y)
            e1: any(implies(w in E, seq_lim(lambda n: X(n, w), z)) and implies(~(w in E), z == 0) for z in real) = by(y3, witness=l)
        else:
            n: ~(w in E)
            zz: real(0) == 0 = L.eq_refl
            y3: implies(w in E, seq_lim(lambda n: X(n, w), real(0))) and implies(~(w in E), real(0) == 0) = by(blast, n, zz)
            e1: any(implies(w in E, seq_lim(lambda n: X(n, w), z)) and implies(~(w in E), z == 0) for z in real) = by(y3, witness=real(0))
        e2: any(implies(w in E, seq_lim(lambda n: X(n, w), z)) and implies(~(w in E), z == 0) for z in real) = auto
    sk: any(all(implies(w in E, seq_lim(lambda n: X(n, w), Z(w))) and implies(~(w in E), Z(w) == 0) for w in a) for Z in Fn[a, real]) = by(L.skolem_thm, e2)
    Z, hZ = choose(sk)

    def Xr(n: nat, w: a):
        return X(n, w) if w in E else 0

    for n in nat:
        r0: random_var(M, X(n)) = rm
        rr: random_var(M, lambda w: X(n, w) if w in E else 0) = L.rv_restrict(sg, em, r0)
    for w in a:
        cj: implies(w in E, seq_lim(lambda n: X(n, w), Z(w))) and implies(~(w in E), Z(w) == 0) = hZ
        c1: implies(w in E, seq_lim(lambda n: X(n, w), Z(w))) = L.conjD1(cj)
        c2: implies(~(w in E), Z(w) == 0) = L.conjD2(cj)
        if w in E:
            y: w in E
            lx: seq_lim(lambda n: X(n, w), Z(w)) = by(c1, y)
            for n in nat:
                i: (X(n, w) if w in E else 0) == X(n, w) = L.if_P1(y)
                i2: X(n, w) == (X(n, w) if w in E else 0) = linarith(i)
            res: seq_lim(lambda n: X(n, w) if w in E else 0, Z(w)) = L.seq_lim_same(lx, i2)
        else:
            no: ~(w in E)
            z: Z(w) == 0 = by(c2, no)
            for n in nat:
                i: (X(n, w) if w in E else 0) == 0 = L.if_not_P(no)
                i2: 0 == (X(n, w) if w in E else 0) = linarith(i)
            cz: seq_lim(lambda n: real(0), real(0)) = L.seq_lim_const
            res0: seq_lim(lambda n: X(n, w) if w in E else 0, real(0)) = L.seq_lim_same(cz, i2)
            z2: real(0) == Z(w) = linarith(z)
            res: seq_lim(lambda n: X(n, w) if w in E else 0, Z(w)) = L.seq_lim_value(res0, z2)
        lim: seq_lim(lambda n: X(n, w) if w in E else 0, Z(w)) = auto
    rZ: random_var(M, Z) = L.rv_limit(sg, rr, lim, X=Xr)

    def V(K: nat, w: a):
        return min(abs(Z(w)), real(K))

    for K in nat:
        aZ: random_var(M, lambda w: abs(Z(w))) = L.rv_abs(sg, rZ)
        cK: random_var(M, lambda w: real(K)) = L.rv_const(sg)
        rv: random_var(M, lambda w: min(abs(Z(w)), real(K))) = L.rv_min(sg, aZ, cK)
        hk: has_expect(M, P, lambda w: real(K), real(K)) = L.expect_const(sp)
        for n in nat:
            x1: random_var(M, lambda w: X(n, w) if w in E else 0) = rr
            a1: random_var(M, lambda w: abs(X(n, w) if w in E else 0)) = L.rv_abs(sg, x1)
            m1: random_var(M, lambda w: min(abs(X(n, w) if w in E else 0), real(K))) = L.rv_min(sg, a1, cK)
            for w in a:
                p0: 0 <= real(K) = L.real_pos
                l1: -(real(K)) <= min(abs(X(n, w) if w in E else 0), real(K)) = by(arith, p0)
                l2: min(abs(X(n, w) if w in E else 0), real(K)) <= real(K) = by(arith)
            ex1: any(has_expect(M, P, lambda w: min(abs(X(n, w) if w in E else 0), real(K)), v) for v in real) = L.expect_dominated(m1, hk, l1, l2)
            v, hv = choose(ex1)
            x2: any(has_expect(M, P, lambda w: abs(X(n, w)), r) for r in real) = ab
            r, hr = choose(x2)
            for w in a:
                if w in E:
                    y: w in E
                    i: (X(n, w) if w in E else 0) == X(n, w) = L.if_P1(y)
                    le: min(abs(X(n, w) if w in E else 0), real(K)) <= abs(X(n, w)) = by(arith, i)
                else:
                    no: ~(w in E)
                    i: (X(n, w) if w in E else 0) == 0 = L.if_not_P(no)
                    le: min(abs(X(n, w) if w in E else 0), real(K)) <= abs(X(n, w)) = by(arith, i)
                le2: min(abs(X(n, w) if w in E else 0), real(K)) <= abs(X(n, w)) = auto
            m2: v <= r = L.expect_mono(hv, hr, le2)
            rb: r <= b = by(hb, hr)
            vb: v <= b = linarith(m2, rb)
            res: has_expect(M, P, lambda w: min(abs(X(n, w) if w in E else 0), real(K)), v) and v <= b = L.conjI(hv, vb)
            each: any(has_expect(M, P, lambda w: min(abs(X(n, w) if w in E else 0), real(K)), v2) and v2 <= b for v2 in real) = by(res, witness=v)
        sk2: any(all(has_expect(M, P, lambda w: min(abs(X(n, w) if w in E else 0), real(K)), q(n)) and q(n) <= b for n in nat) for q in Fn[nat, real]) = by(L.skolem_thm, each)
        q, hq = choose(sk2)
        for n in nat:
            qe: has_expect(M, P, lambda w: min(abs(X(n, w) if w in E else 0), real(K)), q(n)) = L.conjD1(hq)
        for n in nat:
            qb: q(n) <= b = L.conjD2(hq)
        for n in nat:
            for w in a:
                p0: 0 <= real(K) = L.real_pos
                bd: abs(min(abs(X(n, w) if w in E else 0), real(K))) <= real(K) = by(arith, p0)
        for w in a:
            lw: seq_lim(lambda n: X(n, w) if w in E else 0, Z(w)) = lim
            cut: seq_lim(lambda n: min(abs(X(n, w) if w in E else 0), real(K)), min(abs(Z(w)), real(K))) = seq_lim_cut(lw, c=real(K))

        def Yn(n: nat, w: a):
            return min(abs(X(n, w) if w in E else 0), real(K))

        def W(w: a):
            return min(abs(Z(w)), real(K))

        dc: any(has_expect(M, P, lambda w: min(abs(Z(w)), real(K)), z) and seq_lim(q, z) for z in real) = L.dominated_convergence(qe, hk, bd, cut, X=Yn, Z=W)
        z, hz = choose(dc)
        ze: has_expect(M, P, lambda w: min(abs(Z(w)), real(K)), z) = L.conjD1(hz)
        zl: seq_lim(q, z) = L.conjD2(hz)
        cb: seq_lim(lambda n: b, b) = L.seq_lim_const
        zb: z <= b = L.seq_lim_le(zl, cb, qb)
        res: has_expect(M, P, lambda w: min(abs(Z(w)), real(K)), z) and z <= b = L.conjI(ze, zb)
        each2: any(has_expect(M, P, lambda w: min(abs(Z(w)), real(K)), z2) and z2 <= b for z2 in real) = by(res, witness=z)
    sk3: any(all(has_expect(M, P, lambda w: min(abs(Z(w)), real(K)), m(K)) and m(K) <= b for K in nat) for m in Fn[nat, real]) = by(L.skolem_thm, each2)
    m, hm = choose(sk3)
    for K in nat:
        me: has_expect(M, P, lambda w: min(abs(Z(w)), real(K)), m(K)) = L.conjD1(hm)
    for K in nat:
        mb: m(K) <= b = L.conjD2(hm)
    for K in nat:
        for w in a:
            kk: real(K) <= real(Suc(K)) = linarith
            mono: min(abs(Z(w)), real(K)) <= min(abs(Z(w)), real(Suc(K))) = by(arith, kk)
    for K in nat:
        e1: has_expect(M, P, lambda w: min(abs(Z(w)), real(K)), m(K)) = me
        e2: has_expect(M, P, lambda w: min(abs(Z(w)), real(Suc(K))), m(Suc(K))) = me
        for w in a:
            mo: min(abs(Z(w)), real(K)) <= min(abs(Z(w)), real(Suc(K))) = mono
        mm: m(K) <= m(Suc(K)) = L.expect_mono(e1, e2, mo)
    lx: any(seq_lim(m, l) and l <= b for l in real) = L.seq_lim_increasing(mm, mb)
    l, hl = choose(lx)
    ll: seq_lim(m, l) = L.conjD1(hl)
    lb: l <= b = L.conjD2(hl)
    for w in a:
        ar: any(abs(Z(w)) < real(c) for c in nat) = L.real_arch_lt
        c, hc = choose(ar)
        for K in nat:
            if c <= K:
                ck: c <= K
                rk: real(c) <= real(K) = linarith(ck)
                eq: min(abs(Z(w)), real(K)) == abs(Z(w)) = by(arith, rk, hc)
        sl: seq_lim(lambda K: min(abs(Z(w)), real(K)), abs(Z(w))) = L.seq_lim_eventually(eq)
    az: has_expect(M, P, lambda w: abs(Z(w)), l) = L.expect_monotone(me, mono, sl, ll, X=V)
    for w in a:
        d1: -(abs(Z(w))) <= Z(w) = by(arith)
        d2: Z(w) <= abs(Z(w)) = by(arith)
    zi: any(has_expect(M, P, Z, z) for z in real) = L.expect_dominated(rZ, az, d1, d2)
    zq: any(has_expect(M, P, lambda w: abs(Z(w)), q) and q <= b for q in real) = by(L.conjI(az, lb), witness=l)
    G = {w for w in a if seq_lim(lambda n: X(n, w), Z(w))}
    gm: G in M = L.event_seq_lim(sg, rm, rZ)
    for w in a:
        cj: implies(w in E, seq_lim(lambda n: X(n, w), Z(w))) and implies(~(w in E), Z(w) == 0) = hZ
        c1: implies(w in E, seq_lim(lambda n: X(n, w), Z(w))) = L.conjD1(cj)
        mg: (w in G) == seq_lim(lambda n: X(n, w), Z(w)) = L.member_collect
        sub: implies(w in E, w in G) = by(blast, c1, mg)
    le: P(E) <= P(G) = L.prob_mono(sp, em, gm, sub)
    ge: P(G) <= 1 = L.prob_le_1(sp, gm)
    g1: P(G) == 1 = linarith(le, ge, one)
    r: random_var(M, Z) and any(has_expect(M, P, lambda w: abs(Z(w)), q) and q <= b for q in real) and any(has_expect(M, P, Z, z) for z in real) and P({w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) == 1 = L.conjI(rZ, L.conjI(zq, L.conjI(zi, g1)))
    return by(r, witness=Z)


@theorem(theory="probability")
def martingale_convergence(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], b: real):
    h, hb = given(martingale(M, P, F, X), all(all(implies(has_expect(M, P, lambda w: abs(X(n, w)), p), p <= b) for p in real) for n in nat))
    show(P({w for w in a if any(seq_lim(lambda n: X(n, w), l) for l in real)}) == 1)
    s: submartingale(M, P, F, X) = martingale_submartingale(h)
    return submartingale_convergence(s, hb)


@theorem(theory="probability")
def submart_mean_mono(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], n: nat, p: real, q: real):
    h, hp, hq = given(submartingale(M, P, F, X), has_expect(M, P, X(0), p), has_expect(M, P, X(n), q))
    show(p <= q)
    sp = L.expect_space(hp)
    sg = L.prob_space_sigma(sp)
    s0 = L.submartingale_def(h)
    f: filtration(M, F) = L.conjD1(s0)
    fs: sigma_algebra(F(0)) = L.filtration_sigma(f)
    A = {w for w in a if True}
    am: A in F(0) = L.event_const(fs)
    for w in a:
        mc: (w in A) == True = L.member_collect
        y: w in A = by(auto, mc)
        i0: (X(0, w) if w in A else 0) == X(0, w) = L.if_P1(y)
        in0: X(0, w) == (X(0, w) if w in A else 0) = linarith(i0)
        i1: (X(n, w) if w in A else 0) == X(n, w) = L.if_P1(y)
        in1: X(n, w) == (X(n, w) if w in A else 0) = linarith(i1)
    pp: p == p = L.eq_refl
    qq: q == q = L.eq_refl
    a0: has_expect(M, P, lambda w: X(0, w) if w in A else 0, p) = L.expect_same(hp, in0, pp)
    a1: has_expect(M, P, lambda w: X(n, w) if w in A else 0, q) = L.expect_same(hq, in1, qq)
    all1: all(implies(0 <= n, implies(has_expect(M, P, lambda w: X(n, w) if w in A else 0, s), p <= s)) for s in real) = L.submart_later(h, am, a0)
    z: 0 <= n = linarith
    return by(all1, z, a1)


@theorem(theory="probability")
def supermartingale_bounded_below_convergence(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], K: real):
    "A supermartingale bounded below converges almost surely."
    h, hK = given(submartingale(M, P, F, lambda n, w: -(X(n, w))), all(all(-(K) <= X(n, w) for w in a) for n in nat))
    show(P({w for w in a if any(seq_lim(lambda n: X(n, w), l) for l in real)}) == 1)

    def Y(n: nat, w: a):
        return -(X(n, w))

    hy: submartingale(M, P, F, Y) = h
    s0 = L.submartingale_def(hy)
    exY = L.conjD1(L.conjD2(L.conjD2(s0)))
    x0: any(has_expect(M, P, Y(0), z) for z in real) = exY
    p0, hp0 = choose(x0)
    sp = L.expect_space(hp0)
    b = -(p0) + abs(K) + abs(K)
    for n in nat:
        for p in real:
            if has_expect(M, P, lambda w: abs(Y(n, w)), p):
                hp: has_expect(M, P, lambda w: abs(Y(n, w)), p)
                xn: any(has_expect(M, P, Y(n), z) for z in real) = exY
                q, hq = choose(xn)
                mm: p0 <= q = submart_mean_mono(hy, hp0, hq)
                neg: has_expect(M, P, lambda w: -(1) * Y(n, w), -(1) * q) = L.expect_scale(hq)
                k: has_expect(M, P, lambda w: abs(K) + abs(K), abs(K) + abs(K)) = L.expect_const(sp)
                s: has_expect(M, P, lambda w: -(1) * Y(n, w) + (abs(K) + abs(K)), -(1) * q + (abs(K) + abs(K))) = L.expect_add(neg, k)
                for w in a:
                    lo: -(K) <= X(n, w) = hK
                    le: abs(Y(n, w)) <= -(1) * Y(n, w) + (abs(K) + abs(K)) = by(arith, lo)
                m: p <= -(1) * q + (abs(K) + abs(K)) = L.expect_mono(hp, s, le)
                pb: p <= b = linarith(m, mm)
    c: P({w for w in a if any(seq_lim(lambda n: Y(n, w), l) for l in real)}) == 1 = submartingale_convergence(hy, pb)
    for w in a:
        if any(seq_lim(lambda n: Y(n, w), l) for l in real):
            e: any(seq_lim(lambda n: Y(n, w), l) for l in real)
            l, hl = choose(e)
            s: seq_lim(lambda n: -(1) * Y(n, w), -(1) * l) = L.seq_lim_scale(hl)
            for n in nat:
                q: -(1) * Y(n, w) == X(n, w) = by(arith)
            s2: seq_lim(lambda n: X(n, w), -(1) * l) = L.seq_lim_same(s, q)
            r: any(seq_lim(lambda n: X(n, w), v) for v in real) = by(s2, witness=-(1) * l)
        if any(seq_lim(lambda n: X(n, w), l) for l in real):
            e: any(seq_lim(lambda n: X(n, w), l) for l in real)
            l, hl = choose(e)
            s: seq_lim(lambda n: -(1) * X(n, w), -(1) * l) = L.seq_lim_scale(hl)
            for n in nat:
                q: -(1) * X(n, w) == Y(n, w) = by(arith)
            s2: seq_lim(lambda n: Y(n, w), -(1) * l) = L.seq_lim_same(s, q)
            r2: any(seq_lim(lambda n: Y(n, w), v) for v in real) = by(s2, witness=-(1) * l)
        iff: any(seq_lim(lambda n: Y(n, w), l) for l in real) == any(seq_lim(lambda n: X(n, w), l) for l in real) = L.iffI
        t1: (w in {w for w in a if any(seq_lim(lambda n: Y(n, w), l) for l in real)}) == any(seq_lim(lambda n: Y(n, w), l) for l in real) = L.member_collect
        t2: (w in {w for w in a if any(seq_lim(lambda n: X(n, w), l) for l in real)}) == any(seq_lim(lambda n: X(n, w), l) for l in real) = L.member_collect
        mem: (w in {w for w in a if any(seq_lim(lambda n: Y(n, w), l) for l in real)}) == (w in {w for w in a if any(seq_lim(lambda n: X(n, w), l) for l in real)}) = by(auto, t1, t2, iff)
    same: P({w for w in a if any(seq_lim(lambda n: Y(n, w), l) for l in real)}) == P({w for w in a if any(seq_lim(lambda n: X(n, w), l) for l in real)}) = L.prob_same(mem)
    return linarith(same, c)


@theorem(theory="probability")
def nonneg_supermartingale_convergence(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real]):
    "A nonnegative supermartingale converges almost surely."
    h, h0 = given(submartingale(M, P, F, lambda n, w: -(X(n, w))), all(all(0 <= X(n, w) for w in a) for n in nat))
    show(P({w for w in a if any(seq_lim(lambda n: X(n, w), l) for l in real)}) == 1)
    for n in nat:
        for w in a:
            x: 0 <= X(n, w) = h0
            y: -(real(0)) <= X(n, w) = linarith(x)
    return supermartingale_bounded_below_convergence(h, y)


@theorem(theory="probability")
def upcrossings_extended_limit(u: Fn[nat, real]):
    "Bounded upcrossings of every grid interval: the sequence converges or goes to infinity."
    G = given(all(all(all(all(any(all(upcrossings(u, real(i) / (real(m) + 1) - real(j) / (real(m) + 1), real(i) / (real(m) + 1) - real(j) / (real(m) + 1) + 1 / (real(k) + 1), n) <= B for n in nat) for B in real) for k in nat) for m in nat) for j in nat) for i in nat))
    show(any(seq_lim(u, l) for l in real) or all(any(all(implies(N <= n, x < u(n)) for n in nat) for N in nat) for x in real) or all(any(all(implies(N <= n, u(n) < x) for n in nat) for N in nat) for x in real))
    for x in real:
        for y in real:
            if x < y:
                xy: x < y
                osc: ~(all(any(N <= n and u(n) <= x for n in nat) for N in nat) and all(any(N <= n and y <= u(n) for n in nat) for N in nat)) = no_oscillation(G, xy)
    if ~any(seq_lim(u, l) for l in real):
        nc: ~any(seq_lim(u, l) for l in real)
        if ~all(any(all(implies(N <= n, x < u(n)) for n in nat) for N in nat) for x in real):
            np: ~all(any(all(implies(N <= n, x < u(n)) for n in nat) for N in nat) for x in real)
            if ~all(any(all(implies(N <= n, u(n) < x) for n in nat) for N in nat) for x in real):
                nm: ~all(any(all(implies(N <= n, u(n) < x) for n in nat) for N in nat) for x in real)
                e1: any(~any(all(implies(N <= n, x < u(n)) for n in nat) for N in nat) for x in real) = by(blast, np)
                e2: any(~any(all(implies(N <= n, u(n) < x) for n in nat) for N in nat) for x in real) = by(blast, nm)
                x0, h1 = choose(e1)
                y0, h2 = choose(e2)
                for N in nat:
                    lo: any(N <= n and u(n) <= x0 for n in nat) = L.seq_not_eventually(h1)
                for N in nat:
                    hi: any(N <= n and y0 <= u(n) for n in nat) = seq_not_eventually_up(h2)
                cv: any(seq_lim(u, l) for l in real) = real_seq_converges(osc, lo, hi)
                bad: False = auto
            r1: all(any(all(implies(N <= n, u(n) < x) for n in nat) for N in nat) for x in real) = auto
        r2: all(any(all(implies(N <= n, x < u(n)) for n in nat) for N in nat) for x in real) or all(any(all(implies(N <= n, u(n) < x) for n in nat) for N in nat) for x in real) = by(blast, r1)
    return by(blast, r2)
