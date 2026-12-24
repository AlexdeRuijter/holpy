# ruff: noqa: F821
"""Proofs of ``probability`` theorems that do not need Lean."""

from __future__ import annotations

from typing import TypeVar

from holpy.pyproof import Fn, L, auto, by, choose, given, linarith, real, show, theorem
from holpy.pyproof.library import expect_pos, has_expect, lower_sum, prob_space, random_var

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
