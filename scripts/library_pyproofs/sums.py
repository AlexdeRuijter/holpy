# ruff: noqa: F722, F821, F841
"""Proofs of ``sums`` theorems."""

from __future__ import annotations

from typing import TypeVar

from holpy.pyproof import Fn, L, auto, by, choose, given, show, theorem

a = TypeVar("a")

# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []


@theorem(theory="sums")
def nsum_multicount_gen(s: "'a set", t: "'b set", R: "'a => 'b => bool", k: "'b => nat"):
    given(hs=finite(s), ht=finite(t),
          hk=all(card({i for i in s if R(i, j)}) == k(j) for j in t))
    show(nsum(s, lambda i: card({j for j in t if R(i, j)})) == nsum(t, lambda i: k(i)))
    for i in s:
        fin_row: finite({j for j in t if R(i, j)}) = L.finite_restrict
        row: card({j for j in t if R(i, j)}) == nsum({j for j in t if R(i, j)}, lambda j: 1) = L.card_eq_nsum
    for j in t:
        fin_col: finite({i for i in s if R(i, j)}) = L.finite_restrict
        col: nsum({i for i in s if R(i, j)}, lambda i: 1) == card({i for i in s if R(i, j)}) == k(j) = by(
            L.card_eq_nsum, hk)
    chain: (nsum(s, lambda i: card({j for j in t if R(i, j)}))
            == nsum(s, lambda i: nsum({j for j in t if R(i, j)}, lambda j: 1))
            == nsum(t, lambda j: nsum({i for i in s if R(i, j)}, lambda i: 1))
            == nsum(t, lambda j: k(j))) = by(L.nsum_eq, L.nsum_nsum_restrict, L.nsum_eq)


@theorem(theory="sums")
def sum_lt_all(s: Set[a], f: Fn[a, real], g: Fn[a, real]):
    given(hs=finite(s), ne=~(s == set()), h=all(f(x) < g(x) for x in s))
    show(sum(s, f) < sum(s, g))
    for x in s:
        le: f(x) <= g(x) = L.real_lt_imp_le
    if any(x in s for x in a):
        some: any(x in s for x in a)
        w = choose(some)
        lt: f(w) < g(w) = h
        both: (w in s) & (f(w) < g(w)) = L.conjI
        strict: any((x in s) & (f(x) < g(x)) for x in a) = by(witness=w)
        return L.sum_lt
    else:
        for x in a:
            if x in s:
                inhabited: any(y in s for y in a) = by(witness=x)
            same: (x in s) == (x in Set[a]()) = by(L.member_empty_simp, auto)
        empty: s == set() = L.set_equal_iff
        return L.negE_gen


@theorem(theory="sums")
def sum_abs_le(s: "'a set", f: "'a => real", g: "'a => real"):
    given(hs=finite(s), h=all(abs(f(x)) <= g(x) for x in s))
    show(abs(sum(s, f)) <= sum(s, g))
    chain: abs(sum(s, f)) <= sum(s, lambda x: abs(f(x))) <= sum(s, g) = by(L.sum_abs, L.sum_le)


@theorem(theory="sums")
def sum_restrict(s: "'a set", f: "'a => real"):
    given(finite(s))
    show(sum(s, lambda x: f(x) if x in s else 0) == sum(s, f))
    for x in s:
        inside: (f(x) if x in s else 0) == f(x) = L.if_P
    return L.sum_eq


@theorem(theory="sums")
def sum_eq_superset(t: "'a set", s: "'a set", f: "'a => real", g: "'a => real"):
    given(finite(t), t <= s, eq=all(f(x) == g(x) for x in t),
          zero=all(implies(~(x in t), f(x) == 0) for x in s))
    show(sum(s, f) == sum(t, g))
    chain: sum(s, f) == sum(t, f) == sum(t, g) = by(L.sum_superset, L.sum_eq)


@theorem(theory="sums")
def sum_multicount_gen(s: "'a set", t: "'b set", R: "'a => 'b => bool", k: "'b => nat"):
    given(hs=finite(s), ht=finite(t),
          hk=all(card({i for i in s if R(i, j)}) == k(j) for j in t))
    show(sum(s, lambda i: real(card({j for j in t if R(i, j)}))) == sum(t, lambda i: real(k(i))))
    for i in s:
        fin_row: finite({j for j in t if R(i, j)}) = L.finite_restrict
        row: real(card({j for j in t if R(i, j)})) == sum({j for j in t if R(i, j)}, lambda j: real(1)) = L.card_eq_sum
    for j in t:
        fin_col: finite({i for i in s if R(i, j)}) = L.finite_restrict
        col: sum({i for i in s if R(i, j)}, lambda i: real(1)) == real(card({i for i in s if R(i, j)})) == real(k(j)) = by(
            L.card_eq_sum, hk)
    chain: (sum(s, lambda i: real(card({j for j in t if R(i, j)})))
            == sum(s, lambda i: sum({j for j in t if R(i, j)}, lambda j: real(1)))
            == sum(t, lambda j: sum({i for i in s if R(i, j)}, lambda i: real(1)))
            == sum(t, lambda j: real(k(j)))) = by(L.sum_eq, L.sum_sum_restrict, L.sum_eq)


@theorem(theory="sums")
def sum_pos_lt_all(s: "'a set", f: "'a => real"):
    given(hs=finite(s), ne=~(s == set()), h=all(0 < f(x) for x in s))
    show(0 < sum(s, f))
    # Not from sum_pos_lt: as stored before, that was false for the empty set.
    chain: real(0) == sum(s, lambda x: real(0)) < sum(s, f) = by(L.sum_0, L.sum_lt_all)


@theorem(theory="sums")
def sum_pos_lt(s: Set[a], f: Fn[a, real]):
    given(finite(s), all(0 <= f(x) for x in s), any((x in s) & (0 < f(x)) for x in a))
    show(0 < sum(s, f))
    chain: real(0) == sum(s, lambda x: real(0)) < sum(s, f) = by(L.sum_0, L.sum_lt)
