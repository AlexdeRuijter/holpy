# ruff: noqa: F722, F821, F841
"""Proofs of ``set`` theorems."""

from __future__ import annotations

from typing import TypeVar

from holpy.kernel.type import TConst, TVar
from holpy.pyproof import Fn, L, Pred, auto, by, chain, choose, decreasing, given, induct, show, theorem
from holpy.pyproof.registries import Domain, register_domain

a = TypeVar("a")
b = TypeVar("b")


@register_domain("sets")
def _sets(_compiler, _node):
    """``A in sets``: ``A`` ranges over ``'a set``."""
    return Domain(TConst("set", TVar("a")))


# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []


@theorem(theory="set")
def finite_finite_unions(s: Set[Set[a]]):
    given(hs=finite(s))
    show(finite(Union(s)) == all(finite(t) for t in s))
    if finite(Union(s)):
        for t in s:
            sub: t <= Union(s) = L.subset_Union
            fin: finite(t) = L.finite_subset
    none: finite(Union(Set[Set[a]]())) = by(L.Union_empty, L.finite_empty)
    empty: implies(all(finite(t) for t in Set[Set[a]]()), finite(Union(Set[Set[a]]()))) = auto
    for x in sets:
        for r in type(s):
            if implies(all(finite(t) for t in r), finite(Union(r))):
                if all(finite(t) for t in insert(x, r)):
                    hyp: all(finite(t) for t in insert(x, r))
                    for t in r:
                        tin: t in insert(x, r) = auto
                        ft: finite(t) = hyp
                    fr: finite(Union(r)) = auto
                    xin: x in insert(x, r) = auto
                    fx: finite(x) = hyp
                    for y in Union(insert(x, r)):
                        ex: any((y in A) & (A in insert(x, r)) for A in sets) = L.member_Union
                        A = choose(ex)
                        yA: y in A = auto
                        either: (A == x) | (A in r) = auto
                        if A == x:
                            e: A == x
                            m1: y in x = by(e, yA)
                            g1: y in x | Union(r) = auto
                        elif A in r:
                            m2: (y in A) & (A in r) = auto
                            ex2: any((y in A) & (A in r) for A in sets) = by(witness=A)
                            m3: y in Union(r) = L.member_Union
                            g1: y in x | Union(r) = auto
                    sub2: Union(insert(x, r)) <= x | Union(r) = L.subsetI
                    fu: finite(x | Union(r)) = L.finite_union_imp
                    goal: finite(Union(insert(x, r))) = L.finite_subset
    back: implies(all(finite(t) for t in s), finite(Union(s))) = induct(L.finite_induct, s)
    return auto


@theorem(theory="set")
def finite_induct_delete(s: Set[a], P: Fn[Set[a], bool]):
    given(hs=finite(s), empty=P(Set[a]()),
          step=all(implies(finite(t), implies(~(t == Set[a]()), any((x in t) & implies(P(delete(t, x)), P(t)) for x in a))) for t in sets))
    show(P(s))
    decreasing(card(s))
    if s == Set[a]():
        e: s == Set[a]()
        goal: P(s) = by(e, empty)
    else:
        ne: ~(s == Set[a]())
        pick: any((x in s) & implies(P(delete(s, x)), P(s)) for x in a) = by(step, hs, ne)
        x = choose(pick)
        xs: x in s = auto
        back: implies(P(delete(s, x)), P(s)) = auto
        fd: finite(delete(s, x)) = L.finite_delete_imp
        if x in delete(s, x):
            both: ~(x == x) & (x in s) = L.member_delete
            no: ~(x == x) = L.conjD1
            same: x == x = auto
            bad: False = by(L.negE, no, same)
        out: ~(x in delete(s, x)) = auto
        whole: insert(x, delete(s, x)) == s = by(L.insert_delete, xs)
        size: card(s) == card(insert(x, delete(s, x))) == IF(x in delete(s, x), card(delete(s, x)), Suc(card(delete(s, x)))) == Suc(card(delete(s, x))) = by(whole, L.card_insert, L.if_not_P)
        le: card(delete(s, x)) <= card(delete(s, x)) = L.less_eq_refl
        lt: card(delete(s, x)) < Suc(card(delete(s, x))) = by(L.less_Suc_lesseq, le)
        smaller: card(delete(s, x)) < card(s) = by(size, lt)
        ih: P(delete(s, x)) = finite_induct_delete(delete(s, x), P)
        goal: P(s) = by(back, ih)


@theorem(theory="set")
def gspec_setspec_univ(t: Fn[b, a]):
    # HOL Light reads `{t k | k IN (:B)}` as this `gspec` term; in HolPy it is the set below.
    show(gspec(Pred[a](lambda v: any(setspec(v, k in Set[b].univ, t(k)) for k in b))) == {y for y in a if any(y == t(k) for k in b)})
    for v in a:
        if any(setspec(v, k in Set[b].univ, t(k)) for k in b):
            ex: any(setspec(v, k in Set[b].univ, t(k)) for k in b)
            k = choose(ex)
            sk: setspec(v, k in Set[b].univ, t(k))
            both: k in Set[b].univ and v == t(k) = by(L.setspec_def, sk)
            e: v == t(k) = auto
            r: any(v == t(k) for k in b) = by(witness=k)
        if any(v == t(k) for k in b):
            ex2: any(v == t(k) for k in b)
            k = choose(ex2)
            vk: v == t(k)
            u: k in Set[b].univ = L.member_univ
            sk2: setspec(v, k in Set[b].univ, t(k)) = by(L.setspec_def, u, vk)
            r2: any(setspec(v, k in Set[b].univ, t(k)) for k in b) = by(witness=k)
        iff: any(setspec(v, k in Set[b].univ, t(k)) for k in b) == any(v == t(k) for k in b) = auto
    fe: Pred[a](lambda v: any(setspec(v, k in Set[b].univ, t(k)) for k in b)) == Pred[a](lambda v: any(v == t(k) for k in b)) = L.extension
    return chain(
        (gspec(Pred[a](lambda v: any(setspec(v, k in Set[b].univ, t(k)) for k in b))) == gspec(Pred[a](lambda v: any(v == t(k) for k in b))), fe),
        (... == {v for v in a if any(v == t(k) for k in b)}, L.gspec_def))
