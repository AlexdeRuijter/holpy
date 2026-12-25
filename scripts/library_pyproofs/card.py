# ruff: noqa: F722, F821, F841
"""Proofs of ``card`` theorems.

``countable s`` is defined in ``set``: some sequence ``f: nat ⇒ 'a`` reaches every element
of ``s``, which HOL Light proves of its ``COUNTABLE``. Each proof here gives such a sequence."""

from __future__ import annotations

from typing import TypeVar

from holpy.kernel.type import NatType, TFun, TVar
from holpy.pyproof import Fn, L, auto, by, choose, compute, given, induct, ring, show, theorem
from holpy.pyproof.registries import Domain, register_domain

a = TypeVar("a")
b = TypeVar("b")


@register_domain("seqs")
def _seqs(_compiler, _node):
    """``f in seqs``: ``f`` ranges over ``nat ⇒ 'a``."""
    return Domain(TFun(NatType, TVar("a")))


@register_domain("seqs_b")
def _seqs_b(_compiler, _node):
    """``f in seqs_b``: ``f`` ranges over ``nat ⇒ 'b``."""
    return Domain(TFun(NatType, TVar("b")))


@register_domain("nat_seqs")
def _nat_seqs(_compiler, _node):
    """``f in nat_seqs``: ``f`` ranges over ``nat ⇒ nat``."""
    return Domain(TFun(NatType, NatType))


# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []


@theorem(theory="card")
def nat_countable():
    show(countable(Set[nat].univ))
    for y in nat:
        r: y == y = L.eq_refl
        e: any(n == y for n in nat) = by(witness=y)
    ex: any(all(implies(y in Set[nat].univ, any(f(n) == y for n in nat)) for y in nat) for f in nat_seqs) = by(witness=lambda n: n)
    return L.countable_def


@theorem(theory="card")
def countable_subset(s: Set[a], t: Set[a]):
    given(ht=countable(t), hst=s <= t)
    show(countable(s))
    ex: any(all(implies(y in t, any(f(n) == y for n in nat)) for y in a) for f in seqs) = by(L.countable_def, ht)
    f = choose(ex)
    for y in a:
        if y in s:
            yt: y in t = by(L.subsetE, hst)
            e: any(f(n) == y for n in nat) = auto
    ex2: any(all(implies(y in s, any(g(n) == y for n in nat)) for y in a) for g in seqs) = by(witness=f)
    return L.countable_def


@theorem(theory="card")
def finite_imp_countable(s: Set[a]):
    given(hs=finite(s))
    show(countable(s))
    # Any element of the type will do for the empty set; the drinker theorem gives one.
    ne: any(implies(x0 in s, all(x1 in s for x1 in a)) for x0 in a) = L.drinker
    x0 = choose(ne)
    for y in a:
        if y in Set[a]():
            e0: any(x0 == y for n in nat) = by(auto, L.member_empty_simp)
    ex0: any(all(implies(y in Set[a](), any(f(n) == y for n in nat)) for y in a) for f in seqs) = by(witness=lambda n: x0)
    c0: countable(Set[a]()) = L.countable_def
    for x in a:
        for r in type(s):
            if countable(r):
                ex: any(all(implies(y in r, any(f(n) == y for n in nat)) for y in a) for f in seqs) = by(L.countable_def)
                f = choose(ex)
                for y in a:
                    if y in insert(x, r):
                        either: y == x or y in r = L.member_insert
                        if y == x:
                            z: nat(0) == 0 = L.eq_refl
                            v0: (x if nat(0) == 0 else f(Pre(0))) == x = L.if_P
                            yx: y == x
                            v0y: (x if nat(0) == 0 else f(Pre(0))) == x == y = by(L.if_P, yx)
                            e1: any((x if n == 0 else f(Pre(n))) == y for n in nat) = by(witness=0)
                        elif y in r:
                            en: any(f(n) == y for n in nat) = auto
                            k = choose(en)
                            nz0: ~(0 == Suc(k)) = L.nat_zero_Suc_neq
                            sk: k + 1 == Suc(k) = L.add_1_right
                            nz: ~(k + 1 == 0) = by(auto, nz0, sk)
                            p: Pre(k + 1) == k = L.Pre_add1
                            v1: (x if k + 1 == 0 else f(Pre(k + 1))) == f(Pre(k + 1)) = L.if_not_P
                            v2: (x if k + 1 == 0 else f(Pre(k + 1))) == y = by(v1, p, en)
                            e2: any((x if n == 0 else f(Pre(n))) == y for n in nat) = by(witness=k + 1)
                ex1: any(all(implies(y in insert(x, r), any(g(n) == y for n in nat)) for y in a) for g in seqs) = by(witness=lambda n: x if n == 0 else f(Pre(n)))
                c1: countable(insert(x, r)) = L.countable_def
    back: countable(s) = induct(L.finite_induct, s)
    return auto


@theorem(theory="card")
def countable_image(f: Fn[a, b], s: Set[a]):
    given(hs=countable(s))
    show(countable(image(f, s)))
    ex: any(all(implies(x in s, any(e(n) == x for n in nat)) for x in a) for e in seqs) = by(L.countable_def, hs)
    e = choose(ex)
    for y in b:
        if y in image(f, s):
            pre: any(y == f(x) and x in s for x in a) = L.in_image
            x = choose(pre)
            xs: x in s = auto
            en: any(e(n) == x for n in nat) = auto
            k = choose(en)
            ek: e(k) == x
            yf: y == f(x) = auto
            v: f(e(k)) == f(x) == y = by(ek, yf)
            e1: any(f(e(n)) == y for n in nat) = by(witness=k)
    ex2: any(all(implies(y in image(f, s), any(h(n) == y for n in nat)) for y in b) for h in seqs_b) = by(witness=lambda n: f(e(n)))
    return L.countable_def


@theorem(theory="card")
def countable_empty():
    show(countable(Set[a]()))
    fin: finite(Set[a]()) = L.finite_empty
    return L.finite_imp_countable


@theorem(theory="card")
def countable_union_imp(s: Set[a], t: Set[a]):
    given(hs=countable(s), ht=countable(t))
    show(countable(s | t))
    exf: any(all(implies(y in s, any(f(n) == y for n in nat)) for y in a) for f in seqs) = by(L.countable_def, hs)
    f = choose(exf)
    exg: any(all(implies(y in t, any(g(n) == y for n in nat)) for y in a) for g in seqs) = by(L.countable_def, ht)
    g = choose(exg)
    for y in a:
        if y in s | t:
            either: y in s or y in t = L.member_union_iff
            if y in s:
                en: any(f(n) == y for n in nat) = auto
                k = choose(en)
                fk: f(k) == y
                ev: even(2 * k) = L.even_double
                two: ~(nat(2) == 0) = compute
                d: nat_divide(2 * k, 2) == k = L.div_mult
                v: (f(nat_divide(2 * k, 2)) if even(2 * k) else g(nat_divide(2 * k, 2))) == f(nat_divide(2 * k, 2)) == f(k) == y = by(L.if_P, d, fk)
                e1: any((f(nat_divide(n, 2)) if even(n) else g(nat_divide(n, 2))) == y for n in nat) = by(witness=2 * k)
            elif y in t:
                en2: any(g(n) == y for n in nat) = auto
                k = choose(en2)
                gk: g(k) == y
                od: odd(Suc(2 * k)) = L.odd_double
                nev: ~even(Suc(2 * k)) = by(L.not_even, od)
                eq: Suc(2 * k) == 2 * k + 1 == k * 2 + 1 = by(L.add_1_right, ring)
                lt: nat(1) < 2 = compute
                d2: nat_divide(Suc(2 * k), 2) == k = by(L.div_uniq, eq, lt)
                v2: (f(nat_divide(Suc(2 * k), 2)) if even(Suc(2 * k)) else g(nat_divide(Suc(2 * k), 2))) == g(nat_divide(Suc(2 * k), 2)) == g(k) == y = by(L.if_not_P, d2, gk)
                e2: any((f(nat_divide(n, 2)) if even(n) else g(nat_divide(n, 2))) == y for n in nat) = by(witness=Suc(2 * k))
    ex: any(all(implies(y in s | t, any(h(n) == y for n in nat)) for y in a) for h in seqs) = by(witness=lambda n: f(nat_divide(n, 2)) if even(n) else g(nat_divide(n, 2)))
    return L.countable_def
