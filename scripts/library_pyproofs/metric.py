# ruff: noqa: F722, F821, F841
"""Proofs of ``metric`` theorems.

``net``, ``within`` and ``eventually`` are axiomatic constants, so these rest on the stored
facts about them (``eventually_mono_conj``, ``always_eventually``, ``eventually_and``)."""

from __future__ import annotations

from typing import TypeVar

from holpy.pyproof import L, auto, by, choose, given, induct, linarith, show, theorem

a = TypeVar("a")

# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []


@theorem(theory="metric")
def eventually_mp(P: Pred[a], Q: Pred[a], net: "'a net"):
    given(hpq=eventually(lambda x: implies(P(x), Q(x)), net), hp=eventually(P, net))
    show(eventually(Q, net))
    pair: eventually(lambda x: implies(P(x), Q(x)), net) & eventually(P, net) = L.conjI
    both: eventually(lambda x: implies(P(x), Q(x)) & P(x), net) = L.eventually_and
    for x in a:
        if implies(P(x), Q(x)) & P(x):
            q: Q(x) = auto
    mono: all(implies(implies(P(x), Q(x)) & P(x), Q(x)) for x in a) & eventually(lambda x: implies(P(x), Q(x)) & P(x), net) = L.conjI
    return L.eventually_mono_conj


@theorem(theory="metric")
def eventually_true(net: "'a net"):
    show(eventually(lambda x: True, net) == True)
    t: True = L.trueI
    ev: eventually(lambda x: True, net) = L.always_eventually
    return auto


@theorem(theory="metric")
def real_bounded_shrink(s: Set[real]):
    show(real_bounded({x / (1 + abs(x)) for x in s}))
    for y in {x / (1 + abs(x)) for x in s}:
        ex: any((y == x / (1 + abs(x))) & (x in s) for x in real) = L.in_image
        x = choose(ex)
        yx: y == x / (1 + abs(x)) = L.conjD1
        nonneg: 0 <= abs(x) = L.real_abs_pos
        pos: 0 < 1 + abs(x) = linarith
        small: abs(x) <= 1 * (1 + abs(x)) = linarith
        quot: abs(x) / (1 + abs(x)) <= 1 = L.real_le_ldiv_eq
        den: abs(1 + abs(x)) == 1 + abs(x) = linarith
        eq: abs(y) == abs(x / (1 + abs(x))) == abs(x) / abs(1 + abs(x)) == abs(x) / (1 + abs(x)) = by(yx, L.real_abs_div, den)
        bound: abs(y) <= 1 = linarith
    exB: any(all(abs(y) <= B for y in {x / (1 + abs(x)) for x in s}) for B in real) = by(witness=1)
    return L.real_bounded_def


b = TypeVar("b")


@theorem(theory="metric")
def eventually_forall(P: Fn[b, a, bool], net: "'a net", s: Set[b]):
    given(h=finite(s), hs=~(s == set()))
    show(eventually(lambda x: all(implies(c in s, P(c, x)) for c in b), net) == all(implies(c in s, eventually(P(c), net)) for c in b))
    if eventually(lambda x: all(implies(c in s, P(c, x)) for c in b), net):
        for c in b:
            if c in s:
                for x in a:
                    if all(implies(d in s, P(d, x)) for d in b):
                        p: P(c, x) = auto
                e: eventually(P(c), net) = L.eventually_mono
    if all(implies(c in Set[b](), eventually(P(c), net)) for c in b):
        for x in a:
            for c in b:
                if c in Set[b]():
                    f: P(c, x) = by(auto, L.member_empty_simp)
        b0: eventually(lambda x: all(implies(c in Set[b](), P(c, x)) for c in b), net) = L.always_eventually
    for y in b:
        for r in type(s):
            if implies(all(implies(c in r, eventually(P(c), net)) for c in b), eventually(lambda x: all(implies(c in r, P(c, x)) for c in b), net)):
                if all(implies(c in insert(y, r), eventually(P(c), net)) for c in b):
                    yin: y in insert(y, r) = auto
                    ey: eventually(P(y), net) = auto
                    for c in b:
                        if c in r:
                            either: c == y or c in r = auto
                            cin: c in insert(y, r) = L.member_insert
                            ec: eventually(P(c), net) = auto
                    er: eventually(lambda x: all(implies(c in r, P(c, x)) for c in b), net) = auto
                    pair: eventually(P(y), net) and eventually(lambda x: all(implies(c in r, P(c, x)) for c in b), net) = auto
                    both: eventually(lambda x: P(y, x) and all(implies(c in r, P(c, x)) for c in b), net) = L.eventually_and
                    for x in a:
                        if P(y, x) and all(implies(c in r, P(c, x)) for c in b):
                            for c in b:
                                if c in insert(y, r):
                                    either: c == y or c in r = L.member_insert
                                    q: P(c, x) = auto
                    goal: eventually(lambda x: all(implies(c in insert(y, r), P(c, x)) for c in b), net) = L.eventually_mono
    back: implies(all(implies(c in s, eventually(P(c), net)) for c in b), eventually(lambda x: all(implies(c in s, P(c, x)) for c in b), net)) = induct(L.finite_induct, s)
    return auto


# ``eventually_imp_within`` is stored after ``eventually_mono``, which its proof needs.


@theorem(theory="metric")
def eventually_imp_within(P: Pred[a], net: "'a net", s: Set[a]):
    given(h=eventually(P, net))
    show(eventually(P, within(net, s)))
    for x in a:
        if P(x):
            q: implies(x in s, P(x)) = auto
    e: eventually(lambda x: implies(x in s, P(x)), net) = L.eventually_mono
    return by(L.eventually_within_imp, e)
