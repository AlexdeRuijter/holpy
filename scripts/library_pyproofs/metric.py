# ruff: noqa: F722, F821, F841
"""Proofs of ``metric`` theorems.

``net``, ``within`` and ``eventually`` are axiomatic constants, so these rest on the stored
facts about them (``eventually_mono_conj``, ``always_eventually``, ``eventually_and``)."""

from __future__ import annotations

from typing import TypeVar

from holpy.pyproof import L, auto, by, choose, given, linarith, show, theorem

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
