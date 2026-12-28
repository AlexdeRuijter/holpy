# ruff: noqa: F821, F841  (F841: a step that only states a fact is a local name in pyproof)
"""Proofs of ``realintegral`` theorems.

Theorems are listed in the order they have in ``realintegral.json``: each one is compiled
with only the theorems stored before it.

Negligible sets (``real_negligible``). ``real_negligible_sing`` is a HOL Light import.
``real_negligible_measure_0`` ties the constant to HOL Light's, which has another definition.
``real_negligible_translation`` and ``_rev`` follow from ``has_real_measure_0``, since a set
is negligible exactly when it has measure 0.

``real_fundamental_theorem_of_calculus_interior`` follows from
``real_fundamental_theorem_of_calculus``: a derivative at every point of the closed interval
is in particular a derivative within it, so the within-form hypothesis of the latter holds.
"""

from __future__ import annotations

from typing import TypeVar

from holpy.pyproof import Fn, L, by, given, show, theorem


@theorem(theory="realintegral")
def real_negligible_subset(s: Set[real], t: Set[real]):
    given(hs=real_negligible(s), hts=t <= s)
    show(real_negligible(t))
    for a in real:
        for b in real:
            for x in real:
                if x in real_closed_interval(a, b) - s:
                    assert (x in real_closed_interval(a, b)) & ~(x in s), by(L.member_diff)
                    assert ~(x in s), by(L.conjD2)
                    if x in t:
                        assert x in s, by(L.subsetE, hts)
                    assert ~(x in t), by(auto)
                    assert indicator(t)(x) == 0, by((L.indicator_def, L.if_not_P1))
            assert has_real_integral(indicator(t), 0, real_closed_interval(a, b)), \
                by(L.has_real_integral_negligible)
    assert real_negligible(t), by(L.real_negligible_def)


@theorem(theory="realintegral")
def real_negligible_union(s: Set[real], t: Set[real]):
    given(hs=real_negligible(s), ht=real_negligible(t))
    show(real_negligible(s | t))
    hd: real_negligible(t - s) = by(L.real_negligible_diff, ht)
    for x in real:
        if x in s:
            assert x in s | t, by(auto, L.member_union_iff)
            assert ~(x in t - s), by(auto, L.member_diff)
            assert indicator(s | t)(x) == 1, by(L.indicator_def, L.if_P1)
            assert indicator(s)(x) == 1, by(L.indicator_def, L.if_P1)
            assert indicator(t - s)(x) == 0, by(L.indicator_def, L.if_not_P1)
            assert indicator(s)(x) + indicator(t - s)(x) == indicator(s | t)(x), by(auto)
        else:
            assert ~(x in s), by(auto)
            if x in t:
                assert x in s | t, by(auto, L.member_union_iff)
                assert x in t - s, by(auto, L.member_diff)
                assert indicator(s | t)(x) == 1, by(L.indicator_def, L.if_P1)
                assert indicator(t - s)(x) == 1, by(L.indicator_def, L.if_P1)
                assert indicator(s)(x) == 0, by(L.indicator_def, L.if_not_P1)
                assert indicator(s)(x) + indicator(t - s)(x) == indicator(s | t)(x), by(auto)
            else:
                assert ~(x in s | t), by(auto, L.member_union_iff)
                assert ~(x in t - s), by(auto, L.member_diff)
                assert indicator(s | t)(x) == 0, by(L.indicator_def, L.if_not_P1)
                assert indicator(s)(x) == 0, by(L.indicator_def, L.if_not_P1)
                assert indicator(t - s)(x) == 0, by(L.indicator_def, L.if_not_P1)
                assert indicator(s)(x) + indicator(t - s)(x) == indicator(s | t)(x), by(auto)
    assert all(all(has_real_integral(indicator(s), 0, real_closed_interval(a, b)) for b in real)
               for a in real), by(L.real_negligible_def, hs)
    assert all(all(has_real_integral(indicator(t - s), 0, real_closed_interval(a, b)) for b in real)
               for a in real), by(L.real_negligible_def, hd)
    for a in real:
        for b in real:
            assert has_real_integral(lambda x: indicator(s)(x) + indicator(t - s)(x), 0 + 0,
                                     real_closed_interval(a, b)), by(L.has_real_integral_add)
            for x in real:
                if x in real_closed_interval(a, b):
                    assert indicator(s)(x) + indicator(t - s)(x) == indicator(s | t)(x), by(auto)
            assert has_real_integral(indicator(s | t), 0 + 0, real_closed_interval(a, b)), \
                by(L.has_real_integral_eq)
            assert has_real_integral(indicator(s | t), 0 + 0, real_closed_interval(a, b)) == \
                has_real_integral(indicator(s | t), 0, real_closed_interval(a, b)), by(L.real_add_rid)
            assert has_real_integral(indicator(s | t), 0, real_closed_interval(a, b)), by(auto)
    assert real_negligible(s | t), by(L.real_negligible_def)


@theorem(theory="realintegral")
def real_negligible(s: Set[real]):
    show(real_negligible(s) == all(has_real_integral(indicator(s), 0, t) for t in type(s)))
    if real_negligible(s):
        for t in type(s):
            for x in real:
                if x in t - s:
                    assert (x in t) & ~(x in s), by(L.member_diff)
                    assert ~(x in s), by(L.conjD2)
                    assert indicator(s)(x) == 0, by((L.indicator_def, L.if_not_P1))
            assert has_real_integral(indicator(s), 0, t), by(L.has_real_integral_negligible)
    if all(has_real_integral(indicator(s), 0, t) for t in type(s)):
        assert all(all(has_real_integral(indicator(s), 0, real_closed_interval(a, b)) for b in real)
                   for a in real), by(auto)
        assert real_negligible(s), by(L.real_negligible_def)
    assert real_negligible(s) == all(has_real_integral(indicator(s), 0, t) for t in type(s)), by(L.iffI)


@theorem(theory="realintegral")
def real_negligible_finite(s: Set[real]):
    given(hfin=finite(s))
    show(real_negligible(s))
    assert real_negligible(set()), by(L.real_negligible_empty)
    for x in real:
        for s1 in type(s):
            if real_negligible(s1):
                assert real_negligible(insert(x, s1)), by(L.real_negligible_insert)
    assert real_negligible(s), by(L.finite_induct, hfin)


@theorem(theory="realintegral")
def real_fundamental_theorem_of_calculus_interior(a: real, b: real, f: Fn[real, real], f1: Fn[real, real]):
    given(hab=a <= b, hc=real_continuous_on(f, real_closed_interval(a, b)),
          hd=all(has_real_derivative(f, f1(x), atreal(x)) for x in real_closed_interval(a, b)))
    show(has_real_integral(f1, f(b) - f(a), real_closed_interval(a, b)))
    for x in real_closed_interval(a, b):
        hx: has_real_derivative(f, f1(x), atreal(x)) = hd
        dw: has_real_derivative(f, f1(x), within(atreal(x), real_closed_interval(a, b))) = \
            by(L.has_real_derivative_atreal_within, hx)
    assert has_real_integral(f1, f(b) - f(a), real_closed_interval(a, b)), \
        by(L.real_fundamental_theorem_of_calculus, hab)


@theorem(theory="realintegral")
def has_real_measure_union_real_negligible(s: Set[real], t: Set[real], m: real):
    given(hs=has_real_measure(s, m), ht=real_negligible(t))
    show(has_real_measure(s | t, m))
    hsi: has_real_integral(lambda x: real(1), m, s) = by(L.has_real_measure_def, hs)
    for x in real:
        if x in t - t:
            assert (x in t) & ~(x in t), by(L.member_diff)
            assert ~(x in t), by(L.conjD2)
            assert real(1) == 0, by(auto)
    hti: has_real_integral(lambda x: real(1), 0, t) = by(L.has_real_integral_negligible, ht)
    hor: real_negligible(s) | real_negligible(t) = by(auto)
    hst: real_negligible(s & t) = by(L.real_negligible_inter, hor)
    hu: has_real_integral(lambda x: real(1), m + 0, s | t) = by(L.has_real_integral_union, hsi, hti, hst)
    assert has_real_integral(lambda x: real(1), m, s | t), by(L.real_add_rid, hu)
    assert has_real_measure(s | t, m), by(L.has_real_measure_def)


@theorem(theory="realintegral")
def has_real_measure_real_negligible_union(s1: Set[real], m1: real, s2: Set[real], m2: real):
    given(h1=has_real_measure(s1, m1), h2=has_real_measure(s2, m2), hn=real_negligible(s1 & s2))
    show(has_real_measure(s1 | s2, m1 + m2))
    a1: has_real_integral(lambda x: real(1), m1, s1) = by(L.has_real_measure_def, h1)
    a2: has_real_integral(lambda x: real(1), m2, s2) = by(L.has_real_measure_def, h2)
    a3: has_real_integral(lambda x: real(1), m1 + m2, s1 | s2) = by(L.has_real_integral_union, a1, a2, hn)
    assert has_real_measure(s1 | s2, m1 + m2), by(L.has_real_measure_def, a3)


@theorem(theory="realintegral")
def has_real_measure_almost(s: Set[real], m: real, t: Set[real], s1: Set[real]):
    given(hs=has_real_measure(s, m), ht=real_negligible(t), he=s | t == s1 | t)
    show(has_real_measure(s1, m))
    hu: has_real_measure(s | t, m) = by(L.has_real_measure_union_real_negligible, hs, ht)
    hu1: has_real_measure(s1 | t, m) = by(he, hu)
    hd0: has_real_measure((s1 | t) - t, m) = by(L.has_real_measure_diff_real_negligible, hu1, ht)
    for x in (s1 | t) - t:
        assert (x in s1 | t) & ~(x in t), by(L.member_diff)
        assert x in s1 | t, by(L.conjD1)
        assert (x in s1) | (x in t), by(L.member_union_iff)
        assert ~(x in t), by(L.conjD2)
        assert x in s1, by(auto)
        assert (x in s1) & ~(x in t), by(auto)
        assert x in s1 - t, by(L.member_diff)
    hsub1: (s1 | t) - t <= s1 - t = by(L.subsetI)
    for x in s1 - t:
        assert (x in s1) & ~(x in t), by(L.member_diff)
        assert x in s1, by(L.conjD1)
        assert (x in s1) | (x in t), by(auto)
        assert x in s1 | t, by(L.member_union_iff)
        assert ~(x in t), by(L.conjD2)
        assert (x in s1 | t) & ~(x in t), by(L.conjI)
        assert x in (s1 | t) - t, by(L.member_diff)
    hsub2: s1 - t <= (s1 | t) - t = by(L.subsetI)
    d1: (s1 | t) - t == s1 - t = by(L.subset_antisym)
    hd: has_real_measure(s1 - t, m) = by(d1, hd0)
    for x in s1 & t:
        assert (x in s1) & (x in t), by(L.member_inter_iff)
        assert x in t, by(L.conjD2)
    hsub: s1 & t <= t = by(L.subsetI)
    hv: real_negligible(s1 & t) = by(L.real_negligible_subset, ht, hsub)
    hf: has_real_measure((s1 - t) | (s1 & t), m) = by(L.has_real_measure_union_real_negligible, hd, hv)
    for x in (s1 - t) | (s1 & t):
        assert (x in s1 - t) | (x in s1 & t), by(L.member_union_iff)
        if x in s1 - t:
            assert (x in s1) & ~(x in t), by(L.member_diff)
            assert x in s1, by(L.conjD1)
        else:
            assert x in s1 & t, by(auto)
            assert (x in s1) & (x in t), by(L.member_inter_iff)
            assert x in s1, by(L.conjD1)
    hsub3: (s1 - t) | (s1 & t) <= s1 = by(L.subsetI)
    for x in s1:
        if x in t:
            assert (x in s1) & (x in t), by(auto)
            assert x in s1 & t, by(L.member_inter_iff)
            assert (x in s1 - t) | (x in s1 & t), by(auto)
            assert x in (s1 - t) | (s1 & t), by(L.member_union_iff)
        else:
            assert (x in s1) & ~(x in t), by(auto)
            assert x in s1 - t, by(L.member_diff)
            assert (x in s1 - t) | (x in s1 & t), by(auto)
            assert x in (s1 - t) | (s1 & t), by(L.member_union_iff)
    hsub4: s1 <= (s1 - t) | (s1 & t) = by(L.subsetI)
    e3: (s1 - t) | (s1 & t) == s1 = by(L.subset_antisym)
    assert has_real_measure(s1, m), by(e3, hf)


# Library gaps: the proofs with a gap, those that did not replay, and the two unproved
# theorems they need. Everything is below the older proofs, so their source lines stay.
# ``has_real_integral_const`` is at the end of this file: it is stored after
# ``real_fundamental_theorem_of_calculus``, from which it follows.

from holpy.data.set import setT  # noqa: E402
from holpy.kernel.type import RealType  # noqa: E402
from holpy.pyproof import Domain, Pred, choose, register_domain  # noqa: E402


a = TypeVar("a")


@register_domain("real_sets")
def _real_sets(compiler, node):
    """``{y for y in real_sets if P(y)}``: pyproof has no domain for the sets of reals."""
    return Domain(setT(RealType))


NEW = [
    ("real_integral_unique", {
        "name": "real_the_cong", "ty": "thm", "vars": {"P": "real ⇒ bool", "Q": "real ⇒ bool"},
        "prop": "(∀x. P x ⟷ Q x) ⟶ The P = The Q"}),
    ("absolutely_real_integrable_le", {
        "name": "absolutely_real_integrable_eq", "ty": "thm",
        "vars": {"f": "real ⇒ real", "g": "real ⇒ real", "s": "real set"},
        "prop": "(∀x. x ∈ s ⟶ f x = g x) ⟶ absolutely_real_integrable_on f s ⟶ absolutely_real_integrable_on g s"}),
    ("real_negligible_countable_unions", {
        "name": "member_Union_range", "ty": "thm", "vars": {"s": "nat ⇒ real set", "x": "real"},
        "prop": "x ∈ ⋃({y. ∃n. y = s n}) ⟷ (∃n. x ∈ s n)"}),
    ("member_Union_range", {
        "name": "member_Union_upto", "ty": "thm", "vars": {"s": "nat ⇒ real set", "n": "nat", "x": "real"},
        "prop": "x ∈ ⋃({y. ∃k. y = s k ∧ k ≤ n}) ⟷ (∃k. x ∈ s k ∧ k ≤ n)"}),
    ("member_Union_upto", {
        "name": "real_measurable_Union_upto", "ty": "thm", "vars": {"s": "nat ⇒ real set", "n": "nat"},
        "prop": "(∀n. real_measurable (s n)) ⟶ real_measurable (⋃({y. ∃k. y = s k ∧ k ≤ n}))"}),
]


@theorem(theory="realintegral")
def real_integrable_integral(f: Fn[real, real], i: Set[real]):
    given(h=real_integrable_on(f, i))
    show(has_real_integral(f, real_integral(i, f), i))
    ex: any(has_real_integral(f, y, i) for y in real) = by(L.real_integrable_on_def, h)
    y = choose(ex)
    some: has_real_integral(f, Some(lambda z: has_real_integral(f, z, i)), i) = \
        L.some_AX(P=lambda z: has_real_integral(f, z, i), x=y)
    val: real_integral(i, f) == The(lambda z: has_real_integral(f, z, i)) \
        == Some(lambda z: has_real_integral(f, z, i)) = by(L.real_integral_def, L.The_def)
    return by(val, some)


@theorem(theory="realintegral")
def real_integral_unique(f: Fn[real, real], y: real, k: Set[real]):
    given(h=has_real_integral(f, y, k))
    show(real_integral(k, f) == y)
    hi: real_integrable_on(f, k) = L.has_real_integral_integrable(h)
    hv: has_real_integral(f, real_integral(k, f), k) = L.real_integrable_integral(hi)
    return L.has_real_integral_unique(hv, h)


@theorem(theory="realintegral")
def real_the_cong(P: Pred[real], Q: Pred[real]):
    given(h=all(P(x) == Q(x) for x in real))
    show(The(P) == The(Q))
    pq: P == Q = L.extension
    c: The(P) == The(P) == The(Q) = by(auto, pq)


@theorem(theory="realintegral")
def real_integrable_subinterval(f: Fn[real, real], A: real, B: real, c: real, d: real):
    given(h=real_integrable_on(f, real_closed_interval(A, B)),
          hs=real_closed_interval(c, d) <= real_closed_interval(A, B))
    show(real_integrable_on(f, real_closed_interval(c, d)))
    hv: has_real_integral(f, real_integral(real_closed_interval(A, B), f), real_closed_interval(A, B)) = \
        L.real_integrable_integral(h)
    alt = L.has_real_integral_alt(hv)
    loc = L.conjD1(alt)
    r: real_integrable_on(lambda x: f(x) if x in real_closed_interval(A, B) else 0, real_closed_interval(c, d)) = loc
    for x in real_closed_interval(c, d):
        m: x in real_closed_interval(A, B) = L.subsetE(hs)
        e: (f(x) if x in real_closed_interval(A, B) else 0) == f(x) = L.if_P1(m)
    return L.real_integrable_eq(e, r)


@theorem(theory="realintegral")
def real_integral_spike_set(f: Fn[real, real], s: Set[real], t: Set[real]):
    given(h=real_negligible((s - t) | (t - s)))
    show(real_integral(s, f) == real_integral(t, f))
    for y in real:
        e: has_real_integral(f, y, s) == has_real_integral(f, y, t) = L.has_real_integral_spike_set_eq(h)
    fe: The(lambda y: has_real_integral(f, y, s)) \
        == The(lambda y: has_real_integral(f, y, t)) = L.real_the_cong(e)
    c: (real_integral(s, f) == The(lambda y: has_real_integral(f, y, s))
        == The(lambda y: has_real_integral(f, y, t)) == real_integral(t, f)) = by(
        L.real_integral_def, fe, L.real_integral_def)


@theorem(theory="realintegral")
def real_integral_restrict(f: Fn[real, real], s: Set[real], t: Set[real]):
    given(h=s <= t)
    show(real_integral(t, lambda x: f(x) if x in s else 0) == real_integral(s, f))
    for y in real:
        e: has_real_integral(lambda x: f(x) if x in s else 0, y, t) == has_real_integral(f, y, s) = \
            L.has_real_integral_restrict(h)
    fe: The(lambda y: has_real_integral(lambda x: f(x) if x in s else 0, y, t)) \
        == The(lambda y: has_real_integral(f, y, s)) = L.real_the_cong(e)
    c: (real_integral(t, lambda x: f(x) if x in s else 0)
        == The(lambda y: has_real_integral(lambda x: f(x) if x in s else 0, y, t))
        == The(lambda y: has_real_integral(f, y, s)) == real_integral(s, f)) = by(
        L.real_integral_def, fe, L.real_integral_def)


@theorem(theory="realintegral")
def has_real_integral_union(f: Fn[real, real], i: real, s: Set[real], j: real, t: Set[real]):
    given(hs=has_real_integral(f, i, s), ht=has_real_integral(f, j, t), hn=real_negligible(s & t))
    show(has_real_integral(f, i + j, s | t))
    hs1: has_real_integral(lambda x: f(x) if x in s else 0, i, univ) = L.has_real_integral_restrict_univ
    ht1: has_real_integral(lambda x: f(x) if x in t else 0, j, univ) = L.has_real_integral_restrict_univ
    add: has_real_integral(lambda x: (f(x) if x in s else 0) + (f(x) if x in t else 0), i + j, univ) = \
        L.has_real_integral_add(hs1, ht1)
    for x in real:
        if x in univ - (s & t):
            out: ~((x in s) & (x in t)) = by(auto, L.member_diff, L.member_inter_iff)
            mem: (x in s | t) == ((x in s) | (x in t)) = L.member_union_iff
            if x in s:
                nt: ~(x in t) = auto
                ms: x in s | t = auto
                a1: (f(x) if x in s | t else 0) == f(x) = L.if_P1(ms)
                a2: (f(x) if x in s else 0) == f(x) = L.if_P1
                a3: (f(x) if x in t else 0) == 0 = L.if_not_P1(nt)
                e: (f(x) if x in s | t else 0) == (f(x) if x in s else 0) + (f(x) if x in t else 0) = by(linarith, a1, a2, a3)
            else:
                b2: (f(x) if x in s else 0) == 0 = L.if_not_P1
                if x in t:
                    mt: x in s | t = auto
                    a1: (f(x) if x in s | t else 0) == f(x) = L.if_P1(mt)
                    a3: (f(x) if x in t else 0) == f(x) = L.if_P1
                    e: (f(x) if x in s | t else 0) == (f(x) if x in s else 0) + (f(x) if x in t else 0) = by(linarith, a1, b2, a3)
                else:
                    mn: ~(x in s | t) = auto
                    a1: (f(x) if x in s | t else 0) == 0 = L.if_not_P1(mn)
                    a3: (f(x) if x in t else 0) == 0 = L.if_not_P1
                    e: (f(x) if x in s | t else 0) == (f(x) if x in s else 0) + (f(x) if x in t else 0) = by(linarith, a1, b2, a3)
    u: has_real_integral(lambda x: f(x) if x in s | t else 0, i + j, univ) = L.has_real_integral_spike(hn, e, add)
    return L.has_real_integral_restrict_univ


@theorem(theory="realintegral")
def absolutely_real_integrable_eq(f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    given(h=all(f(x) == g(x) for x in s), hf=absolutely_real_integrable_on(f, s))
    show(absolutely_real_integrable_on(g, s))
    c: real_integrable_on(f, s) and real_integrable_on(lambda x: abs(f(x)), s) = \
        by(L.absolutely_real_integrable_on_def, hf)
    i1: real_integrable_on(f, s) = auto
    i2: real_integrable_on(lambda x: abs(f(x)), s) = auto
    for x in s:
        e: f(x) == g(x) = h
        ea: abs(f(x)) == abs(f(x)) == abs(g(x)) = by(auto, e)
    j1: real_integrable_on(g, s) = L.real_integrable_eq(h, i1)
    j2: real_integrable_on(lambda x: abs(g(x)), s) = L.real_integrable_eq(ea, i2)
    k = L.conjI(j1, j2)
    return L.absolutely_real_integrable_on_def


@theorem(theory="realintegral")
def absolutely_real_integrable_0(s: Set[real]):
    show(absolutely_real_integrable_on(lambda x: real(0), s))
    z: real_integrable_on(lambda x: real(0), s) = L.real_integrable_0
    for x in s:
        e: real(0) == abs(real(0)) = auto
    a: real_integrable_on(lambda x: abs(real(0)), s) = L.real_integrable_eq(e, z)
    b = L.conjI(z, a)
    return L.absolutely_real_integrable_on_def


@theorem(theory="realintegral")
def absolutely_real_integrable_restrict_univ(f: Fn[real, real], s: Set[real]):
    show(absolutely_real_integrable_on(lambda x: f(x) if x in s else 0, univ)
         == absolutely_real_integrable_on(f, s))
    for x in real:
        if x in s:
            p1: (f(x) if x in s else 0) == f(x) = L.if_P1
            p2: (abs(f(x)) if x in s else 0) == abs(f(x)) = L.if_P1
            e: abs(f(x) if x in s else 0) == (abs(f(x)) if x in s else 0) = by(linarith, p1, p2)
        else:
            n1: (f(x) if x in s else 0) == 0 = L.if_not_P1
            n2: (abs(f(x)) if x in s else 0) == 0 = L.if_not_P1
            e: abs(f(x) if x in s else 0) == (abs(f(x)) if x in s else 0) = by(linarith, n1, n2)
    for x in real:
        ex: abs(f(x) if x in s else 0) == (abs(f(x)) if x in s else 0) = e
        e2: (abs(f(x)) if x in s else 0) == abs(f(x) if x in s else 0) = auto
    if real_integrable_on(lambda x: abs(f(x) if x in s else 0), univ):
        q1: real_integrable_on(lambda x: abs(f(x)) if x in s else 0, univ) = L.real_integrable_eq(
            f=lambda x: abs(f(x) if x in s else 0), g=lambda x: abs(f(x)) if x in s else 0)
    if real_integrable_on(lambda x: abs(f(x)) if x in s else 0, univ):
        q2: real_integrable_on(lambda x: abs(f(x) if x in s else 0), univ) = L.real_integrable_eq(
            f=lambda x: abs(f(x)) if x in s else 0, g=lambda x: abs(f(x) if x in s else 0))
    r1: real_integrable_on(lambda x: f(x) if x in s else 0, univ) == real_integrable_on(f, s) = \
        L.real_integrable_restrict_univ
    r2: real_integrable_on(lambda x: abs(f(x)) if x in s else 0, univ) == real_integrable_on(lambda x: abs(f(x)), s) = \
        L.real_integrable_restrict_univ
    d1: absolutely_real_integrable_on(lambda x: f(x) if x in s else 0, univ) == (
        real_integrable_on(lambda x: f(x) if x in s else 0, univ)
        and real_integrable_on(lambda x: abs(f(x) if x in s else 0), univ)) = L.absolutely_real_integrable_on_def
    d2: absolutely_real_integrable_on(f, s) == (
        real_integrable_on(f, s) and real_integrable_on(lambda x: abs(f(x)), s)) = L.absolutely_real_integrable_on_def
    return taut


@theorem(theory="realintegral")
def absolutely_real_integrable_max(f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    given(hf=absolutely_real_integrable_on(f, s), hg=absolutely_real_integrable_on(g, s))
    show(absolutely_real_integrable_on(lambda x: max(f(x), g(x)), s))
    p = L.absolutely_real_integrable_add(hf, hg)
    d = L.absolutely_real_integrable_sub(hf, hg)
    a = L.absolutely_real_integrable_abs(d)
    q = L.absolutely_real_integrable_add(p, a)
    r: absolutely_real_integrable_on(lambda x: 1 / 2 * (f(x) + g(x) + abs(f(x) - g(x))), s) = \
        L.absolutely_real_integrable_lmul(q)
    n2: ~(real(2) == 0) = auto
    half: real(2) * (1 / 2) == 1 = L.real_div_lmul(n2)
    for x in s:
        e0: f(x) + g(x) + abs(f(x) - g(x)) == 2 * max(f(x), g(x)) = linarith
        e: (1 / 2 * (f(x) + g(x) + abs(f(x) - g(x))) == 1 / 2 * (2 * max(f(x), g(x)))
            == 2 * (1 / 2) * max(f(x), g(x)) == 1 * max(f(x), g(x)) == max(f(x), g(x))) = by(
            e0, ring, half, L.real_mul_lid)
    return L.absolutely_real_integrable_eq(e, r)


@theorem(theory="realintegral")
def absolutely_real_integrable_continuous(f: Fn[real, real], a: real, b: real):
    given(h=real_continuous_on(f, real_closed_interval(a, b)))
    show(absolutely_real_integrable_on(f, real_closed_interval(a, b)))
    ha: real_continuous_on(lambda x: abs(f(x)), real_closed_interval(a, b)) = L.real_continuous_on_abs_compose(h)
    i: real_integrable_on(f, real_closed_interval(a, b)) = L.real_integrable_continuous(h)
    j: real_integrable_on(lambda x: abs(f(x)), real_closed_interval(a, b)) = L.real_integrable_continuous(ha)
    k = L.conjI(i, j)
    return L.absolutely_real_integrable_on_def


@theorem(theory="realintegral")
def monnegative_absolutely_real_integrable(f: Fn[real, real], s: Set[real]):
    given(hp=all(0 <= f(x) for x in s), hf=real_integrable_on(f, s))
    show(absolutely_real_integrable_on(f, s))
    for x in s:
        p: 0 <= f(x) = hp
        e: f(x) == abs(f(x)) = by(linarith, p)
    a: real_integrable_on(lambda x: abs(f(x)), s) = L.real_integrable_eq(e, hf)
    k = L.conjI(hf, a)
    return L.absolutely_real_integrable_on_def


@theorem(theory="realintegral")
def has_real_measure_mesure(s: Set[real]):
    show(real_measurable(s) == has_real_measure(s, real_measure(s)))
    if real_measurable(s):
        ex: any(has_real_measure(s, m) for m in real) = L.real_measurable_def
        m = choose(ex)
        some: has_real_measure(s, Some(lambda z: has_real_measure(s, z))) = \
            L.some_AX(P=lambda z: has_real_measure(s, z), x=m)
        val: real_measure(s) == The(lambda z: has_real_measure(s, z)) \
            == Some(lambda z: has_real_measure(s, z)) = by(L.real_measure_def, L.The_def)
        fwd: has_real_measure(s, real_measure(s)) = by(val, some)
    if has_real_measure(s, real_measure(s)):
        ex2: any(has_real_measure(s, m) for m in real) = by(witness=real_measure(s))
        bwd: real_measurable(s) = L.real_measurable_def
    return L.iffI(fwd, bwd)


@theorem(theory="realintegral")
def has_real_measure(s: Set[real], m: real):
    show(has_real_measure(s, m) == has_real_integral(lambda x: real(1) if x in s else 0, m, univ))
    r: has_real_integral(lambda x: real(1) if x in s else 0, m, univ) == has_real_integral(lambda x: real(1), m, s) = \
        L.has_real_integral_restrict_univ
    return by(auto, L.has_real_measure_def)


@theorem(theory="realintegral")
def real_negligible_real_interval1(a: real, b: real):
    show(real_negligible(real_closed_interval(a, b)) == (real_open_interval(a, b) == set()))
    hm: has_real_measure(real_closed_interval(a, b), max(b - a, 0)) = L.has_real_measure_real_interval1
    z: has_real_measure(real_closed_interval(a, b), 0) == real_negligible(real_closed_interval(a, b)) = \
        L.has_real_measure_0
    ne: (~(real_open_interval(a, b) == set())) == (a < b) = L.real_open_interval_ne_empty
    if real_negligible(real_closed_interval(a, b)):
        h0: has_real_measure(real_closed_interval(a, b), 0) = auto
        m0: max(b - a, 0) == 0 = L.has_real_measure_unique(hm, h0)
        le: ~(a < b) = by(arith, m0)
        fwd: real_open_interval(a, b) == set() = auto
    if real_open_interval(a, b) == set():
        ge: ~(a < b) = auto
        m1: max(b - a, 0) == 0 = by(arith, ge)
        h1: has_real_measure(real_closed_interval(a, b), 0) = by(m1, hm)
        bwd: real_negligible(real_closed_interval(a, b)) = auto
    return L.iffI(fwd, bwd)


@theorem(theory="realintegral")
def has_real_measure_diff_real_negligible(s: Set[real], m: real, t: Set[real]):
    given(hs=has_real_measure(s, m), ht=real_negligible(t))
    show(has_real_measure(s - t, m))
    hi: has_real_integral(lambda x: real(1), m, s) = by(L.has_real_measure_def, hs)
    for x in (s - (s - t)) | ((s - t) - s):
        u: (x in s - (s - t)) | (x in (s - t) - s) = L.member_union_iff
        md: (x in s - t) == ((x in s) & ~(x in t)) = L.member_diff
        k: x in t = by(auto, L.member_diff)
    sub: (s - (s - t)) | ((s - t) - s) <= t = L.subsetI
    n = L.real_negligible_subset(ht, sub)
    r: has_real_integral(lambda x: real(1), m, s - t) = L.has_real_integral_spike_set(n, hi)
    return L.has_real_measure_def


@theorem(theory="realintegral")
def has_real_measure_union_real_negligible_eq(t: Set[real], s: Set[real], m: real):
    given(ht=real_negligible(t))
    show(has_real_measure(s | t, m) == has_real_measure(s, m))
    for x in ((s | t) - s) | (s - (s | t)):
        u: (x in (s | t) - s) | (x in s - (s | t)) = L.member_union_iff
        mu: (x in s | t) == ((x in s) | (x in t)) = L.member_union_iff
        k: x in t = by(auto, L.member_diff)
    sub: ((s | t) - s) | (s - (s | t)) <= t = L.subsetI
    n = L.real_negligible_subset(ht, sub)
    r: has_real_integral(lambda x: real(1), m, s | t) == has_real_integral(lambda x: real(1), m, s) = \
        L.has_real_integral_spike_set_eq(n)
    return by(auto, L.has_real_measure_def)


@theorem(theory="realintegral")
def has_real_measure_scaling_eq(c: real, s: Set[real], m: real):
    given(hc=~(c == 0))
    show(has_real_measure(image(lambda x: c * x, s), abs(c) * m) == has_real_measure(s, m))
    if has_real_measure(image(lambda x: c * x, s), abs(c) * m):
        h: has_real_measure(image(lambda x: real_inverse(c) * x, image(lambda x: c * x, s)),
                            abs(real_inverse(c)) * (abs(c) * m)) = L.has_real_measure_scaling
        pc: ~(abs(c) == 0) = arith
        em: (abs(real_inverse(c)) * (abs(c) * m) == real_inverse(abs(c)) * (abs(c) * m)
             == (real_inverse(abs(c)) * abs(c)) * m == 1 * m == m) = by(
            L.real_abs_inv, ring, L.real_mul_linv, L.real_mul_lid)
        for x in real:
            inv: real_inverse(c) * (c * x) == (real_inverse(c) * c) * x == 1 * x == x = by(
                ring, L.real_mul_linv, L.real_mul_lid)
        for x in real:
            if x in image(lambda x: real_inverse(c) * x, image(lambda x: c * x, s)):
                e1: any((x == real_inverse(c) * y) & (y in image(lambda x: c * x, s)) for y in real) = L.in_image
                y = choose(e1)
                my: y in image(lambda x: c * x, s) = auto
                e2: any((y == c * z) & (z in s) for z in real) = L.in_image
                z = choose(e2)
                ey: y == c * z = auto
                ex: x == real_inverse(c) * y = auto
                xz: x == real_inverse(c) * y == real_inverse(c) * (c * z) == z = by(ex, ey, inv)
                mz: z in s = auto
                a: x in s = by(xz, mz)
            if x in s:
                j1: (c * x == c * x) & (x in s) = auto
                j2: any((c * x == c * y) & (y in s) for y in real) = by(witness=x)
                i1: c * x in image(lambda x: c * x, s) = L.in_image
                ix: real_inverse(c) * (c * x) == x = inv
                i2: (x == real_inverse(c) * (c * x)) & (c * x in image(lambda x: c * x, s)) = auto
                i3: any((x == real_inverse(c) * y) & (y in image(lambda x: c * x, s)) for y in real) = by(witness=c * x)
                b: x in image(lambda x: real_inverse(c) * x, image(lambda x: c * x, s)) = L.in_image
            q: (x in image(lambda x: real_inverse(c) * x, image(lambda x: c * x, s))) == (x in s) = L.iffI(a, b)
        se: image(lambda x: real_inverse(c) * x, image(lambda x: c * x, s)) == s = L.member_ext
        h2: has_real_measure(s, abs(real_inverse(c)) * (abs(c) * m)) = by(se, h)
        fwd: has_real_measure(s, m) = by(em, h2)
    if has_real_measure(s, m):
        bwd: has_real_measure(image(lambda x: c * x, s), abs(c) * m) = L.has_real_measure_scaling
    return L.iffI(fwd, bwd)


@theorem(theory="realintegral")
def member_Union_range(s: Fn[nat, Set[real]], x: real):
    show((x in Union({y for y in real_sets if any(y == s(n) for n in nat)})) == any(x in s(n) for n in nat))
    if x in Union({y for y in real_sets if any(y == s(n) for n in nat)}):
        e: any((x in A) & (A in {y for y in real_sets if any(y == s(n) for n in nat)}) for A in real_sets) = L.member_Union
        A = choose(e)
        m: A in {y for y in real_sets if any(y == s(n) for n in nat)} = auto
        mc: (A in {y for y in real_sets if any(y == s(n) for n in nat)}) == any(A == s(n) for n in nat) = L.member_collect
        en: any(A == s(n) for n in nat) = auto
        n = choose(en)
        xA: x in A = auto
        An: A == s(n)
        xn: x in s(n) = by(An, xA)
        fwd: any(x in s(n) for n in nat) = by(witness=n)
    if any(x in s(n) for n in nat):
        h: any(x in s(n) for n in nat)
        n = choose(h)
        r: s(n) == s(n) = L.eq_refl
        w: any(s(n) == s(k) for k in nat) = by(witness=n)
        m: s(n) in {y for y in real_sets if any(y == s(n) for n in nat)} = L.member_collect
        c: (x in s(n)) & (s(n) in {y for y in real_sets if any(y == s(n) for n in nat)}) = auto
        e: any((x in A) & (A in {y for y in real_sets if any(y == s(n) for n in nat)}) for A in real_sets) = by(witness=s(n))
        bwd: x in Union({y for y in real_sets if any(y == s(n) for n in nat)}) = L.member_Union
    return L.iffI(fwd, bwd)


@theorem(theory="realintegral")
def member_Union_upto(s: Fn[nat, Set[real]], n: nat, x: real):
    show((x in Union({y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)}))
         == any((x in s(k)) & (k <= n) for k in nat))
    if x in Union({y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)}):
        e: any((x in A) & (A in {y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)}) for A in real_sets) = L.member_Union
        A = choose(e)
        m: A in {y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)} = auto
        mc: (A in {y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)}) == any((A == s(k)) & (k <= n) for k in nat) = L.member_collect
        en: any((A == s(k)) & (k <= n) for k in nat) = auto
        k = choose(en)
        ek: A == s(k) = auto
        xA: x in A = auto
        xk: x in s(k) = by(ek, xA)
        ck: (x in s(k)) & (k <= n) = auto
        fwd: any((x in s(k)) & (k <= n) for k in nat) = by(witness=k)
    if any((x in s(k)) & (k <= n) for k in nat):
        h: any((x in s(k)) & (k <= n) for k in nat)
        k = choose(h)
        r: (s(k) == s(k)) & (k <= n) = auto
        w: any((s(k) == s(j)) & (j <= n) for j in nat) = by(witness=k)
        m: s(k) in {y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)} = L.member_collect
        c: (x in s(k)) & (s(k) in {y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)}) = auto
        e: any((x in A) & (A in {y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)}) for A in real_sets) = by(witness=s(k))
        bwd: x in Union({y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)}) = L.member_Union
    return L.iffI(fwd, bwd)


@theorem(theory="realintegral")
def real_measurable_Union_upto(s: Fn[nat, Set[real]], n: nat):
    given(hm=all(real_measurable(s(n)) for n in nat))
    show(real_measurable(Union({y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)})))
    match n:
        case 0:
            for x in real:
                u: (x in Union({y for y in real_sets if any((y == s(k)) & (k <= 0) for k in nat)})) \
                    == any((x in s(k)) & (k <= 0) for k in nat) = L.member_Union_upto
                if any((x in s(k)) & (k <= 0) for k in nat):
                    h: any((x in s(k)) & (k <= 0) for k in nat)
                    k = choose(h)
                    k0: k == 0 = linarith
                    xk: x in s(k) = auto
                    a: x in s(0) = by(k0, xk)
                if x in s(0):
                    c: (x in s(0)) & (nat(0) <= 0) = by(auto, L.less_eq_refl)
                    b: any((x in s(k)) & (k <= 0) for k in nat) = by(witness=0)
                q: (x in Union({y for y in real_sets if any((y == s(k)) & (k <= 0) for k in nat)})) == (x in s(0)) = taut
            se: Union({y for y in real_sets if any((y == s(k)) & (k <= 0) for k in nat)}) == s(0) = L.member_ext
            m0: real_measurable(s(0)) = hm
            return by(se, m0)
        case Suc(m):
            ih = real_measurable_Union_upto(s, m)
            ms: real_measurable(s(m + 1)) = hm
            mu: real_measurable(Union({y for y in real_sets if any((y == s(k)) & (k <= m) for k in nat)}) | s(m + 1)) = \
                L.real_measurable_union(ih, ms)
            for x in real:
                u1: (x in Union({y for y in real_sets if any((y == s(k)) & (k <= m + 1) for k in nat)})) \
                    == any((x in s(k)) & (k <= m + 1) for k in nat) = L.member_Union_upto
                u0: (x in Union({y for y in real_sets if any((y == s(k)) & (k <= m) for k in nat)})) \
                    == any((x in s(k)) & (k <= m) for k in nat) = L.member_Union_upto
                uu: (x in Union({y for y in real_sets if any((y == s(k)) & (k <= m) for k in nat)}) | s(m + 1)) \
                    == ((x in Union({y for y in real_sets if any((y == s(k)) & (k <= m) for k in nat)})) | (x in s(m + 1))) = \
                    L.member_union_iff
                if any((x in s(k)) & (k <= m + 1) for k in nat):
                    h: any((x in s(k)) & (k <= m + 1) for k in nat)
                    k = choose(h)
                    xk: x in s(k) = auto
                    if k <= m:
                        c: (x in s(k)) & (k <= m) = auto
                        w: any((x in s(k)) & (k <= m) for k in nat) = by(witness=k)
                        a: any((x in s(k)) & (k <= m) for k in nat) | (x in s(m + 1)) = auto
                    else:
                        ke: k == m + 1 = linarith
                        xm: x in s(m + 1) = by(ke, xk)
                        a: any((x in s(k)) & (k <= m) for k in nat) | (x in s(m + 1)) = auto
                if any((x in s(k)) & (k <= m) for k in nat):
                    h: any((x in s(k)) & (k <= m) for k in nat)
                    k = choose(h)
                    xk: x in s(k) = auto
                    le: k <= m + 1 = linarith
                    c: (x in s(k)) & (k <= m + 1) = auto
                    b1: any((x in s(k)) & (k <= m + 1) for k in nat) = by(witness=k)
                if x in s(m + 1):
                    le: m + 1 <= m + 1 = L.less_eq_refl
                    c: (x in s(m + 1)) & (m + 1 <= m + 1) = auto
                    b2: any((x in s(k)) & (k <= m + 1) for k in nat) = by(witness=m + 1)
                q: (x in Union({y for y in real_sets if any((y == s(k)) & (k <= m) for k in nat)}) | s(m + 1)) \
                    == (x in Union({y for y in real_sets if any((y == s(k)) & (k <= m + 1) for k in nat)})) = taut
            se: Union({y for y in real_sets if any((y == s(k)) & (k <= m) for k in nat)}) | s(m + 1) \
                == Union({y for y in real_sets if any((y == s(k)) & (k <= m + 1) for k in nat)}) = L.member_ext
            return by(se, mu)


@theorem(theory="realintegral")
def real_measurable_countable_unions_strong(s: Fn[nat, Set[real]], B: real):
    given(hm=all(real_measurable(s(n)) for n in nat),
          hb=all(real_measure(Union({y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)})) <= B for n in nat))
    show(real_measurable(Union({y for y in real_sets if any(y == s(n) for n in nat)})))
    for n in nat:
        mt: real_measurable(Union({y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)})) = \
            L.real_measurable_Union_upto(hm)
    for n in nat:
        for x in Union({y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)}):
            e: any((x in s(k)) & (k <= n) for k in nat) = L.member_Union_upto
            k = choose(e)
            kn: k <= n = auto
            le: k <= Suc(n) = linarith
            c: (x in s(k)) & (k <= Suc(n)) = auto
            w: any((x in s(k)) & (k <= Suc(n)) for k in nat) = by(witness=k)
            i: x in Union({y for y in real_sets if any((y == s(k)) & (k <= Suc(n)) for k in nat)}) = L.member_Union_upto
        inc: Union({y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)}) \
            <= Union({y for y in real_sets if any((y == s(k)) & (k <= Suc(n)) for k in nat)}) = L.subsetI
    un: real_measurable(Union({z for z in real_sets if any(z == Union({y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)}) for n in nat)})) = \
        L.real_measurable_nested_unions(mt, hb, inc)
    for x in real:
        r1: (x in Union({z for z in real_sets if any(z == Union({y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)}) for n in nat)})) \
            == any(x in Union({y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)}) for n in nat) = L.member_Union_range
        r2: (x in Union({y for y in real_sets if any(y == s(n) for n in nat)})) == any(x in s(n) for n in nat) = L.member_Union_range
        if any(x in Union({y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)}) for n in nat):
            h: any(x in Union({y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)}) for n in nat)
            n = choose(h)
            e: any((x in s(k)) & (k <= n) for k in nat) = L.member_Union_upto
            k = choose(e)
            xk: x in s(k) = auto
            a: any(x in s(n) for n in nat) = by(witness=k)
        if any(x in s(n) for n in nat):
            h: any(x in s(n) for n in nat)
            n = choose(h)
            le: n <= n = L.less_eq_refl
            c: (x in s(n)) & (n <= n) = auto
            w: any((x in s(k)) & (k <= n) for k in nat) = by(witness=n)
            i: x in Union({y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)}) = L.member_Union_upto
            b: any(x in Union({y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)}) for n in nat) = by(witness=n)
        q: (x in Union({z for z in real_sets if any(z == Union({y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)}) for n in nat)})) \
            == (x in Union({y for y in real_sets if any(y == s(n) for n in nat)})) = taut
    se: Union({z for z in real_sets if any(z == Union({y for y in real_sets if any((y == s(k)) & (k <= n) for k in nat)}) for n in nat)}) \
        == Union({y for y in real_sets if any(y == s(n) for n in nat)}) = L.member_ext
    return by(se, un)


@theorem(theory="realintegral")
def has_real_integral_negligible_eq(f: Fn[real, real], s: Set[real]):
    given(hp=all(0 <= f(x) for x in s))
    show(has_real_integral(f, 0, s) == real_negligible({x for x in real if (x in s) & ~(f(x) == 0)}))
    if has_real_integral(f, 0, s):
        for n in nat:
            i0: has_real_integral(lambda x: real(n) * f(x), real(n) * 0, s) = L.has_real_integral_lmul
            i1: has_real_integral(lambda x: real(n) * f(x), 0, s) = by(L.real_mul_rzero, i0)
            for x in real:
                mem: (x in {x for x in real if (x in s) & (1 <= real(n) * f(x))}) \
                    == ((x in s) & (1 <= real(n) * f(x))) = L.member_collect
            for x in s:
                p: 0 <= f(x) = hp
                q: 0 <= real(n) = L.real_pos
                pq: 0 <= real(n) * f(x) = L.real_le_mul(q, p)
                mx: (x in {x for x in real if (x in s) & (1 <= real(n) * f(x))}) == ((x in s) & (1 <= real(n) * f(x))) = mem
                if x in {x for x in real if (x in s) & (1 <= real(n) * f(x))}:
                    ge: 1 <= real(n) * f(x) = auto
                    v: (real(1) if x in {x for x in real if (x in s) & (1 <= real(n) * f(x))} else 0) == 1 = L.if_P1
                    lo: 0 <= (real(1) if x in {x for x in real if (x in s) & (1 <= real(n) * f(x))} else 0) = by(linarith, v)
                    up: (real(1) if x in {x for x in real if (x in s) & (1 <= real(n) * f(x))} else 0) <= real(n) * f(x) = by(linarith, v, ge)
                    bd: (0 <= (real(1) if x in {x for x in real if (x in s) & (1 <= real(n) * f(x))} else 0)) & ((real(1) if x in {x for x in real if (x in s) & (1 <= real(n) * f(x))} else 0) <= real(n) * f(x)) = L.conjI(lo, up)
                else:
                    v: (real(1) if x in {x for x in real if (x in s) & (1 <= real(n) * f(x))} else 0) == 0 = L.if_not_P1
                    lo: 0 <= (real(1) if x in {x for x in real if (x in s) & (1 <= real(n) * f(x))} else 0) = by(linarith, v)
                    up: (real(1) if x in {x for x in real if (x in s) & (1 <= real(n) * f(x))} else 0) <= real(n) * f(x) = by(linarith, v, pq)
                    bd: (0 <= (real(1) if x in {x for x in real if (x in s) & (1 <= real(n) * f(x))} else 0)) & ((real(1) if x in {x for x in real if (x in s) & (1 <= real(n) * f(x))} else 0) <= real(n) * f(x)) = L.conjI(lo, up)
            i2: has_real_integral(lambda x: real(1) if x in {x for x in real if (x in s) & (1 <= real(n) * f(x))} else 0, 0, s) = \
                L.has_real_integral_straddle_null(bd, i1)
            for x in real:
                my: (x in {x for x in real if (x in s) & (1 <= real(n) * f(x))}) == ((x in s) & (1 <= real(n) * f(x))) = mem
                if ~(x in s):
                    nm: ~(x in {x for x in real if (x in s) & (1 <= real(n) * f(x))}) = auto
                    z: (real(1) if x in {x for x in real if (x in s) & (1 <= real(n) * f(x))} else 0) == 0 = L.if_not_P1(nm)
            su: s <= univ = L.subset_univ
            i3: has_real_integral(lambda x: real(1) if x in {x for x in real if (x in s) & (1 <= real(n) * f(x))} else 0, 0, univ) = \
                L.has_real_integral_on_superset(z, su, i2)
            m0: has_real_measure({x for x in real if (x in s) & (1 <= real(n) * f(x))}, 0) = L.has_real_measure
            neg: real_negligible({x for x in real if (x in s) & (1 <= real(n) * f(x))}) = L.has_real_measure_0
        un: real_negligible(Union({y for y in real_sets if any(y == {x for x in real if (x in s) & (1 <= real(n) * f(x))} for n in nat)})) = \
            L.real_negligible_countable_unions(neg)
        for x in {x for x in real if (x in s) & ~(f(x) == 0)}:
            mc: (x in {x for x in real if (x in s) & ~(f(x) == 0)}) == ((x in s) & ~(f(x) == 0)) = L.member_collect
            xs: x in s = auto
            nz: ~(f(x) == 0) = auto
            p: 0 <= f(x) = hp
            pos: 0 < f(x) = by(arith, p, nz)
            ar: all(any(y < real(n) * f(x) for n in nat) for y in real) = L.real_arch(pos)
            ar1: any(1 < real(n) * f(x) for n in nat) = ar
            n = choose(ar1)
            le: 1 <= real(n) * f(x) = linarith
            mn: (x in {x for x in real if (x in s) & (1 <= real(n) * f(x))}) == ((x in s) & (1 <= real(n) * f(x))) = mem
            inn: x in {x for x in real if (x in s) & (1 <= real(n) * f(x))} = auto
            w: any(x in {x for x in real if (x in s) & (1 <= real(n) * f(x))} for n in nat) = by(witness=n)
            fin: x in Union({y for y in real_sets if any(y == {x for x in real if (x in s) & (1 <= real(n) * f(x))} for n in nat)}) = L.member_Union_range
        sub: {x for x in real if (x in s) & ~(f(x) == 0)} <= Union({y for y in real_sets if any(y == {x for x in real if (x in s) & (1 <= real(n) * f(x))} for n in nat)}) = L.subsetI
        fwd: real_negligible({x for x in real if (x in s) & ~(f(x) == 0)}) = L.real_negligible_subset(un, sub)
    if real_negligible({x for x in real if (x in s) & ~(f(x) == 0)}):
        for x in s - {x for x in real if (x in s) & ~(f(x) == 0)}:
            d: (x in s) & ~(x in {x for x in real if (x in s) & ~(f(x) == 0)}) = L.member_diff
            mc: (x in {x for x in real if (x in s) & ~(f(x) == 0)}) == ((x in s) & ~(f(x) == 0)) = L.member_collect
            z: f(x) == 0 = taut
        bwd: has_real_integral(f, 0, s) = L.has_real_integral_negligible
    return L.iffI(fwd, bwd)


# Bridges from the ``_conj`` imports to the forms stored here, and the translation facts.


@theorem(theory="realintegral")
def has_real_integral_alt(f: Fn[real, real], i: real, s: Set[real]):
    show(has_real_integral(f, i, s) == (all(all(real_integrable_on(lambda x: f(x) if x in s else 0, real_closed_interval(a, b)) for b in real) for a in real) and all(implies(0 < e, any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: f(x) if x in s else 0) - i) < e) for b in real) for a in real) for B in real)) for e in real)))
    src: has_real_integral(f, i, s) == (all(all(real_integrable_on(lambda x: f(x) if x in s else 0, real_closed_interval(a, b)) for b in real) for a in real) and all(implies(0 < e, any(0 < B and all(all(implies(real_open_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: f(x) if x in s else 0) - i) < e) for b in real) for a in real) for B in real)) for e in real)) = L.has_real_integral_alt_conj
    if has_real_integral(f, i, s):
        both: all(all(real_integrable_on(lambda x: f(x) if x in s else 0, real_closed_interval(a, b)) for b in real) for a in real) and all(implies(0 < e, any(0 < B and all(all(implies(real_open_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: f(x) if x in s else 0) - i) < e) for b in real) for a in real) for B in real)) for e in real) = by(src)
        lim: all(implies(0 < e, any(0 < B and all(all(implies(real_open_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: f(x) if x in s else 0) - i) < e) for b in real) for a in real) for B in real)) for e in real) = auto
        for e in real:
            if 0 < e:
                ex: any(0 < B and all(all(implies(real_open_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: f(x) if x in s else 0) - i) < e) for b in real) for a in real) for B in real) = lim
                B = choose(ex)
                for a in real:
                    for b in real:
                        if real_closed_interval(-B, B) <= real_closed_interval(a, b):
                            for x in real_open_interval(-B, B):
                                lt: -B < x and x < B = L.in_real_open_interval
                                le1: -B <= x = linarith
                                le2: x <= B = linarith
                                le: -B <= x and x <= B = auto
                                xc: x in real_closed_interval(-B, B) = L.in_real_closed_interval
                            oc: real_open_interval(-B, B) <= real_closed_interval(-B, B) = L.subsetI
                            sub: real_open_interval(-B, B) <= real_closed_interval(a, b) = L.subset_trans
                            r: abs(real_integral(real_closed_interval(a, b), lambda x: f(x) if x in s else 0) - i) < e = auto
                w: 0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: f(x) if x in s else 0) - i) < e) for b in real) for a in real) = auto
                res: any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: f(x) if x in s else 0) - i) < e) for b in real) for a in real) for B in real) = by(witness=B)
    if all(all(real_integrable_on(lambda x: f(x) if x in s else 0, real_closed_interval(a, b)) for b in real) for a in real) and all(implies(0 < e, any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: f(x) if x in s else 0) - i) < e) for b in real) for a in real) for B in real)) for e in real):
        int2: all(all(real_integrable_on(lambda x: f(x) if x in s else 0, real_closed_interval(a, b)) for b in real) for a in real) = auto
        lim2: all(implies(0 < e, any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: f(x) if x in s else 0) - i) < e) for b in real) for a in real) for B in real)) for e in real) = auto
        for e in real:
            if 0 < e:
                ex2: any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: f(x) if x in s else 0) - i) < e) for b in real) for a in real) for B in real) = lim2
                B = choose(ex2)
                for x in real_closed_interval(-B, B):
                    lo: -B <= x and x <= B = L.in_real_closed_interval
                    st1: -(B + 1) < x = linarith
                    st2: x < B + 1 = linarith
                    st: -(B + 1) < x and x < B + 1 = auto
                    xo: x in real_open_interval(-(B + 1), B + 1) = L.in_real_open_interval
                co: real_closed_interval(-B, B) <= real_open_interval(-(B + 1), B + 1) = L.subsetI
                for a in real:
                    for b in real:
                        if real_open_interval(-(B + 1), B + 1) <= real_closed_interval(a, b):
                            sub2: real_closed_interval(-B, B) <= real_closed_interval(a, b) = L.subset_trans
                            r2: abs(real_integral(real_closed_interval(a, b), lambda x: f(x) if x in s else 0) - i) < e = auto
                w2: 0 < B + 1 = linarith
                w3: 0 < B + 1 and all(all(implies(real_open_interval(-(B + 1), B + 1) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: f(x) if x in s else 0) - i) < e) for b in real) for a in real) = auto
                res2: any(0 < B and all(all(implies(real_open_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: f(x) if x in s else 0) - i) < e) for b in real) for a in real) for B in real) = by(witness=B + 1)
        full: all(all(real_integrable_on(lambda x: f(x) if x in s else 0, real_closed_interval(a, b)) for b in real) for a in real) and all(implies(0 < e, any(0 < B and all(all(implies(real_open_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: f(x) if x in s else 0) - i) < e) for b in real) for a in real) for B in real)) for e in real) = L.conjI
        done: has_real_integral(f, i, s) = by(src, full)
    return auto


@theorem(theory="realintegral")
def real_integral_spike(f: Fn[real, real], g: Fn[real, real], s: Set[real], t: Set[real]):
    given(hs=real_negligible(s), h=all(implies(x in diff(t, s), g(x) == f(x)) for x in real))
    show(real_integral(t, f) == real_integral(t, g))
    for y in real:
        e: has_real_integral(f, y, t) == has_real_integral(g, y, t) = L.has_real_integral_spike_eq
    c: The(lambda y: has_real_integral(f, y, t)) == The(lambda y: has_real_integral(g, y, t)) = L.real_the_cong
    r: real_integral(t, f) == The(lambda y: has_real_integral(f, y, t)) == The(lambda y: has_real_integral(g, y, t)) == real_integral(t, g) = by(L.real_integral_def, c, L.real_integral_def)


@theorem(theory="realintegral")
def has_real_integral_affinity(a: real, b: real, c: real, f: Fn[real, real], i: real, m: real):
    given(h=has_real_integral(f, i, real_closed_interval(a, b)), hm=~(m == 0))
    show(has_real_integral(lambda x: f(m * x + c), real_inverse(abs(m)) * i, image(lambda x: real_inverse(m) * (x - c), real_closed_interval(a, b))))
    p: has_real_integral(f, i, real_closed_interval(a, b)) and ~(m == 0) = L.conjI
    return L.has_real_integral_affinity_conj


@theorem(theory="realintegral")
def has_real_measure_real_interval1(a: real, b: real):
    show(has_real_measure(real_closed_interval(a, b), max(b - a, 0)))
    h: all(all(has_real_measure(real_closed_interval(a, b), max(b - a, 0)) for b in real) for a in real) and all(all(has_real_measure(real_open_interval(a, b), max(b - a, 0)) for b in real) for a in real) = L.has_real_measure_real_interval_conj
    return auto


@theorem(theory="realintegral")
def has_real_measure_real_interval2(a: real, b: real):
    show(has_real_measure(real_open_interval(a, b), max(b - a, 0)))
    h: all(all(has_real_measure(real_closed_interval(a, b), max(b - a, 0)) for b in real) for a in real) and all(all(has_real_measure(real_open_interval(a, b), max(b - a, 0)) for b in real) for a in real) = L.has_real_measure_real_interval_conj
    return auto


@theorem(theory="realintegral")
def real_negligible_translation(a: real, s: Set[real]):
    given(h=real_negligible(s))
    show(real_negligible(image(lambda x: x + a, s)))
    m: has_real_measure(s, 0) = L.has_real_measure_0
    t: has_real_measure(image(lambda x: x + a, s), 0) = L.has_real_measure_translation
    return L.has_real_measure_0


@theorem(theory="realintegral")
def has_real_measure_translation_eq(a: real, m: real, s: Set[real]):
    show(has_real_measure(image(lambda x: x + a, s), m) == has_real_measure(s, m))
    if has_real_measure(s, m):
        t: has_real_measure(image(lambda x: x + a, s), m) = L.has_real_measure_translation
    if has_real_measure(image(lambda x: x + a, s), m):
        back: has_real_measure(image(lambda x: x + -a, image(lambda x: x + a, s)), m) = L.has_real_measure_translation
        for y in image(lambda x: x + -a, image(lambda x: x + a, s)):
            e1: any(y == x + -a and x in image(lambda x: x + a, s) for x in real) = L.in_image
            u = choose(e1)
            uin: u in image(lambda x: x + a, s) = auto
            e2: any(u == x + a and x in s for x in real) = L.in_image
            v = choose(e2)
            vy: y == v = linarith
            vs: v in s = auto
            r: y in s = by(vy, vs)
        for y in s:
            k1: y + a == y + a and y in s = auto
            k2: any(y + a == x + a and x in s for x in real) = by(witness=y)
            k3: y + a in image(lambda x: x + a, s) = L.in_image
            k4: y == (y + a) + -a = linarith
            k45: y == y + a + -a and y + a in image(lambda x: x + a, s) = auto
            k5: any(y == x + -a and x in image(lambda x: x + a, s) for x in real) = by(witness=y + a)
            k6: y in image(lambda x: x + -a, image(lambda x: x + a, s)) = L.in_image
        sub1: image(lambda x: x + -a, image(lambda x: x + a, s)) <= s = L.subsetI
        sub2: s <= image(lambda x: x + -a, image(lambda x: x + a, s)) = L.subsetI
        eq: image(lambda x: x + -a, image(lambda x: x + a, s)) == s = L.subset_antisym
        r2: has_real_measure(s, m) = by(eq, back)
    return auto


@theorem(theory="realintegral")
def real_negligible_translation_rev(a: real, s: Set[real]):
    given(h=real_negligible(image(lambda x: x + a, s)))
    show(real_negligible(s))
    m: has_real_measure(image(lambda x: x + a, s), 0) = L.has_real_measure_0
    t: has_real_measure(image(lambda x: x + a, s), 0) == has_real_measure(s, 0) = L.has_real_measure_translation_eq
    m0: has_real_measure(s, 0) = by(t, m)
    return L.has_real_measure_0


@theorem(theory="realintegral")
def real_open_set_rational(s: Set[real]):
    given(h=real_open(s), hs=~(s == set()))
    show(any(rational(x) and x in s for x in real))
    p: real_open(s) and ~(s == set()) = L.conjI
    return L.real_open_set_rational_conj


# ``real_negligible_measure_0`` uses no fact about negligible sets: it is what allows the
# imports about them, so it is stored before the first one.
from typing import TypeVar  # noqa: E402

a = TypeVar("a")

NEW += [
    ("real_integrable_on_subinterval", {"name": "real_integrable_on_halfline", "ty": "thm",
      "vars": {"c": "real", "g": "real ⇒ real"},
      "prop": "real_integrable_on g univ ⟶ real_integrable_on g {y. c ≤ y}"}),
    ("real_integrable_uniform_limit", {
        "name": "real_negligible_measure_0", "ty": "thm", "vars": {"s": "real set"},
        "prop": "has_real_measure s 0 ⟷ real_negligible s"}),
]


@theorem(theory="realintegral")
def real_negligible_measure_0(s: Set[real]):
    show(has_real_measure(s, 0) == real_negligible(s))
    ind: indicator(s) == (lambda x: real(1) if x in s else 0) = L.indicator_def
    if real_negligible(s):
        n: all(all(has_real_integral(indicator(s), 0, real_closed_interval(a, b)) for b in real) for a in real) = L.real_negligible_def
        for a in real:
            for b in real:
                n1: has_real_integral(indicator(s), 0, real_closed_interval(a, b)) = n
                n2: has_real_integral(lambda x: real(1) if x in s else 0, 0, real_closed_interval(a, b)) = by(ind, n1)
                n3: real_integrable_on(lambda x: real(1) if x in s else 0, real_closed_interval(a, b)) = L.has_real_integral_integrable
                n4: real_integral(real_closed_interval(a, b), lambda x: real(1) if x in s else 0) == 0 = L.real_integral_unique
        for e in real:
            if 0 < e:
                for a in real:
                    for b in real:
                        if real_closed_interval(-1, 1) <= real_closed_interval(a, b):
                            v0: real_integral(real_closed_interval(a, b), lambda x: real(1) if x in s else 0) == 0 = auto
                            v: abs(real_integral(real_closed_interval(a, b), lambda x: real(1) if x in s else 0) - 0) < e = linarith
                w0: 0 < real(1) = linarith
                w: 0 < real(1) and all(all(implies(real_closed_interval(-1, 1) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: real(1) if x in s else 0) - 0) < e) for b in real) for a in real) = auto
                r: any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: real(1) if x in s else 0) - 0) < e) for b in real) for a in real) for B in real) = by(witness=1)
        both: all(all(real_integrable_on(lambda x: real(1) if x in s else 0, real_closed_interval(a, b)) for b in real) for a in real) and all(implies(0 < e, any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: real(1) if x in s else 0) - 0) < e) for b in real) for a in real) for B in real)) for e in real) = L.conjI
        i0: has_real_integral(lambda x: real(1), 0, s) = L.has_real_integral_alt
        m: has_real_measure(s, 0) = L.has_real_measure_def
    if has_real_measure(s, 0):
        h0: has_real_integral(lambda x: real(1), 0, s) = L.has_real_measure_def
        h1: all(all(real_integrable_on(lambda x: real(1) if x in s else 0, real_closed_interval(a, b)) for b in real) for a in real) and all(implies(0 < e, any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: real(1) if x in s else 0) - 0) < e) for b in real) for a in real) for B in real)) for e in real) = L.has_real_integral_alt
        hi: all(all(real_integrable_on(lambda x: real(1) if x in s else 0, real_closed_interval(a, b)) for b in real) for a in real) = auto
        hl: all(implies(0 < e, any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: real(1) if x in s else 0) - 0) < e) for b in real) for a in real) for B in real)) for e in real) = auto
        for a in real:
            for b in real:
                j0: real_integrable_on(lambda x: real(1) if x in s else 0, real_closed_interval(a, b)) = hi
                j1: any(has_real_integral(lambda x: real(1) if x in s else 0, k, real_closed_interval(a, b)) for k in real) = L.real_integrable_on_def
                k = choose(j1)
                for x in real_closed_interval(a, b):
                    if x in s:
                        p: 0 <= (real(1) if x in s else 0) = by(L.if_P, linarith)
                    else:
                        p: 0 <= (real(1) if x in s else 0) = by(L.if_not_P, linarith)
                k0: 0 <= k = L.has_real_integral_pos
                g1: all(all(real_integrable_on(lambda x: (real(1) if x in s else 0) if x in real_closed_interval(a, b) else 0, real_closed_interval(c, d)) for d in real) for c in real) and all(implies(0 < e, any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(c, d), abs(real_integral(real_closed_interval(c, d), lambda x: (real(1) if x in s else 0) if x in real_closed_interval(a, b) else 0) - k) < e) for d in real) for c in real) for B in real)) for e in real) = L.has_real_integral_alt
                gi: all(all(real_integrable_on(lambda x: (real(1) if x in s else 0) if x in real_closed_interval(a, b) else 0, real_closed_interval(c, d)) for d in real) for c in real) = auto
                gl: all(implies(0 < e, any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(c, d), abs(real_integral(real_closed_interval(c, d), lambda x: (real(1) if x in s else 0) if x in real_closed_interval(a, b) else 0) - k) < e) for d in real) for c in real) for B in real)) for e in real) = auto
                if ~(k == 0):
                    nz: ~(k == 0) = auto
                    pk: 0 < k = by(arith, k0, nz)
                    pos: 0 < k / 2 = linarith
                    e1: any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(c, d), abs(real_integral(real_closed_interval(c, d), lambda x: real(1) if x in s else 0) - 0) < k / 2) for d in real) for c in real) for B in real) = hl
                    B = choose(e1)
                    e2: any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(c, d), abs(real_integral(real_closed_interval(c, d), lambda x: (real(1) if x in s else 0) if x in real_closed_interval(a, b) else 0) - k) < k / 2) for d in real) for c in real) for B in real) = gl
                    C = choose(e2)
                    for x in real_closed_interval(-B, B):
                        q: -B <= x and x <= B = L.in_real_closed_interval
                        q1: -(B + C) <= x = linarith
                        q2: x <= B + C = linarith
                        q3: x in real_closed_interval(-(B + C), B + C) = by(L.in_real_closed_interval, L.conjI(q1, q2))
                    sb: real_closed_interval(-B, B) <= real_closed_interval(-(B + C), B + C) = L.subsetI
                    for x in real_closed_interval(-C, C):
                        q: -C <= x and x <= C = L.in_real_closed_interval
                        q1: -(B + C) <= x = linarith
                        q2: x <= B + C = linarith
                        q3: x in real_closed_interval(-(B + C), B + C) = by(L.in_real_closed_interval, L.conjI(q1, q2))
                    sc: real_closed_interval(-C, C) <= real_closed_interval(-(B + C), B + C) = L.subsetI
                    u1: abs(real_integral(real_closed_interval(-(B + C), B + C), lambda x: real(1) if x in s else 0) - 0) < k / 2 = auto
                    u2: abs(real_integral(real_closed_interval(-(B + C), B + C), lambda x: (real(1) if x in s else 0) if x in real_closed_interval(a, b) else 0) - k) < k / 2 = auto
                    m1: real_integrable_on(lambda x: real(1) if x in s else 0, real_closed_interval(-(B + C), B + C)) = hi
                    m2: real_integrable_on(lambda x: (real(1) if x in s else 0) if x in real_closed_interval(a, b) else 0, real_closed_interval(-(B + C), B + C)) = gi
                    for x in real_closed_interval(-(B + C), B + C):
                        if x in s:
                            p: 0 <= (real(1) if x in s else 0) = by(L.if_P, linarith)
                        else:
                            p: 0 <= (real(1) if x in s else 0) = by(L.if_not_P, linarith)
                        p1: 0 <= (real(1) if x in s else 0) = auto
                        if x in real_closed_interval(a, b):
                            ie: ((real(1) if x in s else 0) if x in real_closed_interval(a, b) else 0) == (real(1) if x in s else 0) = L.if_P
                            le: ((real(1) if x in s else 0) if x in real_closed_interval(a, b) else 0) <= (real(1) if x in s else 0) = by(linarith, ie)
                        else:
                            ie: ((real(1) if x in s else 0) if x in real_closed_interval(a, b) else 0) == 0 = L.if_not_P
                            le: ((real(1) if x in s else 0) if x in real_closed_interval(a, b) else 0) <= (real(1) if x in s else 0) = by(linarith, ie, p1)
                    u3: real_integral(real_closed_interval(-(B + C), B + C), lambda x: (real(1) if x in s else 0) if x in real_closed_interval(a, b) else 0) <= real_integral(real_closed_interval(-(B + C), B + C), lambda x: real(1) if x in s else 0) = L.real_integral_le
                    bad: k == 0 = by(linarith, u1, u2, u3)
                kz: k == 0 = auto
                z1: has_real_integral(lambda x: real(1) if x in s else 0, 0, real_closed_interval(a, b)) = auto
                z: has_real_integral(indicator(s), 0, real_closed_interval(a, b)) = by(ind, z1)
        neg: real_negligible(s) = L.real_negligible_def
    return auto


@theorem(theory="realintegral")
def has_real_integral_negligible(f: Fn[real, real], s: Set[real], t: Set[real]):
    given(hs=real_negligible(s), h=all(implies(x in diff(t, s), f(x) == 0) for x in real))
    show(has_real_integral(f, 0, t))
    z: has_real_integral(lambda x: real(0), 0, t) = L.has_real_integral_0
    p: real_negligible(s) and all(implies(x in diff(t, s), f(x) == 0) for x in real) and has_real_integral(lambda x: real(0), 0, t) = auto
    return L.has_real_integral_spike_conj


@theorem(theory="realintegral")
def has_real_integral_spike(f: Fn[real, real], g: Fn[real, real], s: Set[real], t: Set[real], y: real):
    given(hs=real_negligible(s), h=all(implies(x in diff(t, s), g(x) == f(x)) for x in real), hf=has_real_integral(f, y, t))
    show(has_real_integral(g, y, t))
    p: real_negligible(s) and all(implies(x in diff(t, s), g(x) == f(x)) for x in real) and has_real_integral(f, y, t) = auto
    return L.has_real_integral_spike_conj


@theorem(theory="realintegral")
def has_real_measure_real_negligible_unions(f: Set[Set[real]], m: Fn[Set[real], real]):
    given(hf=finite(f), hm=all(implies(s in f, has_real_measure(s, m(s))) for s in real_sets), hn=all(all(implies(s in f, implies(t in f, implies(~(s == t), real_negligible(s & t)))) for t in real_sets) for s in real_sets))
    show(has_real_measure(Union(f), sum(f, m)))
    for s in real_sets:
        for t in real_sets:
            if s in f and t in f and ~(s == t):
                n: real_negligible(s & t) = auto
    p: finite(f) and all(implies(s in f, has_real_measure(s, m(s))) for s in real_sets) and all(all(implies(s in f and t in f and ~(s == t), real_negligible(s & t)) for t in real_sets) for s in real_sets) = auto
    return L.has_real_measure_real_negligible_unions_conj


@theorem(theory="realintegral")
def has_real_measure_real_negligible_unions_image(f: Fn[a, Set[real]], s: Set[a]):
    given(hf=finite(s), hm=all(implies(x in s, real_measurable(f(x))) for x in a), hn=all(all(implies(x in s, implies(y in s, implies(~(x == y), real_negligible(f(x) & f(y))))) for y in a) for x in a))
    show(has_real_measure(Union(image(f, s)), sum(s, lambda x: real_measure(f(x)))))
    for x in a:
        for y in a:
            if x in s and y in s and ~(x == y):
                n: real_negligible(f(x) & f(y)) = auto
    p: finite(s) and all(implies(x in s, real_measurable(f(x))) for x in a) and all(all(implies(x in s and y in s and ~(x == y), real_negligible(f(x) & f(y))) for y in a) for x in a) = auto
    return L.has_real_measure_real_negligible_unions_image_conj


@theorem(theory="realintegral")
def has_real_measure_real_negligible_unions_image_strong(f: Fn[a, Set[real]], s: Set[a]):
    given(hf=finite({x for x in a if x in s and ~(f(x) == set())}), hm=all(implies(x in s, real_measurable(f(x))) for x in a), hn=all(all(implies(x in s, implies(y in s, implies(~(x == y), real_negligible(f(x) & f(y))))) for y in a) for x in a))
    show(has_real_measure(Union(image(f, s)), sum(s, lambda x: real_measure(f(x)))))
    for x in a:
        for y in a:
            if x in s and y in s and ~(x == y):
                n: real_negligible(f(x) & f(y)) = auto
    p: finite({x for x in a if x in s and ~(f(x) == set())}) and all(implies(x in s, real_measurable(f(x))) for x in a) and all(all(implies(x in s and y in s and ~(x == y), real_negligible(f(x) & f(y))) for y in a) for x in a) = auto
    return L.has_real_measure_real_negligible_unions_image_strong_conj


# ``has_real_integral_const`` and the seven theorems that rest on it are stored after
# ``real_fundamental_theorem_of_calculus``: nothing before that gives the integral of a
# function that is not zero.


@theorem(theory="realintegral")
def has_real_integral_const(a: real, b: real, c: real):
    given(h=a <= b)
    show(has_real_integral(lambda x: c, c * (b - a), real_closed_interval(a, b)))
    for x in real_closed_interval(a, b):
        i: has_real_derivative(lambda y: y, 1, within(atreal(x), real_closed_interval(a, b))) = L.has_real_derivative_id
        d0: has_real_derivative(lambda y: c * y, c * 1, within(atreal(x), real_closed_interval(a, b))) = L.has_real_derivative_lmul_within(i)
        d: has_real_derivative(lambda y: c * y, c, within(atreal(x), real_closed_interval(a, b))) = by(L.real_mul_rid, d0)
    f: has_real_integral(lambda x: c, c * b - c * a, real_closed_interval(a, b)) = L.real_fundamental_theorem_of_calculus(h, d, f=lambda y: c * y)
    e: c * b - c * a == c * (b - a) = ring
    return by(e, f)



# Integration by parts and substitution with conditions on the open interval only. At the end
# points the functions need to be continuous, or the boundary terms have nothing to do with the
# integral.

NEW += [
    ("real_integration_by_parts_simple", {"name": "real_differentiable_has_derivative", "ty": "thm",
                                          "vars": {"f": "real ⇒ real", "x": "real"},
                                          "prop": "real_differentiable f (atreal x) ⟶ has_real_derivative f (real_derivative f x) (atreal x)"}),
    ("real_differentiable_has_derivative", {"name": "has_real_integral_value_eq", "ty": "thm",
                                            "vars": {"f": "real ⇒ real", "i": "real", "j": "real", "s": "real set"},
                                            "prop": "i = j ⟶ has_real_integral f i s ⟶ has_real_integral f j s"}),
    ("real_integral_substitution_simple", {"name": "nonneg_derivative_interior_mono", "ty": "thm",
                                           "vars": {"a": "real", "b": "real", "g": "real ⇒ real", "g1": "real ⇒ real", "u": "real", "v": "real"},
                                           "prop": "real_continuous_on g (real_closed_interval a b) ⟶ (∀x. x ∈ real_open_interval a b ⟶ has_real_derivative g (g1 x) (atreal x) ∧ 0 ≤ g1 x) ⟶ a ≤ u ⟶ u ≤ v ⟶ v ≤ b ⟶ g u ≤ g v"}),
    ("nonneg_derivative_interior_mono", {"name": "has_real_integral_substitution_interior", "ty": "thm",
                                         "vars": {"a": "real", "b": "real", "f": "real ⇒ real", "g": "real ⇒ real", "g1": "real ⇒ real"},
                                         "prop": "real_continuous_on f (real_closed_interval (g a) (g b)) ⟶ real_continuous_on g (real_closed_interval a b) ⟶ (∀x. x ∈ real_open_interval a b ⟶ has_real_derivative g (g1 x) (atreal x) ∧ 0 ≤ g1 x) ⟶ a ≤ b ⟶ has_real_integral (λx. f (g x) * g1 x) (real_integral (real_closed_interval (g a) (g b)) f) (real_closed_interval a b)"}),
    ("has_real_integral_substitution_interior", {"name": "has_real_integral_substitution_ends", "ty": "thm",
                                                 "vars": {"a": "real", "b": "real", "c": "real", "d": "real", "f": "real ⇒ real", "g": "real ⇒ real", "g1": "real ⇒ real"},
                                                 "prop": "real_continuous_on f (real_closed_interval c d) ⟶ real_continuous_on g (real_closed_interval a b) ⟶ (∀x. x ∈ real_open_interval a b ⟶ has_real_derivative g (g1 x) (atreal x) ∧ 0 ≤ g1 x) ⟶ a ≤ b ⟶ g a = c ⟶ g b = d ⟶ has_real_integral (λx. f (g x) * g1 x) (real_integral (real_closed_interval c d) f) (real_closed_interval a b)"}),
    ("has_real_integral_substitution_ends", {"name": "real_continuous_on_compose_maps", "ty": "thm",
                                                 "vars": {"f": "real ⇒ real", "h": "real ⇒ real", "s": "real set", "t": "real set"},
                                                 "prop": "real_continuous_on h t ⟶ real_continuous_on f s ⟶ (∀x. x ∈ t ⟶ h x ∈ s) ⟶ real_continuous_on (λx. f (h x)) t"}),
    ("real_negligible_finite", {"name": "Union_insert", "ty": "thm",
                               "vars": {"r": "'a set set", "x": "'a set"},
                               "prop": "⋃(insert x r) = x ∪ ⋃r"}),
    ("Union_insert", {"name": "real_measure_unions_step", "ty": "thm",
                             "vars": {"r": "real set set", "x": "real set"},
                             "prop": "finite r ⟶ ¬(x ∈ r) ⟶ real_measurable x ⟶ real_measurable (⋃r) ⟶ real_measure (⋃r) ≤ sum r (λs. real_measure s) ⟶ real_measurable (⋃(insert x r)) ∧ real_measure (⋃(insert x r)) ≤ sum (insert x r) (λs. real_measure s)"}),
    ("real_measure_unions_step", {"name": "real_measure_unions_ih", "ty": "thm",
                                  "vars": {"r": "real set set", "x": "real set"},
                                  "prop": "((∀s. s ∈ r ⟶ real_measurable s) ⟶ real_measurable (⋃r) ∧ real_measure (⋃r) ≤ sum r (λs. real_measure s)) ⟶ ¬(x ∈ r) ⟶ finite r ⟶ (∀s. s ∈ insert x r ⟶ real_measurable s) ⟶ real_measurable (⋃(insert x r)) ∧ real_measure (⋃(insert x r)) ≤ sum (insert x r) (λs. real_measure s)"}),
]


@theorem(theory="realintegral")
def real_differentiable_has_derivative(f: Fn[real, real], x: real):
    given(h=real_differentiable(f, atreal(x)))
    show(has_real_derivative(f, real_derivative(f)(x), atreal(x)))
    ex: any(has_real_derivative(f, f1, atreal(x)) for f1 in real) = by(L.real_differentiable_def, h)
    f1, d = choose(ex)
    e: real_derivative(f)(x) == f1 = L.has_real_derivative_derivative
    return by(e, d)


@theorem(theory="realintegral")
def has_real_integral_value_eq(f: Fn[real, real], i: real, j: real, s: Set[real]):
    given(e=i == j, h=has_real_integral(f, i, s))
    show(has_real_integral(f, j, s))
    return by(e, h)


@theorem(theory="realintegral")
def real_integration_by_parts_simple_evalat(a: real, b: real, u: Fn[real, real], v: Fn[real, real]):
    given(hab=a <= b, hc=real_continuous_on(lambda x: u(x) * v(x), real_closed_interval(a, b)),
          hd=all(implies(x in real_open_interval(a, b), real_differentiable(u, atreal(x)) and real_differentiable(v, atreal(x))) for x in real),
          hi=real_integrable_on(lambda x: u(x) * real_derivative(v)(x), real_closed_interval(a, b)))
    show(real_integral(real_closed_interval(a, b), lambda x: u(x) * real_derivative(v)(x)) == evalat(lambda x: u(x) * v(x), a, b) - real_integral(real_closed_interval(a, b), lambda x: real_derivative(u)(x) * v(x)))
    c0: countable(Set[real]()) = L.countable_empty
    for x in real:
        if x in real_open_interval(a, b) - Set[real]():
            xo: x in real_open_interval(a, b) and ~(x in Set[real]()) = L.member_diff
            x1: x in real_open_interval(a, b) = L.conjD1(xo)
            dd: real_differentiable(u, atreal(x)) and real_differentiable(v, atreal(x)) = hd
            du: real_differentiable(u, atreal(x)) = L.conjD1(dd)
            dv: real_differentiable(v, atreal(x)) = L.conjD2(dd)
            d1: has_real_derivative(u, real_derivative(u)(x), atreal(x)) = L.real_differentiable_has_derivative(du)
            d2: has_real_derivative(v, real_derivative(v)(x), atreal(x)) = L.real_differentiable_has_derivative(dv)
            ds = L.conjI(d1, d2)
    i0: has_real_integral(lambda x: u(x) * real_derivative(v)(x), real_integral(real_closed_interval(a, b), lambda x: u(x) * real_derivative(v)(x)), real_closed_interval(a, b)) = L.real_integrable_integral(hi)
    e: real_integral(real_closed_interval(a, b), lambda x: u(x) * real_derivative(v)(x)) == u(b) * v(b) - u(a) * v(a) - (u(b) * v(b) - u(a) * v(a) - real_integral(real_closed_interval(a, b), lambda x: u(x) * real_derivative(v)(x))) = linarith
    i1: has_real_integral(lambda x: u(x) * real_derivative(v)(x), u(b) * v(b) - u(a) * v(a) - (u(b) * v(b) - u(a) * v(a) - real_integral(real_closed_interval(a, b), lambda x: u(x) * real_derivative(v)(x))), real_closed_interval(a, b)) = L.has_real_integral_value_eq(e, i0)
    p: has_real_integral(lambda x: real_derivative(u)(x) * v(x), u(b) * v(b) - u(a) * v(a) - real_integral(real_closed_interval(a, b), lambda x: u(x) * real_derivative(v)(x)), real_closed_interval(a, b)) = L.real_integration_by_parts(hab, c0, hc, ds, i1)
    q: real_integral(real_closed_interval(a, b), lambda x: real_derivative(u)(x) * v(x)) == u(b) * v(b) - u(a) * v(a) - real_integral(real_closed_interval(a, b), lambda x: u(x) * real_derivative(v)(x)) = L.real_integral_unique(p)
    ev: evalat(lambda x: u(x) * v(x), a, b) == u(b) * v(b) - u(a) * v(a) = L.evalat_def
    return by(linarith, q, ev)


@theorem(theory="realintegral")
def nonneg_derivative_interior_mono(a: real, b: real, g: Fn[real, real], g1: Fn[real, real], u: real, v: real):
    given(hg=real_continuous_on(g, real_closed_interval(a, b)),
          hd=all(implies(x in real_open_interval(a, b), has_real_derivative(g, g1(x), atreal(x)) and 0 <= g1(x)) for x in real),
          au=a <= u, uv=u <= v, vb=v <= b)
    show(g(u) <= g(v))
    if u == v:
        r: g(u) <= g(v) = auto
    else:
        lt: u < v = arith
        for x in real_closed_interval(u, v):
            c: u <= x and x <= v = L.in_real_closed_interval
            c1: a <= x and x <= b = by(arith, c, au, vb)
            i: x in real_closed_interval(a, b) = L.in_real_closed_interval
        sub: real_closed_interval(u, v) <= real_closed_interval(a, b) = L.subsetI
        gc: real_continuous_on(g, real_closed_interval(u, v)) = L.real_continuous_on_subset
        for x in real:
            if x in real_open_interval(u, v):
                c: u < x and x < v = L.in_real_open_interval
                c1: a < x and x < b = by(arith, c, au, vb)
                i: x in real_open_interval(a, b) = L.in_real_open_interval
                k: has_real_derivative(g, g1(x), atreal(x)) and 0 <= g1(x) = hd
                k1 = L.conjD1(k)
        ex: any(x in real_open_interval(u, v) and g(v) - g(u) == g1(x) * (v - u) for x in real) = L.real_mvt(lt, gc, k1)
        x = choose(ex)
        xo: x in real_open_interval(u, v) = auto
        e: g(v) - g(u) == g1(x) * (v - u) = auto
        c: u < x and x < v = L.in_real_open_interval
        c1: a < x and x < b = by(arith, c, au, vb)
        i: x in real_open_interval(a, b) = L.in_real_open_interval
        k: has_real_derivative(g, g1(x), atreal(x)) and 0 <= g1(x) = hd
        p: 0 <= g1(x) = L.conjD2(k)
        q: 0 <= v - u = by(linarith, uv)
        m: 0 <= g1(x) * (v - u) = L.real_le_mul(p, q)
        r: g(u) <= g(v) = by(linarith, e, m)
    return auto


@theorem(theory="realintegral")
def has_real_integral_substitution_interior(a: real, b: real, f: Fn[real, real], g: Fn[real, real], g1: Fn[real, real]):
    given(hf=real_continuous_on(f, real_closed_interval(g(a), g(b))), hg=real_continuous_on(g, real_closed_interval(a, b)),
          hd=all(implies(x in real_open_interval(a, b), has_real_derivative(g, g1(x), atreal(x)) and 0 <= g1(x)) for x in real),
          hab=a <= b)
    show(has_real_integral(lambda x: f(g(x)) * g1(x), real_integral(real_closed_interval(g(a), g(b)), f), real_closed_interval(a, b)))
    ca: countable({a}) = L.countable_sing
    cb: countable({b}) = L.countable_sing
    ck: countable({a} | {b}) = L.countable_union_imp(ca, cb)
    fi: real_integrable_on(f, real_closed_interval(g(a), g(b))) = L.real_integrable_continuous
    fc: all(implies(y in real_closed_interval(g(a), g(b)), real_continuous(f, within(atreal(y), real_closed_interval(g(a), g(b))))) for y in real) = by(L.real_continuous_on_eq_continuous_within, hf)
    aa: a <= a = linarith
    bb: b <= b = linarith
    gab: g(a) <= g(b) = L.nonneg_derivative_interior_mono(hg, hd, aa, hab, bb)
    for x in real:
        if x in real_closed_interval(a, b):
            c: a <= x and x <= b = L.in_real_closed_interval
            c1 = L.conjD1(c)
            c2 = L.conjD2(c)
            l1: g(a) <= g(x) = L.nonneg_derivative_interior_mono(hg, hd, aa, c1, c2)
            l2: g(x) <= g(b) = L.nonneg_derivative_interior_mono(hg, hd, c1, c2, bb)
            l3 = L.conjI(l1, l2)
            gx: g(x) in real_closed_interval(g(a), g(b)) = L.in_real_closed_interval
    for y in real:
        if y in image(g, real_closed_interval(a, b)):
            ex: any(y == g(x) and x in real_closed_interval(a, b) for x in real) = L.in_image
            x = choose(ex)
            xi: x in real_closed_interval(a, b) = auto
            ye: y == g(x) = auto
            gi: g(x) in real_closed_interval(g(a), g(b)) = gx
            yi: y in real_closed_interval(g(a), g(b)) = by(ye, gi)
    im: image(g, real_closed_interval(a, b)) <= real_closed_interval(g(a), g(b)) = L.subsetI
    for x in real:
        if x in real_closed_interval(a, b) - ({a} | {b}):
            w: x in real_closed_interval(a, b) and ~(x in {a} | {b}) = L.member_diff
            w1: x in real_closed_interval(a, b) = L.conjD1(w)
            w2: ~(x in {a} | {b}) = L.conjD2(w)
            mu: (x in {a} | {b}) == (x in {a} or x in {b}) = L.member_union_iff
            ma: (x in {a}) == (x == a or false) = by((L.member_insert, L.member_empty_simp))
            mb: (x in {b}) == (x == b or false) = by((L.member_insert, L.member_empty_simp))
            na: ~(x == a) = taut
            nb: ~(x == b) = taut
            c: a <= x and x <= b = L.in_real_closed_interval
            o: a < x and x < b = by(arith, c, na, nb)
            xo: x in real_open_interval(a, b) = L.in_real_open_interval
            k: has_real_derivative(g, g1(x), atreal(x)) and 0 <= g1(x) = hd
            k1 = L.conjD1(k)
            k2: has_real_derivative(g, g1(x), within(atreal(x), real_closed_interval(a, b))) = L.has_real_derivative_atreal_within(k1)
            gi: g(x) in real_closed_interval(g(a), g(b)) = gx
            fx: real_continuous(f, within(atreal(g(x)), real_closed_interval(g(a), g(b)))) = fc
            both = L.conjI(k2, fx)
    return L.has_real_integral_substitution_strong(ck, fi, hg, im, both, hab, gab, gab)


@theorem(theory="realintegral")
def has_real_integral_substitution_ends(a: real, b: real, c: real, d: real, f: Fn[real, real], g: Fn[real, real], g1: Fn[real, real]):
    given(hf=real_continuous_on(f, real_closed_interval(c, d)), hg=real_continuous_on(g, real_closed_interval(a, b)),
          hd=all(implies(x in real_open_interval(a, b), has_real_derivative(g, g1(x), atreal(x)) and 0 <= g1(x)) for x in real),
          hab=a <= b, ec=g(a) == c, ed=g(b) == d)
    show(has_real_integral(lambda x: f(g(x)) * g1(x), real_integral(real_closed_interval(c, d), f), real_closed_interval(a, b)))
    I: real_closed_interval(g(a), g(b)) == real_closed_interval(c, g(b)) == real_closed_interval(c, d) = by(ec, ed)
    hf1: real_continuous_on(f, real_closed_interval(g(a), g(b))) = by(I, hf)
    i: has_real_integral(lambda x: f(g(x)) * g1(x), real_integral(real_closed_interval(g(a), g(b)), f), real_closed_interval(a, b)) = L.has_real_integral_substitution_interior(hf1, hg, hd, hab)
    j: real_integral(real_closed_interval(g(a), g(b)), f) == real_integral(real_closed_interval(c, d), f) == real_integral(real_closed_interval(c, d), f) = by(I, L.eq_refl)
    return L.has_real_integral_value_eq(j, i)


@theorem(theory="realintegral")
def real_continuous_on_compose_maps(f: Fn[real, real], h: Fn[real, real], s: Set[real], t: Set[real]):
    given(hh=real_continuous_on(h, t), hf=real_continuous_on(f, s), m=all(implies(x in t, h(x) in s) for x in real))
    show(real_continuous_on(lambda x: f(h(x)), t))
    for y in real:
        if y in image(h, t):
            ex: any(y == h(x) and x in t for x in real) = L.in_image
            x = choose(ex)
            xt: x in t = auto
            ye: y == h(x) = auto
            hs: h(x) in s = m
            ys: y in s = by(ye, hs)
    sub: image(h, t) <= s = L.subsetI
    c: real_continuous_on(f, image(h, t)) = L.real_continuous_on_subset
    return L.real_continuous_on_compose(hh, c)


@theorem(theory="realintegral")
def real_integral_substitution_simple_incr(a: real, b: real, f: Fn[real, real], g: Fn[real, real]):
    given(hf=real_continuous_on(f, real_closed_interval(g(a), g(b))), hg=real_continuous_on(g, real_closed_interval(a, b)),
          hd=all(implies(x in real_open_interval(a, b), real_differentiable(g, atreal(x)) and greater_eq(real_derivative(g)(x), 0)) for x in real),
          hab=a <= b)
    show(real_integral(real_closed_interval(a, b), lambda x: f(g(x)) * real_derivative(g)(x)) == real_integral(real_closed_interval(g(a), g(b)), f))
    for x in real:
        if x in real_open_interval(a, b):
            k: real_differentiable(g, atreal(x)) and greater_eq(real_derivative(g)(x), 0) = hd
            k1: real_differentiable(g, atreal(x)) = L.conjD1(k)
            k2: greater_eq(real_derivative(g)(x), 0) = L.conjD2(k)
            k3: 0 <= real_derivative(g)(x) = by(linarith, k2)
            d: has_real_derivative(g, real_derivative(g)(x), atreal(x)) = L.real_differentiable_has_derivative(k1)
            both = L.conjI(d, k3)
    i: has_real_integral(lambda x: f(g(x)) * real_derivative(g)(x), real_integral(real_closed_interval(g(a), g(b)), f), real_closed_interval(a, b)) = L.has_real_integral_substitution_interior(hf, hg, both, hab)
    return L.real_integral_unique


@theorem(theory="realintegral")
def real_integral_substitution_simple_decr(a: real, b: real, f: Fn[real, real], g: Fn[real, real]):
    given(hf=real_continuous_on(f, real_closed_interval(g(b), g(a))), hg=real_continuous_on(g, real_closed_interval(a, b)),
          hd=all(implies(x in real_open_interval(a, b), real_differentiable(g, atreal(x)) and real_derivative(g)(x) <= 0) for x in real),
          hab=a <= b)
    show(real_integral(real_closed_interval(a, b), lambda x: f(g(x)) * real_derivative(g)(x)) == real_integral(real_closed_interval(g(b), g(a)), lambda x: -f(x)))
    for x in real:
        if x in real_closed_interval(-g(a), -g(b)):
            k: -g(a) <= x and x <= -g(b) = L.in_real_closed_interval
            k1: g(b) <= -x and -x <= g(a) = by(arith, k)
            m: -x in real_closed_interval(g(b), g(a)) = L.in_real_closed_interval
    ne: real_continuous_on(uminus, real_closed_interval(-g(a), -g(b))) = L.real_continuous_on_uminus
    hf1: real_continuous_on(lambda x: f(-x), real_closed_interval(-g(a), -g(b))) = L.real_continuous_on_compose_maps(ne, hf, m)
    hg1: real_continuous_on(lambda x: -g(x), real_closed_interval(a, b)) = L.real_continuous_on_neg(hg)
    for x in real:
        if x in real_open_interval(a, b):
            k: real_differentiable(g, atreal(x)) and real_derivative(g)(x) <= 0 = hd
            k1: real_differentiable(g, atreal(x)) = L.conjD1(k)
            k2: real_derivative(g)(x) <= 0 = L.conjD2(k)
            k3: 0 <= -real_derivative(g)(x) = by(linarith, k2)
            d: has_real_derivative(g, real_derivative(g)(x), atreal(x)) = L.real_differentiable_has_derivative(k1)
            d1: has_real_derivative(lambda x: -g(x), -real_derivative(g)(x), atreal(x)) = L.has_real_derivative_neg(d)
            both = L.conjI(d1, k3)
    ea: -g(a) == -g(a) = L.eq_refl
    eb: -g(b) == -g(b) = L.eq_refl
    i: has_real_integral(lambda x: f(--g(x)) * -real_derivative(g)(x), real_integral(real_closed_interval(-g(a), -g(b)), lambda x: f(-x)), real_closed_interval(a, b)) = L.has_real_integral_substitution_ends(hf1, hg1, both, hab, ea, eb)
    r: real_integral(real_closed_interval(-g(a), -g(b)), lambda x: f(-x)) == real_integral(real_closed_interval(g(b), g(a)), f) = L.real_integral_reflect
    i1: has_real_integral(lambda x: f(--g(x)) * -real_derivative(g)(x), real_integral(real_closed_interval(g(b), g(a)), f), real_closed_interval(a, b)) = L.has_real_integral_value_eq(r, i)
    i2: has_real_integral(lambda x: -(f(--g(x)) * -real_derivative(g)(x)), -real_integral(real_closed_interval(g(b), g(a)), f), real_closed_interval(a, b)) = L.has_real_integral_neg(i1)
    for p in real:
        for q in real:
            m1: -(p * -q) == p * q = linarith
    for x in real:
        if x in real_closed_interval(a, b):
            n: --g(x) == g(x) = linarith
            e: -(f(--g(x)) * -real_derivative(g)(x)) == -(f(g(x)) * -real_derivative(g)(x)) == f(g(x)) * real_derivative(g)(x) = by(n, m1)
    i3: has_real_integral(lambda x: f(g(x)) * real_derivative(g)(x), -real_integral(real_closed_interval(g(b), g(a)), f), real_closed_interval(a, b)) = L.has_real_integral_eq(e, i2)
    fi: real_integrable_on(f, real_closed_interval(g(b), g(a))) = L.real_integrable_continuous
    j: real_integral(real_closed_interval(g(b), g(a)), lambda x: -f(x)) == -real_integral(real_closed_interval(g(b), g(a)), f) = L.real_integral_neg
    v: real_integral(real_closed_interval(a, b), lambda x: f(g(x)) * real_derivative(g)(x)) == -real_integral(real_closed_interval(g(b), g(a)), f) = L.real_integral_unique
    return by(linarith, v, j)


from typing import TypeVar  # noqa: E402

from holpy.kernel.type import TFun, TVar  # noqa: E402
from holpy.pyproof import induct  # noqa: E402

a = TypeVar("a")


@register_domain("elements")
def _elements(_compiler, _node):
    """``x in elements``: ``x`` ranges over the type ``'a``."""
    return Domain(TVar("a"))


@register_domain("element_sets")
def _element_sets(_compiler, _node):
    """``A in element_sets``: ``A`` ranges over the type ``'a set``."""
    return Domain(setT(TVar("a")))


@theorem(theory="realintegral")
def Union_insert(r: Set[Set[a]], x: Set[a]):
    show(Union(insert(x, r)) == x | Union(r))
    for y in elements:
        if y in Union(insert(x, r)):
            ex: any((y in A) & (A in insert(x, r)) for A in element_sets) = L.member_Union
            A = choose(ex)
            yA: y in A = auto
            Ai: A in insert(x, r) = auto
            o: A == x or A in r = L.member_insert
            if A == x:
                yx: y in x = auto
                g: y in x or y in Union(r) = auto
            else:
                Ar: A in r = auto
                both: (y in A) & (A in r) = auto
                w: any((y in A) & (A in r) for A in element_sets) = by(witness=A)
                yu: y in Union(r) = L.member_Union
                g: y in x or y in Union(r) = auto
            fwd: y in x | Union(r) = L.member_union_iff
        if y in x | Union(r):
            o: y in x or y in Union(r) = L.member_union_iff
            if y in x:
                rf: x == x or x in r = auto
                xi: x in insert(x, r) = L.member_insert
                both: (y in x) & (x in insert(x, r)) = auto
                w: any((y in A) & (A in insert(x, r)) for A in element_sets) = by(witness=x)
            else:
                yu: y in Union(r) = auto
                ex: any((y in A) & (A in r) for A in element_sets) = L.member_Union
                A = choose(ex)
                yA: y in A = auto
                Ar: A in r = auto
                o2: A == x or A in r = auto
                Ai: A in insert(x, r) = L.member_insert
                both: (y in A) & (A in insert(x, r)) = auto
                w: any((y in A) & (A in insert(x, r)) for A in element_sets) = by(witness=A)
            w2: any((y in A) & (A in insert(x, r)) for A in element_sets) = auto
            bwd: y in Union(insert(x, r)) = L.member_Union
        eqv: (y in Union(insert(x, r))) == (y in x | Union(r)) = auto
    return L.member_ext


@theorem(theory="realintegral")
def real_measure_unions_step(r: Set[Set[real]], x: Set[real]):
    given(fr=finite(r), nx=~(x in r), mx=real_measurable(x), mr=real_measurable(Union(r)), le=real_measure(Union(r)) <= sum(r, lambda s: real_measure(s)))
    show(real_measurable(Union(insert(x, r))) and real_measure(Union(insert(x, r))) <= sum(insert(x, r), lambda s: real_measure(s)))
    u: Union(insert(x, r)) == x | Union(r) = L.Union_insert
    m0: real_measurable(x | Union(r)) = L.real_measurable_union(mx, mr)
    m: real_measurable(Union(insert(x, r))) = by(u, m0)
    a0: real_measure(x | Union(r)) <= real_measure(x) + real_measure(Union(r)) = L.real_measure_union_le(mx, mr)
    s: sum(insert(x, r), lambda s: real_measure(s)) == IF(x in r, sum(r, lambda s: real_measure(s)), real_measure(x) + sum(r, lambda s: real_measure(s))) == real_measure(x) + sum(r, lambda s: real_measure(s)) = by(L.sum_insert, L.if_not_P1)
    b: real_measure(x | Union(r)) <= sum(insert(x, r), lambda s: real_measure(s)) = by(linarith, a0, s, le)
    c: real_measure(Union(insert(x, r))) <= sum(insert(x, r), lambda s: real_measure(s)) = by(u, b)
    return L.conjI(m, c)


@theorem(theory="realintegral")
def real_measure_unions_ih(r: Set[Set[real]], x: Set[real]):
    given(ih=implies(all(implies(s in r, real_measurable(s)) for s in real_sets), real_measurable(Union(r)) and real_measure(Union(r)) <= sum(r, lambda s: real_measure(s))),
          nx=~(x in r), fr=finite(r), hm=all(implies(s in insert(x, r), real_measurable(s)) for s in real_sets))
    show(real_measurable(Union(insert(x, r))) and real_measure(Union(insert(x, r))) <= sum(insert(x, r), lambda s: real_measure(s)))
    xi: x in insert(x, r) = by(auto, L.member_insert)
    mx: real_measurable(x) = hm
    for t in real_sets:
        if t in r:
            ti: t in insert(x, r) = by(auto, L.member_insert)
            mt: real_measurable(t) = hm
    k: real_measurable(Union(r)) and real_measure(Union(r)) <= sum(r, lambda s: real_measure(s)) = ih
    k1 = L.conjD1(k)
    k2 = L.conjD2(k)
    return L.real_measure_unions_step


@theorem(theory="realintegral")
def real_measure_unions_le(f: Set[Set[real]]):
    given(hf=finite(f), hm=all(implies(s in f, real_measurable(s)) for s in real_sets))
    show(real_measure(Union(f)) <= sum(f, lambda s: real_measure(s)))
    e0: real_measurable(Union(Set[Set[real]]())) = by(L.Union_empty, L.real_measurable_empty)
    e1: real_measure(Union(Set[Set[real]]())) == real_measure(Set[real]()) == 0 = by(L.Union_empty, L.real_measure_empty)
    e2: sum(Set[Set[real]](), lambda s: real_measure(s)) == 0 = L.sum_empty
    e3: real_measure(Union(Set[Set[real]]())) <= sum(Set[Set[real]](), lambda s: real_measure(s)) = by(linarith, e1, e2)
    empty: implies(all(implies(s in Set[Set[real]](), real_measurable(s)) for s in real_sets), real_measurable(Union(Set[Set[real]]())) and real_measure(Union(Set[Set[real]]())) <= sum(Set[Set[real]](), lambda s: real_measure(s))) = auto
    for x in real_sets:
        for r in type(f):
            if implies(all(implies(s in r, real_measurable(s)) for s in real_sets), real_measurable(Union(r)) and real_measure(Union(r)) <= sum(r, lambda s: real_measure(s))):
                if ~(x in r):
                    if finite(r):
                        if all(implies(s in insert(x, r), real_measurable(s)) for s in real_sets):
                            st: real_measurable(Union(insert(x, r))) and real_measure(Union(insert(x, r))) <= sum(insert(x, r), lambda s: real_measure(s)) = L.real_measure_unions_ih
    k: implies(all(implies(s in f, real_measurable(s)) for s in real_sets), real_measurable(Union(f)) and real_measure(Union(f)) <= sum(f, lambda s: real_measure(s))) = induct(L.finite_induct_strong, f)
    r: real_measurable(Union(f)) and real_measure(Union(f)) <= sum(f, lambda s: real_measure(s)) = auto
    return L.conjD2(r)


@theorem(theory="realintegral")
def real_measure_unions_le_image(f: Set[a], s: Fn[a, Set[real]]):
    given(hf=finite(f), hm=all(implies(a1 in f, real_measurable(s(a1))) for a1 in elements))
    show(real_measure(Union(image(s, f))) <= sum(f, lambda a: real_measure(s(a))))
    fi: finite(image(s, f)) = L.finite_image
    for t in real_sets:
        if t in image(s, f):
            ex: any(t == s(x) and x in f for x in elements) = L.in_image
            x = choose(ex)
            xf: x in f = auto
            e: t == s(x) = auto
            m: real_measurable(s(x)) = hm
            mt: real_measurable(t) = by(e, m)
    u: real_measure(Union(image(s, f))) <= sum(image(s, f), lambda t: real_measure(t)) = L.real_measure_unions_le
    for x in elements:
        if x in f:
            m: real_measurable(s(x)) = hm
            nn: 0 <= real_measure(s(x)) = L.real_measure_pos_le
    for x in elements:
        if x in f:
            w: comp_fun(real_measure, s)(x) == real_measure(s(x)) = L.comp_fun_eval
    v0: sum(image(s, f), real_measure) <= sum(f, comp_fun(real_measure, s)) = L.sum_image_le(hf, nn)
    v1: sum(f, comp_fun(real_measure, s)) == sum(f, lambda x: real_measure(s(x))) = L.sum_eq
    for t in real_sets:
        rf: real_measure(t) == real_measure(t) = L.eq_refl
    v2: sum(image(s, f), lambda t: real_measure(t)) == sum(image(s, f), real_measure) = L.sum_eq
    return by(linarith, u, v2, v0, v1)


@register_domain("real_functions")
def _real_functions(_compiler, _node):
    """``g in real_functions``: ``g`` ranges over the functions from reals to reals."""
    return Domain(TFun(RealType, RealType))


# The decreasing forms of monotone convergence follow from the increasing ones for ``-f``.

NEW += [
    ("real_monotone_convergence_increasing", {"name": "real_bounded_integrals_neg", "ty": "thm",
                                              "vars": {"f": "nat ⇒ real ⇒ real", "s": "real set"},
                                              "prop": "(∀k. real_integrable_on (f k) s) ⟶ real_bounded ({y. ∃k. y = real_integral s (f k)}) ⟶ real_bounded ({y. ∃k. y = real_integral s (λx. -(f k x))})"}),
    ("real_bounded_integrals_neg", {"name": "real_integrable_neg_rev", "ty": "thm",
                                    "vars": {"g": "real ⇒ real", "s": "real set"},
                                    "prop": "real_integrable_on (λx. -(g x)) s ⟶ real_integrable_on g s"}),
    ("real_integrable_neg_rev", {"name": "reallim_integrals_neg", "ty": "thm",
                                 "vars": {"f": "nat ⇒ real ⇒ real", "g": "real ⇒ real", "s": "real set"},
                                 "prop": "(∀k. real_integrable_on (f k) s) ⟶ real_integrable_on g s ⟶ tendsto_real (λk. real_integral s (λx. -(f k x))) (real_integral s (λx. -(g x))) sequentially ⟶ tendsto_real (λk. real_integral s (f k)) (real_integral s g) sequentially"}),
    ("reallim_integrals_neg", {"name": "reallim_neg_swap", "ty": "thm",
                               "vars": {"l": "real", "u": "nat ⇒ real"},
                               "prop": "tendsto_real (λk. -(u k)) l sequentially ⟶ tendsto_real u (-l) sequentially"}),
    ("reallim_integrals_neg", {"name": "reallim_integrals_neg_swap", "ty": "thm",
                               "vars": {"f": "nat ⇒ real ⇒ real", "g": "real ⇒ real", "s": "real set"},
                               "prop": "(∀k. real_integrable_on (f k) s) ⟶ real_integrable_on g s ⟶ tendsto_real (λk. real_integral s (λx. -(f k x))) (real_integral s g) sequentially ⟶ tendsto_real (λk. real_integral s (f k)) (real_integral s (λx. -(g x))) sequentially"}),
    ("reallim_neg_swap", {"name": "exists_limit_from_neg", "ty": "thm",
                          "vars": {"f": "nat ⇒ real ⇒ real", "g": "real ⇒ real", "s": "real set"},
                          "prop": "(∃k. real_negligible k ∧ (∀x. x ∈ diff s k ⟶ tendsto_real (λk1. f k1 x) (-(g x)) sequentially)) ⟶ (∃g. ∃k. real_negligible k ∧ (∀x. x ∈ diff s k ⟶ tendsto_real (λk1. f k1 x) (g x) sequentially))"}),
    ("exists_limit_from_neg", {"name": "exists_limit_integral_from_neg", "ty": "thm",
                               "vars": {"f": "nat ⇒ real ⇒ real", "g": "real ⇒ real", "s": "real set"},
                               "prop": "(∃k. real_negligible k ∧ (∀x. x ∈ diff s k ⟶ tendsto_real (λk1. f k1 x) (-(g x)) sequentially) ∧ real_integrable_on (λx. -(g x)) s ∧ tendsto_real (λk1. real_integral s (f k1)) (real_integral s (λx. -(g x))) sequentially) ⟶ (∃g. ∃k. real_negligible k ∧ (∀x. x ∈ diff s k ⟶ tendsto_real (λk1. f k1 x) (g x) sequentially) ∧ real_integrable_on g s ∧ tendsto_real (λk1. real_integral s (f k1)) (real_integral s g) sequentially)"}),
]


@theorem(theory="realintegral")
def real_bounded_integrals_neg(f: Fn[nat, real, real], s: Set[real]):
    given(hi=all(real_integrable_on(f(k), s) for k in nat), hb=real_bounded({y for y in real if any(y == real_integral(s, f(k)) for k in nat)}))
    show(real_bounded({y for y in real if any(y == real_integral(s, lambda x: -f(k, x)) for k in nat)}))
    ex: any(all(abs(real_integral(s, f(k))) <= B for k in nat) for B in real) = L.real_bounded_range
    B, h = choose(ex)
    for k in nat:
        i: real_integrable_on(f(k), s) = hi
        n: real_integral(s, lambda x: -f(k, x)) == -real_integral(s, f(k)) = L.real_integral_neg
        b: abs(real_integral(s, f(k))) <= B = h
        c: abs(real_integral(s, lambda x: -f(k, x))) <= B = by(arith, n, b)
    e2: any(all(abs(real_integral(s, lambda x: -f(k, x))) <= B for k in nat) for B in real) = by(witness=B)
    return L.real_bounded_range


@theorem(theory="realintegral")
def real_integrable_neg_rev(g: Fn[real, real], s: Set[real]):
    given(h=real_integrable_on(lambda x: -g(x), s))
    show(real_integrable_on(g, s))
    n: real_integrable_on(lambda x: --g(x), s) = L.real_integrable_neg(h)
    for x in real:
        if x in s:
            e: --g(x) == g(x) = linarith
    return L.real_integrable_eq(e, n)


@theorem(theory="realintegral")
def reallim_neg_swap(l: real, u: Fn[nat, real]):
    given(h=tendsto_real(lambda k: -u(k), l, sequentially))
    show(tendsto_real(u, -l, sequentially))
    e: --l == l = linarith
    h1: tendsto_real(lambda k: -u(k), --l, sequentially) = by(e, h)
    return L.reallim_neg_eq


@theorem(theory="realintegral")
def reallim_integrals_neg(f: Fn[nat, real, real], g: Fn[real, real], s: Set[real]):
    given(hi=all(real_integrable_on(f(k), s) for k in nat), hg=real_integrable_on(g, s),
          h=tendsto_real(lambda k: real_integral(s, lambda x: -f(k, x)), real_integral(s, lambda x: -g(x)), sequentially))
    show(tendsto_real(lambda k: real_integral(s, f(k)), real_integral(s, g), sequentially))
    for k in nat:
        i: real_integrable_on(f(k), s) = hi
        n: real_integral(s, lambda x: -f(k, x)) == -real_integral(s, f(k)) = L.real_integral_neg
    ng: real_integral(s, lambda x: -g(x)) == -real_integral(s, g) = L.real_integral_neg
    ev: eventually(lambda k: real_integral(s, lambda x: -f(k, x)) == -real_integral(s, f(k)), sequentially) = L.always_eventually
    t: tendsto_real(lambda k: -real_integral(s, f(k)), real_integral(s, lambda x: -g(x)), sequentially) = L.reallim_transform_eventually(ev, h)
    t1: tendsto_real(lambda k: -real_integral(s, f(k)), -real_integral(s, g), sequentially) = by(ng, t)
    return L.reallim_neg_eq


@theorem(theory="realintegral")
def real_monotone_convergence_decreasing(f: Fn[nat, real, real], g: Fn[real, real], s: Set[real]):
    given(hi=all(real_integrable_on(f(k), s) for k in nat), hd=all(all(implies(x in s, f(Suc(k), x) <= f(k, x)) for x in real) for k in nat),
          ht=all(implies(x in s, tendsto_real(lambda k: f(k, x), g(x), sequentially)) for x in real),
          hb=real_bounded({y for y in real if any(y == real_integral(s, f(k)) for k in nat)}))
    show(real_integrable_on(g, s) and tendsto_real(lambda k: real_integral(s, f(k)), real_integral(s, g), sequentially))
    for k in nat:
        i0: real_integrable_on(f(k), s) = hi
        i1: real_integrable_on(lambda x: -f(k, x), s) = L.real_integrable_neg
        ni: real_integral(s, lambda x: -f(k, x)) == -real_integral(s, f(k)) = L.real_integral_neg
    for k in nat:
        for x in real:
            if x in s:
                d0: f(Suc(k), x) <= f(k, x) = hd
                d1: -f(k, x) <= -f(Suc(k), x) = by(linarith, d0)
    for x in real:
        if x in s:
            t0: tendsto_real(lambda k: f(k, x), g(x), sequentially) = ht
            t1: tendsto_real(lambda k: -f(k, x), -g(x), sequentially) = L.reallim_neg_eq
    b1 = L.real_bounded_integrals_neg(hi, hb)
    r: real_integrable_on(lambda x: -g(x), s) and tendsto_real(lambda k: real_integral(s, lambda x: -f(k, x)), real_integral(s, lambda x: -g(x)), sequentially) = L.real_monotone_convergence_increasing(i1, d1, t1, b1)
    r1: real_integrable_on(lambda x: -g(x), s) = L.conjD1(r)
    r2: tendsto_real(lambda k: real_integral(s, lambda x: -f(k, x)), real_integral(s, lambda x: -g(x)), sequentially) = L.conjD2(r)
    gi: real_integrable_on(g, s) = L.real_integrable_neg_rev(r1)
    lim = L.reallim_integrals_neg(hi, gi, r2)
    return L.conjI(gi, lim)


@theorem(theory="realintegral")
def reallim_integrals_neg_swap(f: Fn[nat, real, real], g: Fn[real, real], s: Set[real]):
    given(hi=all(real_integrable_on(f(k), s) for k in nat), gi=real_integrable_on(g, s),
          gl=tendsto_real(lambda k1: real_integral(s, lambda x: -f(k1, x)), real_integral(s, g), sequentially))
    show(tendsto_real(lambda k1: real_integral(s, f(k1)), real_integral(s, lambda x: -g(x)), sequentially))
    gn: real_integrable_on(lambda x: -g(x), s) = L.real_integrable_neg(gi)
    for x in real:
        if x in s:
            e: g(x) == --g(x) = linarith
    ge: real_integral(s, g) == real_integral(s, lambda x: --g(x)) = L.real_integral_eq
    gm: tendsto_real(lambda k1: real_integral(s, lambda x: -f(k1, x)), real_integral(s, lambda x: --g(x)), sequentially) = by(ge, gl)
    return L.reallim_integrals_neg(hi, gn, gm)


# These hold the witness ``-g``: with a chosen ``g`` its stored type could not be inferred.
@theorem(theory="realintegral")
def exists_limit_from_neg(f: Fn[nat, real, real], g: Fn[real, real], s: Set[real]):
    given(w=any(real_negligible(k) and all(implies(x in s - k, tendsto_real(lambda k1: f(k1, x), -g(x), sequentially)) for x in real) for k in real_sets))
    show(any(any(real_negligible(k) and all(implies(x in s - k, tendsto_real(lambda k1: f(k1, x), g(x), sequentially)) for x in real) for k in real_sets) for g in real_functions))
    return by(witness=lambda x: -g(x))


@theorem(theory="realintegral")
def exists_limit_integral_from_neg(f: Fn[nat, real, real], g: Fn[real, real], s: Set[real]):
    given(w=any(real_negligible(k) and (all(implies(x in s - k, tendsto_real(lambda k1: f(k1, x), -g(x), sequentially)) for x in real) and (real_integrable_on(lambda x: -g(x), s) and tendsto_real(lambda k1: real_integral(s, f(k1)), real_integral(s, lambda x: -g(x)), sequentially))) for k in real_sets))
    show(any(any(real_negligible(k) and (all(implies(x in s - k, tendsto_real(lambda k1: f(k1, x), g(x), sequentially)) for x in real) and (real_integrable_on(g, s) and tendsto_real(lambda k1: real_integral(s, f(k1)), real_integral(s, g), sequentially))) for k in real_sets) for g in real_functions))
    return by(witness=lambda x: -g(x))


@theorem(theory="realintegral")
def real_beppo_levi_decreasing(f: Fn[nat, real, real], s: Set[real]):
    given(hi=all(real_integrable_on(f(k), s) for k in nat), hd=all(all(implies(x in s, f(Suc(k), x) <= f(k, x)) for x in real) for k in nat),
          hb=real_bounded({y for y in real if any(y == real_integral(s, f(k)) for k in nat)}))
    show(any(any(real_negligible(k) and all(implies(x in s - k, tendsto_real(lambda k1: f(k1, x), g(x), sequentially)) for x in real) for k in real_sets) for g in real_functions))
    for k in nat:
        i0: real_integrable_on(f(k), s) = hi
        i1: real_integrable_on(lambda x: -f(k, x), s) = L.real_integrable_neg
    for k in nat:
        for x in real:
            if x in s:
                d0: f(Suc(k), x) <= f(k, x) = hd
                d1: -f(k, x) <= -f(Suc(k), x) = by(linarith, d0)
    b1 = L.real_bounded_integrals_neg(hi, hb)
    r: any(any(real_negligible(k) and all(implies(x in s - k, tendsto_real(lambda k1: -f(k1, x), g(x), sequentially)) for x in real) for k in real_sets) for g in real_functions) = L.real_beppo_levi_increasing(i1, d1, b1)
    g, r1 = choose(r)
    k, r2 = choose(r1)
    kn = L.conjD1(r2)
    kt = L.conjD2(r2)
    for x in real:
        if x in s - k:
            t: tendsto_real(lambda k1: -f(k1, x), g(x), sequentially) = kt
            t1: tendsto_real(lambda k1: f(k1, x), -g(x), sequentially) = L.reallim_neg_swap
    both: real_negligible(k) and all(implies(x in s - k, tendsto_real(lambda k1: f(k1, x), -g(x), sequentially)) for x in real) = L.conjI(kn, t1)
    w: any(real_negligible(k) and all(implies(x in s - k, tendsto_real(lambda k1: f(k1, x), -g(x), sequentially)) for x in real) for k in real_sets) = by(witness=k)
    return L.exists_limit_from_neg(w)


@theorem(theory="realintegral")
def real_beppo_levi_monotone_convergence_decreasing(f: Fn[nat, real, real], s: Set[real]):
    given(hi=all(real_integrable_on(f(k), s) for k in nat), hd=all(all(implies(x in s, f(Suc(k), x) <= f(k, x)) for x in real) for k in nat),
          hb=real_bounded({y for y in real if any(y == real_integral(s, f(k)) for k in nat)}))
    show(any(any(real_negligible(k) and (all(implies(x in s - k, tendsto_real(lambda k1: f(k1, x), g(x), sequentially)) for x in real) and (real_integrable_on(g, s) and tendsto_real(lambda k1: real_integral(s, f(k1)), real_integral(s, g), sequentially))) for k in real_sets) for g in real_functions))
    for k in nat:
        i0: real_integrable_on(f(k), s) = hi
        i1: real_integrable_on(lambda x: -f(k, x), s) = L.real_integrable_neg
    for k in nat:
        for x in real:
            if x in s:
                d0: f(Suc(k), x) <= f(k, x) = hd
                d1: -f(k, x) <= -f(Suc(k), x) = by(linarith, d0)
    b1 = L.real_bounded_integrals_neg(hi, hb)
    r: any(any(real_negligible(k) and (all(implies(x in s - k, tendsto_real(lambda k1: -f(k1, x), g(x), sequentially)) for x in real) and (real_integrable_on(g, s) and tendsto_real(lambda k1: real_integral(s, lambda x: -f(k1, x)), real_integral(s, g), sequentially))) for k in real_sets) for g in real_functions) = L.real_beppo_levi_monotone_convergence_increasing(i1, d1, b1)
    g, r1 = choose(r)
    k, r2 = choose(r1)
    kn = L.conjD1(r2)
    r3 = L.conjD2(r2)
    kt = L.conjD1(r3)
    r4 = L.conjD2(r3)
    gi: real_integrable_on(g, s) = L.conjD1(r4)
    gl: tendsto_real(lambda k1: real_integral(s, lambda x: -f(k1, x)), real_integral(s, g), sequentially) = L.conjD2(r4)
    for x in real:
        if x in s - k:
            t: tendsto_real(lambda k1: -f(k1, x), g(x), sequentially) = kt
            t1: tendsto_real(lambda k1: f(k1, x), -g(x), sequentially) = L.reallim_neg_swap
    gn: real_integrable_on(lambda x: -g(x), s) = L.real_integrable_neg(gi)
    lim: tendsto_real(lambda k1: real_integral(s, f(k1)), real_integral(s, lambda x: -g(x)), sequentially) = L.reallim_integrals_neg_swap(hi, gi, gl)
    c1 = L.conjI(gn, lim)
    c2 = L.conjI(t1, c1)
    both: real_negligible(k) and (all(implies(x in s - k, tendsto_real(lambda k1: f(k1, x), -g(x), sequentially)) for x in real) and (real_integrable_on(lambda x: -g(x), s) and tendsto_real(lambda k1: real_integral(s, f(k1)), real_integral(s, lambda x: -g(x)), sequentially))) = L.conjI(kn, c2)
    w: any(real_negligible(k) and (all(implies(x in s - k, tendsto_real(lambda k1: f(k1, x), -g(x), sequentially)) for x in real) and (real_integrable_on(lambda x: -g(x), s) and tendsto_real(lambda k1: real_integral(s, f(k1)), real_integral(s, lambda x: -g(x)), sequentially))) for k in real_sets) = by(witness=k)
    return L.exists_limit_integral_from_neg(w)


# ``log x * x`` is continuous at 0 and ``log`` is integrable from 0, although ``log`` itself is
# not continuous there. Integration by parts of ``log x`` on ``[0, 1]`` rests on both.

NEW += [
    ("has_real_integral_value_eq", {"name": "abs_log_mul_le", "ty": "thm", "vars": {"x": "real"},
                                    "prop": "0 < x ⟶ x ≤ 1 ⟶ abs (log x * x) ≤ 2 * sqrt x"}),
    ("abs_log_mul_le", {"name": "log_mul_continuous_at_0", "ty": "thm", "vars": {"b": "real", "e": "real"},
                        "prop": "0 < e ⟶ (∃d. 0 < d ∧ (∀x. x ∈ real_closed_interval 0 b ⟶ abs (x - 0) < d ⟶ abs (log x * x - log 0 * 0) < e))"}),
    ("log_mul_continuous_at_0", {"name": "real_continuous_on_log_mul_from_0", "ty": "thm", "vars": {"b": "real"},
                                 "prop": "real_continuous_on (λx. log x * x) (real_closed_interval 0 b)"}),
    ("real_continuous_on_log_mul_from_0", {"name": "real_integrable_on_log_from_0", "ty": "thm", "vars": {"b": "real"},
                                           "prop": "real_integrable_on (λx. log x) (real_closed_interval 0 b)"}),
]


@theorem(theory="realintegral")
def abs_log_mul_le(x: real):
    given(h0=0 < x, h1=x <= 1)
    show(abs(log(x) * x) <= 2 * sqrt(x))
    s0: 0 < sqrt(x) = L.sqrt_pos_lt
    i0: 0 < real_inverse(sqrt(x)) = L.real_lt_inv
    l1: log(real_inverse(sqrt(x))) < real_inverse(sqrt(x)) = L.log_lt_x
    l2: log(real_inverse(sqrt(x))) == -log(sqrt(x)) = L.log_inv
    l3: log(sqrt(x)) == log(x) / 2 = L.log_sqrt
    l4: -log(x) <= 2 * real_inverse(sqrt(x)) = by(linarith, l1, l2, l3)
    x0: 0 <= x = by(linarith, h0)
    q: power(sqrt(x), 2) == x = L.sqrt_pow_2
    nz: ~(sqrt(x) == 0) = by(arith, s0)
    v: real_inverse(sqrt(x)) * sqrt(x) == 1 = L.real_mul_linv
    m: x * -log(x) <= x * (2 * real_inverse(sqrt(x))) = L.real_le_lmul(x0, l4)
    q1: x == sqrt(x) * sqrt(x) = by(arith, q)
    for r in real:
        for t in real:
            if t * r == 1:
                k: r * r * (2 * t) == 2 * (t * r) * r == 2 * 1 * r == 2 * r = by(ring, auto, ring)
    k1: sqrt(x) * sqrt(x) * (2 * real_inverse(sqrt(x))) == 2 * sqrt(x) = k
    k2: x * (2 * real_inverse(sqrt(x))) == sqrt(x) * sqrt(x) * (2 * real_inverse(sqrt(x))) == 2 * sqrt(x) = by(q1, k1)
    o: 0 < real(1) = linarith
    n0: log(x) <= log(1) = L.log_mono_le_imp
    n1: log(real(1)) == 0 = L.log_1
    n2: 0 <= -log(x) = by(linarith, n0, n1)
    n3: 0 <= x * -log(x) = L.real_le_mul(x0, n2)
    c: x * -log(x) == -(log(x) * x) = linarith
    return by(arith, n3, m, k2, c)


@theorem(theory="realintegral")
def log_mul_continuous_at_0(b: real, e: real):
    given(e0=0 < e)
    show(any(0 < d and all(implies(x in real_closed_interval(0, b), implies(abs(x - 0) < d, abs(log(x) * x - log(0) * 0) < e)) for x in real) for d in real))
    h0: 0 < e / 2 = by(linarith, e0)
    h1: 0 <= e / 2 = by(linarith, e0)
    p: 0 < power(e / 2, 2) = L.real_pow_lt
    s: sqrt(power(e / 2, 2)) == e / 2 = L.sqrt_unique(h1)
    dp: 0 < min(1, power(e / 2, 2)) = by(arith, p)
    for x in real:
        if x in real_closed_interval(0, b):
            if abs(x - 0) < min(1, power(e / 2, 2)):
                c: 0 <= x and x <= b = L.in_real_closed_interval
                c0: 0 <= x = L.conjD1(c)
                nr: abs(x - 0) < min(1, power(e / 2, 2))
                z: log(0) * 0 == 0 = L.real_mul_rzero
                if x == 0:
                    zx: log(x) * x == log(x) * 0 == 0 = by(auto, L.real_mul_rzero)
                    t: log(x) * x - log(0) * 0 == 0 = by(linarith, z, zx)
                    u: abs(log(x) * x - log(0) * 0) == abs(real(0)) == 0 = by(t, L.real_abs_0)
                    r: abs(log(x) * x - log(0) * 0) < e = by(linarith, u, e0)
                else:
                    nx: ~(x == 0) = auto
                    xp: 0 < x = by(arith, c0, nx)
                    x1: x <= 1 = by(arith, nr, c0)
                    x2: x < power(e / 2, 2) = by(arith, nr, c0)
                    m: sqrt(x) < sqrt(power(e / 2, 2)) = L.sqrt_mono_lt
                    k: abs(log(x) * x) <= 2 * sqrt(x) = L.abs_log_mul_le
                    t: log(x) * x - log(0) * 0 == log(x) * x = by(linarith, z)
                    u: abs(log(x) * x - log(0) * 0) == abs(log(x) * x) == abs(log(x) * x) = by(t, L.eq_refl)
                    r: abs(log(x) * x - log(0) * 0) < e = by(linarith, u, k, m, s)
                g: abs(log(x) * x - log(0) * 0) < e = auto
    near: all(implies(x in real_closed_interval(0, b), implies(abs(x - 0) < min(1, power(e / 2, 2)), abs(log(x) * x - log(0) * 0) < e)) for x in real) = auto
    both = L.conjI(dp, near)
    return by(witness=min(1, power(e / 2, 2)))


@theorem(theory="realintegral")
def real_continuous_on_log_mul_from_0(b: real):
    show(real_continuous_on(lambda x: log(x) * x, real_closed_interval(0, b)))
    for y in real:
        if y in real_closed_interval(0, b):
            if y == 0:
                for e in real:
                    if 0 < e:
                        w: any(0 < d and all(implies(x in real_closed_interval(0, b), implies(abs(x - 0) < d, abs(log(x) * x - log(0) * 0) < e)) for x in real) for d in real) = L.log_mul_continuous_at_0
                r0: real_continuous(lambda x: log(x) * x, within(atreal(0), real_closed_interval(0, b))) = L.real_continuous_withinreal1
                e0: y == 0 = auto
                r: real_continuous(lambda x: log(x) * x, within(atreal(y), real_closed_interval(0, b))) = by(e0, r0)
            else:
                c: 0 <= y and y <= b = L.in_real_closed_interval
                ny: ~(y == 0) = auto
                p: 0 < y = by(arith, c, ny)
                l1: real_continuous(log, within(atreal(y), real_closed_interval(0, b))) = L.real_continuous_within_log
                l2: real_continuous(lambda x: x, within(atreal(y), real_closed_interval(0, b))) = L.real_continuous_within_id
                r: real_continuous(lambda x: log(x) * x, within(atreal(y), real_closed_interval(0, b))) = L.real_continuous_mul(l1, l2)
            g: real_continuous(lambda x: log(x) * x, within(atreal(y), real_closed_interval(0, b))) = auto
    return L.real_continuous_on_eq_continuous_within


@theorem(theory="realintegral")
def real_integrable_on_log_from_0(b: real):
    show(real_integrable_on(lambda x: log(x), real_closed_interval(0, b)))
    if b <= 0:
        r: real_integrable_on(lambda x: log(x), real_closed_interval(0, b)) = L.real_integrable_on_null
    else:
        b0: 0 <= b = by(arith)
        c0: countable(Set[real]()) = L.countable_empty
        k1: real_continuous_on(lambda x: log(x) * x, real_closed_interval(0, b)) = L.real_continuous_on_log_mul_from_0
        k2: real_continuous_on(lambda x: x, real_closed_interval(0, b)) = L.real_continuous_on_id
        k: real_continuous_on(lambda x: log(x) * x - x, real_closed_interval(0, b)) = L.real_continuous_on_sub(k1, k2)
        for x in real:
            if x in real_open_interval(0, b) - Set[real]():
                xo: x in real_open_interval(0, b) and ~(x in Set[real]()) = L.member_diff
                x1: x in real_open_interval(0, b) = L.conjD1(xo)
                c: 0 < x and x < b = L.in_real_open_interval
                p: 0 < x = L.conjD1(c)
                nz: ~(x == 0) = by(arith, p)
                d1: has_real_derivative(log, real_inverse(x), atreal(x)) = L.has_real_derivative_log
                d2: has_real_derivative(lambda x: x, 1, atreal(x)) = L.has_real_derivative_id
                d3: has_real_derivative(lambda y: log(y) * y, log(x) * 1 + real_inverse(x) * x, atreal(x)) = L.has_real_derivative_mul_atreal(d1, d2)
                d4: has_real_derivative(lambda y: log(y) * y - y, log(x) * 1 + real_inverse(x) * x - 1, atreal(x)) = L.has_real_derivative_sub(d3, d2)
                v: real_inverse(x) * x == 1 = L.real_mul_linv
                e: log(x) * 1 + real_inverse(x) * x - 1 == log(x) = by(linarith, v)
                d: has_real_derivative(lambda y: log(y) * y - y, log(x), atreal(x)) = by(e, d4)
        i: has_real_integral(lambda x: log(x), log(b) * b - b - (log(0) * 0 - 0), real_closed_interval(0, b)) = L.real_fundamental_theorem_of_calculus_interior_strong(c0, b0, k, d)
        r: real_integrable_on(lambda x: log(x), real_closed_interval(0, b)) = L.has_real_integral_integrable(i)
    return auto


# Countable unions. The limit step is ``real_monotone_convergence_increasing`` for the
# indicators of the sets, which is the only unproved statement these proofs rest on. The
# union of countably many sets is the union of the nested finite unions.

NEW += [
    ("real_measure_scaling", {"name": "in_Union_sequence", "ty": "thm", "vars": {"s": "nat ⇒ real set", "x": "real"},
                              "prop": "x ∈ ⋃({y. ∃n. y = s n}) ⟷ (∃n. x ∈ s n)"}),
    ("in_Union_sequence", {"name": "nested_sets_subset", "ty": "thm",
                           "vars": {"s": "nat ⇒ real set", "m": "nat", "n": "nat"},
                           "prop": "(∀n. s n ⊆ s (Suc n)) ⟶ m ≤ n ⟶ s m ⊆ s n"}),
    ("nested_sets_subset", {"name": "reallim_nested_indicator", "ty": "thm",
                            "vars": {"s": "nat ⇒ real set", "x": "real"},
                            "prop": "(∀n. s n ⊆ s (Suc n)) ⟶ tendsto_real (λn. if x ∈ s n then 1 else 0) "
                                    "(if x ∈ ⋃({y. ∃n. y = s n}) then 1 else 0) sequentially"}),
    ("reallim_nested_indicator", {"name": "reallim_sequentially_cong", "ty": "thm",
                                  "vars": {"f": "nat ⇒ real", "g": "nat ⇒ real", "l": "real"},
                                  "prop": "(∀n. f n = g n) ⟶ tendsto_real f l sequentially ⟶ tendsto_real g l sequentially"}),
    ("reallim_sequentially_cong", {"name": "real_monotone_convergence_increasing_univ", "ty": "thm",
                                   "vars": {"f": "nat ⇒ real ⇒ real", "g": "real ⇒ real"},
                                   "prop": "(∀k. real_integrable_on (f k) univ) ⟶ (∀k. ∀x. f k x ≤ f (Suc k) x) "
                                           "⟶ (∀x. tendsto_real (λk. f k x) (g x) sequentially) "
                                           "⟶ real_bounded ({y. ∃k. y = real_integral univ (f k)}) "
                                           "⟶ real_integrable_on g univ ∧ "
                                           "tendsto_real (λk. real_integral univ (f k)) (real_integral univ g) sequentially"}),
    ("has_real_measure_nested_unions", {"name": "in_Union_image_upto", "ty": "thm",
                                        "vars": {"s": "nat ⇒ real set", "n": "nat", "x": "real"},
                                        "prop": "x ∈ ⋃(image s ({0..n})) ⟷ (∃k. x ∈ s k ∧ k ≤ n)"}),
    ("in_Union_image_upto", {"name": "Union_sequence_image_upto", "ty": "thm", "vars": {"s": "nat ⇒ real set"},
                             "prop": "⋃({y. ∃n. y = ⋃(image s ({0..n}))}) = ⋃({y. ∃n. y = s n})"}),
]


@theorem(theory="realintegral")
def in_Union_sequence(s: Fn[nat, Set[real]], x: real):
    family = {y for y in real_sets if any(y == s(n) for n in nat)}
    show((x in Union(family)) == any(x in s(n) for n in nat))
    if x in Union(family):
        A, hA = choose(L.member_Union(x in Union(family)))
        xA: x in A = L.conjD1(hA)
        fam: A in family = L.conjD2(hA)
        n, An = choose(L.member_collect(fam))
        xn: x in s(n) = by(An, xA)
        fwd: any(x in s(n) for n in nat) = by(witness=n)
    if any(x in s(n) for n in nat):
        e: any(x in s(n) for n in nat)
        n, xn = choose(e)
        w: any(s(n) == s(k) for k in nat) = by(L.eq_refl, witness=n)
        m: s(n) in family = L.member_collect(w)
        e: any(x in A and A in family for A in real_sets) = by(L.conjI(xn, m), witness=s(n))
        bwd: x in Union(family) = L.member_Union(e)
    return L.iffI(fwd, bwd)


@theorem(theory="realintegral")
def nested_sets_subset(s: Fn[nat, Set[real]], m: nat, n: nat):
    nested = given(all(s(n) <= s(Suc(n)) for n in nat))
    show(implies(m <= n, s(m) <= s(n)))
    match n:
        case 0:
            if m <= 0:
                m0: m == 0 = linarith
                r: s(m) <= s(0) = by(m0, L.subset_refl)
        case Suc(k):
            if m <= k + 1:
                if m <= k:
                    ih: s(m) <= s(k) = nested_sets_subset(s, m, k)
                    st: s(k) <= s(k + 1) = nested
                    r: s(m) <= s(k + 1) = L.subset_trans(ih, st)
                else:
                    eq: m == k + 1 = linarith
                    r: s(m) <= s(k + 1) = by(eq, L.subset_refl)


@theorem(theory="realintegral")
def reallim_nested_indicator(s: Fn[nat, Set[real]], x: real):
    nested = given(all(s(n) <= s(Suc(n)) for n in nat))
    union = Union({y for y in real_sets if any(y == s(n) for n in nat)})
    show(tendsto_real(lambda n: real(1) if x in s(n) else 0, real(1) if x in union else 0, sequentially))
    for e in real:
        if 0 < e:
            if x in union:
                one: (real(1) if x in union else 0) == 1 = L.if_P1
                N, xN = choose(L.in_Union_sequence(x in union))
                for n in nat:
                    if N <= n:
                        sub: s(N) <= s(n) = L.nested_sets_subset(nested)
                        xn: x in s(n) = L.subsetE(sub, xN)
                        v: (real(1) if x in s(n) else 0) == 1 = L.if_P1
                        near: abs((real(1) if x in s(n) else 0) - (real(1) if x in union else 0)) < e = linarith(one, v, 0 < e)
                ex: any(all(abs((real(1) if x in s(n) else 0) - (real(1) if x in union else 0)) < e for n in nat if N <= n) for N in nat) = by(witness=N)
            else:
                zero: (real(1) if x in union else 0) == 0 = L.if_not_P1
                for n in nat:
                    if 0 <= n:
                        if x in s(n):
                            some: any(x in s(n) for n in nat) = by(witness=n)
                            i: x in union = L.in_Union_sequence(some)
                            _: False = auto
                        out: ~(x in s(n)) = auto
                        v: (real(1) if x in s(n) else 0) == 0 = L.if_not_P1
                        near: abs((real(1) if x in s(n) else 0) - (real(1) if x in union else 0)) < e = linarith(zero, v, 0 < e)
                ex: any(all(abs((real(1) if x in s(n) else 0) - (real(1) if x in union else 0)) < e for n in nat if N <= n) for N in nat) = by(witness=0)
    return L.reallim_sequentially


@theorem(theory="realintegral")
def reallim_sequentially_cong(f: Fn[nat, real], g: Fn[nat, real], l: real):
    eq, lim = given(all(f(n) == g(n) for n in nat), tendsto_real(f, l, sequentially))
    show(tendsto_real(g, l, sequentially))
    for n in nat:
        assert f(n) == g(n), by(eq)
    same: f == g = L.extension
    return by(same, lim)


@theorem(theory="realintegral")
def real_monotone_convergence_increasing_univ(f: Fn[nat, Fn[real, real]], g: Fn[real, real]):
    integrable, up, lim, bd = given(
        all(real_integrable_on(f(k), univ) for k in nat),
        all(all(f(k, x) <= f(Suc(k), x) for x in real) for k in nat),
        all(tendsto_real(lambda k: f(k, x), g(x), sequentially) for x in real),
        real_bounded({y for y in real if any(y == real_integral(univ, f(k)) for k in nat)}))
    show(real_integrable_on(g, univ)
         and tendsto_real(lambda k: real_integral(univ, f(k)), real_integral(univ, g), sequentially))
    return L.real_monotone_convergence_increasing


@theorem(theory="realintegral")
def has_real_measure_nested_unions(s: Fn[nat, Set[real]], B: real):
    meas, bound, nested = given(all(real_measurable(s(n)) for n in nat),
                                all(real_measure(s(n)) <= B for n in nat),
                                all(s(n) <= s(Suc(n)) for n in nat))
    union = Union({y for y in real_sets if any(y == s(n) for n in nat)})
    show(real_measurable(union)
         and tendsto_real(lambda n: real_measure(s(n)), real_measure(union), sequentially))

    for n in nat:
        integrable: real_integrable_on(lambda x: real(1) if x in s(n) else 0, univ) = L.real_measurable_real_integrable(meas(n))
    for n in nat:
        value: real_integral(univ, lambda x: real(1) if x in s(n) else 0) == real_measure(s(n)) = L.real_integral_real_measure_univ(meas(n))
    for n in nat:
        for x in real:
            if x in s(n):
                xs: x in s(Suc(n)) = L.subsetE(nested(n))
                v1: (real(1) if x in s(n) else 0) == 1 = L.if_P1
                v2: (real(1) if x in s(Suc(n)) else 0) == 1 = L.if_P1(xs)
                up: (real(1) if x in s(n) else 0) <= (real(1) if x in s(Suc(n)) else 0) = linarith(v1, v2)
            else:
                v1: (real(1) if x in s(n) else 0) == 0 = L.if_not_P1
                if x in s(Suc(n)):
                    v2: (real(1) if x in s(Suc(n)) else 0) == 1 = L.if_P1
                    up: (real(1) if x in s(n) else 0) <= (real(1) if x in s(Suc(n)) else 0) = linarith(v1, v2)
                else:
                    v2: (real(1) if x in s(Suc(n)) else 0) == 0 = L.if_not_P1
                    up: (real(1) if x in s(n) else 0) <= (real(1) if x in s(Suc(n)) else 0) = linarith(v1, v2)
    for x in real:
        lim: tendsto_real(lambda n: real(1) if x in s(n) else 0, real(1) if x in union else 0, sequentially) = L.reallim_nested_indicator(nested)
    for y in real:
        if y in {y for y in real if any(y == real_integral(univ, lambda x: real(1) if x in s(n) else 0) for n in nat)}:
            n, yn = choose(L.member_collect(y in {y for y in real if any(y == real_integral(univ, lambda x: real(1) if x in s(n) else 0) for n in nat)}))
            pos: 0 <= real_measure(s(n)) = L.real_measure_pos_le(meas(n))
            r: abs(y) <= B = arith(yn, value(n), pos, bound(n))
    ex: any(all(abs(y) <= b for y in {y for y in real if any(y == real_integral(univ, lambda x: real(1) if x in s(n) else 0) for n in nat)}) for b in real) = by(witness=B)
    bd: real_bounded({y for y in real if any(y == real_integral(univ, lambda x: real(1) if x in s(n) else 0) for n in nat)}) = L.real_bounded_def(ex)
    mono: real_integrable_on(lambda x: real(1) if x in union else 0, univ) and tendsto_real(lambda n: real_integral(univ, lambda x: real(1) if x in s(n) else 0), real_integral(univ, lambda x: real(1) if x in union else 0), sequentially) = L.real_monotone_convergence_increasing_univ(integrable, up, lim, bd)
    m: real_measurable(union) = L.real_measurable_real_integrable(L.conjD1(mono))
    total: real_integral(univ, lambda x: real(1) if x in union else 0) == real_measure(union) = L.real_integral_real_measure_univ(m)
    lim1: tendsto_real(lambda n: real_measure(s(n)), real_integral(univ, lambda x: real(1) if x in union else 0), sequentially) = L.reallim_sequentially_cong(value, L.conjD2(mono))
    conv: tendsto_real(lambda n: real_measure(s(n)), real_measure(union), sequentially) = by(total, lim1)
    return L.conjI(m, conv)


@theorem(theory="realintegral")
def in_Union_image_upto(s: Fn[nat, Set[real]], n: nat, x: real):
    upto = image(s, nat_interval(0, n))
    show((x in Union(upto)) == any(x in s(k) and k <= n for k in nat))
    if x in Union(upto):
        A, hA = choose(L.member_Union(x in Union(upto)))
        xA: x in A = L.conjD1(hA)
        fam: A in upto = L.conjD2(hA)
        k, hk = choose(L.in_image(fam))
        Ak: A == s(k) = L.conjD1(hk)
        xk: x in s(k) = by(Ak, xA)
        ki: 0 <= k and k <= n = L.member_natseg(L.conjD2(hk))
        kn: k <= n = L.conjD2(ki)
        fwd: any(x in s(k) and k <= n for k in nat) = by(L.conjI(xk, kn), witness=k)
    if any(x in s(k) and k <= n for k in nat):
        e: any(x in s(k) and k <= n for k in nat)
        k, hk = choose(e)
        k0: 0 <= k = linarith
        kn = L.conjI(k0, L.conjD2(hk))
        ki: k in nat_interval(0, n) = L.member_natseg(kn)
        r: s(k) == s(k) = L.eq_refl
        w: any(s(k) == s(j) and j in nat_interval(0, n) for j in nat) = by(L.conjI(r, ki), witness=k)
        m: s(k) in upto = L.in_image(w)
        e: any(x in A and A in upto for A in real_sets) = by(L.conjI(L.conjD1(hk), m), witness=s(k))
        bwd: x in Union(upto) = L.member_Union(e)
    return L.iffI(fwd, bwd)


@theorem(theory="realintegral")
def Union_sequence_image_upto(s: Fn[nat, Set[real]]):
    def upto(n):
        return Union(image(s, nat_interval(0, n)))

    finite_unions = Union({y for y in real_sets if any(y == upto(n) for n in nat)})
    union = Union({y for y in real_sets if any(y == s(n) for n in nat)})
    show(finite_unions == union)
    for x in real:
        if x in finite_unions:
            e: any(x in upto(n) for n in nat) = L.in_Union_sequence
            n, xn = choose(e)
            k, hk = choose(L.in_Union_image_upto(xn))
            w: any(x in s(n) for n in nat) = by(L.conjD1(hk), witness=k)
            fwd: x in union = L.in_Union_sequence(w)
        if x in union:
            n, xn = choose(L.in_Union_sequence(x in union))
            le: n <= n = L.less_eq_refl
            w: any(x in s(k) and k <= n for k in nat) = by(L.conjI(xn, le), witness=n)
            i: x in upto(n) = L.in_Union_image_upto(w)
            e: any(x in upto(n) for n in nat) = by(witness=n)
            bwd: x in finite_unions = L.in_Union_sequence(e)
        same: (x in finite_unions) == (x in union) = L.iffI(fwd, bwd)
    return L.member_ext(same)


@theorem(theory="realintegral")
def has_real_measure_countable_real_negligible_unions(s: Fn[nat, Set[real]], B: real):
    meas, apart, bound = given(all(real_measurable(s(n)) for n in nat),
                               all(all(implies(~(m == n), real_negligible(s(m) & s(n))) for n in nat) for m in nat),
                               all(sum(nat_interval(0, n), lambda k: real_measure(s(k))) <= B for n in nat))
    union = Union({y for y in real_sets if any(y == s(n) for n in nat)})
    show(real_measurable(union) and real_sums(lambda n: real_measure(s(n)), real_measure(union), from_(0)))

    def upto(n):
        return Union(image(s, nat_interval(0, n)))

    for n in nat:
        fin: finite(nat_interval(0, n)) = L.finite_natseg
        value: has_real_measure(upto(n), sum(nat_interval(0, n), lambda k: real_measure(s(k)))) = L.has_real_measure_real_negligible_unions_image(fin)
    for n in nat:
        size: real_measure(upto(n)) == sum(nat_interval(0, n), lambda k: real_measure(s(k))) = L.real_measure_unique(value(n))
    for n in nat:
        parts: real_measurable(upto(n)) and real_measure(upto(n)) == sum(nat_interval(0, n), lambda k: real_measure(s(k))) = L.has_real_measure_real_measurable_real_measure(value(n))
        mt: real_measurable(upto(n)) = L.conjD1(parts)
    for n in nat:
        sz: real_measure(upto(n)) == sum(nat_interval(0, n), lambda k: real_measure(s(k))) = size
        bt: real_measure(upto(n)) <= B = by(sz, bound(n))
    for n in nat:
        for x in upto(n):
            k, hk = choose(L.in_Union_image_upto(x in upto(n)))
            le: k <= Suc(n) = linarith(hk)
            w: any(x in s(k) and k <= Suc(n) for k in nat) = by(L.conjI(L.conjD1(hk), le), witness=k)
            i: x in upto(Suc(n)) = L.in_Union_image_upto(w)
        inc: upto(n) <= upto(Suc(n)) = L.subsetI
    same: Union({y for y in real_sets if any(y == upto(n) for n in nat)}) == union = L.Union_sequence_image_upto
    both = L.has_real_measure_nested_unions(mt, bt, inc)
    m0 = L.conjD1(both)
    lim0 = L.conjD2(both)
    m: real_measurable(union) = by(same, m0)
    for n in nat:
        partial: real_measure(upto(n)) == sum(nat_interval(0, n), lambda k: real_measure(s(k))) == sum(from_(0) & nat_interval(0, n), lambda k: real_measure(s(k))) = by(size, L.from_inter_natseg)
    lim1: tendsto_real(lambda n: real_measure(upto(n)), real_measure(union), sequentially) = by(same, lim0)
    lim: tendsto_real(lambda n: sum(from_(0) & nat_interval(0, n), lambda k: real_measure(s(k))), real_measure(union), sequentially) = L.reallim_sequentially_cong(partial, lim1)
    sums: real_sums(lambda n: real_measure(s(n)), real_measure(union), from_(0)) = L.real_sums_def(lim)
    return L.conjI(m, sums)


# Monotone convergence, from the one HOL Light statement imported for it.
@theorem(theory="realintegral")
def real_beppo_levi_monotone_convergence_increasing(f: Fn[nat, real, real], s: Set[real]):
    given(hi=all(real_integrable_on(f(k), s) for k in nat), hm=all(all(implies(x in s, f(k, x) <= f(Suc(k), x)) for x in real) for k in nat),
          hb=real_bounded({y for y in real if any(y == real_integral(s, f(k)) for k in nat)}))
    show(any(any(real_negligible(k) and (all(implies(x in s - k, tendsto_real(lambda k1: f(k1, x), g(x), sequentially)) for x in real) and (real_integrable_on(g, s) and tendsto_real(lambda k1: real_integral(s, f(k1)), real_integral(s, g), sequentially))) for k in real_sets) for g in real_functions))
    # HOL Light writes the set of the integrals as {real_integral s (f k) | k IN (:num)}
    e: gspec(Pred[real](lambda v: any(setspec(v, k in Set[nat].univ, real_integral(s, f(k))) for k in nat))) == {y for y in real if any(y == real_integral(s, f(k)) for k in nat)} = L.gspec_setspec_univ
    hb2: real_bounded(gspec(Pred[real](lambda v: any(setspec(v, k in Set[nat].univ, real_integral(s, f(k))) for k in nat)))) = by(e, hb)
    return L.real_beppo_levi_monotone_convergence_increasing_conj


@theorem(theory="realintegral")
def real_beppo_levi_increasing(f: Fn[nat, real, real], s: Set[real]):
    given(hi=all(real_integrable_on(f(k), s) for k in nat), hm=all(all(implies(x in s, f(k, x) <= f(Suc(k), x)) for x in real) for k in nat),
          hb=real_bounded({y for y in real if any(y == real_integral(s, f(k)) for k in nat)}))
    show(any(any(real_negligible(k) and all(implies(x in s - k, tendsto_real(lambda k1: f(k1, x), g(x), sequentially)) for x in real) for k in real_sets) for g in real_functions))
    e: gspec(Pred[real](lambda v: any(setspec(v, k in Set[nat].univ, real_integral(s, f(k))) for k in nat))) == {y for y in real if any(y == real_integral(s, f(k)) for k in nat)} = L.gspec_setspec_univ
    hb2: real_bounded(gspec(Pred[real](lambda v: any(setspec(v, k in Set[nat].univ, real_integral(s, f(k))) for k in nat)))) = by(e, hb)
    r: any(any(real_negligible(k) and (all(implies(x in s - k, tendsto_real(lambda k1: f(k1, x), g(x), sequentially)) for x in real) and (real_integrable_on(g, s) and tendsto_real(lambda k1: real_integral(s, f(k1)), real_integral(s, g), sequentially))) for k in real_sets) for g in real_functions) = L.real_beppo_levi_monotone_convergence_increasing_conj
    g, r1 = choose(r)
    k, r2 = choose(r1)
    kn = L.conjD1(r2)
    kt = L.conjD1(L.conjD2(r2))
    both: real_negligible(k) and all(implies(x in s - k, tendsto_real(lambda k1: f(k1, x), g(x), sequentially)) for x in real) = L.conjI(kn, kt)
    ex: any(real_negligible(k) and all(implies(x in s - k, tendsto_real(lambda k1: f(k1, x), g(x), sequentially)) for x in real) for k in real_sets) = by(witness=k)
    return by(witness=g)


@theorem(theory="realintegral")
def real_monotone_convergence_increasing(f: Fn[nat, real, real], g: Fn[real, real], s: Set[real]):
    given(hi=all(real_integrable_on(f(k), s) for k in nat), hm=all(all(implies(x in s, f(k, x) <= f(Suc(k), x)) for x in real) for k in nat),
          ht=all(implies(x in s, tendsto_real(lambda k: f(k, x), g(x), sequentially)) for x in real),
          hb=real_bounded({y for y in real if any(y == real_integral(s, f(k)) for k in nat)}))
    show(real_integrable_on(g, s) and tendsto_real(lambda k: real_integral(s, f(k)), real_integral(s, g), sequentially))
    e: gspec(Pred[real](lambda v: any(setspec(v, k in Set[nat].univ, real_integral(s, f(k))) for k in nat))) == {y for y in real if any(y == real_integral(s, f(k)) for k in nat)} = L.gspec_setspec_univ
    hb2: real_bounded(gspec(Pred[real](lambda v: any(setspec(v, k in Set[nat].univ, real_integral(s, f(k))) for k in nat)))) = by(e, hb)
    r: any(any(real_negligible(k) and (all(implies(x in s - k, tendsto_real(lambda k1: f(k1, x), g1(x), sequentially)) for x in real) and (real_integrable_on(g1, s) and tendsto_real(lambda k1: real_integral(s, f(k1)), real_integral(s, g1), sequentially))) for k in real_sets) for g1 in real_functions) = L.real_beppo_levi_monotone_convergence_increasing_conj
    g1, r1 = choose(r)
    k, r2 = choose(r1)
    kn = L.conjD1(r2)
    r3 = L.conjD2(r2)
    kt = L.conjD1(r3)
    r4 = L.conjD2(r3)
    gi: real_integrable_on(g1, s) = L.conjD1(r4)
    gl: tendsto_real(lambda k1: real_integral(s, f(k1)), real_integral(s, g1), sequentially) = L.conjD2(r4)
    # Outside the negligible set the two limits of f k x agree, so g is g1 up to a spike.
    nt: ~trivial_limit(sequentially) = L.trivial_limit_sequentially
    for x in real:
        if x in s - k:
            xs: x in s = by(auto, L.member_diff)
            t1: tendsto_real(lambda k1: f(k1, x), g1(x), sequentially) = kt
            t2: tendsto_real(lambda k1: f(k1, x), g(x), sequentially) = ht
            same: g(x) == g1(x) = L.reallim_unique(nt, t2, t1)
    i2: real_integrable_on(g, s) = L.real_integrable_spike(kn, same, gi)
    eq: real_integral(s, g1) == real_integral(s, g) = L.real_integral_spike(kn, same)
    lim: tendsto_real(lambda k1: real_integral(s, f(k1)), real_integral(s, g), sequentially) = by(eq, gl)
    return L.conjI(i2, lim)


@theorem(theory="realintegral")
def real_dominated_convergence(f: Fn[nat, Fn[real, real]], g: Fn[real, real], h: Fn[real, real], s: Set[real]):
    given(hf=all(real_integrable_on(f(k), s) for k in nat), hh=real_integrable_on(h, s),
          hb=all(all(implies(x in s, abs(f(k, x)) <= h(x)) for x in real) for k in nat),
          hl=all(implies(x in s, tendsto_real(lambda k: f(k, x), g(x), sequentially)) for x in real))
    show(real_integrable_on(g, s) and tendsto_real(lambda k: real_integral(s, f(k)), real_integral(s, g), sequentially))
    return L.real_dominated_convergence_conj


@theorem(theory="realintegral")
def absolute_real_integration_by_parts(a: real, b: real, f: Fn[real, real], f1: Fn[real, real], g: Fn[real, real],
                                       g1: Fn[real, real]):
    given(ab=a <= b, h1=absolutely_real_integrable_on(f1, real_closed_interval(a, b)),
          h2=absolutely_real_integrable_on(g1, real_closed_interval(a, b)),
          h3=all(implies(x in real_closed_interval(a, b), has_real_integral(f1, f(x), real_closed_interval(a, x))) for x in real),
          h4=all(implies(x in real_closed_interval(a, b), has_real_integral(g1, g(x), real_closed_interval(a, x))) for x in real))
    show(absolutely_real_integrable_on(lambda x: f(x) * g1(x), real_closed_interval(a, b))
         and absolutely_real_integrable_on(lambda x: f1(x) * g(x), real_closed_interval(a, b))
         and real_integral(real_closed_interval(a, b), lambda x: f(x) * g1(x)) + real_integral(real_closed_interval(a, b), lambda x: f1(x) * g(x)) == f(b) * g(b) - f(a) * g(a))
    return L.absolute_real_integration_by_parts_conj


# The integration rules that the integral checker applies.


@theorem(theory="realintegral")
def real_integral_lmul2(f: Fn[real, real], g: Fn[real, real], s: Set[real], c: real):
    given(h=real_integrable_on(lambda x: f(x) * g(x), s))
    show(real_integral(s, lambda x: c * f(x) * g(x)) == c * real_integral(s, lambda x: f(x) * g(x)))
    ex: any(all(p(t) == f(t) * g(t) for t in real) for p in type(f)) = by(witness=lambda t: f(t) * g(t))
    p = choose(ex)
    pd: all(p(t) == f(t) * g(t) for t in real) = auto
    eq: p == (lambda t: f(t) * g(t)) = L.extension
    hp: real_integrable_on(p, s) = by(eq, h)
    l: real_integral(s, lambda x: c * p(x)) == c * real_integral(s, lambda x: p(x)) = L.real_integral_lmul(hp)
    for x in real:
        d: p(x) == f(x) * g(x) = pd
        ev: c * p(x) == c * (f(x) * g(x)) == c * f(x) * g(x) = by(d, ring)
    eq2: (lambda x: c * p(x)) == (lambda x: c * f(x) * g(x)) = L.extension
    eq3: (lambda x: p(x)) == (lambda x: f(x) * g(x)) = L.extension
    return by((eq2, eq3, l))


@theorem(theory="realintegral")
def real_integral_lmul3(f: Fn[real, real], g: Fn[real, real], s: Set[real], c: real):
    given(h=real_integrable_on(lambda x: f(x) / g(x), s))
    show(real_integral(s, lambda x: f(x) / (c * g(x))) == 1 / c * real_integral(s, lambda x: f(x) / g(x)))
    ex: any(all(p(t) == f(t) / g(t) for t in real) for p in type(f)) = by(witness=lambda t: f(t) / g(t))
    p = choose(ex)
    pd: all(p(t) == f(t) / g(t) for t in real) = auto
    eq: p == (lambda t: f(t) / g(t)) = L.extension
    hp: real_integrable_on(p, s) = by(eq, h)
    l: real_integral(s, lambda x: 1 / c * p(x)) == 1 / c * real_integral(s, lambda x: p(x)) = L.real_integral_lmul(hp)
    for x in real:
        d: p(x) == f(x) / g(x) = pd
        m: real_inverse(c * g(x)) == real_inverse(c) * real_inverse(g(x)) = L.real_inv_mul
        a: f(x) / (c * g(x)) == f(x) * real_inverse(c * g(x)) = L.real_divide_def
        b: f(x) / g(x) == f(x) * real_inverse(g(x)) = L.real_divide_def
        k: 1 / c == 1 * real_inverse(c) = L.real_divide_def
        k1: 1 / c == 1 * real_inverse(c) == real_inverse(c) = by(k, L.real_mul_lid)
        lhs: 1 / c * p(x) == real_inverse(c) * (f(x) * real_inverse(g(x))) == f(x) * (real_inverse(c) * real_inverse(g(x))) = by((k1, d, b), ring)
        rhs: f(x) / (c * g(x)) == f(x) * (real_inverse(c) * real_inverse(g(x))) = by((a, m))
        ev: 1 / c * p(x) == f(x) / (c * g(x)) = by((lhs, rhs))
    eq2: (lambda x: 1 / c * p(x)) == (lambda x: f(x) / (c * g(x))) = L.extension
    eq3: (lambda x: p(x)) == (lambda x: f(x) / g(x)) = L.extension
    return by((eq2, eq3, l))


@theorem(theory="realintegral")
def real_integral_sin_evalat(a: real, b: real):
    given(hab=a <= b)
    show(real_integral(real_closed_interval(a, b), lambda x: sin(x)) == evalat(lambda x: -cos(x), a, b))
    for x in real_closed_interval(a, b):
        cl: a <= x and x <= b = L.in_real_closed_interval
        c1: a <= x = L.conjD1(cl)
        c2: x <= b = L.conjD2(cl)
        k: has_real_derivative(cos, -sin(x), atreal(x)) = L.has_real_derivative_cos
        n: has_real_derivative(lambda x: -cos(x), --sin(x), atreal(x)) = L.has_real_derivative_neg(k)
        q: --sin(x) == sin(x) = ring
        d: has_real_derivative(lambda x: -cos(x), sin(x), atreal(x)) = by(q, n)
        dw: has_real_derivative(lambda x: -cos(x), sin(x), within(atreal(x), real_closed_interval(a, b))) = by(L.has_real_derivative_atreal_within, d)
    i: has_real_integral(lambda x: sin(x), -cos(b) - -cos(a), real_closed_interval(a, b)) = by(L.real_fundamental_theorem_of_calculus, hab)
    u: real_integral(real_closed_interval(a, b), lambda x: sin(x)) == -cos(b) - -cos(a) = L.real_integral_unique(i)
    e: evalat(lambda x: -cos(x), a, b) == -cos(b) - -cos(a) = L.evalat_def
    return by((u, e))


@theorem(theory="realintegral")
def real_integral_cos_evalat(a: real, b: real):
    given(hab=a <= b)
    show(real_integral(real_closed_interval(a, b), lambda x: cos(x)) == evalat(lambda x: sin(x), a, b))
    for x in real_closed_interval(a, b):
        cl: a <= x and x <= b = L.in_real_closed_interval
        c1: a <= x = L.conjD1(cl)
        c2: x <= b = L.conjD2(cl)
        d: has_real_derivative(sin, cos(x), atreal(x)) = L.has_real_derivative_sin
        dw: has_real_derivative(sin, cos(x), within(atreal(x), real_closed_interval(a, b))) = by(L.has_real_derivative_atreal_within, d)
    i: has_real_integral(lambda x: cos(x), sin(b) - sin(a), real_closed_interval(a, b)) = by(L.real_fundamental_theorem_of_calculus, hab)
    u: real_integral(real_closed_interval(a, b), lambda x: cos(x)) == sin(b) - sin(a) = L.real_integral_unique(i)
    e: evalat(lambda x: sin(x), a, b) == sin(b) - sin(a) = L.evalat_def
    return by((u, e))


@theorem(theory="realintegral")
def real_integral_exp_evalat(a: real, b: real):
    given(hab=a <= b)
    show(real_integral(real_closed_interval(a, b), lambda x: exp(x)) == evalat(lambda x: exp(x), a, b))
    for x in real_closed_interval(a, b):
        cl: a <= x and x <= b = L.in_real_closed_interval
        c1: a <= x = L.conjD1(cl)
        c2: x <= b = L.conjD2(cl)
        d: has_real_derivative(exp, exp(x), atreal(x)) = L.has_real_derivative_exp
        dw: has_real_derivative(exp, exp(x), within(atreal(x), real_closed_interval(a, b))) = by(L.has_real_derivative_atreal_within, d)
    i: has_real_integral(lambda x: exp(x), exp(b) - exp(a), real_closed_interval(a, b)) = by(L.real_fundamental_theorem_of_calculus, hab)
    u: real_integral(real_closed_interval(a, b), lambda x: exp(x)) == exp(b) - exp(a) = L.real_integral_unique(i)
    e: evalat(lambda x: exp(x), a, b) == exp(b) - exp(a) = L.evalat_def
    return by((u, e))


@theorem(theory="realintegral")
def real_integral_pow_evalat(a: real, b: real, n: nat):
    given(hab=a <= b)
    show(real_integral(real_closed_interval(a, b), lambda x: power(x, n)) == evalat(lambda x: power(x, n + 1) / (real(n) + 1), a, b))
    for x in real_closed_interval(a, b):
        cl: a <= x and x <= b = L.in_real_closed_interval
        c1: a <= x = L.conjD1(cl)
        c2: x <= b = L.conjD2(cl)
        i1: has_real_derivative(lambda x: x, 1, atreal(x)) = L.has_real_derivative_id
        i2: has_real_derivative(lambda x: power(x, n + 1), real(n + 1) * power(x, n + 1 - 1) * 1, atreal(x)) = L.has_real_derivative_pow_atreal(i1)
        i3: has_real_derivative(lambda x: power(x, n + 1) / (real(n) + 1), real(n + 1) * power(x, n + 1 - 1) * 1 / (real(n) + 1), atreal(x)) = L.has_real_derivative_cdiv_atreal(i2)
        k: n + 1 - 1 == n = arith
        sc: n + 1 == Suc(n) = arith
        s1: real(Suc(n)) == real(n) + 1 = by(L.real_of_nat_Suc)
        r: real(n + 1) == real(n) + 1 = by(sc, s1)
        z: 0 <= real(n) = by(auto)
        nz: ~(real(n) + 1 == 0) = by(arith, z)
        linv: real_inverse(real(n) + 1) * (real(n) + 1) == 1 = by(L.real_mul_linv, nz)
        inv: (real(n) + 1) * real_inverse(real(n) + 1) == real_inverse(real(n) + 1) * (real(n) + 1) == 1 = by(ring, linv)
        q: (real(n + 1) * power(x, n + 1 - 1) * 1 / (real(n) + 1) == (real(n) + 1) * power(x, n) * 1 * real_inverse(real(n) + 1)
            == power(x, n) * ((real(n) + 1) * real_inverse(real(n) + 1)) == power(x, n) * 1 == power(x, n)) = by((k, r, L.real_divide_def), ring, inv, L.real_mul_rid)
        d: has_real_derivative(lambda x: power(x, n + 1) / (real(n) + 1), power(x, n), atreal(x)) = by(q, i3)
        dw: has_real_derivative(lambda x: power(x, n + 1) / (real(n) + 1), power(x, n), within(atreal(x), real_closed_interval(a, b))) = by(L.has_real_derivative_atreal_within, d)
    i: has_real_integral(lambda x: power(x, n), power(b, n + 1) / (real(n) + 1) - power(a, n + 1) / (real(n) + 1), real_closed_interval(a, b)) = by(L.real_fundamental_theorem_of_calculus, hab)
    u: real_integral(real_closed_interval(a, b), lambda x: power(x, n)) == power(b, n + 1) / (real(n) + 1) - power(a, n + 1) / (real(n) + 1) = L.real_integral_unique(i)
    e: evalat(lambda x: power(x, n + 1) / (real(n) + 1), a, b) == power(b, n + 1) / (real(n) + 1) - power(a, n + 1) / (real(n) + 1) = L.evalat_def
    return by((u, e))


@theorem(theory="realintegral")
def real_integral_real_pow_evalat(a: real, b: real, p: real):
    given(hab=a <= b, ha=0 < a, hp=~(p == -1))
    show(real_integral(real_closed_interval(a, b), lambda x: power(x, p)) == evalat(lambda x: power(x, p + 1) / (p + 1), a, b))
    for x in real_closed_interval(a, b):
        cl: a <= x and x <= b = L.in_real_closed_interval
        c1: a <= x = L.conjD1(cl)
        c2: x <= b = L.conjD2(cl)
        x0: 0 < x = by(linarith, ha, c1)
        i2: has_real_derivative(lambda x: power(x, p + 1), (p + 1) * power(x, p + 1 - 1), atreal(x)) = L.has_real_derivative_rpow(x0)
        i3: has_real_derivative(lambda x: power(x, p + 1) / (p + 1), (p + 1) * power(x, p + 1 - 1) / (p + 1), atreal(x)) = L.has_real_derivative_cdiv_atreal(i2)
        k: p + 1 - 1 == p = ring
        nz: ~(p + 1 == 0) = by(arith, hp)
        linv: real_inverse(p + 1) * (p + 1) == 1 = by(L.real_mul_linv, nz)
        inv: (p + 1) * real_inverse(p + 1) == real_inverse(p + 1) * (p + 1) == 1 = by(ring, linv)
        q: ((p + 1) * power(x, p + 1 - 1) / (p + 1) == (p + 1) * power(x, p) * real_inverse(p + 1)
            == power(x, p) * ((p + 1) * real_inverse(p + 1)) == power(x, p) * 1 == power(x, p)) = by((k, L.real_divide_def), ring, inv, L.real_mul_rid)
        d: has_real_derivative(lambda x: power(x, p + 1) / (p + 1), power(x, p), atreal(x)) = by(q, i3)
        dw: has_real_derivative(lambda x: power(x, p + 1) / (p + 1), power(x, p), within(atreal(x), real_closed_interval(a, b))) = by(L.has_real_derivative_atreal_within, d)
    i: has_real_integral(lambda x: power(x, p), power(b, p + 1) / (p + 1) - power(a, p + 1) / (p + 1), real_closed_interval(a, b)) = by(L.real_fundamental_theorem_of_calculus, hab)
    u: real_integral(real_closed_interval(a, b), lambda x: power(x, p)) == power(b, p + 1) / (p + 1) - power(a, p + 1) / (p + 1) = L.real_integral_unique(i)
    e: evalat(lambda x: power(x, p + 1) / (p + 1), a, b) == power(b, p + 1) / (p + 1) - power(a, p + 1) / (p + 1) = L.evalat_def
    return by((u, e))


@theorem(theory="realintegral")
def real_integral_inverse_pos_evalat(a: real, b: real):
    given(hab=a <= b, ha=0 < a)
    show(real_integral(real_closed_interval(a, b), lambda x: power(x, -real(1))) == evalat(lambda x: log(x), a, b))
    for x in real_closed_interval(a, b):
        cl: a <= x and x <= b = L.in_real_closed_interval
        c1: a <= x = L.conjD1(cl)
        c2: x <= b = L.conjD2(cl)
        x0: 0 < x = by(linarith, ha, c1)
        i: has_real_derivative(log, real_inverse(x), atreal(x)) = L.has_real_derivative_log(x0)
        r: real_inverse(x) == power(x, -real(1)) = L.rpow_neg_one
        d: has_real_derivative(log, power(x, -real(1)), atreal(x)) = by(r, i)
        dw: has_real_derivative(log, power(x, -real(1)), within(atreal(x), real_closed_interval(a, b))) = by(L.has_real_derivative_atreal_within, d)
    i: has_real_integral(lambda x: power(x, -real(1)), log(b) - log(a), real_closed_interval(a, b)) = by(L.real_fundamental_theorem_of_calculus, hab)
    u: real_integral(real_closed_interval(a, b), lambda x: power(x, -real(1))) == log(b) - log(a) = L.real_integral_unique(i)
    e: evalat(lambda x: log(x), a, b) == log(b) - log(a) = L.evalat_def
    return by((u, e))


@theorem(theory="realintegral")
def real_integral_inverse_neg_evalat(a: real, b: real):
    given(hab=a <= b, hb=b < 0)
    show(real_integral(real_closed_interval(a, b), lambda x: power(x, -real(1))) == evalat(lambda x: log(-x), a, b))
    for x in real_closed_interval(a, b):
        cl: a <= x and x <= b = L.in_real_closed_interval
        c1: a <= x = L.conjD1(cl)
        c2: x <= b = L.conjD2(cl)
        x0: 0 < -x = by(linarith, hb, c2)
        i1: has_real_derivative(lambda x: x, 1, atreal(x)) = L.has_real_derivative_id
        i0: has_real_derivative(lambda x: real(0), 0, atreal(x)) = L.has_real_derivative_const
        i2: has_real_derivative(lambda x: 0 - x, 0 - 1, atreal(x)) = L.has_real_derivative_sub(i0, i1)
        z0: 0 < 0 - x = by(arith, x0)
        i3: has_real_derivative(log, real_inverse(0 - x), atreal(0 - x)) = L.has_real_derivative_log(z0)
        i4: has_real_derivative(lambda x: log(0 - x), real_inverse(0 - x) * (0 - 1), atreal(x)) = L.real_diff_chain_atreal(i2, i3)
        for t in real:
            z1: 0 - t == -t = ring
            z2: log(0 - t) == log(-t) = by(z1)
        eq: Fn[real, real](lambda t: log(0 - t)) == (lambda t: log(-t)) = L.extension
        w1: 0 - x == -x = ring
        nz: ~(x == 0) = by(arith, x0)
        r: real_inverse(x) == power(x, -real(1)) = L.rpow_neg_one
        n: real_inverse(-x) == -real_inverse(x) = by(L.real_inv_neg)
        m1: (0 - 1) == -real(1) = ring
        q: (real_inverse(0 - x) * (0 - 1) == real_inverse(-x) * -real(1) == -real_inverse(x) * -real(1) == real_inverse(x) == power(x, -real(1))) = by((w1, m1), n, ring, r)
        d1: has_real_derivative(lambda x: log(0 - x), power(x, -real(1)), atreal(x)) = by(q, i4)
        d: has_real_derivative(lambda x: log(-x), power(x, -real(1)), atreal(x)) = by(eq, d1)
        dw: has_real_derivative(lambda x: log(-x), power(x, -real(1)), within(atreal(x), real_closed_interval(a, b))) = by(L.has_real_derivative_atreal_within, d)
    i: has_real_integral(lambda x: power(x, -real(1)), log(-b) - log(-a), real_closed_interval(a, b)) = by(L.real_fundamental_theorem_of_calculus, hab)
    u: real_integral(real_closed_interval(a, b), lambda x: power(x, -real(1))) == log(-b) - log(-a) = L.real_integral_unique(i)
    e: evalat(lambda x: log(-x), a, b) == log(-b) - log(-a) = L.evalat_def
    return by((u, e))


@theorem(theory="realintegral")
def real_integral_to_atn_evalat(a: real, b: real):
    given(hab=a <= b)
    show(real_integral(real_closed_interval(a, b), lambda x: power(1 + power(x, 2), -real(1))) == evalat(lambda x: atn(x), a, b))
    for x in real_closed_interval(a, b):
        cl: a <= x and x <= b = L.in_real_closed_interval
        c1: a <= x = L.conjD1(cl)
        c2: x <= b = L.conjD2(cl)
        i: has_real_derivative(atn, real_inverse(1 + power(x, 2)), atreal(x)) = L.has_real_derivative_atn
        r: real_inverse(1 + power(x, 2)) == power(1 + power(x, 2), -real(1)) = L.rpow_neg_one
        d: has_real_derivative(atn, power(1 + power(x, 2), -real(1)), atreal(x)) = by(r, i)
        dw: has_real_derivative(atn, power(1 + power(x, 2), -real(1)), within(atreal(x), real_closed_interval(a, b))) = by(L.has_real_derivative_atreal_within, d)
    i: has_real_integral(lambda x: power(1 + power(x, 2), -real(1)), atn(b) - atn(a), real_closed_interval(a, b)) = by(L.real_fundamental_theorem_of_calculus, hab)
    u: real_integral(real_closed_interval(a, b), lambda x: power(1 + power(x, 2), -real(1))) == atn(b) - atn(a) = L.real_integral_unique(i)
    e: evalat(lambda x: atn(x), a, b) == atn(b) - atn(a) = L.evalat_def
    return by((u, e))


@theorem(theory="realintegral")
def real_integral_to_tan_evalat(a: real, b: real):
    given(hab=a <= b, h=all(implies(x in real_closed_interval(a, b), ~(cos(x) == 0)) for x in real))
    show(real_integral(real_closed_interval(a, b), lambda x: power(cos(x), -real(2))) == evalat(lambda x: tan(x), a, b))
    for x in real_closed_interval(a, b):
        cl: a <= x and x <= b = L.in_real_closed_interval
        c1: a <= x = L.conjD1(cl)
        c2: x <= b = L.conjD2(cl)
        xi: x in real_closed_interval(a, b) = L.in_real_closed_interval
        nz: ~(cos(x) == 0) = h
        d0: has_real_derivative(tan, power(sec(x), 2), atreal(x)) = L.has_real_derivative_tan(nz)
        s1: sec(x) == 1 / cos(x) = by(L.sec_def)
        s2: 1 / cos(x) == 1 * real_inverse(cos(x)) == real_inverse(cos(x)) = by(L.real_divide_def, L.real_mul_lid)
        s3: sec(x) == real_inverse(cos(x)) = by((s1, s2))
        m: real_inverse(power(cos(x), 2)) == power(real_inverse(cos(x)), 2) = by(L.real_pow_inv)
        p1: power(cos(x), -real(2)) == real_inverse(power(cos(x), real(2))) = L.rpow_neg
        nn2: Suc(Suc(0)) == 2 = arith
        two: real(Suc(Suc(0))) == 2 = by(auto, nn2)
        rp: power(cos(x), real(Suc(Suc(0)))) == power(cos(x), Suc(Suc(0))) = by(L.rpow_pow)
        nt: Suc(Suc(0)) == 2 = arith
        p2: power(cos(x), real(2)) == power(cos(x), 2) = by((two, rp, nt))
        q: power(sec(x), 2) == power(cos(x), -real(2)) = by((s3, m, p1, p2))
        d: has_real_derivative(tan, power(cos(x), -real(2)), atreal(x)) = by(q, d0)
        dw: has_real_derivative(tan, power(cos(x), -real(2)), within(atreal(x), real_closed_interval(a, b))) = by(L.has_real_derivative_atreal_within, d)
    i: has_real_integral(lambda x: power(cos(x), -real(2)), tan(b) - tan(a), real_closed_interval(a, b)) = by(L.real_fundamental_theorem_of_calculus, hab)
    u: real_integral(real_closed_interval(a, b), lambda x: power(cos(x), -real(2))) == tan(b) - tan(a) = L.real_integral_unique(i)
    e: evalat(lambda x: tan(x), a, b) == tan(b) - tan(a) = L.evalat_def
    return by((u, e))


@theorem(theory="realintegral")
def real_integral_to_cot_evalat(a: real, b: real):
    given(hab=a <= b, h=all(implies(x in real_closed_interval(a, b), ~(sin(x) == 0)) for x in real))
    show(real_integral(real_closed_interval(a, b), lambda x: power(sin(x), -real(2))) == evalat(lambda x: -cot(x), a, b))
    for x in real_closed_interval(a, b):
        cl: a <= x and x <= b = L.in_real_closed_interval
        c1: a <= x = L.conjD1(cl)
        c2: x <= b = L.conjD2(cl)
        xi: x in real_closed_interval(a, b) = L.in_real_closed_interval
        nz: ~(sin(x) == 0) = h
        k: has_real_derivative(cot, -power(csc(x), 2), atreal(x)) = L.has_real_derivative_cot(nz)
        n: has_real_derivative(lambda x: -cot(x), --power(csc(x), 2), atreal(x)) = L.has_real_derivative_neg(k)
        nn: --power(csc(x), 2) == power(csc(x), 2) = ring
        d0: has_real_derivative(lambda x: -cot(x), power(csc(x), 2), atreal(x)) = by(nn, n)
        s1: csc(x) == 1 / sin(x) = by(L.csc_def)
        s2: 1 / sin(x) == 1 * real_inverse(sin(x)) == real_inverse(sin(x)) = by(L.real_divide_def, L.real_mul_lid)
        s3: csc(x) == real_inverse(sin(x)) = by((s1, s2))
        m: real_inverse(power(sin(x), 2)) == power(real_inverse(sin(x)), 2) = by(L.real_pow_inv)
        p1: power(sin(x), -real(2)) == real_inverse(power(sin(x), real(2))) = L.rpow_neg
        nn2: Suc(Suc(0)) == 2 = arith
        two: real(Suc(Suc(0))) == 2 = by(auto, nn2)
        rp: power(sin(x), real(Suc(Suc(0)))) == power(sin(x), Suc(Suc(0))) = by(L.rpow_pow)
        nt: Suc(Suc(0)) == 2 = arith
        p2: power(sin(x), real(2)) == power(sin(x), 2) = by((two, rp, nt))
        q: power(csc(x), 2) == power(sin(x), -real(2)) = by((s3, m, p1, p2))
        d: has_real_derivative(lambda x: -cot(x), power(sin(x), -real(2)), atreal(x)) = by(q, d0)
        dw: has_real_derivative(lambda x: -cot(x), power(sin(x), -real(2)), within(atreal(x), real_closed_interval(a, b))) = by(L.has_real_derivative_atreal_within, d)
    i: has_real_integral(lambda x: power(sin(x), -real(2)), -cot(b) - -cot(a), real_closed_interval(a, b)) = by(L.real_fundamental_theorem_of_calculus, hab)
    u: real_integral(real_closed_interval(a, b), lambda x: power(sin(x), -real(2))) == -cot(b) - -cot(a) = L.real_integral_unique(i)
    e: evalat(lambda x: -cot(x), a, b) == -cot(b) - -cot(a) = L.evalat_def
    return by((u, e))


@theorem(theory="realintegral")
def real_integral_inverse_pow_evalat_pos(a: real, b: real, n: nat):
    given(hab=a <= b, ha=0 < a, hn=1 < n)
    show(real_integral(real_closed_interval(a, b), lambda x: 1 / power(x, n)) == evalat(lambda x: 1 / (-(real(n) - 1) * power(x, n - 1)), a, b))
    for x in real_closed_interval(a, b):
        cl: a <= x and x <= b = L.in_real_closed_interval
        c1: a <= x = L.conjD1(cl)
        c2: x <= b = L.conjD2(cl)
        x0: 0 < x = by(linarith, ha, c1)
        xn: ~(x == 0) = by(arith, x0)
        ex: any(n == Suc(Suc(k)) for k in nat) = by(witness=n - 2)
        k = choose(ex)
        kd: n == Suc(Suc(k)) = auto
        e1: n - 1 == Suc(k) = by(arith, kd)
        e2: Suc(k) - 1 == k = arith
        r1: real(Suc(k)) == real(k) + 1 = by(L.real_of_nat_Suc)
        r2: real(Suc(Suc(k))) == real(Suc(k)) + 1 = by(L.real_of_nat_Suc)
        rn: real(n) == real(Suc(Suc(k))) = by(kd)
        m1: real(n) - 1 == real(k) + 1 = by(arith, rn, r2, r1)
        kz: 0 <= real(k) = by(auto)
        mz: ~(real(k) + 1 == 0) = by(arith, kz)
        y0: ~(power(x, k) == 0) = L.real_pow_nz(xn)
        sk: Suc(k) == k + 1 = arith
        pa: power(x, k + 1) == power(x, k) * power(x, 1) = by(L.real_pow_add)
        p1: power(x, 1) == x = by(L.real_pow_1)
        ps: power(x, Suc(k)) == power(x, k + 1) == power(x, k) * power(x, 1) == power(x, k) * x == x * power(x, k) = by(sk, pa, p1, ring)
        sk2: Suc(Suc(k)) == Suc(k) + 1 = arith
        pa2: power(x, Suc(k) + 1) == power(x, Suc(k)) * power(x, 1) = by(L.real_pow_add)
        pn: (power(x, n) == power(x, Suc(Suc(k))) == power(x, Suc(k) + 1) == power(x, Suc(k)) * power(x, 1) == power(x, Suc(k)) * x
            == x * power(x, Suc(k)) == x * (x * power(x, k))) = by(kd, sk2, pa2, p1, ring, ps)
        i1: has_real_derivative(lambda x: x, 1, atreal(x)) = L.has_real_derivative_id
        i2: has_real_derivative(lambda x: power(x, Suc(k)), real(Suc(k)) * power(x, Suc(k) - 1) * 1, atreal(x)) = L.has_real_derivative_pow_atreal(i1)
        i3: has_real_derivative(lambda x: -(real(k) + 1) * power(x, Suc(k)), -(real(k) + 1) * (real(Suc(k)) * power(x, Suc(k) - 1) * 1), atreal(x)) = L.has_real_derivative_lmul_atreal(i2)
        xk: ~(power(x, Suc(k)) == 0) = L.real_pow_nz(xn)
        g0: ~(-(real(k) + 1) == 0) = by(arith, mz)
        if -(real(k) + 1) * power(x, Suc(k)) == 0:
            zz: -(real(k) + 1) * power(x, Suc(k)) == 0
            dj: -(real(k) + 1) == 0 or power(x, Suc(k)) == 0 = by(L.real_entire, zz)
            f0: False = by(auto, dj, g0, xk)
        gn: ~(-(real(k) + 1) * power(x, Suc(k)) == 0) = L.negI
        i4: has_real_derivative(lambda x: real_inverse(-(real(k) + 1) * power(x, Suc(k))), -(-(real(k) + 1) * (real(Suc(k)) * power(x, Suc(k) - 1) * 1)) / power(-(real(k) + 1) * power(x, Suc(k)), 2), atreal(x)) = L.has_real_derivative_inv_atreal(i3, gn)
        # the value of the derivative is 1 / x ^ n
        gdef: any(g == -(real(k) + 1) * power(x, Suc(k)) for g in real) = by(witness=-(real(k) + 1) * power(x, Suc(k)))
        g = choose(gdef)
        gd: g == -(real(k) + 1) * power(x, Suc(k)) = auto
        gnz: ~(g == 0) = by(gd, gn)
        g2: ~(power(g, 2) == 0) = L.real_pow_nz(gnz)
        w: any(w == x * (x * power(x, k)) for w in real) = by(witness=x * (x * power(x, k)))
        z = choose(w)
        zd: z == x * (x * power(x, k)) = auto
        xy: ~(x * power(x, k) == 0) = by(ps, xk)
        if z == 0:
            z0: z == 0
            zz0: x * (x * power(x, k)) == 0 = by((zd, z0))
            dj2: x == 0 or x * power(x, k) == 0 = by(L.real_entire, zz0)
            f1: False = by(auto, dj2, xn, xy)
        znz: ~(z == 0) = L.negI
        v: (-(-(real(k) + 1) * (real(Suc(k)) * power(x, Suc(k) - 1) * 1)) == -(-(real(k) + 1) * ((real(k) + 1) * power(x, k) * 1))
            == (real(k) + 1) * (real(k) + 1) * power(x, k)) = by((r1, e2), ring)
        sq: power(g, 2) == g * g = by(L.real_pow_2)
        gz: ((real(k) + 1) * (real(k) + 1) * power(x, k) * z == (real(k) + 1) * (real(k) + 1) * power(x, k) * (x * (x * power(x, k)))
            == (-(real(k) + 1) * (x * power(x, k))) * (-(real(k) + 1) * (x * power(x, k))) == (-(real(k) + 1) * power(x, Suc(k))) * (-(real(k) + 1) * power(x, Suc(k)))
            == g * g == power(g, 2)) = by(zd, ring, ps, gd, sq)
        gi: real_inverse(power(g, 2)) * power(g, 2) == 1 = by(L.real_mul_linv, g2)
        uz: (real(k) + 1) * (real(k) + 1) * power(x, k) * real_inverse(power(g, 2)) * z == real_inverse(power(g, 2)) * ((real(k) + 1) * (real(k) + 1) * power(x, k) * z) == real_inverse(power(g, 2)) * power(g, 2) == 1 = by(ring, gz, gi)
        zi: real_inverse(z) * z == 1 = by(L.real_mul_linv, znz)
        u: any(u == (real(k) + 1) * (real(k) + 1) * power(x, k) * real_inverse(power(g, 2)) for u in real) = by(witness=(real(k) + 1) * (real(k) + 1) * power(x, k) * real_inverse(power(g, 2)))
        u = choose(u)
        ud: u == (real(k) + 1) * (real(k) + 1) * power(x, k) * real_inverse(power(g, 2)) = auto
        uz1: u * z == (real(k) + 1) * (real(k) + 1) * power(x, k) * real_inverse(power(g, 2)) * z == 1 = by(ud, uz)
        uu: u == u * 1 == u * (real_inverse(z) * z) == (u * z) * real_inverse(z) == 1 * real_inverse(z) == real_inverse(z) = by(ring, zi, ring, uz1, L.real_mul_lid)
        val: (-(-(real(k) + 1) * (real(Suc(k)) * power(x, Suc(k) - 1) * 1)) / power(-(real(k) + 1) * power(x, Suc(k)), 2) == (real(k) + 1) * (real(k) + 1) * power(x, k) / power(g, 2)
              == (real(k) + 1) * (real(k) + 1) * power(x, k) * real_inverse(power(g, 2)) == u == real_inverse(z) == 1 * real_inverse(z) == 1 / z == 1 / power(x, n)) = by((v, gd), L.real_divide_def, ud, uu, L.real_mul_lid, L.real_divide_def, (zd, pn))
        i5: has_real_derivative(lambda x: real_inverse(-(real(k) + 1) * power(x, Suc(k))), 1 / power(x, n), atreal(x)) = by(val, i4)
        for t in real:
            f1: real_inverse(-(real(k) + 1) * power(t, Suc(k))) == 1 / (-(real(n) - 1) * power(t, n - 1)) = by((m1, e1, L.real_divide_def, L.real_mul_lid))
        eqf: Fn[real, real](lambda t: real_inverse(-(real(k) + 1) * power(t, Suc(k)))) == (lambda t: 1 / (-(real(n) - 1) * power(t, n - 1))) = L.extension
        d: has_real_derivative(lambda x: 1 / (-(real(n) - 1) * power(x, n - 1)), 1 / power(x, n), atreal(x)) = by(eqf, i5)
        dw: has_real_derivative(lambda x: 1 / (-(real(n) - 1) * power(x, n - 1)), 1 / power(x, n), within(atreal(x), real_closed_interval(a, b))) = by(L.has_real_derivative_atreal_within, d)
    i: has_real_integral(lambda x: 1 / power(x, n), 1 / (-(real(n) - 1) * power(b, n - 1)) - 1 / (-(real(n) - 1) * power(a, n - 1)), real_closed_interval(a, b)) = by(L.real_fundamental_theorem_of_calculus, hab)
    u: real_integral(real_closed_interval(a, b), lambda x: 1 / power(x, n)) == 1 / (-(real(n) - 1) * power(b, n - 1)) - 1 / (-(real(n) - 1) * power(a, n - 1)) = L.real_integral_unique(i)
    e: evalat(lambda x: 1 / (-(real(n) - 1) * power(x, n - 1)), a, b) == 1 / (-(real(n) - 1) * power(b, n - 1)) - 1 / (-(real(n) - 1) * power(a, n - 1)) = L.evalat_def
    return by((u, e))


@theorem(theory="realintegral")
def real_integral_real_pow_evalat_from_0(a: real, b: real, p: real):
    given(hab=a <= b, ha=0 <= a, hp=-1 < p)
    show(real_integral(real_closed_interval(a, b), lambda x: power(x, p)) == evalat(lambda x: power(x, p + 1) / (p + 1), a, b))
    nz: ~(p + 1 == 0) = by(arith, hp)
    p1: 0 <= p + 1 = by(linarith, hp)
    h0: implies(0 in real_closed_interval(a, b), 0 <= p + 1) = by(auto, p1)
    cp: real_continuous_on(lambda x: power(x, p + 1), real_closed_interval(a, b)) = L.real_continuous_on_rpow(h0)
    ck: real_continuous_on(lambda x: p + 1, real_closed_interval(a, b)) = L.real_continuous_on_const
    cn: all(implies(x in real_closed_interval(a, b), ~(p + 1 == 0)) for x in real) = by(auto, nz)
    c: real_continuous_on(lambda x: power(x, p + 1) / (p + 1), real_closed_interval(a, b)) = L.real_continuous_on_div(cp, ck, cn)
    ca: countable({a}) = L.countable_sing
    for x in real:
        if x in real_open_interval(a, b) - {a}:
            w: x in real_open_interval(a, b) and ~(x in {a}) = L.member_diff
            w1: x in real_open_interval(a, b) = L.conjD1(w)
            o: a < x and x < b = L.in_real_open_interval
            x0: 0 < x = by(arith, o, ha)
            i2: has_real_derivative(lambda x: power(x, p + 1), (p + 1) * power(x, p + 1 - 1), atreal(x)) = L.has_real_derivative_rpow(x0)
            i3: has_real_derivative(lambda x: power(x, p + 1) / (p + 1), (p + 1) * power(x, p + 1 - 1) / (p + 1), atreal(x)) = L.has_real_derivative_cdiv_atreal(i2)
            k: p + 1 - 1 == p = ring
            linv: real_inverse(p + 1) * (p + 1) == 1 = by(L.real_mul_linv, nz)
            inv: (p + 1) * real_inverse(p + 1) == real_inverse(p + 1) * (p + 1) == 1 = by(ring, linv)
            q: ((p + 1) * power(x, p + 1 - 1) / (p + 1) == (p + 1) * power(x, p) * real_inverse(p + 1)
                == power(x, p) * ((p + 1) * real_inverse(p + 1)) == power(x, p) * 1 == power(x, p)) = by((k, L.real_divide_def), ring, inv, L.real_mul_rid)
            d: has_real_derivative(lambda x: power(x, p + 1) / (p + 1), power(x, p), atreal(x)) = by(q, i3)
    i: has_real_integral(lambda x: power(x, p), power(b, p + 1) / (p + 1) - power(a, p + 1) / (p + 1), real_closed_interval(a, b)) = by(L.real_fundamental_theorem_of_calculus_interior_strong, ca, hab, c)
    u: real_integral(real_closed_interval(a, b), lambda x: power(x, p)) == power(b, p + 1) / (p + 1) - power(a, p + 1) / (p + 1) = L.real_integral_unique(i)
    e: evalat(lambda x: power(x, p + 1) / (p + 1), a, b) == power(b, p + 1) / (p + 1) - power(a, p + 1) / (p + 1) = L.evalat_def
    return by((u, e))


@theorem(theory="realintegral")
def real_integral_eq_closed_interval(a: real, b: real, f: Fn[real, real], g: Fn[real, real]):
    given(hab=a <= b, h=all(implies(x in real_open_interval(a, b), f(x) == g(x)) for x in real))
    show(real_integral(real_closed_interval(a, b), lambda x: f(x)) == real_integral(real_closed_interval(a, b), lambda x: g(x)))
    ng: real_negligible(real_closed_interval(a, b) - real_open_interval(a, b)) = L.real_integrable_frontier_interval
    for x in real:
        if x in real_closed_interval(a, b) - (real_closed_interval(a, b) - real_open_interval(a, b)):
            w: x in real_closed_interval(a, b) and ~(x in real_closed_interval(a, b) - real_open_interval(a, b)) = by(auto, L.member_diff)
            c: x in real_closed_interval(a, b) = L.conjD1(w)
            nd: ~(x in real_closed_interval(a, b) - real_open_interval(a, b)) = L.conjD2(w)
            m: (x in real_closed_interval(a, b) - real_open_interval(a, b)) == (x in real_closed_interval(a, b) and ~(x in real_open_interval(a, b))) = L.member_diff
            o2: x in real_open_interval(a, b) = by(auto, m, nd, c)
            e: f(x) == g(x) = h
            e2: g(x) == f(x) = by(auto, e)
    return L.real_integral_spike(ng)


# ---------------------------------------------------------------------------
# Quotients, negligible and measurable finite unions, indefinite integrals
# ---------------------------------------------------------------------------

@theorem(theory="realintegral")
def real_integral_div(f: Fn[real, real], s: Set[real], c: real):
    given(h=real_integrable_on(f, s), hc=~(c == 0))
    show(real_integral(s, lambda x: f(x) / c) == 1 / c * real_integral(s, f))
    m: real_integral(s, lambda x: (1 / c) * f(x)) == (1 / c) * real_integral(s, lambda x: f(x)) = L.real_integral_lmul(h)
    for x in real:
        e: f(x) / c == f(x) * real_inverse(c) == (1 * real_inverse(c)) * f(x) == (1 / c) * f(x) = by(L.real_divide_def, ring, L.real_divide_def)
    fe: Fn[real, real](lambda x: f(x) / c) == (lambda x: (1 / c) * f(x)) = L.extension
    eta: Fn[real, real](lambda x: f(x)) == f = L.extension
    return by(fe, m, eta)


@theorem(theory="realintegral")
def real_negligible_unions(s: Set[Set[real]]):
    given(hf=finite(s), h=all(implies(t in s, real_negligible(t)) for t in real_sets))
    show(real_negligible(Union(s)))
    u: Union(Set[Set[real]]()) == Set[real]() = L.Union_empty
    n: real_negligible(Set[real]()) = L.real_negligible_empty
    b0: real_negligible(Union(Set[Set[real]]())) = by(u, n)
    for x in real_sets:
        for r in type(s):
            if implies(all(implies(t in r, real_negligible(t)) for t in real_sets), real_negligible(Union(r))):
                if ~(x in r):
                    if finite(r):
                        if all(implies(t in insert(x, r), real_negligible(t)) for t in real_sets):
                            xi: x in insert(x, r) = auto
                            nx1: real_negligible(x) = auto
                            for t in real_sets:
                                if t in r:
                                    ti: t in insert(x, r) = auto
                                    nt: real_negligible(t) = auto
                            al: all(implies(t in r, real_negligible(t)) for t in real_sets) = auto
                            nr: real_negligible(Union(r)) = auto
                            nu: real_negligible(x | Union(r)) = L.real_negligible_union(nx1, nr)
                            ue: Union(insert(x, r)) == x | Union(r) = L.Union_insert
                            res: real_negligible(Union(insert(x, r))) = by(ue, nu)
    k: implies(all(implies(t in s, real_negligible(t)) for t in real_sets), real_negligible(Union(s))) = induct(L.finite_induct_strong, s)
    return by(auto, k, h)


@theorem(theory="realintegral")
def real_negligible_on_interval(s: Set[real]):
    show(real_negligible(s) == all(all(real_negligible(s & real_closed_interval(a, b)) for b in real) for a in real))
    if real_negligible(s):
        for a in real:
            for b in real:
                o: real_negligible(s) or real_negligible(real_closed_interval(a, b)) = auto
                r: real_negligible(s & real_closed_interval(a, b)) = L.real_negligible_inter(o)
    if all(all(real_negligible(s & real_closed_interval(a, b)) for b in real) for a in real):
        h: all(all(real_negligible(s & real_closed_interval(a, b)) for b in real) for a in real)
        for a in real:
            for b in real:
                n: real_negligible(s & real_closed_interval(a, b)) = h
                d: all(all(has_real_integral(indicator(s & real_closed_interval(a, b)), 0, real_closed_interval(c, e)) for e in real) for c in real) = by(L.real_negligible_def, n)
                i1: has_real_integral(indicator(s & real_closed_interval(a, b)), 0, real_closed_interval(a, b)) = d
                for x in real:
                    if x in real_closed_interval(a, b):
                        m: (x in s & real_closed_interval(a, b)) == (x in s and x in real_closed_interval(a, b)) = L.member_inter_iff
                        if x in s:
                            yi: x in s & real_closed_interval(a, b) = by(auto, m)
                            e1: indicator(s & real_closed_interval(a, b))(x) == 1 = by(L.indicator_def, L.if_P1)
                            e2: indicator(s)(x) == 1 = by(L.indicator_def, L.if_P1)
                            eq: indicator(s & real_closed_interval(a, b))(x) == indicator(s)(x) = by(auto, e1, e2)
                        else:
                            nxs: ~(x in s)
                            no: ~(x in s & real_closed_interval(a, b)) = by(blast, m, nxs)
                            e3: indicator(s & real_closed_interval(a, b))(x) == 0 = by(L.indicator_def, L.if_not_P1)
                            e4: indicator(s)(x) == 0 = by(L.indicator_def, L.if_not_P1)
                            eq: indicator(s & real_closed_interval(a, b))(x) == indicator(s)(x) = by(auto, e3, e4)
                al: all(implies(x in real_closed_interval(a, b), indicator(s & real_closed_interval(a, b))(x) == indicator(s)(x)) for x in real) = auto
                i2: has_real_integral(indicator(s), 0, real_closed_interval(a, b)) = L.has_real_integral_eq(al, i1)
        al2: all(all(has_real_integral(indicator(s), 0, real_closed_interval(a, b)) for b in real) for a in real) = auto
        r2: real_negligible(s) = by(L.real_negligible_def, al2)
    return L.iffI


@theorem(theory="realintegral")
def real_indefinite_integral_continuous_right(a: real, b: real, f: Fn[real, real]):
    given(h=real_continuous_on(f, real_closed_interval(a, b)))
    show(real_continuous_on(lambda x: real_integral(real_closed_interval(a, x), f), real_closed_interval(a, b)))
    d: all(implies(x in real_closed_interval(a, b), has_real_derivative(lambda u: real_integral(real_closed_interval(a, u), f), f(x), within(atreal(x), real_closed_interval(a, b)))) for x in real) = L.real_integral_has_real_derivative(h)
    for x in real:
        if x in real_closed_interval(a, b):
            dx: has_real_derivative(lambda u: real_integral(real_closed_interval(a, u), f), f(x), within(atreal(x), real_closed_interval(a, b))) = d
            e: any(has_real_derivative(lambda u: real_integral(real_closed_interval(a, u), f), f1, within(atreal(x), real_closed_interval(a, b))) for f1 in real) = by(witness=f(x))
    don: real_differentiable_on(lambda u: real_integral(real_closed_interval(a, u), f), real_closed_interval(a, b)) = by(L.real_differentiable_on_def)
    return L.real_differentiable_on_imp_real_continuous_on(don)


@theorem(theory="realintegral")
def real_indefinite_integral_continuous_left(a: real, b: real, f: Fn[real, real]):
    given(h=real_continuous_on(f, real_closed_interval(a, b)))
    show(real_continuous_on(lambda x: real_integral(real_closed_interval(x, b), f), real_closed_interval(a, b)))
    r: real_continuous_on(lambda x: real_integral(real_closed_interval(a, x), f), real_closed_interval(a, b)) = L.real_indefinite_integral_continuous_right(h)
    k: real_continuous_on(lambda x: real_integral(real_closed_interval(a, b), f), real_closed_interval(a, b)) = L.real_continuous_on_const
    s: real_continuous_on(lambda x: real_integral(real_closed_interval(a, b), f) - real_integral(real_closed_interval(a, x), f), real_closed_interval(a, b)) = L.real_continuous_on_sub(k, r)
    fi: real_integrable_on(f, real_closed_interval(a, b)) = L.real_integrable_continuous(h)
    for x in real:
        if x in real_closed_interval(a, b):
            cl: a <= x and x <= b = by(L.in_real_closed_interval)
            c1: a <= x = L.conjD1(cl)
            c2: x <= b = L.conjD2(cl)
            com: real_integral(real_closed_interval(a, x), f) + real_integral(real_closed_interval(x, b), f) == real_integral(real_closed_interval(a, b), f) = L.real_integral_combine(c1, c2, fi)
            e: real_integral(real_closed_interval(a, b), f) - real_integral(real_closed_interval(a, x), f) == real_integral(real_closed_interval(x, b), f) = by(linarith, com)
    al: all(implies(x in real_closed_interval(a, b), real_integral(real_closed_interval(a, b), f) - real_integral(real_closed_interval(a, x), f) == real_integral(real_closed_interval(x, b), f)) for x in real) = auto
    return L.real_continuous_on_eq(al, s)


@theorem(theory="realintegral")
def has_real_derivative_zero_uniqe_strong_interval(a: real, b: real, f: Fn[real, real], s: Set[real], y: real):
    given(hc=countable(s), hco=real_continuous_on(f, real_closed_interval(a, b)), fa=f(a) == y, hd=all(implies(x in real_closed_interval(a, b) - s, has_real_derivative(f, 0, within(atreal(x), real_closed_interval(a, b)))) for x in real))
    show(all(implies(x in real_closed_interval(a, b), f(x) == y) for x in real))
    for x in real:
        if x in real_closed_interval(a, b):
            cl: a <= x and x <= b = by(L.in_real_closed_interval)
            c1: a <= x = L.conjD1(cl)
            c2: x <= b = L.conjD2(cl)
            for t in real:
                if t in real_closed_interval(a, x):
                    q: a <= t and t <= x = by(L.in_real_closed_interval)
                    q1: a <= t = L.conjD1(q)
                    q2: t <= x = L.conjD2(q)
                    tb: t <= b = by(linarith, q2, c2)
                    ti: (t in real_closed_interval(a, b)) == (a <= t and t <= b) = L.in_real_closed_interval
                    tc: a <= t and t <= b = L.conjI(q1, tb)
                    r: t in real_closed_interval(a, b) = by(auto, ti, tc)
            sub: real_closed_interval(a, x) <= real_closed_interval(a, b) = L.subsetI
            coax: real_continuous_on(f, real_closed_interval(a, x)) = L.real_continuous_on_subset(hco, sub)
            for t in real:
                if t in real_open_interval(a, x) - s:
                    w: t in real_open_interval(a, x) and ~(t in s) = by(L.member_diff)
                    w1: t in real_open_interval(a, x) = L.conjD1(w)
                    w2: ~(t in s) = L.conjD2(w)
                    o: a < t and t < x = by(L.in_real_open_interval, w1)
                    o1: a < t = L.conjD1(o)
                    o2: t < x = L.conjD2(o)
                    tb1: a <= t = by(linarith, o1)
                    tb2: t <= b = by(linarith, o2, c2)
                    ti2: (t in real_closed_interval(a, b)) == (a <= t and t <= b) = L.in_real_closed_interval
                    tc2: a <= t and t <= b = L.conjI(tb1, tb2)
                    tin: t in real_closed_interval(a, b) = by(auto, ti2, tc2)
                    md: (t in real_closed_interval(a, b) - s) == (t in real_closed_interval(a, b) and ~(t in s)) = L.member_diff
                    tds: t in real_closed_interval(a, b) - s = by(auto, md, tin, w2)
                    dw: has_real_derivative(f, 0, within(atreal(t), real_closed_interval(a, b))) = hd
                    for z in real:
                        if z in real_open_interval(a, x):
                            oz: a < z and z < x = by(L.in_real_open_interval)
                            oz1: a < z = L.conjD1(oz)
                            oz2: z < x = L.conjD2(oz)
                            za: a <= z = by(linarith, oz1)
                            zb: z <= b = by(linarith, oz2, c2)
                            tiz: (z in real_closed_interval(a, b)) == (a <= z and z <= b) = L.in_real_closed_interval
                            tcz: a <= z and z <= b = L.conjI(za, zb)
                            zin: z in real_closed_interval(a, b) = by(auto, tiz, tcz)
                    sub2: real_open_interval(a, x) <= real_closed_interval(a, b) = L.subsetI
                    dw2: has_real_derivative(f, 0, within(atreal(t), real_open_interval(a, x))) = L.has_real_derivative_within_subset(dw, sub2)
                    op: real_open(real_open_interval(a, x)) = L.real_open_real_interval
                    dat: has_real_derivative(f, 0, atreal(t)) = by(L.has_real_derivative_within_real_open, w1, op, dw2)
            alld: all(implies(t in real_open_interval(a, x) - s, has_real_derivative(f, Fn[real, real](lambda u: real(0))(t), atreal(t))) for t in real) = auto
            i: has_real_integral(lambda u: real(0), f(x) - f(a), real_closed_interval(a, x)) = by(L.real_fundamental_theorem_of_calculus_interior_strong, hc, c1, coax, alld)
            z: has_real_integral(lambda u: real(0), 0, real_closed_interval(a, x)) = L.has_real_integral_0
            u: f(x) - f(a) == 0 = L.has_real_integral_unique(i, z)
            res: f(x) == y = by(linarith, u, fa)


@theorem(theory="realintegral")
def has_real_derivative_zero_uniqe_strong_convex(s: Set[real], k: Set[real], f: Fn[real, real], c: real, y: real):
    given(hi=is_realinterval(s), hk=countable(k), hco=real_continuous_on(f, s), hcs=c in s, fc=f(c) == y, hd=all(implies(x in s - k, has_real_derivative(f, 0, within(atreal(x), s))) for x in real))
    show(all(implies(x in s, f(x) == y) for x in real))
    dd: all(all(all(implies(a in s, implies(b in s, implies(a <= c0, implies(c0 <= b, c0 in s)))) for c0 in real) for b in real) for a in real) = by(L.is_realinterval_def, hi)
    for x in real:
        if x in s:
            if c <= x:
                al: c in s and (x in s and (c <= x and ((c == c and x == x) or (c == x and x == c)))) = auto
                w1: any(c in s and (b in s and (c <= b and ((c == c and b == x) or (c == x and b == c)))) for b in real) = by(witness=x)
                r1: any(any(a in s and (b in s and (a <= b and ((a == c and b == x) or (a == x and b == c)))) for b in real) for a in real) = by(witness=c)
            else:
                xc: x <= c = by(arith, ~(c <= x))
                al2: x in s and (c in s and (x <= c and ((x == c and c == x) or (x == x and c == c)))) = auto
                w2: any(x in s and (b in s and (x <= b and ((x == c and b == x) or (x == x and b == c)))) for b in real) = by(witness=c)
                r2: any(any(a in s and (b in s and (a <= b and ((a == c and b == x) or (a == x and b == c)))) for b in real) for a in real) = by(witness=x)
            ex: any(any(a in s and (b in s and (a <= b and ((a == c and b == x) or (a == x and b == c)))) for b in real) for a in real) = auto
            a = choose(ex)
            exb: any(a in s and (b in s and (a <= b and ((a == c and b == x) or (a == x and b == c)))) for b in real) = auto
            b = choose(exb)
            ha: a in s = auto
            hb: b in s = auto
            ab: a <= b = auto
            ends: (a == c and b == x) or (a == x and b == c) = auto
            for t in real:
                if t in real_closed_interval(a, b):
                    q: a <= t and t <= b = by(L.in_real_closed_interval)
                    q1: a <= t = L.conjD1(q)
                    q2: t <= b = L.conjD2(q)
                    r: t in s = dd
            sub: real_closed_interval(a, b) <= s = L.subsetI
            co: real_continuous_on(f, real_closed_interval(a, b)) = L.real_continuous_on_subset(hco, sub)
            for t in real:
                if t in real_closed_interval(a, b) - k:
                    w: t in real_closed_interval(a, b) and ~(t in k) = by(L.member_diff)
                    w1t: t in real_closed_interval(a, b) = L.conjD1(w)
                    w2t: ~(t in k) = L.conjD2(w)
                    ts: t in s = L.subsetE(sub)
                    md: (t in s - k) == (t in s and ~(t in k)) = L.member_diff
                    tds: t in s - k = by(auto, md, ts, w2t)
                    dw: has_real_derivative(f, 0, within(atreal(t), s)) = hd
                    dw2: has_real_derivative(f, 0, within(atreal(t), real_closed_interval(a, b))) = L.has_real_derivative_within_subset(dw, sub)
            alld: all(implies(t in real_closed_interval(a, b) - k, has_real_derivative(f, 0, within(atreal(t), real_closed_interval(a, b)))) for t in real) = auto
            faa: f(a) == f(a) = auto
            res0: all(implies(t in real_closed_interval(a, b), f(t) == f(a)) for t in real) = L.has_real_derivative_zero_uniqe_strong_interval(hk, co, faa, alld)
            ai: (a in real_closed_interval(a, b)) == (a <= a and a <= b) = L.in_real_closed_interval
            bi: (b in real_closed_interval(a, b)) == (a <= b and b <= b) = L.in_real_closed_interval
            aa: a <= a = linarith
            bb: b <= b = linarith
            aij: a <= a and a <= b = L.conjI(aa, ab)
            bij: a <= b and b <= b = L.conjI(ab, bb)
            ain: a in real_closed_interval(a, b) = by(auto, ai, aij)
            bin: b in real_closed_interval(a, b) = by(auto, bi, bij)
            fb: f(b) == f(a) = res0
            if a == c and b == x:
                h1: a == c and b == x
                ac: a == c = L.conjD1(h1)
                bx: b == x = L.conjD2(h1)
                res: f(x) == y = by(fb, ac, bx, fc)
            else:
                nh: ~(a == c and b == x)
                h2: a == x and b == c = by(blast, ends, nh)
                ax: a == x = L.conjD1(h2)
                bc: b == c = L.conjD2(h2)
                res2: f(x) == y = by(fb, ax, bc, fc)


@theorem(theory="realintegral")
def has_real_derivative_indefinite_integral(a: real, b: real, f: Fn[real, real]):
    given(h=real_continuous_on(f, real_closed_interval(a, b)))
    show(any(real_negligible(k) and all(implies(x in real_closed_interval(a, b) - k, has_real_derivative(lambda x1: real_integral(real_closed_interval(a, x1), f), f(x), within(atreal(x), real_closed_interval(a, b)))) for x in real) for k in real_sets))
    n: real_negligible(Set[real]()) = L.real_negligible_empty
    d: all(implies(x in real_closed_interval(a, b), has_real_derivative(lambda u: real_integral(real_closed_interval(a, u), f), f(x), within(atreal(x), real_closed_interval(a, b)))) for x in real) = L.real_integral_has_real_derivative(h)
    for x in real:
        if x in real_closed_interval(a, b) - Set[real]():
            w: x in real_closed_interval(a, b) and ~(x in Set[real]()) = by(L.member_diff)
            w1: x in real_closed_interval(a, b) = L.conjD1(w)
            dx: has_real_derivative(lambda x1: real_integral(real_closed_interval(a, x1), f), f(x), within(atreal(x), real_closed_interval(a, b))) = d
    al = L.conjI(n, all(implies(x in real_closed_interval(a, b) - Set[real](), has_real_derivative(lambda x1: real_integral(real_closed_interval(a, x1), f), f(x), within(atreal(x), real_closed_interval(a, b)))) for x in real))
    return by(witness=Set[real]())


# ---------------------------------------------------------------------------
# Negligible intervals and open sets, outer and inner measure
# ---------------------------------------------------------------------------

@theorem(theory="realintegral")
def real_negligible_real_interval2(a: real, b: real):
    show(real_negligible(real_open_interval(a, b)) == (real_open_interval(a, b) == Set[real]()))
    k: real_negligible(real_closed_interval(a, b)) == (real_open_interval(a, b) == Set[real]()) = L.real_negligible_real_interval1
    nf: real_negligible(real_closed_interval(a, b) - real_open_interval(a, b)) = L.real_integrable_frontier_interval
    for x in real:
        m: (x in real_closed_interval(a, b) - real_open_interval(a, b)) == (x in real_closed_interval(a, b) and ~(x in real_open_interval(a, b))) = L.member_diff
        u: (x in real_open_interval(a, b) | (real_closed_interval(a, b) - real_open_interval(a, b))) == (x in real_open_interval(a, b) or x in real_closed_interval(a, b) - real_open_interval(a, b)) = L.member_union_iff
        o: (x in real_open_interval(a, b)) == (a < x and x < b) = L.in_real_open_interval
        c: (x in real_closed_interval(a, b)) == (a <= x and x <= b) = L.in_real_closed_interval
        if x in real_open_interval(a, b):
            h: x in real_open_interval(a, b)
            oc: a < x and x < b = by(auto, o, h)
            o1: a < x = L.conjD1(oc)
            o2: x < b = L.conjD2(oc)
            l1: a <= x = by(linarith, o1)
            l2: x <= b = by(linarith, o2)
            cc: a <= x and x <= b = L.conjI(l1, l2)
            xc: x in real_closed_interval(a, b) = by(auto, c, cc)
    if real_negligible(real_open_interval(a, b)):
        nu: real_negligible(real_open_interval(a, b) | (real_closed_interval(a, b) - real_open_interval(a, b))) = L.real_negligible_union(real_negligible(real_open_interval(a, b)), nf)
        for x in real:
            if x in real_closed_interval(a, b):
                xc: x in real_closed_interval(a, b)
                um: (x in real_open_interval(a, b) | (real_closed_interval(a, b) - real_open_interval(a, b))) == (x in real_open_interval(a, b) or x in real_closed_interval(a, b) - real_open_interval(a, b)) = L.member_union_iff
                dm: (x in real_closed_interval(a, b) - real_open_interval(a, b)) == (x in real_closed_interval(a, b) and ~(x in real_open_interval(a, b))) = L.member_diff
                r: x in real_open_interval(a, b) | (real_closed_interval(a, b) - real_open_interval(a, b)) = by(blast, um, dm, xc)
        sb: real_closed_interval(a, b) <= real_open_interval(a, b) | (real_closed_interval(a, b) - real_open_interval(a, b)) = L.subsetI
        nc: real_negligible(real_closed_interval(a, b)) = L.real_negligible_subset(nu, sb)
        r1: real_open_interval(a, b) == Set[real]() = by(auto, k, nc)
    if real_open_interval(a, b) == Set[real]():
        nc2: real_negligible(real_closed_interval(a, b)) = by(auto, k, real_open_interval(a, b) == Set[real]())
        ne: real_negligible(Set[real]()) = L.real_negligible_empty
        r2: real_negligible(real_open_interval(a, b)) = by(real_open_interval(a, b) == Set[real](), ne)
    return L.iffI


@theorem(theory="realintegral")
def real_open_not_real_negligible(s: Set[real]):
    given(ho=real_open(s), hn=~(s == Set[real]()))
    show(~(real_negligible(s)))
    if real_negligible(s):
        neg: real_negligible(s)
        if ~any(y in s for y in real):
            none: ~any(y in s for y in real)
            for y in real:
                if y in s:
                    e9: any(t in s for t in real) = by(witness=y)
                    bad9: False = by(auto, e9, none)
                ny: ~(y in s) = L.negI
                em: (y in Set[real]()) == False = L.member_empty_simp
                w9: (y in s) == (y in Set[real]()) = by(auto, ny, em)
            se: s == Set[real]() = L.member_ext
            bad10: False = by(auto, se, hn)
        ex: any(y in s for y in real) = auto
        x = choose(ex)
        xs: x in s = auto
        op: all(implies(y in s, any(0 < e and all(implies(abs(z - y) < e, z in s) for z in real) for e in real)) for y in real) = by(L.real_open_def, ho)
        ee: any(0 < e and all(implies(abs(z - x) < e, z in s) for z in real) for e in real) = op
        e = choose(ee)
        e0: 0 < e = auto
        eh: all(implies(abs(z - x) < e, z in s) for z in real) = auto
        for z in real:
            if z in real_open_interval(x - e, x + e):
                o: x - e < z and z < x + e = by(L.in_real_open_interval)
                o1: x - e < z = L.conjD1(o)
                o2: z < x + e = L.conjD2(o)
                d: abs(z - x) < e = by(arith, o1, o2)
                zs: z in s = eh
        sb: real_open_interval(x - e, x + e) <= s = L.subsetI
        ni: real_negligible(real_open_interval(x - e, x + e)) = L.real_negligible_subset(neg, sb)
        em2: real_open_interval(x - e, x + e) == Set[real]() = by(L.real_negligible_real_interval2, ni)
        m: (x in real_open_interval(x - e, x + e)) == (x - e < x and x < x + e) = L.in_real_open_interval
        l1: x - e < x = by(linarith, e0)
        l2: x < x + e = by(linarith, e0)
        cj: x - e < x and x < x + e = L.conjI(l1, l2)
        xin: x in real_open_interval(x - e, x + e) = by(auto, m, cj)
        xem: x in Set[real]() = by(em2, xin)
        nem: (x in Set[real]()) == False = L.member_empty_simp
        bad: False = by(auto, xem, nem)
    return L.negI


@theorem(theory="realintegral")
def real_measurable_unions(f: Set[Set[real]]):
    given(hf=finite(f), h=all(implies(s in f, real_measurable(s)) for s in real_sets))
    show(real_measurable(Union(f)))
    u: Union(Set[Set[real]]()) == Set[real]() = L.Union_empty
    n: real_measurable(Set[real]()) = L.real_measurable_empty
    b0: real_measurable(Union(Set[Set[real]]())) = by(u, n)
    for x in real_sets:
        for r in type(f):
            if implies(all(implies(t in r, real_measurable(t)) for t in real_sets), real_measurable(Union(r))):
                if ~(x in r):
                    if finite(r):
                        if all(implies(t in insert(x, r), real_measurable(t)) for t in real_sets):
                            xi: x in insert(x, r) = auto
                            nx1: real_measurable(x) = auto
                            for t in real_sets:
                                if t in r:
                                    ti: t in insert(x, r) = auto
                                    nt: real_measurable(t) = auto
                            al: all(implies(t in r, real_measurable(t)) for t in real_sets) = auto
                            nr: real_measurable(Union(r)) = auto
                            nu: real_measurable(x | Union(r)) = L.real_measurable_union(nx1, nr)
                            ue: Union(insert(x, r)) == x | Union(r) = L.Union_insert
                            res: real_measurable(Union(insert(x, r))) = by(ue, nu)
    k: implies(all(implies(t in f, real_measurable(t)) for t in real_sets), real_measurable(Union(f))) = induct(L.finite_induct_strong, f)
    return by(auto, k, h)


@theorem(theory="realintegral")
def has_real_measure_diff_real_negligible_eq(s: Set[real], t: Set[real], m: real):
    given(h=real_negligible(t))
    show(has_real_measure(s - t, m) == has_real_measure(s, m))
    if has_real_measure(s - t, m):
        o: real_negligible(s) or real_negligible(t) = auto
        n: real_negligible(s & t) = L.real_negligible_inter(o)
        u: has_real_measure((s - t) | (s & t), m) = L.has_real_measure_union_real_negligible(has_real_measure(s - t, m), n)
        for x in real:
            a: (x in (s - t) | (s & t)) == (x in s - t or x in s & t) = L.member_union_iff
            b: (x in s - t) == (x in s and ~(x in t)) = L.member_diff
            c: (x in s & t) == (x in s and x in t) = L.member_inter_iff
            d: (x in (s - t) | (s & t)) == (x in s) = by(blast, a, b, c)
        e: (s - t) | (s & t) == s = L.member_ext
        r1: has_real_measure(s, m) = by(e, u)
    if has_real_measure(s, m):
        r2: has_real_measure(s - t, m) = L.has_real_measure_diff_real_negligible(has_real_measure(s, m), h)
    return L.iffI


@theorem(theory="realintegral")
def real_negligible_outer(s: Set[real]):
    show(real_negligible(s) == all(implies(0 < e, any(s <= t and (real_measurable(t) and real_measure(t) < e) for t in real_sets)) for e in real))
    if real_negligible(s):
        m0: has_real_measure(s, 0) = by(L.has_real_measure_0)
        k: real_measurable(s) and real_measure(s) == 0 = by(L.has_real_measure_real_measurable_real_measure, m0)
        k1: real_measurable(s) = L.conjD1(k)
        k2: real_measure(s) == 0 = L.conjD2(k)
        for e in real:
            if 0 < e:
                lt: real_measure(s) < e = by(arith, k2, 0 < e)
                sr: s <= s = L.subset_refl
                al = L.conjI(sr, L.conjI(k1, lt))
                w: any(s <= t and (real_measurable(t) and real_measure(t) < e) for t in real_sets) = by(witness=s)
    if all(implies(0 < e, any(s <= t and (real_measurable(t) and real_measure(t) < e) for t in real_sets)) for e in real):
        h: all(implies(0 < e, any(s <= t and (real_measurable(t) and real_measure(t) < e) for t in real_sets)) for e in real)
        for e in real:
            if 0 < e:
                ex: any(s <= t and (real_measurable(t) and real_measure(t) < e) for t in real_sets) = h
                t = choose(ex)
                st: s <= t = auto
                tm: real_measurable(t) = auto
                tl: real_measure(t) < e = auto
                i0: has_real_integral(lambda x: real(0), real(0), Set[real].univ) = L.has_real_integral_0
                hm: has_real_measure(t, real_measure(t)) = by(L.has_real_measure_mesure, tm)
                i1: has_real_integral(lambda x: real(1) if x in t else real(0), real_measure(t), Set[real].univ) = by(L.has_real_measure, hm)
                pos: 0 <= real_measure(t) = L.real_measure_pos_le(tm)
                ab: abs(0 - real_measure(t)) < e = by(arith, pos, tl)
                for x in real:
                    if x in Set[real].univ:
                        if x in s:
                            xt: x in t = L.subsetE(st)
                            p1: (real(1) if x in s else real(0)) == 1 = L.if_P1
                            p2: (real(1) if x in t else real(0)) == 1 = L.if_P1
                            r: real(0) <= (real(1) if x in s else real(0)) and (real(1) if x in s else real(0)) <= (real(1) if x in t else real(0)) = by(auto, p1, p2)
                        else:
                            q1: (real(1) if x in s else real(0)) == 0 = L.if_not_P1
                            if x in t:
                                q2: (real(1) if x in t else real(0)) == 1 = L.if_P1
                                r: real(0) <= (real(1) if x in s else real(0)) and (real(1) if x in s else real(0)) <= (real(1) if x in t else real(0)) = by(auto, q1, q2)
                            else:
                                q3: (real(1) if x in t else real(0)) == 0 = L.if_not_P1
                                r: real(0) <= (real(1) if x in s else real(0)) and (real(1) if x in s else real(0)) <= (real(1) if x in t else real(0)) = by(auto, q1, q3)
                cmp: all(implies(x in Set[real].univ, real(0) <= (real(1) if x in s else real(0)) and (real(1) if x in s else real(0)) <= (real(1) if x in t else real(0))) for x in real) = auto
                al = L.conjI(i0, L.conjI(i1, L.conjI(ab, cmp)))
                w1: any(has_real_integral(lambda x: real(0), real(0), Set[real].univ) and (has_real_integral(lambda x: real(1) if x in t else real(0), j, Set[real].univ) and (abs(0 - j) < e and all(implies(x in Set[real].univ, real(0) <= (real(1) if x in s else real(0)) and (real(1) if x in s else real(0)) <= (real(1) if x in t else real(0))) for x in real))) for j in real) = by(witness=real_measure(t))
                w2: any(any(has_real_integral(lambda x: real(0), i, Set[real].univ) and (has_real_integral(lambda x: real(1) if x in t else real(0), j, Set[real].univ) and (abs(i - j) < e and all(implies(x in Set[real].univ, real(0) <= (real(1) if x in s else real(0)) and (real(1) if x in s else real(0)) <= (real(1) if x in t else real(0))) for x in real))) for j in real) for i in real) = by(witness=real(0))
                w3: any(any(any(has_real_integral(lambda x: real(0), i, Set[real].univ) and (has_real_integral(hh, j, Set[real].univ) and (abs(i - j) < e and all(implies(x in Set[real].univ, real(0) <= (real(1) if x in s else real(0)) and (real(1) if x in s else real(0)) <= hh(x)) for x in real))) for j in real) for i in real) for hh in Fn[real, real]) = by(witness=Fn[real, real](lambda y: real(1) if y in t else real(0)))
                w4: any(any(any(any(has_real_integral(g, i, Set[real].univ) and (has_real_integral(hh, j, Set[real].univ) and (abs(i - j) < e and all(implies(x in Set[real].univ, g(x) <= (real(1) if x in s else real(0)) and (real(1) if x in s else real(0)) <= hh(x)) for x in real))) for j in real) for i in real) for hh in Fn[real, real]) for g in Fn[real, real]) = by(witness=Fn[real, real](lambda y: real(0)))
        str: all(implies(0 < e, any(any(any(any(has_real_integral(g, i, Set[real].univ) and (has_real_integral(hh, j, Set[real].univ) and (abs(i - j) < e and all(implies(x in Set[real].univ, g(x) <= (real(1) if x in s else real(0)) and (real(1) if x in s else real(0)) <= hh(x)) for x in real))) for j in real) for i in real) for hh in Fn[real, real]) for g in Fn[real, real])) for e in real) = auto
        ig: real_integrable_on(lambda x: real(1) if x in s else real(0), Set[real].univ) = L.real_integrable_straddle(str)
        hv: has_real_integral(lambda x: real(1) if x in s else real(0), real_integral(Set[real].univ, lambda x: real(1) if x in s else real(0)), Set[real].univ) = L.real_integrable_integral(ig)
        for x in real:
            if x in Set[real].univ:
                if x in s:
                    p3: (real(1) if x in s else real(0)) == 1 = L.if_P1
                    nn: 0 <= (real(1) if x in s else real(0)) = by(auto, p3)
                else:
                    p4: (real(1) if x in s else real(0)) == 0 = L.if_not_P1
                    nn: 0 <= (real(1) if x in s else real(0)) = by(auto, p4)
        nna: all(implies(x in Set[real].univ, 0 <= (real(1) if x in s else real(0))) for x in real) = auto
        vpos: 0 <= real_integral(Set[real].univ, lambda x: real(1) if x in s else real(0)) = L.has_real_integral_pos(hv, nna)
        if ~(real_integral(Set[real].univ, lambda x: real(1) if x in s else real(0)) == 0):
            vp: 0 < real_integral(Set[real].univ, lambda x: real(1) if x in s else real(0)) = by(arith, vpos, ~(real_integral(Set[real].univ, lambda x: real(1) if x in s else real(0)) == 0))
            ex2: any(s <= t and (real_measurable(t) and real_measure(t) < real_integral(Set[real].univ, lambda x: real(1) if x in s else real(0))) for t in real_sets) = h
            t = choose(ex2)
            st2: s <= t = auto
            tm2: real_measurable(t) = auto
            tl2: real_measure(t) < real_integral(Set[real].univ, lambda x: real(1) if x in s else real(0)) = auto
            hm2: has_real_measure(t, real_measure(t)) = by(L.has_real_measure_mesure, tm2)
            i2: has_real_integral(lambda x: real(1) if x in t else real(0), real_measure(t), Set[real].univ) = by(L.has_real_measure, hm2)
            for x in real:
                if x in Set[real].univ:
                    if x in s:
                        xt2: x in t = L.subsetE(st2)
                        p5: (real(1) if x in s else real(0)) == 1 = L.if_P1
                        p6: (real(1) if x in t else real(0)) == 1 = L.if_P1
                        le: (real(1) if x in s else real(0)) <= (real(1) if x in t else real(0)) = by(auto, p5, p6)
                    else:
                        q5: (real(1) if x in s else real(0)) == 0 = L.if_not_P1
                        if x in t:
                            q6: (real(1) if x in t else real(0)) == 1 = L.if_P1
                            le: (real(1) if x in s else real(0)) <= (real(1) if x in t else real(0)) = by(auto, q5, q6)
                        else:
                            q7: (real(1) if x in t else real(0)) == 0 = L.if_not_P1
                            le: (real(1) if x in s else real(0)) <= (real(1) if x in t else real(0)) = by(auto, q5, q7)
            lea: all(implies(x in Set[real].univ, (real(1) if x in s else real(0)) <= (real(1) if x in t else real(0))) for x in real) = auto
            vle: real_integral(Set[real].univ, lambda x: real(1) if x in s else real(0)) <= real_measure(t) = L.has_real_integral_le(hv, i2, lea)
            bad: False = by(linarith, vle, tl2)
        v0: real_integral(Set[real].univ, lambda x: real(1) if x in s else real(0)) == 0 = auto
        hv0: has_real_integral(lambda x: real(1) if x in s else real(0), 0, Set[real].univ) = by(v0, hv)
        ms: has_real_measure(s, 0) = by(L.has_real_measure, hv0)
        r: real_negligible(s) = by(L.has_real_measure_0, ms)
    return L.iffI


@theorem(theory="realintegral")
def real_negligible_outer_le(s: Set[real]):
    show(real_negligible(s) == all(implies(0 < e, any(s <= t and (real_measurable(t) and real_measure(t) <= e) for t in real_sets)) for e in real))
    k: real_negligible(s) == all(implies(0 < e, any(s <= t and (real_measurable(t) and real_measure(t) < e) for t in real_sets)) for e in real) = L.real_negligible_outer
    if real_negligible(s):
        lt: all(implies(0 < e, any(s <= t and (real_measurable(t) and real_measure(t) < e) for t in real_sets)) for e in real) = by(L.real_negligible_outer)
        for e in real:
            if 0 < e:
                ex: any(s <= t and (real_measurable(t) and real_measure(t) < e) for t in real_sets) = lt
                t = choose(ex)
                st: s <= t = auto
                tm: real_measurable(t) = auto
                tl: real_measure(t) < e = auto
                le: real_measure(t) <= e = by(linarith, tl)
                al = L.conjI(st, L.conjI(tm, le))
                w: any(s <= t and (real_measurable(t) and real_measure(t) <= e) for t in real_sets) = by(witness=t)
    if all(implies(0 < e, any(s <= t and (real_measurable(t) and real_measure(t) <= e) for t in real_sets)) for e in real):
        h: all(implies(0 < e, any(s <= t and (real_measurable(t) and real_measure(t) <= e) for t in real_sets)) for e in real)
        for e in real:
            if 0 < e:
                half: 0 < e / 2 = by(linarith, 0 < e)
                ex2: any(s <= t and (real_measurable(t) and real_measure(t) <= e / 2) for t in real_sets) = h
                t = choose(ex2)
                st2: s <= t = auto
                tm2: real_measurable(t) = auto
                tl2: real_measure(t) <= e / 2 = auto
                lt2: real_measure(t) < e = by(linarith, tl2, 0 < e)
                al2 = L.conjI(st2, L.conjI(tm2, lt2))
                w2: any(s <= t and (real_measurable(t) and real_measure(t) < e) for t in real_sets) = by(witness=t)
        lt3: all(implies(0 < e, any(s <= t and (real_measurable(t) and real_measure(t) < e) for t in real_sets)) for e in real) = auto
        r: real_negligible(s) = by(auto, k, lt3)
    return L.iffI


@theorem(theory="realintegral")
def real_measurable_inner_outer(s: Set[real]):
    show(real_measurable(s) == all(implies(0 < e, any(any(t <= s and (s <= u and (real_measurable(t) and (real_measurable(u) and abs(real_measure(t) - real_measure(u)) < e))) for u in real_sets) for t in real_sets)) for e in real))
    if real_measurable(s):
        for e in real:
            if 0 < e:
                z: abs(real_measure(s) - real_measure(s)) < e = by(arith, 0 < e)
                sr: s <= s = L.subset_refl
                al = L.conjI(sr, L.conjI(sr, L.conjI(real_measurable(s), L.conjI(real_measurable(s), z))))
                w0: any(s <= s and (s <= u and (real_measurable(s) and (real_measurable(u) and abs(real_measure(s) - real_measure(u)) < e))) for u in real_sets) = by(witness=s)
                w: any(any(t <= s and (s <= u and (real_measurable(t) and (real_measurable(u) and abs(real_measure(t) - real_measure(u)) < e))) for u in real_sets) for t in real_sets) = by(witness=s)
    if all(implies(0 < e, any(any(t <= s and (s <= u and (real_measurable(t) and (real_measurable(u) and abs(real_measure(t) - real_measure(u)) < e))) for u in real_sets) for t in real_sets)) for e in real):
        h: all(implies(0 < e, any(any(t <= s and (s <= u and (real_measurable(t) and (real_measurable(u) and abs(real_measure(t) - real_measure(u)) < e))) for u in real_sets) for t in real_sets)) for e in real)
        for e in real:
            if 0 < e:
                ex: any(any(t <= s and (s <= u and (real_measurable(t) and (real_measurable(u) and abs(real_measure(t) - real_measure(u)) < e))) for u in real_sets) for t in real_sets) = h
                t = choose(ex)
                exu: any(t <= s and (s <= u and (real_measurable(t) and (real_measurable(u) and abs(real_measure(t) - real_measure(u)) < e))) for u in real_sets) = auto
                u = choose(exu)
                ts: t <= s = auto
                su: s <= u = auto
                tm: real_measurable(t) = auto
                um: real_measurable(u) = auto
                d: abs(real_measure(t) - real_measure(u)) < e = auto
                hmt: has_real_measure(t, real_measure(t)) = by(L.has_real_measure_mesure, tm)
                hmu: has_real_measure(u, real_measure(u)) = by(L.has_real_measure_mesure, um)
                i1: has_real_integral(lambda x: real(1) if x in t else real(0), real_measure(t), Set[real].univ) = by(L.has_real_measure, hmt)
                i2: has_real_integral(lambda x: real(1) if x in u else real(0), real_measure(u), Set[real].univ) = by(L.has_real_measure, hmu)
                for x in real:
                    if x in Set[real].univ:
                        if x in t:
                            xs: x in s = L.subsetE(ts)
                            xu: x in u = L.subsetE(su)
                            p1: (real(1) if x in t else real(0)) == 1 = L.if_P1
                            p2: (real(1) if x in s else real(0)) == 1 = L.if_P1
                            p3: (real(1) if x in u else real(0)) == 1 = L.if_P1
                            r: (real(1) if x in t else real(0)) <= (real(1) if x in s else real(0)) and (real(1) if x in s else real(0)) <= (real(1) if x in u else real(0)) = by(auto, p1, p2, p3)
                        else:
                            q1: (real(1) if x in t else real(0)) == 0 = L.if_not_P1
                            if x in s:
                                xu2: x in u = L.subsetE(su)
                                q2: (real(1) if x in s else real(0)) == 1 = L.if_P1
                                q3: (real(1) if x in u else real(0)) == 1 = L.if_P1
                                r: (real(1) if x in t else real(0)) <= (real(1) if x in s else real(0)) and (real(1) if x in s else real(0)) <= (real(1) if x in u else real(0)) = by(auto, q1, q2, q3)
                            else:
                                q4: (real(1) if x in s else real(0)) == 0 = L.if_not_P1
                                if x in u:
                                    q5: (real(1) if x in u else real(0)) == 1 = L.if_P1
                                    r: (real(1) if x in t else real(0)) <= (real(1) if x in s else real(0)) and (real(1) if x in s else real(0)) <= (real(1) if x in u else real(0)) = by(auto, q1, q4, q5)
                                else:
                                    q6: (real(1) if x in u else real(0)) == 0 = L.if_not_P1
                                    r: (real(1) if x in t else real(0)) <= (real(1) if x in s else real(0)) and (real(1) if x in s else real(0)) <= (real(1) if x in u else real(0)) = by(auto, q1, q4, q6)
                cmp: all(implies(x in Set[real].univ, (real(1) if x in t else real(0)) <= (real(1) if x in s else real(0)) and (real(1) if x in s else real(0)) <= (real(1) if x in u else real(0))) for x in real) = auto
                al = L.conjI(i1, L.conjI(i2, L.conjI(d, cmp)))
                w1: any(has_real_integral(lambda x: real(1) if x in t else real(0), real_measure(t), Set[real].univ) and (has_real_integral(lambda x: real(1) if x in u else real(0), j, Set[real].univ) and (abs(real_measure(t) - j) < e and all(implies(x in Set[real].univ, (real(1) if x in t else real(0)) <= (real(1) if x in s else real(0)) and (real(1) if x in s else real(0)) <= (real(1) if x in u else real(0))) for x in real))) for j in real) = by(witness=real_measure(u))
                w2: any(any(has_real_integral(lambda x: real(1) if x in t else real(0), i, Set[real].univ) and (has_real_integral(lambda x: real(1) if x in u else real(0), j, Set[real].univ) and (abs(i - j) < e and all(implies(x in Set[real].univ, (real(1) if x in t else real(0)) <= (real(1) if x in s else real(0)) and (real(1) if x in s else real(0)) <= (real(1) if x in u else real(0))) for x in real))) for j in real) for i in real) = by(witness=real_measure(t))
                w3: any(any(any(has_real_integral(lambda x: real(1) if x in t else real(0), i, Set[real].univ) and (has_real_integral(hh, j, Set[real].univ) and (abs(i - j) < e and all(implies(x in Set[real].univ, (real(1) if x in t else real(0)) <= (real(1) if x in s else real(0)) and (real(1) if x in s else real(0)) <= hh(x)) for x in real))) for j in real) for i in real) for hh in Fn[real, real]) = by(witness=Fn[real, real](lambda y: real(1) if y in u else real(0)))
                w4: any(any(any(any(has_real_integral(g, i, Set[real].univ) and (has_real_integral(hh, j, Set[real].univ) and (abs(i - j) < e and all(implies(x in Set[real].univ, g(x) <= (real(1) if x in s else real(0)) and (real(1) if x in s else real(0)) <= hh(x)) for x in real))) for j in real) for i in real) for hh in Fn[real, real]) for g in Fn[real, real]) = by(witness=Fn[real, real](lambda y: real(1) if y in t else real(0)))
        str: all(implies(0 < e, any(any(any(any(has_real_integral(g, i, Set[real].univ) and (has_real_integral(hh, j, Set[real].univ) and (abs(i - j) < e and all(implies(x in Set[real].univ, g(x) <= (real(1) if x in s else real(0)) and (real(1) if x in s else real(0)) <= hh(x)) for x in real))) for j in real) for i in real) for hh in Fn[real, real]) for g in Fn[real, real])) for e in real) = auto
        ig: real_integrable_on(lambda x: real(1) if x in s else real(0), Set[real].univ) = L.real_integrable_straddle(str)
        r2: real_measurable(s) = by(L.real_measurable_real_integrable, ig)
    return L.iffI


@theorem(theory="realintegral")
def has_real_measure_inner_outer(s: Set[real], m: real):
    show(has_real_measure(s, m) == (all(implies(0 < e, any(t <= s and (real_measurable(t) and m - e < real_measure(t)) for t in real_sets)) for e in real) and all(implies(0 < e, any(s <= u and (real_measurable(u) and real_measure(u) < m + e) for u in real_sets)) for e in real)))
    if has_real_measure(s, m):
        k: real_measurable(s) and real_measure(s) == m = by(L.has_real_measure_real_measurable_real_measure)
        k1: real_measurable(s) = L.conjD1(k)
        k2: real_measure(s) == m = L.conjD2(k)
        for e in real:
            if 0 < e:
                lo: m - e < real_measure(s) = by(arith, k2, 0 < e)
                hi: real_measure(s) < m + e = by(arith, k2, 0 < e)
                sr: s <= s = L.subset_refl
                al = L.conjI(sr, L.conjI(k1, lo))
                w: any(t <= s and (real_measurable(t) and m - e < real_measure(t)) for t in real_sets) = by(witness=s)
        for e in real:
            if 0 < e:
                hi: real_measure(s) < m + e = by(arith, k2, 0 < e)
                sr: s <= s = L.subset_refl
                al2 = L.conjI(sr, L.conjI(k1, hi))
                w2: any(s <= u and (real_measurable(u) and real_measure(u) < m + e) for u in real_sets) = by(witness=s)
        a1: all(implies(0 < e, any(t <= s and (real_measurable(t) and m - e < real_measure(t)) for t in real_sets)) for e in real) = auto
        a2: all(implies(0 < e, any(s <= u and (real_measurable(u) and real_measure(u) < m + e) for u in real_sets)) for e in real) = auto
        fwd: all(implies(0 < e, any(t <= s and (real_measurable(t) and m - e < real_measure(t)) for t in real_sets)) for e in real) and all(implies(0 < e, any(s <= u and (real_measurable(u) and real_measure(u) < m + e) for u in real_sets)) for e in real) = L.conjI(a1, a2)
    if all(implies(0 < e, any(t <= s and (real_measurable(t) and m - e < real_measure(t)) for t in real_sets)) for e in real) and all(implies(0 < e, any(s <= u and (real_measurable(u) and real_measure(u) < m + e) for u in real_sets)) for e in real):
        both: all(implies(0 < e, any(t <= s and (real_measurable(t) and m - e < real_measure(t)) for t in real_sets)) for e in real) and all(implies(0 < e, any(s <= u and (real_measurable(u) and real_measure(u) < m + e) for u in real_sets)) for e in real)
        h1: all(implies(0 < e, any(t <= s and (real_measurable(t) and m - e < real_measure(t)) for t in real_sets)) for e in real) = L.conjD1(both)
        h2: all(implies(0 < e, any(s <= u and (real_measurable(u) and real_measure(u) < m + e) for u in real_sets)) for e in real) = L.conjD2(both)
        for e in real:
            if 0 < e:
                half: 0 < e / 2 = by(linarith, 0 < e)
                ex1: any(t <= s and (real_measurable(t) and m - e / 2 < real_measure(t)) for t in real_sets) = h1
                t = choose(ex1)
                ts: t <= s = auto
                tm: real_measurable(t) = auto
                tl: m - e / 2 < real_measure(t) = auto
                ex2: any(s <= u and (real_measurable(u) and real_measure(u) < m + e / 2) for u in real_sets) = h2
                u = choose(ex2)
                su: s <= u = auto
                um: real_measurable(u) = auto
                ul: real_measure(u) < m + e / 2 = auto
                tu: t <= u = L.subset_trans(ts, su)
                mono: real_measure(t) <= real_measure(u) = L.real_measure_subset(tm, um, tu)
                d: abs(real_measure(t) - real_measure(u)) < e = by(arith, mono, tl, ul)
                al = L.conjI(ts, L.conjI(su, L.conjI(tm, L.conjI(um, d))))
                w0: any(t <= s and (s <= u and (real_measurable(t) and (real_measurable(u) and abs(real_measure(t) - real_measure(u)) < e))) for u in real_sets) = by(witness=u)
                w: any(any(t <= s and (s <= u and (real_measurable(t) and (real_measurable(u) and abs(real_measure(t) - real_measure(u)) < e))) for u in real_sets) for t in real_sets) = by(witness=t)
        io: all(implies(0 < e, any(any(t <= s and (s <= u and (real_measurable(t) and (real_measurable(u) and abs(real_measure(t) - real_measure(u)) < e))) for u in real_sets) for t in real_sets)) for e in real) = auto
        sm: real_measurable(s) = by(L.real_measurable_inner_outer, io)
        if ~(real_measure(s) == m):
            ne: ~(real_measure(s) == m)
            pos: 0 < abs(real_measure(s) - m) = by(arith, ne)
            ex3: any(t <= s and (real_measurable(t) and m - abs(real_measure(s) - m) < real_measure(t)) for t in real_sets) = h1
            t = choose(ex3)
            ts3: t <= s = auto
            tm3: real_measurable(t) = auto
            tl3: m - abs(real_measure(s) - m) < real_measure(t) = auto
            ex4: any(s <= u and (real_measurable(u) and real_measure(u) < m + abs(real_measure(s) - m)) for u in real_sets) = h2
            u = choose(ex4)
            su4: s <= u = auto
            um4: real_measurable(u) = auto
            ul4: real_measure(u) < m + abs(real_measure(s) - m) = auto
            m1: real_measure(t) <= real_measure(s) = L.real_measure_subset(tm3, sm, ts3)
            m2: real_measure(s) <= real_measure(u) = L.real_measure_subset(sm, um4, su4)
            bad: False = by(arith, m1, m2, tl3, ul4)
        eqm: real_measure(s) == m = auto
        cj: real_measurable(s) and real_measure(s) == m = L.conjI(sm, eqm)
        bwd: has_real_measure(s, m) = by(L.has_real_measure_real_measurable_real_measure, cj)
    return L.iffI


@theorem(theory="realintegral")
def has_real_measure_inner_outer_le(s: Set[real], m: real):
    show(has_real_measure(s, m) == (all(implies(0 < e, any(t <= s and (real_measurable(t) and m - e <= real_measure(t)) for t in real_sets)) for e in real) and all(implies(0 < e, any(s <= u and (real_measurable(u) and real_measure(u) <= m + e) for u in real_sets)) for e in real)))
    k: has_real_measure(s, m) == (all(implies(0 < e, any(t <= s and (real_measurable(t) and m - e < real_measure(t)) for t in real_sets)) for e in real) and all(implies(0 < e, any(s <= u and (real_measurable(u) and real_measure(u) < m + e) for u in real_sets)) for e in real)) = L.has_real_measure_inner_outer
    if has_real_measure(s, m):
        lt: all(implies(0 < e, any(t <= s and (real_measurable(t) and m - e < real_measure(t)) for t in real_sets)) for e in real) and all(implies(0 < e, any(s <= u and (real_measurable(u) and real_measure(u) < m + e) for u in real_sets)) for e in real) = by(auto, k)
        l1: all(implies(0 < e, any(t <= s and (real_measurable(t) and m - e < real_measure(t)) for t in real_sets)) for e in real) = L.conjD1(lt)
        l2: all(implies(0 < e, any(s <= u and (real_measurable(u) and real_measure(u) < m + e) for u in real_sets)) for e in real) = L.conjD2(lt)
        for e in real:
            if 0 < e:
                ex1: any(t <= s and (real_measurable(t) and m - e < real_measure(t)) for t in real_sets) = l1
                t = choose(ex1)
                ts: t <= s = auto
                tm: real_measurable(t) = auto
                tl: m - e < real_measure(t) = auto
                tle: m - e <= real_measure(t) = by(linarith, tl)
                al = L.conjI(ts, L.conjI(tm, tle))
                w: any(t <= s and (real_measurable(t) and m - e <= real_measure(t)) for t in real_sets) = by(witness=t)
        for e in real:
            if 0 < e:
                ex2: any(s <= u and (real_measurable(u) and real_measure(u) < m + e) for u in real_sets) = l2
                u = choose(ex2)
                su: s <= u = auto
                um: real_measurable(u) = auto
                ul: real_measure(u) < m + e = auto
                ule: real_measure(u) <= m + e = by(linarith, ul)
                al2 = L.conjI(su, L.conjI(um, ule))
                w2: any(s <= u and (real_measurable(u) and real_measure(u) <= m + e) for u in real_sets) = by(witness=u)
        a1: all(implies(0 < e, any(t <= s and (real_measurable(t) and m - e <= real_measure(t)) for t in real_sets)) for e in real) = auto
        a2: all(implies(0 < e, any(s <= u and (real_measurable(u) and real_measure(u) <= m + e) for u in real_sets)) for e in real) = auto
        fwd: all(implies(0 < e, any(t <= s and (real_measurable(t) and m - e <= real_measure(t)) for t in real_sets)) for e in real) and all(implies(0 < e, any(s <= u and (real_measurable(u) and real_measure(u) <= m + e) for u in real_sets)) for e in real) = L.conjI(a1, a2)
    if all(implies(0 < e, any(t <= s and (real_measurable(t) and m - e <= real_measure(t)) for t in real_sets)) for e in real) and all(implies(0 < e, any(s <= u and (real_measurable(u) and real_measure(u) <= m + e) for u in real_sets)) for e in real):
        both: all(implies(0 < e, any(t <= s and (real_measurable(t) and m - e <= real_measure(t)) for t in real_sets)) for e in real) and all(implies(0 < e, any(s <= u and (real_measurable(u) and real_measure(u) <= m + e) for u in real_sets)) for e in real)
        h1: all(implies(0 < e, any(t <= s and (real_measurable(t) and m - e <= real_measure(t)) for t in real_sets)) for e in real) = L.conjD1(both)
        h2: all(implies(0 < e, any(s <= u and (real_measurable(u) and real_measure(u) <= m + e) for u in real_sets)) for e in real) = L.conjD2(both)
        for e in real:
            if 0 < e:
                half: 0 < e / 2 = by(linarith, 0 < e)
                ex3: any(t <= s and (real_measurable(t) and m - e / 2 <= real_measure(t)) for t in real_sets) = h1
                t = choose(ex3)
                ts3: t <= s = auto
                tm3: real_measurable(t) = auto
                tl3: m - e / 2 <= real_measure(t) = auto
                tl4: m - e < real_measure(t) = by(linarith, tl3, 0 < e)
                al3 = L.conjI(ts3, L.conjI(tm3, tl4))
                w3: any(t <= s and (real_measurable(t) and m - e < real_measure(t)) for t in real_sets) = by(witness=t)
        for e in real:
            if 0 < e:
                half: 0 < e / 2 = by(linarith, 0 < e)
                ex4: any(s <= u and (real_measurable(u) and real_measure(u) <= m + e / 2) for u in real_sets) = h2
                u = choose(ex4)
                su4: s <= u = auto
                um4: real_measurable(u) = auto
                ul4: real_measure(u) <= m + e / 2 = auto
                ul5: real_measure(u) < m + e = by(linarith, ul4, 0 < e)
                al4 = L.conjI(su4, L.conjI(um4, ul5))
                w4: any(s <= u and (real_measurable(u) and real_measure(u) < m + e) for u in real_sets) = by(witness=u)
        b1: all(implies(0 < e, any(t <= s and (real_measurable(t) and m - e < real_measure(t)) for t in real_sets)) for e in real) = auto
        b2: all(implies(0 < e, any(s <= u and (real_measurable(u) and real_measure(u) < m + e) for u in real_sets)) for e in real) = auto
        bb: all(implies(0 < e, any(t <= s and (real_measurable(t) and m - e < real_measure(t)) for t in real_sets)) for e in real) and all(implies(0 < e, any(s <= u and (real_measurable(u) and real_measure(u) < m + e) for u in real_sets)) for e in real) = L.conjI(b1, b2)
        bwd: has_real_measure(s, m) = by(L.has_real_measure_inner_outer, bb)
    return L.iffI


# ---------------------------------------------------------------------------
# Countable unions, intersections and countable sets
# ---------------------------------------------------------------------------

@theorem(theory="realintegral")
def real_measurable_countable_unions(s: Fn[nat, Set[real]], B: real):
    given(hm=all(real_measurable(s(n)) for n in nat), hb=all(sum(nat_interval(0, n), lambda k: real_measure(s(k))) <= B for n in nat))
    show(real_measurable(Union({y for y in real_sets if any(y == s(n) for n in nat)})))
    for n in nat:
        fin: finite(nat_interval(0, n)) = L.finite_natseg
        each: all(implies(a1 in nat_interval(0, n), real_measurable(s(a1))) for a1 in nat) = by(auto, hm)
        le: real_measure(Union(image(s, nat_interval(0, n)))) <= sum(nat_interval(0, n), lambda a: real_measure(s(a))) = L.real_measure_unions_le_image(fin, each)
        for x in real:
            a: (x in Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)})) == any(x in s(k) and k <= n for k in nat) = L.member_Union_upto
            b: (x in Union(image(s, nat_interval(0, n)))) == any(x in s(k) and k <= n for k in nat) = L.in_Union_image_upto
            c: (x in Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)})) == (x in Union(image(s, nat_interval(0, n)))) = by(auto, a, b)
        e: Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)}) == Union(image(s, nat_interval(0, n))) = L.member_ext
        bn: sum(nat_interval(0, n), lambda a: real_measure(s(a))) <= B = hb
        m1: real_measure(Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)})) == real_measure(Union(image(s, nat_interval(0, n)))) = by(e)
        r: real_measure(Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)})) <= B = by(linarith, le, bn, m1)
    al: all(real_measure(Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)})) <= B for n in nat) = auto
    return L.real_measurable_countable_unions_strong(hm, al)


@theorem(theory="realintegral")
def real_measurable_countable_unions_bounded(s: Fn[nat, Set[real]]):
    given(hm=all(real_measurable(s(n)) for n in nat), hb=real_bounded(Union({y for y in real_sets if any(y == s(n) for n in nat)})))
    show(real_measurable(Union({y for y in real_sets if any(y == s(n) for n in nat)})))
    ex: any(all(implies(x in Union({y for y in real_sets if any(y == s(n) for n in nat)}), abs(x) <= C) for x in real) for C in real) = by(L.real_bounded_def, hb)
    C = choose(ex)
    Ch: all(implies(x in Union({y for y in real_sets if any(y == s(n) for n in nat)}), abs(x) <= C) for x in real) = auto
    iv: real_measurable(real_closed_interval(-C, C)) = L.real_measurable_real_interval1
    for n in nat:
        each: all(real_measurable(s(k)) for k in nat) = hm
        um: real_measurable(Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)})) = L.real_measurable_Union_upto(each)
        for x in real:
            if x in Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)}):
                a: (x in Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)})) == any(x in s(k) and k <= n for k in nat) = L.member_Union_upto
                e1: any(x in s(k) and k <= n for k in nat) = by(auto, a, x in Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)}))
                k = choose(e1)
                kx: x in s(k) = auto
                e2: any(x in s(m) for m in nat) = by(witness=k)
                xu: x in Union({y for y in real_sets if any(y == s(m) for m in nat)}) = by(L.member_Union_range, e2)
                ab: abs(x) <= C = Ch
                c1: -C <= x = by(arith, ab)
                c2: x <= C = by(arith, ab)
                cc: -C <= x and x <= C = L.conjI(c1, c2)
                xi: x in real_closed_interval(-C, C) = by(L.in_real_closed_interval, cc)
        sub: Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)}) <= real_closed_interval(-C, C) = L.subsetI
        r: real_measure(Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)})) <= real_measure(real_closed_interval(-C, C)) = L.real_measure_subset(um, iv, sub)
    al: all(real_measure(Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)})) <= real_measure(real_closed_interval(-C, C)) for n in nat) = auto
    return L.real_measurable_countable_unions_strong(hm, al)


@theorem(theory="realintegral")
def has_real_measure_countable_real_negligible_unions_bounded(s: Fn[nat, Set[real]]):
    given(hm=all(real_measurable(s(n)) for n in nat), hn=all(all(implies(~(m == n), real_negligible(s(m) & s(n))) for n in nat) for m in nat), hb=real_bounded(Union({y for y in real_sets if any(y == s(n) for n in nat)})))
    show(real_measurable(Union({y for y in real_sets if any(y == s(n) for n in nat)})) and real_sums(lambda n: real_measure(s(n)), real_measure(Union({y for y in real_sets if any(y == s(n) for n in nat)})), from_(0)))
    ex: any(all(implies(x in Union({y for y in real_sets if any(y == s(n) for n in nat)}), abs(x) <= C) for x in real) for C in real) = by(L.real_bounded_def, hb)
    C = choose(ex)
    Ch: all(implies(x in Union({y for y in real_sets if any(y == s(n) for n in nat)}), abs(x) <= C) for x in real) = auto
    iv: real_measurable(real_closed_interval(-C, C)) = L.real_measurable_real_interval1
    for n in nat:
        fin: finite(nat_interval(0, n)) = L.finite_natseg
        each: all(implies(a1 in nat_interval(0, n), real_measurable(s(a1))) for a1 in nat) = by(auto, hm)
        pw: all(all(implies(a1 in nat_interval(0, n), implies(a2 in nat_interval(0, n), implies(~(a1 == a2), real_negligible(s(a1) & s(a2))))) for a2 in nat) for a1 in nat) = by(auto, hn)
        eq: real_measure(Union(image(s, nat_interval(0, n)))) == sum(nat_interval(0, n), lambda x: real_measure(s(x))) = L.real_measure_real_negligible_unions_image(fin, each, pw)
        for x in real:
            a: (x in Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)})) == any(x in s(k) and k <= n for k in nat) = L.member_Union_upto
            b: (x in Union(image(s, nat_interval(0, n)))) == any(x in s(k) and k <= n for k in nat) = L.in_Union_image_upto
            c: (x in Union(image(s, nat_interval(0, n)))) == (x in Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)})) = by(auto, a, b)
        e: Union(image(s, nat_interval(0, n))) == Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)}) = L.member_ext
        um: real_measurable(Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)})) = L.real_measurable_Union_upto(hm)
        for x in real:
            if x in Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)}):
                a2: (x in Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)})) == any(x in s(k) and k <= n for k in nat) = L.member_Union_upto
                e1: any(x in s(k) and k <= n for k in nat) = by(auto, a2, x in Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)}))
                k = choose(e1)
                kx: x in s(k) = auto
                e2: any(x in s(m) for m in nat) = by(witness=k)
                xu: x in Union({y for y in real_sets if any(y == s(m) for m in nat)}) = by(L.member_Union_range, e2)
                ab: abs(x) <= C = Ch
                c1: -C <= x = by(arith, ab)
                c2: x <= C = by(arith, ab)
                cc: -C <= x and x <= C = L.conjI(c1, c2)
                xi: x in real_closed_interval(-C, C) = by(L.in_real_closed_interval, cc)
        sub: Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)}) <= real_closed_interval(-C, C) = L.subsetI
        le: real_measure(Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)})) <= real_measure(real_closed_interval(-C, C)) = L.real_measure_subset(um, iv, sub)
        m1: real_measure(Union(image(s, nat_interval(0, n)))) == real_measure(Union({y for y in real_sets if any(y == s(k) and k <= n for k in nat)})) = by(e)
        r: sum(nat_interval(0, n), lambda k: real_measure(s(k))) <= real_measure(real_closed_interval(-C, C)) = by(linarith, le, eq, m1)
    al: all(sum(nat_interval(0, n), lambda k: real_measure(s(k))) <= real_measure(real_closed_interval(-C, C)) for n in nat) = auto
    return L.has_real_measure_countable_real_negligible_unions(hm, hn, al)


@theorem(theory="realintegral")
def real_measurable_countable_inters(s: Fn[nat, Set[real]]):
    given(hm=all(real_measurable(s(n)) for n in nat))
    show(real_measurable(Inter({y for y in real_sets if any(y == s(n) for n in nat)})))
    s0: real_measurable(s(0)) = hm
    w0: all(Fn[nat, Set[real]](lambda k: s(0) - s(k))(n) == s(0) - s(n) for n in nat) = auto
    ex: any(all(q(n) == s(0) - s(n) for n in nat) for q in Fn[nat, Set[real]]) = by(witness=Fn[nat, Set[real]](lambda k: s(0) - s(k)))
    q = choose(ex)
    qd: all(q(n) == s(0) - s(n) for n in nat) = auto
    for n in nat:
        sn: real_measurable(s(n)) = hm
        d: real_measurable(s(0) - s(n)) = L.real_measurable_diff(s0, sn)
        qn: q(n) == s(0) - s(n) = qd
        dq: real_measurable(q(n)) = by(qn, d)
    dm: all(real_measurable(q(n)) for n in nat) = auto
    for n in nat:
        um: real_measurable(Union({y for y in real_sets if any(y == q(k) and k <= n for k in nat)})) = L.real_measurable_Union_upto(dm)
        for x in real:
            if x in Union({y for y in real_sets if any(y == q(k) and k <= n for k in nat)}):
                a: (x in Union({y for y in real_sets if any(y == q(k) and k <= n for k in nat)})) == any(x in q(k) and k <= n for k in nat) = L.member_Union_upto
                e1: any(x in q(k) and k <= n for k in nat) = by(auto, a, x in Union({y for y in real_sets if any(y == q(k) and k <= n for k in nat)}))
                k = choose(e1)
                kq: x in q(k) = auto
                qk: q(k) == s(0) - s(k) = qd
                kx: x in s(0) - s(k) = by(qk, kq)
                md: x in s(0) and ~(x in s(k)) = by(L.member_diff, kx)
                x0: x in s(0) = L.conjD1(md)
        sub: Union({y for y in real_sets if any(y == q(k) and k <= n for k in nat)}) <= s(0) = L.subsetI
        le: real_measure(Union({y for y in real_sets if any(y == q(k) and k <= n for k in nat)})) <= real_measure(s(0)) = L.real_measure_subset(um, s0, sub)
    al: all(real_measure(Union({y for y in real_sets if any(y == q(k) and k <= n for k in nat)})) <= real_measure(s(0)) for n in nat) = auto
    un: real_measurable(Union({y for y in real_sets if any(y == q(n) for n in nat)})) = L.real_measurable_countable_unions_strong(dm, al)
    res: real_measurable(s(0) - Union({y for y in real_sets if any(y == q(n) for n in nat)})) = L.real_measurable_diff(s0, un)
    for x in real:
        md2: (x in s(0) - Union({y for y in real_sets if any(y == q(n) for n in nat)})) == (x in s(0) and ~(x in Union({y for y in real_sets if any(y == q(n) for n in nat)}))) = L.member_diff
        mu: (x in Union({y for y in real_sets if any(y == q(n) for n in nat)})) == any(x in q(n) for n in nat) = L.member_Union_range
        mi: (x in Inter({y for y in real_sets if any(y == s(n) for n in nat)})) == all(implies(A in {y for y in real_sets if any(y == s(n) for n in nat)}, x in A) for A in real_sets) = L.member_Inter
        if x in Inter({y for y in real_sets if any(y == s(n) for n in nat)}):
            hx: x in Inter({y for y in real_sets if any(y == s(n) for n in nat)})
            al1: all(implies(A in {y for y in real_sets if any(y == s(n) for n in nat)}, x in A) for A in real_sets) = by(auto, mi, hx)
            for n in nat:
                rf: s(n) == s(n) = auto
                ee: any(s(n) == s(m) for m in nat) = by(witness=n)
                mc: (s(n) in {y for y in real_sets if any(y == s(m) for m in nat)}) == any(s(n) == s(m) for m in nat) = L.member_collect
                inn: s(n) in {y for y in real_sets if any(y == s(m) for m in nat)} = by(auto, mc, ee)
                xn: x in s(n) = al1
            alx: all(x in s(n) for n in nat) = auto
            x0b: x in s(0) = alx
            if x in Union({y for y in real_sets if any(y == q(n) for n in nat)}):
                hu: x in Union({y for y in real_sets if any(y == q(n) for n in nat)})
                e3: any(x in q(n) for n in nat) = by(auto, mu, hu)
                j = choose(e3)
                jq: x in q(j) = auto
                qj: q(j) == s(0) - s(j) = qd
                jx: x in s(0) - s(j) = by(qj, jq)
                jd: x in s(0) and ~(x in s(j)) = by(L.member_diff, jx)
                jn: ~(x in s(j)) = L.conjD2(jd)
                jy: x in s(j) = alx
                bad: False = by(auto, jn, jy)
            nu: ~(x in Union({y for y in real_sets if any(y == q(n) for n in nat)})) = L.negI
            cj: x in s(0) and ~(x in Union({y for y in real_sets if any(y == q(n) for n in nat)})) = L.conjI(x0b, nu)
            f1: x in s(0) - Union({y for y in real_sets if any(y == q(n) for n in nat)}) = by(auto, md2, cj)
        if x in s(0) - Union({y for y in real_sets if any(y == q(n) for n in nat)}):
            hy: x in s(0) - Union({y for y in real_sets if any(y == q(n) for n in nat)})
            cj2: x in s(0) and ~(x in Union({y for y in real_sets if any(y == q(n) for n in nat)})) = by(auto, md2, hy)
            y0: x in s(0) = L.conjD1(cj2)
            y1: ~(x in Union({y for y in real_sets if any(y == q(n) for n in nat)})) = L.conjD2(cj2)
            for A in real_sets:
                if A in {y for y in real_sets if any(y == s(n) for n in nat)}:
                    mc2: (A in {y for y in real_sets if any(y == s(m) for m in nat)}) == any(A == s(m) for m in nat) = L.member_collect
                    e4: any(A == s(m) for m in nat) = by(auto, mc2, A in {y for y in real_sets if any(y == s(n) for n in nat)})
                    m = choose(e4)
                    Am: A == s(m) = auto
                    if ~(x in s(m)):
                        nm: ~(x in s(m))
                        cj3: x in s(0) and ~(x in s(m)) = L.conjI(y0, nm)
                        md3: (x in s(0) - s(m)) == (x in s(0) and ~(x in s(m))) = L.member_diff
                        d3: x in s(0) - s(m) = by(auto, md3, cj3)
                        qm: q(m) == s(0) - s(m) = qd
                        d4: x in q(m) = by(qm, d3)
                        e5: any(x in q(n) for n in nat) = by(witness=m)
                        iu: x in Union({y for y in real_sets if any(y == q(n) for n in nat)}) = by(auto, mu, e5)
                        bad2: False = by(auto, y1, iu)
                    xm: x in s(m) = auto
                    xA: x in A = by(Am, xm)
            al2: all(implies(A in {y for y in real_sets if any(y == s(n) for n in nat)}, x in A) for A in real_sets) = auto
            f2: x in Inter({y for y in real_sets if any(y == s(n) for n in nat)}) = by(auto, mi, al2)
        iff: (x in Inter({y for y in real_sets if any(y == s(n) for n in nat)})) == (x in s(0) - Union({y for y in real_sets if any(y == q(n) for n in nat)})) = L.iffI
    fin: Inter({y for y in real_sets if any(y == s(n) for n in nat)}) == s(0) - Union({y for y in real_sets if any(y == q(n) for n in nat)}) = L.member_ext
    return by(fin, res)


@theorem(theory="realintegral")
def real_negligible_countable(s: Set[real]):
    given(h=countable(s))
    show(real_negligible(s))
    ex: any(all(implies(y in s, any(g(n) == y for n in nat)) for y in real) for g in Fn[nat, real]) = by(L.countable_def, h)
    g = choose(ex)
    gh: all(implies(y in s, any(g(n) == y for n in nat)) for y in real) = auto
    w0: all(Fn[nat, Set[real]](lambda k: {g(k)})(n) == {g(n)} for n in nat) = auto
    ex2: any(all(q(n) == {g(n)} for n in nat) for q in Fn[nat, Set[real]]) = by(witness=Fn[nat, Set[real]](lambda k: {g(k)}))
    q = choose(ex2)
    qd: all(q(n) == {g(n)} for n in nat) = auto
    for n in nat:
        sg: real_negligible({g(n)}) = L.real_negligible_sing
        qn: q(n) == {g(n)} = qd
        sq: real_negligible(q(n)) = by(qn, sg)
    all_: all(real_negligible(q(n)) for n in nat) = auto
    u: real_negligible(Union({y for y in real_sets if any(y == q(n) for n in nat)})) = L.real_negligible_countable_unions(all_)
    for x in real:
        if x in s:
            e: any(g(n) == x for n in nat) = gh
            n = choose(e)
            gn: g(n) == x = auto
            ms: (x in {g(n)}) == (x == g(n)) = L.member_singleton
            xg: x == g(n) = by(auto, gn)
            xin: x in {g(n)} = by(auto, ms, xg)
            qn2: q(n) == {g(n)} = qd
            xq: x in q(n) = by(qn2, xin)
            e2: any(x in q(m) for m in nat) = by(witness=n)
            mu: (x in Union({y for y in real_sets if any(y == q(n) for n in nat)})) == any(x in q(n) for n in nat) = L.member_Union_range
            r: x in Union({y for y in real_sets if any(y == q(n) for n in nat)}) = by(auto, mu, e2)
    sub: s <= Union({y for y in real_sets if any(y == q(n) for n in nat)}) = L.subsetI
    return L.real_negligible_subset(u, sub)


# ---------------------------------------------------------------------------
# Little subintervals, integration by parts, monotone convergence a.e.
# ---------------------------------------------------------------------------

@theorem(theory="realintegral")
def real_integrable_on_little_subintervals(a: real, b: real, f: Fn[real, real]):
    given(h=all(implies(x in real_closed_interval(a, b), any(0 < d and all(all(implies(x in real_closed_interval(u, v), implies(all(implies(y in real_closed_interval(u, v), abs(y - x) < d and y in real_closed_interval(a, b)) for y in real), real_integrable_on(f, real_closed_interval(u, v)))) for v in real) for u in real) for d in real)) for x in real))
    show(real_integrable_on(f, real_closed_interval(a, b)))
    if a <= b:
        ab: a <= b
        S = {x for x in real if a <= x and (x <= b and real_integrable_on(f, real_closed_interval(a, x)))}
        aa: a <= a = linarith
        ra: real_integrable_on(f, real_closed_interval(a, a)) = L.real_integrable_on_refl
        acj: a <= a and (a <= b and real_integrable_on(f, real_closed_interval(a, a))) = L.conjI(aa, L.conjI(ab, ra))
        ain: a in S = by(L.member_collect, acj)
        if S == Set[real]():
            e0: S == Set[real]()
            a0: a in Set[real]() = by(e0, ain)
            nm: (a in Set[real]()) == False = L.member_empty_simp
            bad0: False = by(auto, a0, nm)
        ne: ~(S == Set[real]()) = L.negI
        for y in real:
            if y in S:
                m: (y in S) == (a <= y and (y <= b and real_integrable_on(f, real_closed_interval(a, y)))) = L.member_collect
                cj: a <= y and (y <= b and real_integrable_on(f, real_closed_interval(a, y))) = by(auto, m, y in S)
                cj2: y <= b and real_integrable_on(f, real_closed_interval(a, y)) = L.conjD2(cj)
                yb: y <= b = L.conjD1(cj2)
        ub: all(implies(y in S, y <= b) for y in real) = auto
        c = sup(S)
        ac: a <= c = L.real_le_sup(ain, aa, ub)
        cb: c <= b = L.real_sup_le(ne, ub)
        cl: a <= c and c <= b = L.conjI(ac, cb)
        ci: c in real_closed_interval(a, b) = by(L.in_real_closed_interval, cl)
        ex: any(0 < d and all(all(implies(c in real_closed_interval(u, v), implies(all(implies(y in real_closed_interval(u, v), abs(y - c) < d and y in real_closed_interval(a, b)) for y in real), real_integrable_on(f, real_closed_interval(u, v)))) for v in real) for u in real) for d in real) = h
        d = choose(ex)
        d0: 0 < d = auto
        dh: all(all(implies(c in real_closed_interval(u, v), implies(all(implies(y in real_closed_interval(u, v), abs(y - c) < d and y in real_closed_interval(a, b)) for y in real), real_integrable_on(f, real_closed_interval(u, v)))) for v in real) for u in real) = auto
        low: c - d / 2 < sup(S) = by(linarith, d0)
        bd: any(all(implies(y in S, y <= t) for y in real) for t in real) = by(witness=b)
        ap: any(x in S and c - d / 2 < x for x in real) = by(L.sup_approach, ne, bd, low)
        x = choose(ap)
        xS: x in S = auto
        xl: c - d / 2 < x = auto
        mx: (x in S) == (a <= x and (x <= b and real_integrable_on(f, real_closed_interval(a, x)))) = L.member_collect
        xc3: a <= x and (x <= b and real_integrable_on(f, real_closed_interval(a, x))) = by(auto, mx, xS)
        xa: a <= x = L.conjD1(xc3)
        xc4: x <= b and real_integrable_on(f, real_closed_interval(a, x)) = L.conjD2(xc3)
        xi: real_integrable_on(f, real_closed_interval(a, x)) = L.conjD2(xc4)
        xle: x <= c = L.real_le_sup(xS, Fn[real, real](lambda t: t)(x), ub)
        v = min(b, c + d / 2)
        vd: v == (b if b <= c + d / 2 else c + d / 2) = L.real_min_def
        if b <= c + d / 2:
            e1: (b if b <= c + d / 2 else c + d / 2) == b = L.if_P1
            vv: v == b = by(vd, e1)
            vb: v <= b = by(linarith, vv)
            cv: c <= v = by(linarith, vv, cb)
            vu: v <= c + d / 2 = by(linarith, vv, b <= c + d / 2)
            k: c <= v and (v <= b and v <= c + d / 2) = L.conjI(cv, L.conjI(vb, vu))
        else:
            e2: (b if b <= c + d / 2 else c + d / 2) == c + d / 2 = L.if_not_P1
            vv2: v == c + d / 2 = by(vd, e2)
            vb2: v <= b = by(arith, vv2, ~(b <= c + d / 2))
            cv2: c <= v = by(linarith, vv2, d0)
            vu2: v <= c + d / 2 = by(linarith, vv2)
            k: c <= v and (v <= b and v <= c + d / 2) = L.conjI(cv2, L.conjI(vb2, vu2))
        cv: c <= v = L.conjD1(k)
        k2: v <= b and v <= c + d / 2 = L.conjD2(k)
        vb: v <= b = L.conjD1(k2)
        vu: v <= c + d / 2 = L.conjD2(k2)
        cxv: x <= c and c <= v = L.conjI(xle, cv)
        cin: c in real_closed_interval(x, v) = by(L.in_real_closed_interval, cxv)
        for y in real:
            if y in real_closed_interval(x, v):
                q: x <= y and y <= v = by(L.in_real_closed_interval)
                q1: x <= y = L.conjD1(q)
                q2: y <= v = L.conjD2(q)
                n1: abs(y - c) < d = by(arith, q1, q2, xl, vu, d0)
                ya: a <= y = by(linarith, q1, xa)
                yb: y <= b = by(linarith, q2, vb)
                ycl: a <= y and y <= b = L.conjI(ya, yb)
                yi: y in real_closed_interval(a, b) = by(L.in_real_closed_interval, ycl)
                both: abs(y - c) < d and y in real_closed_interval(a, b) = L.conjI(n1, yi)
        al: all(implies(y in real_closed_interval(x, v), abs(y - c) < d and y in real_closed_interval(a, b)) for y in real) = auto
        xv: real_integrable_on(f, real_closed_interval(x, v)) = dh
        xvle: x <= v = by(linarith, xle, cv)
        av: real_integrable_on(f, real_closed_interval(a, v)) = L.real_integrable_combine(xa, xvle, xi, xv)
        av0: a <= v = by(linarith, ac, cv)
        vc3: a <= v and (v <= b and real_integrable_on(f, real_closed_interval(a, v))) = L.conjI(av0, L.conjI(vb, av))
        vS: v in S = by(L.member_collect, vc3)
        vle: v <= c = L.real_le_sup(vS, Fn[real, real](lambda t: t)(v), ub)
        bv: v == b = by(arith, vle, cv, vu, vd, d0)
        r1: real_integrable_on(f, real_closed_interval(a, b)) = by(bv, av)
    else:
        ba: b <= a = by(arith, ~(a <= b))
        r1: real_integrable_on(f, real_closed_interval(a, b)) = L.real_integrable_on_null(ba)


@theorem(theory="realintegral")
def real_integration_by_parts_simple(a: real, b: real, f: Fn[real, real], f1: Fn[real, real], g: Fn[real, real], g1: Fn[real, real], y: real):
    given(hab=a <= b, hd=all(implies(x in real_closed_interval(a, b), has_real_derivative(f, f1(x), within(atreal(x), real_closed_interval(a, b))) and has_real_derivative(g, g1(x), within(atreal(x), real_closed_interval(a, b)))) for x in real), hi=has_real_integral(lambda x: f(x) * g1(x), f(b) * g(b) - f(a) * g(a) - y, real_closed_interval(a, b)))
    show(has_real_integral(lambda x: f1(x) * g(x), y, real_closed_interval(a, b)))
    for x in real:
        if x in real_closed_interval(a, b):
            both: has_real_derivative(f, f1(x), within(atreal(x), real_closed_interval(a, b))) and has_real_derivative(g, g1(x), within(atreal(x), real_closed_interval(a, b))) = hd
            df: has_real_derivative(f, f1(x), within(atreal(x), real_closed_interval(a, b))) = L.conjD1(both)
            dg: has_real_derivative(g, g1(x), within(atreal(x), real_closed_interval(a, b))) = L.conjD2(both)
            dm: has_real_derivative(lambda x1: f(x1) * g(x1), f(x) * g1(x) + f1(x) * g(x), within(atreal(x), real_closed_interval(a, b))) = L.has_real_derivative_mul_within(df, dg)
    al: all(implies(x in real_closed_interval(a, b), has_real_derivative(lambda x1: f(x1) * g(x1), Fn[real, real](lambda t: f(t) * g1(t) + f1(t) * g(t))(x), within(atreal(x), real_closed_interval(a, b)))) for x in real) = auto
    i: has_real_integral(lambda t: f(t) * g1(t) + f1(t) * g(t), f(b) * g(b) - f(a) * g(a), real_closed_interval(a, b)) = by(L.real_fundamental_theorem_of_calculus, hab, al)
    s: has_real_integral(lambda t: f(t) * g1(t) + f1(t) * g(t) - f(t) * g1(t), f(b) * g(b) - f(a) * g(a) - (f(b) * g(b) - f(a) * g(a) - y), real_closed_interval(a, b)) = L.has_real_integral_sub(i, hi)
    v: f(b) * g(b) - f(a) * g(a) - (f(b) * g(b) - f(a) * g(a) - y) == y = ring
    for t in real:
        e: f(t) * g1(t) + f1(t) * g(t) - f(t) * g1(t) == f1(t) * g(t) = ring
    fe: Fn[real, real](lambda t: f(t) * g1(t) + f1(t) * g(t) - f(t) * g1(t)) == (lambda t: f1(t) * g(t)) = L.extension
    return by(fe, v, s)


@theorem(theory="realintegral")
def real_monotone_convergence_increasing_ae(f: Fn[nat, real, real], g: Fn[real, real], s: Set[real]):
    given(hi=all(real_integrable_on(f(k), s) for k in nat), hm=all(all(implies(x in s, f(k, x) <= f(Suc(k), x)) for x in real) for k in nat), hl=any(real_negligible(t) and all(implies(x in s - t, tendsto_real(lambda k: f(k, x), g(x), sequentially)) for x in real) for t in real_sets), hb=real_bounded({y for y in real if any(y == real_integral(s, f(k)) for k in nat)}))
    show(real_integrable_on(g, s) and tendsto_real(lambda k: real_integral(s, f(k)), real_integral(s, g), sequentially))
    t = choose(hl)
    tn: real_negligible(t) = auto
    tl: all(implies(x in s - t, tendsto_real(lambda k: f(k, x), g(x), sequentially)) for x in real) = auto
    w0: all(all(Fn[nat, real, real](lambda k, x: real(0) if x in t else f(k, x))(k, x) == (real(0) if x in t else f(k, x)) for x in real) for k in nat) = auto
    exf: any(all(all(ff(k, x) == (real(0) if x in t else f(k, x)) for x in real) for k in nat) for ff in Fn[nat, real, real]) = by(witness=Fn[nat, real, real](lambda k, x: real(0) if x in t else f(k, x)))
    F = choose(exf)
    Fd: all(all(F(k, x) == (real(0) if x in t else f(k, x)) for x in real) for k in nat) = auto
    wg: all(Fn[real, real](lambda x: real(0) if x in t else g(x))(x) == (real(0) if x in t else g(x)) for x in real) = auto
    exg: any(all(gg(x) == (real(0) if x in t else g(x)) for x in real) for gg in Fn[real, real]) = by(witness=Fn[real, real](lambda x: real(0) if x in t else g(x)))
    G = choose(exg)
    Gd: all(G(x) == (real(0) if x in t else g(x)) for x in real) = auto
    for k in nat:
        for x in real:
            if x in s - t:
                md: x in s and ~(x in t) = by(L.member_diff)
                nt: ~(x in t) = L.conjD2(md)
                a1: F(k, x) == (real(0) if x in t else f(k, x)) = Fd
                a2: (real(0) if x in t else f(k, x)) == f(k, x) = L.if_not_P1
                e: F(k, x) == f(k, x) = by(a1, a2)
        al: all(implies(x in s - t, F(k, x) == f(k, x)) for x in real) = auto
        fk: real_integrable_on(f(k), s) = hi
        Fk: real_integrable_on(F(k), s) = L.real_integrable_spike(tn, al, fk)
        eq: real_integral(s, f(k)) == real_integral(s, F(k)) = by(L.real_integral_spike, tn, al)
    alF: all(real_integrable_on(F(k), s) for k in nat) = auto
    aleq: all(real_integral(s, f(k)) == real_integral(s, F(k)) for k in nat) = auto
    for k in nat:
        for x in real:
            if x in s:
                a1: F(k, x) == (real(0) if x in t else f(k, x)) = Fd
                b1: F(Suc(k), x) == (real(0) if x in t else f(Suc(k), x)) = Fd
                if x in t:
                    p1: (real(0) if x in t else f(k, x)) == real(0) = L.if_P1
                    p2: (real(0) if x in t else f(Suc(k), x)) == real(0) = L.if_P1
                    le: F(k, x) <= F(Suc(k), x) = by(linarith, a1, b1, p1, p2)
                else:
                    q1: (real(0) if x in t else f(k, x)) == f(k, x) = L.if_not_P1
                    q2: (real(0) if x in t else f(Suc(k), x)) == f(Suc(k), x) = L.if_not_P1
                    fm: f(k, x) <= f(Suc(k), x) = hm
                    le: F(k, x) <= F(Suc(k), x) = by(linarith, a1, b1, q1, q2, fm)
    alm: all(all(implies(x in s, F(k, x) <= F(Suc(k), x)) for x in real) for k in nat) = auto
    for x in real:
        if x in s:
            g1: G(x) == (real(0) if x in t else g(x)) = Gd
            if x in t:
                for k in nat:
                    a1: F(k, x) == (real(0) if x in t else f(k, x)) = Fd
                    p1: (real(0) if x in t else f(k, x)) == real(0) = L.if_P1
                    z: F(k, x) == real(0) = by(a1, p1)
                allz: all(F(k, x) == real(0) for k in nat) = auto
                fz: Fn[nat, real](lambda k: F(k, x)) == (lambda k: real(0)) = L.extension
                gz: G(x) == real(0) = by(g1, L.if_P1)
                c0: tendsto_real(lambda k: real(0), real(0), sequentially) = L.reallim_const
                lim: tendsto_real(lambda k: F(k, x), G(x), sequentially) = by(fz, gz, c0)
            else:
                md2: (x in s - t) == (x in s and ~(x in t)) = L.member_diff
                nt2: ~(x in t)
                xd: x in s - t = by(blast, md2, nt2, x in s)
                l0: tendsto_real(lambda k: f(k, x), g(x), sequentially) = tl
                for k in nat:
                    a1: F(k, x) == (real(0) if x in t else f(k, x)) = Fd
                    q1: (real(0) if x in t else f(k, x)) == f(k, x) = L.if_not_P1
                    z: F(k, x) == f(k, x) = by(a1, q1)
                allz2: all(F(k, x) == f(k, x) for k in nat) = auto
                fz2: Fn[nat, real](lambda k: F(k, x)) == (lambda k: f(k, x)) = L.extension
                gz2: G(x) == g(x) = by(g1, L.if_not_P1)
                lim: tendsto_real(lambda k: F(k, x), G(x), sequentially) = by(fz2, gz2, l0)
    allim: all(implies(x in s, tendsto_real(lambda k: F(k, x), G(x), sequentially)) for x in real) = auto
    # the integrals are the same numbers
    for k in nat:
        r0: real_integral(s, f(k)) == real_integral(s, F(k)) = aleq
        r1: real_integral(s, F(k)) == real_integral(s, f(k)) = by(r0)
    alr: all(real_integral(s, F(k)) == real_integral(s, f(k)) for k in nat) = auto
    fe: Fn[nat, real](lambda k: real_integral(s, F(k))) == (lambda k: real_integral(s, f(k))) = L.extension
    exB: any(all(implies(z in {y for y in real if any(y == real_integral(s, f(k)) for k in nat)}, abs(z) <= C) for z in real) for C in real) = by(L.real_bounded_def, hb)
    C = choose(exB)
    Cd: all(implies(z in {y for y in real if any(y == real_integral(s, f(k)) for k in nat)}, abs(z) <= C) for z in real) = auto
    for z in real:
        if z in {y for y in real if any(y == real_integral(s, F(k)) for k in nat)}:
            m1: (z in {y for y in real if any(y == real_integral(s, F(k)) for k in nat)}) == any(z == real_integral(s, F(k)) for k in nat) = L.member_collect
            e1: any(z == real_integral(s, F(k)) for k in nat) = by(auto, m1, z in {y for y in real if any(y == real_integral(s, F(k)) for k in nat)})
            k = choose(e1)
            z1: z == real_integral(s, F(k)) = auto
            z2: real_integral(s, f(k)) == real_integral(s, F(k)) = aleq
            z3: z == real_integral(s, f(k)) = by(z1, z2)
            e2: any(z == real_integral(s, f(n)) for n in nat) = by(witness=k)
            zin: z in {y for y in real if any(y == real_integral(s, f(k)) for k in nat)} = by(L.member_collect, e2)
            zb: abs(z) <= C = Cd
    aC: all(implies(z in {y for y in real if any(y == real_integral(s, F(k)) for k in nat)}, abs(z) <= C) for z in real) = auto
    exC: any(all(implies(z in {y for y in real if any(y == real_integral(s, F(k)) for k in nat)}, abs(z) <= D) for z in real) for D in real) = by(witness=C)
    bF: real_bounded({y for y in real if any(y == real_integral(s, F(k)) for k in nat)}) = by(L.real_bounded_def, exC)
    res: real_integrable_on(G, s) and tendsto_real(lambda k: real_integral(s, F(k)), real_integral(s, G), sequentially) = L.real_monotone_convergence_increasing(alF, alm, allim, bF)
    Gi: real_integrable_on(G, s) = L.conjD1(res)
    Gl: tendsto_real(lambda k: real_integral(s, F(k)), real_integral(s, G), sequentially) = L.conjD2(res)
    for x in real:
        if x in s - t:
            md: x in s and ~(x in t) = by(L.member_diff)
            nt: ~(x in t) = L.conjD2(md)
            g1: G(x) == (real(0) if x in t else g(x)) = Gd
            q1: (real(0) if x in t else g(x)) == g(x) = L.if_not_P1
            e: g(x) == G(x) = by(g1, q1)
    alg: all(implies(x in s - t, g(x) == G(x)) for x in real) = auto
    gi: real_integrable_on(g, s) = L.real_integrable_spike(tn, alg, Gi)
    geq: real_integral(s, G) == real_integral(s, g) = by(L.real_integral_spike, tn, alg)
    gl: tendsto_real(lambda k: real_integral(s, f(k)), real_integral(s, g), sequentially) = by(fe, geq, Gl)
    return L.conjI(gi, gl)


# ---------------------------------------------------------------------------
# Absolute integrability of sums, bounds, suprema and infima; finite unions
# ---------------------------------------------------------------------------

@theorem(theory="realintegral")
def absolutely_real_integrable_sum(t: Set[a], f: Fn[a, Fn[real, real]], s: Set[real]):
    given(hf=finite(t), h=all(implies(b in t, absolutely_real_integrable_on(f(b), s)) for b in a))
    show(absolutely_real_integrable_on(lambda x: sum(t, lambda b: f(b, x)), s))
    for x in real:
        e: sum(Set[a](), lambda b: f(b, x)) == real(0) = L.sum_empty
    fe: Fn[real, real](lambda x: sum(Set[a](), lambda b: f(b, x))) == (lambda x: real(0)) = L.extension
    z: absolutely_real_integrable_on(lambda x: real(0), s) = L.absolutely_real_integrable_0
    s0: absolutely_real_integrable_on(lambda x: sum(Set[a](), lambda b: f(b, x)), s) = by(fe, z)
    empty: implies(all(implies(b in Set[a](), absolutely_real_integrable_on(f(b), s)) for b in a), absolutely_real_integrable_on(lambda x: sum(Set[a](), lambda b: f(b, x)), s)) = auto
    for y in a:
        for r in type(t):
            if implies(all(implies(b in r, absolutely_real_integrable_on(f(b), s)) for b in a), absolutely_real_integrable_on(lambda x: sum(r, lambda b: f(b, x)), s)):
                if ~(y in r):
                    if finite(r):
                        if all(implies(b in insert(y, r), absolutely_real_integrable_on(f(b), s)) for b in a):
                            yi: y in insert(y, r) = auto
                            hy: absolutely_real_integrable_on(f(y), s) = auto
                            for b in a:
                                if b in r:
                                    bi: b in insert(y, r) = auto
                                    ab: absolutely_real_integrable_on(f(b), s) = auto
                            al: all(implies(b in r, absolutely_real_integrable_on(f(b), s)) for b in a) = auto
                            ih: absolutely_real_integrable_on(lambda x: sum(r, lambda b: f(b, x)), s) = auto
                            ad: absolutely_real_integrable_on(lambda x: f(y, x) + sum(r, lambda b: f(b, x)), s) = L.absolutely_real_integrable_add(hy, ih)
                            for x in real:
                                si: sum(insert(y, r), lambda b: f(b, x)) == IF(y in r, sum(r, lambda b: f(b, x)), f(y, x) + sum(r, lambda b: f(b, x))) == f(y, x) + sum(r, lambda b: f(b, x)) = by(L.sum_insert, L.if_not_P1)
                            ge: Fn[real, real](lambda x: sum(insert(y, r), lambda b: f(b, x))) == (lambda x: f(y, x) + sum(r, lambda b: f(b, x))) = L.extension
                            res: absolutely_real_integrable_on(lambda x: sum(insert(y, r), lambda b: f(b, x)), s) = by(ge, ad)
    k: implies(all(implies(b in t, absolutely_real_integrable_on(f(b), s)) for b in a), absolutely_real_integrable_on(lambda x: sum(t, lambda b: f(b, x)), s)) = induct(L.finite_induct_strong, t)
    return k


@theorem(theory="realintegral")
def absolutely_real_integrable_absolutely_real_integrable_ubound(f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    given(hle=all(implies(x in s, f(x) <= g(x)) for x in real), hf=real_integrable_on(f, s), hg=absolutely_real_integrable_on(g, s))
    show(absolutely_real_integrable_on(f, s))
    gi: real_integrable_on(g, s) and real_integrable_on(lambda x: abs(g(x)), s) = by(L.absolutely_real_integrable_on_def, hg)
    gi1: real_integrable_on(g, s) = L.conjD1(gi)
    hi: real_integrable_on(lambda x: g(x) - f(x), s) = L.real_integrable_sub(gi1, hf)
    for x in real:
        if x in s:
            le: f(x) <= g(x) = hle
            nn: 0 <= g(x) - f(x) = linarith(le)
    al: all(implies(x in s, 0 <= Fn[real, real](lambda t: g(t) - f(t))(x)) for x in real) = auto
    ha: absolutely_real_integrable_on(lambda x: g(x) - f(x), s) = L.monnegative_absolutely_real_integrable(al, hi)
    sb: absolutely_real_integrable_on(lambda x: g(x) - (g(x) - f(x)), s) = L.absolutely_real_integrable_sub(hg, ha)
    for x in real:
        e: g(x) - (g(x) - f(x)) == f(x) = ring
    fe: Fn[real, real](lambda x: g(x) - (g(x) - f(x))) == f = L.extension
    return by(fe, sb)


@theorem(theory="realintegral")
def absolutely_real_integrable_absolutely_real_integrable_lbound(f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    given(hle=all(implies(x in s, f(x) <= g(x)) for x in real), hf=absolutely_real_integrable_on(f, s), hg=real_integrable_on(g, s))
    show(absolutely_real_integrable_on(g, s))
    fi: real_integrable_on(f, s) and real_integrable_on(lambda x: abs(f(x)), s) = by(L.absolutely_real_integrable_on_def, hf)
    fi1: real_integrable_on(f, s) = L.conjD1(fi)
    hi: real_integrable_on(lambda x: g(x) - f(x), s) = L.real_integrable_sub(hg, fi1)
    for x in real:
        if x in s:
            le: f(x) <= g(x) = hle
            nn: 0 <= g(x) - f(x) = linarith(le)
    al: all(implies(x in s, 0 <= Fn[real, real](lambda t: g(t) - f(t))(x)) for x in real) = auto
    ha: absolutely_real_integrable_on(lambda x: g(x) - f(x), s) = L.monnegative_absolutely_real_integrable(al, hi)
    sb: absolutely_real_integrable_on(lambda x: f(x) + (g(x) - f(x)), s) = L.absolutely_real_integrable_add(hf, ha)
    for x in real:
        e: f(x) + (g(x) - f(x)) == g(x) = ring
    fe: Fn[real, real](lambda x: f(x) + (g(x) - f(x))) == g = L.extension
    return by(fe, sb)


@theorem(theory="realintegral")
def absolutely_real_integrable_sup(k: Set[a], fs: Fn[real, Fn[a, real]], s: Set[real]):
    given(hf=finite(k), hne=~(k == Set[a]()), h=all(implies(i in k, absolutely_real_integrable_on(lambda x: fs(x, i), s)) for i in a))
    show(absolutely_real_integrable_on(lambda x: sup(image(fs(x), k)), s))
    b0: ~(Set[a]() == Set[a]()) == False = auto
    empty: implies(~(Set[a]() == Set[a]()), implies(all(implies(i in Set[a](), absolutely_real_integrable_on(lambda x: fs(x, i), s)) for i in a), absolutely_real_integrable_on(lambda x: sup(image(fs(x), Set[a]())), s))) = auto
    for y in a:
        for r in type(k):
            if implies(~(r == Set[a]()), implies(all(implies(i in r, absolutely_real_integrable_on(lambda x: fs(x, i), s)) for i in a), absolutely_real_integrable_on(lambda x: sup(image(fs(x), r)), s))):
                if ~(y in r):
                    if finite(r):
                        if ~(insert(y, r) == Set[a]()):
                            if all(implies(i in insert(y, r), absolutely_real_integrable_on(lambda x: fs(x, i), s)) for i in a):
                                yi: y in insert(y, r) = auto
                                hy: absolutely_real_integrable_on(lambda x: fs(x, y), s) = auto
                                for i in a:
                                    if i in r:
                                        ii: i in insert(y, r) = auto
                                        ai: absolutely_real_integrable_on(lambda x: fs(x, i), s) = auto
                                al: all(implies(i in r, absolutely_real_integrable_on(lambda x: fs(x, i), s)) for i in a) = auto
                                if r == Set[a]():
                                    er: r == Set[a]()
                                    for x in real:
                                        im: image(fs(x), insert(y, r)) == insert(fs(x, y), image(fs(x), r)) = L.image_insert
                                        iz: image(fs(x), Set[a]()) == Set[real]() = L.image_empty
                                        iy: image(fs(x), insert(y, r)) == insert(fs(x, y), Set[real]()) = by(im, iz, er)
                                        U = insert(fs(x, y), Set[real]())
                                        fu: finite(U) = L.finite_sing
                                        ux: (fs(x, y) in U) == (fs(x, y) == fs(x, y) or fs(x, y) in Set[real]()) = L.member_insert
                                        uin: fs(x, y) in U = by(auto, ux)
                                        if U == Set[real]():
                                            e0: U == Set[real]()
                                            a0: fs(x, y) in Set[real]() = by(e0, uin)
                                            nm: (fs(x, y) in Set[real]()) == False = L.member_empty_simp
                                            bad0: False = by(auto, a0, nm)
                                        une: ~(U == Set[real]()) = L.negI
                                        for z in real:
                                            if z in U:
                                                mz: (z in U) == (z == fs(x, y) or z in Set[real]()) = L.member_insert
                                                me: (z in Set[real]()) == False = L.member_empty_simp
                                                zo: z == fs(x, y) or z in Set[real]() = by(auto, mz, z in U)
                                                zz: z == fs(x, y) = by(blast, zo, me)
                                                zle: z <= fs(x, y) = by(linarith, zz)
                                        ub: all(implies(z in U, z <= fs(x, y)) for z in real) = auto
                                        u1: sup(U) <= fs(x, y) = L.real_sup_le(une, ub)
                                        rf: fs(x, y) <= fs(x, y) = linarith
                                        u2: fs(x, y) <= sup(U) = L.real_le_sup(uin, rf, ub)
                                        v: sup(U) == fs(x, y) = by(linarith, u1, u2)
                                        w: sup(image(fs(x), insert(y, r))) == fs(x, y) = by(iy, v)
                                    ge1: Fn[real, real](lambda x: sup(image(fs(x), insert(y, r)))) == (lambda x: fs(x, y)) = L.extension
                                    res: absolutely_real_integrable_on(lambda x: sup(image(fs(x), insert(y, r))), s) = by(ge1, hy)
                                else:
                                    rne: ~(r == Set[a]())
                                    ih: absolutely_real_integrable_on(lambda x: sup(image(fs(x), r)), s) = auto
                                    mx: absolutely_real_integrable_on(lambda x: max(fs(x, y), sup(image(fs(x), r))), s) = L.absolutely_real_integrable_max(hy, ih)
                                    for x in real:
                                        T = image(fs(x), r)
                                        U = insert(fs(x, y), T)
                                        im: image(fs(x), insert(y, r)) == U = L.image_insert
                                        ft: finite(T) = L.finite_image
                                        fu: finite(U) = L.finite_insert
                                        if ~any(v in r for v in a):
                                            for v in a:
                                                if v in r:
                                                    exv: any(w in r for w in a) = by(witness=v)
                                                    badv: False = by(auto, exv, ~any(v in r for v in a))
                                                nv: ~(v in r) = L.negI
                                                e2: (v in Set[a]()) == False = L.member_empty_simp
                                                e: (v in r) == (v in Set[a]()) = by(blast, nv, e2)
                                            er: r == Set[a]() = L.member_ext
                                            bad: False = by(auto, er, rne)
                                        nn: ~(~any(v in r for v in a)) = L.negI
                                        exr: any(v in r for v in a) = by(blast, nn)
                                        w0 = choose(exr)
                                        wm: w0 in r = auto
                                        rw0: fs(x, w0) == fs(x, w0) = auto
                                        cw: fs(x, w0) == fs(x, w0) and w0 in r = L.conjI(rw0, wm)
                                        exi: any(fs(x, w0) == fs(x, v) and v in r for v in a) = by(witness=w0)
                                        iw: fs(x, w0) in T = by(L.in_image, exi)
                                        if T == Set[real]():
                                            et: T == Set[real]()
                                            a1: fs(x, w0) in Set[real]() = by(et, iw)
                                            nm1: (fs(x, w0) in Set[real]()) == False = L.member_empty_simp
                                            bad1: False = by(auto, a1, nm1)
                                        tne: ~(T == Set[real]()) = L.negI
                                        ux: (fs(x, y) in U) == (fs(x, y) == fs(x, y) or fs(x, y) in T) = L.member_insert
                                        uin: fs(x, y) in U = by(auto, ux)
                                        if U == Set[real]():
                                            e0: U == Set[real]()
                                            a0: fs(x, y) in Set[real]() = by(e0, uin)
                                            nm: (fs(x, y) in Set[real]()) == False = L.member_empty_simp
                                            bad0: False = by(auto, a0, nm)
                                        une: ~(U == Set[real]()) = L.negI
                                        M = max(fs(x, y), sup(T))
                                        md: M == (sup(T) if fs(x, y) <= sup(T) else fs(x, y)) = L.real_max_def
                                        if fs(x, y) <= sup(T):
                                            p: (sup(T) if fs(x, y) <= sup(T) else fs(x, y)) == sup(T) = L.if_P1
                                            m1: fs(x, y) <= M and sup(T) <= M = by(linarith, md, p, fs(x, y) <= sup(T))
                                        else:
                                            q: (sup(T) if fs(x, y) <= sup(T) else fs(x, y)) == fs(x, y) = L.if_not_P1
                                            m1: fs(x, y) <= M and sup(T) <= M = by(linarith, md, q, ~(fs(x, y) <= sup(T)))
                                        ma: fs(x, y) <= M = L.conjD1(m1)
                                        mb: sup(T) <= M = L.conjD2(m1)
                                        for z in real:
                                            if z in U:
                                                mi: (z in U) == (z == fs(x, y) or z in T) = L.member_insert
                                                zc: z == fs(x, y) or z in T = by(auto, mi, z in U)
                                                if z == fs(x, y):
                                                    zle: z <= M = by(linarith, ma, z == fs(x, y))
                                                else:
                                                    zt: z in T = by(blast, zc, ~(z == fs(x, y)))
                                                    sf: (z <= sup(T)) == any(v in T and z <= v for v in real) = L.real_le_sup_finite
                                                    rz: z <= z = linarith
                                                    ex: any(v in T and z <= v for v in real) = by(witness=z)
                                                    zs: z <= sup(T) = by(sf, ex)
                                                    zle: z <= M = by(linarith, zs, mb)
                                        ubm: all(implies(z in U, z <= M) for z in real) = auto
                                        u1: sup(U) <= M = L.real_sup_le(une, ubm)
                                        sy: (fs(x, y) <= sup(U)) == any(v in U and fs(x, y) <= v for v in real) = L.real_le_sup_finite
                                        ry: fs(x, y) <= fs(x, y) = linarith
                                        ey: any(v in U and fs(x, y) <= v for v in real) = by(witness=fs(x, y))
                                        u2: fs(x, y) <= sup(U) = by(sy, ey)
                                        for z in real:
                                            if z in T:
                                                mz2: (z in U) == (z == fs(x, y) or z in T) = L.member_insert
                                                zu: z in U = by(auto, mz2, z in T)
                                                su: (z <= sup(U)) == any(v in U and z <= v for v in real) = L.real_le_sup_finite
                                                rz: z <= z = linarith
                                                ex: any(v in U and z <= v for v in real) = by(witness=z)
                                                zle: z <= sup(U) = by(su, ex)
                                        ubt: all(implies(z in T, z <= sup(U)) for z in real) = auto
                                        u3: sup(T) <= sup(U) = L.real_sup_le(tne, ubt)
                                        if fs(x, y) <= sup(T):
                                            p2: (sup(T) if fs(x, y) <= sup(T) else fs(x, y)) == sup(T) = L.if_P1
                                            u4: M <= sup(U) = by(linarith, md, p2, u3)
                                        else:
                                            q2: (sup(T) if fs(x, y) <= sup(T) else fs(x, y)) == fs(x, y) = L.if_not_P1
                                            u4: M <= sup(U) = by(linarith, md, q2, u2)
                                        v: sup(U) == M = by(linarith, u1, u4)
                                        w: sup(image(fs(x), insert(y, r))) == M = by(im, v)
                                    ge2: Fn[real, real](lambda x: sup(image(fs(x), insert(y, r)))) == (lambda x: max(fs(x, y), sup(image(fs(x), r)))) = L.extension
                                    res: absolutely_real_integrable_on(lambda x: sup(image(fs(x), insert(y, r))), s) = by(ge2, mx)
    kk: implies(~(k == Set[a]()), implies(all(implies(i in k, absolutely_real_integrable_on(lambda x: fs(x, i), s)) for i in a), absolutely_real_integrable_on(lambda x: sup(image(fs(x), k)), s))) = induct(L.finite_induct_strong, k)
    return kk


@theorem(theory="realintegral")
def absolutely_real_integrable_inf(k: Set[a], fs: Fn[real, Fn[a, real]], s: Set[real]):
    given(hf=finite(k), hne=~(k == Set[a]()), h=all(implies(i in k, absolutely_real_integrable_on(lambda x: fs(x, i), s)) for i in a))
    show(absolutely_real_integrable_on(lambda x: inf(image(fs(x), k)), s))
    b0: ~(Set[a]() == Set[a]()) == False = auto
    empty: implies(~(Set[a]() == Set[a]()), implies(all(implies(i in Set[a](), absolutely_real_integrable_on(lambda x: fs(x, i), s)) for i in a), absolutely_real_integrable_on(lambda x: inf(image(fs(x), Set[a]())), s))) = auto
    for y in a:
        for r in type(k):
            if implies(~(r == Set[a]()), implies(all(implies(i in r, absolutely_real_integrable_on(lambda x: fs(x, i), s)) for i in a), absolutely_real_integrable_on(lambda x: inf(image(fs(x), r)), s))):
                if ~(y in r):
                    if finite(r):
                        if ~(insert(y, r) == Set[a]()):
                            if all(implies(i in insert(y, r), absolutely_real_integrable_on(lambda x: fs(x, i), s)) for i in a):
                                yi: y in insert(y, r) = auto
                                hy: absolutely_real_integrable_on(lambda x: fs(x, y), s) = auto
                                for i in a:
                                    if i in r:
                                        ii: i in insert(y, r) = auto
                                        ai: absolutely_real_integrable_on(lambda x: fs(x, i), s) = auto
                                al: all(implies(i in r, absolutely_real_integrable_on(lambda x: fs(x, i), s)) for i in a) = auto
                                if r == Set[a]():
                                    er: r == Set[a]()
                                    for x in real:
                                        im: image(fs(x), insert(y, r)) == insert(fs(x, y), image(fs(x), r)) = L.image_insert
                                        iz: image(fs(x), Set[a]()) == Set[real]() = L.image_empty
                                        iy: image(fs(x), insert(y, r)) == insert(fs(x, y), Set[real]()) = by(im, iz, er)
                                        U = insert(fs(x, y), Set[real]())
                                        fu: finite(U) = L.finite_sing
                                        ux: (fs(x, y) in U) == (fs(x, y) == fs(x, y) or fs(x, y) in Set[real]()) = L.member_insert
                                        uin: fs(x, y) in U = by(auto, ux)
                                        if U == Set[real]():
                                            e0: U == Set[real]()
                                            a0: fs(x, y) in Set[real]() = by(e0, uin)
                                            nm: (fs(x, y) in Set[real]()) == False = L.member_empty_simp
                                            bad0: False = by(auto, a0, nm)
                                        une: ~(U == Set[real]()) = L.negI
                                        for z in real:
                                            if z in U:
                                                mz: (z in U) == (z == fs(x, y) or z in Set[real]()) = L.member_insert
                                                me: (z in Set[real]()) == False = L.member_empty_simp
                                                zo: z == fs(x, y) or z in Set[real]() = by(auto, mz, z in U)
                                                zz: z == fs(x, y) = by(blast, zo, me)
                                                zle: fs(x, y) <= z = by(linarith, zz)
                                        ub: all(implies(z in U, fs(x, y) <= z) for z in real) = auto
                                        u1: fs(x, y) <= inf(U) = L.real_le_inf(une, ub)
                                        rf: fs(x, y) <= fs(x, y) = linarith
                                        u2: inf(U) <= fs(x, y) = L.real_inf_le(uin, rf, ub)
                                        v: inf(U) == fs(x, y) = by(linarith, u1, u2)
                                        w: inf(image(fs(x), insert(y, r))) == fs(x, y) = by(iy, v)
                                    ge1: Fn[real, real](lambda x: inf(image(fs(x), insert(y, r)))) == (lambda x: fs(x, y)) = L.extension
                                    res: absolutely_real_integrable_on(lambda x: inf(image(fs(x), insert(y, r))), s) = by(ge1, hy)
                                else:
                                    rne: ~(r == Set[a]())
                                    ih: absolutely_real_integrable_on(lambda x: inf(image(fs(x), r)), s) = auto
                                    mx: absolutely_real_integrable_on(lambda x: min(fs(x, y), inf(image(fs(x), r))), s) = L.absolutely_real_integrable_min(hy, ih)
                                    for x in real:
                                        T = image(fs(x), r)
                                        U = insert(fs(x, y), T)
                                        im: image(fs(x), insert(y, r)) == U = L.image_insert
                                        ft: finite(T) = L.finite_image
                                        fu: finite(U) = L.finite_insert
                                        if ~any(v in r for v in a):
                                            for v in a:
                                                if v in r:
                                                    exv: any(w in r for w in a) = by(witness=v)
                                                    badv: False = by(auto, exv, ~any(v in r for v in a))
                                                nv: ~(v in r) = L.negI
                                                e2: (v in Set[a]()) == False = L.member_empty_simp
                                                e: (v in r) == (v in Set[a]()) = by(blast, nv, e2)
                                            er: r == Set[a]() = L.member_ext
                                            bad: False = by(auto, er, rne)
                                        nn: ~(~any(v in r for v in a)) = L.negI
                                        exr: any(v in r for v in a) = by(blast, nn)
                                        w0 = choose(exr)
                                        wm: w0 in r = auto
                                        rw0: fs(x, w0) == fs(x, w0) = auto
                                        cw: fs(x, w0) == fs(x, w0) and w0 in r = L.conjI(rw0, wm)
                                        exi: any(fs(x, w0) == fs(x, v) and v in r for v in a) = by(witness=w0)
                                        iw: fs(x, w0) in T = by(L.in_image, exi)
                                        if T == Set[real]():
                                            et: T == Set[real]()
                                            a1: fs(x, w0) in Set[real]() = by(et, iw)
                                            nm1: (fs(x, w0) in Set[real]()) == False = L.member_empty_simp
                                            bad1: False = by(auto, a1, nm1)
                                        tne: ~(T == Set[real]()) = L.negI
                                        ux: (fs(x, y) in U) == (fs(x, y) == fs(x, y) or fs(x, y) in T) = L.member_insert
                                        uin: fs(x, y) in U = by(auto, ux)
                                        if U == Set[real]():
                                            e0: U == Set[real]()
                                            a0: fs(x, y) in Set[real]() = by(e0, uin)
                                            nm: (fs(x, y) in Set[real]()) == False = L.member_empty_simp
                                            bad0: False = by(auto, a0, nm)
                                        une: ~(U == Set[real]()) = L.negI
                                        M = min(fs(x, y), inf(T))
                                        md: M == (fs(x, y) if fs(x, y) <= inf(T) else inf(T)) = L.real_min_def
                                        if fs(x, y) <= inf(T):
                                            p: (fs(x, y) if fs(x, y) <= inf(T) else inf(T)) == fs(x, y) = L.if_P1
                                            m1: M <= fs(x, y) and M <= inf(T) = by(linarith, md, p, fs(x, y) <= inf(T))
                                        else:
                                            q: (fs(x, y) if fs(x, y) <= inf(T) else inf(T)) == inf(T) = L.if_not_P1
                                            m1: M <= fs(x, y) and M <= inf(T) = by(linarith, md, q, ~(fs(x, y) <= inf(T)))
                                        ma: M <= fs(x, y) = L.conjD1(m1)
                                        mb: M <= inf(T) = L.conjD2(m1)
                                        for z in real:
                                            if z in U:
                                                mi: (z in U) == (z == fs(x, y) or z in T) = L.member_insert
                                                zc: z == fs(x, y) or z in T = by(auto, mi, z in U)
                                                if z == fs(x, y):
                                                    zle: M <= z = by(linarith, ma, z == fs(x, y))
                                                else:
                                                    zt: z in T = by(blast, zc, ~(z == fs(x, y)))
                                                    sf: (inf(T) <= z) == any(v in T and v <= z for v in real) = L.real_inf_le_finite
                                                    rz: z <= z = linarith
                                                    ex: any(v in T and v <= z for v in real) = by(witness=z)
                                                    zs: inf(T) <= z = by(sf, ex)
                                                    zle: M <= z = by(linarith, zs, mb)
                                        ubm: all(implies(z in U, M <= z) for z in real) = auto
                                        u1: M <= inf(U) = L.real_le_inf(une, ubm)
                                        sy: (inf(U) <= fs(x, y)) == any(v in U and v <= fs(x, y) for v in real) = L.real_inf_le_finite
                                        ry: fs(x, y) <= fs(x, y) = linarith
                                        ey: any(v in U and v <= fs(x, y) for v in real) = by(witness=fs(x, y))
                                        u2: inf(U) <= fs(x, y) = by(sy, ey)
                                        for z in real:
                                            if z in T:
                                                mz2: (z in U) == (z == fs(x, y) or z in T) = L.member_insert
                                                zu: z in U = by(auto, mz2, z in T)
                                                su: (inf(U) <= z) == any(v in U and v <= z for v in real) = L.real_inf_le_finite
                                                rz: z <= z = linarith
                                                ex: any(v in U and v <= z for v in real) = by(witness=z)
                                                zle: inf(U) <= z = by(su, ex)
                                        ubt: all(implies(z in T, inf(U) <= z) for z in real) = auto
                                        u3: inf(U) <= inf(T) = L.real_le_inf(tne, ubt)
                                        if fs(x, y) <= inf(T):
                                            p2: (fs(x, y) if fs(x, y) <= inf(T) else inf(T)) == fs(x, y) = L.if_P1
                                            u4: inf(U) <= M = by(linarith, md, p2, u2)
                                        else:
                                            q2: (fs(x, y) if fs(x, y) <= inf(T) else inf(T)) == inf(T) = L.if_not_P1
                                            u4: inf(U) <= M = by(linarith, md, q2, u3)
                                        v: inf(U) == M = by(linarith, u1, u4)
                                        w: inf(image(fs(x), insert(y, r))) == M = by(im, v)
                                    ge2: Fn[real, real](lambda x: inf(image(fs(x), insert(y, r)))) == (lambda x: min(fs(x, y), inf(image(fs(x), r)))) = L.extension
                                    res: absolutely_real_integrable_on(lambda x: inf(image(fs(x), insert(y, r))), s) = by(ge2, mx)
    kk: implies(~(k == Set[a]()), implies(all(implies(i in k, absolutely_real_integrable_on(lambda x: fs(x, i), s)) for i in a), absolutely_real_integrable_on(lambda x: inf(image(fs(x), k)), s))) = induct(L.finite_induct_strong, k)
    return kk


@theorem(theory="realintegral")
def has_real_integral_unions(f: Fn[real, real], i: Fn[Set[real], real], t: Set[Set[real]]):
    given(hf=finite(t), h=all(implies(s in t, has_real_integral(f, i(s), s)) for s in real_sets), hp=all(all(implies(s in t, implies(s1 in t, implies(~(s == s1), real_negligible(s & s1)))) for s1 in real_sets) for s in real_sets))
    show(has_real_integral(f, sum(t, i), Union(t)))
    u0: Union(Set[Set[real]]()) == Set[real]() = L.Union_empty
    s0: sum(Set[Set[real]](), i) == real(0) = L.sum_empty
    z: has_real_integral(f, real(0), Set[real]()) = L.has_real_integral_empty
    b0: has_real_integral(f, sum(Set[Set[real]](), i), Union(Set[Set[real]]())) = by(u0, s0, z)
    empty: implies(all(implies(s in Set[Set[real]](), has_real_integral(f, i(s), s)) for s in real_sets), implies(all(all(implies(s in Set[Set[real]]() and s1 in Set[Set[real]]() and ~(s == s1), real_negligible(s & s1)) for s1 in real_sets) for s in real_sets), has_real_integral(f, sum(Set[Set[real]](), i), Union(Set[Set[real]]())))) = auto
    for x in real_sets:
        for r in type(t):
            if implies(all(implies(s in r, has_real_integral(f, i(s), s)) for s in real_sets), implies(all(all(implies(s in r, implies(s1 in r, implies(~(s == s1), real_negligible(s & s1)))) for s1 in real_sets) for s in real_sets), has_real_integral(f, sum(r, i), Union(r)))):
                if ~(x in r):
                    if finite(r):
                        if all(implies(s in insert(x, r), has_real_integral(f, i(s), s)) for s in real_sets):
                            if all(all(implies(s in insert(x, r), implies(s1 in insert(x, r), implies(~(s == s1), real_negligible(s & s1)))) for s1 in real_sets) for s in real_sets):
                                xi: x in insert(x, r) = auto
                                hx: has_real_integral(f, i(x), x) = auto
                                for s in real_sets:
                                    if s in r:
                                        si: s in insert(x, r) = auto
                                        hs: has_real_integral(f, i(s), s) = auto
                                al: all(implies(s in r, has_real_integral(f, i(s), s)) for s in real_sets) = auto
                                for s in real_sets:
                                    for s1 in real_sets:
                                        if s in r:
                                            if s1 in r:
                                                if ~(s == s1):
                                                    si: s in insert(x, r) = auto
                                                    s1i: s1 in insert(x, r) = auto
                                                    ng: real_negligible(s & s1) = auto
                                alp: all(all(implies(s in r, implies(s1 in r, implies(~(s == s1), real_negligible(s & s1)))) for s1 in real_sets) for s in real_sets) = auto
                                ih0: implies(all(all(implies(s in r, implies(s1 in r, implies(~(s == s1), real_negligible(s & s1)))) for s1 in real_sets) for s in real_sets), has_real_integral(f, sum(r, i), Union(r))) = auto
                                ih: has_real_integral(f, sum(r, i), Union(r)) = auto
                                for v in real_sets:
                                    if v in image(Fn[Set[real], Set[real]](lambda w: x & w), r):
                                        m: (v in image(Fn[Set[real], Set[real]](lambda w: x & w), r)) == any(v == x & w and w in r for w in real_sets) = L.in_image
                                        ex: any(v == x & w and w in r for w in real_sets) = by(auto, m, v in image(Fn[Set[real], Set[real]](lambda w: x & w), r))
                                        w = choose(ex)
                                        wv: v == x & w = auto
                                        wr: w in r = auto
                                        wi: w in insert(x, r) = by(auto, L.member_insert)
                                        if x == w:
                                            exw: x == w
                                            bad: x in r = by(exw, wr)
                                            f0: False = by(auto, bad, ~(x in r))
                                        nxw: ~(x == w) = L.negI
                                        ng: real_negligible(x & w) = auto
                                        nv: real_negligible(v) = by(wv, ng)
                                alv: all(implies(v in image(Fn[Set[real], Set[real]](lambda w: x & w), r), real_negligible(v)) for v in real_sets) = auto
                                fim: finite(image(Fn[Set[real], Set[real]](lambda w: x & w), r)) = L.finite_image
                                nu: real_negligible(Union(image(Fn[Set[real], Set[real]](lambda w: x & w), r))) = L.real_negligible_unions(fim, alv)
                                for p in real:
                                    if p in x & Union(r):
                                        mm: p in x and p in Union(r) = by(L.member_inter_iff)
                                        mu: (p in Union(r)) == any(p in w and w in r for w in real_sets) = L.member_Union
                                        exu: any(p in w and w in r for w in real_sets) = by(auto, mu, mm)
                                        w = choose(exu)
                                        pw: p in w = auto
                                        wr: w in r = auto
                                        px: p in x = L.conjD1(mm)
                                        both: p in x and p in w = L.conjI(px, pw)
                                        pi: p in x & w = by(L.member_inter_iff, both)
                                        rw: x & w == x & w = auto
                                        cw: x & w == x & w and w in r = L.conjI(rw, wr)
                                        ei: any(x & w == x & v and v in r for v in real_sets) = by(witness=w)
                                        vim: x & w in image(Fn[Set[real], Set[real]](lambda v: x & v), r) = by(L.in_image, ei)
                                        mu2: (p in Union(image(Fn[Set[real], Set[real]](lambda w: x & w), r))) == any(p in v and v in image(Fn[Set[real], Set[real]](lambda w: x & w), r) for v in real_sets) = L.member_Union
                                        e2: any(p in v and v in image(Fn[Set[real], Set[real]](lambda w: x & w), r) for v in real_sets) = by(witness=x & w)
                                        pu: p in Union(image(Fn[Set[real], Set[real]](lambda w: x & w), r)) = by(mu2, e2)
                                alsub: all(implies(p in x & Union(r), p in Union(image(Fn[Set[real], Set[real]](lambda w: x & w), r))) for p in real) = auto
                                sub: x & Union(r) <= Union(image(Fn[Set[real], Set[real]](lambda w: x & w), r)) = by(L.subsetI, alsub)
                                ng2: real_negligible(x & Union(r)) = L.real_negligible_subset(nu, sub)
                                un: has_real_integral(f, i(x) + sum(r, i), x | Union(r)) = L.has_real_integral_union(hx, ih, ng2)
                                ui: Union(insert(x, r)) == x | Union(r) = L.Union_insert
                                sm: sum(insert(x, r), i) == IF(x in r, sum(r, i), i(x) + sum(r, i)) == i(x) + sum(r, i) = by(L.sum_insert, L.if_not_P1)
                                res: has_real_integral(f, sum(insert(x, r), i), Union(insert(x, r))) = by(ui, sm, un)
    k: implies(all(implies(s in t, has_real_integral(f, i(s), s)) for s in real_sets), implies(all(all(implies(s in t, implies(s1 in t, implies(~(s == s1), real_negligible(s & s1)))) for s1 in real_sets) for s in real_sets), has_real_integral(f, sum(t, i), Union(t)))) = induct(L.finite_induct_strong, t)
    return k


# ---------------------------------------------------------------------------
# Continuous functions on the dyadic rationals, additive functions
# ---------------------------------------------------------------------------

@theorem(theory="realintegral")
def real_continuous_on_const_dyadic_rationals(a: real, f: Fn[real, real]):
    given(hc=real_continuous_on(f, Set[real].univ), hi=all(implies(integer(x), f(x) == a) for x in real), hh=all(implies(f(x) == a, f(x / 2) == a) for x in real))
    show(all(f(x) == a for x in real))
    for m in real:
        if integer(m):
            for n in nat:
                p0: power(real(2), nat(0)) == 1 = L.real_nat_power_def_1
                e0: m / power(real(2), nat(0)) == m = by(auto, p0)
                v0: f(m) == a = hi
                b: f(m / power(real(2), nat(0))) == a = by(e0, v0)
                for k in nat:
                    if f(m / power(real(2), k)) == a:
                        h2: f((m / power(real(2), k)) / 2) == a = hh
                        ps: power(real(2), Suc(k)) == real(2) * power(real(2), k) = L.real_nat_power_def_2
                        pp: 0 < power(real(2), k) = L.real_lt_pow2
                        es: (m / power(real(2), k)) / 2 == m / (real(2) * power(real(2), k)) = by(auto, pp)
                        st: f(m / power(real(2), Suc(k))) == a = by(ps, es, h2)
                stp: all(implies(f(m / power(real(2), k)) == a, f(m / power(real(2), Suc(k))) == a) for k in nat) = auto
                res: f(m / power(real(2), n)) == a = induct(L.nat_induct, n)
    dy: all(implies(integer(m), all(f(m / power(real(2), n)) == a for n in nat)) for m in real) = auto
    for x in real:
        if ~(f(x) == a):
            ep: 0 < abs(a - f(x)) = by(arith, ~(f(x) == a))
            xu: x in Set[real].univ = L.member_univ
            ct: all(implies(y in Set[real].univ, all(implies(0 < e, any(0 < d and all(implies(x1 in Set[real].univ and abs(x1 - y) < d, abs(f(x1) - f(y)) < e) for x1 in real) for d in real)) for e in real)) for y in real) = by(L.real_continuous_on_def, hc)
            c1: all(implies(0 < e, any(0 < d and all(implies(x1 in Set[real].univ and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real)) for e in real) = by(ct, xu)
            ex: any(0 < d and all(implies(x1 in Set[real].univ and abs(x1 - x) < d, abs(f(x1) - f(x)) < abs(a - f(x))) for x1 in real) for d in real) = by(c1, ep)
            d = choose(ex)
            d0: 0 < d = auto
            dh: all(implies(x1 in Set[real].univ and abs(x1 - x) < d, abs(f(x1) - f(x)) < abs(a - f(x))) for x1 in real) = auto
            half: real(1) / 2 < 1 = linarith
            ar: any(power(real(1) / 2, n) < d for n in nat) = L.real_arch_pow_inv(d0, half)
            n = choose(ar)
            nd: power(real(1) / 2, n) < d = auto
            p = power(real(2), n)
            pp: 0 < p = L.real_lt_pow2
            pm: power(real(1) / 2 * real(2), n) == power(real(1) / 2, n) * p = L.real_pow_mul
            p1: real(1) / 2 * real(2) == 1 = ring
            po: power(real(1), n) == 1 = L.real_pow_one
            pq: power(real(1) / 2, n) * p == 1 = by(pm, p1, po)
            m = floor(x * p)
            sp: integer(m) and 0 <= x * p - m and x * p - m < 1 = L.floor_spec
            mi: integer(m) = L.conjD1(sp)
            sp2: 0 <= x * p - m and x * p - m < 1 = L.conjD2(sp)
            fl0: 0 <= x * p - m = L.conjD1(sp2)
            fl1: x * p - m < 1 = L.conjD2(sp2)
            u = m / p
            mu: m == u * p = by(auto, pp)
            diff0: x * p - u * p == (x - u) * p = ring
            if ~(x - u < power(real(1) / 2, n)):
                le: power(real(1) / 2, n) <= x - u = by(arith, ~(x - u < power(real(1) / 2, n)))
                p0: 0 <= p = linarith(pp)
                ml: p * power(real(1) / 2, n) <= p * (x - u) = L.real_le_lmul(p0, le)
                c1: p * power(real(1) / 2, n) == power(real(1) / 2, n) * p = ring
                c2: p * (x - u) == x * p - u * p = ring
                bad1: False = by(linarith, ml, c1, c2, mu, fl1, pq)
            nl2: ~(~(x - u < power(real(1) / 2, n))) = L.negI
            l2: x - u < power(real(1) / 2, n) = by(blast, nl2)
            if ~(0 <= x - u):
                ux: 0 < u - x = by(arith, ~(0 <= x - u))
                ml2: 0 < p * (u - x) = L.real_lt_mul(pp, ux)
                c3: p * (u - x) == u * p - x * p = ring
                bad2: False = by(linarith, ml2, c3, mu, fl0)
            nl4: ~(~(0 <= x - u)) = L.negI
            l4: 0 <= x - u = by(blast, nl4)
            cl: abs(u - x) < d = by(arith, l2, l4, nd)
            uu: u in Set[real].univ = L.member_univ
            both: u in Set[real].univ and abs(u - x) < d = L.conjI(uu, cl)
            cv: abs(f(u) - f(x)) < abs(a - f(x)) = dh
            al: all(f(m / power(real(2), k)) == a for k in nat) = dy
            fu: f(u) == a = al
            bad: abs(a - f(x)) < abs(a - f(x)) = by(fu, cv)
            f0: False = by(linarith, bad)
        r: f(x) == a = auto
    res: all(f(x) == a for x in real) = auto
    return res


@theorem(theory="realintegral")
def real_continuous_additive_imp_linear(f: Fn[real, real]):
    given(hc=real_continuous_on(f, Set[real].univ), ha=all(all(f(x + y) == f(x) + f(y) for y in real) for x in real))
    show(all(all(f(a * x) == a * f(x) for x in real) for a in real))
    for a in real:
        for x in real:
            s0: f(real(0) + real(0)) == f(real(0)) + f(real(0)) = ha
            z0: real(0) + real(0) == real(0) = ring
            s1: f(real(0)) == f(real(0)) + f(real(0)) = by(z0, s0)
            f0: f(real(0)) == 0 = linarith(s1)
            for y in real:
                sn: f(y + -y) == f(y) + f(-y) = ha
                zn: y + -y == real(0) = ring
                sn2: f(real(0)) == f(y) + f(-y) = by(zn, sn)
                ng: f(-y) == -f(y) = linarith(sn2, f0)
                sh: f(y / 2 + y / 2) == f(y / 2) + f(y / 2) = ha
                zh: y / 2 + y / 2 == y = ring
                sh2: f(y) == f(y / 2) + f(y / 2) = by(zh, sh)
                hf: f(y / 2) == f(y) / 2 = linarith(sh2)
                for n in nat:
                    zz: real(nat(0)) == real(0) = by(L.real_zero_def)
                    z1: real(nat(0)) * y == real(0) * y == real(0) = by(zz, ring)
                    bl: f(real(nat(0)) * y) == f(real(0)) = by(z1)
                    br: real(nat(0)) * f(y) == real(0) * f(y) == 0 = by(zz, ring)
                    b: f(real(nat(0)) * y) == real(nat(0)) * f(y) = by(bl, br, f0)
                    for k in nat:
                        if f(real(k) * y) == real(k) * f(y):
                            sk: real(Suc(k)) == real(k) + 1 = L.real_of_nat_suc
                            e1: real(Suc(k)) * y == (real(k) + 1) * y == real(k) * y + y = by(sk, ring)
                            e2: f(real(k) * y + y) == f(real(k) * y) + f(y) = ha
                            e3: real(k) * f(y) + f(y) == (real(k) + 1) * f(y) == real(Suc(k)) * f(y) = by(ring, sk)
                            st: f(real(Suc(k)) * y) == real(Suc(k)) * f(y) = by(e1, e2, e3, f(real(k) * y) == real(k) * f(y))
                    stp: all(implies(f(real(k) * y) == real(k) * f(y), f(real(Suc(k)) * y) == real(Suc(k)) * f(y)) for k in nat) = auto
                    res: f(real(n) * y) == real(n) * f(y) = induct(L.nat_induct, n)
            ng_all: all(f(-y) == -f(y) for y in real) = auto
            hf_all: all(f(y / 2) == f(y) / 2 for y in real) = auto
            nm: all(all(f(real(n) * y) == real(n) * f(y) for n in nat) for y in real) = auto
            for z in real:
                if integer(z):
                    iz: integer(z)
                    ex: any(abs(z) == real(n) for n in nat) = by(L.integer_def, iz)
                    n = choose(ex)
                    zn: abs(z) == real(n) = auto
                    a1: all(f(real(n) * y) == real(n) * f(y) for y in real) = auto
                    a2: f(real(n) * x) == real(n) * f(x) = nm
                    if 0 <= z:
                        az: abs(z) == z = by(arith, 0 <= z)
                        zv: z == real(n) = by(arith, az, zn)
                        l1: f(z * x) == f(real(n) * x) = by(zv)
                        l2: z * f(x) == real(n) * f(x) = by(zv)
                        r: f(z * x) - z * f(x) == 0 = by(linarith, l1, l2, a2)
                    else:
                        az2: abs(z) == -z = by(arith, ~(0 <= z))
                        zv2: z == -(real(n)) = by(arith, az2, zn)
                        e1: z * x == -(real(n)) * x == -(real(n) * x) = by(zv2, ring)
                        e2: f(-(real(n) * x)) == -f(real(n) * x) = ng_all
                        e3: f(z * x) == -(real(n) * f(x)) = by(e1, e2, a2)
                        e4: -(real(n) * f(x)) == -(real(n)) * f(x) == z * f(x) = by(ring, zv2)
                        r: f(z * x) - z * f(x) == 0 = by(linarith, e3, e4)
            gi: all(implies(integer(z), f(z * x) - z * f(x) == 0) for z in real) = auto
            for z in real:
                if f(z * x) - z * f(x) == 0:
                    e1: z / 2 * x == (z * x) / 2 = ring
                    e2: f((z * x) / 2) == f(z * x) / 2 = hf_all
                    e3: f(z / 2 * x) == f(z * x) / 2 = by(e1, e2)
                    e4: z / 2 * f(x) == z * f(x) / 2 = ring
                    r: f(z / 2 * x) - z / 2 * f(x) == 0 = by(linarith, e3, e4, f(z * x) - z * f(x) == 0)
            gh: all(implies(f(z * x) - z * f(x) == 0, f(z / 2 * x) - z / 2 * f(x) == 0) for z in real) = auto
            c1: real_continuous_on(lambda t: t, Set[real].univ) = L.real_continuous_on_id
            c2: real_continuous_on(lambda t: t * x, Set[real].univ) = L.real_continuous_on_rmul(c1)
            sub: image(lambda t: t * x, Set[real].univ) <= Set[real].univ = L.subset_univ
            c3: real_continuous_on(f, image(lambda t: t * x, Set[real].univ)) = L.real_continuous_on_subset(hc, sub)
            c4: real_continuous_on(lambda t: f(t * x), Set[real].univ) = L.real_continuous_on_compose(c2, c3)
            c5: real_continuous_on(lambda t: t * f(x), Set[real].univ) = L.real_continuous_on_rmul(c1)
            c6: real_continuous_on(lambda t: f(t * x) - t * f(x), Set[real].univ) = L.real_continuous_on_sub(c4, c5)
            al: all(f(z * x) - z * f(x) == 0 for z in real) = L.real_continuous_on_const_dyadic_rationals(c6, gi, gh)
            at: f(a * x) - a * f(x) == 0 = al
            res: f(a * x) == a * f(x) = linarith(at)
    r: all(all(f(a * x) == a * f(x) for x in real) for a in real) = auto
    return r


# ---------------------------------------------------------------------------
# Bounded open sets and compact sets are measurable
# ---------------------------------------------------------------------------

@theorem(theory="realintegral")
def real_measurable_open(s: Set[real]):
    given(hb=real_bounded(s), ho=real_open(s))
    show(real_measurable(s))
    if ~any(y in s for y in real):
        none: ~any(y in s for y in real)
        for y in real:
            if y in s:
                e9: any(t in s for t in real) = by(witness=y)
                bad9: False = by(auto, e9, none)
            ny: ~(y in s) = L.negI
            em: (y in Set[real]()) == False = L.member_empty_simp
            w9: (y in s) == (y in Set[real]()) = by(auto, ny, em)
        se: s == Set[real]() = L.member_ext
        m0: real_measurable(Set[real]()) = L.real_measurable_empty
        r0: real_measurable(s) = by(se, m0)
    else:
        exb: any(all(implies(x in s, abs(x) <= C) for x in real) for C in real) = by(L.real_bounded_def, hb)
        C0 = choose(exb)
        C0d: all(implies(x in s, abs(x) <= C0) for x in real) = auto
        C = abs(C0) + 1
        absC: 0 <= abs(C0) = L.real_abs_pos
        cc: C0 <= abs(C0) = by(arith)
        C1: 1 <= C = linarith(absC)
        Cp: 0 <= C = linarith(absC)
        for x in real:
            if x in s:
                xb: abs(x) <= C0 = C0d
                lo: -C <= x = by(arith, xb, cc)
                hi: x <= C = by(arith, xb, cc)
                both: -C <= x and x <= C = L.conjI(lo, hi)
                xi: x in real_closed_interval(-C, C) = by(L.in_real_closed_interval, both)
        sub_al: all(implies(x in s, x in real_closed_interval(-C, C)) for x in real) = auto
        sub: s <= real_closed_interval(-C, C) = by(L.subsetI, sub_al)
        if C in s:
            cb: abs(C) <= C0 = C0d
            aC: C <= abs(C) = by(arith)
            bad: False = by(linarith, cb, aC, cc)
        nC: ~(C in s) = L.negI
        # distance to the complement
        exd: any(all(dd(x) == inf({z for z in real if any(z == abs(x - y) and ~(y in s) for y in real)}) for x in real) for dd in Fn[real, real]) = by(witness=Fn[real, real](lambda x: inf({z for z in real if any(z == abs(x - y) and ~(y in s) for y in real)})))
        d = choose(exd)
        dd: all(d(x) == inf({z for z in real if any(z == abs(x - y) and ~(y in s) for y in real)}) for x in real) = auto
        for x in real:
            S = {z for z in real if any(z == abs(x - y) and ~(y in s) for y in real)}
            for y in real:
                if ~(y in s):
                    r1: abs(x - y) == abs(x - y) = auto
                    c1: abs(x - y) == abs(x - y) and ~(y in s) = L.conjI(r1, ~(y in s))
                    e1: any(abs(x - y) == abs(x - w) and ~(w in s) for w in real) = by(witness=y)
                    m1: abs(x - y) in S = by(L.member_collect, e1)
            mem: all(implies(~(y in s), abs(x - y) in S) for y in real) = auto
            mC: abs(x - C) in S = mem
            if S == Set[real]():
                es: S == Set[real]()
                a0: abs(x - C) in Set[real]() = by(es, mC)
                nm: (abs(x - C) in Set[real]()) == False = L.member_empty_simp
                bad0: False = by(auto, a0, nm)
            ne: ~(S == Set[real]()) = L.negI
            for z in real:
                if z in S:
                    m2: (z in S) == any(z == abs(x - w) and ~(w in s) for w in real) = L.member_collect
                    e2: any(z == abs(x - w) and ~(w in s) for w in real) = by(auto, m2, z in S)
                    w = choose(e2)
                    zw: z == abs(x - w) = auto
                    ap: 0 <= abs(x - w) = L.real_abs_pos
                    z0: 0 <= z = by(linarith, zw, ap)
            lb0: all(implies(z in S, 0 <= z) for z in real) = auto
            dx: d(x) == inf(S) = dd
            d0: 0 <= inf(S) = L.real_le_inf(ne, lb0)
            dpos: 0 <= d(x) = by(linarith, dx, d0)
            for y in real:
                if ~(y in s):
                    iny: abs(x - y) in S = mem
                    rr: abs(x - y) <= abs(x - y) = linarith
                    le1: inf(S) <= abs(x - y) = L.real_inf_le(iny, rr, lb0)
                    le2: d(x) <= abs(x - y) = by(linarith, le1, dx)
            upper: all(implies(~(y in s), d(x) <= abs(x - y)) for y in real) = auto
            for b in real:
                if all(implies(~(y in s), b <= abs(x - y)) for y in real):
                    for z in real:
                        if z in S:
                            m3: (z in S) == any(z == abs(x - w) and ~(w in s) for w in real) = L.member_collect
                            e3: any(z == abs(x - w) and ~(w in s) for w in real) = by(auto, m3, z in S)
                            w = choose(e3)
                            zw: z == abs(x - w) = auto
                            nw: ~(w in s) = auto
                            bw: b <= abs(x - w) = auto
                            bz: b <= z = by(linarith, zw, bw)
                    lbz: all(implies(z in S, b <= z) for z in real) = auto
                    gl: b <= inf(S) = L.real_le_inf(ne, lbz)
                    gl2: b <= d(x) = by(linarith, gl, dx)
            great: all(implies(all(implies(~(y in s), b <= abs(x - y)) for y in real), b <= d(x)) for b in real) = auto
        nonneg: all(0 <= d(x) for x in real) = auto
        up: all(all(implies(~(y in s), d(x) <= abs(x - y)) for y in real) for x in real) = auto
        gr: all(all(implies(all(implies(~(y in s), b <= abs(x - y)) for y in real), b <= d(x)) for b in real) for x in real) = auto
        for x in real:
            for x1 in real:
                for y in real:
                    if ~(y in s):
                        u1: d(x) <= abs(x - y) = up
                        tri: abs(x - y) <= abs(x1 - y) + abs(x - x1) = arith
                        k: d(x) - abs(x - x1) <= abs(x1 - y) = by(linarith, u1, tri)
                al: all(implies(~(y in s), d(x) - abs(x - x1) <= abs(x1 - y)) for y in real) = auto
                g1: d(x) - abs(x - x1) <= d(x1) = gr
                lip1: d(x) - d(x1) <= abs(x - x1) = linarith(g1)
        lip: all(all(d(x) - d(x1) <= abs(x - x1) for x1 in real) for x in real) = auto
        for x in real:
            if x in s:
                oc: all(implies(z in s, any(0 < e and all(implies(abs(x1 - z) < e, x1 in s) for x1 in real) for e in real)) for z in real) = by(L.real_open_def, ho)
                ex: any(0 < e and all(implies(abs(x1 - x) < e, x1 in s) for x1 in real) for e in real) = oc
                e = choose(ex)
                e0: 0 < e = auto
                eh: all(implies(abs(x1 - x) < e, x1 in s) for x1 in real) = auto
                for y in real:
                    if ~(y in s):
                        if ~(e <= abs(x - y)):
                            lt: abs(y - x) < e = by(arith, ~(e <= abs(x - y)))
                            ys: y in s = eh
                            bad1: False = by(auto, ys, ~(y in s))
                        nn1: ~(~(e <= abs(x - y))) = L.negI
                        le: e <= abs(x - y) = by(blast, nn1)
                al: all(implies(~(y in s), e <= abs(x - y)) for y in real) = auto
                ge: e <= d(x) = gr
                pos: 0 < d(x) = by(linarith, e0, ge)
        inpos: all(implies(x in s, 0 < d(x)) for x in real) = auto
        for x in real:
            if ~(x in s):
                u2: d(x) <= abs(x - x) = up
                z1: abs(x - x) == 0 = by(arith)
                nx: 0 <= d(x) = nonneg
                z2: d(x) == 0 = by(linarith, u2, z1, nx)
        outzero: all(implies(~(x in s), d(x) == 0) for x in real) = auto
        # the approximating functions
        exf: any(all(all(F(n, x) == min(1, real(n) * d(x)) for x in real) for n in nat) for F in Fn[nat, real, real]) = by(witness=Fn[nat, real, real](lambda n, x: min(1, real(n) * d(x))))
        F = choose(exf)
        Fd: all(all(F(n, x) == min(1, real(n) * d(x)) for x in real) for n in nat) = auto
        for n in nat:
            np: 0 <= real(n) = L.real_pos
            for x in real:
                v: F(n, x) == min(1, real(n) * d(x)) = Fd
                md: min(1, real(n) * d(x)) == (real(1) if real(1) <= real(n) * d(x) else real(n) * d(x)) = L.real_min_def
                nd: 0 <= real(n) * d(x) = L.real_le_mul(np, nonneg)
                if real(1) <= real(n) * d(x):
                    p: (real(1) if real(1) <= real(n) * d(x) else real(n) * d(x)) == real(1) = L.if_P1
                    bnd: 0 <= F(n, x) and F(n, x) <= 1 and F(n, x) <= real(n) * d(x) = by(linarith, v, md, p, real(1) <= real(n) * d(x))
                else:
                    q: (real(1) if real(1) <= real(n) * d(x) else real(n) * d(x)) == real(n) * d(x) = L.if_not_P1
                    bnd: 0 <= F(n, x) and F(n, x) <= 1 and F(n, x) <= real(n) * d(x) = by(linarith, v, md, q, nd, ~(real(1) <= real(n) * d(x)))
        fb: all(all(0 <= F(n, x) and F(n, x) <= 1 and F(n, x) <= real(n) * d(x) for x in real) for n in nat) = auto
        for n in nat:
            np: 0 <= real(n) = L.real_pos
            for x in real:
                for x1 in real:
                    v: F(n, x) == min(1, real(n) * d(x)) = Fd
                    v1: F(n, x1) == min(1, real(n) * d(x1)) = Fd
                    md: min(1, real(n) * d(x)) == (real(1) if real(1) <= real(n) * d(x) else real(n) * d(x)) = L.real_min_def
                    md1: min(1, real(n) * d(x1)) == (real(1) if real(1) <= real(n) * d(x1) else real(n) * d(x1)) = L.real_min_def
                    l1: d(x1) - d(x) <= abs(x1 - x) = lip
                    l2: d(x) - d(x1) <= abs(x - x1) = lip
                    sym: abs(x - x1) == abs(x1 - x) = by(arith)
                    l3: d(x) - d(x1) <= abs(x1 - x) = by(linarith, l2, sym)
                    m1: real(n) * (d(x1) - d(x)) <= real(n) * abs(x1 - x) = L.real_le_lmul(np, l1)
                    m2: real(n) * (d(x) - d(x1)) <= real(n) * abs(x1 - x) = L.real_le_lmul(np, l3)
                    r1: real(n) * (d(x1) - d(x)) == real(n) * d(x1) - real(n) * d(x) = ring
                    r2: real(n) * (d(x) - d(x1)) == real(n) * d(x) - real(n) * d(x1) = ring
                    ap: 0 <= abs(x1 - x) = L.real_abs_pos
                    na: 0 <= real(n) * abs(x1 - x) = L.real_le_mul(np, ap)
                    if real(1) <= real(n) * d(x):
                        p: (real(1) if real(1) <= real(n) * d(x) else real(n) * d(x)) == real(1) = L.if_P1
                        if real(1) <= real(n) * d(x1):
                            p1: (real(1) if real(1) <= real(n) * d(x1) else real(n) * d(x1)) == real(1) = L.if_P1
                            lp: abs(F(n, x1) - F(n, x)) <= real(n) * abs(x1 - x) = by(arith, v, v1, md, md1, p, p1, na)
                        else:
                            q1: (real(1) if real(1) <= real(n) * d(x1) else real(n) * d(x1)) == real(n) * d(x1) = L.if_not_P1
                            lp: abs(F(n, x1) - F(n, x)) <= real(n) * abs(x1 - x) = by(arith, v, v1, md, md1, p, q1, m2, r2, ~(real(1) <= real(n) * d(x1)), real(1) <= real(n) * d(x), na)
                    else:
                        q: (real(1) if real(1) <= real(n) * d(x) else real(n) * d(x)) == real(n) * d(x) = L.if_not_P1
                        if real(1) <= real(n) * d(x1):
                            p1: (real(1) if real(1) <= real(n) * d(x1) else real(n) * d(x1)) == real(1) = L.if_P1
                            lp: abs(F(n, x1) - F(n, x)) <= real(n) * abs(x1 - x) = by(arith, v, v1, md, md1, q, p1, m1, r1, ~(real(1) <= real(n) * d(x)), real(1) <= real(n) * d(x1), na)
                        else:
                            q1: (real(1) if real(1) <= real(n) * d(x1) else real(n) * d(x1)) == real(n) * d(x1) = L.if_not_P1
                            lp: abs(F(n, x1) - F(n, x)) <= real(n) * abs(x1 - x) = by(arith, v, v1, md, md1, q, q1, m1, m2, r1, r2, na)
        lpf: all(all(all(abs(F(n, x1) - F(n, x)) <= real(n) * abs(x1 - x) for x1 in real) for x in real) for n in nat) = auto
        for n in nat:
            np: 0 <= real(n) = L.real_pos
            for x in real:
                if x in real_closed_interval(-C, C):
                    for e in real:
                        if 0 < e:
                            ep: 0 < e
                            n1: 0 < real(n) + 1 = linarith(np)
                            dk = e / (real(n) + 1)
                            kp: 0 < dk = L.real_lt_div(ep, n1)
                            for x1 in real:
                                if x1 in real_closed_interval(-C, C) and abs(x1 - x) < dk:
                                    near: abs(x1 - x) < dk = L.conjD2(x1 in real_closed_interval(-C, C) and abs(x1 - x) < dk)
                                    l: abs(F(n, x1) - F(n, x)) <= real(n) * abs(x1 - x) = lpf
                                    nle: abs(x1 - x) <= dk = linarith(near)
                                    m: real(n) * abs(x1 - x) <= real(n) * dk = L.real_le_lmul(np, nle)
                                    ek: (real(n) + 1) * dk == e = by(auto, n1)
                                    ek2: (real(n) + 1) * dk == real(n) * dk + dk = ring
                                    fin: abs(F(n, x1) - F(n, x)) < e = by(linarith, l, m, ek, ek2, kp)
                            al: all(implies(x1 in real_closed_interval(-C, C) and abs(x1 - x) < dk, abs(F(n, x1) - F(n, x)) < e) for x1 in real) = auto
                            cj: 0 < dk and all(implies(x1 in real_closed_interval(-C, C) and abs(x1 - x) < dk, abs(F(n, x1) - F(n, x)) < e) for x1 in real) = L.conjI(kp, al)
                            exk: any(0 < dl and all(implies(x1 in real_closed_interval(-C, C) and abs(x1 - x) < dl, abs(F(n, x1) - F(n, x)) < e) for x1 in real) for dl in real) = by(witness=dk)
                    ale: all(implies(0 < e, any(0 < dl and all(implies(x1 in real_closed_interval(-C, C) and abs(x1 - x) < dl, abs(F(n, x1) - F(n, x)) < e) for x1 in real) for dl in real)) for e in real) = auto
            alx: all(implies(x in real_closed_interval(-C, C), all(implies(0 < e, any(0 < dl and all(implies(x1 in real_closed_interval(-C, C) and abs(x1 - x) < dl, abs(F(n, x1) - F(n, x)) < e) for x1 in real) for dl in real)) for e in real)) for x in real) = auto
            cont: real_continuous_on(F(n), real_closed_interval(-C, C)) = by(L.real_continuous_on_def, alx)
            integ: real_integrable_on(F(n), real_closed_interval(-C, C)) = L.real_integrable_continuous(cont)
        alint: all(real_integrable_on(F(n), real_closed_interval(-C, C)) for n in nat) = auto
        for n in nat:
            np: 0 <= real(n) = L.real_pos
            for x in real:
                if x in real_closed_interval(-C, C):
                    b1: 0 <= F(n, x) and F(n, x) <= 1 and F(n, x) <= real(n) * d(x) = fb
                    b2: 0 <= F(Suc(n), x) and F(Suc(n), x) <= 1 and F(Suc(n), x) <= real(Suc(n)) * d(x) = fb
                    v: F(n, x) == min(1, real(n) * d(x)) = Fd
                    v1: F(Suc(n), x) == min(1, real(Suc(n)) * d(x)) = Fd
                    md: min(1, real(n) * d(x)) == (real(1) if real(1) <= real(n) * d(x) else real(n) * d(x)) = L.real_min_def
                    md1: min(1, real(Suc(n)) * d(x)) == (real(1) if real(1) <= real(Suc(n)) * d(x) else real(Suc(n)) * d(x)) = L.real_min_def
                    sk: real(Suc(n)) == real(n) + 1 = L.real_of_nat_suc
                    nx: 0 <= d(x) = nonneg
                    nn: real(Suc(n)) * d(x) == (real(n) + 1) * d(x) == real(n) * d(x) + d(x) = by(sk, ring)
                    if real(1) <= real(Suc(n)) * d(x):
                        p1: (real(1) if real(1) <= real(Suc(n)) * d(x) else real(Suc(n)) * d(x)) == real(1) = L.if_P1
                        le: F(n, x) <= F(Suc(n), x) = by(linarith, b1, v1, md1, p1)
                    else:
                        q1: (real(1) if real(1) <= real(Suc(n)) * d(x) else real(Suc(n)) * d(x)) == real(Suc(n)) * d(x) = L.if_not_P1
                        le: F(n, x) <= F(Suc(n), x) = by(linarith, b1, v1, md1, q1, nn, nx)
        mono: all(all(implies(x in real_closed_interval(-C, C), F(n, x) <= F(Suc(n), x)) for x in real) for n in nat) = auto
        exg: any(all(G(x) == (real(1) if x in s else 0) for x in real) for G in Fn[real, real]) = by(witness=Fn[real, real](lambda x: real(1) if x in s else 0))
        G = choose(exg)
        Gd: all(G(x) == (real(1) if x in s else 0) for x in real) = auto
        for x in real:
            if x in real_closed_interval(-C, C):
                g: G(x) == (real(1) if x in s else 0) = Gd
                if x in s:
                    g1: (real(1) if x in s else 0) == real(1) = L.if_P1
                    dp: 0 < d(x) = inpos
                    ar0: all(any(y < real(M) * d(x) for M in nat) for y in real) = L.real_arch(dp)
                    ar: any(real(1) < real(N) * d(x) for N in nat) = ar0
                    N = choose(ar)
                    Nd: real(1) < real(N) * d(x) = auto
                    for e in real:
                        if 0 < e:
                            for n in nat:
                                if N <= n:
                                    nl: real(N) <= real(n) = by(L.real_of_nat_le, N <= n)
                                    nx: 0 <= d(x) = nonneg
                                    pr: d(x) * real(N) <= d(x) * real(n) = L.real_le_lmul(nx, nl)
                                    c1: d(x) * real(N) == real(N) * d(x) = ring
                                    c2: d(x) * real(n) == real(n) * d(x) = ring
                                    big: real(1) <= real(n) * d(x) = by(linarith, pr, c1, c2, Nd)
                                    v: F(n, x) == min(1, real(n) * d(x)) = Fd
                                    md: min(1, real(n) * d(x)) == (real(1) if real(1) <= real(n) * d(x) else real(n) * d(x)) = L.real_min_def
                                    p: (real(1) if real(1) <= real(n) * d(x) else real(n) * d(x)) == real(1) = L.if_P1
                                    one: F(n, x) == 1 = by(linarith, v, md, p)
                                    gx: G(x) == 1 = by(linarith, g, g1)
                                    close: abs(F(n, x) - G(x)) < e = by(arith, one, gx, 0 < e)
                            aln: all(implies(N <= n, abs(F(n, x) - G(x)) < e) for n in nat) = auto
                            exN: any(all(implies(M <= n, abs(F(n, x) - G(x)) < e) for n in nat) for M in nat) = by(witness=N)
                    ale: all(implies(0 < e, any(all(implies(M <= n, abs(F(n, x) - G(x)) < e) for n in nat) for M in nat)) for e in real) = auto
                    lim: tendsto_real(lambda n: F(n, x), G(x), sequentially) = by(L.reallim_sequentially, ale)
                else:
                    g0: (real(1) if x in s else 0) == real(0) = L.if_not_P1
                    gz: G(x) == real(0) = by(g, g0)
                    dz: d(x) == 0 = outzero
                    for n in nat:
                        v: F(n, x) == min(1, real(n) * d(x)) = Fd
                        md: min(1, real(n) * d(x)) == (real(1) if real(1) <= real(n) * d(x) else real(n) * d(x)) = L.real_min_def
                        pz: real(n) * d(x) == real(n) * real(0) == real(0) = by(dz, ring)
                        nle: ~(real(1) <= real(n) * d(x)) = by(arith, pz)
                        q: (real(1) if real(1) <= real(n) * d(x) else real(n) * d(x)) == real(n) * d(x) = L.if_not_P1
                        fz: F(n, x) == real(0) = by(linarith, v, md, q, pz)
                    allz: all(F(n, x) == real(0) for n in nat) = auto
                    fe: Fn[nat, real](lambda n: F(n, x)) == (lambda n: real(0)) = L.extension
                    c0: tendsto_real(lambda n: real(0), real(0), sequentially) = L.reallim_const
                    lim: tendsto_real(lambda n: F(n, x), G(x), sequentially) = by(fe, gz, c0)
        allim: all(implies(x in real_closed_interval(-C, C), tendsto_real(lambda n: F(n, x), G(x), sequentially)) for x in real) = auto
        CC: -C <= C = linarith(Cp)
        z0: real_continuous_on(lambda x: real(0), real_closed_interval(-C, C)) = L.real_continuous_on_const
        o1: real_continuous_on(lambda x: real(1), real_closed_interval(-C, C)) = L.real_continuous_on_const
        iz: real_integrable_on(lambda x: real(0), real_closed_interval(-C, C)) = L.real_integrable_continuous(z0)
        io: real_integrable_on(lambda x: real(1), real_closed_interval(-C, C)) = L.real_integrable_continuous(o1)
        vz: real_integral(real_closed_interval(-C, C), lambda x: real(0)) == real(0) * (C - -C) = L.real_integral_const(CC)
        vo: real_integral(real_closed_interval(-C, C), lambda x: real(1)) == real(1) * (C - -C) = L.real_integral_const(CC)
        for n in nat:
            integ: real_integrable_on(F(n), real_closed_interval(-C, C)) = alint
            for x in real:
                if x in real_closed_interval(-C, C):
                    b1: 0 <= F(n, x) and F(n, x) <= 1 and F(n, x) <= real(n) * d(x) = fb
                    lo1: real(0) <= F(n, x) = by(L.conjD1, b1)
            for x in real:
                if x in real_closed_interval(-C, C):
                    b2: 0 <= F(n, x) and F(n, x) <= 1 and F(n, x) <= real(n) * d(x) = fb
                    hi0: F(n, x) <= 1 and F(n, x) <= real(n) * d(x) = L.conjD2(b2)
                    hi1: F(n, x) <= real(1) = by(L.conjD1, hi0)
            alo: all(implies(x in real_closed_interval(-C, C), real(0) <= F(n, x)) for x in real) = auto
            ahi: all(implies(x in real_closed_interval(-C, C), F(n, x) <= real(1)) for x in real) = auto
            l1: real_integral(real_closed_interval(-C, C), lambda x: real(0)) <= real_integral(real_closed_interval(-C, C), F(n)) = L.real_integral_le(iz, integ, alo)
            l2: real_integral(real_closed_interval(-C, C), F(n)) <= real_integral(real_closed_interval(-C, C), lambda x: real(1)) = L.real_integral_le(integ, io, ahi)
            v0: real(0) * (C - -C) == 0 = ring
            v1: real(1) * (C - -C) == 2 * C = ring
            bb: abs(real_integral(real_closed_interval(-C, C), F(n))) <= 2 * C = by(arith, l1, l2, vz, vo, v0, v1, Cp)
        albb: all(abs(real_integral(real_closed_interval(-C, C), F(n))) <= 2 * C for n in nat) = auto
        for z in real:
            if z in {y for y in real if any(y == real_integral(real_closed_interval(-C, C), F(k)) for k in nat)}:
                m4: (z in {y for y in real if any(y == real_integral(real_closed_interval(-C, C), F(k)) for k in nat)}) == any(z == real_integral(real_closed_interval(-C, C), F(k)) for k in nat) = L.member_collect
                e4: any(z == real_integral(real_closed_interval(-C, C), F(k)) for k in nat) = by(auto, m4, z in {y for y in real if any(y == real_integral(real_closed_interval(-C, C), F(k)) for k in nat)})
                k = choose(e4)
                zk: z == real_integral(real_closed_interval(-C, C), F(k)) = auto
                bk: abs(real_integral(real_closed_interval(-C, C), F(k))) <= 2 * C = albb
                zb: abs(z) <= 2 * C = by(zk, bk)
        abz: all(implies(z in {y for y in real if any(y == real_integral(real_closed_interval(-C, C), F(k)) for k in nat)}, abs(z) <= 2 * C) for z in real) = auto
        exB: any(all(implies(z in {y for y in real if any(y == real_integral(real_closed_interval(-C, C), F(k)) for k in nat)}, abs(z) <= D) for z in real) for D in real) = by(witness=2 * C)
        bdd: real_bounded({y for y in real if any(y == real_integral(real_closed_interval(-C, C), F(k)) for k in nat)}) = by(L.real_bounded_def, exB)
        res: real_integrable_on(G, real_closed_interval(-C, C)) and tendsto_real(lambda k: real_integral(real_closed_interval(-C, C), F(k)), real_integral(real_closed_interval(-C, C), G), sequentially) = L.real_monotone_convergence_increasing(alint, mono, allim, bdd)
        Gi: real_integrable_on(G, real_closed_interval(-C, C)) = L.conjD1(res)
        ge: G == (lambda x: real(1) if x in s else 0) = L.extension
        Gi2: real_integrable_on(lambda x: real(1) if x in s else 0, real_closed_interval(-C, C)) = by(ge, Gi)
        exi: any(has_real_integral(lambda x: real(1) if x in s else 0, i, real_closed_interval(-C, C)) for i in real) = by(L.real_integrable_on_def, Gi2)
        i = choose(exi)
        hi1: has_real_integral(lambda x: real(1) if x in s else 0, i, real_closed_interval(-C, C)) = auto
        rs: has_real_integral(lambda x: real(1), i, s) = by(L.has_real_integral_restrict, sub, hi1)
        hm: has_real_measure(s, i) = by(L.has_real_measure_def, rs)
        exm: any(has_real_measure(s, m) for m in real) = by(witness=i)
        r0: real_measurable(s) = by(L.real_measurable_def, exm)


@theorem(theory="realintegral")
def real_measurable_compact(s: Set[real]):
    given(hc=real_compact(s))
    show(real_measurable(s))
    bc: real_bounded(s) and real_closed(s) = by(L.real_compact_def, hc)
    bs: real_bounded(s) = L.conjD1(bc)
    cs: real_closed(s) = L.conjD2(bc)
    os: real_open(diff(Set[real].univ, s)) = by(L.real_closed_def, cs)
    ex: any(s <= real_closed_interval(-a, a) for a in real) = L.real_bounded_subset_closed_interval_symetric(bs)
    a = choose(ex)
    sa: s <= real_closed_interval(-a, a) = auto
    b = abs(a) + 1
    I = real_open_interval(-b, b)
    oI: real_open(I) = L.real_open_real_interval
    ub: real_bounded(I) = L.real_bounded_real_open_interval
    opd: real_open(I & diff(Set[real].univ, s)) = L.real_open_inter(oI, os)
    for x in real:
        if x in I & diff(Set[real].univ, s):
            both: x in I and x in diff(Set[real].univ, s) = by(L.member_inter_iff)
            xI: x in I = L.conjD1(both)
    al: all(implies(x in I & diff(Set[real].univ, s), x in I) for x in real) = auto
    sub2: I & diff(Set[real].univ, s) <= I = by(L.subsetI, al)
    bd: real_bounded(I & diff(Set[real].univ, s)) = L.real_bounded_subset(ub, sub2)
    mI: real_measurable(I) = L.real_measurable_open(ub, oI)
    mD: real_measurable(I & diff(Set[real].univ, s)) = L.real_measurable_open(bd, opd)
    md: real_measurable(diff(I, I & diff(Set[real].univ, s))) = L.real_measurable_diff(mI, mD)
    for x in real:
        d1: (x in diff(I, I & diff(Set[real].univ, s))) == (x in I and ~(x in I & diff(Set[real].univ, s))) = L.member_diff
        d2: (x in I & diff(Set[real].univ, s)) == (x in I and x in diff(Set[real].univ, s)) = L.member_inter_iff
        d3: (x in diff(Set[real].univ, s)) == (x in Set[real].univ and ~(x in s)) = L.member_diff
        xu: x in Set[real].univ = L.member_univ
        if x in s:
            xa: x in real_closed_interval(-a, a) = by(L.subsetE, sa, x in s)
            q: -a <= x and x <= a = by(L.in_real_closed_interval, xa)
            q1: -a <= x = L.conjD1(q)
            q2: x <= a = L.conjD2(q)
            aa: a <= abs(a) = by(arith)
            lo: -b < x = by(linarith, q1, aa)
            hi: x < b = by(linarith, q2, aa)
            cj: -b < x and x < b = L.conjI(lo, hi)
            xI: x in I = by(L.in_real_open_interval, cj)
            e: (x in diff(I, I & diff(Set[real].univ, s))) == (x in s) = by(blast, d1, d2, d3, xI, x in s, xu)
        else:
            e: (x in diff(I, I & diff(Set[real].univ, s))) == (x in s) = by(blast, d1, d2, d3, ~(x in s), xu)
    se: diff(I, I & diff(Set[real].univ, s)) == s = L.member_ext
    r: real_measurable(s) = by(se, md)


# ---------------------------------------------------------------------------
# Integrability on half-lines and on subintervals of an arbitrary set
# ---------------------------------------------------------------------------

@theorem(theory="realintegral")
def real_integrable_on_halfline(c: real, g: Fn[real, real]):
    given(hg=real_integrable_on(g, Set[real].univ))
    show(real_integrable_on(g, {y for y in real if c <= y}))
    S = {y for y in real if c <= y}
    # integrals over closed intervals
    for u in real:
        for v in real:
            su: real_closed_interval(u, v) <= Set[real].univ = L.subset_univ
            iv: real_integrable_on(g, real_closed_interval(u, v)) = L.real_integrable_on_subinterval(hg, su)
    iall: all(all(real_integrable_on(g, real_closed_interval(u, v)) for v in real) for u in real) = auto
    exU: any(all(U(b) == real_integral(real_closed_interval(c, b), g) for b in real) for U in Fn[real, real]) = by(witness=Fn[real, real](lambda b: real_integral(real_closed_interval(c, b), g)))
    U = choose(exU)
    Ud: all(U(b) == real_integral(real_closed_interval(c, b), g) for b in real) = auto
    I = real_integral(Set[real].univ, g)
    hI: has_real_integral(g, I, Set[real].univ) = L.real_integrable_integral(hg)
    alt: (all(all(real_integrable_on(lambda x: g(x) if x in Set[real].univ else 0, real_closed_interval(a, b)) for b in real) for a in real) and all(implies(0 < e, any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: g(x) if x in Set[real].univ else 0) - I) < e) for b in real) for a in real) for B in real)) for e in real)) = by(L.has_real_integral_alt, hI)
    al2: all(implies(0 < e, any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: g(x) if x in Set[real].univ else 0) - I) < e) for b in real) for a in real) for B in real)) for e in real) = L.conjD2(alt)
    for x in real:
        e0: x in Set[real].univ = L.member_univ
        e1: (g(x) if x in Set[real].univ else 0) == g(x) = L.if_P1
    gu: Fn[real, real](lambda x: g(x) if x in Set[real].univ else 0) == g = L.extension
    absC: 0 <= abs(c) = L.real_abs_pos
    for e in real:
        if 0 < e:
            ep: 0 < e
            h2: 0 < e / 2 = linarith(ep)
            exB: any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: g(x) if x in Set[real].univ else 0) - I) < e / 2) for b in real) for a in real) for B in real) = by(al2, h2)
            B = choose(exB)
            Bp: 0 < B = auto
            Bd: all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: g(x) if x in Set[real].univ else 0) - I) < e / 2) for b in real) for a in real) = auto
            B1 = B + abs(c)
            BB: B <= B1 = linarith(absC)
            cB: -B1 <= c = by(arith, Bp)
            cB2: c <= B1 = by(arith, Bp)
            for b in real:
                if B1 <= b:
                    bb: B <= b = linarith(BB, B1 <= b)
                    cb: c <= b = linarith(cB2, B1 <= b)
                    for x in real:
                        if x in real_closed_interval(-B, B):
                            q: -B <= x and x <= B = by(L.in_real_closed_interval, x in real_closed_interval(-B, B))
                            q1: -B <= x = L.conjD1(q)
                            q2: x <= B = L.conjD2(q)
                            lo: -B1 <= x = linarith(q1, BB)
                            hi: x <= b = linarith(q2, bb)
                            cj: -B1 <= x and x <= b = L.conjI(lo, hi)
                            xi: x in real_closed_interval(-B1, b) = by(L.in_real_closed_interval, cj)
                    sal: all(implies(x in real_closed_interval(-B, B), x in real_closed_interval(-B1, b)) for x in real) = auto
                    sub: real_closed_interval(-B, B) <= real_closed_interval(-B1, b) = by(L.subsetI, sal)
                    near: abs(real_integral(real_closed_interval(-B1, b), lambda x: g(x) if x in Set[real].univ else 0) - I) < e / 2 = Bd
                    near2: abs(real_integral(real_closed_interval(-B1, b), g) - I) < e / 2 = by(gu, near)
                    ib: real_integrable_on(g, real_closed_interval(-B1, b)) = iall
                    cm: real_integral(real_closed_interval(-B1, c), g) + real_integral(real_closed_interval(c, b), g) == real_integral(real_closed_interval(-B1, b), g) = L.real_integral_combine(cB, cb, ib)
                    ub: U(b) == real_integral(real_closed_interval(c, b), g) = Ud
                    res: abs(U(b) + real_integral(real_closed_interval(-B1, c), g) - I) < e / 2 = by(arith, near2, cm, ub)
            albb: all(implies(B1 <= b, abs(U(b) + real_integral(real_closed_interval(-B1, c), g) - I) < e / 2) for b in real) = auto
            for b1 in real:
                for b2 in real:
                    if B1 <= b1:
                        if B1 <= b2:
                            r1: abs(U(b1) + real_integral(real_closed_interval(-B1, c), g) - I) < e / 2 = albb
                            r2: abs(U(b2) + real_integral(real_closed_interval(-B1, c), g) - I) < e / 2 = albb
                            r3: abs(U(b1) - U(b2)) < e = by(arith, r1, r2)
            cau1: all(all(implies(B1 <= b1, implies(B1 <= b2, abs(U(b1) - U(b2)) < e)) for b2 in real) for b1 in real) = auto
            exC: any(all(all(implies(M <= b1, implies(M <= b2, abs(U(b1) - U(b2)) < e)) for b2 in real) for b1 in real) for M in real) = by(witness=B1)
    cauchy: all(implies(0 < e, any(all(all(implies(M <= b1, implies(M <= b2, abs(U(b1) - U(b2)) < e)) for b2 in real) for b1 in real) for M in real)) for e in real) = auto
    # the limit, as a supremum of eventual lower bounds
    T = {y for y in real if any(all(implies(M <= b, y <= U(b)) for b in real) for M in real)}
    one: 0 < real(1) = linarith
    ex1: any(all(all(implies(M <= b1, implies(M <= b2, abs(U(b1) - U(b2)) < real(1))) for b2 in real) for b1 in real) for M in real) = by(cauchy, one)
    M1 = choose(ex1)
    M1d: all(all(implies(M1 <= b1, implies(M1 <= b2, abs(U(b1) - U(b2)) < real(1))) for b2 in real) for b1 in real) = auto
    mm: M1 <= M1 = linarith
    y0 = U(M1) - 1
    for b in real:
        if M1 <= b:
            k2: abs(U(M1) - U(b)) < real(1) = by(M1d, mm, M1 <= b)
            k3: y0 <= U(b) = by(arith, k2)
    y0a: all(implies(M1 <= b, y0 <= U(b)) for b in real) = auto
    y0e: any(all(implies(M <= b, y0 <= U(b)) for b in real) for M in real) = by(witness=M1)
    y0T: y0 in T = by(L.member_collect, y0e)
    if T == Set[real]():
        eT: T == Set[real]()
        a0: y0 in Set[real]() = by(eT, y0T)
        nm: (y0 in Set[real]()) == False = L.member_empty_simp
        bad0: False = by(auto, a0, nm)
    neT: ~(T == Set[real]()) = L.negI
    top = U(M1) + 1
    for y in real:
        if y in T:
            m: (y in T) == any(all(implies(M <= b, y <= U(b)) for b in real) for M in real) = L.member_collect
            ey: any(all(implies(M <= b, y <= U(b)) for b in real) for M in real) = by(auto, m, y in T)
            M = choose(ey)
            Md: all(implies(M <= b, y <= U(b)) for b in real) = auto
            z = max(M, M1)
            zd: z == (M1 if M <= M1 else M) = L.real_max_def
            if M <= M1:
                p: (M1 if M <= M1 else M) == M1 = L.if_P1
                zz: M <= z and M1 <= z = by(linarith, zd, p, M <= M1)
            else:
                q: (M1 if M <= M1 else M) == M = L.if_not_P1
                zz: M <= z and M1 <= z = by(linarith, zd, q, ~(M <= M1))
            z1: M <= z = L.conjD1(zz)
            z2: M1 <= z = L.conjD2(zz)
            v1: y <= U(z) = by(Md, z1)
            k2: abs(U(M1) - U(z)) < real(1) = by(M1d, mm, z2)
            k3: y <= top = by(arith, v1, k2)
    ubT: all(implies(y in T, y <= top) for y in real) = auto
    lim = sup(T)
    for e in real:
        if 0 < e:
            ep: 0 < e
            h4: 0 < e / 4 = linarith(ep)
            ex2: any(all(all(implies(M <= b1, implies(M <= b2, abs(U(b1) - U(b2)) < e / 4)) for b2 in real) for b1 in real) for M in real) = by(cauchy, h4)
            M2 = choose(ex2)
            M2d: all(all(implies(M2 <= b1, implies(M2 <= b2, abs(U(b1) - U(b2)) < e / 4)) for b2 in real) for b1 in real) = auto
            m22: M2 <= M2 = linarith
            y1 = U(M2) - e / 4
            for b in real:
                if M2 <= b:
                    k2: abs(U(M2) - U(b)) < e / 4 = by(M2d, m22, M2 <= b)
                    k3: y1 <= U(b) = by(arith, k2)
            y1a: all(implies(M2 <= b, y1 <= U(b)) for b in real) = auto
            y1e: any(all(implies(M <= b, y1 <= U(b)) for b in real) for M in real) = by(witness=M2)
            y1T: y1 in T = by(L.member_collect, y1e)
            ry: y1 <= y1 = linarith
            low: y1 <= sup(T) = L.real_le_sup(y1T, ry, ubT)
            top2 = U(M2) + e / 4
            for y in real:
                if y in T:
                    m: (y in T) == any(all(implies(M <= b, y <= U(b)) for b in real) for M in real) = L.member_collect
                    ey: any(all(implies(M <= b, y <= U(b)) for b in real) for M in real) = by(auto, m, y in T)
                    M = choose(ey)
                    Md: all(implies(M <= b, y <= U(b)) for b in real) = auto
                    z = max(M, M2)
                    zd: z == (M2 if M <= M2 else M) = L.real_max_def
                    if M <= M2:
                        p: (M2 if M <= M2 else M) == M2 = L.if_P1
                        zz: M <= z and M2 <= z = by(linarith, zd, p, M <= M2)
                    else:
                        q: (M2 if M <= M2 else M) == M = L.if_not_P1
                        zz: M <= z and M2 <= z = by(linarith, zd, q, ~(M <= M2))
                    z1: M <= z = L.conjD1(zz)
                    z2: M2 <= z = L.conjD2(zz)
                    v1: y <= U(z) = by(Md, z1)
                    k2: abs(U(M2) - U(z)) < e / 4 = by(M2d, m22, z2)
                    k3: y <= top2 = by(arith, v1, k2)
            ub2: all(implies(y in T, y <= top2) for y in real) = auto
            high: sup(T) <= top2 = L.real_sup_le(neT, ub2)
            for b in real:
                if M2 <= b:
                    k2: abs(U(M2) - U(b)) < e / 4 = by(M2d, m22, M2 <= b)
                    res: abs(U(b) - lim) < e = by(arith, k2, low, high, ep)
            al3: all(implies(M2 <= b, abs(U(b) - lim) < e) for b in real) = auto
            ex3: any(all(implies(M <= b, abs(U(b) - lim) < e) for b in real) for M in real) = by(witness=M2)
    conv: all(implies(0 < e, any(all(implies(M <= b, abs(U(b) - lim) < e) for b in real) for M in real)) for e in real) = auto
    # the Cauchy-free description of the integral over the half-line
    exh: any(all(h(x) == (g(x) if x in S else 0) for x in real) for h in Fn[real, real]) = by(witness=Fn[real, real](lambda x: g(x) if x in S else 0))
    h = choose(exh)
    hd: all(h(x) == (g(x) if x in S else 0) for x in real) = auto
    for a in real:
        for b in real:
            su: real_closed_interval(a, b) <= Set[real].univ = L.subset_univ
            lo = max(a, c)
            lod: lo == (c if a <= c else a) = L.real_max_def
            if a <= c:
                p: (c if a <= c else a) == c = L.if_P1
                k1: a <= lo and c <= lo = by(linarith, lod, p, a <= c)
                k2: lo <= c = by(linarith, lod, p)
                o: lo <= a or lo <= c = by(blast, k2)
                ka: a <= lo = L.conjD1(k1)
                kc: c <= lo = L.conjD2(k1)
                lp: a <= lo and c <= lo and (lo <= a or lo <= c) = L.conjI(ka, L.conjI(kc, o))
            else:
                q: (c if a <= c else a) == a = L.if_not_P1
                k1: a <= lo and c <= lo = by(linarith, lod, q, ~(a <= c))
                k2: lo <= a = by(linarith, lod, q)
                o: lo <= a or lo <= c = by(blast, k2)
                ka: a <= lo = L.conjD1(k1)
                kc: c <= lo = L.conjD2(k1)
                lp: a <= lo and c <= lo and (lo <= a or lo <= c) = L.conjI(ka, L.conjI(kc, o))
            l1: a <= lo = L.conjD1(lp)
            l23: c <= lo and (lo <= a or lo <= c) = L.conjD2(lp)
            l2: c <= lo = L.conjD1(l23)
            l3: lo <= a or lo <= c = L.conjD2(l23)
            for x in real:
                if x in real_closed_interval(lo, b):
                    q0: lo <= x and x <= b = by(L.in_real_closed_interval, x in real_closed_interval(lo, b))
                    q1: lo <= x = L.conjD1(q0)
                    q2: x <= b = L.conjD2(q0)
                    ax: a <= x = linarith(l1, q1)
                    cj: a <= x and x <= b = L.conjI(ax, q2)
                    xi: x in real_closed_interval(a, b) = by(L.in_real_closed_interval, cj)
            sal: all(implies(x in real_closed_interval(lo, b), x in real_closed_interval(a, b)) for x in real) = auto
            sj: real_closed_interval(lo, b) <= real_closed_interval(a, b) = by(L.subsetI, sal)
            ij: real_integrable_on(g, real_closed_interval(lo, b)) = iall
            hj: has_real_integral(g, real_integral(real_closed_interval(lo, b), g), real_closed_interval(lo, b)) = L.real_integrable_integral(ij)
            hr: has_real_integral(lambda x: g(x) if x in real_closed_interval(lo, b) else 0, real_integral(real_closed_interval(lo, b), g), real_closed_interval(a, b)) = by(L.has_real_integral_restrict, sj, hj)
            for x in real:
                if x in real_closed_interval(a, b):
                    q0: a <= x and x <= b = by(L.in_real_closed_interval, x in real_closed_interval(a, b))
                    q1: a <= x = L.conjD1(q0)
                    q2: x <= b = L.conjD2(q0)
                    hv: h(x) == (g(x) if x in S else 0) = hd
                    mS: (x in S) == (c <= x) = L.member_collect
                    mJ: (x in real_closed_interval(lo, b)) == (lo <= x and x <= b) = L.in_real_closed_interval
                    if c <= x:
                        xs: x in S = by(auto, mS, c <= x)
                        if ~(lo <= x):
                            if lo <= a:
                                bad1: False = by(linarith, lo <= a, q1, ~(lo <= x))
                            else:
                                lc: lo <= c = by(blast, l3, ~(lo <= a))
                                bad2: False = by(linarith, lc, c <= x, ~(lo <= x))
                            bad: False = by(auto, bad1, bad2)
                        nn: ~(~(lo <= x)) = L.negI
                        lx: lo <= x = by(blast, nn)
                        cj: lo <= x and x <= b = L.conjI(lx, q2)
                        xj: x in real_closed_interval(lo, b) = by(auto, mJ, cj)
                        v1: (g(x) if x in S else 0) == g(x) = L.if_P1
                        v2: (g(x) if x in real_closed_interval(lo, b) else 0) == g(x) = L.if_P1
                        eq: (g(x) if x in real_closed_interval(lo, b) else 0) == h(x) = by(hv, v1, v2)
                    else:
                        nxs: ~(x in S) = by(auto, mS, ~(c <= x))
                        if x in real_closed_interval(lo, b):
                            q9: lo <= x and x <= b = by(auto, mJ, x in real_closed_interval(lo, b))
                            lx: lo <= x = L.conjD1(q9)
                            bad3: False = by(linarith, l2, lx, ~(c <= x))
                        nxj: ~(x in real_closed_interval(lo, b)) = L.negI
                        v1: (g(x) if x in S else 0) == 0 = L.if_not_P1
                        v2: (g(x) if x in real_closed_interval(lo, b) else 0) == 0 = L.if_not_P1
                        eq: (g(x) if x in real_closed_interval(lo, b) else 0) == h(x) = by(hv, v1, v2)
            eqa: all(implies(x in real_closed_interval(a, b), Fn[real, real](lambda t: g(t) if t in real_closed_interval(lo, b) else 0)(x) == h(x)) for x in real) = auto
            hh: has_real_integral(h, real_integral(real_closed_interval(lo, b), g), real_closed_interval(a, b)) = L.has_real_integral_eq(eqa, hr)
    hab: all(all(has_real_integral(h, real_integral(real_closed_interval(max(a, c), b), g), real_closed_interval(a, b)) for b in real) for a in real) = auto
    for a in real:
        for b in real:
            for x in real:
                e0: x in Set[real].univ = L.member_univ
                e1: (h(x) if x in Set[real].univ else 0) == h(x) = L.if_P1
            hu: Fn[real, real](lambda x: h(x) if x in Set[real].univ else 0) == h = L.extension
            h1: has_real_integral(h, real_integral(real_closed_interval(max(a, c), b), g), real_closed_interval(a, b)) = hab
            ex6: any(has_real_integral(h, w, real_closed_interval(a, b)) for w in real) = by(witness=real_integral(real_closed_interval(max(a, c), b), g))
            ih: real_integrable_on(h, real_closed_interval(a, b)) = by(L.real_integrable_on_def, ex6)
            ih2: real_integrable_on(lambda x: h(x) if x in Set[real].univ else 0, real_closed_interval(a, b)) = by(hu, ih)
    part1: all(all(real_integrable_on(lambda x: h(x) if x in Set[real].univ else 0, real_closed_interval(a, b)) for b in real) for a in real) = auto
    for e in real:
        if 0 < e:
            ep: 0 < e
            ex4: any(all(implies(M <= b, abs(U(b) - lim) < e) for b in real) for M in real) = by(conv, ep)
            M = choose(ex4)
            Md: all(implies(M <= b, abs(U(b) - lim) < e) for b in real) = auto
            B = abs(M) + abs(c) + 1
            am: 0 <= abs(M) = L.real_abs_pos
            Bp: 0 < B = linarith(am, absC)
            MB: M <= B = by(arith, absC)
            cB: -B <= c = by(arith, am)
            cB2: c <= B = by(arith, am)
            for a in real:
                for b in real:
                    if real_closed_interval(-B, B) <= real_closed_interval(a, b):
                        nB: -B <= B = linarith(Bp)
                        rb: -B <= -B = linarith
                        rc: B <= B = linarith
                        l1: -B <= -B and -B <= B = L.conjI(rb, nB)
                        l2: -B <= B and B <= B = L.conjI(nB, rc)
                        m1: -B in real_closed_interval(-B, B) = by(L.in_real_closed_interval, l1)
                        m2: B in real_closed_interval(-B, B) = by(L.in_real_closed_interval, l2)
                        n1: -B in real_closed_interval(a, b) = by(L.subsetE, real_closed_interval(-B, B) <= real_closed_interval(a, b), m1)
                        n2: B in real_closed_interval(a, b) = by(L.subsetE, real_closed_interval(-B, B) <= real_closed_interval(a, b), m2)
                        o1: a <= -B and -B <= b = by(L.in_real_closed_interval, n1)
                        o2: a <= B and B <= b = by(L.in_real_closed_interval, n2)
                        aB: a <= -B = L.conjD1(o1)
                        Bb: B <= b = L.conjD2(o2)
                        ac: a <= c = linarith(aB, cB)
                        lod: max(a, c) == (c if a <= c else a) = L.real_max_def
                        p: (c if a <= c else a) == c = L.if_P1
                        lc: max(a, c) == c = by(lod, p)
                        h1: has_real_integral(h, real_integral(real_closed_interval(max(a, c), b), g), real_closed_interval(a, b)) = hab
                        h2: has_real_integral(h, real_integral(real_closed_interval(c, b), g), real_closed_interval(a, b)) = by(lc, h1)
                        v: real_integral(real_closed_interval(a, b), h) == real_integral(real_closed_interval(c, b), g) = L.real_integral_unique(h2)
                        mb: M <= b = linarith(MB, Bb)
                        cl: abs(U(b) - lim) < e = by(Md, mb)
                        ub: U(b) == real_integral(real_closed_interval(c, b), g) = Ud
                        for x in real:
                            e0: x in Set[real].univ = L.member_univ
                            e1: (h(x) if x in Set[real].univ else 0) == h(x) = L.if_P1
                        hu: Fn[real, real](lambda x: h(x) if x in Set[real].univ else 0) == h = L.extension
                        r1: abs(real_integral(real_closed_interval(a, b), h) - lim) < e = by(arith, v, ub, cl)
                        r: abs(real_integral(real_closed_interval(a, b), lambda x: h(x) if x in Set[real].univ else 0) - lim) < e = by(hu, r1)
            al5: all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: h(x) if x in Set[real].univ else 0) - lim) < e) for b in real) for a in real) = auto
            cj: 0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: h(x) if x in Set[real].univ else 0) - lim) < e) for b in real) for a in real) = L.conjI(Bp, al5)
            ex5: any(0 < B0 and all(all(implies(real_closed_interval(-B0, B0) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: h(x) if x in Set[real].univ else 0) - lim) < e) for b in real) for a in real) for B0 in real) = by(witness=B)
    part2: all(implies(0 < e, any(0 < B0 and all(all(implies(real_closed_interval(-B0, B0) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: h(x) if x in Set[real].univ else 0) - lim) < e) for b in real) for a in real) for B0 in real)) for e in real) = auto
    both: all(all(real_integrable_on(lambda x: h(x) if x in Set[real].univ else 0, real_closed_interval(a, b)) for b in real) for a in real) and all(implies(0 < e, any(0 < B0 and all(all(implies(real_closed_interval(-B0, B0) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: h(x) if x in Set[real].univ else 0) - lim) < e) for b in real) for a in real) for B0 in real)) for e in real) = L.conjI(part1, part2)
    hH: has_real_integral(h, lim, Set[real].univ) = by(L.has_real_integral_alt, both)
    he: h == (lambda x: g(x) if x in S else 0) = L.extension
    hH2: has_real_integral(lambda x: g(x) if x in S else 0, lim, Set[real].univ) = by(he, hH)
    hS: has_real_integral(g, lim, S) = by(L.has_real_integral_restrict_univ, hH2)
    ex7: any(has_real_integral(g, w, S) for w in real) = by(witness=lim)
    res: real_integrable_on(g, S) = by(L.real_integrable_on_def, ex7)
    return res


@theorem(theory="realintegral")
def real_integrable_on_subinterval_gen(f: Fn[real, real], s: Set[real], t: Set[real]):
    given(hf=real_integrable_on(f, s), ts=t <= s, hi=is_realinterval(t))
    show(real_integrable_on(f, t))
    int3: all(all(all(implies(u in t, implies(v in t, implies(u <= w, implies(w <= v, w in t)))) for w in real) for v in real) for u in real) = by(L.is_realinterval_def, hi)
    exg: any(all(g(x) == (f(x) if x in s else 0) for x in real) for g in Fn[real, real]) = by(witness=Fn[real, real](lambda x: f(x) if x in s else 0))
    g = choose(exg)
    gd: all(g(x) == (f(x) if x in s else 0) for x in real) = auto
    ge: g == (lambda x: f(x) if x in s else 0) = L.extension
    g0: real_integrable_on(lambda x: f(x) if x in s else 0, Set[real].univ) = by(L.real_integrable_restrict_univ, hf)
    gint: real_integrable_on(g, Set[real].univ) = by(ge, g0)
    for x in real:
        if x in t:
            xs: x in s = by(L.subsetE, ts, x in t)
    tsub: all(implies(x in t, x in s) for x in real) = auto
    if ~any(w in t for w in real):
        none: ~any(w in t for w in real)
        for y in real:
            if y in t:
                e9: any(w in t for w in real) = by(witness=y)
                bad9: False = by(auto, e9, none)
            ny: ~(y in t) = L.negI
            em: (y in Set[real]()) == False = L.member_empty_simp
            w9: (y in t) == (y in Set[real]()) = by(auto, ny, em)
        te: t == Set[real]() = L.member_ext
        n0: real_integrable_on(f, Set[real]()) = L.real_integrable_on_empty
        r0: real_integrable_on(f, t) = by(te, n0)
    else:
        ex0: any(w in t for w in real) = auto
        w0 = choose(ex0)
        w0t: w0 in t = auto
        if t == Set[real]():
            et: t == Set[real]()
            a0: w0 in Set[real]() = by(et, w0t)
            nm: (w0 in Set[real]()) == False = L.member_empty_simp
            bad0: False = by(auto, a0, nm)
        tne: ~(t == Set[real]()) = L.negI
        c = inf(t)
        d = sup(t)
        if any(all(implies(x in t, p <= x) for x in real) for p in real):
            below: any(all(implies(x in t, p <= x) for x in real) for p in real)
            for x in real:
                if x in t:
                    bb: any(all(implies(z in t, p <= z) for z in real) for p in real) = below
                    p = choose(bb)
                    pd: all(implies(z in t, p <= z) for z in real) = auto
                    rx: x <= x = linarith
                    cx: inf(t) <= x = L.real_inf_le(x in t, rx, pd)
            clb: all(implies(x in t, c <= x) for x in real) = auto
            if any(all(implies(x in t, x <= q) for x in real) for q in real):
                above: any(all(implies(x in t, x <= q) for x in real) for q in real)
                for x in real:
                    if x in t:
                        aa: any(all(implies(z in t, z <= q) for z in real) for q in real) = above
                        q = choose(aa)
                        qd: all(implies(z in t, z <= q) for z in real) = auto
                        rx: x <= x = linarith
                        xd: x <= sup(t) = L.real_le_sup(x in t, rx, qd)
                dub: all(implies(x in t, x <= d) for x in real) = auto
                exg2: any(all(g2(x) == (f(x) if x in s or x == c or x == d else 0) for x in real) for g2 in Fn[real, real]) = by(witness=Fn[real, real](lambda x: f(x) if x in s or x == c or x == d else 0))
                g2 = choose(exg2)
                g2d: all(g2(x) == (f(x) if x in s or x == c or x == d else 0) for x in real) = auto
                N = insert(c, insert(d, Set[real]()))
                n1: real_negligible(insert(d, Set[real]())) = L.real_negligible_sing
                n2: (real_negligible(N)) == real_negligible(insert(d, Set[real]())) = L.real_negligible_insert
                nN: real_negligible(N) = by(n2, n1)
                for x in real:
                    if x in Set[real].univ - N:
                        md: x in Set[real].univ and ~(x in N) = by(L.member_diff)
                        nx: ~(x in N) = L.conjD2(md)
                        m1: (x in N) == (x == c or x in insert(d, Set[real]())) = L.member_insert
                        m2: (x in insert(d, Set[real]())) == (x == d or x in Set[real]()) = L.member_insert
                        nc: ~(x == c) = by(blast, m1, nx)
                        ndd: ~(x == d) = by(blast, m1, m2, nx)
                        v: g2(x) == (f(x) if x in s or x == c or x == d else 0) = g2d
                        u: g(x) == (f(x) if x in s else 0) = gd
                        if x in s:
                            h1: x in s or x == c or x == d = by(blast, x in s)
                            p1: (f(x) if x in s or x == c or x == d else 0) == f(x) = L.if_P1
                            p2: (f(x) if x in s else 0) == f(x) = L.if_P1
                            e: g2(x) == g(x) = by(v, u, p1, p2)
                        else:
                            h2: ~(x in s or x == c or x == d) = by(blast, ~(x in s), nc, ndd)
                            q1: (f(x) if x in s or x == c or x == d else 0) == 0 = L.if_not_P1
                            q2: (f(x) if x in s else 0) == 0 = L.if_not_P1
                            e: g2(x) == g(x) = by(v, u, q1, q2)
                al: all(implies(x in Set[real].univ - N, g2(x) == g(x)) for x in real) = auto
                g2int: real_integrable_on(g2, Set[real].univ) = L.real_integrable_spike(nN, al, gint)
                I = real_closed_interval(c, d)
                su: I <= Set[real].univ = L.subset_univ
                g2I: real_integrable_on(g2, I) = L.real_integrable_on_subinterval(g2int, su)
                for x in real:
                    if x in I:
                        xc: c <= x and x <= d = by(L.in_real_closed_interval, x in I)
                        cx: c <= x = L.conjD1(xc)
                        xd: x <= d = L.conjD2(xc)
                        v: g2(x) == (f(x) if x in s or x == c or x == d else 0) = g2d
                        if ~(x == c or x == d):
                            lt1: inf(t) < x = by(arith, cx, ~(x == c or x == d))
                            lt2: x < sup(t) = by(arith, xd, ~(x == c or x == d))
                            exlb: any(all(implies(z in t, p <= z) for z in real) for p in real) = below
                            ap1: any(y in t and y < x for y in real) = by(L.inf_approach, tne, exlb, lt1)
                            y = choose(ap1)
                            yt: y in t = auto
                            yx: y < x = auto
                            exub: any(all(implies(z in t, z <= q) for z in real) for q in real) = above
                            ap2: any(z in t and x < z for z in real) = by(L.sup_approach, tne, exub, lt2)
                            z = choose(ap2)
                            zt: z in t = auto
                            xz: x < z = auto
                            l1: y <= x = linarith(yx)
                            l2: x <= z = linarith(xz)
                            xt: x in t = int3(y, z, x)
                            xs: x in s = tsub
                        h1: x in s or x == c or x == d = by(blast, xs)
                        p1: (f(x) if x in s or x == c or x == d else 0) == f(x) = L.if_P1
                        e: g2(x) == f(x) = by(v, p1)
                alI: all(implies(x in I, g2(x) == f(x)) for x in real) = auto
                fI: real_integrable_on(f, I) = L.real_integrable_eq(alI, g2I)
                for x in real:
                    if x in diff(I, t) | diff(t, I):
                        u1: (x in diff(I, t) | diff(t, I)) == (x in diff(I, t) or x in diff(t, I)) = L.member_union_iff
                        u2: (x in diff(I, t)) == (x in I and ~(x in t)) = L.member_diff
                        u3: (x in diff(t, I)) == (x in t and ~(x in I)) = L.member_diff
                        if x in t:
                            cj: c <= x and x <= d = L.conjI(clb, dub)
                            xi: x in I = by(L.in_real_closed_interval, cj)
                            bad: False = by(blast, u1, u2, u3, x in diff(I, t) | diff(t, I), x in t, xi)
                        nt: ~(x in t) = L.negI
                        xI: x in I = by(blast, u1, u2, u3, x in diff(I, t) | diff(t, I), nt)
                        xc: c <= x and x <= d = by(L.in_real_closed_interval, xI)
                        cx: c <= x = L.conjD1(xc)
                        xd: x <= d = L.conjD2(xc)
                        if ~(x == c or x == d):
                            lt1: inf(t) < x = by(arith, cx, ~(x == c or x == d))
                            lt2: x < sup(t) = by(arith, xd, ~(x == c or x == d))
                            exlb: any(all(implies(z in t, p <= z) for z in real) for p in real) = below
                            ap1: any(y in t and y < x for y in real) = by(L.inf_approach, tne, exlb, lt1)
                            y = choose(ap1)
                            yt: y in t = auto
                            yx: y < x = auto
                            exub: any(all(implies(z in t, z <= q) for z in real) for q in real) = above
                            ap2: any(z in t and x < z for z in real) = by(L.sup_approach, tne, exub, lt2)
                            z = choose(ap2)
                            zt: z in t = auto
                            xz: x < z = auto
                            l1: y <= x = linarith(yx)
                            l2: x <= z = linarith(xz)
                            xt: x in t = int3(y, z, x)
                            bad2: False = by(auto, xt, nt)
                        cd: x == c or x == d = by(blast, bad2)
                        m1: (x in N) == (x == c or x in insert(d, Set[real]())) = L.member_insert
                        m2: (x in insert(d, Set[real]())) == (x == d or x in Set[real]()) = L.member_insert
                        xN: x in N = by(blast, m1, m2, cd)
                alN: all(implies(x in diff(I, t) | diff(t, I), x in N) for x in real) = auto
                subN: diff(I, t) | diff(t, I) <= N = by(L.subsetI, alN)
                ng: real_negligible(diff(I, t) | diff(t, I)) = L.real_negligible_subset(nN, subN)
                r1: real_integrable_on(f, t) = L.real_integrable_spike_set(ng, fI)
            else:
                nab: ~any(all(implies(x in t, x <= q) for x in real) for q in real)
                exg3: any(all(g3(x) == (f(x) if x in s or x == c else 0) for x in real) for g3 in Fn[real, real]) = by(witness=Fn[real, real](lambda x: f(x) if x in s or x == c else 0))
                g3 = choose(exg3)
                g3d: all(g3(x) == (f(x) if x in s or x == c else 0) for x in real) = auto
                N = insert(c, Set[real]())
                nN: real_negligible(N) = L.real_negligible_sing
                for x in real:
                    if x in Set[real].univ - N:
                        md: x in Set[real].univ and ~(x in N) = by(L.member_diff)
                        nx: ~(x in N) = L.conjD2(md)
                        m1: (x in N) == (x == c or x in Set[real]()) = L.member_insert
                        nc: ~(x == c) = by(blast, m1, nx)
                        v: g3(x) == (f(x) if x in s or x == c else 0) = g3d
                        u: g(x) == (f(x) if x in s else 0) = gd
                        if x in s:
                            h1: x in s or x == c = by(blast, x in s)
                            p1: (f(x) if x in s or x == c else 0) == f(x) = L.if_P1
                            p2: (f(x) if x in s else 0) == f(x) = L.if_P1
                            e: g3(x) == g(x) = by(v, u, p1, p2)
                        else:
                            h2: ~(x in s or x == c) = by(blast, ~(x in s), nc)
                            q1: (f(x) if x in s or x == c else 0) == 0 = L.if_not_P1
                            q2: (f(x) if x in s else 0) == 0 = L.if_not_P1
                            e: g3(x) == g(x) = by(v, u, q1, q2)
                al: all(implies(x in Set[real].univ - N, g3(x) == g(x)) for x in real) = auto
                g3int: real_integrable_on(g3, Set[real].univ) = L.real_integrable_spike(nN, al, gint)
                H = {y for y in real if c <= y}
                g3H: real_integrable_on(g3, H) = L.real_integrable_on_halfline(g3int)
                for x in real:
                    if x in H:
                        mH0: (x in H) == (c <= x) = L.member_collect
                        cx: c <= x = by(auto, mH0, x in H)
                        v: g3(x) == (f(x) if x in s or x == c else 0) = g3d
                        if ~(x == c):
                            lt1: inf(t) < x = by(arith, cx, ~(x == c))
                            exlb: any(all(implies(z in t, p <= z) for z in real) for p in real) = below
                            ap1: any(y in t and y < x for y in real) = by(L.inf_approach, tne, exlb, lt1)
                            y = choose(ap1)
                            yt: y in t = auto
                            yx: y < x = auto
                            if ~any(z in t and x < z for z in real):
                                nz: ~any(z in t and x < z for z in real)
                                for z in real:
                                    if z in t:
                                        if ~(z <= x):
                                            lz: x < z = by(arith, ~(z <= x))
                                            cz: z in t and x < z = L.conjI(z in t, lz)
                                            ez: any(w in t and x < w for w in real) = by(witness=z)
                                            bz: False = by(auto, ez, nz)
                                        nn1: ~(~(z <= x)) = L.negI
                                        zle: z <= x = by(blast, nn1)
                                alz: all(implies(z in t, z <= x) for z in real) = auto
                                eq: any(all(implies(z in t, z <= q) for z in real) for q in real) = by(witness=x)
                                bad5: False = by(auto, eq, nab)
                            nn2: ~(~any(z in t and x < z for z in real)) = L.negI
                            ap2: any(z in t and x < z for z in real) = by(blast, nn2)
                            z = choose(ap2)
                            zt: z in t = auto
                            xz: x < z = auto
                            l1: y <= x = linarith(yx)
                            l2: x <= z = linarith(xz)
                            xt: x in t = int3(y, z, x)
                            xs: x in s = tsub
                        h1: x in s or x == c = by(blast, xs)
                        p1: (f(x) if x in s or x == c else 0) == f(x) = L.if_P1
                        e: g3(x) == f(x) = by(v, p1)
                alH: all(implies(x in H, g3(x) == f(x)) for x in real) = auto
                fH: real_integrable_on(f, H) = L.real_integrable_eq(alH, g3H)
                for x in real:
                    if x in diff(H, t) | diff(t, H):
                        u1: (x in diff(H, t) | diff(t, H)) == (x in diff(H, t) or x in diff(t, H)) = L.member_union_iff
                        u2: (x in diff(H, t)) == (x in H and ~(x in t)) = L.member_diff
                        u3: (x in diff(t, H)) == (x in t and ~(x in H)) = L.member_diff
                        mH: (x in H) == (c <= x) = L.member_collect
                        if x in t:
                            cx: c <= x = clb
                            xi: x in H = by(auto, mH, cx)
                            bad: False = by(blast, u1, u2, u3, x in diff(H, t) | diff(t, H), x in t, xi)
                        nt: ~(x in t) = L.negI
                        xH: x in H = by(blast, u1, u2, u3, x in diff(H, t) | diff(t, H), nt)
                        cx2: c <= x = by(auto, mH, xH)
                        if ~(x == c):
                            lt1: inf(t) < x = by(arith, cx2, ~(x == c))
                            exlb: any(all(implies(z in t, p <= z) for z in real) for p in real) = below
                            ap1: any(y in t and y < x for y in real) = by(L.inf_approach, tne, exlb, lt1)
                            y = choose(ap1)
                            yt: y in t = auto
                            yx: y < x = auto
                            if ~any(z in t and x < z for z in real):
                                nz: ~any(z in t and x < z for z in real)
                                for z in real:
                                    if z in t:
                                        if ~(z <= x):
                                            lz: x < z = by(arith, ~(z <= x))
                                            cz: z in t and x < z = L.conjI(z in t, lz)
                                            ez: any(w in t and x < w for w in real) = by(witness=z)
                                            bz: False = by(auto, ez, nz)
                                        nn1: ~(~(z <= x)) = L.negI
                                        zle: z <= x = by(blast, nn1)
                                alz: all(implies(z in t, z <= x) for z in real) = auto
                                eq: any(all(implies(z in t, z <= q) for z in real) for q in real) = by(witness=x)
                                bad5: False = by(auto, eq, nab)
                            nn2: ~(~any(z in t and x < z for z in real)) = L.negI
                            ap2: any(z in t and x < z for z in real) = by(blast, nn2)
                            z = choose(ap2)
                            zt: z in t = auto
                            xz: x < z = auto
                            l1: y <= x = linarith(yx)
                            l2: x <= z = linarith(xz)
                            xt: x in t = int3(y, z, x)
                            bad2: False = by(auto, xt, nt)
                        cd: x == c = by(blast, bad2)
                        m1: (x in N) == (x == c or x in Set[real]()) = L.member_insert
                        xN: x in N = by(blast, m1, cd)
                alN: all(implies(x in diff(H, t) | diff(t, H), x in N) for x in real) = auto
                subN: diff(H, t) | diff(t, H) <= N = by(L.subsetI, alN)
                ng: real_negligible(diff(H, t) | diff(t, H)) = L.real_negligible_subset(nN, subN)
                r2: real_integrable_on(f, t) = L.real_integrable_spike_set(ng, fH)
        else:
            nbe: ~any(all(implies(x in t, p <= x) for x in real) for p in real)
            for x in real:
                if ~any(y in t and y < x for y in real):
                    ny: ~any(y in t and y < x for y in real)
                    for y in real:
                        if y in t:
                            if ~(x <= y):
                                ly: y < x = by(arith, ~(x <= y))
                                cy: y in t and y < x = L.conjI(y in t, ly)
                                ey: any(w in t and w < x for w in real) = by(witness=y)
                                by0: False = by(auto, ey, ny)
                            nn: ~(~(x <= y)) = L.negI
                            xy: x <= y = by(blast, nn)
                    aly: all(implies(y in t, x <= y) for y in real) = auto
                    exl: any(all(implies(y in t, p <= y) for y in real) for p in real) = by(witness=x)
                    bad6: False = by(auto, exl, nbe)
                nn3: ~(~any(y in t and y < x for y in real)) = L.negI
                lo1: any(y in t and y < x for y in real) = by(blast, nn3)
            exlo: all(any(y in t and y < x for y in real) for x in real) = auto
            if any(all(implies(x in t, x <= q) for x in real) for q in real):
                above: any(all(implies(x in t, x <= q) for x in real) for q in real)
                for x in real:
                    if x in t:
                        aa: any(all(implies(z in t, z <= q) for z in real) for q in real) = above
                        q = choose(aa)
                        qd: all(implies(z in t, z <= q) for z in real) = auto
                        rx: x <= x = linarith
                        xd: x <= sup(t) = L.real_le_sup(x in t, rx, qd)
                dub: all(implies(x in t, x <= d) for x in real) = auto
                exg4: any(all(g4(x) == (f(x) if x in s or x == d else 0) for x in real) for g4 in Fn[real, real]) = by(witness=Fn[real, real](lambda x: f(x) if x in s or x == d else 0))
                g4 = choose(exg4)
                g4d: all(g4(x) == (f(x) if x in s or x == d else 0) for x in real) = auto
                N = insert(d, Set[real]())
                nN: real_negligible(N) = L.real_negligible_sing
                for x in real:
                    if x in Set[real].univ - N:
                        md: x in Set[real].univ and ~(x in N) = by(L.member_diff)
                        nx: ~(x in N) = L.conjD2(md)
                        m1: (x in N) == (x == d or x in Set[real]()) = L.member_insert
                        nc: ~(x == d) = by(blast, m1, nx)
                        v: g4(x) == (f(x) if x in s or x == d else 0) = g4d
                        u: g(x) == (f(x) if x in s else 0) = gd
                        if x in s:
                            h1: x in s or x == d = by(blast, x in s)
                            p1: (f(x) if x in s or x == d else 0) == f(x) = L.if_P1
                            p2: (f(x) if x in s else 0) == f(x) = L.if_P1
                            e: g4(x) == g(x) = by(v, u, p1, p2)
                        else:
                            h2: ~(x in s or x == d) = by(blast, ~(x in s), nc)
                            q1: (f(x) if x in s or x == d else 0) == 0 = L.if_not_P1
                            q2: (f(x) if x in s else 0) == 0 = L.if_not_P1
                            e: g4(x) == g(x) = by(v, u, q1, q2)
                al: all(implies(x in Set[real].univ - N, g4(x) == g(x)) for x in real) = auto
                g4int: real_integrable_on(g4, Set[real].univ) = L.real_integrable_spike(nN, al, gint)
                exn: any(all(n(y) == -y for y in real) for n in Fn[real, real]) = by(witness=Fn[real, real](lambda y: -y))
                nf0 = choose(exn)
                nfd: all(nf0(y) == -y for y in real) = auto
                for y in real:
                    nv: nf0(y) == uminus(y) = nfd
                nfu: nf0 == uminus = L.extension
                for x in real:
                    m: (x in image(nf0, Set[real].univ)) == any(x == nf0(y) and y in Set[real].univ for y in real) = L.in_image
                    nx: nf0(-x) == -(-x) = nfd
                    xx: x == -(-x) == nf0(-x) = by(ring, nx)
                    nu: -x in Set[real].univ = L.member_univ
                    cj: x == nf0(-x) and -x in Set[real].univ = L.conjI(xx, nu)
                    ex: any(x == nf0(y) and y in Set[real].univ for y in real) = by(witness=-x)
                    xi: x in image(nf0, Set[real].univ) = by(m, ex)
                    xu: x in Set[real].univ = L.member_univ
                    e: (x in image(nf0, Set[real].univ)) == (x in Set[real].univ) = by(blast, xi, xu)
                imu: image(nf0, Set[real].univ) == Set[real].univ = L.member_ext
                k4: real_integrable_on(g4, image(nf0, Set[real].univ)) = by(imu, g4int)
                r4: real_integrable_on(lambda x: g4(-x), Set[real].univ) = by(L.real_integrable_reflect_gen, nfu, k4)
                H = {y for y in real if -d <= y}
                g4H: real_integrable_on(lambda x: g4(-x), H) = L.real_integrable_on_halfline(r4)
                K = {y for y in real if y <= d}
                for x in real:
                    m: (x in image(nf0, H)) == any(x == nf0(y) and y in H for y in real) = L.in_image
                    mK: (x in K) == (x <= d) = L.member_collect
                    if x <= d:
                        nx: nf0(-x) == -(-x) = nfd
                        xx: x == -(-x) == nf0(-x) = by(ring, nx)
                        le: -d <= -x = linarith(x <= d)
                        nu: -x in H = by(L.member_collect, le)
                        cj: x == nf0(-x) and -x in H = L.conjI(xx, nu)
                        ex: any(x == nf0(y) and y in H for y in real) = by(witness=-x)
                        xi: x in image(nf0, H) = by(m, ex)
                        e: (x in image(nf0, H)) == (x in K) = by(blast, xi, mK, x <= d)
                    else:
                        if x in image(nf0, H):
                            ex: any(x == nf0(y) and y in H for y in real) = by(auto, m, x in image(nf0, H))
                            y = choose(ex)
                            xn: x == nf0(y) = auto
                            ny2: nf0(y) == -y = nfd
                            xy: x == -y = by(xn, ny2)
                            yH: y in H = auto
                            dy: -d <= y = by(L.member_collect, yH)
                            bad7: False = by(linarith, xy, dy, ~(x <= d))
                        ni: ~(x in image(nf0, H)) = L.negI
                        e: (x in image(nf0, H)) == (x in K) = by(blast, ni, mK, ~(x <= d))
                imH: image(nf0, H) == K = L.member_ext
                rh: real_integrable_on(lambda x: g4(-x), H) == real_integrable_on(g4, image(nf0, H)) = by(nfu, L.real_integrable_reflect_gen)
                k5: real_integrable_on(g4, image(nf0, H)) = by(rh, g4H)
                g4K: real_integrable_on(g4, K) = by(imH, k5)
                for x in real:
                    if x in K:
                        mK0: (x in K) == (x <= d) = L.member_collect
                        xd: x <= d = by(auto, mK0, x in K)
                        v: g4(x) == (f(x) if x in s or x == d else 0) = g4d
                        if ~(x == d):
                            lt2: x < sup(t) = by(arith, xd, ~(x == d))
                            exub: any(all(implies(z in t, z <= q) for z in real) for q in real) = above
                            ap2: any(z in t and x < z for z in real) = by(L.sup_approach, tne, exub, lt2)
                            z = choose(ap2)
                            zt: z in t = auto
                            xz: x < z = auto
                            ap1: any(y in t and y < x for y in real) = exlo
                            y = choose(ap1)
                            yt: y in t = auto
                            yx: y < x = auto
                            l1: y <= x = linarith(yx)
                            l2: x <= z = linarith(xz)
                            xt: x in t = int3(y, z, x)
                            xs: x in s = tsub
                        h1: x in s or x == d = by(blast, xs)
                        p1: (f(x) if x in s or x == d else 0) == f(x) = L.if_P1
                        e: g4(x) == f(x) = by(v, p1)
                alK: all(implies(x in K, g4(x) == f(x)) for x in real) = auto
                fK: real_integrable_on(f, K) = L.real_integrable_eq(alK, g4K)
                for x in real:
                    if x in diff(K, t) | diff(t, K):
                        u1: (x in diff(K, t) | diff(t, K)) == (x in diff(K, t) or x in diff(t, K)) = L.member_union_iff
                        u2: (x in diff(K, t)) == (x in K and ~(x in t)) = L.member_diff
                        u3: (x in diff(t, K)) == (x in t and ~(x in K)) = L.member_diff
                        mK: (x in K) == (x <= d) = L.member_collect
                        if x in t:
                            xd: x <= d = dub
                            xi: x in K = by(auto, mK, xd)
                            bad: False = by(blast, u1, u2, u3, x in diff(K, t) | diff(t, K), x in t, xi)
                        nt: ~(x in t) = L.negI
                        xK: x in K = by(blast, u1, u2, u3, x in diff(K, t) | diff(t, K), nt)
                        xd2: x <= d = by(auto, mK, xK)
                        if ~(x == d):
                            lt2: x < sup(t) = by(arith, xd2, ~(x == d))
                            exub: any(all(implies(z in t, z <= q) for z in real) for q in real) = above
                            ap2: any(z in t and x < z for z in real) = by(L.sup_approach, tne, exub, lt2)
                            z = choose(ap2)
                            zt: z in t = auto
                            xz: x < z = auto
                            ap1: any(y in t and y < x for y in real) = exlo
                            y = choose(ap1)
                            yt: y in t = auto
                            yx: y < x = auto
                            l1: y <= x = linarith(yx)
                            l2: x <= z = linarith(xz)
                            xt: x in t = int3(y, z, x)
                            bad2: False = by(auto, xt, nt)
                        cd: x == d = by(blast, bad2)
                        m1: (x in N) == (x == d or x in Set[real]()) = L.member_insert
                        xN: x in N = by(blast, m1, cd)
                alN: all(implies(x in diff(K, t) | diff(t, K), x in N) for x in real) = auto
                subN: diff(K, t) | diff(t, K) <= N = by(L.subsetI, alN)
                ng: real_negligible(diff(K, t) | diff(t, K)) = L.real_negligible_subset(nN, subN)
                r3: real_integrable_on(f, t) = L.real_integrable_spike_set(ng, fK)
            else:
                nab2: ~any(all(implies(x in t, x <= q) for x in real) for q in real)
                for x in real:
                    if ~any(z in t and x < z for z in real):
                        nz: ~any(z in t and x < z for z in real)
                        for z in real:
                            if z in t:
                                if ~(z <= x):
                                    lz: x < z = by(arith, ~(z <= x))
                                    cz: z in t and x < z = L.conjI(z in t, lz)
                                    ez: any(w in t and x < w for w in real) = by(witness=z)
                                    bz: False = by(auto, ez, nz)
                                nn1: ~(~(z <= x)) = L.negI
                                zle: z <= x = by(blast, nn1)
                        alz: all(implies(z in t, z <= x) for z in real) = auto
                        eq: any(all(implies(z in t, z <= q) for z in real) for q in real) = by(witness=x)
                        bad5: False = by(auto, eq, nab2)
                    nn2: ~(~any(z in t and x < z for z in real)) = L.negI
                    ap2: any(z in t and x < z for z in real) = by(blast, nn2)
                    z = choose(ap2)
                    zt: z in t = auto
                    xz: x < z = auto
                    ap1: any(y in t and y < x for y in real) = exlo
                    y = choose(ap1)
                    yt: y in t = auto
                    yx: y < x = auto
                    l1: y <= x = linarith(yx)
                    l2: x <= z = linarith(xz)
                    xt: x in t = int3(y, z, x)
                    xs: x in s = tsub
                    e: (x in t) == (x in s) = by(blast, xt, xs)
                te: t == s = L.member_ext
                r4: real_integrable_on(f, t) = by(te, hf)


# The facts of the old theory `integral` that `realintegral` lacked.
NEW += [
    ("real_continuous_floor", {"name": "real_closed_interval_split_l", "ty": "thm", "vars": {"a": "real", "b": "real", "c": "real"}, "prop": "real_closed_interval a b ∩ {x. x ≤ c} = real_closed_interval a (min b c)"}),
    ("real_closed_interval_split_l", {"name": "real_closed_interval_split_r", "ty": "thm", "vars": {"a": "real", "b": "real", "c": "real"}, "prop": "real_closed_interval a b ∩ {x. x ≥ c} = real_closed_interval (max a c) b"}),
    ("real_closed_interval_split_r", {"name": "has_real_integral_split", "ty": "thm", "vars": {"f": "real ⇒ real", "i": "real", "j": "real", "a": "real", "b": "real", "c": "real"}, "prop": "has_real_integral f i (real_closed_interval a b ∩ {x. x ≤ c}) ⟶ has_real_integral f j (real_closed_interval a b ∩ {x. x ≥ c}) ⟶ has_real_integral f (i + j) (real_closed_interval a b)"}),
    ("has_real_integral_split", {"name": "real_integrable_split", "ty": "thm", "vars": {"f": "real ⇒ real", "a": "real", "b": "real", "c": "real"}, "prop": "real_integrable_on f (real_closed_interval a b) ⟶ real_integrable_on f (real_closed_interval a b ∩ {x. x ≤ c}) ∧ real_integrable_on f (real_closed_interval a b ∩ {x. x ≥ c})"}),
    ("real_integrable_split", {"name": "real_integral_split", "ty": "thm", "vars": {"f": "real ⇒ real", "a": "real", "b": "real", "t": "real"}, "prop": "real_integrable_on f (real_closed_interval a b) ⟶ real_integral (real_closed_interval a b) f = real_integral (real_closed_interval a (min b t)) f + real_integral (real_closed_interval (max a t) b) f"}),
    ("real_integral_split", {"name": "real_integral_split_signed", "ty": "thm", "vars": {"f": "real ⇒ real", "a": "real", "b": "real", "t": "real"}, "prop": "a ≤ t ⟶ a ≤ b ⟶ real_integrable_on f (real_closed_interval a (max b t)) ⟶ real_integral (real_closed_interval a b) f = real_integral (real_closed_interval a t) f + (if b < t then -1 else 1) * real_integral (real_closed_interval (min b t) (max b t)) f"}),
    ("real_integral_split_signed", {"name": "has_real_integral_diff", "ty": "thm", "vars": {"f": "real ⇒ real", "i": "real", "j": "real", "s": "real set", "t": "real set"}, "prop": "has_real_integral f i s ⟶ has_real_integral f j t ⟶ real_negligible (diff t s) ⟶ has_real_integral f (i - j) (diff s t)"}),
    ("has_real_integral_diff", {"name": "real_integral_diff", "ty": "thm", "vars": {"f": "real ⇒ real", "s": "real set", "t": "real set"}, "prop": "real_integrable_on f s ⟶ real_integrable_on f t ⟶ real_negligible (diff t s) ⟶ real_integral (diff s t) f = real_integral s f - real_integral t f"}),
    ("real_integral_diff", {"name": "real_integrable_diff", "ty": "thm", "vars": {"f": "real ⇒ real", "s": "real set", "t": "real set"}, "prop": "real_integrable_on f s ⟶ real_integrable_on f t ⟶ t ⊆ s ⟶ real_integrable_on f (diff s t)"}),
    ("real_integrable_diff", {"name": "has_real_integral_pos_ae", "ty": "thm", "vars": {"f": "real ⇒ real", "i": "real", "s": "real set", "t": "real set"}, "prop": "has_real_integral f i s ⟶ real_negligible t ⟶ (∀x. x ∈ diff s t ⟶ 0 ≤ f x) ⟶ 0 ≤ i"}),
    ("has_real_integral_pos_ae", {"name": "real_integral_pos_ae", "ty": "thm", "vars": {"f": "real ⇒ real", "s": "real set", "t": "real set"}, "prop": "real_integrable_on f s ⟶ real_negligible t ⟶ (∀x. x ∈ diff s t ⟶ 0 ≤ f x) ⟶ 0 ≤ real_integral s f"}),
    ("real_integral_pos_ae", {"name": "has_real_integral_translation", "ty": "thm", "vars": {"f": "real ⇒ real", "a": "real", "i": "real", "s": "real set"}, "prop": "has_real_integral (λx. f (a + x)) i s ⟷ has_real_integral f i (image (λx. a + x) s)"}),
    ("has_real_integral_translation", {"name": "real_integral_translation", "ty": "thm", "vars": {"f": "real ⇒ real", "a": "real", "s": "real set"}, "prop": "real_integral s (λx. f (a + x)) = real_integral (image (λx. a + x) s) f"}),
    ("real_integral_translation", {"name": "real_integrable_translation", "ty": "thm", "vars": {"f": "real ⇒ real", "a": "real", "s": "real set"}, "prop": "real_integrable_on (λx. f (a + x)) s ⟷ real_integrable_on f (image (λx. a + x) s)"}),
]


@theorem(theory="realintegral")
def real_closed_interval_split_l(a: real, b: real, c: real):
    show(real_closed_interval(a, b) & {x for x in real if x <= c} == real_closed_interval(a, min(b, c)))
    for x in real:
        i1: (x in real_closed_interval(a, b) & {y for y in real if y <= c}) == (x in real_closed_interval(a, b) and x in {y for y in real if y <= c}) = L.member_inter_iff
        i2: (x in real_closed_interval(a, b)) == (a <= x and x <= b) = L.in_real_closed_interval
        i3: (x in {y for y in real if y <= c}) == (x <= c) = L.member_collect
        i4: (x in real_closed_interval(a, min(b, c))) == (a <= x and x <= min(b, c)) = L.in_real_closed_interval
        md: min(b, c) == (b if b <= c else c) = L.real_min_def
        if b <= c:
            p: (b if b <= c else c) == b = L.if_P1
            m: min(b, c) == b = by(md, p)
            k: (x <= min(b, c)) == (x <= b and x <= c) = by(arith, m, b <= c)
        else:
            q: (b if b <= c else c) == c = L.if_not_P1
            m: min(b, c) == c = by(md, q)
            k: (x <= min(b, c)) == (x <= b and x <= c) = by(arith, m, ~(b <= c))
        e: (x in real_closed_interval(a, b) & {y for y in real if y <= c}) == (x in real_closed_interval(a, min(b, c))) = by(blast, i1, i2, i3, i4, k)
    return L.member_ext


@theorem(theory="realintegral")
def real_closed_interval_split_r(a: real, b: real, c: real):
    show(real_closed_interval(a, b) & {x for x in real if x >= c} == real_closed_interval(max(a, c), b))
    for x in real:
        i1: (x in real_closed_interval(a, b) & {y for y in real if y >= c}) == (x in real_closed_interval(a, b) and x in {y for y in real if y >= c}) = L.member_inter_iff
        i2: (x in real_closed_interval(a, b)) == (a <= x and x <= b) = L.in_real_closed_interval
        i3: (x in {y for y in real if y >= c}) == (x >= c) = L.member_collect
        i4: (x in real_closed_interval(max(a, c), b)) == (max(a, c) <= x and x <= b) = L.in_real_closed_interval
        md: max(a, c) == (c if a <= c else a) = L.real_max_def
        if a <= c:
            p: (c if a <= c else a) == c = L.if_P1
            m: max(a, c) == c = by(md, p)
            k: (max(a, c) <= x) == (a <= x and x >= c) = by(arith, m, a <= c)
        else:
            q: (c if a <= c else a) == a = L.if_not_P1
            m: max(a, c) == a = by(md, q)
            k: (max(a, c) <= x) == (a <= x and x >= c) = by(arith, m, ~(a <= c))
        e: (x in real_closed_interval(a, b) & {y for y in real if y >= c}) == (x in real_closed_interval(max(a, c), b)) = by(blast, i1, i2, i3, i4, k)
    return L.member_ext


@theorem(theory="realintegral")
def has_real_integral_split(f: Fn[real, real], i: real, j: real, a: real, b: real, c: real):
    given(h1=has_real_integral(f, i, real_closed_interval(a, b) & {x for x in real if x <= c}), h2=has_real_integral(f, j, real_closed_interval(a, b) & {x for x in real if x >= c}))
    show(has_real_integral(f, i + j, real_closed_interval(a, b)))
    I = real_closed_interval(a, b)
    L1 = I & {x for x in real if x <= c}
    R1 = I & {x for x in real if x >= c}
    for x in real:
        i1: (x in L1) == (x in I and x in {y for y in real if y <= c}) = L.member_inter_iff
        i2: (x in R1) == (x in I and x in {y for y in real if y >= c}) = L.member_inter_iff
        i3: (x in {y for y in real if y <= c}) == (x <= c) = L.member_collect
        i4: (x in {y for y in real if y >= c}) == (x >= c) = L.member_collect
        i5: (x in L1 & R1) == (x in L1 and x in R1) = L.member_inter_iff
        i6: (x in L1 | R1) == (x in L1 or x in R1) = L.member_union_iff
        i7: (x in insert(c, Set[real]())) == (x == c or x in Set[real]()) = L.member_insert
        o: x <= c or x >= c = by(arith)
        if x in L1 & R1:
            u1: x <= c = by(blast, i1, i3, i5, x in L1 & R1)
            u2: x >= c = by(blast, i2, i4, i5, x in L1 & R1)
            u3: x == c = by(arith, u1, u2)
            u4: x in insert(c, Set[real]()) = by(blast, i7, u3)
        k: (x in L1 | R1) == (x in I) = by(blast, i1, i2, i3, i4, i6, o)
    al: all(implies(x in L1 & R1, x in insert(c, Set[real]())) for x in real) = auto
    sub: L1 & R1 <= insert(c, Set[real]()) = by(L.subsetI, al)
    n0: real_negligible(insert(c, Set[real]())) = L.real_negligible_sing
    ng: real_negligible(L1 & R1) = L.real_negligible_subset(n0, sub)
    u: has_real_integral(f, i + j, L1 | R1) = L.has_real_integral_union(h1, h2, ng)
    ue: L1 | R1 == I = L.member_ext
    r: has_real_integral(f, i + j, I) = by(ue, u)
    return r


@theorem(theory="realintegral")
def real_integrable_split(f: Fn[real, real], a: real, b: real, c: real):
    given(h=real_integrable_on(f, real_closed_interval(a, b)))
    show(real_integrable_on(f, real_closed_interval(a, b) & {x for x in real if x <= c}) and real_integrable_on(f, real_closed_interval(a, b) & {x for x in real if x >= c}))
    I = real_closed_interval(a, b)
    md: min(b, c) == (b if b <= c else c) = L.real_min_def
    if b <= c:
        p: (b if b <= c else c) == b = L.if_P1
        mb: min(b, c) <= b = by(linarith, md, p)
    else:
        q: (b if b <= c else c) == c = L.if_not_P1
        mb: min(b, c) <= b = by(linarith, md, q, ~(b <= c))
    xd: max(a, c) == (c if a <= c else a) = L.real_max_def
    if a <= c:
        p2: (c if a <= c else a) == c = L.if_P1
        ma: a <= max(a, c) = by(linarith, xd, p2, a <= c)
    else:
        q2: (c if a <= c else a) == a = L.if_not_P1
        ma: a <= max(a, c) = by(linarith, xd, q2)
    for x in real:
        if x in real_closed_interval(a, min(b, c)):
            w: a <= x and x <= min(b, c) = by(L.in_real_closed_interval, x in real_closed_interval(a, min(b, c)))
            w1: a <= x = L.conjD1(w)
            w2: x <= min(b, c) = L.conjD2(w)
            w3: x <= b = linarith(w2, mb)
            w4: a <= x and x <= b = L.conjI(w1, w3)
            xi: x in I = by(L.in_real_closed_interval, w4)
    al1: all(implies(x in real_closed_interval(a, min(b, c)), x in I) for x in real) = auto
    s1: real_closed_interval(a, min(b, c)) <= I = by(L.subsetI, al1)
    for x in real:
        if x in real_closed_interval(max(a, c), b):
            w: max(a, c) <= x and x <= b = by(L.in_real_closed_interval, x in real_closed_interval(max(a, c), b))
            w1: max(a, c) <= x = L.conjD1(w)
            w2: x <= b = L.conjD2(w)
            w3: a <= x = linarith(w1, ma)
            w4: a <= x and x <= b = L.conjI(w3, w2)
            xi: x in I = by(L.in_real_closed_interval, w4)
    al2: all(implies(x in real_closed_interval(max(a, c), b), x in I) for x in real) = auto
    s2: real_closed_interval(max(a, c), b) <= I = by(L.subsetI, al2)
    i1: real_integrable_on(f, real_closed_interval(a, min(b, c))) = L.real_integrable_subinterval(h, s1)
    i2: real_integrable_on(f, real_closed_interval(max(a, c), b)) = L.real_integrable_subinterval(h, s2)
    e1: I & {x for x in real if x <= c} == real_closed_interval(a, min(b, c)) = L.real_closed_interval_split_l
    e2: I & {x for x in real if x >= c} == real_closed_interval(max(a, c), b) = L.real_closed_interval_split_r
    j1: real_integrable_on(f, I & {x for x in real if x <= c}) = by(e1, i1)
    j2: real_integrable_on(f, I & {x for x in real if x >= c}) = by(e2, i2)
    return L.conjI(j1, j2)


@theorem(theory="realintegral")
def real_integral_split(f: Fn[real, real], a: real, b: real, t: real):
    given(h=real_integrable_on(f, real_closed_interval(a, b)))
    show(real_integral(real_closed_interval(a, b), f) == real_integral(real_closed_interval(a, min(b, t)), f) + real_integral(real_closed_interval(max(a, t), b), f))
    I = real_closed_interval(a, b)
    both: real_integrable_on(f, I & {x for x in real if x <= t}) and real_integrable_on(f, I & {x for x in real if x >= t}) = L.real_integrable_split(h)
    j1: real_integrable_on(f, I & {x for x in real if x <= t}) = L.conjD1(both)
    j2: real_integrable_on(f, I & {x for x in real if x >= t}) = L.conjD2(both)
    k1: has_real_integral(f, real_integral(I & {x for x in real if x <= t}, f), I & {x for x in real if x <= t}) = L.real_integrable_integral(j1)
    k2: has_real_integral(f, real_integral(I & {x for x in real if x >= t}, f), I & {x for x in real if x >= t}) = L.real_integrable_integral(j2)
    u: has_real_integral(f, real_integral(I & {x for x in real if x <= t}, f) + real_integral(I & {x for x in real if x >= t}, f), I) = L.has_real_integral_split(k1, k2)
    v: real_integral(I, f) == real_integral(I & {x for x in real if x <= t}, f) + real_integral(I & {x for x in real if x >= t}, f) = L.real_integral_unique(u)
    e1: I & {x for x in real if x <= t} == real_closed_interval(a, min(b, t)) = L.real_closed_interval_split_l
    e2: I & {x for x in real if x >= t} == real_closed_interval(max(a, t), b) = L.real_closed_interval_split_r
    return by(v, e1, e2)


@theorem(theory="realintegral")
def real_integral_split_signed(f: Fn[real, real], a: real, b: real, t: real):
    given(hat=a <= t, hab=a <= b, hi=real_integrable_on(f, real_closed_interval(a, max(b, t))))
    show(real_integral(real_closed_interval(a, b), f) == real_integral(real_closed_interval(a, t), f) + (-real(1) if b < t else real(1)) * real_integral(real_closed_interval(min(b, t), max(b, t)), f))
    md: min(b, t) == (b if b <= t else t) = L.real_min_def
    xd: max(b, t) == (t if b <= t else b) = L.real_max_def
    if b < t:
        ble: b <= t = linarith(b < t)
        p1: (b if b <= t else t) == b = L.if_P1
        p2: (t if b <= t else b) == t = L.if_P1
        mn: min(b, t) == b = by(md, p1)
        mx: max(b, t) == t = by(xd, p2)
        hi1: real_integrable_on(f, real_closed_interval(a, t)) = by(mx, hi)
        cm: real_integral(real_closed_interval(a, b), f) + real_integral(real_closed_interval(b, t), f) == real_integral(real_closed_interval(a, t), f) = L.real_integral_combine(hab, ble, hi1)
        sg: (-real(1) if b < t else real(1)) == -real(1) = L.if_P1
        e2: real_integral(real_closed_interval(min(b, t), max(b, t)), f) == real_integral(real_closed_interval(b, t), f) = by(mn, mx)
        v: (-real(1) if b < t else real(1)) * real_integral(real_closed_interval(min(b, t), max(b, t)), f) == -real(1) * real_integral(real_closed_interval(b, t), f) = by(sg, e2)
        w: -real(1) * real_integral(real_closed_interval(b, t), f) == -real_integral(real_closed_interval(b, t), f) = ring
        r: real_integral(real_closed_interval(a, b), f) == real_integral(real_closed_interval(a, t), f) + (-real(1) if b < t else real(1)) * real_integral(real_closed_interval(min(b, t), max(b, t)), f) = by(linarith, cm, v, w)
    else:
        tle: t <= b = by(arith, ~(b < t))
        if b <= t:
            bt: b == t = by(arith, tle, b <= t)
            p1: (b if b <= t else t) == b = L.if_P1
            p2: (t if b <= t else b) == t = L.if_P1
            mn: min(b, t) == t = by(md, p1, bt)
            mx: max(b, t) == b = by(xd, p2, bt)
            mm: min(b, t) == t and max(b, t) == b = L.conjI(mn, mx)
        else:
            q1: (b if b <= t else t) == t = L.if_not_P1
            q2: (t if b <= t else b) == b = L.if_not_P1
            mn: min(b, t) == t = by(md, q1)
            mx: max(b, t) == b = by(xd, q2)
            mm: min(b, t) == t and max(b, t) == b = L.conjI(mn, mx)
        mn2: min(b, t) == t = L.conjD1(mm)
        mx2: max(b, t) == b = L.conjD2(mm)
        hi2: real_integrable_on(f, real_closed_interval(a, b)) = by(mx2, hi)
        cm: real_integral(real_closed_interval(a, t), f) + real_integral(real_closed_interval(t, b), f) == real_integral(real_closed_interval(a, b), f) = L.real_integral_combine(hat, tle, hi2)
        sg: (-real(1) if b < t else real(1)) == real(1) = L.if_not_P1
        e2: real_integral(real_closed_interval(min(b, t), max(b, t)), f) == real_integral(real_closed_interval(t, b), f) = by(mn2, mx2)
        v: (-real(1) if b < t else real(1)) * real_integral(real_closed_interval(min(b, t), max(b, t)), f) == real(1) * real_integral(real_closed_interval(t, b), f) = by(sg, e2)
        w: real(1) * real_integral(real_closed_interval(t, b), f) == real_integral(real_closed_interval(t, b), f) = ring
        r: real_integral(real_closed_interval(a, b), f) == real_integral(real_closed_interval(a, t), f) + (-real(1) if b < t else real(1)) * real_integral(real_closed_interval(min(b, t), max(b, t)), f) = by(linarith, cm, v, w)


@theorem(theory="realintegral")
def has_real_integral_diff(f: Fn[real, real], i: real, j: real, s: Set[real], t: Set[real]):
    given(h1=has_real_integral(f, i, s), h2=has_real_integral(f, j, t), hn=real_negligible(diff(t, s)))
    show(has_real_integral(f, i - j, diff(s, t)))
    u1: has_real_integral(lambda x: f(x) if x in s else 0, i, Set[real].univ) = by(L.has_real_integral_restrict_univ, h1)
    u2: has_real_integral(lambda x: f(x) if x in t else 0, j, Set[real].univ) = by(L.has_real_integral_restrict_univ, h2)
    sb: has_real_integral(lambda x: (f(x) if x in s else 0) - (f(x) if x in t else 0), i - j, Set[real].univ) = L.has_real_integral_sub(u1, u2)
    for x in real:
        if x in Set[real].univ - diff(t, s):
            md0: (x in Set[real].univ - diff(t, s)) == (x in Set[real].univ and ~(x in diff(t, s))) = L.member_diff
            m: x in Set[real].univ and ~(x in diff(t, s)) = by(auto, md0, x in Set[real].univ - diff(t, s))
            nx: ~(x in diff(t, s)) = L.conjD2(m)
            m1: (x in diff(t, s)) == (x in t and ~(x in s)) = L.member_diff
            m2: (x in diff(s, t)) == (x in s and ~(x in t)) = L.member_diff
            if x in s:
                p1: (f(x) if x in s else 0) == f(x) = L.if_P1
                if x in t:
                    nd: ~(x in diff(s, t)) = by(blast, m2, x in t)
                    p2: (f(x) if x in t else 0) == f(x) = L.if_P1
                    q: (f(x) if x in diff(s, t) else 0) == 0 = L.if_not_P1
                    e: (f(x) if x in diff(s, t) else 0) == (f(x) if x in s else 0) - (f(x) if x in t else 0) = by(linarith, p1, p2, q)
                else:
                    yd: x in diff(s, t) = by(blast, m2, x in s, ~(x in t))
                    p2: (f(x) if x in t else 0) == 0 = L.if_not_P1
                    q: (f(x) if x in diff(s, t) else 0) == f(x) = L.if_P1
                    e: (f(x) if x in diff(s, t) else 0) == (f(x) if x in s else 0) - (f(x) if x in t else 0) = by(linarith, p1, p2, q)
            else:
                p1: (f(x) if x in s else 0) == 0 = L.if_not_P1
                nt: ~(x in t) = by(blast, m1, nx, ~(x in s))
                nd: ~(x in diff(s, t)) = by(blast, m2, ~(x in s))
                p2: (f(x) if x in t else 0) == 0 = L.if_not_P1
                q: (f(x) if x in diff(s, t) else 0) == 0 = L.if_not_P1
                e: (f(x) if x in diff(s, t) else 0) == (f(x) if x in s else 0) - (f(x) if x in t else 0) = by(linarith, p1, p2, q)
    al: all(implies(x in Set[real].univ - diff(t, s), Fn[real, real](lambda y: f(y) if y in diff(s, t) else 0)(x) == Fn[real, real](lambda y: (f(y) if y in s else 0) - (f(y) if y in t else 0))(x)) for x in real) = auto
    sp: has_real_integral(lambda x: f(x) if x in diff(s, t) else 0, i - j, Set[real].univ) = L.has_real_integral_spike(hn, al, sb)
    r: has_real_integral(f, i - j, diff(s, t)) = by(L.has_real_integral_restrict_univ, sp)
    return r


@theorem(theory="realintegral")
def real_integral_diff(f: Fn[real, real], s: Set[real], t: Set[real]):
    given(h1=real_integrable_on(f, s), h2=real_integrable_on(f, t), hn=real_negligible(diff(t, s)))
    show(real_integral(diff(s, t), f) == real_integral(s, f) - real_integral(t, f))
    k1: has_real_integral(f, real_integral(s, f), s) = L.real_integrable_integral(h1)
    k2: has_real_integral(f, real_integral(t, f), t) = L.real_integrable_integral(h2)
    k3: has_real_integral(f, real_integral(s, f) - real_integral(t, f), diff(s, t)) = L.has_real_integral_diff(k1, k2, hn)
    return L.real_integral_unique(k3)


@theorem(theory="realintegral")
def real_integrable_diff(f: Fn[real, real], s: Set[real], t: Set[real]):
    given(h1=real_integrable_on(f, s), h2=real_integrable_on(f, t), hs=t <= s)
    show(real_integrable_on(f, diff(s, t)))
    for x in real:
        if x in diff(t, s):
            m: x in t and ~(x in s) = by(L.member_diff)
            xt: x in t = L.conjD1(m)
            ns: ~(x in s) = L.conjD2(m)
            xs: x in s = by(L.subsetE, hs, xt)
            bad: False = by(auto, xs, ns)
        ny: ~(x in diff(t, s)) = L.negI
        em: (x in Set[real]()) == False = L.member_empty_simp
        w: (x in diff(t, s)) == (x in Set[real]()) = by(blast, ny, em)
    ed: diff(t, s) == Set[real]() = L.member_ext
    n0: real_negligible(Set[real]()) = L.real_negligible_empty
    hn: real_negligible(diff(t, s)) = by(ed, n0)
    k1: has_real_integral(f, real_integral(s, f), s) = L.real_integrable_integral(h1)
    k2: has_real_integral(f, real_integral(t, f), t) = L.real_integrable_integral(h2)
    k3: has_real_integral(f, real_integral(s, f) - real_integral(t, f), diff(s, t)) = L.has_real_integral_diff(k1, k2, hn)
    return L.has_real_integral_integrable(k3)


@theorem(theory="realintegral")
def has_real_integral_pos_ae(f: Fn[real, real], i: real, s: Set[real], t: Set[real]):
    given(h=has_real_integral(f, i, s), hn=real_negligible(t), hp=all(implies(x in diff(s, t), 0 <= f(x)) for x in real))
    show(0 <= i)
    exg: any(all(g(x) == (0 if x in t else f(x)) for x in real) for g in Fn[real, real]) = by(witness=Fn[real, real](lambda x: 0 if x in t else f(x)))
    g = choose(exg)
    gd: all(g(x) == (0 if x in t else f(x)) for x in real) = auto
    for x in real:
        if x in diff(s, t):
            m: x in s and ~(x in t) = by(L.member_diff)
            nt: ~(x in t) = L.conjD2(m)
            v: g(x) == (0 if x in t else f(x)) = gd
            q: (0 if x in t else f(x)) == f(x) = L.if_not_P1
            e: g(x) == f(x) = by(v, q)
    al: all(implies(x in diff(s, t), g(x) == f(x)) for x in real) = auto
    sp: has_real_integral(g, i, s) = L.has_real_integral_spike(hn, al, h)
    for x in real:
        if x in s:
            v: g(x) == (0 if x in t else f(x)) = gd
            if x in t:
                p: (0 if x in t else f(x)) == 0 = L.if_P1
                r: 0 <= g(x) = by(linarith, v, p)
            else:
                q: (0 if x in t else f(x)) == f(x) = L.if_not_P1
                md: (x in diff(s, t)) == (x in s and ~(x in t)) = L.member_diff
                xd: x in diff(s, t) = by(blast, md, x in s, ~(x in t))
                fp: 0 <= f(x) = hp
                r: 0 <= g(x) = by(linarith, v, q, fp)
    pos: all(implies(x in s, 0 <= g(x)) for x in real) = auto
    return L.has_real_integral_pos(sp, pos)


@theorem(theory="realintegral")
def real_integral_pos_ae(f: Fn[real, real], s: Set[real], t: Set[real]):
    given(h=real_integrable_on(f, s), hn=real_negligible(t), hp=all(implies(x in diff(s, t), 0 <= f(x)) for x in real))
    show(0 <= real_integral(s, f))
    k: has_real_integral(f, real_integral(s, f), s) = L.real_integrable_integral(h)
    return L.has_real_integral_pos_ae(k, hn, hp)


@theorem(theory="realintegral")
def has_real_integral_translation_univ(g: Fn[real, real], a: real, i: real):
    given(h=has_real_integral(g, i, Set[real].univ))
    show(has_real_integral(lambda x: g(a + x), i, Set[real].univ))
    alt: (all(all(real_integrable_on(lambda x: g(x) if x in Set[real].univ else 0, real_closed_interval(c, d)) for d in real) for c in real) and all(implies(0 < e, any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(c, d), abs(real_integral(real_closed_interval(c, d), lambda x: g(x) if x in Set[real].univ else 0) - i) < e) for d in real) for c in real) for B in real)) for e in real)) = by(L.has_real_integral_alt, h)
    al1: all(all(real_integrable_on(lambda x: g(x) if x in Set[real].univ else 0, real_closed_interval(c, d)) for d in real) for c in real) = L.conjD1(alt)
    al2: all(implies(0 < e, any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(c, d), abs(real_integral(real_closed_interval(c, d), lambda x: g(x) if x in Set[real].univ else 0) - i) < e) for d in real) for c in real) for B in real)) for e in real) = L.conjD2(alt)
    for x in real:
        e0: x in Set[real].univ = L.member_univ
        e1: (g(x) if x in Set[real].univ else 0) == g(x) = L.if_P1
    gu: Fn[real, real](lambda x: g(x) if x in Set[real].univ else 0) == g = L.extension
    for x in real:
        e0: x in Set[real].univ = L.member_univ
        e1: (g(a + x) if x in Set[real].univ else 0) == g(a + x) = L.if_P1
    su: Fn[real, real](lambda x: g(a + x) if x in Set[real].univ else 0) == (lambda x: g(a + x)) = L.extension
    for c in real:
        for d in real:
            i0: real_integrable_on(lambda x: g(x) if x in Set[real].univ else 0, real_closed_interval(a + c, a + d)) = al1
            i1: real_integrable_on(g, real_closed_interval(a + c, a + d)) = by(gu, i0)
            j = real_integral(real_closed_interval(a + c, a + d), g)
            hj: has_real_integral(g, j, real_closed_interval(a + c, a + d)) = L.real_integrable_integral(i1)
            one: ~(real(1) == 0) = by(arith)
            af: has_real_integral(lambda x: g(1 * x + a), real_inverse(abs(real(1))) * j, image(lambda x: real_inverse(real(1)) * (x - a), real_closed_interval(a + c, a + d))) = L.has_real_integral_affinity(hj, one)
            for x in real:
                k1: g(1 * x + a) == g(a + x) = by(auto)
            fe: Fn[real, real](lambda x: g(1 * x + a)) == (lambda x: g(a + x)) = L.extension
            ab: abs(real(1)) == 1 = by(arith)
            iv: real_inverse(real(1)) == 1 = L.real_inv_1
            a1: real_inverse(abs(real(1))) == real_inverse(real(1)) = by(ab)
            a2: real_inverse(abs(real(1))) == real(1) = by(a1, iv)
            cj: real_inverse(abs(real(1))) * j == real(1) * j == j = by(a2, ring)
            for x in real:
                k2: real_inverse(real(1)) * (x - a) == real(1) * (x - a) == -a + x = by(iv, ring)
            me: Fn[real, real](lambda x: real_inverse(real(1)) * (x - a)) == (lambda x: -a + x) = L.extension
            tr: real_closed_interval(-a + (a + c), -a + (a + d)) == image(lambda x: -a + x, real_closed_interval(a + c, a + d)) = L.real_closed_interval_translation
            c1: -a + (a + c) == c = ring
            d1: -a + (a + d) == d = ring
            im: image(lambda x: -a + x, real_closed_interval(a + c, a + d)) == real_closed_interval(c, d) = by(tr, c1, d1)
            sh: has_real_integral(lambda x: g(a + x), j, real_closed_interval(c, d)) = by(fe, me, im, cj, af)
    hsh: all(all(has_real_integral(lambda x: g(a + x), real_integral(real_closed_interval(a + c, a + d), g), real_closed_interval(c, d)) for d in real) for c in real) = auto
    for c in real:
        for d in real:
            h1: has_real_integral(lambda x: g(a + x), real_integral(real_closed_interval(a + c, a + d), g), real_closed_interval(c, d)) = hsh
            ih: real_integrable_on(lambda x: g(a + x), real_closed_interval(c, d)) = L.has_real_integral_integrable(h1)
            ih2: real_integrable_on(lambda x: g(a + x) if x in Set[real].univ else 0, real_closed_interval(c, d)) = by(su, ih)
    part1: all(all(real_integrable_on(lambda x: g(a + x) if x in Set[real].univ else 0, real_closed_interval(c, d)) for d in real) for c in real) = auto
    for e in real:
        if 0 < e:
            ep: 0 < e
            exB: any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(c, d), abs(real_integral(real_closed_interval(c, d), lambda x: g(x) if x in Set[real].univ else 0) - i) < e) for d in real) for c in real) for B in real) = by(al2, ep)
            B = choose(exB)
            Bp: 0 < B = auto
            Bd: all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(c, d), abs(real_integral(real_closed_interval(c, d), lambda x: g(x) if x in Set[real].univ else 0) - i) < e) for d in real) for c in real) = auto
            B2 = B + abs(a)
            aa: 0 <= abs(a) = L.real_abs_pos
            B2p: 0 < B2 = linarith(Bp, aa)
            for c in real:
                for d in real:
                    if real_closed_interval(-B2, B2) <= real_closed_interval(c, d):
                        nB: -B2 <= B2 = linarith(B2p)
                        rb: -B2 <= -B2 = linarith
                        rc: B2 <= B2 = linarith
                        l1: -B2 <= -B2 and -B2 <= B2 = L.conjI(rb, nB)
                        l2: -B2 <= B2 and B2 <= B2 = L.conjI(nB, rc)
                        m1: -B2 in real_closed_interval(-B2, B2) = by(L.in_real_closed_interval, l1)
                        m2: B2 in real_closed_interval(-B2, B2) = by(L.in_real_closed_interval, l2)
                        n1: -B2 in real_closed_interval(c, d) = by(L.subsetE, real_closed_interval(-B2, B2) <= real_closed_interval(c, d), m1)
                        n2: B2 in real_closed_interval(c, d) = by(L.subsetE, real_closed_interval(-B2, B2) <= real_closed_interval(c, d), m2)
                        o1: c <= -B2 and -B2 <= d = by(L.in_real_closed_interval, n1)
                        o2: c <= B2 and B2 <= d = by(L.in_real_closed_interval, n2)
                        cB: c <= -B2 = L.conjD1(o1)
                        Bd2: B2 <= d = L.conjD2(o2)
                        for x in real:
                            if x in real_closed_interval(-B, B):
                                q: -B <= x and x <= B = by(L.in_real_closed_interval, x in real_closed_interval(-B, B))
                                q1: -B <= x = L.conjD1(q)
                                q2: x <= B = L.conjD2(q)
                                lo: a + c <= x = by(arith, q1, cB)
                                hi: x <= a + d = by(arith, q2, Bd2)
                                both: a + c <= x and x <= a + d = L.conjI(lo, hi)
                                xi: x in real_closed_interval(a + c, a + d) = by(L.in_real_closed_interval, both)
                        sal: all(implies(x in real_closed_interval(-B, B), x in real_closed_interval(a + c, a + d)) for x in real) = auto
                        sub: real_closed_interval(-B, B) <= real_closed_interval(a + c, a + d) = by(L.subsetI, sal)
                        near: abs(real_integral(real_closed_interval(a + c, a + d), lambda x: g(x) if x in Set[real].univ else 0) - i) < e = Bd
                        near2: abs(real_integral(real_closed_interval(a + c, a + d), g) - i) < e = by(gu, near)
                        h1: has_real_integral(lambda x: g(a + x), real_integral(real_closed_interval(a + c, a + d), g), real_closed_interval(c, d)) = hsh
                        v: real_integral(real_closed_interval(c, d), lambda x: g(a + x)) == real_integral(real_closed_interval(a + c, a + d), g) = L.real_integral_unique(h1)
                        r1: abs(real_integral(real_closed_interval(c, d), lambda x: g(a + x)) - i) < e = by(v, near2)
                        r: abs(real_integral(real_closed_interval(c, d), lambda x: g(a + x) if x in Set[real].univ else 0) - i) < e = by(su, r1)
            al5: all(all(implies(real_closed_interval(-B2, B2) <= real_closed_interval(c, d), abs(real_integral(real_closed_interval(c, d), lambda x: g(a + x) if x in Set[real].univ else 0) - i) < e) for d in real) for c in real) = auto
            cj: 0 < B2 and all(all(implies(real_closed_interval(-B2, B2) <= real_closed_interval(c, d), abs(real_integral(real_closed_interval(c, d), lambda x: g(a + x) if x in Set[real].univ else 0) - i) < e) for d in real) for c in real) = L.conjI(B2p, al5)
            ex5: any(0 < B0 and all(all(implies(real_closed_interval(-B0, B0) <= real_closed_interval(c, d), abs(real_integral(real_closed_interval(c, d), lambda x: g(a + x) if x in Set[real].univ else 0) - i) < e) for d in real) for c in real) for B0 in real) = by(witness=B2)
    part2: all(implies(0 < e, any(0 < B0 and all(all(implies(real_closed_interval(-B0, B0) <= real_closed_interval(c, d), abs(real_integral(real_closed_interval(c, d), lambda x: g(a + x) if x in Set[real].univ else 0) - i) < e) for d in real) for c in real) for B0 in real)) for e in real) = auto
    both: all(all(real_integrable_on(lambda x: g(a + x) if x in Set[real].univ else 0, real_closed_interval(c, d)) for d in real) for c in real) and all(implies(0 < e, any(0 < B0 and all(all(implies(real_closed_interval(-B0, B0) <= real_closed_interval(c, d), abs(real_integral(real_closed_interval(c, d), lambda x: g(a + x) if x in Set[real].univ else 0) - i) < e) for d in real) for c in real) for B0 in real)) for e in real) = L.conjI(part1, part2)
    res: has_real_integral(lambda x: g(a + x), i, Set[real].univ) = by(L.has_real_integral_alt, both)
    return res


@theorem(theory="realintegral")
def has_real_integral_translation(f: Fn[real, real], a: real, i: real, s: Set[real]):
    show(has_real_integral(lambda x: f(a + x), i, s) == has_real_integral(f, i, image(lambda x: a + x, s)))
    T = image(lambda x: a + x, s)
    exg: any(all(g(y) == (f(y) if y in T else 0) for y in real) for g in Fn[real, real]) = by(witness=Fn[real, real](lambda y: f(y) if y in T else 0))
    g = choose(exg)
    gd: all(g(y) == (f(y) if y in T else 0) for y in real) = auto
    for x in real:
        m: (a + x in T) == any(a + x == a + y and y in s for y in real) = L.in_image
        if x in s:
            rr: a + x == a + x = auto
            cj: a + x == a + x and x in s = L.conjI(rr, x in s)
            ex: any(a + x == a + y and y in s for y in real) = by(witness=x)
            yes: a + x in T = by(m, ex)
            p1: (f(a + x) if a + x in T else 0) == f(a + x) = L.if_P1
            p2: (f(a + x) if x in s else 0) == f(a + x) = L.if_P1
            v: g(a + x) == (f(a + x) if a + x in T else 0) = gd
            e: g(a + x) == (f(a + x) if x in s else 0) = by(v, p1, p2)
        else:
            if a + x in T:
                ex: any(a + x == a + y and y in s for y in real) = by(auto, m, a + x in T)
                y = choose(ex)
                ay: a + x == a + y = auto
                ys: y in s = auto
                xy: x == y = by(arith, ay)
                xs: x in s = by(xy, ys)
                bad: False = by(auto, xs, ~(x in s))
            no: ~(a + x in T) = L.negI
            q1: (f(a + x) if a + x in T else 0) == 0 = L.if_not_P1
            q2: (f(a + x) if x in s else 0) == 0 = L.if_not_P1
            v: g(a + x) == (f(a + x) if a + x in T else 0) = gd
            e: g(a + x) == (f(a + x) if x in s else 0) = by(v, q1, q2)
    ge1: Fn[real, real](lambda x: g(a + x)) == (lambda x: f(a + x) if x in s else 0) = L.extension
    ge2: g == (lambda y: f(y) if y in T else 0) = L.extension
    k1: has_real_integral(lambda x: f(a + x) if x in s else 0, i, Set[real].univ) == has_real_integral(lambda x: f(a + x), i, s) = L.has_real_integral_restrict_univ
    k2: has_real_integral(lambda y: f(y) if y in T else 0, i, Set[real].univ) == has_real_integral(f, i, T) = L.has_real_integral_restrict_univ
    if has_real_integral(g, i, Set[real].univ):
        hh1: has_real_integral(g, i, Set[real].univ)
        fw: has_real_integral(lambda x: g(a + x), i, Set[real].univ) = by(L.has_real_integral_translation_univ, hh1)
    d1: implies(has_real_integral(g, i, Set[real].univ), has_real_integral(lambda x: g(a + x), i, Set[real].univ)) = auto
    if has_real_integral(lambda x: g(a + x), i, Set[real].univ):
        hh2: has_real_integral(lambda x: g(a + x), i, Set[real].univ)
        exq: any(all(q(y) == g(a + y) for y in real) for q in Fn[real, real]) = by(witness=Fn[real, real](lambda y: g(a + y)))
        q = choose(exq)
        qd: all(q(y) == g(a + y) for y in real) = auto
        qe: q == (lambda x: g(a + x)) = L.extension
        hh3: has_real_integral(q, i, Set[real].univ) = by(qe, hh2)
        bw0: has_real_integral(lambda x: q(-a + x), i, Set[real].univ) = by(L.has_real_integral_translation_univ, hh3)
        for x in real:
            k3: a + (-a + x) == x = ring
            k4: g(a + (-a + x)) == g(x) = by(k3)
        for x in real:
            k5: q(-a + x) == g(a + (-a + x)) = qd
            k6: q(-a + x) == g(x) = by(k5, k4)
        be: Fn[real, real](lambda x: q(-a + x)) == g = L.extension
        bw: has_real_integral(g, i, Set[real].univ) = by(be, bw0)
    d2: implies(has_real_integral(lambda x: g(a + x), i, Set[real].univ), has_real_integral(g, i, Set[real].univ)) = auto
    eqv: has_real_integral(lambda x: g(a + x), i, Set[real].univ) == has_real_integral(g, i, Set[real].univ) = by(blast, d1, d2)
    r1: has_real_integral(lambda x: f(a + x), i, s) == has_real_integral(lambda x: g(a + x), i, Set[real].univ) = by(ge1, k1)
    r2: has_real_integral(g, i, Set[real].univ) == has_real_integral(f, i, T) = by(ge2, k2)
    return by(r1, eqv, r2)


@theorem(theory="realintegral")
def real_integral_translation(f: Fn[real, real], a: real, s: Set[real]):
    show(real_integral(s, lambda x: f(a + x)) == real_integral(image(lambda x: a + x, s), f))
    for y in real:
        k: has_real_integral(lambda x: f(a + x), y, s) == has_real_integral(f, y, image(lambda x: a + x, s)) = L.has_real_integral_translation
    pe: Fn[real, bool](lambda y: has_real_integral(lambda x: f(a + x), y, s)) == (lambda y: has_real_integral(f, y, image(lambda x: a + x, s))) = L.extension
    d1: real_integral(s, lambda x: f(a + x)) == The(lambda y: has_real_integral(lambda x: f(a + x), y, s)) = L.real_integral_def
    d2: real_integral(image(lambda x: a + x, s), f) == The(lambda y: has_real_integral(f, y, image(lambda x: a + x, s))) = L.real_integral_def
    return by(d1, d2, pe)


@theorem(theory="realintegral")
def real_integrable_translation(f: Fn[real, real], a: real, s: Set[real]):
    show(real_integrable_on(lambda x: f(a + x), s) == real_integrable_on(f, image(lambda x: a + x, s)))
    for y in real:
        k: has_real_integral(lambda x: f(a + x), y, s) == has_real_integral(f, y, image(lambda x: a + x, s)) = L.has_real_integral_translation
    d1: real_integrable_on(lambda x: f(a + x), s) == any(has_real_integral(lambda x: f(a + x), y, s) for y in real) = L.real_integrable_on_def
    d2: real_integrable_on(f, image(lambda x: a + x, s)) == any(has_real_integral(f, y, image(lambda x: a + x, s)) for y in real) = L.real_integrable_on_def
    pe: Fn[real, bool](lambda y: has_real_integral(lambda x: f(a + x), y, s)) == (lambda y: has_real_integral(f, y, image(lambda x: a + x, s))) = L.extension
    return by(d1, d2, pe)


NEW += [
    ("real_integral_pos_ae", {"name": "has_real_integral_translation_univ", "ty": "thm",
      "vars": {"g": "real ⇒ real", "a": "real", "i": "real"},
      "prop": "has_real_integral g i univ ⟶ has_real_integral (λx. g (a + x)) i univ"}),
]


@theorem(theory="realintegral")
def real_indefinite_integral_continuous(f: Fn[real, real], a: real, b: real, c: real, d: real, e: real):
    given(hf=real_integrable_on(f, real_closed_interval(a, b)), hc=c in real_closed_interval(a, b),
          hd=d in real_closed_interval(a, b), he=0 < e)
    show(any(0 < k and all(all(implies(c1 in real_closed_interval(a, b), implies(d1 in real_closed_interval(a, b),
         implies(abs(c1 - c) <= k, implies(abs(d1 - d) <= k,
         abs(real_integral(real_closed_interval(c1, d1), f) - real_integral(real_closed_interval(c, d), f)) < e))))
         for d1 in real) for c1 in real) for k in real))
    k, hk = choose(L.real_indefinite_integral_continuous_conj(hf, hc, hd, he))
    k0: 0 < k = L.conjD1(hk)
    k1 = L.conjD2(hk)
    for c1 in real:
        for d1 in real:
            if c1 in real_closed_interval(a, b):
                if d1 in real_closed_interval(a, b):
                    if abs(c1 - c) <= k:
                        if abs(d1 - d) <= k:
                            r: abs(real_integral(real_closed_interval(c1, d1), f) - real_integral(real_closed_interval(c, d), f)) < e = by(auto, k1)
    k2: all(all(implies(c1 in real_closed_interval(a, b), implies(d1 in real_closed_interval(a, b),
        implies(abs(c1 - c) <= k, implies(abs(d1 - d) <= k,
        abs(real_integral(real_closed_interval(c1, d1), f) - real_integral(real_closed_interval(c, d), f)) < e))))
        for d1 in real) for c1 in real) = by(auto)
    k3: 0 < k and all(all(implies(c1 in real_closed_interval(a, b), implies(d1 in real_closed_interval(a, b),
        implies(abs(c1 - c) <= k, implies(abs(d1 - d) <= k,
        abs(real_integral(real_closed_interval(c1, d1), f) - real_integral(real_closed_interval(c, d), f)) < e))))
        for d1 in real) for c1 in real) = L.conjI(k0, k2)
    return L.exI(k3, a=k)
