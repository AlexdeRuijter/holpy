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
# Not here: ``has_real_integral_const``. Nothing stored before it gives the integral of a
# function that is not zero; it follows from ``real_fundamental_theorem_of_calculus``, stored later.

from holpy.data.set import setT  # noqa: E402
from holpy.kernel.type import RealType  # noqa: E402
from holpy.pyproof import Domain, Pred, choose, register_domain  # noqa: E402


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
