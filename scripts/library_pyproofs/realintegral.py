# ruff: noqa: F821, F841  (F841: a step that only states a fact is a local name in pyproof)
"""Proofs of ``realintegral`` theorems.

Theorems are listed in the order they have in ``realintegral.json``: each one is compiled
with only the theorems stored before it.

Negligible sets (``real_negligible``). Not here: ``real_negligible_sing`` (no fact stored
before it gives the integral of the indicator of a point on a closed interval) and
``real_negligible_translation`` / ``_rev`` (pyproof cannot state ``image (λx. x + a) s``:
the lambda is typed before the set argument, so ``x`` gets an unresolved type).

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

