# ruff: noqa: F821, F841, F842  (F841, F842: a step that only states a fact is a local name in pyproof)
"""Proofs of ``uniform_law`` theorems: Borel sets, the uniform probability and its expectation."""

from __future__ import annotations


from holpy.kernel.type import TConst, TFun
from holpy.pyproof import (Domain, Fn, L, arith, auto, by, choose, given, implies, linarith, nat,
                           real, register_domain, ring, show, theorem)
from holpy.pyproof.library import (borel_reals, diff, disjoint, event_of, has_expect,
                                   has_real_integral, has_real_measure, prob_space, psum,
                                   random_var, real_closed_interval, real_integrable_on,
                                   real_integral, real_inverse, real_measurable, real_measure,
                                   seq_lim, sequentially, sigma_algebra, tendsto_real, uniform_prob)


@register_domain("real_classes")
def _real_classes(_compiler, _node):
    """``C in real_classes``: ``C`` ranges over the classes of sets of reals."""
    return Domain(TConst("set", TConst("set", TConst("real"))))


@register_domain("real_sets")
def _real_sets(_compiler, _node):
    """``A in real_sets``: ``A`` ranges over the sets of reals."""
    return Domain(TConst("set", TConst("real")))


@register_domain("real_functions")
def _real_functions(_compiler, _node):
    """``g in real_functions``: ``g`` ranges over the functions from reals to reals."""
    return Domain(TFun(TConst("real"), TConst("real")))


@register_domain("set_sequences")
def _set_sequences(_compiler, _node):
    """``S in set_sequences``: ``S`` ranges over the sequences of sets of reals."""
    return Domain(TFun(TConst("nat"), TConst("set", TConst("real"))))


@theorem(theory="uniform_law")
def borel_in(A: Set[real]):
    show((A in borel_reals) == event_of(lambda x: x, A))
    m: (A in {A for A in real_sets if event_of(lambda x: x, A)}) == event_of(lambda x: x, A) = L.member_collect
    return by(L.borel_reals_def, m)


@theorem(theory="uniform_law")
def borel_least(C: Set[Set[real]], A: Set[real]):
    "The Borel sets are the least sigma-algebra with the half-lines."
    s, r, a = given(sigma_algebra(C), random_var(C, lambda x: x), A in borel_reals)
    show(A in C)
    e: event_of(lambda x: x, A) = by(auto, borel_in(A), a)
    return L.event_of_in(e, s, r)


@theorem(theory="uniform_law")
def borel_id():
    show(random_var(borel_reals, lambda x: x))
    for c in real:
        e: event_of(lambda x: x, {w for w in real if w <= c}) = L.event_of_le
        k: {w for w in real if w <= c} in borel_reals = by(auto, borel_in({w for w in real if w <= c}), e)
    return by(L.random_var_def, k)


@theorem(theory="uniform_law")
def borel_sigma():
    show(sigma_algebra(borel_reals))
    e0: event_of(lambda x: x, {w for w in real if True}) = L.event_of_all
    a0: {w for w in real if True} in borel_reals = by(auto, borel_in({w for w in real if True}), e0)
    for A in real_sets:
        if A in borel_reals:
            y: A in borel_reals
            for C in real_classes:
                if sigma_algebra(C):
                    s: sigma_algebra(C)
                    if random_var(C, lambda x: x):
                        r: random_var(C, lambda x: x)
                        b1: A in C = borel_least(s, r, y)
                        b2: {w for w in real if ~(w in A)} in C = L.event_not(s, L.event_member(b1))
                b3: implies(sigma_algebra(C), implies(random_var(C, lambda x: x), {w for w in real if ~(w in A)} in C)) = auto
            e1: event_of(lambda x: x, {w for w in real if ~(w in A)}) = by(L.event_of_def, b3)
            a1: {w for w in real if ~(w in A)} in borel_reals = by(auto, borel_in({w for w in real if ~(w in A)}), e1)
    for S in set_sequences:
        if all(S(n) in borel_reals for n in nat):
            z: all(S(n) in borel_reals for n in nat)
            for C in real_classes:
                if sigma_algebra(C):
                    s: sigma_algebra(C)
                    if random_var(C, lambda x: x):
                        r: random_var(C, lambda x: x)
                        for n in nat:
                            z1: S(n) in borel_reals = z
                            c0: S(n) in C = borel_least(s, r, z1)
                            c1: {w for w in real if w in S(n)} in C = L.event_member(c0)
                        c2: {w for w in real if any(w in S(n) for n in nat)} in C = L.event_ex(s, c1)
                c3: implies(sigma_algebra(C), implies(random_var(C, lambda x: x), {w for w in real if any(w in S(n) for n in nat)} in C)) = auto
            e2: event_of(lambda x: x, {w for w in real if any(w in S(n) for n in nat)}) = by(L.event_of_def, c3)
            a2: {w for w in real if any(w in S(n) for n in nat)} in borel_reals = by(auto, borel_in({w for w in real if any(w in S(n) for n in nat)}), e2)
    return L.sigma_algebraI(a0, a1, a2)


@theorem(theory="uniform_law")
def slab_in(A: Set[real], u: real, v: real, x: real):
    show((x in A & real_closed_interval(u, v)) == ((x in A) & ((u <= x) & (x <= v))))
    a1: (x in A & real_closed_interval(u, v)) == ((x in A) & (x in real_closed_interval(u, v))) = L.member_inter_iff
    a2: (x in real_closed_interval(u, v)) == ((u <= x) & (x <= v)) = L.in_real_closed_interval
    return by(auto, a1, a2)


@theorem(theory="uniform_law")
def slab_half(u: real, v: real, c: real):
    show(real_measurable({w for w in real if w <= c} & real_closed_interval(u, v)))
    for x in real:
        a1: (x in {w for w in real if w <= c} & real_closed_interval(u, v)) == ((x in {w for w in real if w <= c}) & ((u <= x) & (x <= v))) = slab_in
        a2: (x in {w for w in real if w <= c}) == (x <= c) = L.member_collect
        a3: (x in real_closed_interval(u, min(c, v))) == ((u <= x) & (x <= min(c, v))) = L.in_real_closed_interval
        a4: (x <= min(c, v)) == ((x <= c) & (x <= v)) = L.real_le_min
        a: (x in {w for w in real if w <= c} & real_closed_interval(u, v)) == (x in real_closed_interval(u, min(c, v))) = by(auto, a1, a2, a3, a4)
    e: {w for w in real if w <= c} & real_closed_interval(u, v) == real_closed_interval(u, min(c, v)) = L.member_ext(a)
    k: real_measurable(real_closed_interval(u, min(c, v))) = L.real_measurable_real_interval1
    return by(e, k)


@theorem(theory="uniform_law")
def slab_not(A: Set[real], u: real, v: real):
    h = given(real_measurable(A & real_closed_interval(u, v)))
    show(real_measurable({w for w in real if ~(w in A)} & real_closed_interval(u, v)))
    for x in real:
        a1: (x in {w for w in real if ~(w in A)} & real_closed_interval(u, v)) == ((x in {w for w in real if ~(w in A)}) & (x in real_closed_interval(u, v))) = L.member_inter_iff
        a2: (x in {w for w in real if ~(w in A)}) == (~(x in A)) = L.member_collect
        a3: (x in diff(real_closed_interval(u, v), A & real_closed_interval(u, v))) == ((x in real_closed_interval(u, v)) & ~(x in A & real_closed_interval(u, v))) = L.member_diff
        a4: (x in A & real_closed_interval(u, v)) == ((x in A) & (x in real_closed_interval(u, v))) = L.member_inter_iff
        a: (x in {w for w in real if ~(w in A)} & real_closed_interval(u, v)) == (x in diff(real_closed_interval(u, v), A & real_closed_interval(u, v))) = by(auto, a1, a2, a3, a4)
    e: {w for w in real if ~(w in A)} & real_closed_interval(u, v) == diff(real_closed_interval(u, v), A & real_closed_interval(u, v)) = L.member_ext(a)
    i: real_measurable(real_closed_interval(u, v)) = L.real_measurable_real_interval1
    k: real_measurable(diff(real_closed_interval(u, v), A & real_closed_interval(u, v))) = L.real_measurable_diff(i, h)
    return by(e, k)


@theorem(theory="uniform_law")
def slab_union(S: Fn[nat, Set[real]], u: real, v: real):
    show(Union({y for y in real_sets if any(y == S(n) & real_closed_interval(u, v) for n in nat)}) == {w for w in real if any(w in S(n) for n in nat)} & real_closed_interval(u, v))

    def slabs(n: nat):
        return S(n) & real_closed_interval(u, v)

    for x in real:
        a1: (x in Union({y for y in real_sets if any(y == S(n) & real_closed_interval(u, v) for n in nat)})) == any(x in S(n) & real_closed_interval(u, v) for n in nat) = L.member_Union_range(s=slabs)
        for n in nat:
            a2: (x in S(n) & real_closed_interval(u, v)) == ((x in S(n)) & (x in real_closed_interval(u, v))) = L.member_inter_iff
        a3: (x in {w for w in real if any(w in S(n) for n in nat)} & real_closed_interval(u, v)) == ((x in {w for w in real if any(w in S(n) for n in nat)}) & (x in real_closed_interval(u, v))) = L.member_inter_iff
        a4: (x in {w for w in real if any(w in S(n) for n in nat)}) == any(x in S(n) for n in nat) = L.member_collect
        if any(x in S(n) & real_closed_interval(u, v) for n in nat):
            n, hn = choose(any(x in S(n) & real_closed_interval(u, v) for n in nat))
            b1: (x in S(n)) & (x in real_closed_interval(u, v)) = by(auto, a2, hn)
            b2: x in S(n) = L.conjD1(b1)
            b3: any(x in S(n) for n in nat) = by(b2, witness=n)
            one: any(x in S(n) for n in nat) & (x in real_closed_interval(u, v)) = L.conjI(b3, L.conjD2(b1))
        if any(x in S(n) for n in nat) & (x in real_closed_interval(u, v)):
            y: any(x in S(n) for n in nat) & (x in real_closed_interval(u, v))
            n, hn = choose(L.conjD1(y))
            c1: x in S(n) & real_closed_interval(u, v) = by(auto, a2, hn, L.conjD2(y))
            two: any(x in S(n) & real_closed_interval(u, v) for n in nat) = by(c1, witness=n)
        a: (x in Union({y for y in real_sets if any(y == S(n) & real_closed_interval(u, v) for n in nat)})) == (x in {w for w in real if any(w in S(n) for n in nat)} & real_closed_interval(u, v)) = by(auto, a1, a3, a4, one, two)
    return L.member_ext(a)


@theorem(theory="uniform_law")
def slab_unions(S: Fn[nat, Set[real]], u: real, v: real):
    h = given(all(real_measurable(S(n) & real_closed_interval(u, v)) for n in nat))
    show(real_measurable({w for w in real if any(w in S(n) for n in nat)} & real_closed_interval(u, v)))

    def slabs(n: nat):
        return S(n) & real_closed_interval(u, v)

    i: real_measurable(real_closed_interval(u, v)) = L.real_measurable_real_interval1
    for n in nat:
        m: real_measurable(Union({y for y in real_sets if any((y == S(k) & real_closed_interval(u, v)) & (k <= n) for k in nat)})) = L.real_measurable_Union_upto(h, s=slabs)
        for x in real:
            if x in Union({y for y in real_sets if any((y == S(k) & real_closed_interval(u, v)) & (k <= n) for k in nat)}):
                y: x in Union({y for y in real_sets if any((y == S(k) & real_closed_interval(u, v)) & (k <= n) for k in nat)})
                a1: (x in Union({y for y in real_sets if any((y == S(k) & real_closed_interval(u, v)) & (k <= n) for k in nat)})) == any((x in S(k) & real_closed_interval(u, v)) & (k <= n) for k in nat) = L.member_Union_upto(s=slabs)
                a2: any((x in S(k) & real_closed_interval(u, v)) & (k <= n) for k in nat) = by(auto, a1, y)
                k, hk = choose(a2)
                a3: (x in S(k) & real_closed_interval(u, v)) == ((x in S(k)) & (x in real_closed_interval(u, v))) = L.member_inter_iff
                a4: x in real_closed_interval(u, v) = by(auto, a3, L.conjD1(hk))
        sb: Union({y for y in real_sets if any((y == S(k) & real_closed_interval(u, v)) & (k <= n) for k in nat)}) <= real_closed_interval(u, v) = L.subsetI(a4)
        b: real_measure(Union({y for y in real_sets if any((y == S(k) & real_closed_interval(u, v)) & (k <= n) for k in nat)})) <= real_measure(real_closed_interval(u, v)) = L.real_measure_subset(m, i, sb)
    k: real_measurable(Union({y for y in real_sets if any(y == S(n) & real_closed_interval(u, v) for n in nat)})) = L.real_measurable_countable_unions_strong(h, b, s=slabs)
    e: Union({y for y in real_sets if any(y == S(n) & real_closed_interval(u, v) for n in nat)}) == {w for w in real if any(w in S(n) for n in nat)} & real_closed_interval(u, v) = slab_union(S, u, v)
    return by(e, k)


@theorem(theory="uniform_law")
def borel_measurable(A: Set[real], u: real, v: real):
    "A Borel set has a measurable part in an interval."
    a = given(A in borel_reals)
    show(real_measurable(A & real_closed_interval(u, v)))
    for B in real_sets:
        mm: (B in {B for B in real_sets if real_measurable(B & real_closed_interval(u, v))}) == real_measurable(B & real_closed_interval(u, v)) = L.member_collect
    for x in real:
        t1: (x in {w for w in real if True} & real_closed_interval(u, v)) == ((x in {w for w in real if True}) & (x in real_closed_interval(u, v))) = L.member_inter_iff
        t2: (x in {w for w in real if True}) == True = L.member_collect
        t: (x in {w for w in real if True} & real_closed_interval(u, v)) == (x in real_closed_interval(u, v)) = by(auto, t1, t2)
    te: {w for w in real if True} & real_closed_interval(u, v) == real_closed_interval(u, v) = L.member_ext(t)
    i: real_measurable(real_closed_interval(u, v)) = L.real_measurable_real_interval1
    i1: real_measurable({w for w in real if True} & real_closed_interval(u, v)) = by(te, i)
    a0: {w for w in real if True} in {B for B in real_sets if real_measurable(B & real_closed_interval(u, v))} = by(mm, i1)
    for B in real_sets:
        if B in {B for B in real_sets if real_measurable(B & real_closed_interval(u, v))}:
            y: B in {B for B in real_sets if real_measurable(B & real_closed_interval(u, v))}
            y1: real_measurable(B & real_closed_interval(u, v)) = by(auto, mm, y)
            y2: real_measurable({w for w in real if ~(w in B)} & real_closed_interval(u, v)) = slab_not(y1)
            a1: {w for w in real if ~(w in B)} in {B for B in real_sets if real_measurable(B & real_closed_interval(u, v))} = by(mm, y2)
    for S in set_sequences:
        if all(S(n) in {B for B in real_sets if real_measurable(B & real_closed_interval(u, v))} for n in nat):
            z: all(S(n) in {B for B in real_sets if real_measurable(B & real_closed_interval(u, v))} for n in nat)
            for n in nat:
                z0: S(n) in {B for B in real_sets if real_measurable(B & real_closed_interval(u, v))} = z
                z1: real_measurable(S(n) & real_closed_interval(u, v)) = by(auto, mm, z0)
            z2: real_measurable({w for w in real if any(w in S(n) for n in nat)} & real_closed_interval(u, v)) = slab_unions(z1)
            a2: {w for w in real if any(w in S(n) for n in nat)} in {B for B in real_sets if real_measurable(B & real_closed_interval(u, v))} = by(mm, z2)
    sg: sigma_algebra({B for B in real_sets if real_measurable(B & real_closed_interval(u, v))}) = L.sigma_algebraI(a0, a1, a2)
    for c in real:
        h: real_measurable({w for w in real if w <= c} & real_closed_interval(u, v)) = slab_half
        h1: {w for w in real if w <= c} in {B for B in real_sets if real_measurable(B & real_closed_interval(u, v))} = by(mm, h)
    rv: random_var({B for B in real_sets if real_measurable(B & real_closed_interval(u, v))}, lambda x: x) = by(L.random_var_def, h1)
    k: A in {B for B in real_sets if real_measurable(B & real_closed_interval(u, v))} = borel_least(sg, rv, a)
    return by(auto, mm, k)


@theorem(theory="uniform_law")
def below_step(S: Fn[nat, Set[real]], m: nat, x: real):
    show(any((k < Suc(m)) & (x in S(k)) for k in nat) == (any((k < m) & (x in S(k)) for k in nat) | (x in S(m))))
    if any((k < Suc(m)) & (x in S(k)) for k in nat):
        k, hk = choose(any((k < Suc(m)) & (x in S(k)) for k in nat))
        k1 = L.conjD1(hk)
        k2 = L.conjD2(hk)
        if k < m:
            y: k < m
            b: any((k < m) & (x in S(k)) for k in nat) = by(L.conjI(y, k2), witness=k)
            one: any((k < m) & (x in S(k)) for k in nat) | (x in S(m)) = auto
        else:
            y: ~(k < m)
            b1: k == m = linarith(y, k1)
            b2: x in S(m) = by(b1, k2)
            one: any((k < m) & (x in S(k)) for k in nat) | (x in S(m)) = auto
    if any((k < m) & (x in S(k)) for k in nat) | (x in S(m)):
        y: any((k < m) & (x in S(k)) for k in nat) | (x in S(m))
        if x in S(m):
            z: x in S(m)
            z1: m < Suc(m) = linarith
            two: any((k < Suc(m)) & (x in S(k)) for k in nat) = by(L.conjI(z1, z), witness=m)
        else:
            z: ~(x in S(m))
            z0: any((k < m) & (x in S(k)) for k in nat) = by(auto, y, z)
            k, hk = choose(z0)
            z1: k < Suc(m) = linarith(L.conjD1(hk))
            two: any((k < Suc(m)) & (x in S(k)) for k in nat) = by(L.conjI(z1, L.conjD2(hk)), witness=k)
    return L.iffI


@theorem(theory="uniform_law")
def below_apart(S: Fn[nat, Set[real]], m: nat, x: real):
    d = given(all(all(all(implies((w in S(i)) & (w in S(j)), i == j) for w in real) for j in nat) for i in nat))
    show(~(any((k < m) & (x in S(k)) for k in nat) & (x in S(m))))
    if any((k < m) & (x in S(k)) for k in nat) & (x in S(m)):
        y: any((k < m) & (x in S(k)) for k in nat) & (x in S(m))
        k, hk = choose(L.conjD1(y))
        c: (x in S(k)) & (x in S(m)) = L.conjI(L.conjD2(hk), L.conjD2(y))
        e: k == m = by(d, c)
        bad: False = linarith(e, L.conjD1(hk))
    return auto


@theorem(theory="uniform_law")
def measure_joined(A: Set[real], B: Set[real], C: Set[real], p: real, q: real):
    a, b, h, k = given(has_real_measure(A, p), has_real_measure(B, q), all((x in C) == ((x in A) | (x in B)) for x in real), all(~((x in A) & (x in B)) for x in real))
    show(has_real_measure(C, p + q))
    for x in real:
        h1: (x in C) == ((x in A) | (x in B)) = h
        h2: (x in A | B) == ((x in A) | (x in B)) = L.member_union_iff
        h3: (x in C) == (x in A | B) = by(auto, h1, h2)
        k1: ~((x in A) & (x in B)) = k
        k2: (x in A & B) == ((x in A) & (x in B)) = L.member_inter_iff
        k3: ~(x in Set[real]()) = L.member_empty
        k4: (x in A & B) == (x in Set[real]()) = by(auto, k1, k2, k3)
    e: C == A | B = L.member_ext(h3)
    e1: A & B == Set[real]() = L.member_ext(k4)
    e2: disjoint(A, B) = by(L.disjoint_def, e1)
    r: has_real_measure(A | B, p + q) = L.has_real_measure_disjoint_union(a, b, e2)
    return by(e, r)


@theorem(theory="uniform_law")
def slab_parts(S: Fn[nat, Set[real]], u: real, v: real, n: nat):
    h, d = given(
        all(real_measurable(S(k) & real_closed_interval(u, v)) for k in nat),
        all(all(all(implies((w in S(i)) & (w in S(j)), i == j) for w in real) for j in nat) for i in nat),
    )
    show(has_real_measure({w for w in real if any((k < n) & (w in S(k)) for k in nat)} & real_closed_interval(u, v), psum(lambda k: real_measure(S(k) & real_closed_interval(u, v)), n)))
    match n:
        case 0:
            for x in real:
                a1: (x in {w for w in real if any((k < 0) & (w in S(k)) for k in nat)} & real_closed_interval(u, v)) == ((x in {w for w in real if any((k < 0) & (w in S(k)) for k in nat)}) & (x in real_closed_interval(u, v))) = L.member_inter_iff
                a2: (x in {w for w in real if any((k < 0) & (w in S(k)) for k in nat)}) == any((k < 0) & (x in S(k)) for k in nat) = L.member_collect
                if any((k < 0) & (x in S(k)) for k in nat):
                    k, hk = choose(any((k < 0) & (x in S(k)) for k in nat))
                    bad: False = linarith(L.conjD1(hk))
                a3: ~(x in Set[real]()) = L.member_empty
                a: (x in {w for w in real if any((k < 0) & (w in S(k)) for k in nat)} & real_closed_interval(u, v)) == (x in Set[real]()) = by(auto, a1, a2, a3, bad)
            e: {w for w in real if any((k < 0) & (w in S(k)) for k in nat)} & real_closed_interval(u, v) == Set[real]() = L.member_ext(a)
            z: psum(lambda k: real_measure(S(k) & real_closed_interval(u, v)), 0) == 0 = L.psum_def_1
            o: has_real_measure(Set[real](), 0) = L.has_real_measure_empty
            r: has_real_measure({w for w in real if any((k < 0) & (w in S(k)) for k in nat)} & real_closed_interval(u, v), psum(lambda k: real_measure(S(k) & real_closed_interval(u, v)), 0)) = by(e, z, o)
        case Suc(m):
            ih: has_real_measure({w for w in real if any((k < m) & (w in S(k)) for k in nat)} & real_closed_interval(u, v), psum(lambda k: real_measure(S(k) & real_closed_interval(u, v)), m)) = slab_parts(S, u, v, m)
            hm: real_measurable(S(m) & real_closed_interval(u, v)) = h
            h1: has_real_measure(S(m) & real_closed_interval(u, v), real_measure(S(m) & real_closed_interval(u, v))) = by(auto, L.has_real_measure_mesure(s=S(m) & real_closed_interval(u, v)), hm)
            for x in real:
                q1: (x in {w for w in real if any((k < m) & (w in S(k)) for k in nat)} & real_closed_interval(u, v)) == ((x in {w for w in real if any((k < m) & (w in S(k)) for k in nat)}) & (x in real_closed_interval(u, v))) = L.member_inter_iff
                q2: (x in {w for w in real if any((k < m) & (w in S(k)) for k in nat)}) == any((k < m) & (x in S(k)) for k in nat) = L.member_collect
                q3: (x in S(m) & real_closed_interval(u, v)) == ((x in S(m)) & (x in real_closed_interval(u, v))) = L.member_inter_iff
                q4: (x in {w for w in real if any((k < Suc(m)) & (w in S(k)) for k in nat)} & real_closed_interval(u, v)) == ((x in {w for w in real if any((k < Suc(m)) & (w in S(k)) for k in nat)}) & (x in real_closed_interval(u, v))) = L.member_inter_iff
                q5: (x in {w for w in real if any((k < Suc(m)) & (w in S(k)) for k in nat)}) == any((k < Suc(m)) & (x in S(k)) for k in nat) = L.member_collect
                q6: any((k < Suc(m)) & (x in S(k)) for k in nat) == (any((k < m) & (x in S(k)) for k in nat) | (x in S(m))) = below_step
                q7: ~(any((k < m) & (x in S(k)) for k in nat) & (x in S(m))) = below_apart(d)
                g: (x in {w for w in real if any((k < Suc(m)) & (w in S(k)) for k in nat)} & real_closed_interval(u, v)) == ((x in {w for w in real if any((k < m) & (w in S(k)) for k in nat)} & real_closed_interval(u, v)) | (x in S(m) & real_closed_interval(u, v))) = by(auto, q1, q2, q3, q4, q5, q6)
                g1: ~((x in {w for w in real if any((k < m) & (w in S(k)) for k in nat)} & real_closed_interval(u, v)) & (x in S(m) & real_closed_interval(u, v))) = by(auto, q1, q2, q3, q7)
            s: psum(lambda k: real_measure(S(k) & real_closed_interval(u, v)), Suc(m)) == psum(lambda k: real_measure(S(k) & real_closed_interval(u, v)), m) + real_measure(S(m) & real_closed_interval(u, v)) = L.psum_def_2
            r0: has_real_measure({w for w in real if any((k < Suc(m)) & (w in S(k)) for k in nat)} & real_closed_interval(u, v), psum(lambda k: real_measure(S(k) & real_closed_interval(u, v)), m) + real_measure(S(m) & real_closed_interval(u, v))) = measure_joined(ih, h1, g, g1)
            r: has_real_measure({w for w in real if any((k < Suc(m)) & (w in S(k)) for k in nat)} & real_closed_interval(u, v), psum(lambda k: real_measure(S(k) & real_closed_interval(u, v)), Suc(m))) = by(s, r0)


@theorem(theory="uniform_law")
def some_before(S: Fn[nat, Set[real]], x: real):
    show(any(x in {w for w in real if any((k < n) & (w in S(k)) for k in nat)} for n in nat) == any(x in S(k) for k in nat))
    for n in nat:
        m: (x in {w for w in real if any((k < n) & (w in S(k)) for k in nat)}) == any((k < n) & (x in S(k)) for k in nat) = L.member_collect
    if any(x in {w for w in real if any((k < n) & (w in S(k)) for k in nat)} for n in nat):
        n, hn = choose(any(x in {w for w in real if any((k < n) & (w in S(k)) for k in nat)} for n in nat))
        a1: any((k < n) & (x in S(k)) for k in nat) = by(auto, m, hn)
        k, hk = choose(a1)
        one: any(x in S(k) for k in nat) = by(L.conjD2(hk), witness=k)
    if any(x in S(k) for k in nat):
        k, hk = choose(any(x in S(k) for k in nat))
        b0: k < Suc(k) = linarith
        b1: any((j < Suc(k)) & (x in S(j)) for j in nat) = by(L.conjI(b0, hk), witness=k)
        b2: x in {w for w in real if any((j < Suc(k)) & (w in S(j)) for j in nat)} = by(auto, m, b1)
        two: any(x in {w for w in real if any((k < n) & (w in S(k)) for k in nat)} for n in nat) = by(b2, witness=Suc(k))
    return L.iffI


@theorem(theory="uniform_law")
def measured(A: Set[real], m: real):
    h = given(has_real_measure(A, m))
    show(real_measurable(A))
    w: any(has_real_measure(A, p) for p in real) = by(h, witness=m)
    return by(L.real_measurable_def, w)


@theorem(theory="uniform_law")
def tends_value(f: Fn[nat, real], p: real, q: real):
    h, e = given(tendsto_real(f, p, sequentially), q == p)
    show(tendsto_real(f, q, sequentially))
    return by(e, h)


@theorem(theory="uniform_law")
def slab_limit(S: Fn[nat, Set[real]], u: real, v: real):
    "The measure of the part in an interval is countably additive."
    h, d = given(
        all(real_measurable(S(k) & real_closed_interval(u, v)) for k in nat),
        all(all(all(implies((w in S(i)) & (w in S(j)), i == j) for w in real) for j in nat) for i in nat),
    )
    show(seq_lim(psum(lambda k: real_measure(S(k) & real_closed_interval(u, v))), real_measure({w for w in real if any(w in S(k) for k in nat)} & real_closed_interval(u, v))))

    def parts(n: nat):
        return {w for w in real if any((k < n) & (w in S(k)) for k in nat)} & real_closed_interval(u, v)

    def before(n: nat):
        return {w for w in real if any((k < n) & (w in S(k)) for k in nat)}

    i: real_measurable(real_closed_interval(u, v)) = L.real_measurable_real_interval1
    for n in nat:
        a0: has_real_measure({w for w in real if any((k < n) & (w in S(k)) for k in nat)} & real_closed_interval(u, v), psum(lambda k: real_measure(S(k) & real_closed_interval(u, v)), n)) = slab_parts(h, d)
        a1: real_measurable({w for w in real if any((k < n) & (w in S(k)) for k in nat)} & real_closed_interval(u, v)) = measured(a0)
        a2: real_measure({w for w in real if any((k < n) & (w in S(k)) for k in nat)} & real_closed_interval(u, v)) == psum(lambda k: real_measure(S(k) & real_closed_interval(u, v)), n) = L.real_measure_unique(a0)
        for x in real:
            m1: (x in {w for w in real if any((k < n) & (w in S(k)) for k in nat)} & real_closed_interval(u, v)) == ((x in {w for w in real if any((k < n) & (w in S(k)) for k in nat)}) & (x in real_closed_interval(u, v))) = L.member_inter_iff
            m2: implies(x in {w for w in real if any((k < n) & (w in S(k)) for k in nat)} & real_closed_interval(u, v), x in real_closed_interval(u, v)) = by(auto, m1)
        a3: {w for w in real if any((k < n) & (w in S(k)) for k in nat)} & real_closed_interval(u, v) <= real_closed_interval(u, v) = L.subsetI(m2)
        a4: real_measure({w for w in real if any((k < n) & (w in S(k)) for k in nat)} & real_closed_interval(u, v)) <= real_measure(real_closed_interval(u, v)) = L.real_measure_subset(a1, i, a3)
        for x in real:
            n1: (x in {w for w in real if any((k < n) & (w in S(k)) for k in nat)} & real_closed_interval(u, v)) == ((x in {w for w in real if any((k < n) & (w in S(k)) for k in nat)}) & (x in real_closed_interval(u, v))) = L.member_inter_iff
            n2: (x in {w for w in real if any((k < n) & (w in S(k)) for k in nat)}) == any((k < n) & (x in S(k)) for k in nat) = L.member_collect
            n3: (x in {w for w in real if any((k < Suc(n)) & (w in S(k)) for k in nat)} & real_closed_interval(u, v)) == ((x in {w for w in real if any((k < Suc(n)) & (w in S(k)) for k in nat)}) & (x in real_closed_interval(u, v))) = L.member_inter_iff
            n4: (x in {w for w in real if any((k < Suc(n)) & (w in S(k)) for k in nat)}) == any((k < Suc(n)) & (x in S(k)) for k in nat) = L.member_collect
            n5: any((k < Suc(n)) & (x in S(k)) for k in nat) == (any((k < n) & (x in S(k)) for k in nat) | (x in S(n))) = below_step
            n6: implies(x in {w for w in real if any((k < n) & (w in S(k)) for k in nat)} & real_closed_interval(u, v), x in {w for w in real if any((k < Suc(n)) & (w in S(k)) for k in nat)} & real_closed_interval(u, v)) = by(auto, n1, n2, n3, n4, n5)
        a5: {w for w in real if any((k < n) & (w in S(k)) for k in nat)} & real_closed_interval(u, v) <= {w for w in real if any((k < Suc(n)) & (w in S(k)) for k in nat)} & real_closed_interval(u, v) = L.subsetI(n6)
    t = L.conjD2(L.has_real_measure_nested_unions(a1, a4, a5, s=parts))
    e1: Union({y for y in real_sets if any(y == {w for w in real if any((k < n) & (w in S(k)) for k in nat)} & real_closed_interval(u, v) for n in nat)}) == {w for w in real if any(w in {w for w in real if any((k < n) & (w in S(k)) for k in nat)} for n in nat)} & real_closed_interval(u, v) = slab_union(S=before)
    for x in real:
        p1: (x in {w for w in real if any(w in {w for w in real if any((k < n) & (w in S(k)) for k in nat)} for n in nat)}) == any(x in {w for w in real if any((k < n) & (w in S(k)) for k in nat)} for n in nat) = L.member_collect
        p2: (x in {w for w in real if any(w in S(k) for k in nat)}) == any(x in S(k) for k in nat) = L.member_collect
        p3: any(x in {w for w in real if any((k < n) & (w in S(k)) for k in nat)} for n in nat) == any(x in S(k) for k in nat) = some_before
        p: (x in {w for w in real if any(w in {w for w in real if any((k < n) & (w in S(k)) for k in nat)} for n in nat)}) == (x in {w for w in real if any(w in S(k) for k in nat)}) = by(auto, p1, p2, p3)
    e2: {w for w in real if any(w in {w for w in real if any((k < n) & (w in S(k)) for k in nat)} for n in nat)} == {w for w in real if any(w in S(k) for k in nat)} = L.member_ext(p)
    e3: real_measure(Union({y for y in real_sets if any(y == {w for w in real if any((k < n) & (w in S(k)) for k in nat)} & real_closed_interval(u, v) for n in nat)})) == real_measure({w for w in real if any(w in {w for w in real if any((k < n) & (w in S(k)) for k in nat)} for n in nat)} & real_closed_interval(u, v)) == real_measure({w for w in real if any(w in S(k) for k in nat)} & real_closed_interval(u, v)) = by(e1, e2)
    e4: real_measure({w for w in real if any(w in S(k) for k in nat)} & real_closed_interval(u, v)) == real_measure(Union({y for y in real_sets if any(y == {w for w in real if any((k < n) & (w in S(k)) for k in nat)} & real_closed_interval(u, v) for n in nat)})) = linarith(e3)
    t1: tendsto_real(lambda n: real_measure({w for w in real if any((k < n) & (w in S(k)) for k in nat)} & real_closed_interval(u, v)), real_measure({w for w in real if any(w in S(k) for k in nat)} & real_closed_interval(u, v)), sequentially) = tends_value(t, e4)
    t2: all(implies(0 < e, any(all(implies(N <= n, abs(real_measure({w for w in real if any((k < n) & (w in S(k)) for k in nat)} & real_closed_interval(u, v)) - real_measure({w for w in real if any(w in S(k) for k in nat)} & real_closed_interval(u, v))) < e) for n in nat) for N in nat)) for e in real) = L.reallim_sequentially(t1)
    t3: seq_lim(lambda n: real_measure({w for w in real if any((k < n) & (w in S(k)) for k in nat)} & real_closed_interval(u, v)), real_measure({w for w in real if any(w in S(k) for k in nat)} & real_closed_interval(u, v))) = by(L.seq_lim_def, t2)
    return L.seq_lim_same(t3, a2)


@theorem(theory="uniform_law")
def quotient_nonneg(x: real, c: real):
    h, p = given(0 <= x, 0 < c)
    show(0 <= x / c)
    nz: ~(c == 0) = arith(p)
    q: x / c * c == x = L.real_div_rmul(nz)
    if x / c < 0:
        y: x / c < 0
        y1: 0 < -(x / c) = linarith(y)
        y2: 0 < -(x / c) * c = L.real_lt_mul(y1, p)
        y3: -(x / c) * c == -(x / c * c) = ring
        bad: False = linarith(y2, y3, q, h)
    n: ~(x / c < 0) = by(auto, bad)
    return arith(n)


@theorem(theory="uniform_law")
def quotient_form(x: real, c: real):
    show(x / c == 1 / c * x)
    a: x / c == x * real_inverse(c) = L.real_divide_def
    b: 1 / c == 1 * real_inverse(c) = L.real_divide_def
    d: 1 / c * x == 1 * real_inverse(c) * x == x * real_inverse(c) = by(b, ring)
    return linarith(a, d)


@theorem(theory="uniform_law")
def uniform_unions(S: Fn[nat, Set[real]], u: real, v: real):
    h, z, d = given(u < v, all(S(n) in borel_reals for n in nat), all(all(implies(~(m == n), S(m) & S(n) == Set[real]()) for n in nat) for m in nat))
    show(seq_lim(psum(lambda n: uniform_prob(u, v, S(n))), uniform_prob(u, v, {w for w in real if any(w in S(n) for n in nat)})))
    for n in nat:
        z0: S(n) in borel_reals = z
        m: real_measurable(S(n) & real_closed_interval(u, v)) = borel_measurable(z0)
    for i in nat:
        for j in nat:
            for w in real:
                if (w in S(i)) & (w in S(j)):
                    y: (w in S(i)) & (w in S(j))
                    if ~(i == j):
                        ne: ~(i == j)
                        d1: S(i) & S(j) == Set[real]() = by(d, ne)
                        d2: (w in S(i) & S(j)) == ((w in S(i)) & (w in S(j))) = L.member_inter_iff
                        d3: w in S(i) & S(j) = by(auto, d2, y)
                        d4: w in Set[real]() = by(d1, d3)
                        d5: ~(w in Set[real]()) = L.member_empty
                        bad: False = auto
                    e: i == j = by(auto, bad)
    k: seq_lim(psum(lambda n: real_measure(S(n) & real_closed_interval(u, v))), real_measure({w for w in real if any(w in S(n) for n in nat)} & real_closed_interval(u, v))) = slab_limit(m, e)
    k1: seq_lim(lambda n: 1 / (v - u) * psum(lambda n: real_measure(S(n) & real_closed_interval(u, v)), n), 1 / (v - u) * real_measure({w for w in real if any(w in S(n) for n in nat)} & real_closed_interval(u, v))) = L.seq_lim_scale(k)
    for n in nat:
        a1: psum(lambda i: 1 / (v - u) * real_measure(S(i) & real_closed_interval(u, v)), n) == 1 / (v - u) * psum(lambda i: real_measure(S(i) & real_closed_interval(u, v)), n) = L.psum_scale
        for i in nat:
            b1: uniform_prob(u, v, S(i)) == real_measure(S(i) & real_closed_interval(u, v)) / (v - u) == 1 / (v - u) * real_measure(S(i) & real_closed_interval(u, v)) = by(L.uniform_prob_def, quotient_form)
            b2: implies(i < n, uniform_prob(u, v, S(i)) == 1 / (v - u) * real_measure(S(i) & real_closed_interval(u, v))) = by(auto, b1)
        a2: psum(lambda i: uniform_prob(u, v, S(i)), n) == psum(lambda i: 1 / (v - u) * real_measure(S(i) & real_closed_interval(u, v)), n) = L.psum_cong(b2)
        a: 1 / (v - u) * psum(lambda i: real_measure(S(i) & real_closed_interval(u, v)), n) == psum(lambda i: uniform_prob(u, v, S(i)), n) = linarith(a1, a2)
    k2: seq_lim(psum(lambda n: uniform_prob(u, v, S(n))), 1 / (v - u) * real_measure({w for w in real if any(w in S(n) for n in nat)} & real_closed_interval(u, v))) = L.seq_lim_same(k1, a)
    c0: uniform_prob(u, v, {w for w in real if any(w in S(n) for n in nat)}) == real_measure({w for w in real if any(w in S(n) for n in nat)} & real_closed_interval(u, v)) / (v - u) == 1 / (v - u) * real_measure({w for w in real if any(w in S(n) for n in nat)} & real_closed_interval(u, v)) = by(L.uniform_prob_def, quotient_form)
    c: 1 / (v - u) * real_measure({w for w in real if any(w in S(n) for n in nat)} & real_closed_interval(u, v)) == uniform_prob(u, v, {w for w in real if any(w in S(n) for n in nat)}) = linarith(c0)
    return L.seq_lim_value(k2, c)


@theorem(theory="uniform_law")
def uniform_space(u: real, v: real):
    "The uniform probability on an interval."
    h = given(u < v)
    show(prob_space(borel_reals, uniform_prob(u, v)))
    c: 0 < v - u = linarith(h)
    c0: 0 <= v - u = linarith(h)
    nz: ~(v - u == 0) = arith(c)
    s = L.sigma_algebra_def(borel_sigma())
    s1 = L.conjD1(s)
    s2 = L.conjD1(L.conjD2(s))
    s3 = L.conjD2(L.conjD2(s))
    for A in real_sets:
        if A in borel_reals:
            y: A in borel_reals
            m: real_measurable(A & real_closed_interval(u, v)) = borel_measurable(y)
            m1: 0 <= real_measure(A & real_closed_interval(u, v)) = L.real_measure_pos_le(m)
            m2: uniform_prob(u, v, A) == real_measure(A & real_closed_interval(u, v)) / (v - u) = L.uniform_prob_def
            m3: 0 <= real_measure(A & real_closed_interval(u, v)) / (v - u) = quotient_nonneg(m1, c)
            p1: 0 <= uniform_prob(u, v, A) = linarith(m2, m3)
    for x in real:
        t1: (x in Set[real].univ & real_closed_interval(u, v)) == ((x in Set[real].univ) & (x in real_closed_interval(u, v))) = L.member_inter_iff
        t2: x in Set[real].univ = L.member_univ
        t3: (x in Set[real].univ & real_closed_interval(u, v)) == (x in real_closed_interval(u, v)) = by(auto, t1, t2)
    t: Set[real].univ & real_closed_interval(u, v) == real_closed_interval(u, v) = L.member_ext(t3)
    w0: real_measure(real_closed_interval(u, v)) == max(v - u, 0) = L.real_measure_real_interval1
    w1: max(v - u, 0) == v - u = arith(c)
    w2: real_measure(Set[real].univ & real_closed_interval(u, v)) == real_measure(real_closed_interval(u, v)) == max(v - u, 0) == v - u = by(t, w0, w1)
    w3: uniform_prob(u, v, Set[real].univ) == real_measure(Set[real].univ & real_closed_interval(u, v)) / (v - u) == (v - u) / (v - u) == 1 = by(L.uniform_prob_def, w2, L.real_div_refl)
    for S in set_sequences:
        if all(S(n) in borel_reals for n in nat):
            z: all(S(n) in borel_reals for n in nat)
            if all(all(implies(~(m == n), S(m) & S(n) == Set[real]()) for n in nat) for m in nat):
                d: all(all(implies(~(m == n), S(m) & S(n) == Set[real]()) for n in nat) for m in nat)
                k: seq_lim(psum(lambda n: uniform_prob(u, v, S(n))), uniform_prob(u, v, {w for w in real if any(w in S(n) for n in nat)})) = uniform_unions(h, z, d)
            k: implies(all(all(implies(~(m == n), S(m) & S(n) == Set[real]()) for n in nat) for m in nat), seq_lim(psum(lambda n: uniform_prob(u, v, S(n))), uniform_prob(u, v, {w for w in real if any(w in S(n) for n in nat)}))) = auto
    r = L.conjI(s1, L.conjI(s2, L.conjI(s3, L.conjI(p1, L.conjI(w3, k)))))
    return by(L.prob_space_def, r)


@theorem(theory="uniform_law")
def indicator_integral(A: Set[real], u: real, v: real, d: real):
    h = given(real_measurable(A & real_closed_interval(u, v)))
    show(has_real_integral(lambda x: d if x in A else real(0), d * real_measure(A & real_closed_interval(u, v)), real_closed_interval(u, v)))
    a1: has_real_measure(A & real_closed_interval(u, v), real_measure(A & real_closed_interval(u, v))) = by(auto, L.has_real_measure_mesure(s=A & real_closed_interval(u, v)), h)
    a2: has_real_integral(Fn[real, real](lambda x: real(1)), real_measure(A & real_closed_interval(u, v)), A & real_closed_interval(u, v)) = L.has_real_measure_def(a1)
    a3: has_real_integral(Fn[real, real](lambda x: d * real(1)), d * real_measure(A & real_closed_interval(u, v)), A & real_closed_interval(u, v)) = L.has_real_integral_lmul(a2)
    for x in real:
        o: d * real(1) == d = ring
        o1: implies(x in A & real_closed_interval(u, v), d * real(1) == d) = by(auto, o)
    a4: has_real_integral(Fn[real, real](lambda x: d), d * real_measure(A & real_closed_interval(u, v)), A & real_closed_interval(u, v)) = L.has_real_integral_eq(o1, a3)
    r: has_real_integral(lambda x: d if x in A else real(0), d * real_measure(A & real_closed_interval(u, v)), real_closed_interval(u, v)) == has_real_integral(Fn[real, real](lambda x: d), d * real_measure(A & real_closed_interval(u, v)), A & real_closed_interval(u, v)) = L.has_real_integral_restrict_inter
    return by(auto, r, a4)


@theorem(theory="uniform_law")
def psum_integral(f: Fn[nat, real, real], c: Fn[nat, real], I: Set[real], n: nat):
    h, z = given(all(has_real_integral(f(i), c(i), I) for i in nat), has_real_integral(Fn[real, real](lambda x: real(0)), 0, I))
    show(has_real_integral(lambda x: psum(lambda i: f(i, x), n), psum(c, n), I))
    match n:
        case 0:
            a: psum(c, 0) == 0 = L.psum_def_1
            for x in real:
                b: psum(lambda i: f(i, x), 0) == 0 = L.psum_def_1
                b1: implies(x in I, 0 == psum(lambda i: f(i, x), 0)) = by(auto, b)
            r0: has_real_integral(lambda x: psum(lambda i: f(i, x), 0), 0, I) = L.has_real_integral_eq(b1, z)
            r: has_real_integral(lambda x: psum(lambda i: f(i, x), 0), psum(c, 0), I) = by(a, r0)
        case Suc(m):
            ih: has_real_integral(lambda x: psum(lambda i: f(i, x), m), psum(c, m), I) = psum_integral(f, c, I, m)
            hm: has_real_integral(f(m), c(m), I) = h
            a: psum(c, Suc(m)) == psum(c, m) + c(m) = L.psum_def_2
            s: has_real_integral(lambda x: psum(lambda i: f(i, x), m) + f(m, x), psum(c, m) + c(m), I) = L.has_real_integral_add(ih, hm)
            for x in real:
                b: psum(lambda i: f(i, x), Suc(m)) == psum(lambda i: f(i, x), m) + f(m, x) = L.psum_def_2
                b0: psum(lambda i: f(i, x), m) + f(m, x) == psum(lambda i: f(i, x), Suc(m)) = linarith(b)
                b1: implies(x in I, psum(lambda i: f(i, x), m) + f(m, x) == psum(lambda i: f(i, x), Suc(m))) = by(auto, b0)
            r0: has_real_integral(lambda x: psum(lambda i: f(i, x), Suc(m)), psum(c, m) + c(m), I) = L.has_real_integral_eq(b1, s)
            r: has_real_integral(lambda x: psum(lambda i: f(i, x), Suc(m)), psum(c, Suc(m)), I) = by(a, r0)


@theorem(theory="uniform_law")
def integral_value(f: Fn[real, real], I: Set[real], p: real, q: real):
    h, e = given(has_real_integral(f, p, I), q == p)
    show(has_real_integral(f, q, I))
    return by(e, h)


@theorem(theory="uniform_law")
def step_integral(f: Fn[real, real], u: real, v: real, d: real, n: nat):
    r, h = given(random_var(borel_reals, f), u < v)
    show(has_real_integral(lambda x: psum(lambda i: d if real(i) * d < f(x) else real(0), n), (v - u) * psum(lambda i: d * uniform_prob(u, v, {w for w in real if real(i) * d < f(w)}), n), real_closed_interval(u, v)))
    c: 0 < v - u = linarith(h)
    nz: ~(v - u == 0) = arith(c)
    for i in nat:
        a0: {w for w in real if real(i) * d < f(w)} in borel_reals = L.rv_gt(borel_sigma(), r)
        a1: real_measurable({w for w in real if real(i) * d < f(w)} & real_closed_interval(u, v)) = borel_measurable(a0)
        a2: has_real_integral(lambda x: d if x in {w for w in real if real(i) * d < f(w)} else real(0), d * real_measure({w for w in real if real(i) * d < f(w)} & real_closed_interval(u, v)), real_closed_interval(u, v)) = indicator_integral(a1)
        for x in real:
            m: (x in {w for w in real if real(i) * d < f(w)}) == (real(i) * d < f(x)) = L.member_collect
            m1: (d if x in {w for w in real if real(i) * d < f(w)} else real(0)) == (d if real(i) * d < f(x) else real(0)) == (d if real(i) * d < f(x) else real(0)) = by(m, L.eq_refl)
            m2: implies(x in real_closed_interval(u, v), (d if x in {w for w in real if real(i) * d < f(w)} else real(0)) == (d if real(i) * d < f(x) else real(0))) = by(auto, m1)
        a3: has_real_integral(lambda x: d if real(i) * d < f(x) else real(0), d * real_measure({w for w in real if real(i) * d < f(w)} & real_closed_interval(u, v)), real_closed_interval(u, v)) = L.has_real_integral_eq(m2, a2)
        q0: uniform_prob(u, v, {w for w in real if real(i) * d < f(w)}) == real_measure({w for w in real if real(i) * d < f(w)} & real_closed_interval(u, v)) / (v - u) = L.uniform_prob_def
        q1: real_measure({w for w in real if real(i) * d < f(w)} & real_closed_interval(u, v)) / (v - u) * (v - u) == real_measure({w for w in real if real(i) * d < f(w)} & real_closed_interval(u, v)) = L.real_div_rmul(nz)
        q2: (v - u) * (d * uniform_prob(u, v, {w for w in real if real(i) * d < f(w)})) == (v - u) * (d * (real_measure({w for w in real if real(i) * d < f(w)} & real_closed_interval(u, v)) / (v - u))) == d * (real_measure({w for w in real if real(i) * d < f(w)} & real_closed_interval(u, v)) / (v - u) * (v - u)) == d * real_measure({w for w in real if real(i) * d < f(w)} & real_closed_interval(u, v)) = by(q0, ring, q1)
        a: has_real_integral(lambda x: d if real(i) * d < f(x) else real(0), (v - u) * (d * uniform_prob(u, v, {w for w in real if real(i) * d < f(w)})), real_closed_interval(u, v)) = by(q2, a3)
    uv: u <= v = linarith(h)
    z0: has_real_integral(Fn[real, real](lambda x: real(0)), 0 * (v - u), real_closed_interval(u, v)) = L.has_real_integral_const(uv)
    z1: real(0) == 0 * (v - u) = ring
    z: has_real_integral(Fn[real, real](lambda x: real(0)), 0, real_closed_interval(u, v)) = integral_value(z0, z1)

    def g(i: nat, x: real):
        return d if real(i) * d < f(x) else real(0)

    k: has_real_integral(lambda x: psum(lambda i: d if real(i) * d < f(x) else real(0), n), psum(lambda i: (v - u) * (d * uniform_prob(u, v, {w for w in real if real(i) * d < f(w)})), n), real_closed_interval(u, v)) = psum_integral(a, z, f=g)
    s: psum(lambda i: (v - u) * (d * uniform_prob(u, v, {w for w in real if real(i) * d < f(w)})), n) == (v - u) * psum(lambda i: d * uniform_prob(u, v, {w for w in real if real(i) * d < f(w)}), n) = L.psum_scale
    s1: (v - u) * psum(lambda i: d * uniform_prob(u, v, {w for w in real if real(i) * d < f(w)}), n) == psum(lambda i: (v - u) * (d * uniform_prob(u, v, {w for w in real if real(i) * d < f(w)})), n) = linarith(s)
    return by(s1, k)


@theorem(theory="uniform_law")
def uniform_near(f: Fn[real, real], u: real, v: real, K: real, k: nat, n: nat, x: real):
    b, c, h = given(all(0 <= f(x) for x in real), all(f(x) <= K for x in real), K <= real(n) * (real(1) / (real(k) + 1)))
    show((f(x) <= psum(lambda i: real(1) / (real(k) + 1) if real(i) * (real(1) / (real(k) + 1)) < f(x) else real(0), n)) & (psum(lambda i: real(1) / (real(k) + 1) if real(i) * (real(1) / (real(k) + 1)) < f(x) else real(0), n) <= f(x) + real(1) / (real(k) + 1)))
    p: 0 < real(1) / (real(k) + 1) = L.small_inverse_pos
    b0: 0 <= f(x) = b
    c0: f(x) <= K = c
    c1: f(x) <= real(n) * (real(1) / (real(k) + 1)) = linarith(c0, h)
    s = L.conjD2(L.step_sum(b0, p, N=n))
    return by(s, c1)


@theorem(theory="uniform_law")
def uniform_integrable(f: Fn[real, real], u: real, v: real, K: real):
    "A bounded Borel function is integrable on an interval."
    h, r, b, c = given(u < v, random_var(borel_reals, f), all(0 <= f(x) for x in real), all(f(x) <= K for x in real))
    show(real_integrable_on(f, real_closed_interval(u, v)))
    for e in real:
        if 0 < e:
            p: 0 < e
            k, hk = choose(L.small_inverse(p))
            kk: k <= k = linarith
            k1: real(1) / (real(k) + 1) < e = by(hk, kk)
            n, hn = choose(L.grid(B=K, k=k))
            i0: has_real_integral(lambda x: psum(lambda i: real(1) / (real(k) + 1) if real(i) * (real(1) / (real(k) + 1)) < f(x) else real(0), n), (v - u) * psum(lambda i: real(1) / (real(k) + 1) * uniform_prob(u, v, {w for w in real if real(i) * (real(1) / (real(k) + 1)) < f(w)}), n), real_closed_interval(u, v)) = step_integral(r, h)
            i1: any(has_real_integral(lambda x: psum(lambda i: real(1) / (real(k) + 1) if real(i) * (real(1) / (real(k) + 1)) < f(x) else real(0), n), y, real_closed_interval(u, v)) for y in real) = by(i0, witness=(v - u) * psum(lambda i: real(1) / (real(k) + 1) * uniform_prob(u, v, {w for w in real if real(i) * (real(1) / (real(k) + 1)) < f(w)}), n))
            i2: real_integrable_on(lambda x: psum(lambda i: real(1) / (real(k) + 1) if real(i) * (real(1) / (real(k) + 1)) < f(x) else real(0), n), real_closed_interval(u, v)) = by(L.real_integrable_on_def, i1)
            for x in real:
                s = uniform_near(b, c, hn, x=x)
                s1 = L.conjD1(s)
                s2 = L.conjD2(s)
                s3: abs(f(x) - psum(lambda i: real(1) / (real(k) + 1) if real(i) * (real(1) / (real(k) + 1)) < f(x) else real(0), n)) <= e = arith(s1, s2, k1)
                s4: implies(x in real_closed_interval(u, v), abs(f(x) - psum(lambda i: real(1) / (real(k) + 1) if real(i) * (real(1) / (real(k) + 1)) < f(x) else real(0), n)) <= e) = by(auto, s3)
            j = L.conjI(s4, i2)

            def g(x: real):
                return psum(lambda i: real(1) / (real(k) + 1) if real(i) * (real(1) / (real(k) + 1)) < f(x) else real(0), n)

            w: any(all(implies(x in real_closed_interval(u, v), abs(f(x) - g(x)) <= e) for x in real) & real_integrable_on(g, real_closed_interval(u, v)) for g in real_functions) = by(j, witness=g)
    return L.real_integrable_uniform_limit(w)


@theorem(theory="uniform_law")
def uniform_close(c: real, p: real, s: real, d: real, j: real):
    h, l1, l2, m1, m2 = given(0 < c, p <= s, s <= p + d, j <= c * s, c * s <= j + d * c)
    show((p * c <= j + d * c) & (j <= p * c + d * c))
    h0: 0 <= c = linarith(h)
    a1: p * c <= s * c = L.mul_right(l1, h0)
    a2: s * c <= (p + d) * c = L.mul_right(l2, h0)
    a3: s * c == c * s = ring
    a4: (p + d) * c == p * c + d * c = ring
    one: p * c <= j + d * c = linarith(a1, a3, m2)
    two: j <= p * c + d * c = linarith(a2, a3, a4, m1)
    return L.conjI(one, two)


@theorem(theory="uniform_law")
def commuted(p: real, c: real, j: real, q: real):
    h, k = given(p * c == j, q * c == j)
    show(c * p == c * q)
    a1: c * p == p * c = ring
    a2: c * q == q * c = ring
    return linarith(a1, a2, h, k)


@theorem(theory="uniform_law")
def uniform_layer(f: Fn[real, real], u: real, v: real, K: real, p: real, k: nat):
    h, r, b, c, hp, ii = given(
        u < v,
        random_var(borel_reals, f),
        all(0 <= f(x) for x in real),
        all(f(x) <= K for x in real),
        has_expect(borel_reals, uniform_prob(u, v), f, p),
        has_real_integral(f, real_integral(real_closed_interval(u, v), f), real_closed_interval(u, v)),
    )
    show((p * (v - u) <= real_integral(real_closed_interval(u, v), f) + real(1) / (real(k) + 1) * (v - u)) & (real_integral(real_closed_interval(u, v), f) <= p * (v - u) + real(1) / (real(k) + 1) * (v - u)))
    d0: 0 < v - u = linarith(h)
    uv: u <= v = linarith(h)
    n, hn = choose(L.grid(B=K, k=k))
    q: 0 < real(1) / (real(k) + 1) = L.small_inverse_pos
    for x in real:
        c1: f(x) <= K = c
        c2: f(x) <= real(n) * (real(1) / (real(k) + 1)) = linarith(c1, hn)
    lc = L.layer_cake(hp, b, c2, q)
    l1 = L.conjD1(lc)
    l2 = L.conjD2(lc)
    i0: has_real_integral(lambda x: psum(lambda i: real(1) / (real(k) + 1) if real(i) * (real(1) / (real(k) + 1)) < f(x) else real(0), n), (v - u) * psum(lambda i: real(1) / (real(k) + 1) * uniform_prob(u, v, {w for w in real if real(i) * (real(1) / (real(k) + 1)) < f(w)}), n), real_closed_interval(u, v)) = step_integral(r, h)
    i1: has_real_integral(Fn[real, real](lambda x: real(1) / (real(k) + 1)), real(1) / (real(k) + 1) * (v - u), real_closed_interval(u, v)) = L.has_real_integral_const(uv)
    i2: has_real_integral(lambda x: f(x) + real(1) / (real(k) + 1), real_integral(real_closed_interval(u, v), f) + real(1) / (real(k) + 1) * (v - u), real_closed_interval(u, v)) = L.has_real_integral_add(ii, i1)
    for x in real:
        s = uniform_near(b, c, hn, x=x)
        s1: implies(x in real_closed_interval(u, v), f(x) <= psum(lambda i: real(1) / (real(k) + 1) if real(i) * (real(1) / (real(k) + 1)) < f(x) else real(0), n)) = by(auto, L.conjD1(s))
        s2: implies(x in real_closed_interval(u, v), psum(lambda i: real(1) / (real(k) + 1) if real(i) * (real(1) / (real(k) + 1)) < f(x) else real(0), n) <= f(x) + real(1) / (real(k) + 1)) = by(auto, L.conjD2(s))
    m1: real_integral(real_closed_interval(u, v), f) <= (v - u) * psum(lambda i: real(1) / (real(k) + 1) * uniform_prob(u, v, {w for w in real if real(i) * (real(1) / (real(k) + 1)) < f(w)}), n) = L.has_real_integral_le(ii, i0, s1)
    m2: (v - u) * psum(lambda i: real(1) / (real(k) + 1) * uniform_prob(u, v, {w for w in real if real(i) * (real(1) / (real(k) + 1)) < f(w)}), n) <= real_integral(real_closed_interval(u, v), f) + real(1) / (real(k) + 1) * (v - u) = L.has_real_integral_le(i0, i2, s2)
    t = uniform_close(d0, l1, l2, m1, m2)
    t1: p * (v - u) <= real_integral(real_closed_interval(u, v), f) + real(1) / (real(k) + 1) * (v - u) = L.conjD1(t)
    t2: real_integral(real_closed_interval(u, v), f) <= p * (v - u) + real(1) / (real(k) + 1) * (v - u) = L.conjD2(t)
    return L.conjI(t1, t2)


@theorem(theory="uniform_law")
def uniform_expect(f: Fn[real, real], u: real, v: real, K: real):
    "The expectation for the uniform probability is the integral divided by the length."
    h, r, b, c = given(u < v, random_var(borel_reals, f), all(0 <= f(x) for x in real), all(f(x) <= K for x in real))
    show(has_expect(borel_reals, uniform_prob(u, v), f, real_integral(real_closed_interval(u, v), f) / (v - u)))
    pr: prob_space(borel_reals, uniform_prob(u, v)) = uniform_space(h)
    d0: 0 < v - u = linarith(h)
    nz: ~(v - u == 0) = arith(d0)
    b0: 0 <= f(0) = b
    c0: f(0) <= K = c
    for x in real:
        b1: 0 <= f(x) = b
        lo: -K <= f(x) = linarith(b1, b0, c0)
    p, hp = choose(L.expect_bounded(pr, r, lo, c))
    it: real_integrable_on(f, real_closed_interval(u, v)) = uniform_integrable(h, r, b, c)
    ii: has_real_integral(f, real_integral(real_closed_interval(u, v), f), real_closed_interval(u, v)) = L.real_integrable_integral(it)
    uv: u <= v = linarith(h)
    for k in nat:
        o: (p * (v - u) <= real_integral(real_closed_interval(u, v), f) + real(1) / (real(k) + 1) * (v - u)) & (real_integral(real_closed_interval(u, v), f) <= p * (v - u) + real(1) / (real(k) + 1) * (v - u)) = uniform_layer(h, r, b, c, hp, ii)
    d1: 0 <= v - u = linarith(d0)
    eq: p * (v - u) == real_integral(real_closed_interval(u, v), f) = L.close_enough(d1, o)
    e1: real_integral(real_closed_interval(u, v), f) / (v - u) * (v - u) == real_integral(real_closed_interval(u, v), f) = L.real_div_rmul(nz)
    e2: (v - u) * p == (v - u) * (real_integral(real_closed_interval(u, v), f) / (v - u)) = commuted(eq, e1)
    e3: p == real_integral(real_closed_interval(u, v), f) / (v - u) = L.real_eq_lcancel(nz, e2)
    for x in real:
        e4: f(x) == f(x) = L.eq_refl
    return L.expect_same(hp, e4, e3)


@theorem(theory="uniform_law")
def uniform_interval(u: real, v: real, c: real, d: real):
    "The probability of an interval is its length divided by the whole length."
    h1, h2, h3 = given(u <= c, c <= d, d <= v)
    show(uniform_prob(u, v, real_closed_interval(c, d)) == (d - c) / (v - u))
    for x in real:
        a1: (x in real_closed_interval(c, d) & real_closed_interval(u, v)) == ((x in real_closed_interval(c, d)) & ((u <= x) & (x <= v))) = slab_in
        a2: (x in real_closed_interval(c, d)) == ((c <= x) & (x <= d)) = L.in_real_closed_interval
        if (c <= x) & (x <= d):
            y: (c <= x) & (x <= d)
            y1: u <= x = linarith(L.conjD1(y), h1)
            y2: x <= v = linarith(L.conjD2(y), h3)
            k: (u <= x) & (x <= v) = L.conjI(y1, y2)
        a: (x in real_closed_interval(c, d) & real_closed_interval(u, v)) == (x in real_closed_interval(c, d)) = by(auto, a1, a2, k)
    e: real_closed_interval(c, d) & real_closed_interval(u, v) == real_closed_interval(c, d) = L.member_ext(a)
    w0: real_measure(real_closed_interval(c, d)) == max(d - c, 0) = L.real_measure_real_interval1
    w1: max(d - c, 0) == d - c = arith(h2)
    w2: real_measure(real_closed_interval(c, d) & real_closed_interval(u, v)) == real_measure(real_closed_interval(c, d)) == max(d - c, 0) == d - c = by(e, w0, w1)
    w3: uniform_prob(u, v, real_closed_interval(c, d)) == real_measure(real_closed_interval(c, d) & real_closed_interval(u, v)) / (v - u) == (d - c) / (v - u) = by(L.uniform_prob_def, w2)
    return w3
