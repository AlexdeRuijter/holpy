"""Proofs of the ``product_measures`` theorems. The product of two measures, Tonelli and Fubini."""
# ruff: noqa: F821, F722, F841, F842

from __future__ import annotations

from typing import TypeVar

from holpy.kernel.type import BoolType, NatType, RealType, TConst, TFun, TVar
from holpy.pyproof import *
from holpy.pyproof import Domain, register_domain
from holpy.pyproof.library import *

a = TypeVar("a")
b = TypeVar("b")

_REL = TFun(TVar("a"), TVar("b"), BoolType)
register_domain("prels")(lambda _c, _e: Domain(_REL))
register_domain("prelseqs")(lambda _c, _e: Domain(TFun(NatType, _REL)))
register_domain("prelclasses")(lambda _c, _e: Domain(TFun(_REL, BoolType)))
register_domain("psetsa")(lambda _c, _e: Domain(TConst("set", TVar("a"))))
register_domain("psetsb")(lambda _c, _e: Domain(TConst("set", TVar("b"))))
register_domain("ppsets")(lambda _c, _e: Domain(TConst("set", TConst("prod", TVar("a"), TVar("b")))))

NEW = [
    ('prod_measure',
     {"name": "product_joint_mono", "ty": "thm", "vars": {"M": "'a set set", "N": "'b set set", "L1": "'b set set", "R": "'a ⇒ 'b ⇒ bool"}, "prop": "joint_event M N R ⟶ sigma_algebra L1 ⟶ (∀B. B ∈ N ⟶ B ∈ L1) ⟶ joint_event M L1 R"}),
    ('product_joint_mono',
     {"name": "product_slice_in", "ty": "thm", "vars": {"M": "'a set set", "N": "'b set set", "R": "'a ⇒ 'b ⇒ bool", "x": "'a"}, "prop": "joint_event M N R ⟶ {y. R x y} ∈ N"}),
    ('product_slice_in',
     {"name": "product_slice_rv", "ty": "thm", "vars": {"D": "'a set set", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "B": "'b set"}, "prop": ["is_measure E k ", "⟶ joint_event (measurable_sets D) (measurable_sets E) R ", "   ⟶ B ∈ E ⟶ random_var (measurable_sets D) (λx. k ({y. R x y} ∩ B))"]}),
    ('product_slice_rv',
     {"name": "product_inner", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "A": "'a set", "B": "'b set"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ joint_event (measurable_sets D) (measurable_sets E) R ", "      ⟶ A ∈ D ", "         ⟶ B ∈ E ", "            ⟶ (∃s. has_lebesgue_integral D m (λx. if x ∈ A then k ({y. R x y} ∩ B) else 0) s ∧ ", "                  0 ≤ s ∧ s ≤ k B * m A)"]}),
    ('product_inner',
     {"name": "product_le", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "A": "'a set", "B": "'b set", "r": "real", "s": "real"}, "prop": ["has_product D m E k R r ", "⟶ A ∈ D ", "   ⟶ B ∈ E ", "      ⟶ has_lebesgue_integral D m (λx. if x ∈ A then k ({y. R x y} ∩ B) else 0) s ", "         ⟶ s ≤ r"]}),
    ('product_le',
     {"name": "product_intro", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "c": "real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ joint_event (measurable_sets D) (measurable_sets E) R ", "      ⟶ (∀A. ∀B. ∀s. A ∈ D ", "                ⟶ B ∈ E ", "                   ⟶ has_lebesgue_integral D m (λx. if x ∈ A then k ({y. R x y} ∩ B) else 0) s ", "                      ⟶ s ≤ c) ", "         ⟶ (∃r. has_product D m E k R r ∧ r ≤ c)"]}),
    ('product_intro',
     {"name": "has_product_unique", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "r": "real", "s": "real"}, "prop": "has_product D m E k R r ⟶ has_product D m E k R s ⟶ r = s"}),
    ('has_product_unique',
     {"name": "prod_sets_in", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "S": "('a, 'b) prod set"}, "prop": "S ∈ prod_sets D m E k ⟷ (∃r. has_product D m E k (λx. λy. Pair x y ∈ S) r)"}),
    ('prod_sets_in',
     {"name": "prod_measure_value", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "S": "('a, 'b) prod set", "r": "real"}, "prop": ["has_product D m E k (λx. λy. Pair x y ∈ S) r ", "⟶ S ∈ prod_sets D m E k ∧ prod_measure D m E k S = r"]}),
    ('prod_measure_value',
     {"name": "prod_measure_has", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "S": "('a, 'b) prod set"}, "prop": ["S ∈ prod_sets D m E k ", "⟶ has_product D m E k (λx. λy. Pair x y ∈ S) (prod_measure D m E k S)"]}),
    ('prod_measure_has',
     {"name": "product_finite_rect", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "A": "'a set", "B": "'b set"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ joint_event (measurable_sets D) (measurable_sets E) R ", "      ⟶ A ∈ D ", "         ⟶ B ∈ E ", "            ⟶ (∀x. ∀y. R x y ⟶ x ∈ A ∧ y ∈ B) ⟶ (∃r. has_product D m E k R r ∧ r ≤ k B * m A)"]}),
    ('product_finite_rect',
     {"name": "product_inner_mono", "ty": "thm", "vars": {"E": "'b set set", "k": "'b set ⇒ real", "D": "'a set set", "m": "'a set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "T": "'a ⇒ 'b ⇒ bool", "A": "'a set", "B": "'b set", "s": "real", "t": "real"}, "prop": ["is_measure E k ", "⟶ joint_event (measurable_sets D) (measurable_sets E) R ", "   ⟶ joint_event (measurable_sets D) (measurable_sets E) T ", "      ⟶ B ∈ E ", "         ⟶ (∀x. ∀y. R x y ⟶ T x y) ", "            ⟶ has_lebesgue_integral D m (λx. if x ∈ A then k ({y. R x y} ∩ B) else 0) s ", "               ⟶ has_lebesgue_integral D m (λx. if x ∈ A then k ({y. T x y} ∩ B) else 0) t ", "                  ⟶ s ≤ t"]}),
    ('product_inner_mono',
     {"name": "product_below", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "T": "'a ⇒ 'b ⇒ bool", "r": "real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ joint_event (measurable_sets D) (measurable_sets E) R ", "      ⟶ has_product D m E k T r ", "         ⟶ (∀x. ∀y. R x y ⟶ T x y) ⟶ (∃s. has_product D m E k R s ∧ s ≤ r)"]}),
]


@theorem(theory="product_measures")
def product_joint_mono(M: Set[Set[a]], N: Set[Set[b]], L1: Set[Set[b]], R: Fn[a, b, bool]):
    "A jointly measurable relation stays so when the second sigma-algebra is larger."
    j, sl, sub = given(joint_event(M, N, R), sigma_algebra(L1), all(implies(B in N, B in L1) for B in psetsb))
    show(joint_event(M, L1, R))
    sp = L.joint_spaces(j)
    sm = L.conjD1(sp)
    for A in psetsa:
        for B in psetsb:
            if A in M:
                am: A in M
                if B in N:
                    bn: B in N
                    bl: B in L1 = by(sub, bn)
                    r1: joint_event(M, L1, lambda x, y: (x in A) & (y in B)) = L.joint_event_rectangle(sm, sl, am, bl)
    for S in prels:
        if joint_event(M, L1, S):
            s: joint_event(M, L1, S)
            r2: joint_event(M, L1, lambda x, y: ~S(x, y)) = L.joint_event_not(s)
    for S in prelseqs:
        if all(joint_event(M, L1, S(n)) for n in nat) and all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat):
            g: all(joint_event(M, L1, S(n)) for n in nat) and all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat)
            g1 = L.conjD1(g)
            r3: joint_event(M, L1, lambda x, y: any(S(n, x, y) for n in nat)) = L.joint_event_union(g1)
    def K(T: Fn[a, b, bool]):
        return joint_event(M, L1, T)

    return L.joint_induct(j, r1, r2, r3, K=K)


@theorem(theory="product_measures")
def product_slice_in(M: Set[Set[a]], N: Set[Set[b]], R: Fn[a, b, bool], x: a):
    "A slice of a jointly measurable relation is measurable."
    j = given(joint_event(M, N, R))
    show({y for y in b if R(x, y)} in N)
    sp = L.joint_spaces(j)
    sn = L.conjD2(sp)

    def K(R: Fn[a, b, bool]):
        return {y for y in b if R(x, y)} in N

    for A in psetsa:
        for B in psetsb:
            if A in M:
                if B in N:
                    bn: B in N
                    s1: {y for y in b if (x in A) & (y in B)} in N = L.event_and(sn, L.event_const(sn, c=x in A), L.event_member(bn))
                    rect: K(lambda x, y: (x in A) & (y in B)) = by(auto, s1)
            rect1: implies(A in M, implies(B in N, K(lambda x, y: (x in A) & (y in B)))) = auto
    for S in prels:
        if K(S):
            k: K(S)
            s: {y for y in b if S(x, y)} in N = k
            s2: {y for y in b if ~S(x, y)} in N = L.event_not(sn, s)
            two: K(lambda x, y: ~S(x, y)) = by(auto, s2)
    for S in prelseqs:
        if all(K(S(n)) for n in nat) and all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat):
            k: all(K(S(n)) for n in nat) and all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat)
            ka = L.conjD1(k)
            for n in nat:
                kn: K(S(n)) = ka
                e: {y for y in b if S(n, x, y)} in N = kn
            s3: {y for y in b if any(S(n, x, y) for n in nat)} in N = L.event_ex(sn, e)
            three: K(lambda x, y: any(S(n, x, y) for n in nat)) = by(auto, s3)
    return L.joint_induct(j, rect1, two, three, K=K)


@theorem(theory="product_measures")
def product_slice_rv(D: Set[Set[a]], E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], B: Set[b]):
    "The measure of the slice inside a set of finite measure depends measurably on the point."
    h, j, hB = given(is_measure(E, k), joint_event(measurable_sets(D), measurable_sets(E), R), B in E)
    show(random_var(measurable_sets(D), lambda x: k({y for y in b if R(x, y)} & B)))
    sp = L.joint_spaces(j)
    sm = L.conjD1(sp)
    k0 = L.measure_nonneg(h, hB)
    for x in a:
        sl: {y for y in b if R(x, y)} in measurable_sets(E) = L.product_slice_in(j)
        all_: all(implies(C in E, {y for y in b if R(x, y)} & C in E) for C in psetsb) = L.measure_measurable_in(sl)
        m1: {y for y in b if R(x, y)} & B in E = by(all_, hB)
    if k(B) == 0:
        z: k(B) == 0
        for x in a:
            for y in b:
                i1: (y in {y for y in b if R(x, y)} & B) == ((y in {y for y in b if R(x, y)}) & (y in B)) = L.member_inter_iff
                i2: implies(y in {y for y in b if R(x, y)} & B, y in B) = by(auto, i1)
            l1: k({y for y in b if R(x, y)} & B) <= k(B) = L.measure_mono(h, m1, hB, i2)
            l2: 0 <= k({y for y in b if R(x, y)} & B) = L.measure_nonneg(h, m1)
            e: 0 == k({y for y in b if R(x, y)} & B) = linarith(z, l1, l2)
        c: random_var(measurable_sets(D), lambda x: real(0)) = L.rv_const(sm, c=real(0))
        r: random_var(measurable_sets(D), lambda x: k({y for y in b if R(x, y)} & B)) = L.rv_same(c, e)
    else:
        nz: ~(k(B) == 0)
        pos: 0 < k(B) = linarith(k0, nz)
        cs = L.measure_cut_sigma(h, hB)
        ps = L.measure_cut_space(h, hB, pos)
        for C in psetsb:
            if C in measurable_sets(E):
                c1: C in measurable_sets(E)
                c2: all(implies(B in E, C in cut_sets(E, B)) for B in psetsb) = L.measure_measurable_cut(c1)
                c3: C in cut_sets(E, B) = by(c2, hB)
            sub: implies(C in measurable_sets(E), C in cut_sets(E, B)) = auto
        j2: joint_event(measurable_sets(D), cut_sets(E, B), R) = L.product_joint_mono(j, cs, sub)
        te = L.tonelli_event(ps, j2)
        rv: random_var(measurable_sets(D), lambda x: cut_prob(k, B, {y for y in b if R(x, y)})) = L.conjD2(te)
        sc: random_var(measurable_sets(D), lambda x: k(B) * cut_prob(k, B, {y for y in b if R(x, y)})) = L.rv_scale(sm, rv, c=k(B))
        for x in a:
            d1: cut_prob(k, B, {y for y in b if R(x, y)}) == k({y for y in b if R(x, y)} & B) / k(B) = L.cut_prob_def
            d2: k(B) * (k({y for y in b if R(x, y)} & B) / k(B)) == k({y for y in b if R(x, y)} & B) = L.real_div_lmul(nz)
            d4: k(B) * cut_prob(k, B, {y for y in b if R(x, y)}) == k({y for y in b if R(x, y)} & B) = by(d1, d2)
        r: random_var(measurable_sets(D), lambda x: k({y for y in b if R(x, y)} & B)) = L.rv_same(sc, d4)
    return r


@theorem(theory="product_measures")
def product_inner(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], A: Set[a], B: Set[b]):
    "The integral over a set of finite measure of the measure of the slices exists, and lies between 0 and the area of the rectangle."
    h, g, j, hA, hB = given(is_measure(D, m), is_measure(E, k), joint_event(measurable_sets(D), measurable_sets(E), R), A in D, B in E)
    show(any(has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, s) and (0 <= s) and (s <= k(B) * m(A)) for s in real))
    k0 = L.measure_nonneg(g, hB)
    z0: real(0) <= real(0) = auto
    top = L.lebesgue_integral_indicator(h, hA, k0)
    bot = L.lebesgue_integral_indicator(h, hA, z0)
    sm = L.sigma_algebra_measurable_sets(h)
    rv = L.product_slice_rv(g, j, hB)
    am = L.measure_measurable_finite(h, hA)
    ri = L.rv_restrict(sm, am, rv)
    for x in a:
        sl: {y for y in b if R(x, y)} in measurable_sets(E) = L.product_slice_in(j)
        al: all(implies(C in E, {y for y in b if R(x, y)} & C in E) for C in psetsb) = L.measure_measurable_in(sl)
        m1: {y for y in b if R(x, y)} & B in E = by(al, hB)
        for y in b:
            i1: (y in {y for y in b if R(x, y)} & B) == ((y in {y for y in b if R(x, y)}) & (y in B)) = L.member_inter_iff
            i2: implies(y in {y for y in b if R(x, y)} & B, y in B) = by(auto, i1)
        l1: k({y for y in b if R(x, y)} & B) <= k(B) = L.measure_mono(g, m1, hB, i2)
        l2: 0 <= k({y for y in b if R(x, y)} & B) = L.measure_nonneg(g, m1)
        if x in A:
            u: x in A
            e1: (k({y for y in b if R(x, y)} & B) if x in A else 0) == k({y for y in b if R(x, y)} & B) = L.if_P1(u)
            e2: (k(B) if x in A else 0) == k(B) = L.if_P1(u)
            e3: (real(0) if x in A else 0) == real(0) = L.if_P1(u)
            lo: (real(0) if x in A else 0) <= (k({y for y in b if R(x, y)} & B) if x in A else 0) = linarith(e1, e3, l2)
            hi: (k({y for y in b if R(x, y)} & B) if x in A else 0) <= (k(B) if x in A else 0) = linarith(e1, e2, l1)
            nl: -(k(B) if x in A else 0) <= (k({y for y in b if R(x, y)} & B) if x in A else 0) = linarith(e1, e2, l2, k0)
        else:
            u: ~(x in A)
            e1: (k({y for y in b if R(x, y)} & B) if x in A else 0) == 0 = L.if_not_P1(u)
            e2: (k(B) if x in A else 0) == 0 = L.if_not_P1(u)
            e3: (real(0) if x in A else 0) == 0 = L.if_not_P1(u)
            lo: (real(0) if x in A else 0) <= (k({y for y in b if R(x, y)} & B) if x in A else 0) = linarith(e1, e3)
            hi: (k({y for y in b if R(x, y)} & B) if x in A else 0) <= (k(B) if x in A else 0) = linarith(e1, e2)
            nl: -(k(B) if x in A else 0) <= (k({y for y in b if R(x, y)} & B) if x in A else 0) = linarith(e1, e2)
    ex = L.lebesgue_integral_dominated(top, ri, nl, hi)
    s, hs = choose(ex)
    up = L.lebesgue_integral_mono(hs, top, hi)
    lw = L.lebesgue_integral_mono(bot, hs, lo)
    z: real(0) * m(A) == 0 = arith
    lw0: 0 <= s = linarith(lw, z)
    return by(L.conjI(hs, L.conjI(lw0, up)), witness=s)


@theorem(theory="product_measures")
def product_le(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], A: Set[a], B: Set[b], r: real, s: real):
    "Every rectangle integral is at most the product measure."
    hp, hA, hB, hs = given(has_product(D, m, E, k, R, r), A in D, B in E, has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, s))
    show(s <= r)
    d = L.has_product_def(hp)
    d2 = L.conjD1(L.conjD2(d))
    ex = d2(A, B, hA, hB)
    t, ht = choose(ex)
    q = L.lebesgue_integral_unique(hs, L.conjD2(ht))
    u = L.conjD1(ht)
    return linarith(q, u)


@theorem(theory="product_measures")
def product_intro(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], c: real):
    "A jointly measurable relation whose rectangle integrals are bounded has a product measure, at most that bound."
    h, g, j, bd = given(is_measure(D, m), is_measure(E, k), joint_event(measurable_sets(D), measurable_sets(E), R),
                        all(implies(A in D, implies(B in E, implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, s), s <= c))) for A in psetsa for B in psetsb for s in real))
    show(any(has_product(D, m, E, k, R, r) and r <= c for r in real))

    def V(s: real):
        return any(any((A in D) and (B in E) and has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, s) for B in psetsb) for A in psetsa)

    S = {s for s in real if V(s)}
    for s in real:
        mm: (s in {s for s in real if V(s)}) == V(s) = L.member_collect
        if s in {s for s in real if V(s)}:
            x: s in {s for s in real if V(s)}
            v: V(s) = by(auto, mm, x)
            A, hAx = choose(v)
            B, hABx = choose(hAx)
            a1 = L.conjD1(hABx)
            b1 = L.conjD1(L.conjD2(hABx))
            i1 = L.conjD2(L.conjD2(hABx))
            r2: s <= c = by(bd, a1, b1, i1)
    ub: any(all(implies(s in {s for s in real if V(s)}, s <= d) for s in real) for d in real) = by(r2, witness=c)
    e0: Set[a]() in D = L.conjD1(L.measure_empty(h))
    f0: Set[b]() in E = L.conjD1(L.measure_empty(g))
    i0 = L.product_inner(h, g, j, e0, f0)
    s0, hs0 = choose(i0)
    w0: any((Set[a]() in D) and (B in E) and has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in Set[a]() else 0, s0) for B in psetsb) = by(L.conjI(e0, L.conjI(f0, L.conjD1(hs0))), witness=Set[b]())
    v0: V(s0) = by(w0, witness=Set[a]())
    mm0: (s0 in {s for s in real if V(s)}) == V(s0) = L.member_collect
    m0: s0 in {s for s in real if V(s)} = by(auto, mm0, v0)
    if {s for s in real if V(s)} == Set[real]():
        e: {s for s in real if V(s)} == Set[real]()
        m1: s0 in Set[real]() = by(e, m0)
        m2: ~(s0 in Set[real]()) = L.member_empty
        bad: False = auto
    ne: ~({s for s in real if V(s)} == Set[real]()) = auto
    t = L.sup(ne, ub)
    t1 = L.conjD1(t)
    t2 = L.conjD2(t)
    top: sup({s for s in real if V(s)}) <= c = by(t2, r2)
    for A in psetsa:
        for B in psetsb:
            if A in D:
                aa: A in D
                if B in E:
                    bb: B in E
                    i2 = L.product_inner(h, g, j, aa, bb)
                    s, hs = choose(i2)
                    i3 = L.conjD1(hs)
                    w1: any((A in D) and (F in E) and has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in A else 0, s) for F in psetsb) = by(L.conjI(aa, L.conjI(bb, i3)), witness=B)
                    v: V(s) = by(w1, witness=A)
                    mm: (s in {s for s in real if V(s)}) == V(s) = L.member_collect
                    ms: s in {s for s in real if V(s)} = by(auto, mm, v)
                    le: s <= sup({s for s in real if V(s)}) = by(t1, ms)
                    ex: any((t <= sup({s for s in real if V(s)})) and has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, t) for t in real) = by(L.conjI(le, i3), witness=s)
                ex1: implies(B in E, any((t <= sup({s for s in real if V(s)})) and has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, t) for t in real)) = auto
    for d in real:
        if all(implies(A in D, implies(B in E, implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, s), s <= d))) for A in psetsa for B in psetsb for s in real):
            hd: all(implies(A in D, implies(B in E, implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, s), s <= d))) for A in psetsa for B in psetsb for s in real)
            for s in real:
                if s in {s for s in real if V(s)}:
                    x: s in {s for s in real if V(s)}
                    mm: (s in {s for s in real if V(s)}) == V(s) = L.member_collect
                    v: V(s) = by(auto, mm, x)
                    A, hAx = choose(v)
                    B, hABx = choose(hAx)
                    a1 = L.conjD1(hABx)
                    b1 = L.conjD1(L.conjD2(hABx))
                    i1 = L.conjD2(L.conjD2(hABx))
                    r3: s <= d = by(hd, a1, b1, i1)
            least: sup({s for s in real if V(s)}) <= d = by(t2, r3)
    hp: has_product(D, m, E, k, R, sup({s for s in real if V(s)})) = by(L.has_product_def, L.conjI(j, L.conjI(ex1, least)))
    return by(L.conjI(hp, top), witness=sup({s for s in real if V(s)}))


@theorem(theory="product_measures")
def has_product_unique(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], r: real, s: real):
    "A relation has at most one product measure."
    hr, hs = given(has_product(D, m, E, k, R, r), has_product(D, m, E, k, R, s))
    show(r == s)
    dr = L.has_product_def(hr)
    ds = L.has_product_def(hs)
    ur = L.conjD2(L.conjD2(dr))
    us = L.conjD2(L.conjD2(ds))
    for A in psetsa:
        for B in psetsb:
            for t in real:
                if A in D:
                    aa1: A in D
                    if B in E:
                        bb1: B in E
                        if has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, t):
                            tt1: has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, t)
                            l1: t <= s = L.product_le(hs, aa1, bb1, tt1)
    x1: r <= s = by(ur)
    for A in psetsa:
        for B in psetsb:
            for t in real:
                if A in D:
                    aa2: A in D
                    if B in E:
                        bb2: B in E
                        if has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, t):
                            tt2: has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, t)
                            l2: t <= r = L.product_le(hr, aa2, bb2, tt2)
    x2: s <= r = by(us)
    return linarith(x1, x2)


@theorem(theory="product_measures")
def prod_sets_in(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", S: "('a, 'b) prod set"):
    "The sets of finite product measure are those whose relation has a product measure."
    show((S in prod_sets(D, m, E, k)) == any(has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, r) for r in real))
    c: (S in {S for S in ppsets if any(has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, r) for r in real)}) == any(has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, r) for r in real) = L.member_collect
    return by(L.prod_sets_def, c)


@theorem(theory="product_measures")
def prod_measure_value(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", S: "('a, 'b) prod set", r: real):
    "A product measure of the relation of a set is the measure of the set."
    h = given(has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, r))
    show((S in prod_sets(D, m, E, k)) and (prod_measure(D, m, E, k, S) == r))
    ex: any(has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, t) for t in real) = by(h, witness=r)
    s: S in prod_sets(D, m, E, k) = by(L.prod_sets_in, ex)
    for t in real:
        if has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, t):
            y: has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, t)
            u: t == r = L.has_product_unique(y, h)
    v: The(lambda t: has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, t)) == r = L.the_equality(h, u)
    w: prod_measure(D, m, E, k, S) == r = by(L.prod_measure_def, v)
    return L.conjI(s, w)


@theorem(theory="product_measures")
def prod_measure_has(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", S: "('a, 'b) prod set"):
    "A set of finite product measure has its measure as product measure of its relation."
    h = given(S in prod_sets(D, m, E, k))
    show(has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, prod_measure(D, m, E, k, S)))
    ex: any(has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, t) for t in real) = by(L.prod_sets_in, h)
    r, hr = choose(ex)
    v = L.prod_measure_value(hr)
    e: prod_measure(D, m, E, k, S) == r = L.conjD2(v)
    return by(e, hr)


@theorem(theory="product_measures")
def product_finite_rect(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], A: Set[a], B: Set[b]):
    "A jointly measurable relation inside a rectangle with sides of finite measure has a product measure."
    h, g, j, hA, hB, sub = given(is_measure(D, m), is_measure(E, k), joint_event(measurable_sets(D), measurable_sets(E), R), A in D, B in E,
                                 all(all(implies(R(x, y), (x in A) and (y in B)) for y in b) for x in a))
    show(any(has_product(D, m, E, k, R, r) and r <= k(B) * m(A) for r in real))
    for C in psetsa:
        for F in psetsb:
            for s in real:
                if C in D:
                    cc: C in D
                    if F in E:
                        ff: F in E
                        if has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in C else 0, s):
                            ss: has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in C else 0, s)
                            ex = L.product_inner(h, g, j, hA, hB)
                            t, ht = choose(ex)
                            tt = L.conjD1(ht)
                            up = L.conjD2(L.conjD2(ht))
                            jf = L.product_inner(h, g, j, cc, ff)
                            for x in a:
                                sl: {y for y in b if R(x, y)} in measurable_sets(E) = L.product_slice_in(j)
                                al: all(implies(G in E, {y for y in b if R(x, y)} & G in E) for G in psetsb) = L.measure_measurable_in(sl)
                                m1: {y for y in b if R(x, y)} & F in E = by(al, ff)
                                m2: {y for y in b if R(x, y)} & B in E = by(al, hB)
                                n2: 0 <= k({y for y in b if R(x, y)} & B) = L.measure_nonneg(g, m2)
                                n1: 0 <= k({y for y in b if R(x, y)} & F) = L.measure_nonneg(g, m1)
                                sx = sub(x)
                                for y in b:
                                    i1: (y in {y for y in b if R(x, y)} & F) == ((y in {y for y in b if R(x, y)}) & (y in F)) = L.member_inter_iff
                                    i2: (y in {y for y in b if R(x, y)} & B) == ((y in {y for y in b if R(x, y)}) & (y in B)) = L.member_inter_iff
                                    i3: (y in {y for y in b if R(x, y)}) == R(x, y) = L.member_collect
                                    i4: implies(R(x, y), (x in A) and (y in B)) = sx(y)
                                    i5: implies(y in {y for y in b if R(x, y)} & F, y in {y for y in b if R(x, y)} & B) = by(auto, i1, i2, i3, i4)
                                l1: k({y for y in b if R(x, y)} & F) <= k({y for y in b if R(x, y)} & B) = L.measure_mono(g, m1, m2, i5)
                                if x in A:
                                    u: x in A
                                    e1: (k({y for y in b if R(x, y)} & B) if x in A else 0) == k({y for y in b if R(x, y)} & B) = L.if_P1(u)
                                    if x in C:
                                        v: x in C
                                        e2: (k({y for y in b if R(x, y)} & F) if x in C else 0) == k({y for y in b if R(x, y)} & F) = L.if_P1(v)
                                        le: (k({y for y in b if R(x, y)} & F) if x in C else 0) <= (k({y for y in b if R(x, y)} & B) if x in A else 0) = linarith(e1, e2, l1)
                                    else:
                                        v: ~(x in C)
                                        e2: (k({y for y in b if R(x, y)} & F) if x in C else 0) == 0 = L.if_not_P1(v)
                                        le: (k({y for y in b if R(x, y)} & F) if x in C else 0) <= (k({y for y in b if R(x, y)} & B) if x in A else 0) = linarith(e1, e2, n2)
                                else:
                                    u: ~(x in A)
                                    e1: (k({y for y in b if R(x, y)} & B) if x in A else 0) == 0 = L.if_not_P1(u)
                                    for y in b:
                                        i1: (y in {y for y in b if R(x, y)} & F) == ((y in {y for y in b if R(x, y)}) & (y in F)) = L.member_inter_iff
                                        i3: (y in {y for y in b if R(x, y)}) == R(x, y) = L.member_collect
                                        i4: implies(R(x, y), (x in A) and (y in B)) = sx(y)
                                        i6: ~(y in {y for y in b if R(x, y)} & F) = by(auto, i1, i3, i4, u)
                                        i7: ~(y in Set[b]()) = L.member_empty
                                        i8: (y in {y for y in b if R(x, y)} & F) == (y in Set[b]()) = by(auto, i6, i7)
                                    q: {y for y in b if R(x, y)} & F == Set[b]() = L.member_ext(i8)
                                    z = L.conjD2(L.measure_empty(g))
                                    z1: k({y for y in b if R(x, y)} & F) == 0 = by(q, z)
                                    if x in C:
                                        v: x in C
                                        e3: (k({y for y in b if R(x, y)} & F) if x in C else 0) == k({y for y in b if R(x, y)} & F) = L.if_P1(v)
                                        e2: (k({y for y in b if R(x, y)} & F) if x in C else 0) == 0 = linarith(e3, z1)
                                    else:
                                        v: ~(x in C)
                                        e2: (k({y for y in b if R(x, y)} & F) if x in C else 0) == 0 = L.if_not_P1(v)
                                    le: (k({y for y in b if R(x, y)} & F) if x in C else 0) <= (k({y for y in b if R(x, y)} & B) if x in A else 0) = linarith(e1, e2)
                            w: s <= t = L.lebesgue_integral_mono(ss, tt, le)
                            fin: s <= k(B) * m(A) = linarith(w, up)
    bd: all(implies(C in D, implies(F in E, implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in C else 0, s), s <= k(B) * m(A)))) for C in psetsa for F in psetsb for s in real) = auto
    return L.product_intro(h, g, j, bd)


@theorem(theory="product_measures")
def product_inner_mono(E: Set[Set[b]], k: "'b set ⇒ real", D: Set[Set[a]], m: "'a set ⇒ real", R: Fn[a, b, bool], T: Fn[a, b, bool], A: Set[a], B: Set[b], s: real, t: real):
    "A smaller relation has smaller rectangle integrals."
    g, j, jt, hB, sub, hs, ht = given(is_measure(E, k), joint_event(measurable_sets(D), measurable_sets(E), R), joint_event(measurable_sets(D), measurable_sets(E), T), B in E,
                                      all(all(implies(R(x, y), T(x, y)) for y in b) for x in a),
                                      has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, s),
                                      has_lebesgue_integral(D, m, lambda x: k({y for y in b if T(x, y)} & B) if x in A else 0, t))
    show(s <= t)
    for x in a:
        sl: {y for y in b if R(x, y)} in measurable_sets(E) = L.product_slice_in(j)
        tl: {y for y in b if T(x, y)} in measurable_sets(E) = L.product_slice_in(jt)
        al: all(implies(G in E, {y for y in b if R(x, y)} & G in E) for G in psetsb) = L.measure_measurable_in(sl)
        bl: all(implies(G in E, {y for y in b if T(x, y)} & G in E) for G in psetsb) = L.measure_measurable_in(tl)
        m1: {y for y in b if R(x, y)} & B in E = by(al, hB)
        m2: {y for y in b if T(x, y)} & B in E = by(bl, hB)
        sx = sub(x)
        for y in b:
            i1: (y in {y for y in b if R(x, y)} & B) == ((y in {y for y in b if R(x, y)}) & (y in B)) = L.member_inter_iff
            i2: (y in {y for y in b if T(x, y)} & B) == ((y in {y for y in b if T(x, y)}) & (y in B)) = L.member_inter_iff
            i3: (y in {y for y in b if R(x, y)}) == R(x, y) = L.member_collect
            i4: (y in {y for y in b if T(x, y)}) == T(x, y) = L.member_collect
            i5: implies(R(x, y), T(x, y)) = sx(y)
            i6: implies(y in {y for y in b if R(x, y)} & B, y in {y for y in b if T(x, y)} & B) = by(auto, i1, i2, i3, i4, i5)
        l1: k({y for y in b if R(x, y)} & B) <= k({y for y in b if T(x, y)} & B) = L.measure_mono(g, m1, m2, i6)
        if x in A:
            u: x in A
            e1: (k({y for y in b if R(x, y)} & B) if x in A else 0) == k({y for y in b if R(x, y)} & B) = L.if_P1(u)
            e2: (k({y for y in b if T(x, y)} & B) if x in A else 0) == k({y for y in b if T(x, y)} & B) = L.if_P1(u)
            le: (k({y for y in b if R(x, y)} & B) if x in A else 0) <= (k({y for y in b if T(x, y)} & B) if x in A else 0) = linarith(e1, e2, l1)
        else:
            u: ~(x in A)
            e1: (k({y for y in b if R(x, y)} & B) if x in A else 0) == 0 = L.if_not_P1(u)
            e2: (k({y for y in b if T(x, y)} & B) if x in A else 0) == 0 = L.if_not_P1(u)
            le: (k({y for y in b if R(x, y)} & B) if x in A else 0) <= (k({y for y in b if T(x, y)} & B) if x in A else 0) = linarith(e1, e2)
    return L.lebesgue_integral_mono(hs, ht, le)


@theorem(theory="product_measures")
def product_below(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], T: Fn[a, b, bool], r: real):
    "A jointly measurable part of a relation with a product measure has one too, at most as large."
    h, g, j, ht, sub = given(is_measure(D, m), is_measure(E, k), joint_event(measurable_sets(D), measurable_sets(E), R),
                             has_product(D, m, E, k, T, r), all(all(implies(R(x, y), T(x, y)) for y in b) for x in a))
    show(any(has_product(D, m, E, k, R, s) and s <= r for s in real))
    jt: joint_event(measurable_sets(D), measurable_sets(E), T) = L.conjD1(L.has_product_def(ht))
    for C in psetsa:
        for F in psetsb:
            for s in real:
                if C in D:
                    cc: C in D
                    if F in E:
                        ff: F in E
                        if has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in C else 0, s):
                            ss: has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in C else 0, s)
                            ex = L.product_inner(h, g, jt, cc, ff)
                            t, hh = choose(ex)
                            tt = L.conjD1(hh)
                            tr: t <= r = L.product_le(ht, cc, ff, tt)
                            w: s <= t = L.product_inner_mono(g, j, jt, ff, sub, ss, tt)
                            fin: s <= r = linarith(w, tr)
    bd: all(implies(C in D, implies(F in E, implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in C else 0, s), s <= r))) for C in psetsa for F in psetsb for s in real) = auto
    return L.product_intro(h, g, j, bd)
