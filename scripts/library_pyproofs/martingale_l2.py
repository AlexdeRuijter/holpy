# ruff: noqa
"""Proofs of ``martingale_l2``: Redig, Martingales in Discrete Time, sections 2.3, 2.4, 2.6 and 5.

Everything is for a probability ``P`` on ``M``.  A supermartingale is written as a
submartingale of ``-X``."""

from __future__ import annotations

from typing import TypeVar
from holpy.kernel.type import TVar, TFun, RealType, NatType, TConst
from holpy.pyproof import *
from holpy.pyproof.library import *
from holpy.pyproof import Domain, register_domain

a = TypeVar('a')
SET = TConst('set', TVar('a'))
register_domain('sets')(lambda _c, _e: Domain(SET))
register_domain('funs')(lambda _c, _e: Domain(TFun(TVar('a'), RealType)))
register_domain('rfuns')(lambda _c, _e: Domain(TFun(RealType, RealType)))
register_domain('coeffs')(lambda _c, _e: Domain(TFun(NatType, RealType)))
register_domain('setseqs')(lambda _c, _e: Domain(TFun(NatType, SET)))
register_domain('processes')(lambda _c, _e: Domain(TFun(NatType, TFun(TVar('a'), RealType))))


# ---------------------------------------------------------------- Theorem 2.1

@theorem(theory='martingale_l2')
def ml2_submart_mean_mono(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], k: nat, n: nat, p: real, q: real):
    "Redig, Theorem 2.1 (1): the mean of a submartingale does not decrease."
    h, le, hp, hq = given(submartingale(M, P, F, X), k <= n, has_expect(M, P, X(k), p), has_expect(M, P, X(n), q))
    show(p <= q)
    d = L.submartingale_def(h)
    f: filtration(M, F) = L.conjD1(d)
    s: sigma_algebra(F(k)) = L.filtration_sigma(f)
    u: Set[a].univ in F(k) = L.conjD1(L.sigma_algebra_def(s))
    for w in a:
        iu: w in Set[a].univ = L.member_univ
        ek: (X(k, w) if w in Set[a].univ else 0) == X(k, w) = L.if_P(iu)
        en: (X(n, w) if w in Set[a].univ else 0) == X(n, w) = L.if_P(iu)
        ek2: X(k, w) == (X(k, w) if w in Set[a].univ else 0) = by(ek)
        en2: X(n, w) == (X(n, w) if w in Set[a].univ else 0) = by(en)
    pp: p == p = L.eq_refl
    qq: q == q = L.eq_refl
    a1: has_expect(M, P, lambda w: X(k, w) if w in Set[a].univ else 0, p) = L.expect_same(hp, ek2, pp)
    a2: has_expect(M, P, lambda w: X(n, w) if w in Set[a].univ else 0, q) = L.expect_same(hq, en2, qq)
    st: all(implies(k <= n, implies(has_expect(M, P, lambda w: X(n, w) if w in Set[a].univ else 0, s), p <= s)) for s in real) = L.submart_later(h, u, a1)
    r: p <= q = by(st, le, a2)
    return r


@theorem(theory='martingale_l2')
def ml2_supermart_mean_mono(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], k: nat, n: nat, p: real, q: real):
    "Redig, Theorem 2.1 (1): the mean of a supermartingale does not increase."
    h, le, hp, hq = given(submartingale(M, P, F, lambda m, w: -(X(m, w))), k <= n, has_expect(M, P, X(k), p), has_expect(M, P, X(n), q))
    show(q <= p)
    for w in a:
        ek: -1 * X(k, w) == -(X(k, w)) = by(ring)
        en: -1 * X(n, w) == -(X(n, w)) = by(ring)
    m1: -1 * p == -p = by(ring)
    m2: -1 * q == -q = by(ring)
    a1: has_expect(M, P, lambda w: -(X(k, w)), -p) = L.expect_same(L.expect_scale(hp, c=-1), ek, m1)
    a2: has_expect(M, P, lambda w: -(X(n, w)), -q) = L.expect_same(L.expect_scale(hq, c=-1), en, m2)
    r: -p <= -q = L.ml2_submart_mean_mono(h, le, a1, a2)
    return linarith(r)


@theorem(theory='martingale_l2')
def ml2_below(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], n: nat):
    "A step of a filtration is a sigma algebra below ``M``."
    f = given(filtration(M, F))
    show(sigma_algebra(F(n)) and all(implies(A in F(n), A in M) for A in sets))
    s: sigma_algebra(F(n)) = L.filtration_sigma(f)
    for A in sets:
        if A in F(n):
            hA: A in F(n)
            am: A in M = L.filtration_sub(f, hA)
        sub: implies(A in F(n), A in M) = auto
    return L.conjI(s, sub)


@theorem(theory='martingale_l2')
def ml2_parts(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real]):
    "What a martingale gives: the probability space, the filtration and integrable variables."
    h = given(martingale(M, P, F, X))
    show(prob_space(M, P) and filtration(M, F) and all(random_var(F(n), X(n)) for n in nat) and all(any(has_expect(M, P, X(n), r) for r in real) for n in nat))
    d = L.martingale_def(h)
    f: filtration(M, F) = L.conjD1(d)
    rv: all(random_var(F(n), X(n)) for n in nat) = L.conjD1(L.conjD2(d))
    ex: all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) = L.conjD1(L.conjD2(L.conjD2(d)))
    x0: any(has_expect(M, P, X(0), r) for r in real) = by(ex)
    r0, h0 = choose(x0)
    sp: prob_space(M, P) = L.expect_space(h0)
    return by(auto, sp, f, rv, ex)


@theorem(theory='martingale_l2')
def ml2_martingale_lincomb(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], Y: Fn[nat, a, real], b: real, c: real):
    "Redig, Theorem 2.1 (2): a linear combination of martingales is a martingale."
    hx, hy = given(martingale(M, P, F, X), martingale(M, P, F, Y))
    show(martingale(M, P, F, lambda n, w: b * X(n, w) + c * Y(n, w)))
    px = L.ml2_parts(hx)
    py = L.ml2_parts(hy)
    f: filtration(M, F) = L.conjD1(L.conjD2(px))
    rx: all(random_var(F(n), X(n)) for n in nat) = L.conjD1(L.conjD2(L.conjD2(px)))
    ry: all(random_var(F(n), Y(n)) for n in nat) = L.conjD1(L.conjD2(L.conjD2(py)))
    ex: all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) = L.conjD2(L.conjD2(L.conjD2(px)))
    ey: all(any(has_expect(M, P, Y(n), r) for r in real) for n in nat) = L.conjD2(L.conjD2(L.conjD2(py)))
    cx = L.cond_martingale_step(hx)
    cy = L.cond_martingale_step(hy)
    for n in nat:
        s: sigma_algebra(F(n)) = L.filtration_sigma(f)
        xn: random_var(F(n), X(n)) = rx
        yn: random_var(F(n), Y(n)) = ry
        a1: random_var(F(n), lambda w: b * X(n, w)) = L.rv_scale(s, xn, c=b)
        a2: random_var(F(n), lambda w: c * Y(n, w)) = L.rv_scale(s, yn, c=c)
        rv: random_var(F(n), lambda w: b * X(n, w) + c * Y(n, w)) = L.rv_add(s, a1, a2)
        x1: any(has_expect(M, P, X(n), r) for r in real) = ex
        y1: any(has_expect(M, P, Y(n), r) for r in real) = ey
        p, hp = choose(x1)
        q, hq = choose(y1)
        e: has_expect(M, P, lambda w: b * X(n, w) + c * Y(n, w), b * p + c * q) = L.expect_add(L.expect_scale(hp, c=b), L.expect_scale(hq, c=c))
        ee: any(has_expect(M, P, lambda w: b * X(n, w) + c * Y(n, w), r) for r in real) = by(e, witness=b * p + c * q)
        kx: has_cond_expect(M, M, P, F(n), X(Suc(n)), X(n)) = cx
        ky: has_cond_expect(M, M, P, F(n), Y(Suc(n)), Y(n)) = cy
        ce: has_cond_expect(M, M, P, F(n), lambda w: b * X(Suc(n), w) + c * Y(Suc(n), w), lambda w: b * X(n, w) + c * Y(n, w)) = L.cond_expect_add(L.cond_expect_scale(kx, c=b), L.cond_expect_scale(ky, c=c))
    cond: filtration(M, F) and all(random_var(F(n), lambda w: b * X(n, w) + c * Y(n, w)) for n in nat) and all(any(has_expect(M, P, lambda w: b * X(n, w) + c * Y(n, w), r) for r in real) for n in nat) and all(has_cond_expect(M, M, P, F(n), lambda w: b * X(Suc(n), w) + c * Y(Suc(n), w), lambda w: b * X(n, w) + c * Y(n, w)) for n in nat) = by(auto, f, rv, ee, ce)
    eq = L.martingale_cond_expect(M, P, F, lambda n, w: b * X(n, w) + c * Y(n, w))
    return by(auto, eq, cond)


@theorem(theory='martingale_l2')
def ml2_submart_parts(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real]):
    "What a submartingale gives: the probability space, the filtration and integrable variables."
    h = given(submartingale(M, P, F, X))
    show(prob_space(M, P) and filtration(M, F) and all(random_var(F(n), X(n)) for n in nat) and all(any(has_expect(M, P, X(n), r) for r in real) for n in nat))
    d = L.submartingale_def(h)
    f: filtration(M, F) = L.conjD1(d)
    rv: all(random_var(F(n), X(n)) for n in nat) = L.conjD1(L.conjD2(d))
    ex: all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) = L.conjD1(L.conjD2(L.conjD2(d)))
    x0: any(has_expect(M, P, X(0), r) for r in real) = by(ex)
    r0, h0 = choose(x0)
    sp: prob_space(M, P) = L.expect_space(h0)
    return by(auto, sp, f, rv, ex)


@theorem(theory='martingale_l2')
def ml2_submart_lincomb(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], Y: Fn[nat, a, real], b: real, c: real):
    "Redig, Theorem 2.1 (3): a nonnegative combination of submartingales is one; for supermartingales apply it to -X and -Y."
    hx, hy, hb, hc = given(submartingale(M, P, F, X), submartingale(M, P, F, Y), 0 <= b, 0 <= c)
    show(submartingale(M, P, F, lambda n, w: b * X(n, w) + c * Y(n, w)))
    px = L.ml2_submart_parts(hx)
    py = L.ml2_submart_parts(hy)
    f: filtration(M, F) = L.conjD1(L.conjD2(px))
    rx: all(random_var(F(n), X(n)) for n in nat) = L.conjD1(L.conjD2(L.conjD2(px)))
    ry: all(random_var(F(n), Y(n)) for n in nat) = L.conjD1(L.conjD2(L.conjD2(py)))
    ex: all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) = L.conjD2(L.conjD2(L.conjD2(px)))
    ey: all(any(has_expect(M, P, Y(n), r) for r in real) for n in nat) = L.conjD2(L.conjD2(L.conjD2(py)))
    for n in nat:
        s: sigma_algebra(F(n)) = L.filtration_sigma(f)
        xn: random_var(F(n), X(n)) = rx
        yn: random_var(F(n), Y(n)) = ry
        a1: random_var(F(n), lambda w: b * X(n, w)) = L.rv_scale(s, xn, c=b)
        a2: random_var(F(n), lambda w: c * Y(n, w)) = L.rv_scale(s, yn, c=c)
        rv: random_var(F(n), lambda w: b * X(n, w) + c * Y(n, w)) = L.rv_add(s, a1, a2)
        x1: any(has_expect(M, P, X(n), r) for r in real) = ex
        y1: any(has_expect(M, P, Y(n), r) for r in real) = ey
        p, hp = choose(x1)
        q, hq = choose(y1)
        e: has_expect(M, P, lambda w: b * X(n, w) + c * Y(n, w), b * p + c * q) = L.expect_add(L.expect_scale(hp, c=b), L.expect_scale(hq, c=c))
        ee: any(has_expect(M, P, lambda w: b * X(n, w) + c * Y(n, w), r) for r in real) = by(e, witness=b * p + c * q)
    for n in nat:
        for A in sets:
            for r in real:
                for t in real:
                    if (A in F(n)) and has_expect(M, P, lambda w: b * X(n, w) + c * Y(n, w) if w in A else 0, r) and has_expect(M, P, lambda w: b * X(Suc(n), w) + c * Y(Suc(n), w) if w in A else 0, t):
                        hh: (A in F(n)) and has_expect(M, P, lambda w: b * X(n, w) + c * Y(n, w) if w in A else 0, r) and has_expect(M, P, lambda w: b * X(Suc(n), w) + c * Y(Suc(n), w) if w in A else 0, t)
                        hA: A in F(n) = L.conjD1(hh)
                        hr: has_expect(M, P, lambda w: b * X(n, w) + c * Y(n, w) if w in A else 0, r) = L.conjD1(L.conjD2(hh))
                        ht: has_expect(M, P, lambda w: b * X(Suc(n), w) + c * Y(Suc(n), w) if w in A else 0, t) = L.conjD2(L.conjD2(hh))
                        am: A in M = L.filtration_sub(f, hA)
                        x1: any(has_expect(M, P, X(n), r1) for r1 in real) = ex
                        y1: any(has_expect(M, P, Y(n), r1) for r1 in real) = ey
                        x2: any(has_expect(M, P, X(Suc(n)), r1) for r1 in real) = ex
                        y2: any(has_expect(M, P, Y(Suc(n)), r1) for r1 in real) = ey
                        p1, hp1 = choose(x1)
                        q1, hq1 = choose(y1)
                        p2, hp2 = choose(x2)
                        q2, hq2 = choose(y2)
                        u1, k1 = choose(L.expect_restrict(hp1, am))
                        v1, l1 = choose(L.expect_restrict(hq1, am))
                        u2, k2 = choose(L.expect_restrict(hp2, am))
                        v2, l2 = choose(L.expect_restrict(hq2, am))
                        dx = L.submartingale_def(hx)
                        stx: all(implies(B in F(m), implies(has_expect(M, P, lambda w: X(m, w) if w in B else 0, r1), implies(has_expect(M, P, lambda w: X(Suc(m), w) if w in B else 0, s1), r1 <= s1))) for m in nat for B in sets for r1 in real for s1 in real) = L.conjD2(L.conjD2(L.conjD2(dx)))
                        dy = L.submartingale_def(hy)
                        sty: all(implies(B in F(m), implies(has_expect(M, P, lambda w: Y(m, w) if w in B else 0, r1), implies(has_expect(M, P, lambda w: Y(Suc(m), w) if w in B else 0, s1), r1 <= s1))) for m in nat for B in sets for r1 in real for s1 in real) = L.conjD2(L.conjD2(L.conjD2(dy)))
                        mx: u1 <= u2 = by(stx, hA, k1, k2)
                        my: v1 <= v2 = by(sty, hA, l1, l2)
                        for w in a:
                            if w in A:
                                i: w in A
                                e1: (X(n, w) if w in A else 0) == X(n, w) = L.if_P(i)
                                e2: (Y(n, w) if w in A else 0) == Y(n, w) = L.if_P(i)
                                e3: (b * X(n, w) + c * Y(n, w) if w in A else 0) == b * X(n, w) + c * Y(n, w) = L.if_P(i)
                                e4: (X(Suc(n), w) if w in A else 0) == X(Suc(n), w) = L.if_P(i)
                                e5: (Y(Suc(n), w) if w in A else 0) == Y(Suc(n), w) = L.if_P(i)
                                e6: (b * X(Suc(n), w) + c * Y(Suc(n), w) if w in A else 0) == b * X(Suc(n), w) + c * Y(Suc(n), w) = L.if_P(i)
                                c1: b * (X(n, w) if w in A else 0) + c * (Y(n, w) if w in A else 0) == (b * X(n, w) + c * Y(n, w) if w in A else 0) = by(e1, e2, e3)
                                c2: b * (X(Suc(n), w) if w in A else 0) + c * (Y(Suc(n), w) if w in A else 0) == (b * X(Suc(n), w) + c * Y(Suc(n), w) if w in A else 0) = by(e4, e5, e6)
                            else:
                                i: ~(w in A)
                                e1: (X(n, w) if w in A else 0) == 0 = L.if_not_P(i)
                                e2: (Y(n, w) if w in A else 0) == 0 = L.if_not_P(i)
                                e3: (b * X(n, w) + c * Y(n, w) if w in A else 0) == 0 = L.if_not_P(i)
                                e4: (X(Suc(n), w) if w in A else 0) == 0 = L.if_not_P(i)
                                e5: (Y(Suc(n), w) if w in A else 0) == 0 = L.if_not_P(i)
                                e6: (b * X(Suc(n), w) + c * Y(Suc(n), w) if w in A else 0) == 0 = L.if_not_P(i)
                                z: b * 0 + c * 0 == 0 = by(ring)
                                c3: b * (X(n, w) if w in A else 0) + c * (Y(n, w) if w in A else 0) == (b * X(n, w) + c * Y(n, w) if w in A else 0) = by(e1, e2, e3, z)
                                c4: b * (X(Suc(n), w) if w in A else 0) + c * (Y(Suc(n), w) if w in A else 0) == (b * X(Suc(n), w) + c * Y(Suc(n), w) if w in A else 0) = by(e4, e5, e6, z)
                            d1: b * (X(n, w) if w in A else 0) + c * (Y(n, w) if w in A else 0) == (b * X(n, w) + c * Y(n, w) if w in A else 0) = by(auto, c1, c3)
                            d2: b * (X(Suc(n), w) if w in A else 0) + c * (Y(Suc(n), w) if w in A else 0) == (b * X(Suc(n), w) + c * Y(Suc(n), w) if w in A else 0) = by(auto, c2, c4)
                        s1: has_expect(M, P, lambda w: b * (X(n, w) if w in A else 0) + c * (Y(n, w) if w in A else 0), b * u1 + c * v1) = L.expect_add(L.expect_scale(k1, c=b), L.expect_scale(l1, c=c))
                        s2: has_expect(M, P, lambda w: b * (X(Suc(n), w) if w in A else 0) + c * (Y(Suc(n), w) if w in A else 0), b * u2 + c * v2) = L.expect_add(L.expect_scale(k2, c=b), L.expect_scale(l2, c=c))
                        same: b * u1 + c * v1 == b * u1 + c * v1 = L.eq_refl
                        same2: b * u2 + c * v2 == b * u2 + c * v2 = L.eq_refl
                        t1: has_expect(M, P, lambda w: b * X(n, w) + c * Y(n, w) if w in A else 0, b * u1 + c * v1) = L.expect_same(s1, d1, same)
                        t2: has_expect(M, P, lambda w: b * X(Suc(n), w) + c * Y(Suc(n), w) if w in A else 0, b * u2 + c * v2) = L.expect_same(s2, d2, same2)
                        q1e: r == b * u1 + c * v1 = L.expect_unique(hr, t1)
                        q2e: t == b * u2 + c * v2 = L.expect_unique(ht, t2)
                        o1: b * u1 <= b * u2 = L.real_le_lmul(hb, mx)
                        o2: c * v1 <= c * v2 = L.real_le_lmul(hc, my)
                        le: r <= t = linarith(q1e, q2e, o1, o2)
                    st: implies(A in F(n), implies(has_expect(M, P, lambda w: b * X(n, w) + c * Y(n, w) if w in A else 0, r), implies(has_expect(M, P, lambda w: b * X(Suc(n), w) + c * Y(Suc(n), w) if w in A else 0, t), r <= t))) = auto
    cond: filtration(M, F) and all(random_var(F(n), lambda w: b * X(n, w) + c * Y(n, w)) for n in nat) and all(any(has_expect(M, P, lambda w: b * X(n, w) + c * Y(n, w), r) for r in real) for n in nat) and all(implies(A in F(n), implies(has_expect(M, P, lambda w: b * X(n, w) + c * Y(n, w) if w in A else 0, r), implies(has_expect(M, P, lambda w: b * X(Suc(n), w) + c * Y(Suc(n), w) if w in A else 0, t), r <= t))) for n in nat for A in sets for r in real for t in real) = by(auto, f, rv, ee, st)
    eq = L.submartingale_def(M, P, F, lambda n, w: b * X(n, w) + c * Y(n, w))
    return by(auto, eq, cond)


@theorem(theory='martingale_l2')
def ml2_submart_step(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], Y: Fn[a, real], n: nat):
    "A submartingale lies below the conditional expectation of its next value."
    h, c = given(submartingale(M, P, F, X), has_cond_expect(M, M, P, F(n), X(Suc(n)), Y))
    show(any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), X(n, w) <= Y(w)) for w in a) for N in sets))
    px = L.ml2_submart_parts(h)
    sp: prob_space(M, P) = L.conjD1(px)
    f: filtration(M, F) = L.conjD1(L.conjD2(px))
    rx: all(random_var(F(m), X(m)) for m in nat) = L.conjD1(L.conjD2(L.conjD2(px)))
    ex: all(any(has_expect(M, P, X(m), r) for r in real) for m in nat) = L.conjD2(L.conjD2(L.conjD2(px)))
    for m in nat:
        b = L.ml2_below(f, n=m)
        x1: any(has_expect(M, P, X(Suc(m)), r) for r in real) = ex
        p0, hp0 = choose(x1)
        e1: any(has_cond_expect(M, M, P, F(m), X(Suc(m)), Z) for Z in funs) = L.cond_expect_exists(hp0, L.conjD1(b), L.conjD2(b))
    sk: any(all(has_cond_expect(M, M, P, F(m), X(Suc(m)), V(m)) for m in nat) for V in processes) = by(L.skolem_thm, e1)
    V, hV = choose(sk)
    for m in nat:
        cv: has_cond_expect(M, M, P, F(m), X(Suc(m)), V(m)) = hV
    eq = L.submartingale_cond_expect(cv)
    all_: filtration(M, F) and all(random_var(F(m), X(m)) for m in nat) and all(any(has_expect(M, P, X(m), r) for r in real) for m in nat) and all(any((N in F(m)) and (P(N) == 0) and all(implies(~(w in N), X(m, w) <= V(m, w)) for w in a) for N in sets) for m in nat) = by(auto, eq, h)
    le: all(any((N in F(m)) and (P(N) == 0) and all(implies(~(w in N), X(m, w) <= V(m, w)) for w in a) for N in sets) for m in nat) = L.conjD2(L.conjD2(L.conjD2(all_)))
    ln: any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), X(n, w) <= V(n, w)) for w in a) for N in sets) = le
    cn: has_cond_expect(M, M, P, F(n), X(Suc(n)), V(n)) = cv
    N1, h1 = choose(ln)
    N2, h2 = choose(L.cond_expect_unique(cn, c))
    b = L.ml2_below(f, n=n)
    s: sigma_algebra(F(n)) = L.conjD1(b)
    sub: all(implies(A in F(n), A in M) for A in sets) = L.conjD2(b)
    N1F: N1 in F(n) = L.conjD1(h1)
    z1: P(N1) == 0 = L.conjD1(L.conjD2(h1))
    o1: all(implies(~(w in N1), X(n, w) <= V(n, w)) for w in a) = L.conjD2(L.conjD2(h1))
    N2F: N2 in F(n) = L.conjD1(h2)
    z2: P(N2) == 0 = L.conjD1(L.conjD2(L.conjD2(h2)))
    o2: all(implies(~(w in N2), V(n, w) == Y(w)) for w in a) = L.conjD2(L.conjD2(L.conjD2(h2)))
    c1: (N1 in F(n)) and (P(N1) == 0) and all(implies(~(w in N1), X(n, w) <= V(n, w)) for w in a) = by(auto, N1F, z1, o1)
    a1: any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), X(n, w) <= V(n, w)) for w in a) for N in sets) = by(c1, witness=N1)
    c2: (N2 in F(n)) and (P(N2) == 0) and all(implies(~(w in N2), V(n, w) == Y(w)) for w in a) = by(auto, N2F, z2, o2)
    a2: any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), V(n, w) == Y(w)) for w in a) for N in sets) = by(c2, witness=N2)
    both: any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), (X(n, w) <= V(n, w)) and (V(n, w) == Y(w))) for w in a) for N in sets) = L.cexp_both(sp, s, sub, a1, a2)
    N, hN = choose(both)
    NF: N in F(n) = L.conjD1(hN)
    zz: P(N) == 0 = L.conjD1(L.conjD2(hN))
    oo: all(implies(~(w in N), (X(n, w) <= V(n, w)) and (V(n, w) == Y(w))) for w in a) = L.conjD2(L.conjD2(hN))
    for w in a:
        if ~(w in N):
            o: ~(w in N)
            t: (X(n, w) <= V(n, w)) and (V(n, w) == Y(w)) = by(oo, o)
            r: X(n, w) <= Y(w) = linarith(L.conjD1(t), L.conjD2(t))
    step: all(implies(~(w in N), X(n, w) <= Y(w)) for w in a) = r
    res: (N in F(n)) and (P(N) == 0) and all(implies(~(w in N), X(n, w) <= Y(w)) for w in a) = by(auto, NF, zz, step)
    return by(res, witness=N)

@theorem(theory='martingale_l2')
def ml2_rv_convex(M: Set[Set[a]], X: Fn[a, real], g: Fn[real, real]):
    "A convex function of a random variable is a random variable."
    s, rx, conv = given(sigma_algebra(M), random_var(M, X),
        all(implies(0 <= u, implies(0 <= v, implies(u + v == 1, g(u * p + v * q) <= u * g(p) + v * g(q)))) for p in real for q in real for u in real for v in real))
    show(random_var(M, lambda w: g(X(w))))
    for t in real:
        cs: any(all(g(t) + m1 * (x - t) <= g(x) for x in real) for m1 in real) = L.convex_support(conv, p=t)
    sk: any(all(all(g(t) + m(t) * (x - t) <= g(x) for x in real) for t in real) for m in rfuns) = by(L.skolem_thm, cs)
    m, hm = choose(sk)

    def T(i: nat, j: nat, k: nat):
        return (real(i) - real(j)) / (real(k) + 1)

    for c in real:
        for k in nat:
            for i in nat:
                for j in nat:
                    t = T(i, j, k)
                    r1: random_var(M, lambda w: m(T(i, j, k)) * X(w)) = L.rv_scale(s, rx, c=m(T(i, j, k)))
                    e0: {w for w in a if m(T(i, j, k)) * X(w) <= c - g(T(i, j, k)) + m(T(i, j, k)) * T(i, j, k)} in M = L.rv_le(r1)
                    for w in a:
                        e: m(T(i, j, k)) * (X(w) - T(i, j, k)) == m(T(i, j, k)) * X(w) - m(T(i, j, k)) * T(i, j, k) = by(ring)
                        iff: (m(T(i, j, k)) * X(w) <= c - g(T(i, j, k)) + m(T(i, j, k)) * T(i, j, k)) == (g(T(i, j, k)) + m(T(i, j, k)) * (X(w) - T(i, j, k)) <= c) = arith(e)
                    ev: {w for w in a if g(T(i, j, k)) + m(T(i, j, k)) * (X(w) - T(i, j, k)) <= c} in M = L.event_same(e0, iff)
                ej: {w for w in a if all(g(T(i, j, k)) + m(T(i, j, k)) * (X(w) - T(i, j, k)) <= c for j in nat)} in M = L.event_all(s, ev)
            ei: {w for w in a if all(all(g(T(i, j, k)) + m(T(i, j, k)) * (X(w) - T(i, j, k)) <= c for j in nat) for i in nat)} in M = L.event_all(s, ej)
        ek: {w for w in a if all(all(all(g(T(i, j, k)) + m(T(i, j, k)) * (X(w) - T(i, j, k)) <= c for j in nat) for i in nat) for k in nat)} in M = L.event_all(s, ei)
        for w in a:
            if g(X(w)) <= c:
                le: g(X(w)) <= c
                for k in nat:
                    for i in nat:
                        for j in nat:
                            l1: g(T(i, j, k)) + m(T(i, j, k)) * (X(w) - T(i, j, k)) <= g(X(w)) = hm
                            l2: g(T(i, j, k)) + m(T(i, j, k)) * (X(w) - T(i, j, k)) <= c = linarith(l1, le)
                fwd_: all(all(all(g(T(i, j, k)) + m(T(i, j, k)) * (X(w) - T(i, j, k)) <= c for j in nat) for i in nat) for k in nat) = l2
            fwd: implies(g(X(w)) <= c, all(all(all(g(T(i, j, k)) + m(T(i, j, k)) * (X(w) - T(i, j, k)) <= c for j in nat) for i in nat) for k in nat)) = auto
            if all(all(all(g(T(i, j, k)) + m(T(i, j, k)) * (X(w) - T(i, j, k)) <= c for j in nat) for i in nat) for k in nat):
                al: all(all(all(g(T(i, j, k)) + m(T(i, j, k)) * (X(w) - T(i, j, k)) <= c for j in nat) for i in nat) for k in nat)
                for k in nat:
                    ij: any(any(abs((real(i) - real(j)) / (real(k) + 1) - X(w)) <= 1 / (real(k) + 1) for j in nat) for i in nat) = L.cexp_dense(y=X(w), k=k)
                    i, hi = choose(ij)
                    j, hj = choose(hi)
                    near: abs(T(i, j, k) - X(w)) <= 1 / (real(k) + 1) = hj
                    for x in real:
                        ln1: g(T(i, j, k)) + m(T(i, j, k)) * (x - T(i, j, k)) <= g(x) = hm
                    lines: all(g(T(i, j, k)) + m(T(i, j, k)) * (x - T(i, j, k)) <= g(x) for x in real) = ln1
                    val: g(T(i, j, k)) + m(T(i, j, k)) * (X(w) - T(i, j, k)) <= c = al
                    both: abs(T(i, j, k) - X(w)) <= 1 / (real(k) + 1) and all(g(T(i, j, k)) + m(T(i, j, k)) * (x - T(i, j, k)) <= g(x) for x in real) and (g(T(i, j, k)) + m(T(i, j, k)) * (X(w) - T(i, j, k)) <= c) = by(auto, near, lines, val)
                    e1: any(abs(T(i, j, k) - X(w)) <= 1 / (real(k) + 1) and all(g(T(i, j, k)) + m1 * (x - T(i, j, k)) <= g(x) for x in real) and (g(T(i, j, k)) + m1 * (X(w) - T(i, j, k)) <= c) for m1 in real) = by(both, witness=m(T(i, j, k)))
                    e2: any(any(abs(p1 - X(w)) <= 1 / (real(k) + 1) and all(g(p1) + m1 * (x - p1) <= g(x) for x in real) and (g(p1) + m1 * (X(w) - p1) <= c) for m1 in real) for p1 in real) = by(e1, witness=T(i, j, k))
                res: g(X(w)) <= c = L.cexp_convex_sup(conv, e2)
            bwd: implies(all(all(all(g(T(i, j, k)) + m(T(i, j, k)) * (X(w) - T(i, j, k)) <= c for j in nat) for i in nat) for k in nat), g(X(w)) <= c) = auto
            eqv: (g(X(w)) <= c) == all(all(all(g(T(i, j, k)) + m(T(i, j, k)) * (X(w) - T(i, j, k)) <= c for j in nat) for i in nat) for k in nat) = by(auto, fwd, bwd)
        for w in a:
            back: all(all(all(g(T(i, j, k)) + m(T(i, j, k)) * (X(w) - T(i, j, k)) <= c for j in nat) for i in nat) for k in nat) == (g(X(w)) <= c) = by(eqv)
        fin: {w for w in a if g(X(w)) <= c} in M = L.event_same(ek, back)
    d = L.random_var_def(M, lambda w: g(X(w)))
    return by(auto, d, fin)


@theorem(theory='martingale_l2')
def ml2_submart_of_below(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real]):
    "A sequence lying below its conditional expectation one step ahead is a submartingale."
    f, sp, rv, ex, up = given(filtration(M, F), prob_space(M, P), all(random_var(F(n), X(n)) for n in nat),
        all(any(has_expect(M, P, X(n), r) for r in real) for n in nat),
        all(any(has_cond_expect(M, M, P, F(n), X(Suc(n)), Y) and any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), X(n, w) <= Y(w)) for w in a) for N in sets) for Y in funs) for n in nat))
    show(submartingale(M, P, F, X))
    sk: any(all(has_cond_expect(M, M, P, F(n), X(Suc(n)), V(n)) and any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), X(n, w) <= V(n, w)) for w in a) for N in sets) for n in nat) for V in processes) = by(L.skolem_thm, up)
    V, hV = choose(sk)
    for n in nat:
        hv: has_cond_expect(M, M, P, F(n), X(Suc(n)), V(n)) and any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), X(n, w) <= V(n, w)) for w in a) for N in sets) = hV
        cv: has_cond_expect(M, M, P, F(n), X(Suc(n)), V(n)) = L.conjD1(hv)
        nv: any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), X(n, w) <= V(n, w)) for w in a) for N in sets) = L.conjD2(hv)
    eq = L.submartingale_cond_expect(cv)
    cond: filtration(M, F) and all(random_var(F(n), X(n)) for n in nat) and all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) and all(any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), X(n, w) <= V(n, w)) for w in a) for N in sets) for n in nat) = by(auto, f, rv, ex, nv)
    return by(auto, eq, cond)


@theorem(theory='martingale_l2')
def ml2_submart_convex(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], g: Fn[real, real]):
    "Redig, Theorem 2.1 (4): a convex nondecreasing function of a submartingale, when integrable, is a submartingale."
    h, conv, inc, gi = given(submartingale(M, P, F, X),
        all(implies(0 <= u, implies(0 <= v, implies(u + v == 1, g(u * p + v * q) <= u * g(p) + v * g(q)))) for p in real for q in real for u in real for v in real),
        all(implies(p <= q, g(p) <= g(q)) for p in real for q in real),
        all(any(has_expect(M, P, lambda w: g(X(n, w)), r) for r in real) for n in nat))
    show(submartingale(M, P, F, lambda n, w: g(X(n, w))))
    px = L.ml2_submart_parts(h)
    sp: prob_space(M, P) = L.conjD1(px)
    f: filtration(M, F) = L.conjD1(L.conjD2(px))
    rx: all(random_var(F(n), X(n)) for n in nat) = L.conjD1(L.conjD2(L.conjD2(px)))
    ex: all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) = L.conjD2(L.conjD2(L.conjD2(px)))
    for n in nat:
        b = L.ml2_below(f, n=n)
        s: sigma_algebra(F(n)) = L.conjD1(b)
        sub: all(implies(A in F(n), A in M) for A in sets) = L.conjD2(b)
        xn: random_var(F(n), X(n)) = rx
        rv: random_var(F(n), lambda w: g(X(n, w))) = L.ml2_rv_convex(s, xn, conv)
        x1: any(has_expect(M, P, X(Suc(n)), r) for r in real) = ex
        p1, hp1 = choose(x1)
        g1: any(has_expect(M, P, lambda w: g(X(Suc(n), w)), r) for r in real) = gi
        q1, hq1 = choose(g1)
        Y, cY = choose(L.cond_expect_exists(hp1, s, sub))
        W, cW = choose(L.cond_expect_exists(hq1, s, sub))
        N1, h1 = choose(L.cexp_jensen(sp, cY, cW, conv))
        N1F: N1 in F(n) = L.conjD1(h1)
        z1: P(N1) == 0 = L.conjD1(L.conjD2(h1))
        o1: all(implies(~(w in N1), g(Y(w)) <= W(w)) for w in a) = L.conjD2(L.conjD2(h1))
        N2, h2 = choose(L.ml2_submart_step(h, cY))
        N2F: N2 in F(n) = L.conjD1(h2)
        z2: P(N2) == 0 = L.conjD1(L.conjD2(h2))
        o2: all(implies(~(w in N2), X(n, w) <= Y(w)) for w in a) = L.conjD2(L.conjD2(h2))
        for w in a:
            if ~(w in N2):
                o: ~(w in N2)
                v2: X(n, w) <= Y(w) = by(o2, o)
                m: g(X(n, w)) <= g(Y(w)) = by(inc, v2)
        i3: all(implies(~(w in N2), g(X(n, w)) <= g(Y(w))) for w in a) = m
        c1: (N1 in F(n)) and (P(N1) == 0) and all(implies(~(w in N1), g(Y(w)) <= W(w)) for w in a) = by(auto, N1F, z1, o1)
        a1: any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), g(Y(w)) <= W(w)) for w in a) for N in sets) = by(c1, witness=N1)
        c2: (N2 in F(n)) and (P(N2) == 0) and all(implies(~(w in N2), g(X(n, w)) <= g(Y(w))) for w in a) = by(auto, N2F, z2, i3)
        a2: any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), g(X(n, w)) <= g(Y(w))) for w in a) for N in sets) = by(c2, witness=N2)
        both: any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), (g(Y(w)) <= W(w)) and (g(X(n, w)) <= g(Y(w)))) for w in a) for N in sets) = L.cexp_both(sp, s, sub, a1, a2)
        N, hN = choose(both)
        NF: N in F(n) = L.conjD1(hN)
        zz: P(N) == 0 = L.conjD1(L.conjD2(hN))
        oo: all(implies(~(w in N), (g(Y(w)) <= W(w)) and (g(X(n, w)) <= g(Y(w)))) for w in a) = L.conjD2(L.conjD2(hN))
        for w in a:
            if ~(w in N):
                o: ~(w in N)
                t: (g(Y(w)) <= W(w)) and (g(X(n, w)) <= g(Y(w))) = by(oo, o)
                le: g(X(n, w)) <= W(w) = linarith(L.conjD1(t), L.conjD2(t))
        step: all(implies(~(w in N), g(X(n, w)) <= W(w)) for w in a) = le
        c3: (N in F(n)) and (P(N) == 0) and all(implies(~(w in N), g(X(n, w)) <= W(w)) for w in a) = by(auto, NF, zz, step)
        a3: any((K in F(n)) and (P(K) == 0) and all(implies(~(w in K), g(X(n, w)) <= W(w)) for w in a) for K in sets) = by(c3, witness=N)
        both2: has_cond_expect(M, M, P, F(n), lambda w: g(X(Suc(n), w)), W) and any((K in F(n)) and (P(K) == 0) and all(implies(~(w in K), g(X(n, w)) <= W(w)) for w in a) for K in sets) = L.conjI(cW, a3)
        up: any(has_cond_expect(M, M, P, F(n), lambda w: g(X(Suc(n), w)), V) and any((K in F(n)) and (P(K) == 0) and all(implies(~(w in K), g(X(n, w)) <= V(w)) for w in a) for K in sets) for V in funs) = by(both2, witness=W)
    return L.ml2_submart_of_below(f, sp, rv, gi, up)


@theorem(theory='martingale_l2')
def ml2_martingale_convex(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], g: Fn[real, real]):
    "Redig, Theorem 2.1 (4): a convex function of a martingale, when integrable, is a submartingale; for concave g take -g."
    h, conv, gi = given(martingale(M, P, F, X),
        all(implies(0 <= u, implies(0 <= v, implies(u + v == 1, g(u * p + v * q) <= u * g(p) + v * g(q)))) for p in real for q in real for u in real for v in real),
        all(any(has_expect(M, P, lambda w: g(X(n, w)), r) for r in real) for n in nat))
    show(submartingale(M, P, F, lambda n, w: g(X(n, w))))
    px = L.ml2_parts(h)
    sp: prob_space(M, P) = L.conjD1(px)
    f: filtration(M, F) = L.conjD1(L.conjD2(px))
    rx: all(random_var(F(n), X(n)) for n in nat) = L.conjD1(L.conjD2(L.conjD2(px)))
    ex: all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) = L.conjD2(L.conjD2(L.conjD2(px)))
    cs = L.cond_martingale_step(h)
    for n in nat:
        b = L.ml2_below(f, n=n)
        s: sigma_algebra(F(n)) = L.conjD1(b)
        sub: all(implies(A in F(n), A in M) for A in sets) = L.conjD2(b)
        xn: random_var(F(n), X(n)) = rx
        rv: random_var(F(n), lambda w: g(X(n, w))) = L.ml2_rv_convex(s, xn, conv)
        g1: any(has_expect(M, P, lambda w: g(X(Suc(n), w)), r) for r in real) = gi
        q1, hq1 = choose(g1)
        ce: has_cond_expect(M, M, P, F(n), X(Suc(n)), X(n)) = cs
        W, cW = choose(L.cond_expect_exists(hq1, s, sub))
        N1, h1 = choose(L.cexp_jensen(sp, ce, cW, conv))
        N1F: N1 in F(n) = L.conjD1(h1)
        z1: P(N1) == 0 = L.conjD1(L.conjD2(h1))
        o1: all(implies(~(w in N1), g(X(n, w)) <= W(w)) for w in a) = L.conjD2(L.conjD2(h1))
        c3: (N1 in F(n)) and (P(N1) == 0) and all(implies(~(w in N1), g(X(n, w)) <= W(w)) for w in a) = by(auto, N1F, z1, o1)
        a3: any((K in F(n)) and (P(K) == 0) and all(implies(~(w in K), g(X(n, w)) <= W(w)) for w in a) for K in sets) = by(c3, witness=N1)
        both2: has_cond_expect(M, M, P, F(n), lambda w: g(X(Suc(n), w)), W) and any((K in F(n)) and (P(K) == 0) and all(implies(~(w in K), g(X(n, w)) <= W(w)) for w in a) for K in sets) = L.conjI(cW, a3)
        up: any(has_cond_expect(M, M, P, F(n), lambda w: g(X(Suc(n), w)), V) and any((K in F(n)) and (P(K) == 0) and all(implies(~(w in K), g(X(n, w)) <= V(w)) for w in a) for K in sets) for V in funs) = by(both2, witness=W)
    return L.ml2_submart_of_below(f, sp, rv, gi, up)


# ---------------------------------------------------------------- Theorem 2.3

@theorem(theory='martingale_l2')
def ml2_increment_orthogonal(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], m: nat, n: nat, p: real, q: real):
    "Redig, Theorem 2.3 (2), equation (34): E((X n - X m) X m) = 0 for m <= n."
    h, le, hn, hm = given(martingale(M, P, F, X), m <= n, has_expect(M, P, lambda w: X(n, w) * X(n, w), p),
        has_expect(M, P, lambda w: X(m, w) * X(m, w), q))
    show(has_expect(M, P, lambda w: (X(n, w) - X(m, w)) * X(m, w), 0))
    px = L.ml2_parts(h)
    sp: prob_space(M, P) = L.conjD1(px)
    rx: all(random_var(F(k), X(k)) for k in nat) = L.conjD1(L.conjD2(L.conjD2(px)))
    xm: random_var(F(m), X(m)) = rx
    ce: has_cond_expect(M, M, P, F(m), X(n), X(m)) = L.martingale_later(h, le)
    t, ht = choose(L.cexp_orthogonal(sp, ce, hn, xm, hm))
    z: has_expect(M, P, lambda w: X(m, w) * (X(n, w) - X(m, w)), 0) = L.conjD2(L.conjD2(ht))
    for w in a:
        e: X(m, w) * (X(n, w) - X(m, w)) == (X(n, w) - X(m, w)) * X(m, w) = by(ring)
    zz: real(0) == 0 = L.eq_refl
    return L.expect_same(z, e, zz)


@theorem(theory='martingale_l2')
def ml2_increment_square(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], m: nat, n: nat, p: real, q: real):
    "Redig, Theorem 2.3 (3), equation (35): E((X n - X m)^2) = E(X n^2) - E(X m^2) for m <= n."
    h, le, hn, hm = given(martingale(M, P, F, X), m <= n, has_expect(M, P, lambda w: X(n, w) * X(n, w), p),
        has_expect(M, P, lambda w: X(m, w) * X(m, w), q))
    show(has_expect(M, P, lambda w: (X(n, w) - X(m, w)) * (X(n, w) - X(m, w)), p - q))
    px = L.ml2_parts(h)
    sp: prob_space(M, P) = L.conjD1(px)
    sg = L.prob_space_sigma(sp)
    rx: all(random_var(F(k), X(k)) for k in nat) = L.conjD1(L.conjD2(L.conjD2(px)))
    xm: random_var(F(m), X(m)) = rx
    ce: has_cond_expect(M, M, P, F(m), X(n), X(m)) = L.martingale_later(h, le)
    z0: has_expect(M, P, lambda w: real(0), 0) = L.expect_const(sp)
    for w in a:
        zr: real(0) == real(0) * real(0) = by(ring)
    z1: real(0) == 0 = L.eq_refl
    z2: has_expect(M, P, lambda w: real(0) * real(0), 0) = L.expect_same(z0, zr, z1)
    f: filtration(M, F) = L.conjD1(L.conjD2(px))
    s: sigma_algebra(F(m)) = L.filtration_sigma(f)
    rz: random_var(F(m), lambda w: real(0)) = L.rv_const(s, c=0)
    u, hu = choose(L.cexp_pythagoras(sp, ce, hn, rz, z2))
    v, hv = choose(hu)
    h1: has_expect(M, P, lambda w: (X(n, w) - X(m, w)) * (X(n, w) - X(m, w)), u) = L.conjD1(hv)
    h2: has_expect(M, P, lambda w: (X(m, w) - 0) * (X(m, w) - 0), v) = L.conjD1(L.conjD2(hv))
    h3: has_expect(M, P, lambda w: (X(n, w) - 0) * (X(n, w) - 0), u + v) = L.conjD2(L.conjD2(hv))
    for w in a:
        e2: (X(m, w) - 0) * (X(m, w) - 0) == X(m, w) * X(m, w) = by(ring)
        e3: (X(n, w) - 0) * (X(n, w) - 0) == X(n, w) * X(n, w) = by(ring)
    vv: v == v = L.eq_refl
    uv: u + v == u + v = L.eq_refl
    k2: has_expect(M, P, lambda w: X(m, w) * X(m, w), v) = L.expect_same(h2, e2, vv)
    k3: has_expect(M, P, lambda w: X(n, w) * X(n, w), u + v) = L.expect_same(h3, e3, uv)
    a1: v == q = L.expect_unique(k2, hm)
    a2: u + v == p = L.expect_unique(k3, hn)
    a3: u == p - q = linarith(a1, a2)
    for w in a:
        r: (X(n, w) - X(m, w)) * (X(n, w) - X(m, w)) == (X(n, w) - X(m, w)) * (X(n, w) - X(m, w)) = L.eq_refl
    return L.expect_same(h1, r, a3)


@theorem(theory='martingale_l2')
def ml2_square_mean_mono(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], m: nat, n: nat, p: real, q: real):
    "Redig, Theorem 2.3 (1): the mean of the square of a martingale does not decrease."
    h, le, hn, hm = given(martingale(M, P, F, X), m <= n, has_expect(M, P, lambda w: X(n, w) * X(n, w), p),
        has_expect(M, P, lambda w: X(m, w) * X(m, w), q))
    show(q <= p)
    d: has_expect(M, P, lambda w: (X(n, w) - X(m, w)) * (X(n, w) - X(m, w)), p - q) = L.ml2_increment_square(h, le, hn, hm)
    for w in a:
        pos: 0 <= (X(n, w) - X(m, w)) * (X(n, w) - X(m, w)) = L.real_le_square
    r: 0 <= p - q = L.expect_nonneg(d, pos)
    return linarith(r)


@theorem(theory='martingale_l2')
def ml2_telescope(e: Fn[nat, real], d: Fn[nat, real], n: nat):
    "A sequence is its first value plus the sum of its increments."
    h = given(all(e(Suc(k)) - e(k) == d(k) for k in nat))
    show(e(n) == e(0) + psum(d, n))
    match n:
        case 0:
            z: psum(d, 0) == 0 = L.psum_def_1
            return linarith(z)
        case Suc(j):
            ih: e(j) == e(0) + psum(d, j) = ml2_telescope(e, d, j)
            sj: psum(d, Suc(j)) == psum(d, j) + d(j) = L.psum_def_2
            sd: e(j + 1) - e(j) == d(j) = h
            k: Suc(j) == j + 1 = linarith
            se: e(Suc(j)) == e(j + 1) = by(k)
            sp1: psum(d, j + 1) == psum(d, j) + d(j) = by(sj, k)
            return linarith(ih, sp1, sd)


@theorem(theory='martingale_l2')
def ml2_square_mean_sum(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], e: Fn[nat, real], d: Fn[nat, real], n: nat):
    "E(X n^2) is E(X 0^2) plus the sum of the mean squares of the increments."
    h, he, hd = given(martingale(M, P, F, X), all(has_expect(M, P, lambda w: X(k, w) * X(k, w), e(k)) for k in nat),
        all(has_expect(M, P, lambda w: (X(Suc(k), w) - X(k, w)) * (X(Suc(k), w) - X(k, w)), d(k)) for k in nat))
    show(e(n) == e(0) + psum(d, n))
    for k in nat:
        kk: k <= Suc(k) = arith
        hn: has_expect(M, P, lambda w: X(Suc(k), w) * X(Suc(k), w), e(Suc(k))) = he
        hm: has_expect(M, P, lambda w: X(k, w) * X(k, w), e(k)) = he
        s1: has_expect(M, P, lambda w: (X(Suc(k), w) - X(k, w)) * (X(Suc(k), w) - X(k, w)), e(Suc(k)) - e(k)) = L.ml2_increment_square(h, kk, hn, hm)
        s2: has_expect(M, P, lambda w: (X(Suc(k), w) - X(k, w)) * (X(Suc(k), w) - X(k, w)), d(k)) = hd
        st: e(Suc(k)) - e(k) == d(k) = L.expect_unique(s1, s2)
    return L.ml2_telescope(e, d, st, n=n)
