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


# ---------------------------------------------------------------- Theorem 5.3

@theorem(theory='martingale_l2')
def ml2_clip(x: real, K: real, c: real):
    "x cut off at -K and K has absolute value at most K and square at most x^2."
    hK, hc = given(0 <= K, c == max(-K, min(x, K)))
    show(-K <= c and c <= K and c * c <= x * x and c * c <= K * K)
    mn: min(x, K) == (x if x <= K else K) = L.real_min_def
    mx: max(-K, min(x, K)) == (min(x, K) if -K <= min(x, K) else -K) = L.real_max_def
    lo: -K <= c = by(auto, hc, mn, mx, hK)
    hi: c <= K = by(auto, hc, mn, mx, hK)
    if x < -K:
        a: x < -K
        e: c == -K = by(auto, hc, mn, mx, a, hK)
        p1: 0 <= -x - K = linarith(a)
        p2: 0 <= -x + K = linarith(a, hK)
        p: 0 <= (-x - K) * (-x + K) = L.real_le_mul(p1, p2)
        r: (-x - K) * (-x + K) == x * x - K * K = by(ring)
        s1: c * c == -K * -K = by(e)
        s2: -K * -K == K * K = by(ring)
        s: c * c == K * K = linarith(s1, s2)
        q1: c * c <= x * x = linarith(p, r, s)
    else:
        a: ~(x < -K)
        if K < x:
            b: K < x
            e: c == K = by(auto, hc, mn, mx, b, hK)
            p3: 0 <= x - K = linarith(b)
            p4: 0 <= x + K = linarith(b, hK)
            p: 0 <= (x - K) * (x + K) = L.real_le_mul(p3, p4)
            r: (x - K) * (x + K) == x * x - K * K = by(ring)
            s: c * c == K * K = by(e)
            q2: c * c <= x * x = linarith(p, r, s)
        else:
            b: ~(K < x)
            e: c == x = by(auto, hc, mn, mx, a, b)
            s: c * c == x * x = by(e)
            q3: c * c <= x * x = linarith(s)
        q4: c * c <= x * x = by(auto, q2, q3)
    sq: c * c <= x * x = by(auto, q1, q4)
    k1: 0 <= K - c = linarith(hi)
    k2: 0 <= K + c = linarith(lo)
    p: 0 <= (K - c) * (K + c) = L.real_le_mul(k1, k2)
    r: (K - c) * (K + c) == K * K - c * c = by(ring)
    sk: c * c <= K * K = linarith(p, r)
    return by(auto, lo, hi, sq, sk)


@theorem(theory='martingale_l2')
def ml2_clip_mono(x: real, K: real, N: real, c: real, d: real):
    "Cutting off at a larger bound does not decrease the square."
    hK, hle, hc, hd = given(0 <= K, K <= N, c == max(-K, min(x, K)), d == max(-N, min(x, N)))
    show(c * c <= d * d)
    mn: min(x, K) == (x if x <= K else K) = L.real_min_def
    mx: max(-K, min(x, K)) == (min(x, K) if -K <= min(x, K) else -K) = L.real_max_def
    mn2: min(x, N) == (x if x <= N else N) = L.real_min_def
    mx2: max(-N, min(x, N)) == (min(x, N) if -N <= min(x, N) else -N) = L.real_max_def
    hN: 0 <= N = linarith(hK, hle)
    if x < -K:
        a: x < -K
        e: c == -K = by(auto, hc, mn, mx, a, hK)
        dn: d <= -K = by(auto, hd, mn2, mx2, a, hK, hle, hN)
        p1: 0 <= -K - d = linarith(dn)
        p2: 0 <= K - d = linarith(dn, hK)
        p: 0 <= (-K - d) * (K - d) = L.real_le_mul(p1, p2)
        r: (-K - d) * (K - d) == d * d - K * K = by(ring)
        s1: c * c == -K * -K = by(e)
        s2: -K * -K == K * K = by(ring)
        s: c * c == K * K = linarith(s1, s2)
        q1: c * c <= d * d = linarith(p, r, s)
    else:
        a: ~(x < -K)
        if K < x:
            b: K < x
            e: c == K = by(auto, hc, mn, mx, b, hK)
            dn: K <= d = by(auto, hd, mn2, mx2, b, hK, hle, hN)
            p3: 0 <= d - K = linarith(dn)
            p4: 0 <= d + K = linarith(dn, hK)
            p: 0 <= (d - K) * (d + K) = L.real_le_mul(p3, p4)
            r: (d - K) * (d + K) == d * d - K * K = by(ring)
            s: c * c == K * K = by(e)
            q2: c * c <= d * d = linarith(p, r, s)
        else:
            b: ~(K < x)
            e: c == x = by(auto, hc, mn, mx, a, b)
            e2: d == x = by(auto, hd, mn2, mx2, a, b, hle, hN)
            s: c * c == d * d = by(e, e2)
            q3: c * c <= d * d = linarith(s)
        q4: c * c <= d * d = by(auto, q2, q3)
    return by(auto, q1, q4)


@theorem(theory='martingale_l2')
def ml2_clip_diff(x: real, y: real, K: real, c: real, d: real):
    "Cutting off does not increase distances."
    hK, hc, hd = given(0 <= K, c == max(-K, min(x, K)), d == max(-K, min(y, K)))
    show(abs(c * c - d * d) <= 2 * K * abs(x - y))
    mn: min(x, K) == (x if x <= K else K) = L.real_min_def
    mx: max(-K, min(x, K)) == (min(x, K) if -K <= min(x, K) else -K) = L.real_max_def
    mn2: min(y, K) == (y if y <= K else K) = L.real_min_def
    mx2: max(-K, min(y, K)) == (min(y, K) if -K <= min(y, K) else -K) = L.real_max_def
    u: c - d <= abs(x - y) = by(auto, hc, hd, mn, mx, mn2, mx2, hK, L.real_abs_def(x=x - y))
    v: d - c <= abs(x - y) = by(auto, hc, hd, mn, mx, mn2, mx2, hK, L.real_abs_def(x=x - y))
    l1: -abs(x - y) <= c - d = linarith(v)
    ad: abs(c - d) <= abs(x - y) = by(L.real_abs_bounds, L.conjI(l1, u))
    cp = L.ml2_clip(hK, hc, x=x, K=K, c=c)
    dp = L.ml2_clip(hK, hd, x=y, K=K, c=d)
    c1: -K <= c = L.conjD1(cp)
    c2: c <= K = L.conjD1(L.conjD2(cp))
    d1: -K <= d = L.conjD1(dp)
    d2: d <= K = L.conjD1(L.conjD2(dp))
    s1: -(2 * K) <= c + d = linarith(c1, d1)
    s2: c + d <= 2 * K = linarith(c2, d2)
    as_: abs(c + d) <= 2 * K = by(L.real_abs_bounds, L.conjI(s1, s2))
    fac: c * c - d * d == (c - d) * (c + d) = by(ring)
    am: abs((c - d) * (c + d)) == abs(c - d) * abs(c + d) = L.real_abs_mul
    z1: 0 <= abs(c - d) = L.real_abs_pos
    z2: 0 <= abs(c + d) = L.real_abs_pos
    p1: abs(c - d) * abs(c + d) <= abs(x - y) * (2 * K) = L.cexp_mul_le(z1, ad, z2, as_)
    r: abs(x - y) * (2 * K) == 2 * K * abs(x - y) = by(ring)
    q: abs(c * c - d * d) == abs((c - d) * (c + d)) = by(fac)
    return linarith(q, am, p1, r)


@theorem(theory='martingale_l2')
def ml2_l1_bound(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], p: real, q: real):
    "The mean of |X| is at most (E(X^2) + 1) / 2."
    h2, h1 = given(has_expect(M, P, lambda w: X(w) * X(w), p), has_expect(M, P, lambda w: abs(X(w)), q))
    show(q <= (1 / 2) * p + 1 / 2)
    sp = L.expect_space(h2)
    c: has_expect(M, P, lambda w: 1 / 2, 1 / 2) = L.expect_const(sp)
    s: has_expect(M, P, lambda w: (1 / 2) * (X(w) * X(w)) + 1 / 2, (1 / 2) * p + 1 / 2) = L.expect_add(L.expect_scale(h2, c=1 / 2), c)
    for w in a:
        y: abs(X(w) * 1) <= (1 / 2) * (X(w) * X(w) + 1 * 1) = L.cexp_young2(x=X(w), z=1)
        e: X(w) * 1 == X(w) = by(ring)
        r: (1 / 2) * (X(w) * X(w) + 1 * 1) == (1 / 2) * (X(w) * X(w)) + 1 / 2 = by(ring)
        le: abs(X(w)) <= (1 / 2) * (X(w) * X(w)) + 1 / 2 = by(y, e, r)
    return L.expect_mono(h1, s, le)


@theorem(theory='martingale_l2')
def ml2_convergence(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], e: Fn[nat, real], C: real):
    "Redig, Theorem 5.3: a martingale bounded in L^2 converges almost surely and in L^2 to a square integrable variable."
    h, he, hc = given(martingale(M, P, F, X), all(has_expect(M, P, lambda w: X(n, w) * X(n, w), e(n)) for n in nat),
        all(e(n) <= C for n in nat))
    show(any(random_var(M, Z) and any(has_expect(M, P, lambda w: Z(w) * Z(w), z) for z in real)
        and P({w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) == 1
        and any(all(has_expect(M, P, lambda w: (Z(w) - X(n, w)) * (Z(w) - X(n, w)), d(n)) for n in nat) and seq_lim(d, 0) for d in coeffs)
        for Z in funs))
    px = L.ml2_parts(h)
    sp: prob_space(M, P) = L.conjD1(px)
    sg = L.prob_space_sigma(sp)
    f: filtration(M, F) = L.conjD1(L.conjD2(px))
    ex: all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) = L.conjD2(L.conjD2(L.conjD2(px)))
    for n in nat:
        xn: any(has_expect(M, P, X(n), r) for r in real) = ex
        r0, h0 = choose(xn)
        rvn: random_var(M, X(n)) = L.expect_rv(h0)
        for s0 in real:
            if has_expect(M, P, lambda w: abs(X(n, w)), s0):
                hq: has_expect(M, P, lambda w: abs(X(n, w)), s0)
                xx: has_expect(M, P, lambda w: X(n, w) * X(n, w), e(n)) = he
                l1: s0 <= (1 / 2) * e(n) + 1 / 2 = L.ml2_l1_bound(xx, hq)
                cn: e(n) <= C = hc
                l2: s0 <= (1 / 2) * C + 1 / 2 = linarith(l1, cn)
            bd: implies(has_expect(M, P, lambda w: abs(X(n, w)), s0), s0 <= (1 / 2) * C + 1 / 2) = auto
    lim = L.submartingale_limit(L.martingale_submartingale(h), bd)
    Z, hZ = choose(lim)
    rz: random_var(M, Z) = L.conjD1(hZ)
    one: P({w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) == 1 = L.conjD2(L.conjD2(L.conjD2(hZ)))
    Gin: {w for w in a if seq_lim(lambda n: X(n, w), Z(w))} in M = L.event_seq_lim(sg, rvn, rz)

    def Z0(w: a):
        return Z(w) if w in {w1 for w1 in a if seq_lim(lambda n: X(n, w1), Z(w1))} else real(0)

    def V(n: nat, w: a):
        return X(n, w) if w in {w1 for w1 in a if seq_lim(lambda k: X(k, w1), Z(w1))} else real(0)

    r0z: random_var(M, lambda w: Z0(w)) = L.rv_restrict(sg, Gin, rz)
    for n in nat:
        rn1: random_var(M, X(n)) = rvn
        rvv: random_var(M, lambda w: V(n, w)) = L.rv_restrict(sg, Gin, rn1)

    for w in a:
        mem: (w in {w1 for w1 in a if seq_lim(lambda n: X(n, w1), Z(w1))}) == seq_lim(lambda n: X(n, w), Z(w)) = L.member_collect
        if seq_lim(lambda n: X(n, w), Z(w)):
            g: seq_lim(lambda n: X(n, w), Z(w))
            inn: w in {w1 for w1 in a if seq_lim(lambda n: X(n, w1), Z(w1))} = by(auto, mem, g)
            iz: Z0(w) == Z(w) = L.if_P(inn)
            for n in nat:
                iv: V(n, w) == X(n, w) = L.if_P(inn)
                ivs: X(n, w) == V(n, w) = by(iv)
            g2: seq_lim(lambda n: V(n, w), Z(w)) = L.seq_lim_same(g, ivs)
            izs: Z(w) == Z0(w) = by(iz)
            vl1: seq_lim(lambda n: V(n, w), Z0(w)) = by(izs, g2)
        else:
            g: ~seq_lim(lambda n: X(n, w), Z(w))
            nin: ~(w in {w1 for w1 in a if seq_lim(lambda n: X(n, w1), Z(w1))}) = by(auto, mem, g)
            iz: Z0(w) == 0 = L.if_not_P(nin)
            for n in nat:
                iv: V(n, w) == 0 = L.if_not_P(nin)
                ivs: 0 == V(n, w) = by(iv)
            c0: seq_lim(lambda n: real(0), 0) = L.seq_lim_const
            c1: seq_lim(lambda n: V(n, w), 0) = L.seq_lim_same(c0, ivs)
            izs: 0 == Z0(w) = by(iz)
            vl1: seq_lim(lambda n: V(n, w), Z0(w)) = by(izs, c1)
        vlim: seq_lim(lambda n: V(n, w), Z0(w)) = vl1

    for n in nat:
        kk: n <= Suc(n) = arith
        hb: has_expect(M, P, lambda w: X(Suc(n), w) * X(Suc(n), w), e(Suc(n))) = he
        ha: has_expect(M, P, lambda w: X(n, w) * X(n, w), e(n)) = he
        mono: e(n) <= e(Suc(n)) = L.ml2_square_mean_mono(h, kk, hb, ha)
        cn: e(n) <= C = hc
    li = L.seq_lim_increasing(mono, cn)
    el, hel = choose(li)
    elim: seq_lim(e, el) = L.conjD1(hel)
    for n in nat:
        below: e(n) <= el = L.cexp_inc_le(mono, elim)

    for m in nat:
        for K0 in nat:
            K = real(K0)
            kp: 0 <= real(K0) = L.real_pos(n=K0)

            def cl(n: nat, w: a):
                return max(-real(K0), min(V(n, w) - V(m, w), real(K0)))

            def cz(w: a):
                return max(-real(K0), min(Z0(w) - V(m, w), real(K0)))

            def U(n: nat, w: a):
                return cl(n, w) * cl(n, w)

            def W(w: a):
                return cz(w) * cz(w)

            rvm: random_var(M, lambda w: V(m, w)) = rvv
            for n in nat:
                rvn2: random_var(M, lambda w: V(n, w)) = rvv
                rd: random_var(M, lambda w: V(n, w) - V(m, w)) = L.rv_sub(sg, rvn2, rvm)
                rc: random_var(M, lambda w: cl(n, w)) = L.rv_max(sg, L.rv_const(sg, c=-real(K0)), L.rv_min(sg, rd, L.rv_const(sg, c=real(K0))))
                ru: random_var(M, lambda w: U(n, w)) = L.rv_square(sg, rc)
                for w in a:
                    ce: cl(n, w) == max(-real(K0), min(V(n, w) - V(m, w), real(K0))) = L.eq_refl
                    cp = L.ml2_clip(kp, ce, x=V(n, w) - V(m, w), K=real(K0), c=cl(n, w))
                    sq: U(n, w) <= (V(n, w) - V(m, w)) * (V(n, w) - V(m, w)) = L.conjD1(L.conjD2(L.conjD2(cp)))
                    sk: U(n, w) <= real(K0) * real(K0) = L.conjD2(L.conjD2(L.conjD2(cp)))
                    pos: 0 <= U(n, w) = L.real_le_square
                    lo: -(real(K0) * real(K0)) <= U(n, w) = linarith(pos, L.real_le_square(x=real(K0)))
                    au: abs(U(n, w)) <= real(K0) * real(K0) = by(L.real_abs_bounds, L.conjI(lo, sk))
                bex: any(has_expect(M, P, lambda w: U(n, w), p1) for p1 in real) = L.expect_bounded(sp, ru, lo, sk)
            sk_: any(all(has_expect(M, P, lambda w: U(n, w), qs(n)) for n in nat) for qs in coeffs) = by(L.skolem_thm, bex)
            qs, hqs = choose(sk_)
            rzm: random_var(M, lambda w: Z0(w) - V(m, w)) = L.rv_sub(sg, r0z, rvm)
            rcz: random_var(M, lambda w: cz(w)) = L.rv_max(sg, L.rv_const(sg, c=-real(K0)), L.rv_min(sg, rzm, L.rv_const(sg, c=real(K0))))
            rw: random_var(M, lambda w: W(w)) = L.rv_square(sg, rcz)
            bnd: has_expect(M, P, lambda w: real(K0) * real(K0), real(K0) * real(K0)) = L.expect_const(sp)
            for w in a:
                cze: cz(w) == max(-real(K0), min(Z0(w) - V(m, w), real(K0))) = L.eq_refl
                vl: seq_lim(lambda n: V(n, w), Z0(w)) = vlim
                ad: seq_lim(lambda n: abs(V(n, w) - Z0(w)), 0) = L.cexp_abs_diff_lim(vl)
                sc: seq_lim(lambda n: (2 * real(K0)) * abs(V(n, w) - Z0(w)), (2 * real(K0)) * 0) = L.seq_lim_scale(ad, c=2 * real(K0))
                z0: (2 * real(K0)) * 0 == 0 = by(ring)
                sc0: seq_lim(lambda n: (2 * real(K0)) * abs(V(n, w) - Z0(w)), 0) = by(z0, sc)
                for n in nat:
                    ce: cl(n, w) == max(-real(K0), min(V(n, w) - V(m, w), real(K0))) = L.eq_refl
                    d0 = L.ml2_clip_diff(kp, ce, cze, x=V(n, w) - V(m, w), y=Z0(w) - V(m, w), K=real(K0), c=cl(n, w), d=cz(w))
                    df: (V(n, w) - V(m, w)) - (Z0(w) - V(m, w)) == V(n, w) - Z0(w) = by(ring)
                    d1: abs(U(n, w) - W(w)) <= (2 * real(K0)) * abs(V(n, w) - Z0(w)) = by(d0, df)
                ul: seq_lim(lambda n: U(n, w), W(w)) = L.cexp_squeeze(d1, sc0)
            dc = L.dominated_convergence(hqs, bnd, au, ul)
            z, hz = choose(dc)
            hw: has_expect(M, P, lambda w: W(w), z) = L.conjD1(hz)
            ql: seq_lim(qs, z) = L.conjD2(hz)

            def q2(n: nat):
                return qs(n) if m <= n else real(0)

            for n in nat:
                if m <= n:
                    mn: m <= n
                    i1: q2(n) == qs(n) = L.if_P(mn)
                    xn: has_expect(M, P, lambda w: X(n, w) * X(n, w), e(n)) = he
                    xm: has_expect(M, P, lambda w: X(m, w) * X(m, w), e(m)) = he
                    ds: has_expect(M, P, lambda w: (X(n, w) - X(m, w)) * (X(n, w) - X(m, w)), e(n) - e(m)) = L.ml2_increment_square(h, mn, xn, xm)
                    for w in a:
                        mem: (w in {w1 for w1 in a if seq_lim(lambda k: X(k, w1), Z(w1))}) == seq_lim(lambda k: X(k, w), Z(w)) = L.member_collect
                        u1: U(n, w) <= (V(n, w) - V(m, w)) * (V(n, w) - V(m, w)) = sq
                        if w in {w1 for w1 in a if seq_lim(lambda k: X(k, w1), Z(w1))}:
                            inn: w in {w1 for w1 in a if seq_lim(lambda k: X(k, w1), Z(w1))}
                            a1: V(n, w) == X(n, w) = L.if_P(inn)
                            a2: V(m, w) == X(m, w) = L.if_P(inn)
                            a3: (V(n, w) - V(m, w)) * (V(n, w) - V(m, w)) == (X(n, w) - X(m, w)) * (X(n, w) - X(m, w)) = by(a1, a2)
                            r1: U(n, w) <= (X(n, w) - X(m, w)) * (X(n, w) - X(m, w)) = linarith(u1, a3)
                        else:
                            nin: ~(w in {w1 for w1 in a if seq_lim(lambda k: X(k, w1), Z(w1))})
                            a1: V(n, w) == 0 = L.if_not_P(nin)
                            a2: V(m, w) == 0 = L.if_not_P(nin)
                            a0: V(n, w) - V(m, w) == 0 = linarith(a1, a2)
                            a5: (V(n, w) - V(m, w)) * (V(n, w) - V(m, w)) == real(0) * real(0) = by(a0)
                            a6: real(0) * real(0) == 0 = by(ring)
                            a3: (V(n, w) - V(m, w)) * (V(n, w) - V(m, w)) == 0 = linarith(a5, a6)
                            a4: 0 <= (X(n, w) - X(m, w)) * (X(n, w) - X(m, w)) = L.real_le_square
                            r2: U(n, w) <= (X(n, w) - X(m, w)) * (X(n, w) - X(m, w)) = linarith(u1, a3, a4)
                        r: U(n, w) <= (X(n, w) - X(m, w)) * (X(n, w) - X(m, w)) = by(auto, r1, r2)
                    qn: has_expect(M, P, lambda w: U(n, w), qs(n)) = hqs
                    o: qs(n) <= e(n) - e(m) = L.expect_mono(qn, ds, r)
                    bl: e(n) <= el = below
                    t1: q2(n) <= el - e(m) = linarith(i1, o, bl)
                else:
                    nm: ~(m <= n)
                    i1: q2(n) == 0 = L.if_not_P(nm)
                    bl: e(m) <= el = below
                    t2: q2(n) <= el - e(m) = linarith(i1, bl)
                top: q2(n) <= el - e(m) = by(auto, t1, t2)
            for n in nat:
                if m <= n:
                    mn: m <= n
                    i1: q2(n) == qs(n) = L.if_P(mn)
                    i2: qs(n) == q2(n) = by(i1)
                i3: implies(m <= n, qs(n) == q2(n)) = auto
            zz: z == z = L.eq_refl
            q2l: seq_lim(q2, z) = L.seq_lim_ofI(ql, i3, zz, N0=m)
            cl0: seq_lim(lambda n: el - e(m), el - e(m)) = L.seq_lim_const
            zb: z <= el - e(m) = L.seq_lim_le(q2l, cl0, top)
            done: has_expect(M, P, lambda w: W(w), z) and (z <= el - e(m)) = L.conjI(hw, zb)
            res: any(has_expect(M, P, lambda w: max(-real(K0), min(Z0(w) - V(m, w), real(K0))) * max(-real(K0), min(Z0(w) - V(m, w), real(K0))), y) and (y <= el - e(m)) for y in real) = by(done, witness=z)
        def C2(K0: nat, w: a):
            return max(-real(K0), min(Z0(w) - V(m, w), real(K0))) * max(-real(K0), min(Z0(w) - V(m, w), real(K0)))

        for K0 in nat:
            ex_: any(has_expect(M, P, lambda w: C2(K0, w), y) and (y <= el - e(m)) for y in real) = res
        sk2: any(all(has_expect(M, P, lambda w: C2(K0, w), zs(K0)) and (zs(K0) <= el - e(m)) for K0 in nat) for zs in coeffs) = by(L.skolem_thm, ex_)
        zs, hzs = choose(sk2)
        for K0 in nat:
            zk: has_expect(M, P, lambda w: C2(K0, w), zs(K0)) and (zs(K0) <= el - e(m)) = hzs
            zk1: has_expect(M, P, lambda w: C2(K0, w), zs(K0)) = L.conjD1(zk)
            zk2: zs(K0) <= el - e(m) = L.conjD2(zk)
        for K0 in nat:
            sk: has_expect(M, P, lambda w: C2(Suc(K0), w), zs(Suc(K0))) = zk1
            sk0: has_expect(M, P, lambda w: C2(K0, w), zs(K0)) = zk1
            for w in a:
                kp: 0 <= real(K0) = L.real_pos(n=K0)
                kl: real(K0) <= real(Suc(K0)) = by(L.real_of_nat_le, linarith)
                c1: max(-real(K0), min(Z0(w) - V(m, w), real(K0))) == max(-real(K0), min(Z0(w) - V(m, w), real(K0))) = L.eq_refl
                c2: max(-real(Suc(K0)), min(Z0(w) - V(m, w), real(Suc(K0)))) == max(-real(Suc(K0)), min(Z0(w) - V(m, w), real(Suc(K0)))) = L.eq_refl
                cm: C2(K0, w) <= C2(Suc(K0), w) = L.ml2_clip_mono(kp, kl, c1, c2, x=Z0(w) - V(m, w), K=real(K0), N=real(Suc(K0)), c=max(-real(K0), min(Z0(w) - V(m, w), real(K0))), d=max(-real(Suc(K0)), min(Z0(w) - V(m, w), real(Suc(K0)))))
            zmono: zs(K0) <= zs(Suc(K0)) = L.expect_mono(sk0, sk, cm)
        for K0 in nat:
            bnd2: zs(K0) <= el - e(m) = zk2
        lz = L.seq_lim_increasing(zmono, bnd2)
        r, hr = choose(lz)
        for w in a:
            K1, hK1 = choose(L.real_arch_simple(x=abs(Z0(w) - V(m, w))))
            for K0 in nat:
                if K1 <= K0:
                    kk: K1 <= K0
                    kl: real(K1) <= real(K0) = by(L.real_of_nat_le, kk)
                    tb: abs(Z0(w) - V(m, w)) <= real(K0) = linarith(hK1, kl)
                    two: -real(K0) <= Z0(w) - V(m, w) and (Z0(w) - V(m, w) <= real(K0)) = by(L.real_abs_bounds, tb)
                    t1: -real(K0) <= Z0(w) - V(m, w) = L.conjD1(two)
                    t2: Z0(w) - V(m, w) <= real(K0) = L.conjD2(two)
                    mn: min(Z0(w) - V(m, w), real(K0)) == (Z0(w) - V(m, w) if Z0(w) - V(m, w) <= real(K0) else real(K0)) = L.real_min_def
                    mx: max(-real(K0), min(Z0(w) - V(m, w), real(K0))) == (min(Z0(w) - V(m, w), real(K0)) if -real(K0) <= min(Z0(w) - V(m, w), real(K0)) else -real(K0)) = L.real_max_def
                    cc: max(-real(K0), min(Z0(w) - V(m, w), real(K0))) == Z0(w) - V(m, w) = by(auto, mn, mx, t1, t2)
                    ev: C2(K0, w) == (Z0(w) - V(m, w)) * (Z0(w) - V(m, w)) = by(cc)
            cl_: seq_lim(lambda K0: C2(K0, w), (Z0(w) - V(m, w)) * (Z0(w) - V(m, w))) = L.seq_lim_eventually(ev)
        er: has_expect(M, P, lambda w: (Z0(w) - V(m, w)) * (Z0(w) - V(m, w)), r) = L.expect_monotone(zk1, cm, cl_, L.conjD1(hr))
        rb: r <= el - e(m) = L.conjD2(hr)
        for w in a:
            rvm2: random_var(M, lambda w1: V(m, w1)) = rvv
            pos: 0 <= (Z0(w) - V(m, w)) * (Z0(w) - V(m, w)) = L.real_le_square
        r0: 0 <= r = L.expect_nonneg(er, pos)
        rxm: random_var(M, X(m)) = rvn
        rd2: random_var(M, lambda w: Z0(w) - X(m, w)) = L.rv_sub(sg, r0z, rxm)
        rs2: random_var(M, lambda w: (Z0(w) - X(m, w)) * (Z0(w) - X(m, w))) = L.rv_square(sg, rd2)
        v1: random_var(M, lambda w: (Z0(w) - V(m, w)) * (Z0(w) - V(m, w))) = L.expect_rv(er)
        evq: {w for w in a if (Z0(w) - V(m, w)) * (Z0(w) - V(m, w)) == (Z0(w) - X(m, w)) * (Z0(w) - X(m, w))} in M = L.rv_eq_event(sp, v1, rs2)
        for w in a:
            mem: (w in {w1 for w1 in a if seq_lim(lambda n: X(n, w1), Z(w1))}) == seq_lim(lambda n: X(n, w), Z(w)) = L.member_collect
            mem2: (w in {w1 for w1 in a if (Z0(w1) - V(m, w1)) * (Z0(w1) - V(m, w1)) == (Z0(w1) - X(m, w1)) * (Z0(w1) - X(m, w1))}) == ((Z0(w) - V(m, w)) * (Z0(w) - V(m, w)) == (Z0(w) - X(m, w)) * (Z0(w) - X(m, w))) = L.member_collect
            if w in {w1 for w1 in a if seq_lim(lambda n: X(n, w1), Z(w1))}:
                inn: w in {w1 for w1 in a if seq_lim(lambda n: X(n, w1), Z(w1))}
                a2: V(m, w) == X(m, w) = L.if_P(inn)
                a3: (Z0(w) - V(m, w)) * (Z0(w) - V(m, w)) == (Z0(w) - X(m, w)) * (Z0(w) - X(m, w)) = by(a2)
                sm: w in {w1 for w1 in a if (Z0(w1) - V(m, w1)) * (Z0(w1) - V(m, w1)) == (Z0(w1) - X(m, w1)) * (Z0(w1) - X(m, w1))} = by(auto, mem2, a3)
            incl: implies(w in {w1 for w1 in a if seq_lim(lambda n: X(n, w1), Z(w1))}, w in {w1 for w1 in a if (Z0(w1) - V(m, w1)) * (Z0(w1) - V(m, w1)) == (Z0(w1) - X(m, w1)) * (Z0(w1) - X(m, w1))}) = auto
        le1: P({w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) <= P({w for w in a if (Z0(w) - V(m, w)) * (Z0(w) - V(m, w)) == (Z0(w) - X(m, w)) * (Z0(w) - X(m, w))}) = L.prob_mono(sp, Gin, evq, incl)
        le2: P({w for w in a if (Z0(w) - V(m, w)) * (Z0(w) - V(m, w)) == (Z0(w) - X(m, w)) * (Z0(w) - X(m, w))}) <= 1 = L.prob_le_1(sp, evq)
        pe: P({w for w in a if (Z0(w) - V(m, w)) * (Z0(w) - V(m, w)) == (Z0(w) - X(m, w)) * (Z0(w) - X(m, w))}) == 1 = linarith(le1, le2, one)
        ex2: has_expect(M, P, lambda w: (Z0(w) - X(m, w)) * (Z0(w) - X(m, w)), r) = L.expect_ae_same(er, rs2, pe)
        done: has_expect(M, P, lambda w: (Z0(w) - X(m, w)) * (Z0(w) - X(m, w)), r) and (0 <= r) and (r <= el - e(m)) = by(auto, ex2, r0, rb)
        dm: any(has_expect(M, P, lambda w: (Z0(w) - X(m, w)) * (Z0(w) - X(m, w)), y) and (0 <= y) and (y <= el - e(m)) for y in real) = by(done, witness=r)

    sk3: any(all(has_expect(M, P, lambda w: (Z0(w) - X(m, w)) * (Z0(w) - X(m, w)), d(m)) and (0 <= d(m)) and (d(m) <= el - e(m)) for m in nat) for d in coeffs) = by(L.skolem_thm, dm)
    d, hd = choose(sk3)
    for m in nat:
        hm: has_expect(M, P, lambda w: (Z0(w) - X(m, w)) * (Z0(w) - X(m, w)), d(m)) and (0 <= d(m)) and (d(m) <= el - e(m)) = hd
        dh: has_expect(M, P, lambda w: (Z0(w) - X(m, w)) * (Z0(w) - X(m, w)), d(m)) = L.conjD1(hm)
        dp: 0 <= d(m) = L.conjD1(L.conjD2(hm))
        du: d(m) <= el - e(m) = L.conjD2(L.conjD2(hm))
        d0: abs(d(m) - 0) <= el + -1 * e(m) = by(auto, L.real_abs_def(x=d(m) - 0), dp, du)
    c1: seq_lim(lambda n: el, el) = L.seq_lim_const
    c2: seq_lim(lambda n: -1 * e(n), -1 * el) = L.seq_lim_scale(elim, c=-1)
    c3: seq_lim(lambda n: el + -1 * e(n), el + -1 * el) = L.seq_lim_add(c1, c2)
    z3: el + -1 * el == 0 = by(ring)
    c4: seq_lim(lambda n: el + -1 * e(n), 0) = by(z3, c3)
    dlim: seq_lim(d, 0) = L.cexp_squeeze(d0, c4)

    # Z0 is square integrable and is a limit
    x0: random_var(M, X(0)) = rvn
    u1: random_var(M, lambda w: Z0(w) - X(0, w)) = L.rv_sub(sg, r0z, x0)
    nx0: random_var(M, lambda w: -1 * X(0, w)) = L.rv_scale(sg, x0, c=-1)
    d00: has_expect(M, P, lambda w: (Z0(w) - X(0, w)) * (Z0(w) - X(0, w)), d(0)) = dh
    xx0: has_expect(M, P, lambda w: X(0, w) * X(0, w), e(0)) = he
    for w in a:
        nn: X(0, w) * X(0, w) == -1 * X(0, w) * (-1 * X(0, w)) = by(ring)
    ee: e(0) == e(0) = L.eq_refl
    xx1: has_expect(M, P, lambda w: -1 * X(0, w) * (-1 * X(0, w)), e(0)) = L.expect_same(xx0, nn, ee)
    zq, hzq = choose(L.cexp_diff_square(u1, nx0, d00, xx1))
    for w in a:
        zz2: (Z0(w) - X(0, w) - -1 * X(0, w)) * (Z0(w) - X(0, w) - -1 * X(0, w)) == Z0(w) * Z0(w) = by(ring)
    qq: zq == zq = L.eq_refl
    sq: has_expect(M, P, lambda w: Z0(w) * Z0(w), zq) = L.expect_same(hzq, zz2, qq)

    lim0: {w for w in a if seq_lim(lambda n: X(n, w), Z0(w))} in M = L.event_seq_lim(sg, rvn, r0z)
    for w in a:
        mem: (w in {w1 for w1 in a if seq_lim(lambda n: X(n, w1), Z(w1))}) == seq_lim(lambda n: X(n, w), Z(w)) = L.member_collect
        mem3: (w in {w1 for w1 in a if seq_lim(lambda n: X(n, w1), Z0(w1))}) == seq_lim(lambda n: X(n, w), Z0(w)) = L.member_collect
        if w in {w1 for w1 in a if seq_lim(lambda n: X(n, w1), Z(w1))}:
            inn: w in {w1 for w1 in a if seq_lim(lambda n: X(n, w1), Z(w1))}
            g: seq_lim(lambda n: X(n, w), Z(w)) = by(auto, mem, inn)
            iz: Z0(w) == Z(w) = L.if_P(inn)
            zi: Z(w) == Z0(w) = by(iz)
            g2: seq_lim(lambda n: X(n, w), Z0(w)) = by(zi, g)
            k: w in {w1 for w1 in a if seq_lim(lambda n: X(n, w1), Z0(w1))} = by(auto, mem3, g2)
        incl2: implies(w in {w1 for w1 in a if seq_lim(lambda n: X(n, w1), Z(w1))}, w in {w1 for w1 in a if seq_lim(lambda n: X(n, w1), Z0(w1))}) = auto
    g1: P({w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) <= P({w for w in a if seq_lim(lambda n: X(n, w), Z0(w))}) = L.prob_mono(sp, Gin, lim0, incl2)
    g2: P({w for w in a if seq_lim(lambda n: X(n, w), Z0(w))}) <= 1 = L.prob_le_1(sp, lim0)
    one0: P({w for w in a if seq_lim(lambda n: X(n, w), Z0(w))}) == 1 = linarith(g1, g2, one)

    sqe: any(has_expect(M, P, lambda w: Z0(w) * Z0(w), z) for z in real) = by(sq, witness=zq)
    for n in nat:
        dn: has_expect(M, P, lambda w: (Z0(w) - X(n, w)) * (Z0(w) - X(n, w)), d(n)) = dh
    both: all(has_expect(M, P, lambda w: (Z0(w) - X(n, w)) * (Z0(w) - X(n, w)), d(n)) for n in nat) and seq_lim(d, 0) = L.conjI(dn, dlim)
    dex: any(all(has_expect(M, P, lambda w: (Z0(w) - X(n, w)) * (Z0(w) - X(n, w)), d1(n)) for n in nat) and seq_lim(d1, 0) for d1 in coeffs) = by(both, witness=d)
    fin: random_var(M, lambda w: Z0(w)) and any(has_expect(M, P, lambda w: Z0(w) * Z0(w), z) for z in real) and (P({w for w in a if seq_lim(lambda n: X(n, w), Z0(w))}) == 1) and any(all(has_expect(M, P, lambda w: (Z0(w) - X(n, w)) * (Z0(w) - X(n, w)), d1(n)) for n in nat) and seq_lim(d1, 0) for d1 in coeffs) = by(auto, r0z, sqe, one0, dex)
    return by(fin, witness=lambda w: Z0(w))
