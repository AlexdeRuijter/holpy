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
register_domain('natfuns')(lambda _c, _e: Domain(TFun(NatType, NatType)))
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


@theorem(theory='martingale_l2')
def ml2_abs_square(x: real):
    show(abs(x) * abs(x) == x * x)
    if 0 <= x:
        a: 0 <= x
        e: abs(x) == x = by(auto, L.real_abs_def(x=x), a)
        r1: abs(x) * abs(x) == x * x = by(e)
    else:
        a: ~(0 <= x)
        e: abs(x) == -x = by(auto, L.real_abs_def(x=x), a)
        s: abs(x) * abs(x) == -x * -x = by(e)
        t: -x * -x == x * x = by(ring)
        r2: abs(x) * abs(x) == x * x = linarith(s, t)
    return by(auto, r1, r2)


@theorem(theory='martingale_l2')
def ml2_set_eq(Q: Fn[a, bool], R: Fn[a, bool]):
    h = given(all(Q(w) == R(w) for w in a))
    show({w for w in a if Q(w)} == {w for w in a if R(w)})
    for w in a:
        f: Q(w) == R(w) = h
        i: (w in {w for w in a if Q(w)}) == (w in {w for w in a if R(w)}) = by(L.member_collect, f, L.member_collect)
    return L.member_ext(i)


@theorem(theory='martingale_l2')
def ml2_rpow_split(x: real, p: real):
    "x^p = x * x^(p-1) for x >= 0 and p > 1."
    hp, hx = given(1 < p, 0 <= x)
    show(power(x, p) == x * power(x, p - 1))
    if x == 0:
        z: x == 0
        n0: ~(p == 0) = arith(hp)
        a1: power(real(0), p) == (1 if p == 0 else 0) = L.rpow_zero
        a2: (1 if p == 0 else 0) == real(0) = L.if_not_P(n0)
        l: power(x, p) == 0 = by(z, a1, a2)
        m: x * power(x, p - 1) == 0 * power(x, p - 1) = by(z)
        m0: 0 * power(x, p - 1) == 0 = L.real_mul_lzero
        r1: power(x, p) == x * power(x, p - 1) = linarith(l, m, m0)
    else:
        nz: ~(x == 0)
        pos: 0 < x = linarith(hx, nz)
        s: power(x, 1 + (p - 1)) == power(x, real(1)) * power(x, p - 1) = L.rpow_add(pos)
        o: power(x, real(1)) == x = L.rpow_1
        e: 1 + (p - 1) == p = by(ring)
        r2: power(x, p) == x * power(x, p - 1) = by(s, o, e)
    return by(auto, r1, r2)


@theorem(theory='martingale_l2')
def ml2_bernoulli_two(x: real, y: real, p: real):
    "The tangent line bound for the power p > 1."
    hp, hx, hy = given(1 < p, 0 <= x, x <= y)
    show((p - 1) * (power(y, p) - power(x, p)) <= p * (y * (power(y, p - 1) - power(x, p - 1))))
    y0: 0 <= y = linarith(hx, hy)
    yp: power(y, p) == y * power(y, p - 1) = L.ml2_rpow_split(hp, y0)
    xp: power(x, p) == x * power(x, p - 1) = L.ml2_rpow_split(hp, hx)
    ay: 0 <= power(y, p) = by(L.rpow_pos_le, y0)
    if x == 0:
        z: x == 0
        n0: ~(p == 0) = arith(hp)
        n2: ~(p - 1 == 0) = arith(hp)
        a1: power(real(0), p) == (1 if p == 0 else 0) = L.rpow_zero
        a2: (1 if p == 0 else 0) == real(0) = L.if_not_P(n0)
        x1: power(x, p) == 0 = by(z, a1, a2)
        b1: power(real(0), p - 1) == (1 if p - 1 == 0 else 0) = L.rpow_zero
        b2: (1 if p - 1 == 0 else 0) == real(0) = L.if_not_P(n2)
        x2: power(x, p - 1) == 0 = by(z, b1, b2)
        e1a: (p - 1) * (power(y, p) - power(x, p)) == (p - 1) * (power(y, p) - 0) = by(x1)
        e1b: (p - 1) * (power(y, p) - 0) == (p - 1) * power(y, p) = by(ring)
        e1: (p - 1) * (power(y, p) - power(x, p)) == (p - 1) * power(y, p) = linarith(e1a, e1b)
        e2a: p * (y * (power(y, p - 1) - power(x, p - 1))) == p * (y * (power(y, p - 1) - 0)) = by(x2)
        e2b: p * (y * (power(y, p - 1) - 0)) == p * (y * power(y, p - 1)) = by(ring)
        e2: p * (y * (power(y, p - 1) - power(x, p - 1))) == p * (y * power(y, p - 1)) = linarith(e2a, e2b)
        e3: p * (y * power(y, p - 1)) == p * power(y, p) = by(yp)
        mr: p * power(y, p) - (p - 1) * power(y, p) == power(y, p) = by(ring)
        m: (p - 1) * power(y, p) <= p * power(y, p) = linarith(mr, ay)
        r1: (p - 1) * (power(y, p) - power(x, p)) <= p * (y * (power(y, p - 1) - power(x, p - 1))) = linarith(e1, e2, e3, m)
    else:
        nz: ~(x == 0)
        pos: 0 < x = linarith(hx, nz)
        z = y / x
        zx: y / x * x == y = L.real_div_rmul(nz)
        ip: 0 < real_inverse(x) = by(L.real_lt_inv, pos)
        ip0: 0 <= real_inverse(x) = linarith(ip)
        dv: y / x == y * real_inverse(x) = L.real_divide_def
        yi: 0 <= y * real_inverse(x) = L.real_le_mul(y0, ip0)
        z0: 0 <= y / x = linarith(dv, yi)
        p1: 1 <= p = linarith(hp)
        bn: 1 + p * (y / x - 1) <= power(y / x, p) = L.rpow_bernoulli(p1, z0)
        xpp: 0 <= power(x, p) = by(L.rpow_pos_le, hx)
        da: 0 <= power(y / x, p) - (1 + p * (y / x - 1)) = linarith(bn)
        dm: 0 <= (power(y / x, p) - (1 + p * (y / x - 1))) * power(x, p) = L.real_le_mul(da, xpp)
        dr: (power(y / x, p) - (1 + p * (y / x - 1))) * power(x, p) == power(y / x, p) * power(x, p) - (1 + p * (y / x - 1)) * power(x, p) = by(ring)
        ym: power(y / x * x, p) == power(y / x, p) * power(x, p) = L.rpow_mul
        ye: power(y / x, p) * power(x, p) == power(y, p) = by(ym, zx)
        l1: (1 + p * (y / x - 1)) * power(x, p) == power(x, p) + p * (y / x * power(x, p) - power(x, p)) = by(ring)
        l2: y / x * power(x, p) == y / x * (x * power(x, p - 1)) = by(xp)
        l3: y / x * (x * power(x, p - 1)) == y / x * x * power(x, p - 1) = by(ring)
        l4: y / x * x * power(x, p - 1) == y * power(x, p - 1) = by(zx)
        l5: y / x * power(x, p) == y * power(x, p - 1) = linarith(l2, l3, l4)
        l6: p * (y / x * power(x, p) - power(x, p)) == p * (y * power(x, p - 1) - power(x, p)) = by(l5)
        l7: p * (y * power(x, p - 1) - power(x, p)) == p * (y * power(x, p - 1)) - p * power(x, p) = by(ring)
        t: power(x, p) + p * (y * power(x, p - 1)) - p * power(x, p) <= power(y, p) = linarith(dm, dr, ye, l1, l6, l7)
        f3: p * (y * (power(y, p - 1) - power(x, p - 1))) == p * (y * power(y, p - 1)) - p * (y * power(x, p - 1)) = by(ring)
        f4: p * (y * power(y, p - 1)) == p * power(y, p) = by(yp)
        f5: (p - 1) * (power(y, p) - power(x, p)) == p * power(y, p) - power(y, p) - p * power(x, p) + power(x, p) = by(ring)
        r2: (p - 1) * (power(y, p) - power(x, p)) <= p * (y * (power(y, p - 1) - power(x, p - 1))) = linarith(t, f3, f4, f5)
    return by(auto, r1, r2)


@theorem(theory='martingale_l2')
def ml2_scale_back(z: real, p: real):
    h = given(~(p - 1 == 0))
    show(p * z == (p - 1) * (p / (p - 1) * z))
    m: p / (p - 1) * (p - 1) == p = L.real_div_rmul(h)
    a1: (p - 1) * (p / (p - 1) * z) == (p / (p - 1) * (p - 1)) * z = by(ring)
    a2: (p / (p - 1) * (p - 1)) * z == p * z = by(m)
    return linarith(a1, a2)


@theorem(theory='martingale_l2')
def ml2_cancel_le(c: real, x: real, y: real):
    hc, h = given(0 < c, c * x <= c * y)
    show(x <= y)
    if ~(x <= y):
        n: ~(x <= y)
        lt: y < x = linarith(n)
        m: c * y < c * x = L.cexp_mul_lt(hc, lt)
        bad: False = linarith(m, h)
    return auto


# ---------------------------------------------------------------- Theorems 5.1 and 5.2

@theorem(theory='martingale_l2')
def ml2_square_submart(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real]):
    "The square of a square integrable martingale is a submartingale."
    h, ex = given(martingale(M, P, F, X), all(any(has_expect(M, P, lambda w: X(n, w) * X(n, w), r) for r in real) for n in nat))
    show(submartingale(M, P, F, lambda n, w: X(n, w) * X(n, w)))
    for p in real:
        for q in real:
            for u in real:
                for v in real:
                    if 0 <= u:
                        a1: 0 <= u
                        if 0 <= v:
                            a2: 0 <= v
                            if u + v == 1:
                                a3: u + v == 1
                                c: (u * p + v * q) * (u * p + v * q) <= u * (p * p) + v * (q * q) = L.cexp_square_convex(a1, a2, a3)
                            i3: implies(u + v == 1, (u * p + v * q) * (u * p + v * q) <= u * (p * p) + v * (q * q)) = auto
                        i2: implies(0 <= v, implies(u + v == 1, (u * p + v * q) * (u * p + v * q) <= u * (p * p) + v * (q * q))) = auto
                    i1: implies(0 <= u, implies(0 <= v, implies(u + v == 1, (u * p + v * q) * (u * p + v * q) <= u * (p * p) + v * (q * q)))) = auto
    return L.ml2_martingale_convex(h, i1, ex, g=lambda t: t * t)


@theorem(theory='martingale_l2')
def ml2_maximal_square(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], c: real, n: nat, r: real):
    "Redig, Theorem 5.1 c: the Doob-Kolmogorov inequality for a square integrable martingale."
    h, ex, hc, hr = given(martingale(M, P, F, X), all(any(has_expect(M, P, lambda w: X(k, w) * X(k, w), s) for s in real) for k in nat),
        0 <= c, has_expect(M, P, lambda w: X(n, w) * X(n, w), r))
    show(c * c * P({w for w in a if any(k <= n and c <= abs(X(k, w)) for k in nat)}) <= r)
    sub = L.ml2_square_submart(h, ex)
    for k in nat:
        for w in a:
            pos: 0 <= X(k, w) * X(k, w) = L.real_le_square
    cc: 0 <= c * c = L.real_le_square
    d: c * c * P({w for w in a if any(k <= n and c * c <= X(k, w) * X(k, w) for k in nat)}) <= r = L.doob_maximal(sub, pos, cc, hr)
    for w in a:
        for k in nat:
            if c <= abs(X(k, w)):
                g: c <= abs(X(k, w))
                p1: c * c <= abs(X(k, w)) * abs(X(k, w)) = L.cexp_mul_le(hc, g, hc, g)
                p2: abs(X(k, w)) * abs(X(k, w)) == X(k, w) * X(k, w) = L.ml2_abs_square
                fw: c * c <= X(k, w) * X(k, w) = linarith(p1, p2)
            i1: implies(c <= abs(X(k, w)), c * c <= X(k, w) * X(k, w)) = auto
            if c * c <= X(k, w) * X(k, w):
                g: c * c <= X(k, w) * X(k, w)
                if ~(c <= abs(X(k, w))):
                    ng: ~(c <= abs(X(k, w)))
                    lt: abs(X(k, w)) < c = linarith(ng)
                    z: 0 <= abs(X(k, w)) = L.real_abs_pos
                    d1: 0 < c - abs(X(k, w)) = linarith(lt)
                    d2: 0 < c + abs(X(k, w)) = linarith(lt, z)
                    m2: 0 < (c - abs(X(k, w))) * (c + abs(X(k, w))) = L.real_lt_mul(d1, d2)
                    r2: (c - abs(X(k, w))) * (c + abs(X(k, w))) == c * c - abs(X(k, w)) * abs(X(k, w)) = by(ring)
                    p2: abs(X(k, w)) * abs(X(k, w)) == X(k, w) * X(k, w) = L.ml2_abs_square
                    bad: False = linarith(g, m2, r2, p2)
                bw: c <= abs(X(k, w)) = auto
            i2: implies(c * c <= X(k, w) * X(k, w), c <= abs(X(k, w))) = auto
        if any(k <= n and c * c <= X(k, w) * X(k, w) for k in nat):
            ea: any(k <= n and c * c <= X(k, w) * X(k, w) for k in nat)
            k, hk = choose(ea)
            kn: k <= n = L.conjD1(hk)
            kk: c * c <= X(k, w) * X(k, w) = L.conjD2(hk)
            kk2: c <= abs(X(k, w)) = by(i2, kk)
            both: k <= n and c <= abs(X(k, w)) = L.conjI(kn, kk2)
            r1: any(k <= n and c <= abs(X(k, w)) for k in nat) = by(both, witness=k)
        j1: implies(any(k <= n and c * c <= X(k, w) * X(k, w) for k in nat), any(k <= n and c <= abs(X(k, w)) for k in nat)) = auto
        if any(k <= n and c <= abs(X(k, w)) for k in nat):
            eb: any(k <= n and c <= abs(X(k, w)) for k in nat)
            k, hk = choose(eb)
            kn: k <= n = L.conjD1(hk)
            kk: c <= abs(X(k, w)) = L.conjD2(hk)
            kk2: c * c <= X(k, w) * X(k, w) = by(i1, kk)
            both: k <= n and c * c <= X(k, w) * X(k, w) = L.conjI(kn, kk2)
            r2: any(k <= n and c * c <= X(k, w) * X(k, w) for k in nat) = by(both, witness=k)
        j2: implies(any(k <= n and c <= abs(X(k, w)) for k in nat), any(k <= n and c * c <= X(k, w) * X(k, w) for k in nat)) = auto
        ex_: any(k <= n and c * c <= X(k, w) * X(k, w) for k in nat) == any(k <= n and c <= abs(X(k, w)) for k in nat) = by(auto, j1, j2)
    same: {w for w in a if any(k <= n and c * c <= X(k, w) * X(k, w) for k in nat)} == {w for w in a if any(k <= n and c <= abs(X(k, w)) for k in nat)} = by(L.ml2_set_eq, ex_)
    return by(same, d)


@theorem(theory='martingale_l2')
def ml2_power_step(x: real, y: real, p: real):
    "y^p - x^p <= p/(p-1) * y * (y^(p-1) - x^(p-1)) for 0 <= x <= y."
    hp, hx, hy = given(1 < p, 0 <= x, x <= y)
    show(power(y, p) - power(x, p) <= p / (p - 1) * (y * (power(y, p - 1) - power(x, p - 1))))
    q = p / (p - 1)
    d: 0 < p - 1 = linarith(hp)
    n1: ~(p - 1 == 0) = arith(d)
    m1: p / (p - 1) * (p - 1) == p = L.real_div_rmul(n1)
    y0: 0 <= y = linarith(hx, hy)
    yp: power(y, p) == y * power(y, p - 1) = L.ml2_rpow_split(hp, y0)
    xp: power(x, p) == x * power(x, p - 1) = L.ml2_rpow_split(hp, hx)
    core: (p - 1) * (power(y, p) - power(x, p)) <= p * (y * (power(y, p - 1) - power(x, p - 1))) = L.ml2_bernoulli_two(hp, hx, hy)
    e: p * (y * (power(y, p - 1) - power(x, p - 1))) == (p - 1) * (p / (p - 1) * (y * (power(y, p - 1) - power(x, p - 1)))) = L.ml2_scale_back(n1, z=y * (power(y, p - 1) - power(x, p - 1)))
    c2: (p - 1) * (power(y, p) - power(x, p)) <= (p - 1) * (p / (p - 1) * (y * (power(y, p - 1) - power(x, p - 1)))) = linarith(core, e)
    return L.ml2_cancel_le(d, c2)


@theorem(theory='martingale_l2')
def ml2_levels(d: real, m: real, N: nat):
    "The level k*d of m on the grid of width d, up to N*d: the steps of any f below it add up to f(k*d) - f(0)."
    hd, hm = given(0 < d, 0 <= m)
    show(any(k <= N and real(k) * d <= m and implies(k < N, m < (real(k) + 1) * d)
        and all(psum(lambda j: f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0, N) == f(real(k) * d) - f(0) for f in rfuns) for k in nat))
    match N:
        case 0:
            n00: nat(0) == 0 = auto
            z: real(nat(0)) == 0 = L.cexp_of_nat_0(n00)
            k0: real(nat(0)) * d == 0 * d = by(z)
            k1: real(nat(0)) * d == 0 = linarith(k0)
            k2: real(nat(0)) * d <= m = linarith(k1, hm)
            le: nat(0) <= 0 = arith
            nl0: ~(nat(0) < 0) = arith
            no: implies(nat(0) < 0, m < (real(nat(0)) + 1) * d) = by(auto, nl0)
            for f in rfuns:
                p0: psum(lambda j: f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0, 0) == 0 = L.psum_def_1
                e: f(real(nat(0)) * d) == f(0) = by(k1)
                al: psum(lambda j: f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0, 0) == f(real(nat(0)) * d) - f(0) = linarith(p0, e)
            body: nat(0) <= 0 and real(nat(0)) * d <= m and implies(nat(0) < 0, m < (real(nat(0)) + 1) * d) and all(psum(lambda j: f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0, 0) == f(real(nat(0)) * d) - f(0) for f in rfuns) = by(auto, le, k2, no, al)
            return by(body, witness=nat(0))
        case Suc(j):
            ih: any(k <= j and real(k) * d <= m and implies(k < j, m < (real(k) + 1) * d) and all(psum(lambda j: f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0, j) == f(real(k) * d) - f(0) for f in rfuns) for k in nat) = ml2_levels(d, m, j)
            k, hk = choose(ih)
            kj: k <= j = L.conjD1(hk)
            km: real(k) * d <= m = L.conjD1(L.conjD2(hk))
            up: implies(k < j, m < (real(k) + 1) * d) = L.conjD1(L.conjD2(L.conjD2(hk)))
            sm: all(psum(lambda j: f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0, j) == f(real(k) * d) - f(0) for f in rfuns) = L.conjD2(L.conjD2(L.conjD2(hk)))
            sj: real(Suc(j)) == real(j) + 1 = L.real_of_nat_suc
            if (real(j) + 1) * d <= m:
                c: (real(j) + 1) * d <= m
                if k < j:
                    lt: k < j
                    u1: m < (real(k) + 1) * d = by(up, lt)
                    n1: Suc(k) <= j = arith(lt)
                    n2: real(Suc(k)) <= real(j) = by(L.real_of_nat_le, n1)
                    n3: real(Suc(k)) == real(k) + 1 = L.real_of_nat_suc
                    n4: real(k) + 1 <= real(j) + 1 = linarith(n2, n3)
                    dp: 0 <= d = linarith(hd)
                    n5: (real(k) + 1) * d <= (real(j) + 1) * d = L.real_le_mul2(n4, dp)
                    bad: False = linarith(u1, n5, c)
                nl: ~(k < j) = auto
                ke: k == j = arith(nl, kj)
                top: real(Suc(j)) * d <= m = by(sj, c)
                le: Suc(j) <= Suc(j) = arith
                nls: ~(Suc(j) < Suc(j)) = arith
                no: implies(Suc(j) < Suc(j), m < (real(Suc(j)) + 1) * d) = by(auto, nls)
                for f in rfuns:
                    st: psum(lambda j: f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0, Suc(j)) == psum(lambda j: f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0, j) + (f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0) = L.psum_def_2
                    it: (f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0) == f((real(j) + 1) * d) - f(real(j) * d) = L.if_P(c)
                    se: psum(lambda j: f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0, j) == f(real(k) * d) - f(0) = sm
                    se2: psum(lambda j: f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0, j) == f(real(j) * d) - f(0) = by(se, ke)
                    ee: f(real(Suc(j)) * d) == f((real(j) + 1) * d) = by(sj)
                    al1: psum(lambda j: f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0, Suc(j)) == f(real(Suc(j)) * d) - f(0) = linarith(st, it, se2, ee)
                b1: Suc(j) <= Suc(j) and real(Suc(j)) * d <= m and implies(Suc(j) < Suc(j), m < (real(Suc(j)) + 1) * d) and all(psum(lambda j: f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0, Suc(j)) == f(real(Suc(j)) * d) - f(0) for f in rfuns) = by(auto, le, top, no, al1)
                res: any(k1 <= Suc(j) and real(k1) * d <= m and implies(k1 < Suc(j), m < (real(k1) + 1) * d) and all(psum(lambda j: f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0, Suc(j)) == f(real(k1) * d) - f(0) for f in rfuns) for k1 in nat) = by(b1, witness=Suc(j))
            else:
                c: ~((real(j) + 1) * d <= m)
                kle: k <= Suc(j) = arith(kj)
                if k < j:
                    lt: k < j
                    u1: m < (real(k) + 1) * d = by(up, lt)
                else:
                    nlt: ~(k < j)
                    ke: k == j = arith(nlt, kj)
                    u0: m < (real(j) + 1) * d = linarith(c)
                    u2: m < (real(k) + 1) * d = by(ke, u0)
                u: m < (real(k) + 1) * d = by(auto, u1, u2)
                no: implies(k < Suc(j), m < (real(k) + 1) * d) = by(auto, u)
                for f in rfuns:
                    st: psum(lambda j: f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0, Suc(j)) == psum(lambda j: f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0, j) + (f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0) = L.psum_def_2
                    it: (f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0) == 0 = L.if_not_P(c)
                    se: psum(lambda j: f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0, j) == f(real(k) * d) - f(0) = sm
                    al2: psum(lambda j: f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0, Suc(j)) == f(real(k) * d) - f(0) = linarith(st, it, se)
                b2: k <= Suc(j) and real(k) * d <= m and implies(k < Suc(j), m < (real(k) + 1) * d) and all(psum(lambda j: f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0, Suc(j)) == f(real(k) * d) - f(0) for f in rfuns) = by(auto, kle, km, no, al2)
                res: any(k1 <= Suc(j) and real(k1) * d <= m and implies(k1 < Suc(j), m < (real(k1) + 1) * d) and all(psum(lambda j: f((real(j) + 1) * d) - f(real(j) * d) if (real(j) + 1) * d <= m else 0, Suc(j)) == f(real(k1) * d) - f(0) for f in rfuns) for k1 in nat) = by(b2, witness=k)
            sk: Suc(j) == j + 1 = linarith
            fin: any(k1 <= j + 1 and real(k1) * d <= m and implies(k1 < j + 1, m < (real(k1) + 1) * d) and all(psum(lambda j1: f((real(j1) + 1) * d) - f(real(j1) * d) if (real(j1) + 1) * d <= m else 0, j + 1) == f(real(k1) * d) - f(0) for f in rfuns) for k1 in nat) = by(sk, res)
            return fin


@theorem(theory='martingale_l2')
def ml2_mul_lt_right(x: real, y: real, c: real):
    l, hc = given(x < y, 0 < c)
    show(x * c < y * c)
    m: c * x < c * y = L.cexp_mul_lt(hc, l)
    a: c * x == x * c = by(ring)
    b: c * y == y * c = by(ring)
    return linarith(m, a, b)


@theorem(theory='martingale_l2')
def ml2_over(x: real, y: real, p: real):
    h, n = given(x == y, ~(p == 0))
    show(x / p == y * (1 / p))
    a1: x / p == x * real_inverse(p) = L.real_divide_def
    a2: 1 / p == 1 * real_inverse(p) = L.real_divide_def
    a3: x * real_inverse(p) == y * real_inverse(p) = by(h)
    a4: y * (1 / p) == y * (1 * real_inverse(p)) = by(a2)
    a5: y * (1 * real_inverse(p)) == y * real_inverse(p) = by(ring)
    return linarith(a1, a3, a4, a5)


@theorem(theory='martingale_l2')
def ml2_conj(u: real, v: real, p: real, q: real):
    h1, h2, h3, h4, hp, hq = given(u * p == 1, v * q == 1, q * (p - 1) == p, 0 < p - 1, 0 < p, 0 < q)
    show(u + v == 1)
    a: (u + v) * (p * q) == u * p * q + v * q * p = by(ring)
    b: u * p * q == 1 * q = by(h1)
    c: v * q * p == 1 * p = by(h2)
    d: q * (p - 1) == p * q - q = by(ring)
    e: (u + v) * (p * q) == 1 * (p * q) = linarith(a, b, c, d, h3)
    pq: 0 < p * q = L.real_lt_mul(hp, hq)
    if ~(u + v == 1):
        ne: ~(u + v == 1)
        if u + v < 1:
            l: u + v < 1
            m: (u + v) * (p * q) < 1 * (p * q) = L.ml2_mul_lt_right(l, pq)
            bad1: False = linarith(m, e)
        else:
            l: ~(u + v < 1)
            g: 1 < u + v = linarith(l, ne)
            m2: 1 * (p * q) < (u + v) * (p * q) = L.ml2_mul_lt_right(g, pq)
            bad2: False = linarith(m2, e)
        bad: False = by(auto, bad1, bad2)
    return auto


@theorem(theory='martingale_l2')
def ml2_young_step(x: real, m: real, p: real, q: real, s: real):
    "q x m^(p-1) <= (q x)^p / p + m^p / q for the conjugate exponent q."
    hp, hq, hx, hm = given(1 < p, q == p / (p - 1), 0 <= x, 0 <= m)
    show(q * (x * power(m, p - 1)) <= power(q, p) * power(x, p) * (1 / p) + power(m, p) * (1 / q))
    d: 0 < p - 1 = linarith(hp)
    n1: ~(p - 1 == 0) = arith(d)
    qm: p / (p - 1) * (p - 1) == p = L.real_div_rmul(n1)
    qm1: q * (p - 1) == p = by(hq, qm)
    q1: 1 < q = by(nlinarith, qm1, d, hp)
    q0: 0 < q = linarith(q1)
    p0: 0 < p = linarith(hp)
    np: ~(p == 0) = arith(p0)
    nq: ~(q == 0) = arith(q0)
    ip: real_inverse(p) * p == 1 = by(L.real_mul_linv, np)
    iq: real_inverse(q) * q == 1 = by(L.real_mul_linv, nq)
    conj: real_inverse(p) + real_inverse(q) == 1 = L.ml2_conj(ip, iq, qm1, d, p0, q0)
    u: 0 <= power(m, p - 1) = by(L.rpow_pos_le, hm)
    q00: 0 <= q = linarith(q0)
    qx: 0 <= q * x = L.real_le_mul(q00, hx)
    y: q * x * power(m, p - 1) <= power(q * x, p) / p + power(power(m, p - 1), q) / q = L.young_inequality(qx, u, p0, q0, conj)
    a1: power(q * x, p) == power(q, p) * power(x, p) = L.rpow_mul
    a2: power(power(m, p - 1), q) == power(m, (p - 1) * q) = by(L.rpow_rpow, hm)
    a3: (p - 1) * q == q * (p - 1) = by(ring)
    a4: (p - 1) * q == p = linarith(a3, qm1)
    a5: power(power(m, p - 1), q) == power(m, p) = by(a2, a4)
    b1: power(q * x, p) / p == power(q, p) * power(x, p) * (1 / p) = L.ml2_over(a1, np)
    b2: power(power(m, p - 1), q) / q == power(m, p) * (1 / q) = L.ml2_over(a5, nq)
    r: q * (x * power(m, p - 1)) == q * x * power(m, p - 1) = by(ring)
    return linarith(y, b1, b2, r)


@theorem(theory='martingale_l2')
def ml2_recip_le(x: real, y: real):
    hx, hxy = given(0 < x, x <= y)
    show(1 / y <= 1 / x)
    hy: 0 < y = linarith(hx, hxy)
    nx: ~(x == 0) = arith(hx)
    ny: ~(y == 0) = arith(hy)
    ix: real_inverse(x) * x == 1 = by(L.real_mul_linv, nx)
    iy: real_inverse(y) * y == 1 = by(L.real_mul_linv, ny)
    px: 0 < real_inverse(x) = by(L.real_lt_inv, hx)
    py: 0 < real_inverse(y) = by(L.real_lt_inv, hy)
    px0: 0 <= real_inverse(x) = linarith(px)
    py0: 0 <= real_inverse(y) = linarith(py)
    d0: 0 <= y - x = linarith(hxy)
    m: 0 <= (real_inverse(x) * real_inverse(y)) * (y - x) = L.real_le_mul(L.real_le_mul(px0, py0), d0)
    r: (real_inverse(x) * real_inverse(y)) * (y - x) == real_inverse(x) * (real_inverse(y) * y) - real_inverse(y) * (real_inverse(x) * x) = by(ring)
    r2: real_inverse(x) * (real_inverse(y) * y) == real_inverse(x) * 1 = by(iy)
    r3: real_inverse(y) * (real_inverse(x) * x) == real_inverse(y) * 1 = by(ix)
    d1: 1 / x == 1 * real_inverse(x) = L.real_divide_def
    d2: 1 / y == 1 * real_inverse(y) = L.real_divide_def
    return linarith(m, r, r2, r3, d1, d2)


@theorem(theory='martingale_l2')
def ml2_inv_lim(c: real):
    "c / (N + 1) goes to 0."
    show(seq_lim(lambda N: c * (1 / (real(N) + 1)), 0))
    for n in nat:
        p0: 0 < 1 / (real(n) + 1) and (1 / (real(n) + 1) <= 1) = L.cexp_inv(k=n)
        pos: 0 <= 1 / (real(n) + 1) = linarith(L.conjD1(p0))
        kk: n <= Suc(n) = arith
        r1: real(n) <= real(Suc(n)) = by(L.real_of_nat_le, kk)
        sn: real(Suc(n)) == real(n) + 1 = L.real_of_nat_suc
        a0: 0 <= real(n) = L.real_pos(n=n)
        x0: 0 < real(n) + 1 = linarith(a0)
        x1: real(n) + 1 <= real(Suc(n)) + 1 = linarith(r1)
        d: 1 / (real(Suc(n)) + 1) <= 1 / (real(n) + 1) = L.ml2_recip_le(x0, x1)
    for k in nat:
        if all(1 / (real(k) + 1) < 1 / (real(n) + 1) for n in nat):
            h: all(1 / (real(k) + 1) < 1 / (real(n) + 1) for n in nat)
            b: 1 / (real(k) + 1) < 1 / (real(k) + 1) = h
            bad: False = linarith(b)
        nk: ~(all(1 / (real(k) + 1) < 1 / (real(n) + 1) for n in nat)) = auto
    z: seq_lim(lambda N: 1 / (real(N) + 1), 0) = L.cexp_down_zero(d, pos, nk)
    s: seq_lim(lambda N: c * (1 / (real(N) + 1)), c * 0) = L.seq_lim_scale(z, c=c)
    z0: c * 0 == 0 = by(ring)
    return by(z0, s)


@theorem(theory='martingale_l2')
def ml2_tangent(x: real, m: real, p: real):
    "m^p - x^p <= p m^(p-1) (m - x) for 0 <= x <= m."
    hp, hx, hm = given(1 < p, 0 <= x, x <= m)
    show(power(m, p) - power(x, p) <= p * power(m, p - 1) * (m - x))
    m0: 0 <= m = linarith(hx, hm)
    mp: power(m, p) == m * power(m, p - 1) = L.ml2_rpow_split(hp, m0)
    if m == 0:
        z: m == 0
        xz: x == 0 = linarith(z, hx, hm)
        a: power(x, p) == power(m, p) = by(xz, z)
        mx0: m - x == 0 = linarith(z, xz)
        b: p * power(m, p - 1) * (m - x) == p * power(m, p - 1) * 0 = by(mx0)
        c: p * power(m, p - 1) * 0 == 0 = by(ring)
        r1: power(m, p) - power(x, p) <= p * power(m, p - 1) * (m - x) = linarith(a, b, c)
    else:
        nz: ~(m == 0)
        pos: 0 < m = linarith(m0, nz)
        t: x / m * m == x = L.real_div_rmul(nz)
        ip: 0 < real_inverse(m) = by(L.real_lt_inv, pos)
        ip0: 0 <= real_inverse(m) = linarith(ip)
        dv: x / m == x * real_inverse(m) = L.real_divide_def
        xi: 0 <= x * real_inverse(m) = L.real_le_mul(hx, ip0)
        z0: 0 <= x / m = linarith(dv, xi)
        p1: 1 <= p = linarith(hp)
        bn: 1 + p * (x / m - 1) <= power(x / m, p) = L.rpow_bernoulli(p1, z0)
        mpp: 0 <= power(m, p) = by(L.rpow_pos_le, m0)
        da: 0 <= power(x / m, p) - (1 + p * (x / m - 1)) = linarith(bn)
        dm: 0 <= (power(x / m, p) - (1 + p * (x / m - 1))) * power(m, p) = L.real_le_mul(da, mpp)
        dr: (power(x / m, p) - (1 + p * (x / m - 1))) * power(m, p) == power(x / m, p) * power(m, p) - (1 + p * (x / m - 1)) * power(m, p) = by(ring)
        xm: power(x / m * m, p) == power(x / m, p) * power(m, p) = L.rpow_mul
        xe: power(x / m, p) * power(m, p) == power(x, p) = by(xm, t)
        l1: (1 + p * (x / m - 1)) * power(m, p) == power(m, p) + p * (x / m * power(m, p) - power(m, p)) = by(ring)
        l2: x / m * power(m, p) == x / m * (m * power(m, p - 1)) = by(mp)
        l3: x / m * (m * power(m, p - 1)) == x / m * m * power(m, p - 1) = by(ring)
        l4: x / m * m * power(m, p - 1) == x * power(m, p - 1) = by(t)
        l5: x / m * power(m, p) == x * power(m, p - 1) = linarith(l2, l3, l4)
        l6: p * (x / m * power(m, p) - power(m, p)) == p * (x * power(m, p - 1) - power(m, p)) = by(l5)
        l7: p * (x * power(m, p - 1) - power(m, p)) == p * (x * power(m, p - 1)) - p * power(m, p) = by(ring)
        l8: p * power(m, p) == p * (m * power(m, p - 1)) = by(mp)
        l9: p * power(m, p - 1) * (m - x) == p * (m * power(m, p - 1)) - p * (x * power(m, p - 1)) = by(ring)
        r2: power(m, p) - power(x, p) <= p * power(m, p - 1) * (m - x) = linarith(dm, dr, xe, l1, l6, l7, l8, l9)
    return by(auto, r1, r2)


@theorem(theory='martingale_l2')
def ml2_event_given(M: Set[Set[a]], Q: Fn[a, bool], c: bool):
    s, q, hc = given(sigma_algebra(M), {w for w in a if Q(w)} in M, c)
    show({w for w in a if implies(c, Q(w))} in M)
    for w in a:
        e: Q(w) == implies(c, Q(w)) = by(auto, hc)
    return L.event_same(q, e)


@theorem(theory='martingale_l2')
def ml2_event_true(M: Set[Set[a]]):
    s = given(sigma_algebra(M))
    show({w for w in a if True} in M)
    uv: Set[a].univ in M = L.conjD1(L.sigma_algebra_def(s))
    for w in a:
        m1: (w in {w for w in a if True}) == True = L.member_collect
        m2: w in Set[a].univ = L.member_univ
        e: (w in Set[a].univ) == (w in {w for w in a if True}) = by(auto, m1, m2)
    q: Set[a].univ == {w for w in a if True} = L.member_ext(e)
    return by(q, uv)


@theorem(theory='martingale_l2')
def ml2_event_vacuous(M: Set[Set[a]], Q: Fn[a, bool], c: bool):
    s, hc = given(sigma_algebra(M), ~c)
    show({w for w in a if implies(c, Q(w))} in M)
    u: {w for w in a if True} in M = L.ml2_event_true(s)
    for w in a:
        e: True == implies(c, Q(w)) = by(auto, hc)
    return L.event_same(u, e)


@theorem(theory='martingale_l2')
def ml2_filt_top(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]]):
    f = given(filtration(M, F))
    show(sigma_algebra(M))
    d = L.filtration_def(M, F)
    both: sigma_algebra(M) and all(sigma_algebra(F(k)) for k in nat) and all(implies(A in F(k), A in M) for k in nat for A in sets) and all(implies(A in F(k), A in F(Suc(k))) for k in nat for A in sets) = by(auto, d, f)
    return L.conjD1(both)


@theorem(theory='martingale_l2')
def ml2_max_rv(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], Y: Fn[a, real], n: nat):
    "A maximum of finitely many variables of a filtration is a variable."
    f, rx, up, at = given(filtration(M, F), all(random_var(F(k), X(k)) for k in nat),
        all(all(implies(k <= n, X(k, w) <= Y(w)) for w in a) for k in nat), all(any(k <= n and Y(w) == X(k, w) for k in nat) for w in a))
    show(random_var(M, Y))
    s: sigma_algebra(M) = L.ml2_filt_top(f)
    for c in real:
        for k in nat:
            xk: random_var(F(k), X(k)) = rx
            e0: {w for w in a if X(k, w) <= c} in F(k) = L.rv_le(xk)
            ev: {w for w in a if X(k, w) <= c} in M = L.filtration_sub(f, e0)
            for w in a:
                iff: (X(k, w) <= c) == (X(k, w) <= c) = L.eq_refl
            if k <= n:
                kn: k <= n
                g: {w for w in a if implies(k <= n, X(k, w) <= c)} in M = L.ml2_event_given(s, ev, kn)
            else:
                kn: ~(k <= n)
                g2: {w for w in a if implies(k <= n, X(k, w) <= c)} in M = L.ml2_event_vacuous(s, kn, Q=lambda w: X(k, w) <= c)
            gg: {w for w in a if implies(k <= n, X(k, w) <= c)} in M = by(auto, g, g2)
        al: {w for w in a if all(implies(k <= n, X(k, w) <= c) for k in nat)} in M = L.event_all(s, gg)
        for w in a:
            if all(implies(k <= n, X(k, w) <= c) for k in nat):
                h: all(implies(k <= n, X(k, w) <= c) for k in nat)
                ex: any(k <= n and Y(w) == X(k, w) for k in nat) = at
                k, hk = choose(ex)
                kn: k <= n = L.conjD1(hk)
                ye: Y(w) == X(k, w) = L.conjD2(hk)
                xc: X(k, w) <= c = by(h, kn)
                r1: Y(w) <= c = linarith(ye, xc)
            i1: implies(all(implies(k <= n, X(k, w) <= c) for k in nat), Y(w) <= c) = auto
            if Y(w) <= c:
                yc: Y(w) <= c
                for k in nat:
                    if k <= n:
                        kn: k <= n
                        u: X(k, w) <= Y(w) = by(up, kn)
                        r2: X(k, w) <= c = linarith(u, yc)
                    j: implies(k <= n, X(k, w) <= c) = auto
                r3: all(implies(k <= n, X(k, w) <= c) for k in nat) = j
            i2: implies(Y(w) <= c, all(implies(k <= n, X(k, w) <= c) for k in nat)) = auto
            eq: all(implies(k <= n, X(k, w) <= c) for k in nat) == (Y(w) <= c) = by(auto, i1, i2)
        fin: {w for w in a if Y(w) <= c} in M = L.event_same(al, eq)
    d = L.random_var_def(M, Y)
    return by(auto, d, fin)



@theorem(theory='martingale_l2')
def ml2_grid_le(x: real, d: real):
    hx, hd = given(0 <= x, 0 <= d)
    show(x * d <= (x + 1) * d)
    e: (x + 1) * d == x * d + d = ring
    return linarith(e, hd)


@theorem(theory='martingale_l2')
def ml2_ind_if(c: real, B: bool, R: bool):
    h = given(B == R)
    show(c * (real(1) if B else real(0)) == (c if R else real(0)))
    if R:
        yes: R
        b: B = by(h, yes)
        e1: (real(1) if B else real(0)) == real(1) = L.if_P(b)
        e2: (c if R else real(0)) == c = L.if_P(yes)
        w1: c * (real(1) if B else real(0)) == c * real(1) = by(e1)
        w2: c * real(1) == c = ring
        v1: c * (real(1) if B else real(0)) == c = linarith(w1, w2)
        g1: c * (real(1) if B else real(0)) == (c if R else real(0)) = linarith(v1, e2)
    else:
        no: ~R
        nb: ~B = by(h, no)
        e3: (real(1) if B else real(0)) == real(0) = L.if_not_P(nb)
        e4: (c if R else real(0)) == 0 = L.if_not_P(no)
        w3: c * (real(1) if B else real(0)) == c * real(0) = by(e3)
        w4: c * real(0) == 0 = ring
        v2: c * (real(1) if B else real(0)) == 0 = linarith(w3, w4)
        g2: c * (real(1) if B else real(0)) == (c if R else real(0)) = linarith(v2, e4)
    return by(auto, g1, g2)


@theorem(theory='martingale_l2')
def ml2_swap(g: real, x: real, B: bool, R: bool):
    h = given(B == R)
    show(g * (x if B else 0) == x * (g if R else 0))
    if R:
        yes: R
        b: B = by(h, yes)
        e1: (x if B else 0) == x = L.if_P(b)
        e2: (g if R else 0) == g = L.if_P(yes)
        v1: g * (x if B else 0) == g * x = by(e1)
        v2: x * (g if R else 0) == x * g = by(e2)
        c1: g * x == x * g = ring
        g1: g * (x if B else 0) == x * (g if R else 0) = linarith(v1, v2, c1)
    else:
        no: ~R
        nb: ~B = by(h, no)
        e3: (x if B else 0) == 0 = L.if_not_P(nb)
        e4: (g if R else 0) == 0 = L.if_not_P(no)
        w3: g * (x if B else 0) == g * real(0) = by(e3)
        w4: g * real(0) == 0 = ring
        v3: g * (x if B else 0) == 0 = linarith(w3, w4)
        w5: x * (g if R else 0) == x * real(0) = by(e4)
        w6: x * real(0) == 0 = ring
        v4: x * (g if R else 0) == 0 = linarith(w5, w6)
        g2: g * (x if B else 0) == x * (g if R else 0) = linarith(v3, v4)
    return by(auto, g1, g2)


@theorem(theory='martingale_l2')
def ml2_reach(X: Fn[nat, a, real], Y: Fn[a, real], n: nat, c: real, w: a):
    up, at = given(all(all(implies(k <= n, X(k, w) <= Y(w)) for w in a) for k in nat), all(any(k <= n and Y(w) == X(k, w) for k in nat) for w in a))
    show((c <= Y(w)) == any(k <= n and c <= X(k, w) for k in nat))
    if c <= Y(w):
        yes: c <= Y(w)
        ex: any(k <= n and Y(w) == X(k, w) for k in nat) = at
        k, hk = choose(ex)
        kn: k <= n = L.conjD1(hk)
        e: Y(w) == X(k, w) = L.conjD2(hk)
        cx: c <= X(k, w) = linarith(yes, e)
        both: k <= n and c <= X(k, w) = by(auto, kn, cx)
        r1: any(k1 <= n and c <= X(k1, w) for k1 in nat) = by(both, witness=k)
        g1: (c <= Y(w)) == any(k1 <= n and c <= X(k1, w) for k1 in nat) = by(auto, yes, r1)
    else:
        no: ~(c <= Y(w))
        if any(k <= n and c <= X(k, w) for k in nat):
            ex2: any(k <= n and c <= X(k, w) for k in nat)
            k, hk = choose(ex2)
            kn: k <= n = L.conjD1(hk)
            cx: c <= X(k, w) = L.conjD2(hk)
            le: X(k, w) <= Y(w) = by(up, kn)
            bad: False = linarith(cx, le, no)
            nx1: ~any(k1 <= n and c <= X(k1, w) for k1 in nat) = by(auto, bad)
        else:
            nx: ~any(k <= n and c <= X(k, w) for k in nat)
            nx1: ~any(k1 <= n and c <= X(k1, w) for k1 in nat) = by(auto, nx)
        nx2: ~any(k1 <= n and c <= X(k1, w) for k1 in nat) = nx1
        g2: (c <= Y(w)) == any(k1 <= n and c <= X(k1, w) for k1 in nat) = by(auto, no, nx2)
    return by(auto, g1, g2)


@theorem(theory='martingale_l2')
def ml2_term(q: real, c: real, g: real, f: real, m: real, e: real):
    hq, hg, hm, hf, he = given(0 <= q, 0 <= g, 0 <= m, f <= q * (c * g), c * m <= e)
    show(f * m <= q * (g * e))
    s1: m * f <= m * (q * (c * g)) = L.real_le_lmul(hm, hf)
    s2: 0 <= q * g = L.real_le_mul(hq, hg)
    s3: (q * g) * (c * m) <= (q * g) * e = L.real_le_lmul(s2, he)
    r1: m * (q * (c * g)) == (q * g) * (c * m) = ring
    r2: (q * g) * e == q * (g * e) = ring
    r3: f * m == m * f = ring
    return linarith(s1, s3, r1, r2, r3)


@theorem(theory='martingale_l2')
def ml2_grid_close(k: nat, N: nat, d: real, m: real, K: real):
    hd, kN, up, NK, mK = given(0 <= d, k <= N, implies(k < N, m < (real(k) + 1) * d), real(N) * d == K, m <= K)
    show(m - real(k) * d <= d)
    if k < N:
        lt: k < N
        u: m < (real(k) + 1) * d = by(up, lt)
        e: (real(k) + 1) * d == real(k) * d + d = ring
        g1: m - real(k) * d <= d = linarith(u, e)
    else:
        nlt: ~(k < N)
        ke: k == N = arith(nlt, kN)
        e2: real(k) * d == K = by(ke, NK)
        g2: m - real(k) * d <= d = linarith(e2, mK, hd)
    return by(auto, g1, g2)


@theorem(theory='martingale_l2')
def ml2_absorb(s: real, c: real, u: real, v: real, p: real):
    hu, hv, hs, hp = given(u * p == 1, u + v == 1, s <= c * u + s * v, 0 < p)
    show(s <= c)
    e1: s * u + s * v == s * (u + v) = ring
    e2: s * (u + v) == s * 1 = by(hv)
    e3: s * 1 == s = ring
    le: s * u <= c * u = linarith(hs, e1, e2, e3)
    p0: 0 <= p = linarith(hp)
    m: p * (s * u) <= p * (c * u) = L.real_le_lmul(p0, le)
    r1: p * (s * u) == s * (u * p) = ring
    r2: s * (u * p) == s * 1 = by(hu)
    r3: p * (c * u) == c * (u * p) = ring
    r4: c * (u * p) == c * 1 = by(hu)
    r5: c * 1 == c = ring
    return linarith(m, r1, r2, r3, r4, r5, e3)


@theorem(theory='martingale_l2')
def ml2_maximal_grid(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], Y: Fn[a, real], n: nat, p: real, r: real, K: real, N0: nat):
    "Theorem 5.2 for the maximum cut off at K and rounded down to the grid of width K/(N0+1)."
    h, pos, hp, up, at, hr, hK = given(submartingale(M, P, F, X), all(all(0 <= X(k, w) for w in a) for k in nat), 1 < p,
        all(all(implies(k <= n, X(k, w) <= Y(w)) for w in a) for k in nat), all(any(k <= n and Y(w) == X(k, w) for k in nat) for w in a),
        has_expect(M, P, lambda w: power(X(n, w), p), r), 0 < K)
    show(any(has_expect(M, P, lambda w: psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)), s) and (s <= power(p / (p - 1), p) * r) and all((0 <= psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0))) and (psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) <= power(min(Y(w), K), p)) and (power(min(Y(w), K), p) - psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) <= p * power(K, p - 1) * (K / (real(N0) + 1))) for w in a) for s in real))
    px = L.ml2_submart_parts(h)
    sp: prob_space(M, P) = L.conjD1(px)
    sg = L.prob_space_sigma(sp)
    f: filtration(M, F) = L.conjD1(L.conjD2(px))
    rx: all(random_var(F(k), X(k)) for k in nat) = L.conjD1(L.conjD2(L.conjD2(px)))
    ex: all(any(has_expect(M, P, X(k), v) for v in real) for k in nat) = L.conjD2(L.conjD2(L.conjD2(px)))
    ry: random_var(M, Y) = L.ml2_max_rv(f, rx, up, at, n=n)
    rK: random_var(M, lambda w: K) = L.rv_const(sg, c=K)
    rm: random_var(M, lambda w: min(Y(w), K)) = L.rv_min(sg, ry, rK)
    for w in a:
        ex_: any(k <= n and Y(w) == X(k, w) for k in nat) = at
        k, hk = choose(ex_)
        xp: 0 <= X(k, w) = pos
        e: Y(w) == X(k, w) = L.conjD2(hk)
        y0: 0 <= Y(w) = linarith(xp, e)
        mn: min(Y(w), K) == (Y(w) if Y(w) <= K else K) = L.real_min_def
        m0: 0 <= min(Y(w), K) = by(auto, mn, y0, hK)
        mK: min(Y(w), K) <= K = by(auto, mn, hK)
    d0: 0 < p - 1 = linarith(hp)
    n1: ~(p - 1 == 0) = arith(d0)
    qm: p / (p - 1) * (p - 1) == p = L.real_div_rmul(n1)
    q1: 1 < p / (p - 1) = by(nlinarith, qm, d0, hp)
    q0: 0 <= p / (p - 1) = linarith(q1)
    p0: 0 < p = linarith(hp)
    np: ~(p == 0) = arith(p0)
    nq: ~(p / (p - 1) == 0) = arith(q1)
    zp: power(real(0), p) == (1 if p == 0 else 0) = L.rpow_zero
    zp2: (1 if p == 0 else 0) == real(0) = L.if_not_P(np)
    zp0: power(real(0), p) == 0 = linarith(zp, zp2)
    zg: power(real(0), p - 1) == (1 if p - 1 == 0 else 0) = L.rpow_zero
    zg2: (1 if p - 1 == 0 else 0) == real(0) = L.if_not_P(n1)
    zg0: power(real(0), p - 1) == 0 = linarith(zg, zg2)
    Xn: any(has_expect(M, P, X(n), v) for v in real) = ex
    v0, hv0 = choose(Xn)

    nn0: 0 <= real(N0) = L.real_pos(n=N0)
    den: 0 < real(N0) + 1 = linarith(nn0)
    nden: ~(real(N0) + 1 == 0) = arith(den)
    NK: K / (real(N0) + 1) * (real(N0) + 1) == K = L.real_div_rmul(nden)
    dpos: 0 < K / (real(N0) + 1) = L.real_lt_div(hK, den)
    NS: real(Suc(N0)) == real(N0) + 1 = L.real_of_nat_suc
    dp0: 0 <= K / (real(N0) + 1) = linarith(dpos)
    ne1: real(Suc(N0)) * (K / (real(N0) + 1)) == (real(N0) + 1) * (K / (real(N0) + 1)) = by(NS)
    ne2: (real(N0) + 1) * (K / (real(N0) + 1)) == K / (real(N0) + 1) * (real(N0) + 1) = ring
    NSK: real(Suc(N0)) * (K / (real(N0) + 1)) == K = linarith(ne1, ne2, NK)

    def Df(j: nat):
        return power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p)

    def Dg(j: nat):
        return power((real(j) + 1) * (K / (real(N0) + 1)), p - 1) - power(real(j) * (K / (real(N0) + 1)), p - 1)

    def T1(j: nat, w: a):
        return Df(j) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else real(0)

    def T2(j: nat, w: a):
        return Dg(j) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else real(0)

    def T3(j: nat, w: a):
        return X(n, w) if w in {w1 for w1 in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w1), K)} else real(0)

    for j in nat:
        Aj: {w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)} in M = L.rv_ge(sg, rm)
        jn: 0 <= real(j) = L.real_pos(n=j)
        b0: 0 <= real(j) * (K / (real(N0) + 1)) = L.real_le_mul(jn, dp0)
        bc: real(j) * (K / (real(N0) + 1)) <= (real(j) + 1) * (K / (real(N0) + 1)) = L.ml2_grid_le(jn, dp0)
        pm: 0 <= p - 1 = linarith(d0)
        ind: has_expect(M, P, lambda w: real(1) if w in {w1 for w1 in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w1), K)} else real(0), P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)})) = L.expect_indicator(sp, Aj)
        i1: has_expect(M, P, lambda w: Df(j) * (real(1) if w in {w1 for w1 in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w1), K)} else real(0)), Df(j) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)})) = L.expect_scale(ind, c=Df(j))
        for w in a:
            mem: (w in {w1 for w1 in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w1), K)}) == ((real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)) = L.member_collect
            e1: Df(j) * (real(1) if w in {w1 for w1 in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w1), K)} else real(0)) == T1(j, w) = L.ml2_ind_if(mem)
        r1: Df(j) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}) == Df(j) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}) = L.eq_refl
        t1: has_expect(M, P, lambda w: T1(j, w), Df(j) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)})) = L.expect_same(i1, e1, r1)
        x3: any(has_expect(M, P, lambda w: T3(j, w), v) for v in real) = L.expect_restrict(hv0, Aj)
    sk: any(all(has_expect(M, P, lambda w: T3(j, w), e(j)) for j in nat) for e in coeffs) = by(L.skolem_thm, x3)
    ev, hev = choose(sk)

    S_: has_expect(M, P, lambda w: psum(lambda j: T1(j, w), Suc(N0)), psum(lambda j: Df(j) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}), Suc(N0))) = L.expect_psum(sp, t1, n=Suc(N0))

    for j in nat:
        e3: has_expect(M, P, lambda w: T3(j, w), ev(j)) = hev
        q3: has_expect(M, P, lambda w: Dg(j) * T3(j, w), Dg(j) * ev(j)) = L.expect_scale(e3, c=Dg(j))
    U_: has_expect(M, P, lambda w: psum(lambda j: Dg(j) * T3(j, w), Suc(N0)), psum(lambda j: Dg(j) * ev(j), Suc(N0))) = L.expect_psum(sp, q3, n=Suc(N0))

    for j in nat:
        Aj: {w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)} in M = L.rv_ge(sg, rm)
        e3: has_expect(M, P, lambda w: T3(j, w), ev(j)) = hev
        jn: 0 <= real(j) = L.real_pos(n=j)
        b0: 0 <= real(j) * (K / (real(N0) + 1)) = L.real_le_mul(jn, dp0)
        bc: real(j) * (K / (real(N0) + 1)) <= (real(j) + 1) * (K / (real(N0) + 1)) = L.ml2_grid_le(jn, dp0)
        j1: 0 < real(j) + 1 = linarith(jn)
        cpos: 0 < (real(j) + 1) * (K / (real(N0) + 1)) = L.real_lt_mul(j1, dpos)
        pm: 0 <= p - 1 = linarith(d0)
        gm: power(real(j) * (K / (real(N0) + 1)), p - 1) <= power((real(j) + 1) * (K / (real(N0) + 1)), p - 1) = L.rpow_le2(b0, bc, pm)
        gpos: 0 <= Dg(j) = linarith(gm)
        st: Df(j) <= p / (p - 1) * ((real(j) + 1) * (K / (real(N0) + 1)) * Dg(j)) = L.ml2_power_step(hp, b0, bc)
        Pn: 0 <= P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}) = L.prob_nonneg(sp, Aj)
        for w in a:
            xp: 0 <= X(n, w) = pos
            if w in {w1 for w1 in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w1), K)}:
                in1: w in {w1 for w1 in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w1), K)}
                t1e: (X(n, w) if w in {w1 for w1 in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w1), K)} else 0) == X(n, w) = L.if_P(in1)
                a1: 0 <= T3(j, w) = linarith(t1e, xp)
            else:
                out1: ~(w in {w1 for w1 in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w1), K)})
                t2e: (X(n, w) if w in {w1 for w1 in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w1), K)} else 0) == 0 = L.if_not_P(out1)
                a2: 0 <= T3(j, w) = linarith(t2e)
            t3n: 0 <= T3(j, w) = by(auto, a1, a2)
        e0: 0 <= ev(j) = L.expect_nonneg(e3, t3n)
        if (real(j) + 1) * (K / (real(N0) + 1)) <= K:
            cK: (real(j) + 1) * (K / (real(N0) + 1)) <= K
            for w in a:
                mn: min(Y(w), K) == (Y(w) if Y(w) <= K else K) = L.real_min_def
                mem: (w in {w1 for w1 in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w1), K)}) == ((real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)) = L.member_collect
                cy: ((real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)) == ((real(j) + 1) * (K / (real(N0) + 1)) <= Y(w)) = by(auto, mn, cK)
                reach: ((real(j) + 1) * (K / (real(N0) + 1)) <= Y(w)) == any(k <= n and (real(j) + 1) * (K / (real(N0) + 1)) <= X(k, w) for k in nat) = L.ml2_reach(up, at, c=(real(j) + 1) * (K / (real(N0) + 1)), w=w)
                iff: ((real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)) == any(k <= n and (real(j) + 1) * (K / (real(N0) + 1)) <= X(k, w) for k in nat) = by(cy, reach)
                m2: (w in {w1 for w1 in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w1), K)}) == any(k <= n and (real(j) + 1) * (K / (real(N0) + 1)) <= X(k, w) for k in nat) = by(mem, iff)
                same: T3(j, w) == (X(n, w) if any(k <= n and (real(j) + 1) * (K / (real(N0) + 1)) <= X(k, w) for k in nat) else 0) = by(m2)
            zz: ev(j) == ev(j) = L.eq_refl
            e4: has_expect(M, P, lambda w: X(n, w) if any(k <= n and (real(j) + 1) * (K / (real(N0) + 1)) <= X(k, w) for k in nat) else 0, ev(j)) = L.expect_same(e3, same, zz)
            kd: (real(j) + 1) * (K / (real(N0) + 1)) * P({w for w in a if any(k <= n and (real(j) + 1) * (K / (real(N0) + 1)) <= X(k, w) for k in nat)}) <= ev(j) = L.kolmogorov_doob(h, e4)
            se: {w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)} == {w for w in a if any(k <= n and (real(j) + 1) * (K / (real(N0) + 1)) <= X(k, w) for k in nat)} = L.ml2_set_eq(iff)
            c1: (real(j) + 1) * (K / (real(N0) + 1)) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}) <= ev(j) = by(se, kd)
        else:
            cK: ~((real(j) + 1) * (K / (real(N0) + 1)) <= K)
            for w in a:
                mn: min(Y(w), K) == (Y(w) if Y(w) <= K else K) = L.real_min_def
                out: ~((real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)) = by(auto, mn, cK)
                mem: (w in {w1 for w1 in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w1), K)}) == ((real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)) = L.member_collect
                nin: ~(w in {w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}) = by(mem, out)
            z: P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}) == 0 = L.prob_none(sp, nin)
            z1: (real(j) + 1) * (K / (real(N0) + 1)) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}) == (real(j) + 1) * (K / (real(N0) + 1)) * 0 = by(z)
            z2: (real(j) + 1) * (K / (real(N0) + 1)) * 0 == 0 = ring
            w0: (real(j) + 1) * (K / (real(N0) + 1)) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}) == 0 = linarith(z1, z2)
            c2: (real(j) + 1) * (K / (real(N0) + 1)) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}) <= ev(j) = linarith(w0, e0)
        cp: (real(j) + 1) * (K / (real(N0) + 1)) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}) <= ev(j) = by(auto, c1, c2)
        term: Df(j) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}) <= p / (p - 1) * (Dg(j) * ev(j)) = L.ml2_term(q0, gpos, Pn, st, cp)
    sm: psum(lambda j: Df(j) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}), Suc(N0)) <= psum(lambda j: p / (p - 1) * (Dg(j) * ev(j)), Suc(N0)) = L.psum_mono(term, n=Suc(N0))
    sc: psum(lambda j: p / (p - 1) * (Dg(j) * ev(j)), Suc(N0)) == p / (p - 1) * psum(lambda j: Dg(j) * ev(j), Suc(N0)) = L.psum_scale
    sb: psum(lambda j: Df(j) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}), Suc(N0)) <= p / (p - 1) * psum(lambda j: Dg(j) * ev(j), Suc(N0)) = linarith(sm, sc)

    pinv: 1 / p * p == 1 = L.real_div_rmul(np)
    qinv: 1 / (p / (p - 1)) * (p / (p - 1)) == 1 = L.real_div_rmul(nq)
    qp1: p / (p - 1) * (p - 1) == p = qm
    conj: 1 / p + 1 / (p / (p - 1)) == 1 = L.ml2_conj(pinv, qinv, qp1)
    qq: p / (p - 1) == p / (p - 1) = L.eq_refl

    for w in a:
        mw: 0 <= min(Y(w), K) = m0
        mKw: min(Y(w), K) <= K = mK
        lv: any(k <= Suc(N0) and real(k) * (K / (real(N0) + 1)) <= min(Y(w), K) and implies(k < Suc(N0), min(Y(w), K) < (real(k) + 1) * (K / (real(N0) + 1))) and all(psum(lambda j: g((real(j) + 1) * (K / (real(N0) + 1))) - g(real(j) * (K / (real(N0) + 1))) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) == g(real(k) * (K / (real(N0) + 1))) - g(0) for g in rfuns) for k in nat) = L.ml2_levels(dpos, mw, N=Suc(N0))
        k, hk = choose(lv)
        kN: k <= Suc(N0) = L.conjD1(hk)
        km: real(k) * (K / (real(N0) + 1)) <= min(Y(w), K) = L.conjD1(L.conjD2(hk))
        kup: implies(k < Suc(N0), min(Y(w), K) < (real(k) + 1) * (K / (real(N0) + 1))) = L.conjD1(L.conjD2(L.conjD2(hk)))
        sums: all(psum(lambda j: g((real(j) + 1) * (K / (real(N0) + 1))) - g(real(j) * (K / (real(N0) + 1))) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) == g(real(k) * (K / (real(N0) + 1))) - g(0) for g in rfuns) = L.conjD2(L.conjD2(L.conjD2(hk)))
        s1: psum(lambda j: T1(j, w), Suc(N0)) == power(real(k) * (K / (real(N0) + 1)), p) - power(real(0), p) = sums(lambda t: power(t, p))
        s2: psum(lambda j: T2(j, w), Suc(N0)) == power(real(k) * (K / (real(N0) + 1)), p - 1) - power(real(0), p - 1) = sums(lambda t: power(t, p - 1))
        v1: psum(lambda j: T1(j, w), Suc(N0)) == power(real(k) * (K / (real(N0) + 1)), p) = linarith(s1, zp0)
        v2: psum(lambda j: T2(j, w), Suc(N0)) == power(real(k) * (K / (real(N0) + 1)), p - 1) = linarith(s2, zg0)
        kn0: 0 <= real(k) = L.real_pos(n=k)
        kd0: 0 <= real(k) * (K / (real(N0) + 1)) = L.real_le_mul(kn0, dp0)
        xn0: 0 <= X(n, w) = pos
        for j in nat:
            mem: (w in {w1 for w1 in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w1), K)}) == ((real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)) = L.member_collect
            sw: Dg(j) * T3(j, w) == X(n, w) * T2(j, w) = L.ml2_swap(mem)
            swg: implies(j < Suc(N0), Dg(j) * T3(j, w) == X(n, w) * T2(j, w)) = by(auto, sw)
        pc: psum(lambda j: Dg(j) * T3(j, w), Suc(N0)) == psum(lambda j: X(n, w) * T2(j, w), Suc(N0)) = by(L.psum_cong, swg)
        ps: psum(lambda j: X(n, w) * T2(j, w), Suc(N0)) == X(n, w) * psum(lambda j: T2(j, w), Suc(N0)) = L.psum_scale
        xt: X(n, w) * psum(lambda j: T2(j, w), Suc(N0)) == X(n, w) * power(real(k) * (K / (real(N0) + 1)), p - 1) = by(v2)
        uv: psum(lambda j: Dg(j) * T3(j, w), Suc(N0)) == X(n, w) * power(real(k) * (K / (real(N0) + 1)), p - 1) = linarith(pc, ps, xt)
        lu: p / (p - 1) * psum(lambda j: Dg(j) * T3(j, w), Suc(N0)) == p / (p - 1) * (X(n, w) * power(real(k) * (K / (real(N0) + 1)), p - 1)) = by(uv)
        ys: p / (p - 1) * (X(n, w) * power(real(k) * (K / (real(N0) + 1)), p - 1)) <= power(p / (p - 1), p) * power(X(n, w), p) * (1 / p) + power(real(k) * (K / (real(N0) + 1)), p) * (1 / (p / (p - 1))) = L.ml2_young_step(hp, qq, xn0, kd0)
        e5: power(p / (p - 1), p) * power(X(n, w), p) * (1 / p) == power(p / (p - 1), p) * (1 / p) * power(X(n, w), p) = ring
        e6a: 1 / (p / (p - 1)) * psum(lambda j: T1(j, w), Suc(N0)) == 1 / (p / (p - 1)) * power(real(k) * (K / (real(N0) + 1)), p) = by(v1)
        e6b: power(real(k) * (K / (real(N0) + 1)), p) * (1 / (p / (p - 1))) == 1 / (p / (p - 1)) * power(real(k) * (K / (real(N0) + 1)), p) = ring
        e6: power(real(k) * (K / (real(N0) + 1)), p) * (1 / (p / (p - 1))) == 1 / (p / (p - 1)) * psum(lambda j: T1(j, w), Suc(N0)) = linarith(e6a, e6b)
        pt: p / (p - 1) * psum(lambda j: Dg(j) * T3(j, w), Suc(N0)) <= power(p / (p - 1), p) * (1 / p) * power(X(n, w), p) + 1 / (p / (p - 1)) * psum(lambda j: T1(j, w), Suc(N0)) = linarith(lu, ys, e5, e6)
        pz: 0 <= p = linarith(hp)
        u0: power(real(k) * (K / (real(N0) + 1)), p) <= power(min(Y(w), K), p) = L.rpow_le2(kd0, km, pz)
        upper: psum(lambda j: T1(j, w), Suc(N0)) <= power(min(Y(w), K), p) = linarith(v1, u0)
        close: min(Y(w), K) - real(k) * (K / (real(N0) + 1)) <= K / (real(N0) + 1) = L.ml2_grid_close(dp0, kN, kup, NSK, mKw)
        tg: power(min(Y(w), K), p) - power(real(k) * (K / (real(N0) + 1)), p) <= p * power(min(Y(w), K), p - 1) * (min(Y(w), K) - real(k) * (K / (real(N0) + 1))) = L.ml2_tangent(hp, kd0, km)
        pm1: 0 <= p - 1 = linarith(d0)
        a0: 0 <= power(min(Y(w), K), p - 1) = L.rpow_pos_le(mw)
        a1: power(min(Y(w), K), p - 1) <= power(K, p - 1) = L.rpow_le2(mw, mKw, pm1)
        g0: 0 <= min(Y(w), K) - real(k) * (K / (real(N0) + 1)) = linarith(km)
        pr: power(min(Y(w), K), p - 1) * (min(Y(w), K) - real(k) * (K / (real(N0) + 1))) <= power(K, p - 1) * (K / (real(N0) + 1)) = L.real_le_mul2(a0, a1, g0, close)
        p00: 0 <= p = linarith(hp)
        pr2: p * (power(min(Y(w), K), p - 1) * (min(Y(w), K) - real(k) * (K / (real(N0) + 1)))) <= p * (power(K, p - 1) * (K / (real(N0) + 1))) = L.real_le_lmul(p00, pr)
        r1: p * power(min(Y(w), K), p - 1) * (min(Y(w), K) - real(k) * (K / (real(N0) + 1))) == p * (power(min(Y(w), K), p - 1) * (min(Y(w), K) - real(k) * (K / (real(N0) + 1)))) = ring
        r2: p * (power(K, p - 1) * (K / (real(N0) + 1))) == p * power(K, p - 1) * (K / (real(N0) + 1)) = ring
        lower: power(min(Y(w), K), p) - psum(lambda j: T1(j, w), Suc(N0)) <= p * power(K, p - 1) * (K / (real(N0) + 1)) = linarith(tg, pr2, r1, r2, v1)
        kp0: 0 <= power(real(k) * (K / (real(N0) + 1)), p) = L.rpow_pos_le(kd0)
        snn: 0 <= psum(lambda j: T1(j, w), Suc(N0)) = linarith(v1, kp0)
        both: (0 <= psum(lambda j: T1(j, w), Suc(N0))) and (psum(lambda j: T1(j, w), Suc(N0)) <= power(min(Y(w), K), p)) and (power(min(Y(w), K), p) - psum(lambda j: T1(j, w), Suc(N0)) <= p * power(K, p - 1) * (K / (real(N0) + 1))) = by(auto, snn, upper, lower)

    A1: has_expect(M, P, lambda w: power(p / (p - 1), p) * (1 / p) * power(X(n, w), p), power(p / (p - 1), p) * (1 / p) * r) = L.expect_scale(hr, c=power(p / (p - 1), p) * (1 / p))
    A2: has_expect(M, P, lambda w: 1 / (p / (p - 1)) * psum(lambda j: T1(j, w), Suc(N0)), 1 / (p / (p - 1)) * psum(lambda j: Df(j) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}), Suc(N0))) = L.expect_scale(S_, c=1 / (p / (p - 1)))
    A3: has_expect(M, P, lambda w: power(p / (p - 1), p) * (1 / p) * power(X(n, w), p) + 1 / (p / (p - 1)) * psum(lambda j: T1(j, w), Suc(N0)), power(p / (p - 1), p) * (1 / p) * r + 1 / (p / (p - 1)) * psum(lambda j: Df(j) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}), Suc(N0))) = L.expect_add(A1, A2)
    A4: has_expect(M, P, lambda w: p / (p - 1) * psum(lambda j: Dg(j) * T3(j, w), Suc(N0)), p / (p - 1) * psum(lambda j: Dg(j) * ev(j), Suc(N0))) = L.expect_scale(U_, c=p / (p - 1))
    mo: p / (p - 1) * psum(lambda j: Dg(j) * ev(j), Suc(N0)) <= power(p / (p - 1), p) * (1 / p) * r + 1 / (p / (p - 1)) * psum(lambda j: Df(j) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}), Suc(N0)) = L.expect_mono(A4, A3, pt)
    f1: power(p / (p - 1), p) * (1 / p) * r == power(p / (p - 1), p) * r * (1 / p) = ring
    f2: 1 / (p / (p - 1)) * psum(lambda j: Df(j) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}), Suc(N0)) == psum(lambda j: Df(j) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}), Suc(N0)) * (1 / (p / (p - 1))) = ring
    hs: psum(lambda j: Df(j) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}), Suc(N0)) <= power(p / (p - 1), p) * r * (1 / p) + psum(lambda j: Df(j) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}), Suc(N0)) * (1 / (p / (p - 1))) = linarith(sb, mo, f1, f2)
    bnd: psum(lambda j: Df(j) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}), Suc(N0)) <= power(p / (p - 1), p) * r = L.ml2_absorb(pinv, conj, hs, p0)
    res: has_expect(M, P, lambda w: psum(lambda j: T1(j, w), Suc(N0)), psum(lambda j: Df(j) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}), Suc(N0))) and (psum(lambda j: Df(j) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}), Suc(N0)) <= power(p / (p - 1), p) * r) and all((0 <= psum(lambda j: T1(j, w), Suc(N0))) and (psum(lambda j: T1(j, w), Suc(N0)) <= power(min(Y(w), K), p)) and (power(min(Y(w), K), p) - psum(lambda j: T1(j, w), Suc(N0)) <= p * power(K, p - 1) * (K / (real(N0) + 1))) for w in a) = by(auto, S_, bnd, both)
    fin: any(has_expect(M, P, lambda w: psum(lambda j: T1(j, w), Suc(N0)), s) and (s <= power(p / (p - 1), p) * r) and all((0 <= psum(lambda j: T1(j, w), Suc(N0))) and (psum(lambda j: T1(j, w), Suc(N0)) <= power(min(Y(w), K), p)) and (power(min(Y(w), K), p) - psum(lambda j: T1(j, w), Suc(N0)) <= p * power(K, p - 1) * (K / (real(N0) + 1))) for w in a) for s in real) = by(res, witness=psum(lambda j: Df(j) * P({w for w in a if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K)}), Suc(N0)))
    return fin


@theorem(theory='martingale_l2')
def ml2_maximal_trunc(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], Y: Fn[a, real], n: nat, p: real, r: real, K: real):
    "Theorem 5.2 for the maximum cut off at K."
    h, pos, hp, up, at, hr, hK = given(submartingale(M, P, F, X), all(all(0 <= X(k, w) for w in a) for k in nat), 1 < p,
        all(all(implies(k <= n, X(k, w) <= Y(w)) for w in a) for k in nat), all(any(k <= n and Y(w) == X(k, w) for k in nat) for w in a),
        has_expect(M, P, lambda w: power(X(n, w), p), r), 0 < K)
    show(any(has_expect(M, P, lambda w: power(min(Y(w), K), p), s) and (s <= power(p / (p - 1), p) * r) for s in real))
    px = L.ml2_submart_parts(h)
    sp: prob_space(M, P) = L.conjD1(px)
    p00: 0 <= p = linarith(hp)
    for N0 in nat:
        g: any(has_expect(M, P, lambda w: psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)), s) and (s <= power(p / (p - 1), p) * r) and all((0 <= psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0))) and (psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) <= power(min(Y(w), K), p)) and (power(min(Y(w), K), p) - psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) <= p * power(K, p - 1) * (K / (real(N0) + 1))) for w in a) for s in real) = L.ml2_maximal_grid(h, pos, hp, up, at, hr, hK, N0=N0)
    sk: any(all(has_expect(M, P, lambda w: psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)), e(N0)) and (e(N0) <= power(p / (p - 1), p) * r) and all((0 <= psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0))) and (psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) <= power(min(Y(w), K), p)) and (power(min(Y(w), K), p) - psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) <= p * power(K, p - 1) * (K / (real(N0) + 1))) for w in a) for N0 in nat) for e in coeffs) = by(L.skolem_thm, g)
    e, he = choose(sk)
    for N0 in nat:
        a1: has_expect(M, P, lambda w: psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)), e(N0)) and (e(N0) <= power(p / (p - 1), p) * r) and all((0 <= psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0))) and (psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) <= power(min(Y(w), K), p)) and (power(min(Y(w), K), p) - psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) <= p * power(K, p - 1) * (K / (real(N0) + 1))) for w in a) = he
        he1: has_expect(M, P, lambda w: psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)), e(N0)) = L.conjD1(a1)
        he2: e(N0) <= power(p / (p - 1), p) * r = L.conjD1(L.conjD2(a1))
        he3: all((0 <= psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0))) and (psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) <= power(min(Y(w), K), p)) and (power(min(Y(w), K), p) - psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) <= p * power(K, p - 1) * (K / (real(N0) + 1))) for w in a) = L.conjD2(L.conjD2(a1))
        for w in a:
            b1: (0 <= psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0))) and (psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) <= power(min(Y(w), K), p)) and (power(min(Y(w), K), p) - psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) <= p * power(K, p - 1) * (K / (real(N0) + 1))) = he3
            s0: 0 <= psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) = L.conjD1(b1)
            s1: psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) <= power(min(Y(w), K), p) = L.conjD1(L.conjD2(b1))
            s2: power(min(Y(w), K), p) - psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) <= p * power(K, p - 1) * (K / (real(N0) + 1)) = L.conjD2(L.conjD2(b1))
            ex_: any(k <= n and Y(w) == X(k, w) for k in nat) = at
            k, hk = choose(ex_)
            xp: 0 <= X(k, w) = pos
            ee: Y(w) == X(k, w) = L.conjD2(hk)
            y0: 0 <= Y(w) = linarith(xp, ee)
            mn: min(Y(w), K) == (Y(w) if Y(w) <= K else K) = L.real_min_def
            m0: 0 <= min(Y(w), K) = by(auto, mn, y0, hK)
            mK: min(Y(w), K) <= K = by(auto, mn, hK)
            s3: power(min(Y(w), K), p) <= power(K, p) = L.rpow_le2(m0, mK, p00)
            kp: 0 <= power(K, p) = L.rpow_pos_le(L.real_lt_imp_le(hK))
            lo: -(power(K, p)) <= psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) = linarith(s0, kp)
            hi: psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) <= power(K, p) = linarith(s1, s3)
            ab: abs(psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0))) <= power(K, p) = by(L.real_abs_bounds, lo, hi)
            eqr: K == K = L.eq_refl
            nn0: 0 <= real(N0) = L.real_pos(n=N0)
            den: ~(real(N0) + 1 == 0) = arith(nn0)
            ov: K / (real(N0) + 1) == K * (1 / (real(N0) + 1)) = L.ml2_over(eqr, den)
            c1: p * power(K, p - 1) * (K / (real(N0) + 1)) == p * power(K, p - 1) * (K * (1 / (real(N0) + 1))) = by(ov)
            c2: p * power(K, p - 1) * (K * (1 / (real(N0) + 1))) == p * power(K, p - 1) * K * (1 / (real(N0) + 1)) = ring
            d1: -(p * power(K, p - 1) * K * (1 / (real(N0) + 1))) <= psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) - power(min(Y(w), K), p) = linarith(s2, c1, c2)
            kp1: 0 <= power(K, p - 1) = L.rpow_pos_le(L.real_lt_imp_le(hK))
            pk: 0 <= p * power(K, p - 1) = L.real_le_mul(p00, kp1)
            pkk: 0 <= p * power(K, p - 1) * K = L.real_le_mul(pk, L.real_lt_imp_le(hK))
            iv: 0 < 1 / (real(N0) + 1) and (1 / (real(N0) + 1) <= 1) = L.cexp_inv(k=N0)
            inv: 0 <= 1 / (real(N0) + 1) = linarith(L.conjD1(iv))
            vn: 0 <= p * power(K, p - 1) * K * (1 / (real(N0) + 1)) = L.real_le_mul(pkk, inv)
            d2: psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) - power(min(Y(w), K), p) <= p * power(K, p - 1) * K * (1 / (real(N0) + 1)) = linarith(s1, vn)
            dist: abs(psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) - power(min(Y(w), K), p)) <= p * power(K, p - 1) * K * (1 / (real(N0) + 1)) = by(L.real_abs_bounds, d1, d2)
    for w in a:
        for N0 in nat:
            d_: abs(psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)) - power(min(Y(w), K), p)) <= p * power(K, p - 1) * K * (1 / (real(N0) + 1)) = dist
        lm: seq_lim(lambda N0: psum(lambda j: power((real(j) + 1) * (K / (real(N0) + 1)), p) - power(real(j) * (K / (real(N0) + 1)), p) if (real(j) + 1) * (K / (real(N0) + 1)) <= min(Y(w), K) else 0, Suc(N0)), power(min(Y(w), K), p)) = L.cexp_squeeze(d_, L.ml2_inv_lim(c=p * power(K, p - 1) * K))
    sg = L.prob_space_sigma(sp)
    cst: has_expect(M, P, lambda w: power(K, p), power(K, p)) = L.expect_const(sp, c=power(K, p))
    dc: any(has_expect(M, P, lambda w: power(min(Y(w), K), p), z) and seq_lim(e, z) for z in real) = L.dominated_convergence(he1, cst, ab, lm)
    z, hz = choose(dc)
    z1: has_expect(M, P, lambda w: power(min(Y(w), K), p), z) = L.conjD1(hz)
    z2: seq_lim(e, z) = L.conjD2(hz)
    cl: seq_lim(lambda N0: power(p / (p - 1), p) * r, power(p / (p - 1), p) * r) = L.seq_lim_const
    zle: z <= power(p / (p - 1), p) * r = L.seq_lim_le(z2, cl, he2)
    both: has_expect(M, P, lambda w: power(min(Y(w), K), p), z) and (z <= power(p / (p - 1), p) * r) = by(auto, z1, zle)
    fin: any(has_expect(M, P, lambda w: power(min(Y(w), K), p), s) and (s <= power(p / (p - 1), p) * r) for s in real) = by(both, witness=z)
    return fin


@theorem(theory='martingale_l2')
def ml2_maximal_power(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], Y: Fn[a, real], n: nat, p: real, r: real):
    "Theorem 5.2: E (max)^p <= (p/(p-1))^p E X(n)^p for a nonnegative submartingale, p > 1. Y is the maximum up to n."
    h, pos, hp, up, at, hr = given(submartingale(M, P, F, X), all(all(0 <= X(k, w) for w in a) for k in nat), 1 < p,
        all(all(implies(k <= n, X(k, w) <= Y(w)) for w in a) for k in nat), all(any(k <= n and Y(w) == X(k, w) for k in nat) for w in a),
        has_expect(M, P, lambda w: power(X(n, w), p), r))
    show(any(has_expect(M, P, lambda w: power(Y(w), p), s) and (s <= power(p / (p - 1), p) * r) for s in real))
    p00: 0 <= p = linarith(hp)
    for m in nat:
        nn0: 0 <= real(m) = L.real_pos(n=m)
        sj: real(Suc(m)) == real(m) + 1 = L.real_of_nat_suc
        pos_: 0 < real(Suc(m)) = linarith(nn0, sj)
        t: any(has_expect(M, P, lambda w: power(min(Y(w), real(Suc(m))), p), s) and (s <= power(p / (p - 1), p) * r) for s in real) = L.ml2_maximal_trunc(h, pos, hp, up, at, hr, pos_)
    sk: any(all(has_expect(M, P, lambda w: power(min(Y(w), real(Suc(m))), p), e(m)) and (e(m) <= power(p / (p - 1), p) * r) for m in nat) for e in coeffs) = by(L.skolem_thm, t)
    e, he = choose(sk)
    for m in nat:
        a1: has_expect(M, P, lambda w: power(min(Y(w), real(Suc(m))), p), e(m)) and (e(m) <= power(p / (p - 1), p) * r) = he
        he1: has_expect(M, P, lambda w: power(min(Y(w), real(Suc(m))), p), e(m)) = L.conjD1(a1)
        he2: e(m) <= power(p / (p - 1), p) * r = L.conjD2(a1)
    for m in nat:
        for w in a:
            ex_: any(k <= n and Y(w) == X(k, w) for k in nat) = at
            k, hk = choose(ex_)
            xp: 0 <= X(k, w) = pos
            ee: Y(w) == X(k, w) = L.conjD2(hk)
            y0: 0 <= Y(w) = linarith(xp, ee)
            n1: real(Suc(Suc(m))) == real(Suc(m)) + 1 = L.real_of_nat_suc
            pos1: 0 <= real(Suc(m)) = L.real_pos(n=Suc(m))
            mn: min(Y(w), real(Suc(m))) == (Y(w) if Y(w) <= real(Suc(m)) else real(Suc(m))) = L.real_min_def
            m0: 0 <= min(Y(w), real(Suc(m))) = by(auto, mn, y0, pos1)
            le0: min(Y(w), real(Suc(m))) <= min(Y(w), real(Suc(m))) = linarith
            bb: (min(Y(w), real(Suc(m))) <= Y(w)) and (min(Y(w), real(Suc(m))) <= real(Suc(m))) = by(L.real_le_min, le0)
            b1: min(Y(w), real(Suc(m))) <= Y(w) = L.conjD1(bb)
            b0: min(Y(w), real(Suc(m))) <= real(Suc(m)) = L.conjD2(bb)
            b2: min(Y(w), real(Suc(m))) <= real(Suc(Suc(m))) = linarith(b0, n1)
            b12: (min(Y(w), real(Suc(m))) <= Y(w)) and (min(Y(w), real(Suc(m))) <= real(Suc(Suc(m)))) = by(auto, b1, b2)
            mono: min(Y(w), real(Suc(m))) <= min(Y(w), real(Suc(Suc(m)))) = by(L.real_le_min, b12)
            inc: power(min(Y(w), real(Suc(m))), p) <= power(min(Y(w), real(Suc(Suc(m)))), p) = L.rpow_le2(m0, mono, p00)
        u1: has_expect(M, P, lambda w: power(min(Y(w), real(Suc(m))), p), e(m)) = he1
        u2: has_expect(M, P, lambda w: power(min(Y(w), real(Suc(Suc(m)))), p), e(Suc(m))) = he1
        eup: e(m) <= e(Suc(m)) = L.expect_mono(u1, u2, inc)
    bd: any(seq_lim(e, l) and (l <= power(p / (p - 1), p) * r) for l in real) = L.seq_lim_increasing(eup, he2)
    l, hl = choose(bd)
    l1: seq_lim(e, l) = L.conjD1(hl)
    l2: l <= power(p / (p - 1), p) * r = L.conjD2(hl)
    for w in a:
        ar: any(Y(w) <= real(N) for N in nat) = L.real_arch_simple
        N, hN = choose(ar)
        for m in nat:
            if N <= m:
                nm: N <= m
                nm1: N <= Suc(m) = arith(nm)
                c1: real(N) <= real(Suc(m)) = by(L.real_of_nat_le, nm1)
                c2: Y(w) <= real(Suc(m)) = linarith(hN, c1)
                c3: min(Y(w), real(Suc(m))) == Y(w) = L.real_min_eq_left(c2)
                c4: power(min(Y(w), real(Suc(m))), p) == power(Y(w), p) = by(c3)
                ev1: implies(N <= m, power(min(Y(w), real(Suc(m))), p) == power(Y(w), p)) = by(auto, c4)
            else:
                nn: ~(N <= m)
                ev1: implies(N <= m, power(min(Y(w), real(Suc(m))), p) == power(Y(w), p)) = by(auto, nn)
            ev: implies(N <= m, power(min(Y(w), real(Suc(m))), p) == power(Y(w), p)) = ev1
        lm: seq_lim(lambda m: power(min(Y(w), real(Suc(m))), p), power(Y(w), p)) = by(L.seq_lim_eventually, ev)
    res: has_expect(M, P, lambda w: power(Y(w), p), l) = L.expect_monotone(he1, inc, lm, l1)
    both: has_expect(M, P, lambda w: power(Y(w), p), l) and (l <= power(p / (p - 1), p) * r) = by(auto, res, l2)
    fin: any(has_expect(M, P, lambda w: power(Y(w), p), s) and (s <= power(p / (p - 1), p) * r) for s in real) = by(both, witness=l)
    return fin


@theorem(theory='martingale_l2')
def ml2_rpow_two(x: real):
    hx = given(0 <= x)
    show(power(x, real(2)) == x * x)
    h1: 1 < real(2) - real(0) = arith
    h2: 1 < 2 - real(0) = arith
    hp: real(1) < 2 = arith
    sp: power(x, real(2)) == x * power(x, real(2) - 1) = L.ml2_rpow_split(hp, hx)
    e1: real(2) - 1 == real(1) = arith
    e2: power(x, real(2) - 1) == power(x, real(1)) = by(e1)
    e3: power(x, real(1)) == x = L.rpow_1
    e4: power(x, real(2) - 1) == x = linarith(e2, e3)
    r1: x * power(x, real(2) - 1) == x * x = by(e4)
    return linarith(sp, r1)


@theorem(theory='martingale_l2')
def ml2_maximal_square_mean(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], Y: Fn[a, real], n: nat, r: real):
    "Theorem 5.2 for p = 2: E (max |X|)^2 <= 4 E X(n)^2 for a martingale. Y is the maximum of |X| up to n."
    h, up, at, hr = given(martingale(M, P, F, X), all(all(implies(k <= n, abs(X(k, w)) <= Y(w)) for w in a) for k in nat),
        all(any(k <= n and Y(w) == abs(X(k, w)) for k in nat) for w in a), has_expect(M, P, lambda w: X(n, w) * X(n, w), r))
    show(any(has_expect(M, P, lambda w: Y(w) * Y(w), s) and (s <= 4 * r) for s in real))
    sub = L.martingale_abs(h)
    for k in nat:
        for w in a:
            pos: 0 <= abs(X(k, w)) = L.real_abs_pos
    for w in a:
        ex_: any(k <= n and Y(w) == abs(X(k, w)) for k in nat) = at
        k, hk = choose(ex_)
        kn: 0 <= abs(X(k, w)) = L.real_abs_pos
        ee: Y(w) == abs(X(k, w)) = L.conjD2(hk)
        y0: 0 <= Y(w) = linarith(kn, ee)
        ys: power(Y(w), real(2)) == Y(w) * Y(w) = L.ml2_rpow_two(y0)
        xa: 0 <= abs(X(n, w)) = L.real_abs_pos
        xs: power(abs(X(n, w)), real(2)) == abs(X(n, w)) * abs(X(n, w)) = L.ml2_rpow_two(xa)
        xq: abs(X(n, w)) * abs(X(n, w)) == X(n, w) * X(n, w) = L.ml2_abs_square
        xe: X(n, w) * X(n, w) == power(abs(X(n, w)), real(2)) = linarith(xs, xq)
    rr: r == r = L.eq_refl
    hr2: has_expect(M, P, lambda w: power(abs(X(n, w)), real(2)), r) = L.expect_same(hr, xe, rr)
    hp: 1 < real(2) = arith
    t: any(has_expect(M, P, lambda w: power(Y(w), real(2)), s) and (s <= power(real(2) / (real(2) - 1), real(2)) * r) for s in real) = L.ml2_maximal_power(sub, pos, hp, up, at, hr2)
    s, hs = choose(t)
    s1: has_expect(M, P, lambda w: power(Y(w), real(2)), s) = L.conjD1(hs)
    s2: s <= power(real(2) / (real(2) - 1), real(2)) * r = L.conjD2(hs)
    c0: real(2) / (2 - 1) == real(2) = arith
    c1: power(real(2) / (real(2) - 1), real(2)) == power(real(2), real(2)) = by(c0)
    z2: 0 <= real(2) = arith
    c2: power(real(2), real(2)) == 2 * 2 = L.ml2_rpow_two(z2)
    c3: power(real(2) / (real(2) - 1), real(2)) == 4 = linarith(c1, c2)
    c4: power(real(2) / (real(2) - 1), real(2)) * r == 4 * r = by(c3)
    s3: s <= 4 * r = linarith(s2, c4)
    ss: s == s = L.eq_refl
    s4: has_expect(M, P, lambda w: Y(w) * Y(w), s) = L.expect_same(s1, ys, ss)
    both: has_expect(M, P, lambda w: Y(w) * Y(w), s) and (s <= 4 * r) = by(auto, s4, s3)
    fin: any(has_expect(M, P, lambda w: Y(w) * Y(w), s0) and (s0 <= 4 * r) for s0 in real) = by(both, witness=s)
    return fin


@theorem(theory='martingale_l2')
def ml2_increasing_choice(P: Fn[nat, nat, bool]):
    "Choose strictly increasing indices, each beyond its own threshold."
    h = given(all(any(all(implies(N <= n, P(k, n)) for n in nat) for N in nat) for k in nat))
    show(any(all(r(k) < r(Suc(k)) and P(k, r(k)) for k in nat) for r in natfuns))
    sk: any(all(all(implies(N(k) <= n, P(k, n)) for n in nat) for k in nat) for N in natfuns) = by(L.skolem_thm, h)
    N, hN = choose(sk)

    def r(k: nat):
        return nsum(nat_interval(0, k), lambda i: N(i) + 1)

    r0: r(0) == nsum(nat_interval(0, 0), lambda i: N(i) + 1) = auto
    s0: nsum(nat_interval(0, 0), lambda i: N(i) + 1) == N(0) + 1 = L.nsum_sing_natseg
    for k in nat:
        rs1: r(Suc(k)) == nsum(nat_interval(0, Suc(k)), lambda i: N(i) + 1) = auto
        z: 0 <= Suc(k) = by(arith)
        rs2: nsum(nat_interval(0, Suc(k)), lambda i: N(i) + 1) == (nsum(nat_interval(0, k), lambda i: N(i) + 1) + (N(Suc(k)) + 1) if 0 <= Suc(k) else nsum(nat_interval(0, k), lambda i: N(i) + 1)) = L.nsum_Suc_natseg
        rs3: nsum(nat_interval(0, Suc(k)), lambda i: N(i) + 1) == nsum(nat_interval(0, k), lambda i: N(i) + 1) + (N(Suc(k)) + 1) = by(L.if_P, rs2, z)
        rk: r(k) == nsum(nat_interval(0, k), lambda i: N(i) + 1) = auto
        step: r(Suc(k)) == r(k) + (N(Suc(k)) + 1) = by(rs1, rs3, rk)
    e0: r(0) == N(0) + 1 = by(r0, s0)
    n0: N(0) <= r(0) = by(arith, e0)
    for k in nat:
        s1: r(Suc(k)) == r(k) + (N(Suc(k)) + 1) = step
        inc: r(k) < r(Suc(k)) = by(arith, s1)
        ge1: N(Suc(k)) <= r(Suc(k)) = by(arith, s1)
    for j in nat:
        ig: N(Suc(j)) <= r(Suc(j)) = ge1
        stp: implies(N(j) <= r(j), N(Suc(j)) <= r(Suc(j))) = by(auto, ig)
    for k in nat:
        ge0: N(k) <= r(k) = L.nat_induct(n0, stp, P=lambda j: N(j) <= r(j), x=k)
        pk: P(k, r(k)) = by(hN, ge0)
        ic: r(k) < r(Suc(k)) = inc
        both: r(k) < r(Suc(k)) and P(k, r(k)) = L.conjI(ic, pk)
    al: all(r(k) < r(Suc(k)) and P(k, r(k)) for k in nat) = auto(both)
    return by(al, witness=lambda k: r(k))


@theorem(theory='martingale_l2')
def ml2_l1_in_prob(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], Z: Fn[a, real], c: Fn[nat, real], e: real):
    "Redig, Proposition 5.1 b for p = 1: convergence in L^1 gives convergence in probability."
    sp, rv, hc, lim, he = given(prob_space(M, P), all(random_var(M, lambda w: X(n, w) - Z(w)) for n in nat),
        all(has_expect(M, P, lambda w: abs(X(n, w) - Z(w)), c(n)) for n in nat), seq_lim(c, 0), 0 < e)
    show(seq_lim(lambda n: P({w for w in a if e <= abs(X(n, w) - Z(w))}), 0))
    sg = L.prob_space_sigma(sp)
    ne: ~(e == 0) = arith(he)
    inv: 0 <= 1 / e = linarith(L.cexp_pos_div(he))
    vl: seq_lim(lambda n: 1 / e * c(n), 1 / e * 0) = L.seq_lim_scale(lim, c=1 / e)
    z0: 1 / e * 0 == 0 = ring
    vl0: seq_lim(lambda n: 1 / e * c(n), 0) = by(vl, z0)
    for n in nat:
        rd: random_var(M, lambda w: X(n, w) - Z(w)) = rv
        ra: random_var(M, lambda w: abs(X(n, w) - Z(w))) = L.rv_abs(sg, rd)
        ev: {w for w in a if e <= abs(X(n, w) - Z(w))} in M = L.rv_ge(sg, ra)
        pn: 0 <= P({w for w in a if e <= abs(X(n, w) - Z(w))}) = L.prob_nonneg(sp, ev)
        for w in a:
            az: 0 <= abs(X(n, w) - Z(w)) = L.real_abs_pos
        e0: 0 <= e = linarith(he)
        h1: has_expect(M, P, lambda w: abs(X(n, w) - Z(w)), c(n)) = hc
        mk: e * P({w for w in a if e <= abs(X(n, w) - Z(w))}) <= c(n) = L.markov(h1, az, e0)
        ie: 1 / e * e == 1 = L.real_div_rmul(ne)
        m1: 1 / e * (e * P({w for w in a if e <= abs(X(n, w) - Z(w))})) <= 1 / e * c(n) = L.real_le_lmul(inv, mk)
        r1: 1 / e * (e * P({w for w in a if e <= abs(X(n, w) - Z(w))})) == (1 / e * e) * P({w for w in a if e <= abs(X(n, w) - Z(w))}) = ring
        r2: (1 / e * e) * P({w for w in a if e <= abs(X(n, w) - Z(w))}) == 1 * P({w for w in a if e <= abs(X(n, w) - Z(w))}) = by(ie)
        r3: 1 * P({w for w in a if e <= abs(X(n, w) - Z(w))}) == P({w for w in a if e <= abs(X(n, w) - Z(w))}) = ring
        up: P({w for w in a if e <= abs(X(n, w) - Z(w))}) <= 1 / e * c(n) = linarith(m1, r1, r2, r3)
        lo: -(1 / e * c(n)) <= P({w for w in a if e <= abs(X(n, w) - Z(w))}) - 0 = linarith(pn, up)
        hi: P({w for w in a if e <= abs(X(n, w) - Z(w))}) - 0 <= 1 / e * c(n) = linarith(up)
        dist: abs(P({w for w in a if e <= abs(X(n, w) - Z(w))}) - 0) <= 1 / e * c(n) = by(L.real_abs_bounds, lo, hi)
    return L.cexp_squeeze(dist, vl0)


@theorem(theory='martingale_l2')
def ml2_l2_l1(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], Z: Fn[a, real], d: Fn[nat, real]):
    "Convergence in L^2 gives convergence in L^1 for a probability."
    sp, rv, hd, lim = given(prob_space(M, P), all(random_var(M, lambda w: X(n, w) - Z(w)) for n in nat),
        all(has_expect(M, P, lambda w: (X(n, w) - Z(w)) * (X(n, w) - Z(w)), d(n)) for n in nat), seq_lim(d, 0))
    show(any(all(has_expect(M, P, lambda w: abs(X(n, w) - Z(w)), c(n)) for n in nat) and seq_lim(c, 0) for c in coeffs))
    sg = L.prob_space_sigma(sp)
    for n in nat:
        rd: random_var(M, lambda w: X(n, w) - Z(w)) = rv
        ra: random_var(M, lambda w: abs(X(n, w) - Z(w))) = L.rv_abs(sg, rd)
        sq: has_expect(M, P, lambda w: (X(n, w) - Z(w)) * (X(n, w) - Z(w)), d(n)) = hd
        one: has_expect(M, P, lambda w: real(1), real(1)) = L.expect_const(sp, c=real(1))
        su: has_expect(M, P, lambda w: (X(n, w) - Z(w)) * (X(n, w) - Z(w)) + 1, d(n) + 1) = L.expect_add(sq, one)
        for w in a:
            q: abs(X(n, w) - Z(w)) * abs(X(n, w) - Z(w)) == (X(n, w) - Z(w)) * (X(n, w) - Z(w)) = L.ml2_abs_square
            sqn: 0 <= (abs(X(n, w) - Z(w)) - 1) * (abs(X(n, w) - Z(w)) - 1) = L.real_le_square
            ex1: (abs(X(n, w) - Z(w)) - 1) * (abs(X(n, w) - Z(w)) - 1) == abs(X(n, w) - Z(w)) * abs(X(n, w) - Z(w)) - 2 * abs(X(n, w) - Z(w)) + 1 = ring
            az: 0 <= abs(X(n, w) - Z(w)) = L.real_abs_pos
            hi: abs(X(n, w) - Z(w)) <= (X(n, w) - Z(w)) * (X(n, w) - Z(w)) + 1 = linarith(q, sqn, ex1, az)
            lo: -((X(n, w) - Z(w)) * (X(n, w) - Z(w)) + 1) <= abs(X(n, w) - Z(w)) = linarith(hi, az)
        x: any(has_expect(M, P, lambda w: abs(X(n, w) - Z(w)), v) for v in real) = L.expect_dominated(ra, su, lo, hi)
    sk: any(all(has_expect(M, P, lambda w: abs(X(n, w) - Z(w)), c(n)) for n in nat) for c in coeffs) = by(L.skolem_thm, x)
    c, hc = choose(sk)
    for n in nat:
        c1: has_expect(M, P, lambda w: abs(X(n, w) - Z(w)), c(n)) = hc
        for w in a:
            az: 0 <= abs(X(n, w) - Z(w)) = L.real_abs_pos
        c0: 0 <= c(n) = L.expect_nonneg(c1, az)
    for e in real:
        if 0 < e:
            he: 0 < e
            ee: 0 < e * e = L.real_lt_mul(he, he)
            ld: all(implies(0 < t, any(all(implies(N <= n, abs(d(n) - 0) < t) for n in nat) for N in nat)) for t in real) = by(L.seq_lim_def, lim)
            ex: any(all(implies(N <= n, abs(d(n) - 0) < e * e) for n in nat) for N in nat) = by(ld, ee)
            N, hN = choose(ex)
            for n in nat:
                if N <= n:
                    nn: N <= n
                    a1: abs(d(n) - 0) < e * e = by(hN, nn)
                    b1: -(e * e) < d(n) - 0 and d(n) - 0 < e * e = by(L.real_abs_lt, a1)
                    dl: d(n) < e * e = linarith(L.conjD2(b1))
                    ne: ~(e == 0) = arith(he)
                    iv: 1 / e * e == 1 = L.real_div_rmul(ne)
                    ivp: 0 <= 1 / e = linarith(L.cexp_pos_div(he))
                    ivpp: 0 < 1 / e = L.cexp_pos_div(he)
                    q1: has_expect(M, P, lambda w: (X(n, w) - Z(w)) * (X(n, w) - Z(w)), d(n)) = hd
                    q2: has_expect(M, P, lambda w: 1 / e * ((X(n, w) - Z(w)) * (X(n, w) - Z(w))), 1 / e * d(n)) = L.expect_scale(q1, c=1 / e)
                    q3: has_expect(M, P, lambda w: e, e) = L.expect_const(sp, c=e)
                    q4: has_expect(M, P, lambda w: 1 / e * ((X(n, w) - Z(w)) * (X(n, w) - Z(w))) + e, 1 / e * d(n) + e) = L.expect_add(q2, q3)
                    half: has_expect(M, P, lambda w: 1 / 2 * (1 / e * ((X(n, w) - Z(w)) * (X(n, w) - Z(w))) + e), 1 / 2 * (1 / e * d(n) + e)) = L.expect_scale(q4, c=1 / 2)
                    for w in a:
                        q: abs(X(n, w) - Z(w)) * abs(X(n, w) - Z(w)) == (X(n, w) - Z(w)) * (X(n, w) - Z(w)) = L.ml2_abs_square
                        sqn: 0 <= (abs(X(n, w) - Z(w)) - e) * (abs(X(n, w) - Z(w)) - e) = L.real_le_square
                        ex1: (abs(X(n, w) - Z(w)) - e) * (abs(X(n, w) - Z(w)) - e) == abs(X(n, w) - Z(w)) * abs(X(n, w) - Z(w)) - 2 * e * abs(X(n, w) - Z(w)) + e * e = ring
                        k1: 2 * e * abs(X(n, w) - Z(w)) <= (X(n, w) - Z(w)) * (X(n, w) - Z(w)) + e * e = linarith(sqn, ex1, q)
                        k2: 1 / e * (2 * e * abs(X(n, w) - Z(w))) <= 1 / e * ((X(n, w) - Z(w)) * (X(n, w) - Z(w)) + e * e) = L.real_le_lmul(ivp, k1)
                        k3: 1 / e * (2 * e * abs(X(n, w) - Z(w))) == 2 * (1 / e * e) * abs(X(n, w) - Z(w)) = ring
                        k4: 2 * (1 / e * e) * abs(X(n, w) - Z(w)) == 2 * 1 * abs(X(n, w) - Z(w)) = by(iv)
                        k5: 2 * 1 * abs(X(n, w) - Z(w)) == 2 * abs(X(n, w) - Z(w)) = ring
                        k6: 1 / e * ((X(n, w) - Z(w)) * (X(n, w) - Z(w)) + e * e) == 1 / e * ((X(n, w) - Z(w)) * (X(n, w) - Z(w))) + (1 / e * e) * e = ring
                        k7: (1 / e * e) * e == 1 * e = by(iv)
                        k8: 1 * e == e = ring
                        pt: abs(X(n, w) - Z(w)) <= 1 / 2 * (1 / e * ((X(n, w) - Z(w)) * (X(n, w) - Z(w))) + e) = linarith(k2, k3, k4, k5, k6, k7, k8)
                    c1: has_expect(M, P, lambda w: abs(X(n, w) - Z(w)), c(n)) = hc
                    mo: c(n) <= 1 / 2 * (1 / e * d(n) + e) = L.expect_mono(c1, half, pt)
                    dd: 0 < e * e - d(n) = linarith(dl)
                    g1: 0 < 1 / e * (e * e - d(n)) = L.real_lt_mul(ivpp, dd)
                    g2: 1 / e * (e * e - d(n)) == (1 / e * e) * e - 1 / e * d(n) = ring
                    g3: (1 / e * e) * e == 1 * e = by(iv)
                    g4: 1 * e == e = ring
                    cl: c(n) < e = linarith(mo, g1, g2, g3, g4)
                    cz: 0 <= c(n) = c0
                    l1: -e < c(n) - 0 = linarith(cz, he)
                    l2: c(n) - 0 < e = linarith(cl)
                    fin: abs(c(n) - 0) < e = by(L.real_abs_lt, l1, l2)
                    f1: implies(N <= n, abs(c(n) - 0) < e) = by(auto, fin)
                else:
                    no: ~(N <= n)
                    f1: implies(N <= n, abs(c(n) - 0) < e) = by(auto, no)
                st: implies(N <= n, abs(c(n) - 0) < e) = f1
            al: all(implies(N <= n, abs(c(n) - 0) < e) for n in nat) = st
            r1: any(all(implies(N0 <= n, abs(c(n) - 0) < e) for n in nat) for N0 in nat) = by(al, witness=N)
            g5: implies(0 < e, any(all(implies(N0 <= n, abs(c(n) - 0) < e) for n in nat) for N0 in nat)) = by(auto, r1)
        else:
            ne0: ~(0 < e)
            g5: implies(0 < e, any(all(implies(N0 <= n, abs(c(n) - 0) < e) for n in nat) for N0 in nat)) = by(auto, ne0)
        all5: implies(0 < e, any(all(implies(N0 <= n, abs(c(n) - 0) < e) for n in nat) for N0 in nat)) = g5
    lc: seq_lim(c, 0) = by(L.seq_lim_def, all5)
    hh: all(has_expect(M, P, lambda w: abs(X(n, w) - Z(w)), c(n)) for n in nat) = hc
    both: all(has_expect(M, P, lambda w: abs(X(n, w) - Z(w)), c(n)) for n in nat) and seq_lim(c, 0) = by(auto, hh, lc)
    return by(both, witness=c)


@theorem(theory='martingale_l2')
def ml2_l2_in_prob(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], Z: Fn[a, real], d: Fn[nat, real], e: real):
    "Redig, Proposition 5.1 b for p = 2."
    sp, rv, hd, lim, he = given(prob_space(M, P), all(random_var(M, lambda w: X(n, w) - Z(w)) for n in nat),
        all(has_expect(M, P, lambda w: (X(n, w) - Z(w)) * (X(n, w) - Z(w)), d(n)) for n in nat), seq_lim(d, 0), 0 < e)
    show(seq_lim(lambda n: P({w for w in a if e <= abs(X(n, w) - Z(w))}), 0))
    ex: any(all(has_expect(M, P, lambda w: abs(X(n, w) - Z(w)), c(n)) for n in nat) and seq_lim(c, 0) for c in coeffs) = L.ml2_l2_l1(sp, rv, hd, lim)
    c, hc = choose(ex)
    c1: all(has_expect(M, P, lambda w: abs(X(n, w) - Z(w)), c(n)) for n in nat) = L.conjD1(hc)
    c2: seq_lim(c, 0) = L.conjD2(hc)
    return L.ml2_l1_in_prob(sp, rv, c1, c2, he)


@theorem(theory='martingale_l2')
def ml2_ae_in_prob(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], Z: Fn[a, real], e: real):
    "Redig, Proposition 5.1 c: almost sure convergence gives convergence in probability."
    sp, rx, rz, hae, he = given(prob_space(M, P), all(random_var(M, X(n)) for n in nat), random_var(M, Z),
        P({w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) == 1, 0 < e)
    show(seq_lim(lambda n: P({w for w in a if e <= abs(X(n, w) - Z(w))}), 0))
    sg = L.prob_space_sigma(sp)
    cm: {w for w in a if seq_lim(lambda n: X(n, w), Z(w))} in M = L.event_seq_lim(sg, rx, rz)

    def B(m: nat):
        return {w for w in a if e <= abs(X(m, w) - Z(w))}

    def A(n: nat):
        return {w for w in a if any(n <= m and e <= abs(X(m, w) - Z(w)) for m in nat)}

    for m in nat:
        rxm: random_var(M, X(m)) = rx
        rd: random_var(M, lambda w: X(m, w) - Z(w)) = L.rv_sub(sg, rxm, rz)
        ra: random_var(M, lambda w: abs(X(m, w) - Z(w))) = L.rv_abs(sg, rd)
        ev: {w for w in a if e <= abs(X(m, w) - Z(w))} in M = L.rv_ge(sg, ra)
    for n in nat:
        for m in nat:
            c0: {w for w in a if n <= m} in M = L.event_const(sg, c=(n <= m))
            evm: {w for w in a if e <= abs(X(m, w) - Z(w))} in M = ev
            c1: {w for w in a if n <= m and e <= abs(X(m, w) - Z(w))} in M = L.event_and(sg, c0, evm)
        an: {w for w in a if any(n <= m and e <= abs(X(m, w) - Z(w)) for m in nat)} in M = L.event_ex(sg, c1)
    am: all(A(n) in M for n in nat) = an
    for n in nat:
        for w in a:
            if w in A(Suc(n)):
                i1: w in A(Suc(n))
                i2: any(Suc(n) <= m and e <= abs(X(m, w) - Z(w)) for m in nat) = by(L.member_collect, i1)
                m, hm = choose(i2)
                nm: n <= m = arith(L.conjD1(hm))
                both: n <= m and e <= abs(X(m, w) - Z(w)) = by(auto, nm, L.conjD2(hm))
                i3: any(n <= m1 and e <= abs(X(m1, w) - Z(w)) for m1 in nat) = by(both, witness=m)
                i4: w in A(n) = by(L.member_collect, i3)
                d1: implies(w in A(Suc(n)), w in A(n)) = by(auto, i4)
            else:
                i5: ~(w in A(Suc(n)))
                d1: implies(w in A(Suc(n)), w in A(n)) = by(auto, i5)
            dec: implies(w in A(Suc(n)), w in A(n)) = d1

    for w in a:
        cc: (w in {w for w in a if all(w in A(n) for n in nat)}) == all(w in A(n) for n in nat) = L.member_collect
    lm: seq_lim(lambda n: P(A(n)), P({w for w in a if all(w in A(n) for n in nat)})) = L.prob_decreasing(sp, am, dec, cc)
    for n in nat:
        am1: A(n) in M = an
        am2: {w for w in a if w in A(n)} in M = L.event_member(am1)
    cin: {w for w in a if all(w in A(n) for n in nat)} in M = L.event_all(sg, am2)
    conv_compl: {w for w in a if ~(w in {w for w in a if seq_lim(lambda n: X(n, w), Z(w))})} in M = L.event_not(sg, L.event_member(cm))
    pc: P({w for w in a if ~(w in {w for w in a if seq_lim(lambda n: X(n, w), Z(w))})}) == 1 - P({w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) = L.prob_compl(sp, cm)
    pz: P({w for w in a if ~(w in {w for w in a if seq_lim(lambda n: X(n, w), Z(w))})}) == 0 = linarith(pc, hae)
    for w in a:
        if w in {w for w in a if all(w in A(n) for n in nat)}:
            j1: w in {w for w in a if all(w in A(n) for n in nat)}
            j2: all(w in A(n) for n in nat) = by(L.member_collect, j1)
            if seq_lim(lambda n: X(n, w), Z(w)):
                lm1: seq_lim(lambda n: X(n, w), Z(w))
                ld: all(implies(0 < t, any(all(implies(N <= n, abs(X(n, w) - Z(w)) < t) for n in nat) for N in nat)) for t in real) = by(L.seq_lim_def, lm1)
                ex: any(all(implies(N <= n, abs(X(n, w) - Z(w)) < e) for n in nat) for N in nat) = by(ld, he)
                N, hN = choose(ex)
                j3: w in A(N) = j2
                j4: any(N <= m and e <= abs(X(m, w) - Z(w)) for m in nat) = by(L.member_collect, j3)
                m, hm = choose(j4)
                m1: N <= m = L.conjD1(hm)
                j5: abs(X(m, w) - Z(w)) < e = by(hN, m1)
                bad: False = linarith(j5, L.conjD2(hm))
                ns: ~seq_lim(lambda n: X(n, w), Z(w)) = by(auto, bad)
            else:
                ns: ~seq_lim(lambda n: X(n, w), Z(w))
            mc: (w in {w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) == seq_lim(lambda n: X(n, w), Z(w)) = L.member_collect
            nw: ~(w in {w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) = by(mc, ns)
            mc2: w in {w for w in a if ~(w in {w for w in a if seq_lim(lambda n: X(n, w), Z(w))})} = by(L.member_collect, nw)
            sub1: implies(w in {w for w in a if all(w in A(n) for n in nat)}, w in {w for w in a if ~(w in {w for w in a if seq_lim(lambda n: X(n, w), Z(w))})}) = by(auto, mc2)
        else:
            out: ~(w in {w for w in a if all(w in A(n) for n in nat)})
            sub1: implies(w in {w for w in a if all(w in A(n) for n in nat)}, w in {w for w in a if ~(w in {w for w in a if seq_lim(lambda n: X(n, w), Z(w))})}) = by(auto, out)
        sub: implies(w in {w for w in a if all(w in A(n) for n in nat)}, w in {w for w in a if ~(w in {w for w in a if seq_lim(lambda n: X(n, w), Z(w))})}) = sub1
    p0: P({w for w in a if all(w in A(n) for n in nat)}) == 0 = L.prob_null_below(sp, cin, conv_compl, pz, sub)
    lm0: seq_lim(lambda n: P(A(n)), 0) = by(lm, p0)
    for n in nat:
        ab: A(n) in M = an
        bb: {w for w in a if e <= abs(X(n, w) - Z(w))} in M = ev
        for w in a:
            if w in {w for w in a if e <= abs(X(n, w) - Z(w))}:
                k1: w in {w for w in a if e <= abs(X(n, w) - Z(w))}
                k2: e <= abs(X(n, w) - Z(w)) = by(L.member_collect, k1)
                nn: n <= n = arith
                both: n <= n and e <= abs(X(n, w) - Z(w)) = by(auto, nn, k2)
                k3: any(n <= m and e <= abs(X(m, w) - Z(w)) for m in nat) = by(both, witness=n)
                k4: w in A(n) = by(L.member_collect, k3)
                h1: implies(w in {w for w in a if e <= abs(X(n, w) - Z(w))}, w in A(n)) = by(auto, k4)
            else:
                k5: ~(w in {w for w in a if e <= abs(X(n, w) - Z(w))})
                h1: implies(w in {w for w in a if e <= abs(X(n, w) - Z(w))}, w in A(n)) = by(auto, k5)
            h2: implies(w in {w for w in a if e <= abs(X(n, w) - Z(w))}, w in A(n)) = h1
        le: P({w for w in a if e <= abs(X(n, w) - Z(w))}) <= P(A(n)) = L.prob_mono(sp, bb, ab, h2)
        pn: 0 <= P({w for w in a if e <= abs(X(n, w) - Z(w))}) = L.prob_nonneg(sp, bb)
        pa: 0 <= P(A(n)) = L.prob_nonneg(sp, ab)
        lo: -(P(A(n))) <= P({w for w in a if e <= abs(X(n, w) - Z(w))}) - 0 = linarith(pn, pa)
        hi: P({w for w in a if e <= abs(X(n, w) - Z(w))}) - 0 <= P(A(n)) = linarith(le)
        dist: abs(P({w for w in a if e <= abs(X(n, w) - Z(w))}) - 0) <= P(A(n)) = by(L.real_abs_bounds, lo, hi)
    return L.cexp_squeeze(dist, lm0)


@theorem(theory='martingale_l2')
def ml2_index_ge(r: Fn[nat, nat], k: nat):
    h = given(all(r(j) < r(Suc(j)) for j in nat))
    show(k <= r(k))
    z: 0 <= r(0) = arith
    for j in nat:
        inc: r(j) < r(Suc(j)) = h
        if j <= r(j):
            a_: j <= r(j)
            b_: Suc(j) <= r(Suc(j)) = arith(a_, inc)
            st1: implies(j <= r(j), Suc(j) <= r(Suc(j))) = by(auto, b_)
        else:
            na: ~(j <= r(j))
            st1: implies(j <= r(j), Suc(j) <= r(Suc(j))) = by(auto, na)
        st: implies(j <= r(j), Suc(j) <= r(Suc(j))) = st1
    return L.nat_induct(z, st, P=lambda j: j <= r(j), x=k)


@theorem(theory='martingale_l2')
def ml2_late(Q: Fn[nat, bool], N: nat, k: nat):
    h, le = given(~any(N <= n and Q(n) for n in nat), N <= k)
    show(~Q(k))
    if Q(k):
        q: Q(k)
        both: N <= k and Q(k) = by(auto, le, q)
        ex: any(N <= n and Q(n) for n in nat) = by(both, witness=k)
        bad: False = by(auto, ex, h)
        nq: ~Q(k) = by(auto, bad)
    else:
        nq: ~Q(k)
    return nq


@theorem(theory='martingale_l2')
def ml2_delta_sum(n: nat):
    "The sum of 1/(k+1) - 1/(k+2) is 1 - 1/(n+1)."
    show(psum(lambda k: 1 / (real(k) + 1) - 1 / (real(k) + 2), n) == 1 - 1 / (real(n) + 1))
    match n:
        case 0:
            a0: psum(lambda k: 1 / (real(k) + 1) - 1 / (real(k) + 2), 0) == 0 = L.psum_def_1
            n00: nat(0) == 0 = auto
            z: real(nat(0)) == 0 = L.cexp_of_nat_0(n00)
            b0: 1 / (real(nat(0)) + 1) == 1 / (0 + 1) = by(z)
            b1: real(1) / (0 + 1) == 1 = arith
            b2: 1 / (real(nat(0)) + 1) == 1 = linarith(b0, b1)
            r0: psum(lambda k: 1 / (real(k) + 1) - 1 / (real(k) + 2), nat(0)) == 1 - 1 / (real(nat(0)) + 1) = linarith(a0, b2)
            return r0
        case Suc(j):
            ih: psum(lambda k: 1 / (real(k) + 1) - 1 / (real(k) + 2), j) == 1 - 1 / (real(j) + 1) = ml2_delta_sum(j)
            st: psum(lambda k: 1 / (real(k) + 1) - 1 / (real(k) + 2), Suc(j)) == psum(lambda k: 1 / (real(k) + 1) - 1 / (real(k) + 2), j) + (1 / (real(j) + 1) - 1 / (real(j) + 2)) = L.psum_def_2
            sj: real(Suc(j)) == real(j) + 1 = L.real_of_nat_suc
            e1: real(Suc(j)) + 1 == real(j) + 2 = linarith(sj)
            e2: 1 / (real(Suc(j)) + 1) == 1 / (real(j) + 2) = by(e1)
            r: psum(lambda k: 1 / (real(k) + 1) - 1 / (real(k) + 2), Suc(j)) == 1 - 1 / (real(Suc(j)) + 1) = linarith(st, ih, e2)
            sk: Suc(j) == j + 1 = linarith
            fin: psum(lambda k: 1 / (real(k) + 1) - 1 / (real(k) + 2), j + 1) == 1 - 1 / (real(j + 1) + 1) = by(sk, r)
            return fin


@theorem(theory='martingale_l2')
def ml2_prob_subsequence(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], Z: Fn[a, real]):
    "Redig, Proposition 5.1 d: convergence in probability gives an almost surely convergent subsequence."
    sp, rx, rz, hp = given(prob_space(M, P), all(random_var(M, X(n)) for n in nat), random_var(M, Z),
        all(implies(0 < e, seq_lim(lambda n: P({w for w in a if e <= abs(X(n, w) - Z(w))}), 0)) for e in real))
    show(any(all(r(k) < r(Suc(k)) for k in nat) and (P({w for w in a if seq_lim(lambda k: X(r(k), w), Z(w))}) == 1) for r in natfuns))
    sg = L.prob_space_sigma(sp)

    def D(k: nat):
        return 1 / (real(k) + 1) - 1 / (real(k) + 2)

    for k in nat:
        nk: 0 <= real(k) = L.real_pos(n=k)
        p1: 0 < real(k) + 1 = linarith(nk)
        p2: 0 < real(k) + 2 = linarith(nk)
        i1: 0 < 1 / (real(k) + 1) = L.cexp_pos_div(p1)
        i2: 0 < 1 / (real(k) + 2) = L.cexp_pos_div(p2)
        n1: ~(real(k) + 1 == 0) = arith(p1)
        n2: ~(real(k) + 2 == 0) = arith(p2)
        m1: 1 / (real(k) + 1) * (real(k) + 1) == 1 = L.real_div_rmul(n1)
        m2: 1 / (real(k) + 2) * (real(k) + 2) == 1 = L.real_div_rmul(n2)
        d1: 1 / (real(k) + 1) * (1 / (real(k) + 2)) * (real(k) + 2) == 1 / (real(k) + 1) * (1 / (real(k) + 2) * (real(k) + 2)) = ring
        d2: 1 / (real(k) + 1) * (1 / (real(k) + 2) * (real(k) + 2)) == 1 / (real(k) + 1) * 1 = by(m2)
        d3: 1 / (real(k) + 1) * (1 / (real(k) + 2)) * (real(k) + 1) == 1 / (real(k) + 2) * (1 / (real(k) + 1) * (real(k) + 1)) = ring
        d4: 1 / (real(k) + 2) * (1 / (real(k) + 1) * (real(k) + 1)) == 1 / (real(k) + 2) * 1 = by(m1)
        d5: 1 / (real(k) + 1) - 1 / (real(k) + 2) == 1 / (real(k) + 1) * (1 / (real(k) + 2)) * (real(k) + 2) - 1 / (real(k) + 1) * (1 / (real(k) + 2)) * (real(k) + 1) = linarith(d1, d2, d3, d4)
        d6: 1 / (real(k) + 1) * (1 / (real(k) + 2)) * (real(k) + 2) - 1 / (real(k) + 1) * (1 / (real(k) + 2)) * (real(k) + 1) == 1 / (real(k) + 1) * (1 / (real(k) + 2)) = ring
        dp: 0 < 1 / (real(k) + 1) * (1 / (real(k) + 2)) = L.real_lt_mul(i1, i2)
        dpos: 0 < D(k) = linarith(d5, d6, dp)
        sl: seq_lim(lambda n: P({w for w in a if 1 / (real(k) + 1) <= abs(X(n, w) - Z(w))}), 0) = by(hp, i1)
        ld: all(implies(0 < t, any(all(implies(N <= n, abs(P({w for w in a if 1 / (real(k) + 1) <= abs(X(n, w) - Z(w))}) - 0) < t) for n in nat) for N in nat)) for t in real) = by(L.seq_lim_def, sl)
        ex: any(all(implies(N <= n, abs(P({w for w in a if 1 / (real(k) + 1) <= abs(X(n, w) - Z(w))}) - 0) < D(k)) for n in nat) for N in nat) = by(ld, dpos)
    for k in nat:
        ex2: any(all(implies(N <= n, abs(P({w for w in a if 1 / (real(k) + 1) <= abs(X(n, w) - Z(w))}) - 0) < 1 / (real(k) + 1) - 1 / (real(k) + 2)) for n in nat) for N in nat) = ex
    ch: any(all(r(k) < r(Suc(k)) and abs(P({w for w in a if 1 / (real(k) + 1) <= abs(X(r(k), w) - Z(w))}) - 0) < 1 / (real(k) + 1) - 1 / (real(k) + 2) for k in nat) for r in natfuns) = L.ml2_increasing_choice(ex2, P=lambda k, n: abs(P({w for w in a if 1 / (real(k) + 1) <= abs(X(n, w) - Z(w))}) - 0) < 1 / (real(k) + 1) - 1 / (real(k) + 2))
    r, hr = choose(ch)

    def A(k: nat):
        return {w for w in a if 1 / (real(k) + 1) <= abs(X(r(k), w) - Z(w))}

    for k in nat:
        b1: r(k) < r(Suc(k)) and abs(P({w for w in a if 1 / (real(k) + 1) <= abs(X(r(k), w) - Z(w))}) - 0) < 1 / (real(k) + 1) - 1 / (real(k) + 2) = hr
        inc: r(k) < r(Suc(k)) = L.conjD1(b1)
        cl: abs(P({w for w in a if 1 / (real(k) + 1) <= abs(X(r(k), w) - Z(w))}) - 0) < 1 / (real(k) + 1) - 1 / (real(k) + 2) = L.conjD2(b1)
        rxm: random_var(M, X(r(k))) = rx
        rd: random_var(M, lambda w: X(r(k), w) - Z(w)) = L.rv_sub(sg, rxm, rz)
        ra: random_var(M, lambda w: abs(X(r(k), w) - Z(w))) = L.rv_abs(sg, rd)
        am: A(k) in M = L.rv_ge(sg, ra)
        ab: -(1 / (real(k) + 1) - 1 / (real(k) + 2)) < P(A(k)) - 0 and P(A(k)) - 0 < 1 / (real(k) + 1) - 1 / (real(k) + 2) = by(L.real_abs_lt, cl)
        le: P(A(k)) <= 1 / (real(k) + 1) - 1 / (real(k) + 2) = linarith(L.conjD2(ab))
    incs: all(r(k) < r(Suc(k)) for k in nat) = inc
    for n in nat:
        sm: psum(lambda i: P(A(i)), n) <= psum(lambda k: 1 / (real(k) + 1) - 1 / (real(k) + 2), n) = L.psum_mono(le, n=n)
        ds: psum(lambda k: 1 / (real(k) + 1) - 1 / (real(k) + 2), n) == 1 - 1 / (real(n) + 1) = L.ml2_delta_sum(n)
        nn: 0 <= real(n) = L.real_pos(n=n)
        np_: 0 < real(n) + 1 = linarith(nn)
        ip: 0 < 1 / (real(n) + 1) = L.cexp_pos_div(np_)
        bd: psum(lambda i: P(A(i)), n) <= 1 = linarith(sm, ds, ip)
    bc: P({w for w in a if all(any(N <= n and w in A(n) for n in nat) for N in nat)}) == 0 = L.borel_cantelli(sp, am, bd)
    for N in nat:
        for n in nat:
            am1: A(n) in M = am
            c0: {w for w in a if N <= n} in M = L.event_const(sg, c=(N <= n))
            am2: {w for w in a if w in A(n)} in M = L.event_member(am1)
            c1: {w for w in a if N <= n and w in A(n)} in M = L.event_and(sg, c0, am2)
        ex3: {w for w in a if any(N <= n and w in A(n) for n in nat)} in M = L.event_ex(sg, c1)
    bm: {w for w in a if all(any(N <= n and w in A(n) for n in nat) for N in nat)} in M = L.event_all(sg, ex3)
    lim_set: {w for w in a if seq_lim(lambda k: X(r(k), w), Z(w))} in M = L.event_seq_lim(sg, rxm, rz)
    comp: {w for w in a if ~(w in {w for w in a if all(any(N <= n and w in A(n) for n in nat) for N in nat)})} in M = L.event_not(sg, L.event_member(bm))
    pc: P({w for w in a if ~(w in {w for w in a if all(any(N <= n and w in A(n) for n in nat) for N in nat)})}) == 1 - P({w for w in a if all(any(N <= n and w in A(n) for n in nat) for N in nat)}) = L.prob_compl(sp, bm)
    for w in a:
        if w in {w for w in a if ~(w in {w for w in a if all(any(N <= n and w in A(n) for n in nat) for N in nat)})}:
            j1: w in {w for w in a if ~(w in {w for w in a if all(any(N <= n and w in A(n) for n in nat) for N in nat)})}
            j2: ~(w in {w for w in a if all(any(N <= n and w in A(n) for n in nat) for N in nat)}) = by(L.member_collect, j1)
            mc: (w in {w for w in a if all(any(N <= n and w in A(n) for n in nat) for N in nat)}) == all(any(N <= n and w in A(n) for n in nat) for N in nat) = L.member_collect
            j3: ~all(any(N <= n and w in A(n) for n in nat) for N in nat) = by(mc, j2)
            j4: any(~any(N <= n and w in A(n) for n in nat) for N in nat) = by(L.not_all, j3)
            N0, hN0 = choose(j4)
            for t in real:
                if 0 < t:
                    tp: 0 < t
                    l1: seq_lim(lambda k: 1 * (1 / (real(k) + 1)), 0) = L.ml2_inv_lim(c=1)
                    ld: all(implies(0 < t0, any(all(implies(N <= n, abs(1 * (1 / (real(n) + 1)) - 0) < t0) for n in nat) for N in nat)) for t0 in real) = by(L.seq_lim_def, l1)
                    ex4: any(all(implies(N <= n, abs(1 * (1 / (real(n) + 1)) - 0) < t) for n in nat) for N in nat) = by(ld, tp)
                    N1, hN1 = choose(ex4)
                    for k in nat:
                        if N0 + N1 <= k:
                            kk: N0 + N1 <= k
                            k0: N0 <= k = arith(kk)
                            k1: N1 <= k = arith(kk)
                            rk: k <= r(k) = L.ml2_index_ge(incs, k=k)
                            kr: N0 <= r(k) = arith(k0, rk)
                            out: ~(w in A(k)) = L.ml2_late(hN0, k0, Q=lambda n: w in A(n))
                            am3: (w in A(k)) == (1 / (real(k) + 1) <= abs(X(r(k), w) - Z(w))) = L.member_collect
                            nl: ~(1 / (real(k) + 1) <= abs(X(r(k), w) - Z(w))) = by(am3, out)
                            small: abs(1 * (1 / (real(k) + 1)) - 0) < t = by(hN1, k1)
                            sm2: -t < 1 * (1 / (real(k) + 1)) - 0 and 1 * (1 / (real(k) + 1)) - 0 < t = by(L.real_abs_lt, small)
                            one: 1 * (1 / (real(k) + 1)) == 1 / (real(k) + 1) = ring
                            fin: abs(X(r(k), w) - Z(w)) < t = linarith(nl, one, L.conjD2(sm2))
                            g1: implies(N0 + N1 <= k, abs(X(r(k), w) - Z(w)) < t) = by(auto, fin)
                        else:
                            no: ~(N0 + N1 <= k)
                            g1: implies(N0 + N1 <= k, abs(X(r(k), w) - Z(w)) < t) = by(auto, no)
                        g2: implies(N0 + N1 <= k, abs(X(r(k), w) - Z(w)) < t) = g1
                    al: all(implies(N0 + N1 <= k, abs(X(r(k), w) - Z(w)) < t) for k in nat) = g2
                    e1: any(all(implies(N <= k, abs(X(r(k), w) - Z(w)) < t) for k in nat) for N in nat) = by(al, witness=N0 + N1)
                    h1: implies(0 < t, any(all(implies(N <= k, abs(X(r(k), w) - Z(w)) < t) for k in nat) for N in nat)) = by(auto, e1)
                else:
                    nt: ~(0 < t)
                    h1: implies(0 < t, any(all(implies(N <= k, abs(X(r(k), w) - Z(w)) < t) for k in nat) for N in nat)) = by(auto, nt)
                h2: implies(0 < t, any(all(implies(N <= k, abs(X(r(k), w) - Z(w)) < t) for k in nat) for N in nat)) = h1
            lm: seq_lim(lambda k: X(r(k), w), Z(w)) = by(L.seq_lim_def, h2)
            mc2: (w in {w for w in a if seq_lim(lambda k: X(r(k), w), Z(w))}) == seq_lim(lambda k: X(r(k), w), Z(w)) = L.member_collect
            mm: w in {w for w in a if seq_lim(lambda k: X(r(k), w), Z(w))} = by(mc2, lm)
            s1: implies(w in {w for w in a if ~(w in {w for w in a if all(any(N <= n and w in A(n) for n in nat) for N in nat)})}, w in {w for w in a if seq_lim(lambda k: X(r(k), w), Z(w))}) = by(auto, mm)
        else:
            nj: ~(w in {w for w in a if ~(w in {w for w in a if all(any(N <= n and w in A(n) for n in nat) for N in nat)})})
            s1: implies(w in {w for w in a if ~(w in {w for w in a if all(any(N <= n and w in A(n) for n in nat) for N in nat)})}, w in {w for w in a if seq_lim(lambda k: X(r(k), w), Z(w))}) = by(auto, nj)
        sub: implies(w in {w for w in a if ~(w in {w for w in a if all(any(N <= n and w in A(n) for n in nat) for N in nat)})}, w in {w for w in a if seq_lim(lambda k: X(r(k), w), Z(w))}) = s1
    mono: P({w for w in a if ~(w in {w for w in a if all(any(N <= n and w in A(n) for n in nat) for N in nat)})}) <= P({w for w in a if seq_lim(lambda k: X(r(k), w), Z(w))}) = L.prob_mono(sp, comp, lim_set, sub)
    up: P({w for w in a if seq_lim(lambda k: X(r(k), w), Z(w))}) <= 1 = L.prob_le_1(sp, lim_set)
    one_: P({w for w in a if seq_lim(lambda k: X(r(k), w), Z(w))}) == 1 = linarith(mono, pc, bc, up)
    both: all(r(k) < r(Suc(k)) for k in nat) and (P({w for w in a if seq_lim(lambda k: X(r(k), w), Z(w))}) == 1) = by(auto, incs, one_)
    return by(both, witness=r)


@theorem(theory='martingale_l2')
def ml2_psum_le_count(u: Fn[nat, real], n: nat):
    h = given(all(u(i) <= 1 for i in nat))
    show(psum(u, n) <= real(n))
    match n:
        case 0:
            a0: psum(u, 0) == 0 = L.psum_def_1
            n00: nat(0) == 0 = auto
            z: real(nat(0)) == 0 = L.cexp_of_nat_0(n00)
            r0: psum(u, nat(0)) <= real(nat(0)) = linarith(a0, z)
            return r0
        case Suc(j):
            ih: psum(u, j) <= real(j) = ml2_psum_le_count(u, j)
            st: psum(u, Suc(j)) == psum(u, j) + u(j) = L.psum_def_2
            le: u(j) <= 1 = h
            sj: real(Suc(j)) == real(j) + 1 = L.real_of_nat_suc
            r: psum(u, Suc(j)) <= real(Suc(j)) = linarith(ih, st, le, sj)
            sk: Suc(j) == j + 1 = linarith
            fin: psum(u, j + 1) <= real(j + 1) = by(sk, r)
            return fin


@theorem(theory='martingale_l2')
def ml2_psum_shift(u: Fn[nat, real], N: nat, n: nat):
    show(psum(u, N + n) == psum(u, N) + psum(lambda i: u(N + i), n))
    match n:
        case 0:
            e0: N + nat(0) == N = arith
            a0: psum(lambda i: u(N + i), 0) == 0 = L.psum_def_1
            b0: psum(u, N + nat(0)) == psum(u, N) = by(e0)
            r0: psum(u, N + nat(0)) == psum(u, N) + psum(lambda i: u(N + i), nat(0)) = linarith(a0, b0)
            return r0
        case Suc(j):
            ih: psum(u, N + j) == psum(u, N) + psum(lambda i: u(N + i), j) = ml2_psum_shift(u, N, j)
            e1: N + Suc(j) == Suc(N + j) = arith
            st: psum(u, Suc(N + j)) == psum(u, N + j) + u(N + j) = L.psum_def_2
            st2: psum(lambda i: u(N + i), Suc(j)) == psum(lambda i: u(N + i), j) + u(N + j) = L.psum_def_2
            b1: psum(u, N + Suc(j)) == psum(u, Suc(N + j)) = by(e1)
            r: psum(u, N + Suc(j)) == psum(u, N) + psum(lambda i: u(N + i), Suc(j)) = linarith(b1, st, st2, ih)
            sk: Suc(j) == j + 1 = linarith
            fin: psum(u, N + (j + 1)) == psum(u, N) + psum(lambda i: u(N + i), j + 1) = by(sk, r)
            return fin


@theorem(theory='martingale_l2')
def ml2_pprod_exp(u: Fn[nat, real], n: nat):
    h = given(all(0 <= u(i) and u(i) <= 1 for i in nat))
    show(pprod(lambda i: 1 - u(i), n) <= exp(-(psum(u, n))) and 0 <= pprod(lambda i: 1 - u(i), n))
    match n:
        case 0:
            a0: psum(u, 0) == 0 = L.psum_def_1
            p0: pprod(lambda i: 1 - u(i), 0) == 1 = L.pprod_def_1
            x0: 1 + -(psum(u, 0)) <= exp(-(psum(u, 0))) = L.real_exp_le_x
            n00: nat(0) == 0 = auto
            b1: pprod(lambda i: 1 - u(i), nat(0)) <= exp(-(psum(u, nat(0)))) = linarith(p0, x0, a0)
            b2: 0 <= pprod(lambda i: 1 - u(i), nat(0)) = linarith(p0)
            r0: pprod(lambda i: 1 - u(i), nat(0)) <= exp(-(psum(u, nat(0)))) and 0 <= pprod(lambda i: 1 - u(i), nat(0)) = by(auto, b1, b2)
            return r0
        case Suc(j):
            ih: pprod(lambda i: 1 - u(i), j) <= exp(-(psum(u, j))) and 0 <= pprod(lambda i: 1 - u(i), j) = ml2_pprod_exp(u, j)
            i1: pprod(lambda i: 1 - u(i), j) <= exp(-(psum(u, j))) = L.conjD1(ih)
            i2: 0 <= pprod(lambda i: 1 - u(i), j) = L.conjD2(ih)
            uj: 0 <= u(j) and u(j) <= 1 = h
            u0: 0 <= u(j) = L.conjD1(uj)
            u1: u(j) <= 1 = L.conjD2(uj)
            v0: 0 <= 1 - u(j) = linarith(u1)
            x1: 1 + -(u(j)) <= exp(-(u(j))) = L.real_exp_le_x
            v1: 1 - u(j) <= exp(-(u(j))) = linarith(x1)
            st: pprod(lambda i: 1 - u(i), Suc(j)) == pprod(lambda i: 1 - u(i), j) * (1 - u(j)) = L.pprod_def_2
            sp: psum(u, Suc(j)) == psum(u, j) + u(j) = L.psum_def_2
            m: pprod(lambda i: 1 - u(i), j) * (1 - u(j)) <= exp(-(psum(u, j))) * exp(-(u(j))) = L.real_le_mul2(i2, i1, v0, v1)
            ea: exp(-(psum(u, j)) + -(u(j))) == exp(-(psum(u, j))) * exp(-(u(j))) = L.real_exp_add
            se: -(psum(u, Suc(j))) == -(psum(u, j)) + -(u(j)) = linarith(sp)
            eb: exp(-(psum(u, Suc(j)))) == exp(-(psum(u, j)) + -(u(j))) = by(se)
            b1: pprod(lambda i: 1 - u(i), Suc(j)) <= exp(-(psum(u, Suc(j)))) = linarith(st, m, ea, eb)
            nn: 0 <= pprod(lambda i: 1 - u(i), j) * (1 - u(j)) = L.real_le_mul(i2, v0)
            b2: 0 <= pprod(lambda i: 1 - u(i), Suc(j)) = linarith(st, nn)
            r: pprod(lambda i: 1 - u(i), Suc(j)) <= exp(-(psum(u, Suc(j)))) and 0 <= pprod(lambda i: 1 - u(i), Suc(j)) = by(auto, b1, b2)
            sk: Suc(j) == j + 1 = linarith
            fin: pprod(lambda i: 1 - u(i), j + 1) <= exp(-(psum(u, j + 1))) and 0 <= pprod(lambda i: 1 - u(i), j + 1) = by(sk, r)
            return fin


@theorem(theory='martingale_l2')
def ml2_borel_cantelli_second(M: Set[Set[a]], P: Fn[Set[a], real], A: Fn[nat, Set[a]]):
    "Redig, Lemma 5.1 b: the second Borel-Cantelli lemma, for events with a product formula."
    sp, am, ind, div = given(prob_space(M, P), all(A(n) in M for n in nat),
        all(all(P({w for w in a if all(implies(i < n, ~(w in A(N + i))) for i in nat)}) == pprod(lambda i: 1 - P(A(N + i)), n) for n in nat) for N in nat),
        all(any(b < psum(lambda i: P(A(i)), n) for n in nat) for b in real))
    show(P({w for w in a if all(any(N <= n and w in A(n) for n in nat) for N in nat)}) == 1)
    sg = L.prob_space_sigma(sp)
    for n in nat:
        am1: A(n) in M = am
        am2: {w for w in a if w in A(n)} in M = L.event_member(am1)
        am3: {w for w in a if ~(w in A(n))} in M = L.event_not(sg, am2)
        pb: P(A(n)) <= 1 = L.prob_le_1(sp, am1)
        pn: 0 <= P(A(n)) = L.prob_nonneg(sp, am1)

    def C(N: nat):
        return {w for w in a if all(~(w in A(N + i)) for i in nat)}

    for N in nat:
        for i in nat:
            x1: {w for w in a if ~(w in A(N + i))} in M = am3
        cm: {w for w in a if all(~(w in A(N + i)) for i in nat)} in M = L.event_all(sg, x1)
        pc0: 0 <= P(C(N)) = L.prob_nonneg(sp, cm)
        if 0 < P(C(N)):
            pos: 0 < P(C(N))
            c_: 0 < 1 / P(C(N)) = L.cexp_pos_div(pos)
            dv: any(real(N) + 1 / P(C(N)) < psum(lambda i: P(A(i)), n) for n in nat) = div
            n, hn = choose(dv)
            if n <= N:
                nle: n <= N
                c1: psum(lambda i: P(A(i)), n) <= real(n) = L.ml2_psum_le_count(pb)
                c2: real(n) <= real(N) = by(L.real_of_nat_le, nle)
                bad: False = linarith(hn, c1, c2, c_)
                big: N < n = by(auto, bad)
            else:
                nnle: ~(n <= N)
                big: N < n = arith(nnle)
            less: any(n == N + Suc(d) for d in nat) = by(L.less_exist, big)
            d, hd = choose(less)
            sh: psum(lambda i: P(A(i)), N + Suc(d)) == psum(lambda i: P(A(i)), N) + psum(lambda i: P(A(N + i)), Suc(d)) = L.ml2_psum_shift
            le_n: psum(lambda i: P(A(i)), N) <= real(N) = L.ml2_psum_le_count(pb)
            nn_: psum(lambda i: P(A(i)), n) == psum(lambda i: P(A(i)), N + Suc(d)) = by(hd)
            q_: 1 / P(C(N)) < psum(lambda i: P(A(N + i)), Suc(d)) = linarith(hn, nn_, sh, le_n)
            for i in nat:
                pn1: 0 <= P(A(N + i)) = pn
                pb1: P(A(N + i)) <= 1 = pb
                bnd: 0 <= P(A(N + i)) and P(A(N + i)) <= 1 = by(auto, pn1, pb1)
            pe: pprod(lambda i: 1 - P(A(N + i)), Suc(d)) <= exp(-(psum(lambda i: P(A(N + i)), Suc(d)))) and 0 <= pprod(lambda i: 1 - P(A(N + i)), Suc(d)) = L.ml2_pprod_exp(bnd)
            pe1: pprod(lambda i: 1 - P(A(N + i)), Suc(d)) <= exp(-(psum(lambda i: P(A(N + i)), Suc(d)))) = L.conjD1(pe)
            iv: P({w for w in a if all(implies(i < Suc(d), ~(w in A(N + i))) for i in nat)}) == pprod(lambda i: 1 - P(A(N + i)), Suc(d)) = ind
            for i in nat:
                y0: {w for w in a if i < Suc(d)} in M = L.event_const(sg, c=(i < Suc(d)))
                y1: {w for w in a if ~(i < Suc(d))} in M = L.event_not(sg, y0)
                y2: {w for w in a if ~(w in A(N + i))} in M = am3
                y3: {w for w in a if ~(i < Suc(d)) or ~(w in A(N + i))} in M = L.event_or(sg, y1, y2)
                for w in a:
                    eq: (~(i < Suc(d)) or ~(w in A(N + i))) == implies(i < Suc(d), ~(w in A(N + i))) = auto
                y4: {w for w in a if implies(i < Suc(d), ~(w in A(N + i)))} in M = L.event_same(y3, eq)
            fm: {w for w in a if all(implies(i < Suc(d), ~(w in A(N + i))) for i in nat)} in M = L.event_all(sg, y4)
            for w in a:
                if w in C(N):
                    k1: w in C(N)
                    k2: all(~(w in A(N + i)) for i in nat) = by(L.member_collect, k1)
                    for i in nat:
                        k3: ~(w in A(N + i)) = k2
                        k4: implies(i < Suc(d), ~(w in A(N + i))) = by(auto, k3)
                    k5: w in {w for w in a if all(implies(i < Suc(d), ~(w in A(N + i))) for i in nat)} = by(L.member_collect, k4)
                    g1: implies(w in C(N), w in {w for w in a if all(implies(i < Suc(d), ~(w in A(N + i))) for i in nat)}) = by(auto, k5)
                else:
                    no: ~(w in C(N))
                    g1: implies(w in C(N), w in {w for w in a if all(implies(i < Suc(d), ~(w in A(N + i))) for i in nat)}) = by(auto, no)
                sub: implies(w in C(N), w in {w for w in a if all(implies(i < Suc(d), ~(w in A(N + i))) for i in nat)}) = g1
            mo: P(C(N)) <= P({w for w in a if all(implies(i < Suc(d), ~(w in A(N + i))) for i in nat)}) = L.prob_mono(sp, cm, fm, sub)
            le_e: P(C(N)) <= exp(-(psum(lambda i: P(A(N + i)), Suc(d)))) = linarith(mo, iv, pe1)
            ex1: 1 + psum(lambda i: P(A(N + i)), Suc(d)) <= exp(psum(lambda i: P(A(N + i)), Suc(d))) = L.real_exp_le_x
            qpos: 0 <= 1 + psum(lambda i: P(A(N + i)), Suc(d)) = linarith(q_, c_)
            m2: P(C(N)) * (1 + psum(lambda i: P(A(N + i)), Suc(d))) <= exp(-(psum(lambda i: P(A(N + i)), Suc(d)))) * exp(psum(lambda i: P(A(N + i)), Suc(d))) = L.real_le_mul2(pc0, le_e, qpos, ex1)
            em: exp(psum(lambda i: P(A(N + i)), Suc(d))) * exp(-(psum(lambda i: P(A(N + i)), Suc(d)))) == 1 = L.real_exp_neg_mul
            sw: exp(-(psum(lambda i: P(A(N + i)), Suc(d)))) * exp(psum(lambda i: P(A(N + i)), Suc(d))) == exp(psum(lambda i: P(A(N + i)), Suc(d))) * exp(-(psum(lambda i: P(A(N + i)), Suc(d)))) = ring
            ne_: ~(P(C(N)) == 0) = arith(pos)
            one1: 1 / P(C(N)) * P(C(N)) == 1 = L.real_div_rmul(ne_)
            gap: 0 < psum(lambda i: P(A(N + i)), Suc(d)) - 1 / P(C(N)) = linarith(q_)
            g2: 0 < P(C(N)) * (psum(lambda i: P(A(N + i)), Suc(d)) - 1 / P(C(N))) = L.real_lt_mul(pos, gap)
            g3: P(C(N)) * (psum(lambda i: P(A(N + i)), Suc(d)) - 1 / P(C(N))) == P(C(N)) * psum(lambda i: P(A(N + i)), Suc(d)) - 1 / P(C(N)) * P(C(N)) = ring
            g4: P(C(N)) * (1 + psum(lambda i: P(A(N + i)), Suc(d))) == P(C(N)) + P(C(N)) * psum(lambda i: P(A(N + i)), Suc(d)) = ring
            contra: False = linarith(m2, em, sw, one1, g2, g3, g4, pos)
            z1: P(C(N)) == 0 = by(auto, contra)
        else:
            np0: ~(0 < P(C(N)))
            z1: P(C(N)) == 0 = linarith(np0, pc0)
        cz: P(C(N)) == 0 = z1
        cmem: C(N) in M = cm
    for w in a:
        mb: (w in {w for w in a if any(w in C(N) for N in nat)}) == any(w in C(N) for N in nat) = L.member_collect
    for N in nat:
        cm2: C(N) in M = cmem
        cm3: {w for w in a if w in C(N)} in M = L.event_member(cm2)
    nb: {w for w in a if any(w in C(N) for N in nat)} in M = L.event_ex(sg, cm3)
    bz: P({w for w in a if any(w in C(N) for N in nat)}) == 0 = L.prob_null_union(sp, cmem, cz, mb)
    pc: P({w for w in a if ~(w in {w for w in a if any(w in C(N) for N in nat)})}) == 1 - P({w for w in a if any(w in C(N) for N in nat)}) = L.prob_compl(sp, nb)
    for w in a:
        mc: (w in {w for w in a if any(w in C(N) for N in nat)}) == any(w in C(N) for N in nat) = mb
        for N in nat:
            mC: (w in C(N)) == all(~(w in A(N + i)) for i in nat) = L.member_collect
            if all(~(w in A(N + i)) for i in nat):
                al: all(~(w in A(N + i)) for i in nat)
                if any(N <= n and w in A(n) for n in nat):
                    ex: any(N <= n and w in A(n) for n in nat)
                    n, hn = choose(ex)
                    le: N <= n = L.conjD1(hn)
                    ins: w in A(n) = L.conjD2(hn)
                    less: any(n == N + d for d in nat) = by(L.less_eq_exist, le)
                    d, hd = choose(less)
                    nin: ~(w in A(N + d)) = al
                    in2: w in A(N + d) = by(hd, ins)
                    bad: False = by(auto, nin, in2)
                    k1: ~any(N <= n0 and w in A(n0) for n0 in nat) = by(auto, bad)
                else:
                    nex: ~any(N <= n and w in A(n) for n in nat)
                    k1: ~any(N <= n0 and w in A(n0) for n0 in nat) = by(auto, nex)
                p1: implies(all(~(w in A(N + i)) for i in nat), ~any(N <= n0 and w in A(n0) for n0 in nat)) = by(auto, k1)
            else:
                na: ~all(~(w in A(N + i)) for i in nat)
                p1: implies(all(~(w in A(N + i)) for i in nat), ~any(N <= n0 and w in A(n0) for n0 in nat)) = by(auto, na)
            fwd: implies(all(~(w in A(N + i)) for i in nat), ~any(N <= n0 and w in A(n0) for n0 in nat)) = p1
            if ~any(N <= n0 and w in A(n0) for n0 in nat):
                no: ~any(N <= n0 and w in A(n0) for n0 in nat)
                for i in nat:
                    nle: N <= N + i = arith
                    nw: ~(w in A(N + i)) = L.ml2_late(no, nle, Q=lambda n: w in A(n))
                al2: all(~(w in A(N + i)) for i in nat) = nw
                p2: implies(~any(N <= n0 and w in A(n0) for n0 in nat), all(~(w in A(N + i)) for i in nat)) = by(auto, al2)
            else:
                yes: ~(~any(N <= n0 and w in A(n0) for n0 in nat))
                p2: implies(~any(N <= n0 and w in A(n0) for n0 in nat), all(~(w in A(N + i)) for i in nat)) = by(auto, yes)
            bwd: implies(~any(N <= n0 and w in A(n0) for n0 in nat), all(~(w in A(N + i)) for i in nat)) = p2
            iff: (w in C(N)) == ~any(N <= n0 and w in A(n0) for n0 in nat) = by(auto, mC, fwd, bwd)
        x1: any(w in C(N) for N in nat) == any(~any(N <= n0 and w in A(n0) for n0 in nat) for N in nat) = by(iff)
        x3: (~any(~any(N <= n0 and w in A(n0) for n0 in nat) for N in nat)) == all(~(~any(N <= n0 and w in A(n0) for n0 in nat)) for N in nat) = L.not_exists
        for N in nat:
            x4: (~(~any(N <= n0 and w in A(n0) for n0 in nat))) == any(N <= n0 and w in A(n0) for n0 in nat) = L.double_neg
        x5: all(~(~any(N <= n0 and w in A(n0) for n0 in nat)) for N in nat) == all(any(N <= n0 and w in A(n0) for n0 in nat) for N in nat) = by(x4)
        x2: (~any(w in C(N) for N in nat)) == all(any(N <= n0 and w in A(n0) for n0 in nat) for N in nat) = by(x1, x3, x5)
        fin: (~(w in {w for w in a if any(w in C(N) for N in nat)})) == all(any(N <= n0 and w in A(n0) for n0 in nat) for N in nat) = by(mc, x2)
    se: {w for w in a if ~(w in {w for w in a if any(w in C(N) for N in nat)})} == {w for w in a if all(any(N <= n0 and w in A(n0) for n0 in nat) for N in nat)} = L.ml2_set_eq(fin)
    pe: P({w for w in a if ~(w in {w for w in a if any(w in C(N) for N in nat)})}) == P({w for w in a if all(any(N <= n0 and w in A(n0) for n0 in nat) for N in nat)}) = by(se)
    r: P({w for w in a if all(any(N <= n and w in A(n) for n in nat) for N in nat)}) == 1 = linarith(pe, pc, bz)
    return r


@theorem(theory='martingale_l2')
def ml2_rv_psum_below(M: Set[Set[a]], X: Fn[nat, a, real], n: nat):
    s, h = given(sigma_algebra(M), all(implies(i < n, random_var(M, X(i))) for i in nat))
    show(random_var(M, lambda w: psum(lambda i: X(i, w), n)))
    for i in nat:
        if i < n:
            lt: i < n
            a1: random_var(M, X(i)) = by(h, lt)
            for c in real:
                ev: {w for w in a if X(i, w) <= c} in M = L.rv_le(s, a1, c=c)
                for w in a:
                    e1: (X(i, w) if i < n else 0) == X(i, w) = L.if_P(lt)
                    eq: (X(i, w) <= c) == ((X(i, w) if i < n else 0) <= c) = by(e1)
                ev2: {w for w in a if (X(i, w) if i < n else 0) <= c} in M = L.event_same(ev, eq)
            z: random_var(M, lambda w: X(i, w) if i < n else 0) = by(L.random_var_def, s, ev2)
        else:
            nl: ~(i < n)
            for c in real:
                ev0: {w for w in a if real(0) <= c} in M = L.event_const(s, c=(real(0) <= c))
                for w in a:
                    e2: (X(i, w) if i < n else 0) == 0 = L.if_not_P(nl)
                    eq0: (real(0) <= c) == ((X(i, w) if i < n else 0) <= c) = by(e2)
                ev3: {w for w in a if (X(i, w) if i < n else 0) <= c} in M = L.event_same(ev0, eq0)
            z: random_var(M, lambda w: X(i, w) if i < n else 0) = by(L.random_var_def, s, ev3)
        z2: random_var(M, lambda w: X(i, w) if i < n else 0) = z
    all_: random_var(M, lambda w: psum(lambda i: X(i, w) if i < n else 0, n)) = L.rv_psum(s, z2, n=n)
    for w in a:
        for i in nat:
            if i < n:
                lt: i < n
                v: (X(i, w) if i < n else 0) == X(i, w) = L.if_P(lt)
                g1: implies(i < n, (X(i, w) if i < n else 0) == X(i, w)) = by(auto, v)
            else:
                nl: ~(i < n)
                g1: implies(i < n, (X(i, w) if i < n else 0) == X(i, w)) = by(auto, nl)
            g2: implies(i < n, (X(i, w) if i < n else 0) == X(i, w)) = g1
        pc: psum(lambda i: X(i, w) if i < n else 0, n) == psum(lambda i: X(i, w), n) = by(L.psum_cong, g2)
    return by(all_, pc)


@theorem(theory='martingale_l2')
def ml2_known(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[a, real], n: nat, p: real):
    "What is known at time n is its own conditional expectation."
    f, rx, ex = given(filtration(M, F), random_var(F(n), X), has_expect(M, P, X, p))
    show(has_cond_expect(M, M, P, F(n), X, X))
    s: sigma_algebra(F(n)) = L.filtration_sigma(f)
    for A in sets:
        for r in real:
            if A in F(n) and has_expect(M, P, lambda w: X(w) if w in A else 0, r):
                both: A in F(n) and has_expect(M, P, lambda w: X(w) if w in A else 0, r)
                g1: has_expect(M, P, lambda w: X(w) if w in A else 0, r) = L.conjD2(both)
                st: implies(A in F(n) and has_expect(M, P, lambda w: X(w) if w in A else 0, r), has_expect(M, P, lambda w: X(w) if w in A else 0, r)) = by(auto, g1)
            else:
                no: ~(A in F(n) and has_expect(M, P, lambda w: X(w) if w in A else 0, r))
                st: implies(A in F(n) and has_expect(M, P, lambda w: X(w) if w in A else 0, r), has_expect(M, P, lambda w: X(w) if w in A else 0, r)) = by(auto, no)
            st2: implies(A in F(n), implies(has_expect(M, P, lambda w: X(w) if w in A else 0, r), has_expect(M, P, lambda w: X(w) if w in A else 0, r))) = by(auto, st)
    for A in sets:
        if A in F(n):
            in_: A in F(n)
            sm: A in M = L.filtration_sub(f, in_)
            g2: implies(A in F(n), A in M) = by(auto, sm)
        else:
            out_: ~(A in F(n))
            g2: implies(A in F(n), A in M) = by(auto, out_)
        sub: implies(A in F(n), A in M) = g2
    return L.cond_expect_of_expect(ex, ex, s, sub, rx, st2)


@theorem(theory='martingale_l2')
def ml2_martingale_of_differences(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], D: Fn[nat, a, real]):
    "A sum of differences, each with conditional expectation 0 given the past, is a martingale."
    sp, f, rd, ex, ce = given(prob_space(M, P), filtration(M, F), all(random_var(F(Suc(i)), D(i)) for i in nat),
        all(any(has_expect(M, P, D(i), r) for r in real) for i in nat), all(has_cond_expect(M, M, P, F(i), D(i), lambda w: real(0)) for i in nat))
    show(martingale(M, P, F, lambda n, w: psum(lambda i: D(i, w), n)))
    for n in nat:
        s: sigma_algebra(F(n)) = L.filtration_sigma(f)
        for i in nat:
            if i < n:
                lt: i < n
                le: Suc(i) <= n = arith(lt)
                for c in real:
                    di: random_var(F(Suc(i)), D(i)) = rd
                    s1: sigma_algebra(F(Suc(i))) = L.filtration_sigma(f)
                    ev: {w for w in a if D(i, w) <= c} in F(Suc(i)) = L.rv_le(s1, di, c=c)
                    ev2: {w for w in a if D(i, w) <= c} in F(n) = L.filtration_later(f, ev, le)
                ri: random_var(F(n), D(i)) = by(L.random_var_def, s, ev2)
                st: implies(i < n, random_var(F(n), D(i))) = by(auto, ri)
            else:
                nl: ~(i < n)
                st: implies(i < n, random_var(F(n), D(i))) = by(auto, nl)
            st2: implies(i < n, random_var(F(n), D(i))) = st
        dd: all(implies(i < n, random_var(F(n), D(i))) for i in nat) = st2
        rv: random_var(F(n), lambda w: psum(lambda i: D(i, w), n)) = L.ml2_rv_psum_below(s, dd)
    for i in nat:
        x_: any(has_expect(M, P, D(i), r) for r in real) = ex
    sk: any(all(has_expect(M, P, D(i), e(i)) for i in nat) for e in coeffs) = by(L.skolem_thm, x_)
    e, he = choose(sk)
    for n in nat:
        h1: has_expect(M, P, lambda w: psum(lambda i: D(i, w), n), psum(e, n)) = L.expect_psum(sp, he, n=n)
        h2: any(has_expect(M, P, lambda w: psum(lambda i: D(i, w), n), r) for r in real) = by(h1, witness=psum(e, n))
    for n in nat:
        xr: random_var(F(n), lambda w: psum(lambda i: D(i, w), n)) = rv
        x1: has_expect(M, P, lambda w: psum(lambda i: D(i, w), n), psum(e, n)) = h1
        k: has_cond_expect(M, M, P, F(n), lambda w: psum(lambda i: D(i, w), n), lambda w: psum(lambda i: D(i, w), n)) = L.ml2_known(f, xr, x1)
        cn: has_cond_expect(M, M, P, F(n), D(n), lambda w: real(0)) = ce
        ad: has_cond_expect(M, M, P, F(n), lambda w: psum(lambda i: D(i, w), n) + D(n, w), lambda w: psum(lambda i: D(i, w), n) + 0) = L.cond_expect_add(k, cn)
        for w in a:
            st: psum(lambda i: D(i, w), Suc(n)) == psum(lambda i: D(i, w), n) + D(n, w) = L.psum_def_2
            q1: psum(lambda i: D(i, w), n) + D(n, w) == psum(lambda i: D(i, w), Suc(n)) = linarith(st)
            q2: psum(lambda i: D(i, w), n) + 0 == psum(lambda i: D(i, w), n) = linarith
        step: has_cond_expect(M, M, P, F(n), lambda w: psum(lambda i: D(i, w), Suc(n)), lambda w: psum(lambda i: D(i, w), n)) = L.cond_expect_same(ad, q1, q2)
    cond: filtration(M, F) and all(random_var(F(n), lambda w: psum(lambda i: D(i, w), n)) for n in nat) and all(any(has_expect(M, P, lambda w: psum(lambda i: D(i, w), n), r) for r in real) for n in nat) and all(has_cond_expect(M, M, P, F(n), lambda w: psum(lambda i: D(i, w), Suc(n)), lambda w: psum(lambda i: D(i, w), n)) for n in nat) = by(auto, f, rv, h2, step)
    eq = L.martingale_cond_expect(M, P, F, lambda n, w: psum(lambda i: D(i, w), n))
    return by(auto, eq, cond)


@theorem(theory='martingale_l2')
def ml2_adapted_martingale(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], Z: Fn[nat, a, real], g: Fn[nat, a, real]):
    "Redig, section 2.3, example 6: the martingale of an adapted integrable sequence."
    sp, f, rz, ez, cg = given(prob_space(M, P), filtration(M, F), all(random_var(F(n), Z(n)) for n in nat),
        all(any(has_expect(M, P, Z(n), r) for r in real) for n in nat), all(has_cond_expect(M, M, P, F(n), Z(Suc(n)), g(n)) for n in nat))
    show(martingale(M, P, F, lambda n, w: psum(lambda i: Z(Suc(i), w) - g(i, w), n)))
    for n in nat:
        s: sigma_algebra(F(n)) = L.filtration_sigma(f)
        s1: sigma_algebra(F(Suc(n))) = L.filtration_sigma(f)
        c: has_cond_expect(M, M, P, F(n), Z(Suc(n)), g(n)) = cg
        pt = L.cond_expect_parts(c)
        rg: random_var(F(n), g(n)) = by(auto, pt)
        for t in real:
            gv: {w for w in a if g(n, w) <= t} in F(n) = L.rv_le(s, rg, c=t)
            gl: n <= Suc(n) = arith
            gv2: {w for w in a if g(n, w) <= t} in F(Suc(n)) = L.filtration_later(f, gv, gl)
        rg1: random_var(F(Suc(n)), g(n)) = by(L.random_var_def, s1, gv2)
        rz1: random_var(F(Suc(n)), Z(Suc(n))) = rz
        rd: random_var(F(Suc(n)), lambda w: Z(Suc(n), w) - g(n, w)) = L.rv_sub(s1, rz1, rg1)
        zi: any(has_expect(M, P, Z(Suc(n)), r) for r in real) = ez
        p, hp = choose(zi)
        gi: has_expect(M, P, g(n), p) = L.cond_expect_mean(c, hp)
        di: has_expect(M, P, lambda w: Z(Suc(n), w) - g(n, w), p - p) = L.expect_sub(hp, gi)
        de: any(has_expect(M, P, lambda w: Z(Suc(n), w) - g(n, w), r) for r in real) = by(di, witness=p - p)
        kg: has_cond_expect(M, M, P, F(n), g(n), g(n)) = L.ml2_known(f, rg, gi)
        nk: has_cond_expect(M, M, P, F(n), lambda w: -1 * g(n, w), lambda w: -1 * g(n, w)) = L.cond_expect_scale(kg, c=-1)
        ad: has_cond_expect(M, M, P, F(n), lambda w: Z(Suc(n), w) + -1 * g(n, w), lambda w: g(n, w) + -1 * g(n, w)) = L.cond_expect_add(c, nk)
        for w in a:
            q1: Z(Suc(n), w) + -1 * g(n, w) == Z(Suc(n), w) - g(n, w) = by(ring)
            q2: g(n, w) + -1 * g(n, w) == 0 = by(ring)
        cd: has_cond_expect(M, M, P, F(n), lambda w: Z(Suc(n), w) - g(n, w), lambda w: real(0)) = L.cond_expect_same(ad, q1, q2)
    return L.ml2_martingale_of_differences(sp, f, rd, de, cd)


@theorem(theory='martingale_l2')
def ml2_independent_sum(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], Y: Fn[nat, a, real]):
    "Redig, section 2.3, example: sums of centred variables, each independent of the past, form a martingale."
    sp, f, ry, ey, ind = given(prob_space(M, P), filtration(M, F), all(random_var(F(Suc(n)), Y(n)) for n in nat),
        all(has_expect(M, P, Y(n), 0) for n in nat),
        all(all(all(implies(A in F(n), P(A & {w for w in a if Y(n, w) <= c}) == P(A) * P({w for w in a if Y(n, w) <= c})) for c in real) for A in sets) for n in nat))
    show(martingale(M, P, F, lambda n, w: psum(lambda i: Y(i, w), n)))
    for n in nat:
        s: sigma_algebra(F(n)) = L.filtration_sigma(f)
        ey0: has_expect(M, P, Y(n), 0) = ey
        ex1: any(has_expect(M, P, Y(n), r) for r in real) = by(ey0, witness=0)
        for A in sets:
            if A in F(n):
                in_: A in F(n)
                sm: A in M = L.filtration_sub(f, in_)
                g2: implies(A in F(n), A in M) = by(auto, sm)
            else:
                out_: ~(A in F(n))
                g2: implies(A in F(n), A in M) = by(auto, out_)
            sub: implies(A in F(n), A in M) = g2
        for A in sets:
            for c in real:
                if A in F(n):
                    in2: A in F(n)
                    q_: P(A & {w for w in a if Y(n, w) <= c}) == P(A) * P({w for w in a if Y(n, w) <= c}) = by(ind, in2)
                    h1: implies(A in F(n), P(A & {w for w in a if Y(n, w) <= c}) == P(A) * P({w for w in a if Y(n, w) <= c})) = by(auto, q_)
                else:
                    out2: ~(A in F(n))
                    h1: implies(A in F(n), P(A & {w for w in a if Y(n, w) <= c}) == P(A) * P({w for w in a if Y(n, w) <= c})) = by(auto, out2)
                i1: implies(A in F(n), P(A & {w for w in a if Y(n, w) <= c}) == P(A) * P({w for w in a if Y(n, w) <= c})) = h1
        cd: has_cond_expect(M, M, P, F(n), Y(n), lambda w: real(0)) = L.cond_expect_indep(ey0, s, sub, i1)
    return L.ml2_martingale_of_differences(sp, f, ry, ex1, cd)


@theorem(theory='martingale_l2')
def ml2_product_step(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], Y: Fn[nat, a, real]):
    "Redig, section 2.3, example: products of variables with conditional mean 1 form a martingale."
    sp, f, rx, ex, cy, xs = given(prob_space(M, P), filtration(M, F), all(random_var(F(n), X(n)) for n in nat),
        all(any(has_expect(M, P, X(n), r) for r in real) for n in nat), all(has_cond_expect(M, M, P, F(n), Y(n), lambda w: real(1)) for n in nat),
        all(all(X(Suc(n), w) == X(n, w) * Y(n, w) for w in a) for n in nat))
    show(martingale(M, P, F, X))
    for n in nat:
        c: has_cond_expect(M, M, P, F(n), Y(n), lambda w: real(1)) = cy
        xr: random_var(F(n), X(n)) = rx
        e1: any(has_expect(M, P, X(Suc(n)), r) for r in real) = ex
        p, hp = choose(e1)
        for w in a:
            st: X(Suc(n), w) == X(n, w) * Y(n, w) = xs
        rr_: p == p = L.eq_refl
        hq: has_expect(M, P, lambda w: X(n, w) * Y(n, w), p) = L.expect_same(hp, st, rr_)
        tk: has_cond_expect(M, M, P, F(n), lambda w: X(n, w) * Y(n, w), lambda w: X(n, w) * real(1)) = L.cexp_tok(sp, c, xr, hq)
        for w in a:
            q1: X(n, w) * Y(n, w) == X(Suc(n), w) = by(xs)
            q2: X(n, w) * real(1) == X(n, w) = by(ring)
        cd: has_cond_expect(M, M, P, F(n), X(Suc(n)), X(n)) = L.cond_expect_same(tk, q1, q2)
    cond: filtration(M, F) and all(random_var(F(n), X(n)) for n in nat) and all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) and all(has_cond_expect(M, M, P, F(n), X(Suc(n)), X(n)) for n in nat) = by(auto, f, rx, ex, cd)
    eq = L.martingale_cond_expect(M, P, F, X)
    return by(auto, eq, cond)


@theorem(theory='martingale_l2')
def ml2_rv_lift(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], X: Fn[a, real], n: nat):
    f, rx = given(filtration(M, F), random_var(F(n), X))
    show(random_var(M, X))
    s: sigma_algebra(M) = L.ml2_filt_top(f)
    for c in real:
        e1: {w for w in a if X(w) <= c} in F(n) = L.rv_le(rx, c=c)
        e2: {w for w in a if X(w) <= c} in M = L.filtration_sub(f, e1)
    return by(L.random_var_def, s, e2)


@theorem(theory='martingale_l2')
def ml2_square_minus_n(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], S: Fn[nat, a, real]):
    "Redig, section 2.3, example: S(n)^2 - n is a martingale when the increments have conditional variance 1."
    sp, h, sq, cv = given(prob_space(M, P), martingale(M, P, F, S),
        all(any(has_expect(M, P, lambda w: S(n, w) * S(n, w), r) for r in real) for n in nat),
        all(has_cond_expect(M, M, P, F(n), lambda w: (S(Suc(n), w) - S(n, w)) * (S(Suc(n), w) - S(n, w)), lambda w: real(1)) for n in nat))
    show(martingale(M, P, F, lambda n, w: S(n, w) * S(n, w) - real(n)))
    px = L.ml2_parts(h)
    f: filtration(M, F) = L.conjD1(L.conjD2(px))
    rs: all(random_var(F(n), S(n)) for n in nat) = L.conjD1(L.conjD2(L.conjD2(px)))
    es: all(any(has_expect(M, P, S(n), r) for r in real) for n in nat) = L.conjD2(L.conjD2(L.conjD2(px)))
    cs = L.cond_martingale_step(h)
    for n in nat:
        s: sigma_algebra(F(n)) = L.filtration_sigma(f)
        sg = L.prob_space_sigma(sp)
        sn: random_var(F(n), S(n)) = rs
        a1: random_var(F(n), lambda w: S(n, w) * S(n, w)) = L.rv_mult(s, sn, sn)
        c0: random_var(F(n), lambda w: -(real(n))) = L.rv_const(s, c=-(real(n)))
        a2: random_var(F(n), lambda w: S(n, w) * S(n, w) + -(real(n))) = L.rv_add(s, a1, c0)
        for w in a:
            e0: S(n, w) * S(n, w) + -(real(n)) == S(n, w) * S(n, w) - real(n) = by(ring)
        rv: random_var(F(n), lambda w: S(n, w) * S(n, w) - real(n)) = L.rv_same(a2, e0)
        q1: any(has_expect(M, P, lambda w: S(n, w) * S(n, w), r) for r in real) = sq
        u, hu = choose(q1)
        cn: has_expect(M, P, lambda w: -(real(n)), -(real(n))) = L.expect_const(sp, c=-(real(n)))
        su: has_expect(M, P, lambda w: S(n, w) * S(n, w) + -(real(n)), u + -(real(n))) = L.expect_add(hu, cn)
        zz: u + -(real(n)) == u - real(n) = by(ring)
        ex1: has_expect(M, P, lambda w: S(n, w) * S(n, w) - real(n), u - real(n)) = L.expect_same(su, e0, zz)
        ee: any(has_expect(M, P, lambda w: S(n, w) * S(n, w) - real(n), r) for r in real) = by(ex1, witness=u - real(n))

        s1: sigma_algebra(F(Suc(n))) = L.filtration_sigma(f)
        sm: random_var(F(Suc(n)), S(Suc(n))) = rs
        mn: random_var(M, S(Suc(n))) = L.ml2_rv_lift(f, sm)
        mm: random_var(M, S(n)) = L.ml2_rv_lift(f, sn)
        md: random_var(M, lambda w: S(Suc(n), w) - S(n, w)) = L.rv_sub(sg, mn, mm)
        msd: random_var(M, lambda w: S(n, w) * (S(Suc(n), w) - S(n, w))) = L.rv_mult(sg, mm, md)
        v1: any(has_expect(M, P, lambda w: S(Suc(n), w) * S(Suc(n), w), r) for r in real) = sq
        t, ht = choose(v1)
        dom: has_expect(M, P, lambda w: 2 * (S(n, w) * S(n, w)) + S(Suc(n), w) * S(Suc(n), w), 2 * u + t) = L.expect_add(L.expect_scale(hu, c=2), ht)
        for w in a:
            s1_: 0 <= (S(Suc(n), w) - 2 * S(n, w)) * (S(Suc(n), w) - 2 * S(n, w)) = L.real_le_square
            s2_: 0 <= S(Suc(n), w) * S(Suc(n), w) = L.real_le_square
            s3_: 0 <= (S(Suc(n), w)) * (S(Suc(n), w)) = L.real_le_square
            x1: (S(Suc(n), w) - 2 * S(n, w)) * (S(Suc(n), w) - 2 * S(n, w)) == S(Suc(n), w) * S(Suc(n), w) - 4 * (S(n, w) * (S(Suc(n), w) - S(n, w))) - 4 * (S(n, w) * S(n, w)) + 4 * (S(n, w) * S(n, w)) - 0 = by(ring)
            s4_: 0 <= (S(Suc(n), w) + S(n, w) - S(n, w)) * (S(Suc(n), w) + S(n, w) - S(n, w)) = L.real_le_square
            y1: 0 <= (S(n, w) + (S(Suc(n), w) - S(n, w))) * (S(n, w) + (S(Suc(n), w) - S(n, w))) = L.real_le_square
            y2: 0 <= (2 * S(n, w) - S(Suc(n), w)) * (2 * S(n, w) - S(Suc(n), w)) = L.real_le_square
            y3: (2 * S(n, w) - S(Suc(n), w)) * (2 * S(n, w) - S(Suc(n), w)) == 4 * (S(n, w) * S(n, w)) - 4 * (S(n, w) * S(Suc(n), w)) + S(Suc(n), w) * S(Suc(n), w) = by(ring)
            y4: 0 <= (S(n, w) + S(Suc(n), w)) * (S(n, w) + S(Suc(n), w)) = L.real_le_square
            y5: (S(n, w) + S(Suc(n), w)) * (S(n, w) + S(Suc(n), w)) == S(n, w) * S(n, w) + 2 * (S(n, w) * S(Suc(n), w)) + S(Suc(n), w) * S(Suc(n), w) = by(ring)
            y6: S(n, w) * (S(Suc(n), w) - S(n, w)) == S(n, w) * S(Suc(n), w) - S(n, w) * S(n, w) = by(ring)
            y7: 0 <= S(n, w) * S(n, w) = L.real_le_square
            hi: S(n, w) * (S(Suc(n), w) - S(n, w)) <= 2 * (S(n, w) * S(n, w)) + S(Suc(n), w) * S(Suc(n), w) = linarith(y2, y3, y6, y7, s2_)
            lo: -(2 * (S(n, w) * S(n, w)) + S(Suc(n), w) * S(Suc(n), w)) <= S(n, w) * (S(Suc(n), w) - S(n, w)) = linarith(y4, y5, y6, y7, s2_)
        sdx: any(has_expect(M, P, lambda w: S(n, w) * (S(Suc(n), w) - S(n, w)), r) for r in real) = L.expect_dominated(msd, dom, lo, hi)
        p, hp = choose(sdx)
        e1: any(has_expect(M, P, S(n), r) for r in real) = es
        m, hm = choose(e1)
        kn: has_cond_expect(M, M, P, F(n), S(n), S(n)) = L.ml2_known(f, sn, hm)
        c1: has_cond_expect(M, M, P, F(n), S(Suc(n)), S(n)) = cs
        nk: has_cond_expect(M, M, P, F(n), lambda w: -1 * S(n, w), lambda w: -1 * S(n, w)) = L.cond_expect_scale(kn, c=-1)
        ad: has_cond_expect(M, M, P, F(n), lambda w: S(Suc(n), w) + -1 * S(n, w), lambda w: S(n, w) + -1 * S(n, w)) = L.cond_expect_add(c1, nk)
        for w in a:
            d1: S(Suc(n), w) + -1 * S(n, w) == S(Suc(n), w) - S(n, w) = by(ring)
            d2: S(n, w) + -1 * S(n, w) == 0 = by(ring)
        cd: has_cond_expect(M, M, P, F(n), lambda w: S(Suc(n), w) - S(n, w), lambda w: real(0)) = L.cond_expect_same(ad, d1, d2)
        tk: has_cond_expect(M, M, P, F(n), lambda w: S(n, w) * (S(Suc(n), w) - S(n, w)), lambda w: S(n, w) * real(0)) = L.cexp_tok(sp, cd, sn, hp)
        tk2: has_cond_expect(M, M, P, F(n), lambda w: 2 * (S(n, w) * (S(Suc(n), w) - S(n, w))), lambda w: 2 * (S(n, w) * real(0))) = L.cond_expect_scale(tk, c=2)
        kq: has_cond_expect(M, M, P, F(n), lambda w: S(n, w) * S(n, w), lambda w: S(n, w) * S(n, w)) = L.ml2_known(f, a1, hu)
        for A in sets:
            if A in F(n):
                in_: A in F(n)
                sm_: A in M = L.filtration_sub(f, in_)
                g2: implies(A in F(n), A in M) = by(auto, sm_)
            else:
                out_: ~(A in F(n))
                g2: implies(A in F(n), A in M) = by(auto, out_)
            sub: implies(A in F(n), A in M) = g2
        kc: has_cond_expect(M, M, P, F(n), lambda w: -(real(Suc(n))), lambda w: -(real(Suc(n)))) = L.cond_expect_const(sp, s, sub)
        v2: has_cond_expect(M, M, P, F(n), lambda w: (S(Suc(n), w) - S(n, w)) * (S(Suc(n), w) - S(n, w)), lambda w: real(1)) = cv
        z1: has_cond_expect(M, M, P, F(n), lambda w: S(n, w) * S(n, w) + 2 * (S(n, w) * (S(Suc(n), w) - S(n, w))), lambda w: S(n, w) * S(n, w) + 2 * (S(n, w) * real(0))) = L.cond_expect_add(kq, tk2)
        z2: has_cond_expect(M, M, P, F(n), lambda w: S(n, w) * S(n, w) + 2 * (S(n, w) * (S(Suc(n), w) - S(n, w))) + (S(Suc(n), w) - S(n, w)) * (S(Suc(n), w) - S(n, w)), lambda w: S(n, w) * S(n, w) + 2 * (S(n, w) * real(0)) + real(1)) = L.cond_expect_add(z1, v2)
        z3: has_cond_expect(M, M, P, F(n), lambda w: S(n, w) * S(n, w) + 2 * (S(n, w) * (S(Suc(n), w) - S(n, w))) + (S(Suc(n), w) - S(n, w)) * (S(Suc(n), w) - S(n, w)) + -(real(Suc(n))), lambda w: S(n, w) * S(n, w) + 2 * (S(n, w) * real(0)) + real(1) + -(real(Suc(n)))) = L.cond_expect_add(z2, kc)
        sj: real(Suc(n)) == real(n) + 1 = L.real_of_nat_suc
        for w in a:
            r1: S(n, w) * S(n, w) + 2 * (S(n, w) * (S(Suc(n), w) - S(n, w))) + (S(Suc(n), w) - S(n, w)) * (S(Suc(n), w) - S(n, w)) == S(Suc(n), w) * S(Suc(n), w) = by(ring)
            r2: S(n, w) * S(n, w) + 2 * (S(n, w) * (S(Suc(n), w) - S(n, w))) + (S(Suc(n), w) - S(n, w)) * (S(Suc(n), w) - S(n, w)) + -(real(Suc(n))) == S(Suc(n), w) * S(Suc(n), w) - real(Suc(n)) = linarith(r1)
            o1: S(n, w) * real(0) == 0 = by(ring)
            r3: S(n, w) * S(n, w) + 2 * (S(n, w) * real(0)) + real(1) + -(real(Suc(n))) == S(n, w) * S(n, w) - real(n) = linarith(o1, sj)
        cf: has_cond_expect(M, M, P, F(n), lambda w: S(Suc(n), w) * S(Suc(n), w) - real(Suc(n)), lambda w: S(n, w) * S(n, w) - real(n)) = L.cond_expect_same(z3, r2, r3)
    cond: filtration(M, F) and all(random_var(F(n), lambda w: S(n, w) * S(n, w) - real(n)) for n in nat) and all(any(has_expect(M, P, lambda w: S(n, w) * S(n, w) - real(n), r) for r in real) for n in nat) and all(has_cond_expect(M, M, P, F(n), lambda w: S(Suc(n), w) * S(Suc(n), w) - real(Suc(n)), lambda w: S(n, w) * S(n, w) - real(n)) for n in nat) = by(auto, f, rv, ee, cf)
    eq = L.martingale_cond_expect(M, P, F, lambda n, w: S(n, w) * S(n, w) - real(n))
    return by(auto, eq, cond)
