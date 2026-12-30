# ruff: noqa
"""Proofs of ``martingale_l1``: Redig, Martingales in Discrete Time, section 7.

Uniformly integrable families of conditional expectations, convergence of martingales
and submartingales in L^1, and Levy's theorem."""

from __future__ import annotations

from typing import TypeVar
from holpy.kernel.type import TVar, TFun, RealType, NatType, TConst
from holpy.pyproof import *
from holpy.pyproof.library import *
from holpy.pyproof import Domain, register_domain

a = TypeVar('a')
ix = TypeVar('ix')
SET = TConst('set', TVar('a'))
register_domain('mlsets')(lambda _c, _e: Domain(SET))
register_domain('mlfuns')(lambda _c, _e: Domain(TFun(TVar('a'), RealType)))
register_domain('mlseqs')(lambda _c, _e: Domain(TFun(NatType, RealType)))
register_domain('mlfams')(lambda _c, _e: Domain(TConst('set', SET)))
register_domain('mlrseqs')(lambda _c, _e: Domain(TFun(NatType, TConst('set', RealType))))


@theorem(theory='martingale_l1')
def ml1_lint(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], r: real):
    "For a probability the Lebesgue integral is the expectation."
    sp = given(prob_space(M, P))
    show(has_lebesgue_integral(M, P, X, r) == has_expect(M, P, X, r))
    om: measure_on(M, M, P) and (P(Set[a].univ) == 1) = by(auto, L.measure_on_prob(M, P), sp)
    sg = L.prob_space_sigma(sp)
    uv: Set[a].univ in M = L.conjD1(L.sigma_algebra_def(sg))
    tail: (Set[a].univ in M) and (P(Set[a].univ) == 1) = L.conjI(uv, L.conjD2(om))
    d: has_expect(M, P, X, r) == (has_lebesgue_integral(M, P, X, r) and (Set[a].univ in M) and (P(Set[a].univ) == 1)) = L.has_expect_lebesgue
    return by(auto, d, tail)

@theorem(theory='martingale_l1')
def ml1_family(M: Set[Set[a]], P: Fn[Set[a], real], Z: Fn[a, real], z: real, G: Fn[ix, Set[Set[a]]], Y: Fn[ix, Fn[a, real]]):
    "Redig, Theorem 7.2: the conditional expectations of an integrable variable are uniformly integrable."
    hz, h = given(has_expect(M, P, Z, z), all(has_cond_expect(M, M, P, G(i), Z, Y(i)) for i in ix))
    show(uniformly_integrable(M, P, Y))
    sp = L.expect_space(hz)
    sg = L.prob_space_sigma(sp)
    mm = L.conjD1(L.conjD1(L.is_measure_prob_space(sp)))
    a0, ha0 = choose(L.expect_abs(hz))
    la: has_lebesgue_integral(M, P, lambda w: abs(Z(w)), a0) = by(L.ml1_lint(sp), ha0)

    def K(j: nat, w: a):
        return abs(Z(w))

    ui1: uniformly_integrable(M, P, K) = L.uniformly_integrable_one(la)
    for w in a:
        azp: 0 <= abs(Z(w)) = L.real_abs_pos
    a0n: 0 <= a0 = L.expect_nonneg(ha0, azp)
    for i in ix:
        hc0: has_cond_expect(M, M, P, G(i), Z, Y(i)) = h
        pc = L.cexp_parts(sp, hc0)
        ex = L.conjD1(L.conjD2(L.conjD2(L.conjD2(pc))))
        p, hp = choose(ex)
        lb: has_lebesgue_integral(M, P, Y(i), p) = by(L.ml1_lint(sp), L.conjD2(hp))
        lbx: any(has_lebesgue_integral(M, P, Y(i), r) for r in real) = by(lb, witness=p)
    for e in real:
        if 0 < e:
            ep: 0 < e
            d, hd = choose(L.uniformly_integrable_small_sets(mm, ui1, ep))
            d0: 0 < d = L.conjD1(hd)
            small = L.conjD2(hd)
            t = a0 / d + 1
            t0: 0 < t = by(auto)
            td: a0 <= t * d = by(auto)
            for i in ix:
                for r in real:
                    if has_lebesgue_integral(M, P, lambda w: abs(Y(i, w)) if t < abs(Y(i, w)) else 0, r):
                        hr: has_lebesgue_integral(M, P, lambda w: abs(Y(i, w)) if t < abs(Y(i, w)) else 0, r)
                        hc: has_cond_expect(M, M, P, G(i), Z, Y(i)) = h
                        pc = L.cexp_parts(sp, hc)
                        s = L.conjD1(pc)
                        sub = L.conjD1(L.conjD2(pc))
                        ry = L.conjD1(L.conjD2(L.conjD2(pc)))
                        ryM: random_var(M, Y(i)) = L.cond_rv_larger(ry, sub)
                        W, cw = choose(L.cond_expect_exists(ha0, s, sub))
                        ab = L.cond_expect_abs(hc, cw)
                        N, hN = choose(ab)
                        nM: N in M = L.conjD1(L.conjD2(hN))
                        nz: P(N) == 0 = L.conjD1(L.conjD2(L.conjD2(hN)))
                        le = L.conjD2(L.conjD2(L.conjD2(hN)))
                        ay: random_var(G(i), lambda w: abs(Y(i, w))) = L.rv_abs(s, ry)
                        A = {w for w in a if t < abs(Y(i, w))}
                        aF: A in G(i) = L.rv_gt(s, ay)
                        aM: A in M = by(sub, aF)
                        ct = L.cexp_contraction(sp, hc)
                        p1, h1 = choose(ct)
                        q1, h2 = choose(h1)
                        e1: a0 == p1 = L.expect_unique(ha0, L.conjD1(h2))
                        hq: has_expect(M, P, lambda w: abs(Y(i, w)), q1) = L.conjD1(L.conjD2(h2))
                        qa: q1 <= a0 = linarith(e1, L.conjD2(L.conjD2(h2)))
                        B = {w for w in a if t <= abs(Y(i, w))}
                        ayM: random_var(M, lambda w: abs(Y(i, w))) = L.rv_abs(sg, ryM)
                        bM: B in M = L.rv_ge(sg, ayM)
                        for w in a:
                            ayp: 0 <= abs(Y(i, w)) = L.real_abs_pos
                        t0le: 0 <= t = linarith(t0)
                        mk: t * P(B) <= q1 = L.markov(hq, ayp, t0le)
                        for w in a:
                            ma: (w in A) == (t < abs(Y(i, w))) = L.member_collect
                            mb: (w in B) == (t <= abs(Y(i, w))) = L.member_collect
                            ab_: implies(w in A, w in B) = by(auto, ma, mb)
                        pab: P(A) <= P(B) = L.prob_mono(sp, aM, bM, ab_)
                        tpa: t * P(A) <= t * P(B) = L.real_le_lmul(t0le, pab)
                        tpd: t * P(A) <= t * d = linarith(tpa, mk, qa, td)
                        if d < P(A):
                            gt: d < P(A)
                            df: 0 < P(A) - d = linarith(gt)
                            pos: 0 < t * (P(A) - d) = L.real_lt_mul(t0, df)
                            dist: t * (P(A) - d) == t * P(A) - t * d = by(ring)
                            lt: t * d < t * P(A) = linarith(pos, dist)
                            bad: False = linarith(lt, tpd)
                        pd: P(A) <= d = by(auto)
                        # E(1_A W) = E(1_A |Z|)
                        sa, hsa = choose(L.expect_restrict(ha0, aM))
                        pw = L.cexp_parts(sp, cw)
                        sv = L.conjD2(L.conjD2(L.conjD2(L.conjD2(pw))))
                        hw: has_expect(M, P, lambda w: W(w) if w in A else 0, sa) = by(sv, aF, hsa)
                        for w in a:
                            ma: (w in A) == (t < abs(Y(i, w))) = L.member_collect
                            if w in A:
                                ia: w in A
                                c: t < abs(Y(i, w)) = by(auto, ma, ia)
                                v1: (abs(Y(i, w)) if t < abs(Y(i, w)) else 0) == abs(Y(i, w)) = L.if_P(c)
                                v2: (abs(Y(i, w)) if w in A else 0) == abs(Y(i, w)) = L.if_P(ia)
                                s1: (abs(Y(i, w)) if t < abs(Y(i, w)) else 0) == (abs(Y(i, w)) if w in A else 0) = linarith(v1, v2)
                            else:
                                ia: ~(w in A)
                                c: ~(t < abs(Y(i, w))) = by(auto, ma, ia)
                                v1: (abs(Y(i, w)) if t < abs(Y(i, w)) else 0) == 0 = L.if_not_P(c)
                                v2: (abs(Y(i, w)) if w in A else 0) == 0 = L.if_not_P(ia)
                                s2: (abs(Y(i, w)) if t < abs(Y(i, w)) else 0) == (abs(Y(i, w)) if w in A else 0) = linarith(v1, v2)
                            same: (abs(Y(i, w)) if t < abs(Y(i, w)) else 0) == (abs(Y(i, w)) if w in A else 0) = by(auto, s1, s2)
                        he: has_expect(M, P, lambda w: abs(Y(i, w)) if t < abs(Y(i, w)) else 0, r) = by(L.ml1_lint(sp), hr)
                        rr: r == r = L.eq_refl
                        hrA: has_expect(M, P, lambda w: abs(Y(i, w)) if w in A else 0, r) = L.expect_same(he, same, rr)
                        for w in a:
                            if ~(w in N):
                                off: ~(w in N)
                                yw: abs(Y(i, w)) <= W(w) = by(le, off)
                                if w in A:
                                    ia: w in A
                                    v1: (abs(Y(i, w)) if w in A else 0) == abs(Y(i, w)) = L.if_P(ia)
                                    v2: (W(w) if w in A else 0) == W(w) = L.if_P(ia)
                                    o1: (abs(Y(i, w)) if w in A else 0) <= (W(w) if w in A else 0) = linarith(v1, v2, yw)
                                else:
                                    ia: ~(w in A)
                                    v1: (abs(Y(i, w)) if w in A else 0) == 0 = L.if_not_P(ia)
                                    v2: (W(w) if w in A else 0) == 0 = L.if_not_P(ia)
                                    o2: (abs(Y(i, w)) if w in A else 0) <= (W(w) if w in A else 0) = linarith(v1, v2)
                                o: (abs(Y(i, w)) if w in A else 0) <= (W(w) if w in A else 0) = by(auto, o1, o2)
                            al: implies(~(w in N), (abs(Y(i, w)) if w in A else 0) <= (W(w) if w in A else 0)) = auto
                        rs: r <= sa = L.cexp_ae_le(hrA, hw, nM, nz, al)
                        for w in a:
                            aa: abs(abs(Z(w))) == abs(Z(w)) = L.real_abs_abs
                            if w in A:
                                ia: w in A
                                v1: (abs(Z(w)) if w in A else 0) == abs(Z(w)) = L.if_P(ia)
                                v2: (abs(abs(Z(w))) if w in A else 0) == abs(abs(Z(w))) = L.if_P(ia)
                                k1: (abs(Z(w)) if w in A else 0) == (abs(abs(Z(w))) if w in A else 0) = linarith(v1, v2, aa)
                            else:
                                ia: ~(w in A)
                                v1: (abs(Z(w)) if w in A else 0) == 0 = L.if_not_P(ia)
                                v2: (abs(abs(Z(w))) if w in A else 0) == 0 = L.if_not_P(ia)
                                k2: (abs(Z(w)) if w in A else 0) == (abs(abs(Z(w))) if w in A else 0) = linarith(v1, v2)
                            k: (abs(Z(w)) if w in A else 0) == (abs(abs(Z(w))) if w in A else 0) = by(auto, k1, k2)
                        sr: sa == sa = L.eq_refl
                        hz2: has_expect(M, P, lambda w: abs(abs(Z(w))) if w in A else 0, sa) = L.expect_same(hsa, k, sr)
                        lz: has_lebesgue_integral(M, P, lambda w: abs(abs(Z(w))) if w in A else 0, sa) = by(L.ml1_lint(sp), hz2)
                        inst: implies(A in M, implies(P(A) <= d, implies(has_lebesgue_integral(M, P, lambda w: abs(abs(Z(w))) if w in A else 0, sa), sa <= e))) = small(0, A, sa)
                        se: sa <= e = by(inst, aM, pd, lz)
                        fin: r <= e = linarith(rs, se)
                    al: implies(has_lebesgue_integral(M, P, lambda w: abs(Y(i, w)) if t < abs(Y(i, w)) else 0, r), r <= e) = auto
            tail: any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(Y(i, w)) if t < abs(Y(i, w)) else 0, r), r <= e) for i in ix for r in real) for t in real) = by(al, witness=t)
        each: implies(0 < e, any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(Y(i, w)) if t < abs(Y(i, w)) else 0, r), r <= e) for i in ix for r in real) for t in real)) = auto
    u = L.uniformly_integrable_prob(sp, X=Y)
    return by(auto, u, lbx, each)

# Convergence in L^1.

@theorem(theory='martingale_l1')
def ml1_prob_off(M: Set[Set[a]], P: Fn[Set[a], real], N: Set[a], E: Set[a], G: Set[a]):
    "An event that contains a sure event outside a null set is sure."
    sp, nM, nz, eM, eone, gM, h = given(prob_space(M, P), N in M, P(N) == 0, E in M, P(E) == 1, G in M,
        all(implies((w in E) and ~(w in N), w in G) for w in a))
    show(P(G) == 1)
    sg = L.prob_space_sigma(sp)
    cG = {w for w in a if ~(w in G)}
    cE = {w for w in a if ~(w in E)}
    cgM: cG in M = L.event_not(sg, L.event_member(gM))
    ceM: cE in M = L.event_not(sg, L.event_member(eM))
    for w in a:
        m1: (w in cG) == ~(w in G) = L.member_collect
        m2: (w in cE) == ~(w in E) = L.member_collect
        if w in cG:
            ic: w in cG
            ng: ~(w in G) = by(auto, m1, ic)
            if w in N:
                iN: w in N
                o1: (w in N) or (w in cE) = by(auto, iN)
            else:
                oN: ~(w in N)
                if w in E:
                    iE: w in E
                    cc: (w in E) and ~(w in N) = L.conjI(iE, oN)
                    iG: w in G = by(h, cc)
                    bad: False = by(auto, iG, ng)
                oE: ~(w in E) = by(auto, bad)
                iE2: w in cE = by(auto, m2, oE)
                o2: (w in N) or (w in cE) = by(auto, iE2)
            or_: (w in N) or (w in cE) = by(auto, o1, o2)
        al: implies(w in cG, (w in N) or (w in cE)) = auto
    le: P(cG) <= P(N) + P(cE) = L.prob_union_le(sp, nM, ceM, cgM, al)
    c1: P(cG) == 1 - P(G) = L.prob_compl(sp, gM)
    c2: P(cE) == 1 - P(E) = L.prob_compl(sp, eM)
    g1: P(G) <= 1 = L.prob_le_1(sp, gM)
    return linarith(le, c1, c2, nz, eone, g1)


@theorem(theory='martingale_l1')
def ml1_null_of_one(M: Set[Set[a]], P: Fn[Set[a], real], A: Set[a], D: Fn[a, real]):
    "An event that misses the zero set of D, of probability one, is null."
    sp, aM, rd, one, h = given(prob_space(M, P), A in M, random_var(M, D), P({w for w in a if D(w) == 0}) == 1,
        all(implies(D(w) == 0, ~(w in A)) for w in a))
    show(P(A) == 0)
    sg = L.prob_space_sigma(sp)
    E = {w for w in a if D(w) == 0}
    zero: random_var(M, lambda w: real(0)) = L.rv_const(sg)
    ev: E in M = L.event_rv_eq(sg, rd, zero)
    C = {w for w in a if ~(w in A)}
    cM: C in M = L.event_not(sg, L.event_member(aM))
    for w in a:
        m1: (w in E) == (D(w) == 0) = L.member_collect
        m2: (w in C) == ~(w in A) = L.member_collect
        if w in E:
            we: w in E
            d0: D(w) == 0 = by(auto, m1, we)
            na: ~(w in A) = by(h, d0)
            wc: w in C = by(auto, m2, na)
        inc: implies(w in E, w in C) = auto
    le: P(E) <= P(C) = L.prob_mono(sp, ev, cM, inc)
    c: P(C) == 1 - P(A) = L.prob_compl(sp, aM)
    nn: 0 <= P(A) = L.prob_nonneg(sp, aM)
    return linarith(le, c, one, nn)


@theorem(theory='martingale_l1')
def ml1_msets(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real]):
    "A random variable is measurable for the sets of the Lebesgue integral."
    sp, rx = given(prob_space(M, P), random_var(M, X))
    show(random_var(measurable_sets(M), X))
    om: measure_on(M, M, P) and (P(Set[a].univ) == 1) = by(auto, L.measure_on_prob(M, P), sp)
    mo: measure_on(M, M, P) = L.conjD1(om)
    for A in mlsets:
        if A in M:
            aM: A in M
            am: A in measurable_sets(M) = L.measure_on_largest(mo, aM)
        al: implies(A in M, A in measurable_sets(M)) = auto
    return L.cond_rv_larger(rx, al)


@theorem(theory='martingale_l1')
def ml1_ae(M: Set[Set[a]], P: Fn[Set[a], real], Q: Fn[a, bool]):
    "An event of probability one holds almost everywhere."
    sp, ev, one = given(prob_space(M, P), {w for w in a if Q(w)} in M, P({w for w in a if Q(w)}) == 1)
    show(almost_everywhere(M, P, lambda w: Q(w)))
    sg = L.prob_space_sigma(sp)
    N = {w for w in a if ~Q(w)}
    nM: N in M = L.event_not(sg, ev)
    c: P(N) == 1 - P({w for w in a if Q(w)}) = L.prob_one_not(sp, ev)
    nz: P(N) == 0 = linarith(c, one)
    for w in a:
        mm: (w in N) == ~Q(w) = L.member_collect
        if ~(w in N):
            off: ~(w in N)
            q: Q(w) = by(auto, mm, off)
        al: implies(~(w in N), Q(w)) = auto
    return L.ae_intro(nM, nz, al)


@theorem(theory='martingale_l1')
def ml1_set_limit(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, Fn[a, real]], Z: Fn[a, real], A: Set[a], e: Fn[nat, real], z: real):
    "Under L^1 convergence the expectations over an event converge."
    sp, h, aM, hX, hZ = given(prob_space(M, P), converges_in_l1(M, P, X, Z), A in M,
        all(has_expect(M, P, lambda w: X(n, w) if w in A else 0, e(n)) for n in nat),
        has_expect(M, P, lambda w: Z(w) if w in A else 0, z))
    show(seq_lim(e, z))
    d: (converges_in_l1(M, P, X, Z) == (all(any(has_lebesgue_integral(M, P, lambda w: X(n, w) - Z(w), s) for s in real) for n in nat)
        and any(all(has_lebesgue_integral(M, P, lambda w: abs(X(n, w) - Z(w)), r(n)) for n in nat) and seq_lim(r, 0) for r in mlseqs))) = L.converges_in_l1_def
    both: all(any(has_lebesgue_integral(M, P, lambda w: X(n, w) - Z(w), s) for s in real) for n in nat) and any(all(has_lebesgue_integral(M, P, lambda w: abs(X(n, w) - Z(w)), r(n)) for n in nat) and seq_lim(r, 0) for r in mlseqs) = by(auto, d, h)
    hdiff = L.conjD1(both)
    r, hr = choose(L.conjD2(both))
    rl: seq_lim(r, 0) = L.conjD2(hr)
    habs = L.conjD1(hr)
    for n in nat:
        ab: has_lebesgue_integral(M, P, lambda w: abs(X(n, w) - Z(w)), r(n)) = habs
        eab: has_expect(M, P, lambda w: abs(X(n, w) - Z(w)), r(n)) = by(L.ml1_lint(sp), ab)
        ex: any(has_lebesgue_integral(M, P, lambda w: X(n, w) - Z(w), s) for s in real) = hdiff
        s, hs = choose(ex)
        es: has_expect(M, P, lambda w: X(n, w) - Z(w), s) = by(L.ml1_lint(sp), hs)
        su, hsu = choose(L.expect_restrict(es, aM))
        xe: has_expect(M, P, lambda w: X(n, w) if w in A else 0, e(n)) = hX
        df: has_expect(M, P, lambda w: (X(n, w) if w in A else 0) - (Z(w) if w in A else 0), e(n) - z) = L.expect_sub(xe, hZ)
        for w in a:
            z0: 0 <= abs(X(n, w) - Z(w)) = L.real_abs_pos
            bd: (-(abs(X(n, w) - Z(w))) <= X(n, w) - Z(w)) and (X(n, w) - Z(w) <= abs(X(n, w) - Z(w))) = L.cond_abs_pm(L.real_le_refl(x=abs(X(n, w) - Z(w))))
            if w in A:
                ia: w in A
                v1: (X(n, w) if w in A else 0) == X(n, w) = L.if_P(ia)
                v2: (Z(w) if w in A else 0) == Z(w) = L.if_P(ia)
                lo1: -(abs(X(n, w) - Z(w))) <= (X(n, w) if w in A else 0) - (Z(w) if w in A else 0) = linarith(v1, v2, L.conjD1(bd))
                hi1: (X(n, w) if w in A else 0) - (Z(w) if w in A else 0) <= abs(X(n, w) - Z(w)) = linarith(v1, v2, L.conjD2(bd))
            else:
                ia: ~(w in A)
                v1: (X(n, w) if w in A else 0) == 0 = L.if_not_P(ia)
                v2: (Z(w) if w in A else 0) == 0 = L.if_not_P(ia)
                lo2: -(abs(X(n, w) - Z(w))) <= (X(n, w) if w in A else 0) - (Z(w) if w in A else 0) = linarith(v1, v2, z0)
                hi2: (X(n, w) if w in A else 0) - (Z(w) if w in A else 0) <= abs(X(n, w) - Z(w)) = linarith(v1, v2, z0)
            lo: -(abs(X(n, w) - Z(w))) <= (X(n, w) if w in A else 0) - (Z(w) if w in A else 0) = by(auto, lo1, lo2)
            hi: (X(n, w) if w in A else 0) - (Z(w) if w in A else 0) <= abs(X(n, w) - Z(w)) = by(auto, hi1, hi2)
            hi3: (Z(w) if w in A else 0) - (X(n, w) if w in A else 0) <= abs(X(n, w) - Z(w)) = linarith(lo)
        up: e(n) - z <= r(n) = L.expect_mono(df, eab, hi)
        dg: has_expect(M, P, lambda w: (Z(w) if w in A else 0) - (X(n, w) if w in A else 0), z - e(n)) = L.expect_sub(hZ, xe)
        dn: z - e(n) <= r(n) = L.expect_mono(dg, eab, hi3)
        c1: abs((e(n) - z) - 0) <= abs(r(n) - 0) = linarith(up, dn, L.real_abs_def(x=(e(n) - z) - 0), L.real_abs_def(x=r(n) - 0))
    s0: seq_lim(lambda n: e(n) - z, 0) = L.modes_seq_lim_close(rl, c1)
    s1: seq_lim(lambda n: (e(n) - z) + z, 0 + z) = L.seq_lim_add(s0, L.seq_lim_const(c=z))
    for n in nat:
        q: (e(n) - z) + z == e(n) = linarith
    s2: seq_lim(e, 0 + z) = L.seq_lim_same(s1, q)
    z0z: 0 + z == z = linarith
    return L.seq_lim_value(s2, z0z)

@theorem(theory='martingale_l1')
def ml1_sub_later(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, Fn[a, real]], A: Set[a], n: nat, m: nat, p: real, q: real):
    "The expectations over an earlier event increase along a submartingale."
    h, aF, nm, hp, hq = given(submartingale(M, P, F, X), A in F(n), n <= m,
        has_expect(M, P, lambda w: X(n, w) if w in A else 0, p), has_expect(M, P, lambda w: X(m, w) if w in A else 0, q))
    show(p <= q)
    d: (submartingale(M, P, F, X) == (filtration(M, F) and all(random_var(F(k), X(k)) for k in nat) and all(any(has_expect(M, P, X(k), r) for r in real) for k in nat)
        and all(implies(B in F(k), implies(has_expect(M, P, lambda w: X(k, w) if w in B else 0, r), implies(has_expect(M, P, lambda w: X(Suc(k), w) if w in B else 0, s), r <= s))) for k in nat for B in mlsets for r in real for s in real))) = L.submartingale_def
    parts: (filtration(M, F) and all(random_var(F(k), X(k)) for k in nat) and all(any(has_expect(M, P, X(k), r) for r in real) for k in nat)
        and all(implies(B in F(k), implies(has_expect(M, P, lambda w: X(k, w) if w in B else 0, r), implies(has_expect(M, P, lambda w: X(Suc(k), w) if w in B else 0, s), r <= s))) for k in nat for B in mlsets for r in real for s in real)) = by(auto, d, h)
    fl: filtration(M, F) = L.conjD1(parts)
    ints = L.conjD1(L.conjD2(L.conjD2(parts)))
    step = L.conjD2(L.conjD2(L.conjD2(parts)))
    aM: A in M = L.filtration_sub(fl, aF)
    for j in nat:
        nj: n <= n + j = linarith
        ak: A in F(n + j) = L.filtration_later(fl, aF, nj)
    for j in nat:
        ex: any(has_expect(M, P, X(n + j), r) for r in real) = ints
        r0, h0 = choose(ex)
        er: any(has_expect(M, P, lambda w: X(n + j, w) if w in A else 0, r) for r in real) = L.expect_restrict(h0, aM)
    sk: any(all(has_expect(M, P, lambda w: X(n + j, w) if w in A else 0, f(j)) for j in nat) for f in mlseqs) = by(L.skolem_thm, er)
    f, hf = choose(sk)
    for j in nat:
        u: has_expect(M, P, lambda w: X(n + j, w) if w in A else 0, f(j)) = hf
        v: has_expect(M, P, lambda w: X(n + Suc(j), w) if w in A else 0, f(Suc(j))) = hf
        sj: n + Suc(j) == Suc(n + j) = linarith
        v2: has_expect(M, P, lambda w: X(Suc(n + j), w) if w in A else 0, f(Suc(j))) = by(v, sj)
        here: A in F(n + j) = ak
        imp: implies(A in F(n + j), implies(has_expect(M, P, lambda w: X(n + j, w) if w in A else 0, f(j)), implies(has_expect(M, P, lambda w: X(Suc(n + j), w) if w in A else 0, f(Suc(j))), f(j) <= f(Suc(j))))) = step(n + j, A, f(j), f(Suc(j)))
        inc: f(j) <= f(Suc(j)) = by(imp, here, u, v2)
    jm: m == n + (m - n) = by(auto, nm)
    e0: f(0) <= f(0 + (m - n)) = L.cexp_inc_add(f, 0, m - n, inc)
    u0: has_expect(M, P, lambda w: X(n + 0, w) if w in A else 0, f(0)) = hf
    z0: n + 0 == n = linarith
    a0: has_expect(M, P, lambda w: X(n, w) if w in A else 0, f(0)) = by(u0, z0)
    um: has_expect(M, P, lambda w: X(n + (m - n), w) if w in A else 0, f(m - n)) = hf
    am: has_expect(M, P, lambda w: X(m, w) if w in A else 0, f(m - n)) = by(um, jm)
    ep: f(0) == p = L.expect_unique(a0, hp)
    eq: f(m - n) == q = L.expect_unique(am, hq)
    z1: 0 + (m - n) == m - n = linarith
    e1: f(0) <= f(m - n) = by(e0, z1)
    return linarith(e1, ep, eq)

@theorem(theory='martingale_l1')
def ml1_ui_limit(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, Fn[a, real]]):
    "A uniformly integrable submartingale converges almost surely and in L^1."
    h, ui = given(submartingale(M, P, F, X), uniformly_integrable(M, P, X))
    show(any(random_var(M, Z) and any(has_expect(M, P, Z, z) for z in real)
        and (P({w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) == 1) and converges_in_l1(M, P, X, Z) for Z in mlfuns))
    d: (submartingale(M, P, F, X) == (filtration(M, F) and all(random_var(F(k), X(k)) for k in nat) and all(any(has_expect(M, P, X(k), r) for r in real) for k in nat)
        and all(implies(B in F(k), implies(has_expect(M, P, lambda w: X(k, w) if w in B else 0, r), implies(has_expect(M, P, lambda w: X(Suc(k), w) if w in B else 0, s), r <= s))) for k in nat for B in mlsets for r in real for s in real))) = L.submartingale_def
    parts: (filtration(M, F) and all(random_var(F(k), X(k)) for k in nat) and all(any(has_expect(M, P, X(k), r) for r in real) for k in nat)
        and all(implies(B in F(k), implies(has_expect(M, P, lambda w: X(k, w) if w in B else 0, r), implies(has_expect(M, P, lambda w: X(Suc(k), w) if w in B else 0, s), r <= s))) for k in nat for B in mlsets for r in real for s in real)) = by(auto, d, h)
    ints = L.conjD1(L.conjD2(L.conjD2(parts)))
    e0: any(has_expect(M, P, X(0), r) for r in real) = ints
    r0, h0 = choose(e0)
    sp = L.expect_space(h0)
    ud: (uniformly_integrable(M, P, X) == (all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in nat)
        and any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)), r), r <= b) for i in nat for r in real) for b in real)
        and all(implies(0 < e, any((0 < c) and all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if c <= abs(X(i, w)) else 0, r), r <= e) for i in nat for r in real) for c in real)) for e in real)
        and all(implies(0 < e, any((0 < c) and all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if abs(X(i, w)) <= c else 0, r), r <= e) for i in nat for r in real) for c in real)) for e in real))) = L.uniformly_integrable_def
    u4: (all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in nat)
        and any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)), r), r <= b) for i in nat for r in real) for b in real)
        and all(implies(0 < e, any((0 < c) and all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if c <= abs(X(i, w)) else 0, r), r <= e) for i in nat for r in real) for c in real)) for e in real)
        and all(implies(0 < e, any((0 < c) and all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if abs(X(i, w)) <= c else 0, r), r <= e) for i in nat for r in real) for c in real)) for e in real)) = by(auto, ud, ui)
    lx: all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in nat) = L.conjD1(u4)
    bb: any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)), r), r <= b) for i in nat for r in real) for b in real) = L.conjD1(L.conjD2(u4))
    b, hb = choose(bb)
    for n in nat:
        for p in real:
            if has_expect(M, P, lambda w: abs(X(n, w)), p):
                hp: has_expect(M, P, lambda w: abs(X(n, w)), p)
                lp: has_lebesgue_integral(M, P, lambda w: abs(X(n, w)), p) = by(L.ml1_lint(sp), hp)
                le: p <= b = by(hb, lp)
            al: implies(has_expect(M, P, lambda w: abs(X(n, w)), p), p <= b) = auto
    Z, hZ = choose(L.submartingale_limit(h, al))
    rz: random_var(M, Z) = L.conjD1(hZ)
    c2 = L.conjD2(hZ)
    q1 = L.conjD1(c2)
    c3 = L.conjD2(c2)
    zex: any(has_expect(M, P, Z, z) for z in real) = L.conjD1(c3)
    one: P({w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) == 1 = L.conjD2(c3)
    sg = L.prob_space_sigma(sp)
    for n in nat:
        rvs: all(random_var(F(k), X(k)) for k in nat) = L.conjD1(L.conjD2(parts))
        rn: random_var(F(n), X(n)) = rvs
        fl: filtration(M, F) = L.conjD1(parts)
        for B in mlsets:
            if B in F(n):
                bF: B in F(n)
                bM: B in M = L.filtration_sub(fl, bF)
            al: implies(B in F(n), B in M) = auto
        rm: random_var(M, X(n)) = L.cond_rv_larger(rn, al)
    ev: {w for w in a if seq_lim(lambda n: X(n, w), Z(w))} in M = L.event_seq_lim(sg, rm, rz)
    ae: almost_everywhere(M, P, lambda w: seq_lim(lambda n: X(n, w), Z(w))) = L.ml1_ae(sp, ev, one)
    rzm: random_var(measurable_sets(M), Z) = L.ml1_msets(sp, rz)
    v = L.vitali_convergence_prob(sp, lx, rzm, ae)
    both: any(has_lebesgue_integral(M, P, Z, z) for z in real) and converges_in_l1(M, P, X, Z) = by(auto, v, ui)
    cl: converges_in_l1(M, P, X, Z) = L.conjD2(both)
    fin: (random_var(M, Z) and any(has_expect(M, P, Z, z) for z in real)
        and (P({w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) == 1) and converges_in_l1(M, P, X, Z)) = by(auto, rz, zex, one, cl)
    return by(fin, witness=Z)

@theorem(theory='martingale_l1')
def ml1_ui_submartingale(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, Fn[a, real]]):
    "A uniformly integrable submartingale converges to a limit Z with X n below E(Z | F n)."
    h, ui = given(submartingale(M, P, F, X), uniformly_integrable(M, P, X))
    show(any(random_var(M, Z) and any(has_expect(M, P, Z, z) for z in real)
        and (P({w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) == 1) and converges_in_l1(M, P, X, Z)
        and all(implies(has_cond_expect(M, M, P, F(n), Z, V), any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), X(n, w) <= V(w)) for w in a) for N in mlsets)) for n in nat for V in mlfuns)
        for Z in mlfuns))
    d: submartingale(M, P, F, X) == (filtration(M, F) and all(random_var(F(k), X(k)) for k in nat) and all(any(has_expect(M, P, X(k), r) for r in real) for k in nat)
        and all(implies(B in F(k), implies(has_expect(M, P, lambda w: X(k, w) if w in B else 0, r), implies(has_expect(M, P, lambda w: X(Suc(k), w) if w in B else 0, s), r <= s))) for k in nat for B in mlsets for r in real for s in real)) = L.submartingale_def
    parts: (filtration(M, F) and all(random_var(F(k), X(k)) for k in nat) and all(any(has_expect(M, P, X(k), r) for r in real) for k in nat)
        and all(implies(B in F(k), implies(has_expect(M, P, lambda w: X(k, w) if w in B else 0, r), implies(has_expect(M, P, lambda w: X(Suc(k), w) if w in B else 0, s), r <= s))) for k in nat for B in mlsets for r in real for s in real)) = by(auto, d, h)
    fl: filtration(M, F) = L.conjD1(parts)
    rvs: all(random_var(F(k), X(k)) for k in nat) = L.conjD1(L.conjD2(parts))
    ints: all(any(has_expect(M, P, X(k), r) for r in real) for k in nat) = L.conjD1(L.conjD2(L.conjD2(parts)))
    Z, hZ = choose(L.ml1_ui_limit(h, ui))
    rz: random_var(M, Z) = L.conjD1(hZ)
    c2 = L.conjD2(hZ)
    zex: any(has_expect(M, P, Z, z) for z in real) = L.conjD1(c2)
    c3 = L.conjD2(c2)
    one: P({w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) == 1 = L.conjD1(c3)
    cl: converges_in_l1(M, P, X, Z) = L.conjD2(c3)
    z0, hz0 = choose(zex)
    sp = L.expect_space(hz0)
    for n in nat:
        for V in mlfuns:
            if has_cond_expect(M, M, P, F(n), Z, V):
                hc: has_cond_expect(M, M, P, F(n), Z, V)
                pc = L.cexp_parts(sp, hc)
                s = L.conjD1(pc)
                sub = L.conjD1(L.conjD2(pc))
                rv: random_var(F(n), V) = L.conjD1(L.conjD2(L.conjD2(pc)))
                prop = L.conjD2(L.conjD2(L.conjD2(L.conjD2(pc))))
                rx: random_var(F(n), X(n)) = rvs
                A = {w for w in a if V(w) < X(n, w)}
                aF: A in F(n) = L.event_rv_lt(s, rv, rx)
                aM: A in M = by(sub, aF)
                exn: any(has_expect(M, P, X(n), r) for r in real) = ints
                ex, hx = choose(exn)
                p, hp = choose(L.expect_restrict(hx, aM))
                zq, hzq = choose(L.expect_restrict(hz0, aM))
                hv: has_expect(M, P, lambda w: V(w) if w in A else 0, zq) = by(prop, aF, hzq)
                for m in nat:
                    ex2: any(has_expect(M, P, X(m), r) for r in real) = ints
                    r2, h2 = choose(ex2)
                    er: any(has_expect(M, P, lambda w: X(m, w) if w in A else 0, r) for r in real) = L.expect_restrict(h2, aM)
                sk: any(all(has_expect(M, P, lambda w: X(m, w) if w in A else 0, e(m)) for m in nat) for e in mlseqs) = by(L.skolem_thm, er)
                e, he = choose(sk)
                for m in nat:
                    em: has_expect(M, P, lambda w: X(m, w) if w in A else 0, e(m)) = he
                lim: seq_lim(e, zq) = L.ml1_set_limit(sp, cl, aM, em, hzq)
                for m in nat:
                    if n <= m:
                        nm: n <= m
                        em2: has_expect(M, P, lambda w: X(m, w) if w in A else 0, e(m)) = he
                        pm: p <= e(m) = L.ml1_sub_later(h, aF, nm, hp, em2)
                    al: implies(n <= m, p <= e(m)) = auto
                if zq < p:
                    lt: zq < p
                    pos: 0 < p - zq = linarith(lt)
                    N0, hN0 = choose(L.seq_lim_near(lim, pos))
                    m = max(n, N0)
                    k1: n <= m = by(auto)
                    k2: N0 <= m = by(auto)
                    pm: p <= e(m) = by(al, k1)
                    near: abs(e(m) - zq) < p - zq = by(hN0, k2)
                    bad: False = linarith(pm, near, L.real_abs_def(x=e(m) - zq))
                    pq1: p <= zq = by(auto, bad)
                else:
                    ge0: ~(zq < p)
                    pq2: p <= zq = linarith(ge0)
                pq: p <= zq = by(auto, pq1, pq2)
                dd: has_expect(M, P, lambda w: (X(n, w) if w in A else 0) - (V(w) if w in A else 0), p - zq) = L.expect_sub(hp, hv)
                for w in a:
                    mm: (w in A) == (V(w) < X(n, w)) = L.member_collect
                    if w in A:
                        ia: w in A
                        lt: V(w) < X(n, w) = by(auto, mm, ia)
                        v1: (X(n, w) if w in A else 0) == X(n, w) = L.if_P(ia)
                        v2: (V(w) if w in A else 0) == V(w) = L.if_P(ia)
                        n1: 0 <= (X(n, w) if w in A else 0) - (V(w) if w in A else 0) = linarith(v1, v2, lt)
                        z1: implies((X(n, w) if w in A else 0) - (V(w) if w in A else 0) == 0, ~(w in A)) = by(auto, v1, v2, lt, ia)
                    else:
                        ia: ~(w in A)
                        v1: (X(n, w) if w in A else 0) == 0 = L.if_not_P(ia)
                        v2: (V(w) if w in A else 0) == 0 = L.if_not_P(ia)
                        n2: 0 <= (X(n, w) if w in A else 0) - (V(w) if w in A else 0) = linarith(v1, v2)
                        z2: implies((X(n, w) if w in A else 0) - (V(w) if w in A else 0) == 0, ~(w in A)) = by(auto, ia)
                    nn: 0 <= (X(n, w) if w in A else 0) - (V(w) if w in A else 0) = by(auto, n1, n2)
                    zz: implies((X(n, w) if w in A else 0) - (V(w) if w in A else 0) == 0, ~(w in A)) = by(auto, z1, z2)
                ge: 0 <= p - zq = L.expect_nonneg(dd, nn)
                eq0: p - zq == 0 = linarith(ge, pq)
                dd0: has_expect(M, P, lambda w: (X(n, w) if w in A else 0) - (V(w) if w in A else 0), 0) = by(dd, eq0)
                zae: P({w for w in a if (X(n, w) if w in A else 0) - (V(w) if w in A else 0) == 0}) == 1 = L.expect_zero_ae(dd0, nn)
                pz: P(A) == 0 = L.ml1_null_of_one(sp, aM, L.expect_rv(dd0), zae, zz)
                for w in a:
                    if ~(w in A):
                        off: ~(w in A)
                        mm: (w in A) == (V(w) < X(n, w)) = L.member_collect
                        nl: ~(V(w) < X(n, w)) = by(auto, mm, off)
                        le: X(n, w) <= V(w) = linarith(nl)
                    al2: implies(~(w in A), X(n, w) <= V(w)) = auto
                all3: (A in F(n)) and (P(A) == 0) and all(implies(~(w in A), X(n, w) <= V(w)) for w in a) = by(auto, aF, pz, al2)
                res: any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), X(n, w) <= V(w)) for w in a) for N in mlsets) = by(all3, witness=A)
            al3: implies(has_cond_expect(M, M, P, F(n), Z, V), any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), X(n, w) <= V(w)) for w in a) for N in mlsets)) = auto
    fin: (random_var(M, Z) and any(has_expect(M, P, Z, z) for z in real)
        and (P({w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) == 1) and converges_in_l1(M, P, X, Z)
        and all(implies(has_cond_expect(M, M, P, F(n), Z, V), any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), X(n, w) <= V(w)) for w in a) for N in mlsets)) for n in nat for V in mlfuns)) = by(auto, rz, zex, one, cl, al3)
    return by(fin, witness=Z)

@theorem(theory='martingale_l1')
def ml1_ui_martingale(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, Fn[a, real]]):
    "Redig, Theorem 7.3, a to c: a uniformly integrable martingale is closed by its limit."
    h, ui = given(martingale(M, P, F, X), uniformly_integrable(M, P, X))
    show(any(random_var(M, Z) and any(has_expect(M, P, Z, z) for z in real)
        and (P({w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) == 1) and converges_in_l1(M, P, X, Z)
        and all(has_cond_expect(M, M, P, F(n), Z, X(n)) for n in nat)
        for Z in mlfuns))
    sm = L.martingale_submartingale(h)
    mc: martingale(M, P, F, X) == (filtration(M, F) and all(random_var(F(n), X(n)) for n in nat) and all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) and all(has_cond_expect(M, M, P, F(n), X(Suc(n)), X(n)) for n in nat)) = L.martingale_cond_expect
    parts: (filtration(M, F) and all(random_var(F(n), X(n)) for n in nat) and all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) and all(has_cond_expect(M, M, P, F(n), X(Suc(n)), X(n)) for n in nat)) = by(auto, mc, h)
    fl: filtration(M, F) = L.conjD1(parts)
    rvs: all(random_var(F(k), X(k)) for k in nat) = L.conjD1(L.conjD2(parts))
    ints: all(any(has_expect(M, P, X(k), r) for r in real) for k in nat) = L.conjD1(L.conjD2(L.conjD2(parts)))
    Z, hZ = choose(L.ml1_ui_limit(sm, ui))
    rz: random_var(M, Z) = L.conjD1(hZ)
    c2 = L.conjD2(hZ)
    zex: any(has_expect(M, P, Z, z) for z in real) = L.conjD1(c2)
    c3 = L.conjD2(c2)
    one: P({w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) == 1 = L.conjD1(c3)
    cl: converges_in_l1(M, P, X, Z) = L.conjD2(c3)
    z0, hz0 = choose(zex)
    sp = L.expect_space(hz0)
    for n in nat:
        sF: sigma_algebra(F(n)) = L.filtration_sigma(fl)
        for B in mlsets:
            if B in F(n):
                bF: B in F(n)
                bM: B in M = L.filtration_sub(fl, bF)
            sub: implies(B in F(n), B in M) = auto
        rx: random_var(F(n), X(n)) = rvs
        ex: any(has_expect(M, P, X(n), r) for r in real) = ints
        q, hq = choose(ex)
        for A in mlsets:
            for r in real:
                if (A in F(n)) and has_expect(M, P, lambda w: Z(w) if w in A else 0, r):
                    hh: (A in F(n)) and has_expect(M, P, lambda w: Z(w) if w in A else 0, r)
                    aF: A in F(n) = L.conjD1(hh)
                    hr: has_expect(M, P, lambda w: Z(w) if w in A else 0, r) = L.conjD2(hh)
                    aM: A in M = by(sub, aF)
                    p, hp = choose(L.expect_restrict(hq, aM))
                    for m in nat:
                        ex2: any(has_expect(M, P, X(m), s) for s in real) = ints
                        r2, h2 = choose(ex2)
                        er: any(has_expect(M, P, lambda w: X(m, w) if w in A else 0, s) for s in real) = L.expect_restrict(h2, aM)
                    sk: any(all(has_expect(M, P, lambda w: X(m, w) if w in A else 0, e(m)) for m in nat) for e in mlseqs) = by(L.skolem_thm, er)
                    e, he = choose(sk)
                    for m in nat:
                        em: has_expect(M, P, lambda w: X(m, w) if w in A else 0, e(m)) = he
                    lim: seq_lim(e, r) = L.ml1_set_limit(sp, cl, aM, em, hr)
                    for m in nat:
                        if n <= m:
                            nm: n <= m
                            lc: has_cond_expect(M, M, P, F(n), X(m), X(n)) = L.martingale_later(h, nm)
                            pc = L.cexp_parts(sp, lc)
                            prop = L.conjD2(L.conjD2(L.conjD2(L.conjD2(pc))))
                            em2: has_expect(M, P, lambda w: X(m, w) if w in A else 0, e(m)) = he
                            xn: has_expect(M, P, lambda w: X(n, w) if w in A else 0, e(m)) = by(prop, aF, em2)
                            ev: e(m) == p = L.expect_unique(xn, hp)
                        al: implies(n <= m, e(m) == p) = auto
                    lp: seq_lim(e, p) = L.seq_lim_eventually(al)
                    rp: p == r = L.seq_lim_unique(lp, lim)
                    fin: has_expect(M, P, lambda w: X(n, w) if w in A else 0, r) = by(hp, rp)
                al4: implies(A in F(n), implies(has_expect(M, P, lambda w: Z(w) if w in A else 0, r), has_expect(M, P, lambda w: X(n, w) if w in A else 0, r))) = auto
        cn: has_cond_expect(M, M, P, F(n), Z, X(n)) = L.cond_expect_of_expect(hz0, hq, sF, sub, rx, al4)
    fin: (random_var(M, Z) and any(has_expect(M, P, Z, z) for z in real)
        and (P({w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) == 1) and converges_in_l1(M, P, X, Z)
        and all(has_cond_expect(M, M, P, F(n), Z, X(n)) for n in nat)) = by(auto, rz, zex, one, cl, cn)
    return by(fin, witness=Z)

# The four implications of Theorem 7.3.

@theorem(theory='martingale_l1')
def ml1_ui_l1(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, Fn[a, real]]):
    "Redig, Theorem 7.3, a to b: a uniformly integrable martingale converges in L^1."
    h, ui = given(martingale(M, P, F, X), uniformly_integrable(M, P, X))
    show(any(random_var(M, Z) and converges_in_l1(M, P, X, Z) for Z in mlfuns))
    Z, hZ = choose(L.ml1_ui_martingale(h, ui))
    rz: random_var(M, Z) = L.conjD1(hZ)
    cl: converges_in_l1(M, P, X, Z) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(hZ))))
    both: random_var(M, Z) and converges_in_l1(M, P, X, Z) = L.conjI(rz, cl)
    return by(both, witness=Z)

@theorem(theory='martingale_l1')
def ml1_l1_ui(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, Fn[a, real]], Z: Fn[a, real]):
    "A martingale that converges in L^1 is uniformly integrable."
    h, cl = given(martingale(M, P, F, X), converges_in_l1(M, P, X, Z))
    show(uniformly_integrable(M, P, X))
    mc: martingale(M, P, F, X) == (filtration(M, F) and all(random_var(F(n), X(n)) for n in nat) and all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) and all(has_cond_expect(M, M, P, F(n), X(Suc(n)), X(n)) for n in nat)) = L.martingale_cond_expect
    parts: (filtration(M, F) and all(random_var(F(n), X(n)) for n in nat) and all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) and all(has_cond_expect(M, M, P, F(n), X(Suc(n)), X(n)) for n in nat)) = by(auto, mc, h)
    ints: all(any(has_expect(M, P, X(k), r) for r in real) for k in nat) = L.conjD1(L.conjD2(L.conjD2(parts)))
    e0: any(has_expect(M, P, X(0), r) for r in real) = ints
    r0, h0 = choose(e0)
    sp = L.expect_space(h0)
    mm = L.conjD1(L.conjD1(L.is_measure_prob_space(sp)))
    d: converges_in_l1(M, P, X, Z) == (all(any(has_lebesgue_integral(M, P, lambda w: X(n, w) - Z(w), s) for s in real) for n in nat)
        and any(all(has_lebesgue_integral(M, P, lambda w: abs(X(n, w) - Z(w)), r(n)) for n in nat) and seq_lim(r, 0) for r in mlseqs)) = L.converges_in_l1_def
    both: (all(any(has_lebesgue_integral(M, P, lambda w: X(n, w) - Z(w), s) for s in real) for n in nat) and any(all(has_lebesgue_integral(M, P, lambda w: abs(X(n, w) - Z(w)), r(n)) for n in nat) and seq_lim(r, 0) for r in mlseqs)) = by(auto, d, cl)
    hdiff: all(any(has_lebesgue_integral(M, P, lambda w: X(n, w) - Z(w), s) for s in real) for n in nat) = L.conjD1(both)
    d0: any(has_lebesgue_integral(M, P, lambda w: X(0, w) - Z(w), s) for s in real) = hdiff
    s, hs = choose(d0)
    es: has_expect(M, P, lambda w: X(0, w) - Z(w), s) = by(L.ml1_lint(sp), hs)
    ez: has_expect(M, P, lambda w: X(0, w) - (X(0, w) - Z(w)), r0 - s) = L.expect_sub(h0, es)
    for w in a:
        q: X(0, w) - (X(0, w) - Z(w)) == Z(w) = linarith
    rs: r0 - s == r0 - s = L.eq_refl
    hz: has_expect(M, P, Z, r0 - s) = L.expect_same(ez, q, rs)
    lz: has_lebesgue_integral(M, P, Z, r0 - s) = by(L.ml1_lint(sp), hz)
    zex: any(has_lebesgue_integral(M, P, Z, t) for t in real) = by(lz, witness=r0 - s)
    return L.modes_vitali_forward(mm, zex, cl)

@theorem(theory='martingale_l1')
def ml1_l1_closed(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, Fn[a, real]], Y: Fn[a, real]):
    "Redig, Theorem 7.3, b to c: a martingale that converges in L^1 is closed by its limit."
    h, cl = given(martingale(M, P, F, X), converges_in_l1(M, P, X, Y))
    show(any(random_var(M, Z) and any(has_expect(M, P, Z, z) for z in real)
        and (P({w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) == 1) and converges_in_l1(M, P, X, Z)
        and all(has_cond_expect(M, M, P, F(n), Z, X(n)) for n in nat)
        for Z in mlfuns))
    ui = L.ml1_l1_ui(h, cl)
    return L.ml1_ui_martingale(h, ui)

@theorem(theory='martingale_l1')
def ml1_closed_ui(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, Fn[a, real]], Y: Fn[a, real], y: real):
    "Redig, Theorem 7.3, d to a: a closed martingale is uniformly integrable."
    hy, h = given(has_expect(M, P, Y, y), all(has_cond_expect(M, M, P, F(n), Y, X(n)) for n in nat))
    show(uniformly_integrable(M, P, X))
    return L.ml1_family(hy, h)

@theorem(theory='martingale_l1')
def ml1_cond_martingale(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, Fn[a, real]], Y: Fn[a, real], y: real):
    "The conditional expectations along a filtration form a uniformly integrable martingale."
    hy, fl, h = given(has_expect(M, P, Y, y), filtration(M, F), all(has_cond_expect(M, M, P, F(n), Y, X(n)) for n in nat))
    show(martingale(M, P, F, X) and uniformly_integrable(M, P, X))
    mt = L.martingale_of_cond_expect(hy, fl, h)
    ui = L.ml1_closed_ui(hy, h)
    return L.conjI(mt, ui)

# Levy's theorem.

@theorem(theory='martingale_l1')
def ml1_limit_function(G: Set[Set[a]], X: Fn[nat, Fn[a, real]]):
    "A measurable function that is the limit wherever the sequence converges."
    sg, rx = given(sigma_algebra(G), all(random_var(G, X(n)) for n in nat))
    show(any(random_var(G, V) and all(implies(any(seq_lim(lambda n: X(n, w), l) for l in real), seq_lim(lambda n: X(n, w), V(w))) for w in a) for V in mlfuns))
    C = {w for w in a if any(seq_lim(lambda n: X(n, w), l) for l in real)}
    cG: C in G = L.event_converges(sg, rx)
    for w in a:
        mc: (w in C) == any(seq_lim(lambda n: X(n, w), l) for l in real) = L.member_collect
        if w in C:
            ic: w in C
            ex: any(seq_lim(lambda n: X(n, w), l) for l in real) = by(auto, mc, ic)
            l0, hl = choose(ex)
            imp: implies(w in C, seq_lim(lambda n: X(n, w), l0)) = by(auto, hl)
            r1: any(implies(w in C, seq_lim(lambda n: X(n, w), v)) and implies(~(w in C), v == 0) for v in real) = by(auto, imp, ic, witness=l0)
        else:
            ic: ~(w in C)
            z0: real(0) == 0 = auto
            r2: any(implies(w in C, seq_lim(lambda n: X(n, w), v)) and implies(~(w in C), v == 0) for v in real) = by(auto, ic, z0, witness=real(0))
        each: any(implies(w in C, seq_lim(lambda n: X(n, w), v)) and implies(~(w in C), v == 0) for v in real) = by(auto, r1, r2)
    sk: any(all(implies(w in C, seq_lim(lambda n: X(n, w), V(w))) and implies(~(w in C), V(w) == 0) for w in a) for V in mlfuns) = by(L.skolem_thm, each)
    V, hV = choose(sk)
    W = lambda n, w: X(n, w) if w in C else 0
    for n in nat:
        rn: random_var(G, lambda w: X(n, w) if w in C else 0) = L.rv_restrict(sg, cG, rx)
    for w in a:
        hv: implies(w in C, seq_lim(lambda n: X(n, w), V(w))) and implies(~(w in C), V(w) == 0) = hV
        if w in C:
            ic: w in C
            i1: implies(w in C, seq_lim(lambda n: X(n, w), V(w))) = L.conjD1(hv)
            lim: seq_lim(lambda n: X(n, w), V(w)) = by(i1, ic)
            for n in nat:
                q1: (X(n, w) if w in C else 0) == X(n, w) = L.if_P(ic)
                q: X(n, w) == (X(n, w) if w in C else 0) = by(auto, q1)
            l1: seq_lim(lambda n: X(n, w) if w in C else 0, V(w)) = L.seq_lim_same(lim, q)
        else:
            ic: ~(w in C)
            i2: implies(~(w in C), V(w) == 0) = L.conjD2(hv)
            z: V(w) == 0 = by(i2, ic)
            for n in nat:
                q: (X(n, w) if w in C else 0) == 0 = L.if_not_P(ic)
            l0: seq_lim(lambda n: X(n, w) if w in C else 0, 0) = L.modes_seq_lim_const(q)
            l2: seq_lim(lambda n: X(n, w) if w in C else 0, V(w)) = by(l0, z)
        lw: seq_lim(lambda n: X(n, w) if w in C else 0, V(w)) = by(auto, l1, l2)
    rv: random_var(G, V) = L.rv_limit(sg, rn, lw)
    for w in a:
        mc: (w in C) == any(seq_lim(lambda n: X(n, w), l) for l in real) = L.member_collect
        hv2: implies(w in C, seq_lim(lambda n: X(n, w), V(w))) and implies(~(w in C), V(w) == 0) = hV
        if any(seq_lim(lambda n: X(n, w), l) for l in real):
            ex: any(seq_lim(lambda n: X(n, w), l) for l in real)
            ic: w in C = by(auto, mc, ex)
            i3: implies(w in C, seq_lim(lambda n: X(n, w), V(w))) = L.conjD1(hv2)
            lim: seq_lim(lambda n: X(n, w), V(w)) = by(i3, ic)
        al: implies(any(seq_lim(lambda n: X(n, w), l) for l in real), seq_lim(lambda n: X(n, w), V(w))) = auto
    fin: random_var(G, V) and all(implies(any(seq_lim(lambda n: X(n, w), l) for l in real), seq_lim(lambda n: X(n, w), V(w))) for w in a) = L.conjI(rv, al)
    return by(fin, witness=V)

@theorem(theory='martingale_l1')
def ml1_levy(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, Fn[a, real]], Z: Fn[a, real], W: Fn[a, real], z: real):
    "Redig, Proposition 7.1, Levy: E(Z | F n) tends to E(Z | F_inf) almost surely and in L^1."
    hz, fl, h, hw = given(has_expect(M, P, Z, z), filtration(M, F), all(has_cond_expect(M, M, P, F(n), Z, X(n)) for n in nat),
        has_cond_expect(M, M, P, F_inf(F), Z, W))
    show(converges_in_l1(M, P, X, W) and (P({w for w in a if seq_lim(lambda n: X(n, w), W(w))}) == 1))
    sp = L.expect_space(hz)
    sg = L.prob_space_sigma(sp)
    pm = L.ml1_cond_martingale(hz, fl, h)
    mt: martingale(M, P, F, X) = L.conjD1(pm)
    ui: uniformly_integrable(M, P, X) = L.conjD2(pm)
    Y, hY = choose(L.ml1_ui_martingale(mt, ui))
    ry: random_var(M, Y) = L.conjD1(hY)
    c2 = L.conjD2(hY)
    yex: any(has_expect(M, P, Y, r) for r in real) = L.conjD1(c2)
    c3 = L.conjD2(c2)
    one: P({w for w in a if seq_lim(lambda n: X(n, w), Y(w))}) == 1 = L.conjD1(c3)
    ycl: all(has_cond_expect(M, M, P, F(n), Y, X(n)) for n in nat) = L.conjD2(L.conjD2(c3))
    fsg = L.stop_F_inf_sigma(F=F)
    for n in nat:
        hc: has_cond_expect(M, M, P, F(n), Z, X(n)) = h
        pc = L.cexp_parts(sp, hc)
        rx: random_var(F(n), X(n)) = L.conjD1(L.conjD2(L.conjD2(pc)))
        for B in mlsets:
            if B in F(n):
                bF: B in F(n)
                bI: B in F_inf(F) = L.stop_F_inf_member(bF)
                bM: B in M = L.filtration_sub(fl, bF)
                bb: (B in F_inf(F)) and (B in M) = L.conjI(bI, bM)
            both_: implies(B in F(n), (B in F_inf(F)) and (B in M)) = auto
            if B in F(n):
                bF2: B in F(n)
                c2_: (B in F_inf(F)) and (B in M) = by(both_, bF2)
                i1: B in F_inf(F) = L.conjD1(c2_)
            up: implies(B in F(n), B in F_inf(F)) = auto
            if B in F(n):
                bF3: B in F(n)
                c3_: (B in F_inf(F)) and (B in M) = by(both_, bF3)
                i2: B in M = L.conjD2(c3_)
            subM: implies(B in F(n), B in M) = auto
        rxi: random_var(F_inf(F), X(n)) = L.cond_rv_larger(rx, up)
        rxm: random_var(M, X(n)) = L.cond_rv_larger(rx, subM)
    for B in mlsets:
        if B in F_inf(F):
            bI: B in F_inf(F)
            bM: B in M = L.stop_F_inf_events(fl, bI)
        subI: implies(B in F_inf(F), B in M) = auto
    lf = L.ml1_limit_function(fsg, rxi)
    V, hV = choose(lf)
    rvI: random_var(F_inf(F), V) = L.conjD1(hV)
    vlim: all(implies(any(seq_lim(lambda n: X(n, w), l) for l in real), seq_lim(lambda n: X(n, w), V(w))) for w in a) = L.conjD2(hV)
    rvM: random_var(M, V) = L.cond_rv_larger(rvI, subI)
    E = {w for w in a if seq_lim(lambda n: X(n, w), Y(w))}
    eM: E in M = L.event_seq_lim(sg, rxm, ry)
    Q = {w for w in a if Y(w) == V(w)}
    qM: Q in M = L.event_rv_eq(sg, ry, rvM)
    for w in a:
        me: (w in E) == seq_lim(lambda n: X(n, w), Y(w)) = L.member_collect
        mq: (w in Q) == (Y(w) == V(w)) = L.member_collect
        if w in E:
            ie: w in E
            ly: seq_lim(lambda n: X(n, w), Y(w)) = by(auto, me, ie)
            ex: any(seq_lim(lambda n: X(n, w), l) for l in real) = by(ly, witness=Y(w))
            lv: seq_lim(lambda n: X(n, w), V(w)) = by(vlim, ex)
            q: Y(w) == V(w) = L.seq_lim_unique(ly, lv)
            iq: w in Q = by(auto, mq, q)
        eq_: implies(w in E, w in Q) = auto
    le: P(E) <= P(Q) = L.prob_mono(sp, eM, qM, eq_)
    le1: P(Q) <= 1 = L.prob_le_1(sp, qM)
    qone: P(Q) == 1 = linarith(le, le1, one)
    y0, hy0 = choose(yex)
    hv: has_expect(M, P, V, y0) = L.expect_ae_same(hy0, rvM, qone)
    # V is a conditional expectation given F_inf
    D = measurable_sets(M)
    for B in mlsets:
        if B in M:
            bm: B in M
            om: measure_on(M, M, P) and (P(Set[a].univ) == 1) = by(auto, L.measure_on_prob(M, P), sp)
            mo: measure_on(M, M, P) = L.conjD1(om)
            bd: B in measurable_sets(M) = L.measure_on_largest(mo, bm)
        md: implies(B in M, B in measurable_sets(M)) = auto
    lz: has_lebesgue_integral(M, P, Z, z) = by(L.ml1_lint(sp), hz)
    lv2: has_lebesgue_integral(M, P, V, y0) = by(L.ml1_lint(sp), hv)
    H = {S for S in mlsets if any(S in F(n) for n in nat)}
    for S in mlsets:
        mh: (S in H) == any(S in F(n) for n in nat) = L.member_collect
        if S in H:
            ih: S in H
            ex: any(S in F(n) for n in nat) = by(auto, mh, ih)
            n, hn = choose(ex)
            sm: S in M = L.filtration_sub(fl, hn)
            sd: S in measurable_sets(M) = by(md, sm)
        h1: implies(S in H, S in measurable_sets(M)) = auto
        for T in mlsets:
            mt_: (T in H) == any(T in F(n) for n in nat) = L.member_collect
            mst: ({w for w in a if (w in S) and (w in T)} in H) == any({w for w in a if (w in S) and (w in T)} in F(n) for n in nat) = L.member_collect
            if (S in H) and (T in H):
                both: (S in H) and (T in H)
                e1: any(S in F(n) for n in nat) = by(auto, mh, L.conjD1(both))
                e2: any(T in F(n) for n in nat) = by(auto, mt_, L.conjD2(both))
                i, hi = choose(e1)
                k, hk = choose(e2)
                c1: i <= i + k = linarith
                c2_: k <= i + k = linarith
                si: S in F(i + k) = L.filtration_later(fl, hi, c1)
                tk: T in F(i + k) = L.filtration_later(fl, hk, c2_)
                sa: sigma_algebra(F(i + k)) = L.filtration_sigma(fl)
                it: S & T in F(i + k) = L.measure_sigma_inter(sa, si, tk)
                ee: S & T == {w for w in a if (w in S) and (w in T)} = L.inter_def
                fin: {w for w in a if (w in S) and (w in T)} in F(i + k) = by(it, ee)
                ex3: any({w for w in a if (w in S) and (w in T)} in F(n) for n in nat) = by(fin, witness=i + k)
                res: {w for w in a if (w in S) and (w in T)} in H = by(auto, mst, ex3)
            h2: implies((S in H) and (T in H), {w for w in a if (w in S) and (w in T)} in H) = auto
        for t in real:
            if (S in H) and has_lebesgue_integral(M, P, lambda w: Z(w) if w in S else 0, t):
                hh: (S in H) and has_lebesgue_integral(M, P, lambda w: Z(w) if w in S else 0, t)
                ih: S in H = L.conjD1(hh)
                ex: any(S in F(n) for n in nat) = by(auto, mh, ih)
                n, hn = choose(ex)
                sm: S in M = L.filtration_sub(fl, hn)
                ez: has_expect(M, P, lambda w: Z(w) if w in S else 0, t) = by(L.ml1_lint(sp), L.conjD2(hh))
                hc: has_cond_expect(M, M, P, F(n), Z, X(n)) = h
                pc = L.cexp_parts(sp, hc)
                pz = L.conjD2(L.conjD2(L.conjD2(L.conjD2(pc))))
                ex_: has_expect(M, P, lambda w: X(n, w) if w in S else 0, t) = by(pz, hn, ez)
                yc: has_cond_expect(M, M, P, F(n), Y, X(n)) = ycl
                py = L.cexp_parts(sp, yc)
                prop = L.conjD2(L.conjD2(L.conjD2(L.conjD2(py))))
                u, hu = choose(L.expect_restrict(hy0, sm))
                xu: has_expect(M, P, lambda w: X(n, w) if w in S else 0, u) = by(prop, hn, hu)
                ut: u == t = L.expect_unique(xu, ex_)
                ey: has_expect(M, P, lambda w: Y(w) if w in S else 0, t) = by(hu, ut)
                rrv: random_var(M, lambda w: V(w) if w in S else 0) = L.rv_restrict(sg, sm, rvM)
                R = {w for w in a if (Y(w) if w in S else 0) == (V(w) if w in S else 0)}
                ryr: random_var(M, lambda w: Y(w) if w in S else 0) = L.rv_restrict(sg, sm, ry)
                rM: R in M = L.event_rv_eq(sg, ryr, rrv)
                for w in a:
                    mr: (w in R) == ((Y(w) if w in S else 0) == (V(w) if w in S else 0)) = L.member_collect
                    mq: (w in Q) == (Y(w) == V(w)) = L.member_collect
                    if w in Q:
                        iq: w in Q
                        yv: Y(w) == V(w) = by(auto, mq, iq)
                        if w in S:
                            is_: w in S
                            v1: (Y(w) if w in S else 0) == Y(w) = L.if_P(is_)
                            v2: (V(w) if w in S else 0) == V(w) = L.if_P(is_)
                            s1: (Y(w) if w in S else 0) == (V(w) if w in S else 0) = linarith(v1, v2, yv)
                        else:
                            is_: ~(w in S)
                            v1: (Y(w) if w in S else 0) == 0 = L.if_not_P(is_)
                            v2: (V(w) if w in S else 0) == 0 = L.if_not_P(is_)
                            s2: (Y(w) if w in S else 0) == (V(w) if w in S else 0) = linarith(v1, v2)
                        s3: (Y(w) if w in S else 0) == (V(w) if w in S else 0) = by(auto, s1, s2)
                        ir: w in R = by(auto, mr, s3)
                    qr: implies(w in Q, w in R) = auto
                l1: P(Q) <= P(R) = L.prob_mono(sp, qM, rM, qr)
                l2: P(R) <= 1 = L.prob_le_1(sp, rM)
                rone: P(R) == 1 = linarith(l1, l2, qone)
                ev: has_expect(M, P, lambda w: V(w) if w in S else 0, t) = L.expect_ae_same(ey, rrv, rone)
                fv: has_lebesgue_integral(M, P, lambda w: V(w) if w in S else 0, t) = by(L.ml1_lint(sp), ev)
            h3: implies(S in H, implies(has_lebesgue_integral(M, P, lambda w: Z(w) if w in S else 0, t), has_lebesgue_integral(M, P, lambda w: V(w) if w in S else 0, t))) = auto
    u0: Set[a].univ in F(0) = L.conjD1(L.sigma_algebra_def(L.filtration_sigma(fl, k=0)))
    mu: (Set[a].univ in H) == any(Set[a].univ in F(n) for n in nat) = L.member_collect
    ux: any(Set[a].univ in F(n) for n in nat) = by(u0, witness=0)
    uH: Set[a].univ in H = by(auto, mu, ux)
    for A in mlsets:
        if A in F_inf(F):
            aI: A in F_inf(F)
            aM: A in M = by(subI, aI)
            ad: A in measurable_sets(M) = by(md, aM)
            for C in mlfams:
                if sigma_algebra(C) and all(implies(S in H, S in C) for S in mlsets):
                    hc_: sigma_algebra(C) and all(implies(S in H, S in C) for S in mlsets)
                    cs: sigma_algebra(C) = L.conjD1(hc_)
                    ch = L.conjD2(hc_)
                    for n in nat:
                        for B in mlsets:
                            mb: (B in H) == any(B in F(k) for k in nat) = L.member_collect
                            if B in F(n):
                                bn: B in F(n)
                                bx: any(B in F(k) for k in nat) = by(bn, witness=n)
                                bh: B in H = by(auto, mb, bx)
                                bc: B in C = by(ch, bh)
                            al_: implies(B in F(n), B in C) = auto
                    ac: A in C = L.stop_F_inf_least(cs, al_, aI)
                gen: implies(sigma_algebra(C) and all(implies(S in H, S in C) for S in mlsets), A in C) = auto
            res: all(implies(has_lebesgue_integral(M, P, lambda w: Z(w) if w in A else 0, t), has_lebesgue_integral(M, P, lambda w: V(w) if w in A else 0, t)) for t in real) = L.integral_eq_on_generated(lz, lv2, h1, h2, uH, h3, gen, ad)
        al6: implies(A in F_inf(F), all(implies(has_lebesgue_integral(M, P, lambda w: Z(w) if w in A else 0, t), has_lebesgue_integral(M, P, lambda w: V(w) if w in A else 0, t)) for t in real)) = auto
    for A in mlsets:
        for r in real:
            if (A in F_inf(F)) and has_expect(M, P, lambda w: Z(w) if w in A else 0, r):
                hh: (A in F_inf(F)) and has_expect(M, P, lambda w: Z(w) if w in A else 0, r)
                aI: A in F_inf(F) = L.conjD1(hh)
                zl: has_lebesgue_integral(M, P, lambda w: Z(w) if w in A else 0, r) = by(L.ml1_lint(sp), L.conjD2(hh))
                each: all(implies(has_lebesgue_integral(M, P, lambda w: Z(w) if w in A else 0, t), has_lebesgue_integral(M, P, lambda w: V(w) if w in A else 0, t)) for t in real) = by(al6, aI)
                vl: has_lebesgue_integral(M, P, lambda w: V(w) if w in A else 0, r) = by(each, zl)
                vv: has_expect(M, P, lambda w: V(w) if w in A else 0, r) = by(L.ml1_lint(sp), vl)
            al7: implies(A in F_inf(F), implies(has_expect(M, P, lambda w: Z(w) if w in A else 0, r), has_expect(M, P, lambda w: V(w) if w in A else 0, r))) = auto
    cv: has_cond_expect(M, M, P, F_inf(F), Z, V) = L.cond_expect_of_expect(hz, hv, fsg, subI, rvI, al7)
    un = L.cond_expect_unique(cv, hw)
    N, hN = choose(un)
    nM: N in M = L.conjD1(L.conjD2(hN))
    nz: P(N) == 0 = L.conjD1(L.conjD2(L.conjD2(hN)))
    vw = L.conjD2(L.conjD2(L.conjD2(hN)))
    pw = L.cexp_parts(sp, hw)
    rwI: random_var(F_inf(F), W) = L.conjD1(L.conjD2(L.conjD2(pw)))
    rwM: random_var(M, W) = L.cond_rv_larger(rwI, subI)
    G2 = {w for w in a if seq_lim(lambda n: X(n, w), W(w))}
    gM: G2 in M = L.event_seq_lim(sg, rxm, rwM)
    for w in a:
        mE: (w in E) == seq_lim(lambda n: X(n, w), Y(w)) = L.member_collect
        mG: (w in G2) == seq_lim(lambda n: X(n, w), W(w)) = L.member_collect
        if (w in E) and ~(w in N):
            both2: (w in E) and ~(w in N)
            ly: seq_lim(lambda n: X(n, w), Y(w)) = by(auto, mE, L.conjD1(both2))
            nn_: ~(w in N) = L.conjD2(both2)
            ex: any(seq_lim(lambda n: X(n, w), l) for l in real) = by(ly, witness=Y(w))
            lv: seq_lim(lambda n: X(n, w), V(w)) = by(vlim, ex)
            eqv: V(w) == W(w) = by(vw, nn_)
            lw: seq_lim(lambda n: X(n, w), W(w)) = L.seq_lim_value(lv, eqv)
            ig: w in G2 = by(auto, mG, lw)
        ig_: implies((w in E) and ~(w in N), w in G2) = auto
    gone: P(G2) == 1 = L.ml1_prob_off(sp, nM, nz, eM, one, gM, ig_)
    aeW: almost_everywhere(M, P, lambda w: seq_lim(lambda n: X(n, w), W(w))) = L.ml1_ae(sp, gM, gone)
    mu_: is_measure(M, P) = L.conjD1(L.conjD1(L.is_measure_prob_space(sp)))
    for n in nat:
        hc: has_cond_expect(M, M, P, F(n), Z, X(n)) = h
        pc = L.cexp_parts(sp, hc)
        ex = L.conjD1(L.conjD2(L.conjD2(L.conjD2(pc))))
        p, hp = choose(ex)
        lb: has_lebesgue_integral(M, P, X(n), p) = by(L.ml1_lint(sp), L.conjD2(hp))
        lbx: any(has_lebesgue_integral(M, P, X(n), r) for r in real) = by(lb, witness=p)
    rwm: random_var(measurable_sets(M), W) = L.ml1_msets(sp, rwM)
    vit = L.vitali_convergence_prob(sp, lbx, rwm, aeW)
    both3: any(has_lebesgue_integral(M, P, W, t) for t in real) and converges_in_l1(M, P, X, W) = by(auto, vit, ui)
    clw: converges_in_l1(M, P, X, W) = L.conjD2(both3)
    return L.conjI(clw, gone)

@theorem(theory='martingale_l1')
def ml1_levy_measurable(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, Fn[a, real]], Z: Fn[a, real], z: real):
    "A variable measurable for F_inf is the limit of its conditional expectations."
    hz, fl, h, rz = given(has_expect(M, P, Z, z), filtration(M, F), all(has_cond_expect(M, M, P, F(n), Z, X(n)) for n in nat),
        random_var(F_inf(F), Z))
    show(converges_in_l1(M, P, X, Z) and (P({w for w in a if seq_lim(lambda n: X(n, w), Z(w))}) == 1))
    sp = L.expect_space(hz)
    for B in mlsets:
        if B in F_inf(F):
            bI: B in F_inf(F)
            bM: B in M = L.stop_F_inf_events(fl, bI)
        subI: implies(B in F_inf(F), B in M) = auto
    fsg = L.stop_F_inf_sigma(F=F)
    om: measure_on(M, M, P) and (P(Set[a].univ) == 1) = by(auto, L.measure_on_prob(M, P), sp)
    mo: measure_on(M, M, P) = L.conjD1(om)
    rzM: random_var(M, Z) = L.cond_rv_larger(rz, subI)
    zl: has_lebesgue_integral(M, P, Z, z) = by(L.ml1_lint(sp), hz)
    zo: has_integral_on(M, M, P, Z, z) = L.has_integral_on_intro(mo, rzM, zl)
    cs: has_cond_expect(M, M, P, F_inf(F), Z, Z) = L.cond_expect_self(fsg, subI, zo, rz)
    return L.ml1_levy(hz, fl, h, cs)

@theorem(theory='martingale_l1')
def ml1_levy_zero_one(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, Fn[a, real]], A: Set[a]):
    "Levy's zero-one law: P(A | F n) tends to the indicator of an event A of F_inf."
    sp, fl, aI, h = given(prob_space(M, P), filtration(M, F), A in F_inf(F),
        all(has_cond_expect(M, M, P, F(n), lambda w: real(1) if w in A else real(0), X(n)) for n in nat))
    show(converges_in_l1(M, P, X, lambda w: real(1) if w in A else real(0))
        and (P({w for w in a if seq_lim(lambda n: X(n, w), real(1) if w in A else real(0))}) == 1))
    sg = L.prob_space_sigma(sp)
    fsg = L.stop_F_inf_sigma(F=F)
    ri: random_var(F_inf(F), lambda w: real(1) if w in A else real(0)) = L.rv_indicator(fsg, aI)
    aM: A in M = L.stop_F_inf_events(fl, aI)
    one: has_expect(M, P, lambda w: real(1), 1) = L.expect_const(sp)
    ex = L.expect_restrict(one, aM)
    z, hz = choose(ex)
    return L.ml1_levy_measurable(hz, fl, h, ri)

@theorem(theory='martingale_l1')
def ml1_ifx(Q: bool, x: real):
    h = given(x == 0)
    show((x if Q else 0) == x)
    if Q:
        q: Q
        e1: (x if Q else 0) == x = L.if_P(q)
    else:
        q: ~Q
        v: (x if Q else 0) == 0 = L.if_not_P(q)
        e2: (x if Q else 0) == x = linarith(v, h)
    return by(auto, e1, e2)

@theorem(theory='martingale_l1')
def ml1_ifz(Q: bool, x: real):
    h = given(x == 0)
    show((x if Q else 0) == 0)
    if Q:
        q: Q
        v: (x if Q else 0) == x = L.if_P(q)
        e1: (x if Q else 0) == 0 = linarith(v, h)
    else:
        q: ~Q
        e2: (x if Q else 0) == 0 = L.if_not_P(q)
    return by(auto, e1, e2)

# A martingale that converges everywhere but not in L^1.

@theorem(theory='martingale_l1')
def ml1_spike(F: Fn[nat, Set[Set[real]]], X: Fn[nat, Fn[real, real]]):
    """On the uniform law on [0, 1] the variables 2^n on (0, 2^-n] form a martingale with mean 1
    that tends to 0 everywhere and is not uniformly integrable."""
    hF, hX = given(all((A in F(n)) == ((A in borel_reals) and (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in A) for t in real)
            or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in A)) for t in real))) for n in nat for A in Set[real]),
        all(X(n, t) == (power(real(2), n) if (0 < t) and (t <= power(real(1) / 2, n)) else 0) for n in nat for t in real))
    show(martingale(borel_reals, uniform_prob(real(0), real(1)), F, X)
        and all(has_expect(borel_reals, uniform_prob(real(0), real(1)), X(n), 1) for n in nat)
        and all(seq_lim(lambda n: X(n, t), 0) for t in real)
        and ~uniformly_integrable(borel_reals, uniform_prob(real(0), real(1)), X))
    M = borel_reals
    P = uniform_prob(real(0), real(1))
    u01: real(0) < 1 = linarith
    sp: prob_space(M, P) = L.uniform_space(u01)
    sg = L.prob_space_sigma(sp)
    mm = L.conjD1(L.conjD1(L.is_measure_prob_space(sp)))
    rid = L.borel_id()
    for n in nat:
        cp: (0 < power(real(1) / 2, n)) and (power(real(1) / 2, Suc(n)) == power(real(1) / 2, n) / 2) = L.banach_half_powers
        cpos: 0 < power(real(1) / 2, n) = L.conjD1(cp)
        le1: power(real(1) / 2, n) <= 1 = L.real_pow_1_le(x=real(1) / 2, n=n)
    for n in nat:
        C = {t for t in real if (0 < t) and (t <= power(real(1) / 2, n))}
        for t in real:
            mc: (t in C) == ((0 < t) and (t <= power(real(1) / 2, n))) = L.member_collect
    # the cells are Borel sets with probability 2^-n
    for n in nat:
        C = {t for t in real if (0 < t) and (t <= power(real(1) / 2, n))}
        Lo = {t for t in real if 0 < t}
        Hi = {t for t in real if t <= power(real(1) / 2, n)}
        lo: Lo in M = L.rv_gt(sg, rid)
        hi: Hi in M = L.rv_le(rid)
        both: {t for t in real if (0 < t) and (t <= power(real(1) / 2, n))} in M = L.event_and(sg, L.event_member(lo), L.event_member(hi))
    for n in nat:
        cM: {t for t in real if (0 < t) and (t <= power(real(1) / 2, n))} in M = both
    for n in nat:
        cr = real_closed_interval(real(0), power(real(1) / 2, n))
        cz = real_closed_interval(real(0), real(0))
        C = {t for t in real if (0 < t) and (t <= power(real(1) / 2, n))}
        z0: real(0) <= 0 = auto
        hp_cpos: (0 < power(real(1) / 2, n)) and (power(real(1) / 2, Suc(n)) == power(real(1) / 2, n) / 2) = L.banach_half_powers
        cpos: 0 < power(real(1) / 2, n) = L.conjD1(hp_cpos)
        c0: real(0) <= power(real(1) / 2, n) = linarith(cpos)
        c1: power(real(1) / 2, n) <= 1 = L.real_pow_1_le(x=real(1) / 2, n=n)
        one: real(0) <= 1 = linarith
        p1: P(real_closed_interval(real(0), power(real(1) / 2, n))) == (power(real(1) / 2, n) - 0) / (1 - 0) = L.uniform_interval(z0, c0, c1)
        p0: P(real_closed_interval(real(0), real(0))) == (real(0) - 0) / (1 - 0) = L.uniform_interval(z0, z0, one)
        d1: real(1) - 0 == 1 = linarith
        m1: power(real(1) / 2, n) - 0 == power(real(1) / 2, n) = linarith
        m0: real(0) - 0 == 0 = linarith
        q1: (power(real(1) / 2, n) - 0) / (1 - 0) == power(real(1) / 2, n) = by(auto, d1, m1)
        q0: (real(0) - 0) / (1 - 0) == 0 = by(auto, d1, m0)
        Zs = {t for t in real if t <= 0}
        Ge = {t for t in real if 0 <= t}
        Hi = {t for t in real if t <= power(real(1) / 2, n)}
        zs: Zs in M = L.rv_le(rid)
        ge: Ge in M = L.rv_ge(sg, rid)
        hi: Hi in M = L.rv_le(rid)
        gh: {t for t in real if (0 <= t) and (t <= power(real(1) / 2, n))} in M = L.event_and(sg, L.event_member(ge), L.event_member(hi))
        gz: {t for t in real if (0 <= t) and (t <= 0)} in M = L.event_and(sg, L.event_member(ge), L.event_member(zs))
        cri: real_closed_interval(real(0), power(real(1) / 2, n)) == {t for t in real if (0 <= t) and (t <= power(real(1) / 2, n))} = L.real_closed_interval_def
        czi: real_closed_interval(real(0), real(0)) == {t for t in real if (0 <= t) and (t <= 0)} = L.real_closed_interval_def
        crM: real_closed_interval(real(0), power(real(1) / 2, n)) in M = by(gh, cri)
        czM: real_closed_interval(real(0), real(0)) in M = by(gz, czi)
        cn: {t for t in real if (0 < t) and (t <= power(real(1) / 2, n))} in M = cM
        sp_: P(cr) == P({w for w in real if (w in cr) and (w in C)}) + P({w for w in real if (w in cr) and ~(w in C)}) = L.prob_split(sp, crM, cn)
        for w in real:
            mcr: (w in cr) == ((0 <= w) and (w <= power(real(1) / 2, n))) = L.in_real_closed_interval
            mcz: (w in cz) == ((0 <= w) and (w <= 0)) = L.in_real_closed_interval
            mC: (w in C) == ((0 < w) and (w <= power(real(1) / 2, n))) = L.member_collect
            m1: (w in {w for w in real if (w in cr) and (w in C)}) == ((w in cr) and (w in C)) = L.member_collect
            m2: (w in {w for w in real if (w in cr) and ~(w in C)}) == ((w in cr) and ~(w in C)) = L.member_collect
            if 0 < w:
                wp: 0 < w
                i1: (w in {w for w in real if (w in cr) and (w in C)}) == (w in C) = by(auto, m1, mcr, mC, wp)
                i2: (w in {w for w in real if (w in cr) and ~(w in C)}) == (w in cz) = by(auto, m2, mcr, mC, mcz, wp)
            else:
                wn: ~(0 < w)
                wle: w <= 0 = linarith(wn)
                nC: ~(w in C) = by(auto, mC, wn)
                j1: (w in {w for w in real if (w in cr) and (w in C)}) == (w in C) = by(auto, m1, nC)
                crz: (w in cr) == (w in cz) = by(auto, mcr, mcz, wle, c0)
                j2: (w in {w for w in real if (w in cr) and ~(w in C)}) == (w in cz) = by(auto, m2, nC, crz)
            e1: (w in {w for w in real if (w in cr) and (w in C)}) == (w in C) = by(auto, i1, j1)
            e2: (w in {w for w in real if (w in cr) and ~(w in C)}) == (w in cz) = by(auto, i2, j2)
        s1: {w for w in real if (w in cr) and (w in C)} == C = L.member_ext(e1)
        s2: {w for w in real if (w in cr) and ~(w in C)} == cz = L.member_ext(e2)
        sp2: P(cr) == P(C) + P(cz) = by(sp_, s1, s2)
        pc: P({t for t in real if (0 < t) and (t <= power(real(1) / 2, n))}) == power(real(1) / 2, n) = linarith(sp2, p1, p0, q1, q0)
    # the variables are indicators of the cells
    for n in nat:
        C = {t for t in real if (0 < t) and (t <= power(real(1) / 2, n))}
        for t in real:
            mc: (t in C) == ((0 < t) and (t <= power(real(1) / 2, n))) = L.member_collect
            xv: X(n, t) == (power(real(2), n) if (0 < t) and (t <= power(real(1) / 2, n)) else 0) = hX
            xc: (power(real(2), n) if t in C else 0) == X(n, t) = by(auto, mc, xv)
    for n in nat:
        C = {t for t in real if (0 < t) and (t <= power(real(1) / 2, n))}
        tp: 0 <= power(real(2), n) = L.real_pow_le(x=real(2), n=n)
        cn: {t for t in real if (0 < t) and (t <= power(real(1) / 2, n))} in M = cM
        li: has_lebesgue_integral(M, P, lambda t: power(real(2), n) if t in C else 0, power(real(2), n) * P(C)) = L.lebesgue_integral_indicator(mm, cn, tp)
        cv: P({t for t in real if (0 < t) and (t <= power(real(1) / 2, n))}) == power(real(1) / 2, n) = pc
        pm: power(real(2), n) * power(real(1) / 2, n) == power(real(2) * (real(1) / 2), n) = by(L.real_pow_mul)
        h1: real(2) * (real(1) / 2) == 1 = by(ring)
        po: power(real(1), n) == 1 = L.real_pow_one
        v1: power(real(2), n) * P(C) == 1 = by(auto, cv, pm, h1, po)
        rr: power(real(2), n) * P(C) == 1 = v1
        e1: has_expect(M, P, lambda t: power(real(2), n) if t in C else 0, power(real(2), n) * P(C)) = by(L.ml1_lint(sp), li)
        xm: has_expect(M, P, X(n), 1) = L.expect_same(e1, xc, rr)
    # F is a filtration and X is adapted
    for n in nat:
        su: Set[real].univ in M = L.conjD1(L.sigma_algebra_def(sg))
        for t in real:
            tu: t in Set[real].univ = L.member_univ
        u1: all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in Set[real].univ) for t in real) = by(auto, tu)
        fdef: (Set[real].univ in F(n)) == ((Set[real].univ in borel_reals) and (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in Set[real].univ) for t in real)
            or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in Set[real].univ)) for t in real))) = hF
        univF: Set[real].univ in F(n) = by(auto, fdef, su, u1)
        for A in Set[real]:
            fa: (A in F(n)) == ((A in borel_reals) and (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in A) for t in real)
                or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in A)) for t in real))) = hF
            toM: implies(A in F(n), A in M) = by(auto, fa)
    for n in nat:
        C = {t for t in real if (0 < t) and (t <= power(real(1) / 2, n))}
        su: Set[real].univ in M = L.conjD1(L.sigma_algebra_def(sg))
        for A in Set[real]:
            fa: (A in F(n)) == ((A in borel_reals) and (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in A) for t in real)
                or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in A)) for t in real))) = hF
            if A in F(n):
                aF: A in F(n)
                pa: (A in borel_reals) and (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in A) for t in real)
                    or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in A)) for t in real)) = by(auto, fa, aF)
                aM: A in M = L.conjD1(pa)
                dM: diff(Set[real].univ, A) in M = L.measure_sigma_diff(sg, su, aM)
                cut = L.conjD2(pa)
                if all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in A) for t in real):
                    h1: all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in A) for t in real)
                    for t in real:
                        md: (t in diff(Set[real].univ, A)) == ((t in Set[real].univ) and ~(t in A)) = L.member_diff
                        if (0 < t) and (t <= power(real(1) / 2, n)):
                            c: (0 < t) and (t <= power(real(1) / 2, n))
                            ia: t in A = by(h1, c)
                            no: ~(t in diff(Set[real].univ, A)) = by(auto, md, ia)
                        al: implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in diff(Set[real].univ, A))) = auto
                    o3: (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in diff(Set[real].univ, A)) for t in real)
                        or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in diff(Set[real].univ, A))) for t in real)) = by(auto, al)
                else:
                    h1: ~(all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in A) for t in real))
                    h2: all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in A)) for t in real) = by(auto, cut, h1)
                    for t in real:
                        md: (t in diff(Set[real].univ, A)) == ((t in Set[real].univ) and ~(t in A)) = L.member_diff
                        if (0 < t) and (t <= power(real(1) / 2, n)):
                            c: (0 < t) and (t <= power(real(1) / 2, n))
                            ia: ~(t in A) = by(h2, c)
                            yes: t in diff(Set[real].univ, A) = by(auto, md, ia, L.member_univ)
                        al2: implies((0 < t) and (t <= power(real(1) / 2, n)), t in diff(Set[real].univ, A)) = auto
                    o3: (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in diff(Set[real].univ, A)) for t in real)
                        or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in diff(Set[real].univ, A))) for t in real)) = by(auto, al2)
                fd: (diff(Set[real].univ, A) in F(n)) == ((diff(Set[real].univ, A) in borel_reals) and (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in diff(Set[real].univ, A)) for t in real)
                    or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in diff(Set[real].univ, A))) for t in real))) = hF
                res: diff(Set[real].univ, A) in F(n) = by(auto, fd, dM, o3)
            compl_: implies(A in F(n), diff(Set[real].univ, A) in F(n)) = auto
        for S in mlrseqs:
            if all(S(k) in F(n) for k in nat):
                hS: all(S(k) in F(n) for k in nat)
                U = {t for t in real if any(t in S(k) for k in nat)}
                for k in nat:
                    sk: S(k) in F(n) = hS
                    fk: (S(k) in F(n)) == ((S(k) in borel_reals) and (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in S(k)) for t in real)
                        or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in S(k))) for t in real))) = hF
                    pk: (S(k) in borel_reals) and (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in S(k)) for t in real)
                        or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in S(k))) for t in real)) = by(auto, fk, sk)
                    skM: S(k) in M = L.conjD1(pk)
                    ev: {t for t in real if t in S(k)} in M = L.event_member(skM)
                uM: {t for t in real if any(t in S(k) for k in nat)} in M = L.event_ex(sg, ev)
                for t in real:
                    mu: (t in U) == any(t in S(k) for k in nat) = L.member_collect
                if any(all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in S(k)) for t in real) for k in nat):
                    ex: any(all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in S(k)) for t in real) for k in nat)
                    j, hj = choose(ex)
                    for t in real:
                        if (0 < t) and (t <= power(real(1) / 2, n)):
                            c: (0 < t) and (t <= power(real(1) / 2, n))
                            ij: t in S(j) = by(hj, c)
                            ex2: any(t in S(k) for k in nat) = by(ij, witness=j)
                            mu3: (t in U) == any(t in S(k) for k in nat) = L.member_collect
                            yes: t in U = by(auto, mu3, ex2)
                        al3: implies((0 < t) and (t <= power(real(1) / 2, n)), t in U) = auto
                    p3: (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in U) for t in real)
                        or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in U)) for t in real)) = by(auto, al3)
                else:
                    nex: ~(any(all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in S(k)) for t in real) for k in nat))
                    for k in nat:
                        fk: (S(k) in F(n)) == ((S(k) in borel_reals) and (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in S(k)) for t in real)
                            or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in S(k))) for t in real))) = hF
                        sk: S(k) in F(n) = hS
                        if all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in S(k)) for t in real):
                            al_k: all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in S(k)) for t in real)
                            ex_k: any(all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in S(k)) for t in real) for k in nat) = by(al_k, witness=k)
                            bad_k: False = by(auto, ex_k, nex)
                        nk: ~(all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in S(k)) for t in real)) = by(auto, bad_k)
                        out: all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in S(k))) for t in real) = by(auto, fk, sk, nk)
                    for t in real:
                        if (0 < t) and (t <= power(real(1) / 2, n)):
                            c: (0 < t) and (t <= power(real(1) / 2, n))
                            for k in nat:
                                ni: ~(t in S(k)) = by(out, c)
                            if any(t in S(k) for k in nat):
                                some: any(t in S(k) for k in nat)
                                j2, hj2 = choose(some)
                                nj2: ~(t in S(j2)) = ni
                                bad_n: False = by(auto, nj2, hj2)
                            none: ~any(t in S(k) for k in nat) = by(auto, bad_n)
                            mu2: (t in U) == any(t in S(k) for k in nat) = L.member_collect
                            no: ~(t in U) = by(auto, mu2, none)
                        al4: implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in U)) = auto
                    p3: (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in U) for t in real)
                        or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in U)) for t in real)) = by(auto, al4)
                fu: ({t for t in real if any(t in S(k) for k in nat)} in F(n)) == (({t for t in real if any(t in S(k) for k in nat)} in borel_reals) and (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in {t for t in real if any(t in S(k) for k in nat)}) for t in real)
                    or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in {t for t in real if any(t in S(k) for k in nat)})) for t in real))) = hF
                ru: {t for t in real if any(t in S(k) for k in nat)} in F(n) = by(auto, fu, uM, p3)
            unions: implies(all(S(k) in F(n) for k in nat), {t for t in real if any(t in S(k) for k in nat)} in F(n)) = auto
        sd: sigma_algebra(F(n)) == ((Set[real].univ in F(n)) and all(implies(A in F(n), diff(Set[real].univ, A) in F(n)) for A in Set[real])
            and all(implies(all(S(k) in F(n) for k in nat), {t for t in real if any(t in S(k) for k in nat)} in F(n)) for S in mlrseqs)) = L.sigma_algebra_def
        for t in real:
            tu: t in Set[real].univ = L.member_univ
        u1: all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in Set[real].univ) for t in real) = by(auto, tu)
        fdef: (Set[real].univ in F(n)) == ((Set[real].univ in borel_reals) and (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in Set[real].univ) for t in real)
            or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in Set[real].univ)) for t in real))) = hF
        univF: Set[real].univ in F(n) = by(auto, fdef, su, u1)
        sfn: sigma_algebra(F(n)) = by(auto, sd, univF, compl_, unions)
    for n in nat:
        hp_cpos: (0 < power(real(1) / 2, n)) and (power(real(1) / 2, Suc(n)) == power(real(1) / 2, n) / 2) = L.banach_half_powers
        cpos: 0 < power(real(1) / 2, n) = L.conjD1(hp_cpos)
        hp_chalf: (0 < power(real(1) / 2, n)) and (power(real(1) / 2, Suc(n)) == power(real(1) / 2, n) / 2) = L.banach_half_powers
        chalf: power(real(1) / 2, Suc(n)) == power(real(1) / 2, n) / 2 = L.conjD2(hp_chalf)
        smaller: power(real(1) / 2, Suc(n)) <= power(real(1) / 2, n) = linarith(cpos, chalf)
        for A in Set[real]:
            fa: (A in F(n)) == ((A in borel_reals) and (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in A) for t in real)
                or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in A)) for t in real))) = hF
            fs: (A in F(Suc(n))) == ((A in borel_reals) and (all(implies((0 < t) and (t <= power(real(1) / 2, Suc(n))), t in A) for t in real)
                or all(implies((0 < t) and (t <= power(real(1) / 2, Suc(n))), ~(t in A)) for t in real))) = hF
            if A in F(n):
                aF: A in F(n)
                pa: (A in borel_reals) and (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in A) for t in real)
                    or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in A)) for t in real)) = by(auto, fa, aF)
                if all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in A) for t in real):
                    h1: all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in A) for t in real)
                    for t in real:
                        if (0 < t) and (t <= power(real(1) / 2, Suc(n))):
                            c: (0 < t) and (t <= power(real(1) / 2, Suc(n)))
                            tl: t <= power(real(1) / 2, n) = linarith(L.conjD2(c), smaller)
                            c2: (0 < t) and (t <= power(real(1) / 2, n)) = L.conjI(L.conjD1(c), tl)
                            ia: t in A = by(h1, c2)
                        al5: implies((0 < t) and (t <= power(real(1) / 2, Suc(n))), t in A) = auto
                    q3: (all(implies((0 < t) and (t <= power(real(1) / 2, Suc(n))), t in A) for t in real)
                        or all(implies((0 < t) and (t <= power(real(1) / 2, Suc(n))), ~(t in A)) for t in real)) = by(auto, al5)
                else:
                    h1: ~(all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in A) for t in real))
                    h2: all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in A)) for t in real) = by(auto, L.conjD2(pa), h1)
                    for t in real:
                        if (0 < t) and (t <= power(real(1) / 2, Suc(n))):
                            c: (0 < t) and (t <= power(real(1) / 2, Suc(n)))
                            tl: t <= power(real(1) / 2, n) = linarith(L.conjD2(c), smaller)
                            c2: (0 < t) and (t <= power(real(1) / 2, n)) = L.conjI(L.conjD1(c), tl)
                            ia: ~(t in A) = by(h2, c2)
                        al6: implies((0 < t) and (t <= power(real(1) / 2, Suc(n))), ~(t in A)) = auto
                    q3: (all(implies((0 < t) and (t <= power(real(1) / 2, Suc(n))), t in A) for t in real)
                        or all(implies((0 < t) and (t <= power(real(1) / 2, Suc(n))), ~(t in A)) for t in real)) = by(auto, al6)
                nx: A in F(Suc(n)) = by(auto, fs, L.conjD1(pa), q3)
            inc: implies(A in F(n), A in F(Suc(n))) = auto
    for n in nat:
        sfn2: sigma_algebra(F(n)) = sfn
    fil: (sigma_algebra(M) and all(sigma_algebra(F(n)) for n in nat) and all(implies(A in F(n), A in M) for n in nat for A in Set[real])
        and all(implies(A in F(n), A in F(Suc(n))) for n in nat for A in Set[real])) = by(auto, sg, sfn2, toM, inc)
    fd: filtration(M, F) == (sigma_algebra(M) and all(sigma_algebra(F(n)) for n in nat) and all(implies(A in F(n), A in M) for n in nat for A in Set[real])
        and all(implies(A in F(n), A in F(Suc(n))) for n in nat for A in Set[real])) = L.filtration_def
    fl: filtration(M, F) = by(auto, fd, fil)
    for n in nat:
        C = {t for t in real if (0 < t) and (t <= power(real(1) / 2, n))}
        for t in real:
            mc: (t in C) == ((0 < t) and (t <= power(real(1) / 2, n))) = L.member_collect
            if (0 < t) and (t <= power(real(1) / 2, n)):
                c: (0 < t) and (t <= power(real(1) / 2, n))
                i: t in C = by(auto, mc, c)
            al7: implies((0 < t) and (t <= power(real(1) / 2, n)), t in C) = auto
        fc: (C in F(n)) == ((C in borel_reals) and (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in C) for t in real)
            or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in C)) for t in real))) = hF
        cn: {t for t in real if (0 < t) and (t <= power(real(1) / 2, n))} in M = cM
        cF: {t for t in real if (0 < t) and (t <= power(real(1) / 2, n))} in F(n) = by(auto, fc, cn, al7)
        rc: random_var(F(n), lambda t: power(real(2), n) if t in C else 0) = L.rv_case(sfn2, cF)
        for t in real:
            xe: (power(real(2), n) if t in C else 0) == X(n, t) = xc
        rx: random_var(F(n), X(n)) = L.rv_same(rc, xe)
    for n in nat:
        ix: any(has_expect(M, P, X(n), r) for r in real) = by(xm, witness=1)
    for n in nat:
        C = {t for t in real if (0 < t) and (t <= power(real(1) / 2, n))}
        for A in Set[real]:
            for r in real:
                if (A in F(n)) and has_expect(M, P, lambda t: X(n, t) if t in A else 0, r):
                    hh: (A in F(n)) and has_expect(M, P, lambda t: X(n, t) if t in A else 0, r)
                    aF: A in F(n) = L.conjD1(hh)
                    hr: has_expect(M, P, lambda t: X(n, t) if t in A else 0, r) = L.conjD2(hh)
                    fa: (A in F(n)) == ((A in borel_reals) and (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in A) for t in real)
                        or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in A)) for t in real))) = hF
                    pa: (A in borel_reals) and (all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in A) for t in real)
                        or all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in A)) for t in real)) = by(auto, fa, aF)
                    hp_cpos: (0 < power(real(1) / 2, n)) and (power(real(1) / 2, Suc(n)) == power(real(1) / 2, n) / 2) = L.banach_half_powers
                    cpos: 0 < power(real(1) / 2, n) = L.conjD1(hp_cpos)
                    hp_chalf: (0 < power(real(1) / 2, n)) and (power(real(1) / 2, Suc(n)) == power(real(1) / 2, n) / 2) = L.banach_half_powers
                    chalf: power(real(1) / 2, Suc(n)) == power(real(1) / 2, n) / 2 = L.conjD2(hp_chalf)
                    smaller: power(real(1) / 2, Suc(n)) <= power(real(1) / 2, n) = linarith(cpos, chalf)
                    for t in real:
                        xn: X(n, t) == (power(real(2), n) if (0 < t) and (t <= power(real(1) / 2, n)) else 0) = hX
                        xs: X(Suc(n), t) == (power(real(2), Suc(n)) if (0 < t) and (t <= power(real(1) / 2, Suc(n))) else 0) = hX
                        if (0 < t) and (t <= power(real(1) / 2, Suc(n))):
                            c: (0 < t) and (t <= power(real(1) / 2, Suc(n)))
                            tl: t <= power(real(1) / 2, n) = linarith(L.conjD2(c), smaller)
                            up: (0 < t) and (t <= power(real(1) / 2, n)) = L.conjI(L.conjD1(c), tl)
                        imp: implies((0 < t) and (t <= power(real(1) / 2, Suc(n))), (0 < t) and (t <= power(real(1) / 2, n))) = auto
                    if all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in A) for t in real):
                        h1: all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in A) for t in real)
                        for t in real:
                            if (0 < t) and (t <= power(real(1) / 2, n)):
                                c: (0 < t) and (t <= power(real(1) / 2, n))
                                ia: t in A = by(h1, c)
                                v: (X(n, t) if t in A else 0) == X(n, t) = L.if_P(ia)
                                eq1: (X(n, t) if t in A else 0) == X(n, t) = v
                            else:
                                c: ~((0 < t) and (t <= power(real(1) / 2, n)))
                                iz: (power(real(2), n) if (0 < t) and (t <= power(real(1) / 2, n)) else 0) == 0 = L.if_not_P(c)
                                xnh: X(n, t) == (power(real(2), n) if (0 < t) and (t <= power(real(1) / 2, n)) else 0) = hX
                                z: X(n, t) == 0 = by(auto, xnh, iz)
                                eq1: (X(n, t) if t in A else 0) == X(n, t) = L.ml1_ifx(z)
                            if (0 < t) and (t <= power(real(1) / 2, Suc(n))):
                                c: (0 < t) and (t <= power(real(1) / 2, Suc(n)))
                                big: (0 < t) and (t <= power(real(1) / 2, n)) = by(imp, c)
                                ia: t in A = by(h1, big)
                                v: (X(Suc(n), t) if t in A else 0) == X(Suc(n), t) = L.if_P(ia)
                                eq2: (X(Suc(n), t) if t in A else 0) == X(Suc(n), t) = v
                            else:
                                c: ~((0 < t) and (t <= power(real(1) / 2, Suc(n))))
                                iz: (power(real(2), Suc(n)) if (0 < t) and (t <= power(real(1) / 2, Suc(n))) else 0) == 0 = L.if_not_P(c)
                                xsh: X(Suc(n), t) == (power(real(2), Suc(n)) if (0 < t) and (t <= power(real(1) / 2, Suc(n))) else 0) = hX
                                z: X(Suc(n), t) == 0 = by(auto, xsh, iz)
                                eq2: (X(Suc(n), t) if t in A else 0) == X(Suc(n), t) = L.ml1_ifx(z)
                        rr: r == r = L.eq_refl
                        e1: has_expect(M, P, X(n), r) = L.expect_same(hr, eq1, rr)
                        one: r == 1 = L.expect_unique(e1, xm)
                        ss: has_expect(M, P, X(Suc(n)), 1) = xm
                        for t in real:
                            e2t: (X(Suc(n), t) if t in A else 0) == X(Suc(n), t) = eq2
                            eq3: X(Suc(n), t) == (X(Suc(n), t) if t in A else 0) = linarith(e2t)
                        q1r: 1 == r = by(auto, one)
                        res1: has_expect(M, P, lambda t: X(Suc(n), t) if t in A else 0, r) = L.expect_same(ss, eq3, q1r)
                    else:
                        h1: ~(all(implies((0 < t) and (t <= power(real(1) / 2, n)), t in A) for t in real))
                        h2: all(implies((0 < t) and (t <= power(real(1) / 2, n)), ~(t in A)) for t in real) = by(auto, L.conjD2(pa), h1)
                        for t in real:
                            if (0 < t) and (t <= power(real(1) / 2, n)):
                                c: (0 < t) and (t <= power(real(1) / 2, n))
                                ia: ~(t in A) = by(h2, c)
                                eq1: (X(n, t) if t in A else 0) == 0 = L.if_not_P(ia)
                            else:
                                c: ~((0 < t) and (t <= power(real(1) / 2, n)))
                                iz: (power(real(2), n) if (0 < t) and (t <= power(real(1) / 2, n)) else 0) == 0 = L.if_not_P(c)
                                xnh: X(n, t) == (power(real(2), n) if (0 < t) and (t <= power(real(1) / 2, n)) else 0) = hX
                                z: X(n, t) == 0 = by(auto, xnh, iz)
                                eq1: (X(n, t) if t in A else 0) == 0 = L.ml1_ifz(z)
                            if t in A:
                                ia: t in A
                                if (0 < t) and (t <= power(real(1) / 2, Suc(n))):
                                    c: (0 < t) and (t <= power(real(1) / 2, Suc(n)))
                                    big: (0 < t) and (t <= power(real(1) / 2, n)) = by(imp, c)
                                    no: ~(t in A) = by(h2, big)
                                    bad: False = by(auto, no, ia)
                                nc: ~((0 < t) and (t <= power(real(1) / 2, Suc(n)))) = by(auto, bad)
                                iz: (power(real(2), Suc(n)) if (0 < t) and (t <= power(real(1) / 2, Suc(n))) else 0) == 0 = L.if_not_P(nc)
                                xsh: X(Suc(n), t) == (power(real(2), Suc(n)) if (0 < t) and (t <= power(real(1) / 2, Suc(n))) else 0) = hX
                                z: X(Suc(n), t) == 0 = by(auto, xsh, iz)
                                eq2: (X(Suc(n), t) if t in A else 0) == 0 = L.ml1_ifz(z)
                            else:
                                ia: ~(t in A)
                                eq2: (X(Suc(n), t) if t in A else 0) == 0 = L.if_not_P(ia)
                        rr: r == r = L.eq_refl
                        z0: has_expect(M, P, lambda t: real(0), 0) = L.expect_const(sp)
                        e1: has_expect(M, P, lambda t: real(0), r) = L.expect_same(hr, eq1, rr)
                        zr: r == 0 = L.expect_unique(e1, z0)
                        for t in real:
                            e2t: (X(Suc(n), t) if t in A else 0) == 0 = eq2
                            eq3: real(0) == (X(Suc(n), t) if t in A else 0) = linarith(e2t)
                        q1r: real(0) == r = by(auto, zr)
                        res2: has_expect(M, P, lambda t: X(Suc(n), t) if t in A else 0, r) = L.expect_same(z0, eq3, q1r)
                    res: has_expect(M, P, lambda t: X(Suc(n), t) if t in A else 0, r) = by(auto, res1, res2)
                al8: implies(A in F(n), implies(has_expect(M, P, lambda t: X(n, t) if t in A else 0, r), has_expect(M, P, lambda t: X(Suc(n), t) if t in A else 0, r))) = auto
    md: martingale(M, P, F, X) == (filtration(M, F) and all(random_var(F(n), X(n)) for n in nat) and all(any(has_expect(M, P, X(n), r) for r in real) for n in nat)
        and all(implies(A in F(n), implies(has_expect(M, P, lambda t: X(n, t) if t in A else 0, r), has_expect(M, P, lambda t: X(Suc(n), t) if t in A else 0, r))) for n in nat for A in Set[real] for r in real)) = L.martingale_def
    mart: martingale(M, P, F, X) = by(auto, md, fl, rx, ix, al8)
    for t in real:
        if 0 < t:
            tp: 0 < t
            h1: real(1) / 2 < 1 = linarith
            N, hN = choose(L.real_arch_pow_inv(tp, h1))
            for n in nat:
                if N <= n:
                    le: N <= n
                    k = n - N
                    nk: n == N + k = by(auto, le)
                    add: power(real(1) / 2, N + k) == power(real(1) / 2, N) * power(real(1) / 2, k) = L.real_pow_add
                    half0: 0 <= real(1) / 2 = linarith
                    half1: real(1) / 2 <= 1 = linarith
                    pk: power(real(1) / 2, k) <= 1 = L.real_pow_1_le(half0, half1)
                    pN: 0 <= power(real(1) / 2, N) = L.real_pow_le(half0)
                    mul: power(real(1) / 2, N) * power(real(1) / 2, k) <= power(real(1) / 2, N) * 1 = L.real_le_lmul(pN, pk)
                    add2: power(real(1) / 2, n) == power(real(1) / 2, N) * power(real(1) / 2, k) = by(add, nk)
                    small: power(real(1) / 2, n) < t = linarith(mul, add2, hN)
                    out: ~((0 < t) and (t <= power(real(1) / 2, n))) = by(auto, small)
                    xv: X(n, t) == (power(real(2), n) if (0 < t) and (t <= power(real(1) / 2, n)) else 0) = hX
                    iz: (power(real(2), n) if (0 < t) and (t <= power(real(1) / 2, n)) else 0) == 0 = L.if_not_P(out)
                    xvh: X(n, t) == (power(real(2), n) if (0 < t) and (t <= power(real(1) / 2, n)) else 0) = hX
                    z: X(n, t) == 0 = by(auto, xvh, iz)
                al9: implies(N <= n, X(n, t) == 0) = auto
            l1: seq_lim(lambda n: X(n, t), 0) = L.seq_lim_eventually(al9)
        else:
            tn: ~(0 < t)
            for n in nat:
                out: ~((0 < t) and (t <= power(real(1) / 2, n))) = by(auto, tn)
                xv: X(n, t) == (power(real(2), n) if (0 < t) and (t <= power(real(1) / 2, n)) else 0) = hX
                iz: (power(real(2), n) if (0 < t) and (t <= power(real(1) / 2, n)) else 0) == 0 = L.if_not_P(out)
                xvh: X(n, t) == (power(real(2), n) if (0 < t) and (t <= power(real(1) / 2, n)) else 0) = hX
                z: X(n, t) == 0 = by(auto, xvh, iz)
            l2: seq_lim(lambda n: X(n, t), 0) = L.modes_seq_lim_const(z)
        lim: seq_lim(lambda n: X(n, t), 0) = by(auto, l1, l2)
    if uniformly_integrable(M, P, X):
        ui: uniformly_integrable(M, P, X)
        zz: random_var(M, lambda t: real(0)) = L.rv_const(sg)
        zm: random_var(measurable_sets(M), lambda t: real(0)) = L.ml1_msets(sp, zz)
        ae: almost_everywhere(M, P, lambda t: seq_lim(lambda n: X(n, t), 0)) = L.ae_all(mm, lim)
        for n in nat:
            li: has_lebesgue_integral(M, P, X(n), 1) = by(L.ml1_lint(sp), xm)
            lx: any(has_lebesgue_integral(M, P, X(n), r) for r in real) = by(li, witness=1)
        v = L.vitali_convergence_prob(sp, lx, zm, ae)
        both: any(has_lebesgue_integral(M, P, lambda t: real(0), r) for r in real) and converges_in_l1(M, P, X, lambda t: real(0)) = by(auto, v, ui)
        cl: converges_in_l1(M, P, X, lambda t: real(0)) = L.conjD2(both)
        z0: has_expect(M, P, lambda t: real(0), 0) = L.expect_const(sp)
        zl: has_lebesgue_integral(M, P, lambda t: real(0), 0) = by(L.ml1_lint(sp), z0)
        sl: seq_lim(lambda n: real(1), 0) = L.l1_integrals_converge(cl, li, zl)
        so: seq_lim(lambda n: real(1), 1) = L.seq_lim_const
        eq: real(1) == 0 = L.seq_lim_unique(so, sl)
        bad: False = linarith(eq)
    nui: ~uniformly_integrable(M, P, X) = by(auto, bad)
    for n in nat:
        xm1: has_expect(M, P, X(n), 1) = xm
    r1: martingale(M, P, F, X) and all(has_expect(M, P, X(n), 1) for n in nat) = L.conjI(mart, xm1)
    return by(auto, r1, lim, nui)
