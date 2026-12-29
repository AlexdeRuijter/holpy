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
