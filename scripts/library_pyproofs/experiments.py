"""Proofs of the ``experiments`` theorems. Statistical experiments, observation channels, total variation, tests, risk and sequential experiments."""
# ruff: noqa

from __future__ import annotations

from typing import TypeVar
from holpy.kernel.type import TVar, TFun, RealType, NatType, TConst
from holpy.pyproof import *
from holpy.pyproof.library import *
from holpy.pyproof import Domain, register_domain

a = TypeVar('a')
b = TypeVar('b')
SET = TConst('set', TVar('a'))
register_domain('sets')(lambda _c, _e: Domain(SET))
register_domain('setseqs')(lambda _c, _e: Domain(TFun(NatType, SET)))
register_domain('rsets')(lambda _c, _e: Domain(TConst('set', RealType)))
register_domain('tpts')(lambda _c, _e: Domain(TVar('t')))
register_domain('bs')(lambda _c, _e: Domain(TVar('b')))
register_domain('cpts')(lambda _c, _e: Domain(TVar('c')))
register_domain('dpts')(lambda _c, _e: Domain(TVar('d')))
register_domain('rules')(lambda _c, _e: Domain(TFun(TVar('a'), TVar('d'))))
register_domain('brules')(lambda _c, _e: Domain(TFun(TVar('b'), TVar('d'))))
register_domain('spts')(lambda _c, _e: Domain(TVar('s')))
register_domain('tsets')(lambda _c, _e: Domain(TConst('set', TVar('b'))))
register_domain('wpts')(lambda _c, _e: Domain(TVar('w')))
register_domain('tsetseqs')(lambda _c, _e: Domain(TFun(NatType, TConst('set', TVar('b')))))


# ---------------------------------------------------------------- total variation

@theorem(theory='experiments')
def tv_upper(M: Set[Set[a]], P: "'a set ⇒ real", Q: "'a set ⇒ real", A: Set[a]):
    "The total variation bounds the difference of the two laws on every event."
    hp, hq, hA = given(prob_space(M, P), prob_space(M, Q), A in M)
    show(abs(P(A) - Q(A)) <= total_variation(M, P, Q))
    S = {r for r in real if any((B in M) and (r == abs(P(B) - Q(B))) for B in sets)}
    v = abs(P(A) - Q(A))
    mem: (v in S) == any((B in M) and (v == abs(P(B) - Q(B))) for B in sets) = L.member_collect
    rf: v == v = L.eq_refl
    ex: any((B in M) and (v == abs(P(B) - Q(B))) for B in sets) = by(L.conjI(hA, rf), witness=A)
    vS: v in S = by(auto, mem, ex)
    for r in real:
        if r in S:
            rS: r in S
            m2: (r in S) == any((B in M) and (r == abs(P(B) - Q(B))) for B in sets) = L.member_collect
            ex2: any((B in M) and (r == abs(P(B) - Q(B))) for B in sets) = by(auto, m2, rS)
            B, pB = choose(ex2)
            bM: B in M = L.conjD1(pB)
            eq: r == abs(P(B) - Q(B)) = L.conjD2(pB)
            p0 = L.prob_nonneg(hp, bM)
            p1 = L.prob_le_1(hp, bM)
            q0 = L.prob_nonneg(hq, bM)
            q1 = L.prob_le_1(hq, bM)
            d1: P(B) - Q(B) <= 1 = linarith(p1, q0)
            d2: -1 <= P(B) - Q(B) = linarith(p0, q1)
            le: abs(P(B) - Q(B)) <= 1 = by(L.real_abs_bounds, L.conjI(d2, d1))
            x: r <= 1 = linarith(eq, le)
        bd: implies(r in S, r <= 1) = x
    le0: v <= v = linarith
    s: v <= sup(S) = L.real_le_sup(vS, le0, bd)
    d = L.total_variation_def(M=M, P=P, Q=Q)
    return by(d, s)


@theorem(theory='experiments')
def tv_least(M: Set[Set[a]], P: "'a set ⇒ real", Q: "'a set ⇒ real", A: Set[a], e: real):
    "A bound for the difference on all events bounds the total variation."
    hp, hq, h = given(prob_space(M, P), prob_space(M, Q), all(implies(A in M, abs(P(A) - Q(A)) <= e) for A in sets))
    show(total_variation(M, P, Q) <= e)
    S = {r for r in real if any((B in M) and (r == abs(P(B) - Q(B))) for B in sets)}
    sg = L.prob_space_sigma(hp)
    W = {w for w in a if True}
    u: W in M = L.event_const(sg)
    v = abs(P(W) - Q(W))
    mem: (v in S) == any((B in M) and (v == abs(P(B) - Q(B))) for B in sets) = L.member_collect
    rf: v == v = L.eq_refl
    ex: any((B in M) and (v == abs(P(B) - Q(B))) for B in sets) = by(L.conjI(u, rf), witness=W)
    vS: v in S = by(auto, mem, ex)
    if S == Set[real]():
        se: S == Set[real]()
        ve: v in Set[real]() = by(se, vS)
        nm: ~(v in Set[real]()) = L.member_empty
        ff: False = by(taut, ve, nm)
    ne: ~(S == Set[real]()) = by(auto, ff)
    for r in real:
        if r in S:
            rS: r in S
            m2: (r in S) == any((B in M) and (r == abs(P(B) - Q(B))) for B in sets) = L.member_collect
            ex2: any((B in M) and (r == abs(P(B) - Q(B))) for B in sets) = by(auto, m2, rS)
            B, pB = choose(ex2)
            bM: B in M = L.conjD1(pB)
            eq: r == abs(P(B) - Q(B)) = L.conjD2(pB)
            le: abs(P(B) - Q(B)) <= e = by(h, bM)
            x: r <= e = linarith(eq, le)
        bd: implies(r in S, r <= e) = x
    s: sup(S) <= e = L.real_sup_le(ne, bd)
    d = L.total_variation_def(M=M, P=P, Q=Q)
    return by(d, s)


@theorem(theory='experiments')
def tv_bounds(M: Set[Set[a]], P: "'a set ⇒ real", Q: "'a set ⇒ real"):
    "The total variation lies between 0 and 1."
    hp, hq = given(prob_space(M, P), prob_space(M, Q))
    show((0 <= total_variation(M, P, Q)) & (total_variation(M, P, Q) <= 1))
    W = {w for w in a if True}
    u: W in M = L.event_const(L.prob_space_sigma(hp))
    up = L.tv_upper(hp, hq, u)
    a0: 0 <= abs(P(W) - Q(W)) = L.real_abs_pos
    lo: 0 <= total_variation(M, P, Q) = linarith(up, a0)
    for B in sets:
        if B in M:
            bM: B in M
            p0 = L.prob_nonneg(hp, bM)
            p1 = L.prob_le_1(hp, bM)
            q0 = L.prob_nonneg(hq, bM)
            q1 = L.prob_le_1(hq, bM)
            d1: P(B) - Q(B) <= 1 = linarith(p1, q0)
            d2: -1 <= P(B) - Q(B) = linarith(p0, q1)
            x: abs(P(B) - Q(B)) <= 1 = by(L.real_abs_bounds, L.conjI(d2, d1))
        bd: implies(B in M, abs(P(B) - Q(B)) <= 1) = x
    hi: total_variation(M, P, Q) <= 1 = L.tv_least(hp, hq, bd)
    return L.conjI(lo, hi)


@theorem(theory='experiments')
def tv_sym(M: Set[Set[a]], P: "'a set ⇒ real", Q: "'a set ⇒ real"):
    "The total variation is symmetric."
    hp, hq = given(prob_space(M, P), prob_space(M, Q))
    show(total_variation(M, P, Q) == total_variation(M, Q, P))
    for B in sets:
        if B in M:
            bM: B in M
            u = L.tv_upper(hq, hp, bM)
            f: P(B) - Q(B) == -(Q(B) - P(B)) = ring
            n = L.real_abs_neg(x=Q(B) - P(B))
            g: abs(P(B) - Q(B)) == abs(Q(B) - P(B)) = by(f, n)
            x: abs(P(B) - Q(B)) <= total_variation(M, Q, P) = linarith(g, u)
        bd1: implies(B in M, abs(P(B) - Q(B)) <= total_variation(M, Q, P)) = x
    for B in sets:
        if B in M:
            bM: B in M
            u = L.tv_upper(hp, hq, bM)
            f: Q(B) - P(B) == -(P(B) - Q(B)) = ring
            n = L.real_abs_neg(x=P(B) - Q(B))
            g: abs(Q(B) - P(B)) == abs(P(B) - Q(B)) = by(f, n)
            x: abs(Q(B) - P(B)) <= total_variation(M, P, Q) = linarith(g, u)
        bd2: implies(B in M, abs(Q(B) - P(B)) <= total_variation(M, P, Q)) = x
    l1: total_variation(M, P, Q) <= total_variation(M, Q, P) = L.tv_least(hp, hq, bd1)
    l2: total_variation(M, Q, P) <= total_variation(M, P, Q) = L.tv_least(hq, hp, bd2)
    return linarith(l1, l2)


@theorem(theory='experiments')
def tv_triangle(M: Set[Set[a]], P: "'a set ⇒ real", Q: "'a set ⇒ real", R: "'a set ⇒ real"):
    "The triangle inequality for the total variation."
    hp, hq, hr = given(prob_space(M, P), prob_space(M, Q), prob_space(M, R))
    show(total_variation(M, P, R) <= total_variation(M, P, Q) + total_variation(M, Q, R))
    for B in sets:
        if B in M:
            bM: B in M
            u1 = L.tv_upper(hp, hq, bM)
            u2 = L.tv_upper(hq, hr, bM)
            b1 = L.real_abs_bounds(u1)
            b2 = L.real_abs_bounds(u2)
            l: -(total_variation(M, P, Q) + total_variation(M, Q, R)) <= P(B) - R(B) = linarith(L.conjD1(b1), L.conjD1(b2))
            h: P(B) - R(B) <= total_variation(M, P, Q) + total_variation(M, Q, R) = linarith(L.conjD2(b1), L.conjD2(b2))
            x: abs(P(B) - R(B)) <= total_variation(M, P, Q) + total_variation(M, Q, R) = by(L.real_abs_bounds, L.conjI(l, h))
        bd: implies(B in M, abs(P(B) - R(B)) <= total_variation(M, P, Q) + total_variation(M, Q, R)) = x
    return L.tv_least(hp, hr, bd)


@theorem(theory='experiments')
def tv_zero(M: Set[Set[a]], P: "'a set ⇒ real", Q: "'a set ⇒ real", A: Set[a]):
    "Total variation zero means that the two laws agree on every event."
    hp, hq = given(prob_space(M, P), prob_space(M, Q))
    show((total_variation(M, P, Q) == 0) == all(implies(A in M, P(A) == Q(A)) for A in sets))
    b = L.tv_bounds(hp, hq)
    if total_variation(M, P, Q) == 0:
        z: total_variation(M, P, Q) == 0
        for B in sets:
            if B in M:
                bM: B in M
                u = L.tv_upper(hp, hq, bM)
                bb = L.real_abs_bounds(u)
                x: P(B) == Q(B) = linarith(L.conjD1(bb), L.conjD2(bb), z)
            y: implies(B in M, P(B) == Q(B)) = x
        fwd: all(implies(A in M, P(A) == Q(A)) for A in sets) = y
    if all(implies(A in M, P(A) == Q(A)) for A in sets):
        h: all(implies(A in M, P(A) == Q(A)) for A in sets)
        for B in sets:
            if B in M:
                bM: B in M
                e: P(B) == Q(B) = by(h, bM)
                f: P(B) - Q(B) == 0 = linarith(e)
                l: -0 <= P(B) - Q(B) = linarith(f)
                h2: P(B) - Q(B) <= 0 = linarith(f)
                x: abs(P(B) - Q(B)) <= 0 = by(L.real_abs_bounds, L.conjI(l, h2))
            y: implies(B in M, abs(P(B) - Q(B)) <= 0) = x
        le: total_variation(M, P, Q) <= 0 = L.tv_least(hp, hq, y)
        back: total_variation(M, P, Q) == 0 = linarith(le, L.conjD1(b))
    return by(auto, fwd, back)


@theorem(theory='experiments')
def tv_sub(M: Set[Set[a]], P: "'a set ⇒ real", Q: "'a set ⇒ real", A: Set[a], F: Set[Set[a]]):
    "Seeing fewer events makes the total variation smaller."
    hp, hq, sf, sub = given(prob_space(M, P), prob_space(M, Q), sigma_algebra(F), all(implies(A in F, A in M) for A in sets))
    show(total_variation(F, P, Q) <= total_variation(M, P, Q))
    S = {r for r in real if any((B in F) and (r == abs(P(B) - Q(B))) for B in sets)}
    W = {w for w in a if True}
    u: W in F = L.event_const(sf)
    v = abs(P(W) - Q(W))
    mem: (v in S) == any((B in F) and (v == abs(P(B) - Q(B))) for B in sets) = L.member_collect
    rf: v == v = L.eq_refl
    ex: any((B in F) and (v == abs(P(B) - Q(B))) for B in sets) = by(L.conjI(u, rf), witness=W)
    vS: v in S = by(auto, mem, ex)
    if S == Set[real]():
        se: S == Set[real]()
        ve: v in Set[real]() = by(se, vS)
        nm: ~(v in Set[real]()) = L.member_empty
        ff: False = by(taut, ve, nm)
    ne: ~(S == Set[real]()) = by(auto, ff)
    for r in real:
        if r in S:
            rS: r in S
            m2: (r in S) == any((B in F) and (r == abs(P(B) - Q(B))) for B in sets) = L.member_collect
            ex2: any((B in F) and (r == abs(P(B) - Q(B))) for B in sets) = by(auto, m2, rS)
            B, pB = choose(ex2)
            bF: B in F = L.conjD1(pB)
            eq: r == abs(P(B) - Q(B)) = L.conjD2(pB)
            bM: B in M = by(sub, bF)
            le = L.tv_upper(hp, hq, bM)
            x: r <= total_variation(M, P, Q) = linarith(eq, le)
        bd: implies(r in S, r <= total_variation(M, P, Q)) = x
    s: sup(S) <= total_variation(M, P, Q) = L.real_sup_le(ne, bd)
    d = L.total_variation_def(M=F, P=P, Q=Q)
    return by(d, s)



@theorem(theory='experiments')
def experiments_psum_const(c: real, n: nat):
    "The sum of n copies of a number."
    show(psum(lambda i: c, n) == real(n) * c)

    def H(j: nat):
        return psum(lambda i: c, j) == real(j) * c

    for m in nat:
        if m == 0:
            mz: m == 0
            s0: psum(lambda i: c, 0) == 0 = L.psum_def_1
            s2: psum(lambda i: c, m) == 0 = by(mz, s0)
            ad: real(m) + real(m) == real(m + m) = L.real_of_nat_add
            mm: m + m == m = by(mz, arith)
            ad2: real(m) + real(m) == real(m) = by(mm, ad)
            r0: real(m) == 0 = linarith(ad2)
            r1: real(m) * c == 0 * c = by(r0)
            h: H(m) = linarith(s2, r1)
        g: implies(m == 0, H(m)) = h
    zz: 0 == 0 = L.eq_refl
    base: H(0) = by(g, zz)
    for j in nat:
        if H(j):
            ih: psum(lambda i: c, j) == real(j) * c
            e: psum(lambda i: c, Suc(j)) == psum(lambda i: c, j) + c = L.psum_def_2
            s1: real(Suc(j)) == real(j) + 1 = linarith
            q: (real(j) + 1) * c == real(j) * c + c = ring
            r: real(Suc(j)) * c == real(j) * c + c = by(s1, q)
            nx: H(Suc(j)) = linarith(e, ih, r)
        step: implies(H(j), H(Suc(j))) = nx
    return L.nat_induct(base, step, n=n, P=lambda j: psum(lambda i: c, j) == real(j) * c)


@theorem(theory='experiments')
def tv_test(M: Set[Set[a]], P: "'a set ⇒ real", Q: "'a set ⇒ real", phi: Fn[a, real], p: real, q: real):
    "The expectations of a test under the two laws differ by at most the total variation."
    ht, hp, hq = given(is_test(M, phi), has_expect(M, P, phi, p), has_expect(M, Q, phi, q))
    show(abs(p - q) <= total_variation(M, P, Q))
    t = L.is_test_def(ht)
    tx: all((0 <= phi(x)) & (phi(x) <= 1) for x in a) = L.conjD2(t)
    for x in a:
        both: (0 <= phi(x)) & (phi(x) <= 1) = tx
        y0: 0 <= phi(x) = L.conjD1(both)
        y1: phi(x) <= 1 = L.conjD2(both)
    rv: random_var(M, phi) = L.conjD1(t)
    sp = L.expect_space(hp)
    sq = L.expect_space(hq)
    sg = L.prob_space_sigma(sp)
    V = total_variation(M, P, Q)
    for e in real:
        if 0 < e:
            e0: 0 < e
            K, near = choose(L.small_inverse(e0))
            kk: K <= K = linarith
            small: 1 / (real(K) + 1) < e = by(near, kk)
            d = 1 / (real(K) + 1)
            n = Suc(K)
            d0: 0 < d = L.small_inverse_pos
            nd1: real(n) == real(K) + 1 = linarith
            k0: 0 <= real(K) = linarith
            kp: ~(real(K) + 1 == 0) = linarith(k0)
            dv: (real(K) + 1) * d == 1 = L.real_div_lmul(kp)
            nd: real(n) * d == 1 = by(nd1, dv)
            for x in a:
                bx: (0 <= phi(x)) & (phi(x) <= 1) = tx
                le1: phi(x) <= 1 = L.conjD2(bx)
                u: phi(x) <= real(n) * d = linarith(le1, nd)
            top: all(phi(x) <= real(n) * d for x in a) = u
            lp = L.layer_cake(hp, y0, top, d0)
            lq = L.layer_cake(hq, y0, top, d0)

            def U(i: nat):
                return d * P({w for w in a if real(i) * d < phi(w)})

            def W(i: nat):
                return d * Q({w for w in a if real(i) * d < phi(w)})

            def Z(i: nat):
                return d * V

            for i in nat:
                m: {w for w in a if real(i) * d < phi(w)} in M = L.rv_gt(sg, rv)
                g = L.tv_upper(sp, sq, m)
                gb = L.real_abs_bounds(g)
                g1: P({w for w in a if real(i) * d < phi(w)}) <= Q({w for w in a if real(i) * d < phi(w)}) + V = linarith(L.conjD2(gb))
                g2: Q({w for w in a if real(i) * d < phi(w)}) <= P({w for w in a if real(i) * d < phi(w)}) + V = linarith(L.conjD1(gb))
                d0le: 0 <= d = linarith(d0)
                m1: d * P({w for w in a if real(i) * d < phi(w)}) <= d * (Q({w for w in a if real(i) * d < phi(w)}) + V) = L.real_le_lmul(d0le, g1)
                m2: d * Q({w for w in a if real(i) * d < phi(w)}) <= d * (P({w for w in a if real(i) * d < phi(w)}) + V) = L.real_le_lmul(d0le, g2)
                r1: d * (Q({w for w in a if real(i) * d < phi(w)}) + V) == d * Q({w for w in a if real(i) * d < phi(w)}) + d * V = ring
                r2: d * (P({w for w in a if real(i) * d < phi(w)}) + V) == d * P({w for w in a if real(i) * d < phi(w)}) + d * V = ring
                c1: U(i) <= W(i) + Z(i) = linarith(m1, r1)
                c2: W(i) <= U(i) + Z(i) = linarith(m2, r2)
            s1: psum(U, n) <= psum(lambda i: W(i) + Z(i), n) = L.psum_mono(c1)
            s2: psum(W, n) <= psum(lambda i: U(i) + Z(i), n) = L.psum_mono(c2)
            a1: psum(lambda i: W(i) + Z(i), n) == psum(W, n) + psum(Z, n) = L.psum_add
            a2: psum(lambda i: U(i) + Z(i), n) == psum(U, n) + psum(Z, n) = L.psum_add
            zc: psum(lambda i: d * V, n) == real(n) * (d * V) = L.experiments_psum_const
            z1: real(n) * (d * V) == (real(n) * d) * V = ring
            z3: (real(n) * d) * V == 1 * V = by(nd)
            z2: (real(n) * d) * V == V = linarith(z3)
            zv: psum(Z, n) == V = by(zc, z1, z2)
            h1: p - q <= V + e = linarith(L.conjD1(lp), L.conjD2(lq), s1, a1, zv, small)
            h2: q - p <= V + e = linarith(L.conjD1(lq), L.conjD2(lp), s2, a2, zv, small)
        h: implies(0 < e, (p - q <= V + 1 * e) & (q - p <= V + 1 * e)) = by(auto, h1, h2)
    one: 0 <= real(1) = linarith
    for e in real:
        if 0 < e:
            f0: 0 < e
            hh: (p - q <= V + 1 * e) & (q - p <= V + 1 * e) = by(h, f0)
            c1: p - q <= V + 1 * e = L.conjD1(hh)
            c2: q - p <= V + 1 * e = L.conjD2(hh)
            z1: p - q <= V + e * 1 = linarith(c1)
            z2: q - p <= V + e * 1 = linarith(c2)
        y1: implies(0 < e, p - q <= V + e * 1) = z1
        y2: implies(0 < e, q - p <= V + e * 1) = z2
    u1: p - q <= V = L.measure_le_all(one, y1)
    u2: q - p <= V = L.measure_le_all(one, y2)
    l: -V <= p - q = linarith(u2)
    return by(L.real_abs_bounds, L.conjI(l, u1))


@theorem(theory='experiments')
def experiments_sigma_preimage(M: Set[Set[a]], C: Set[Set[b]], f: Fn[a, b]):
    "The sets whose preimage lies in a sigma algebra form a sigma algebra."
    sg, mem = given(sigma_algebra(M), all((B in C) == ({w for w in a if f(w) in B} in M) for B in tsets))
    show(sigma_algebra(C))
    sd = L.sigma_algebra_def(sg)
    comp: all(implies(A in M, diff(Set[a].univ, A) in M) for A in sets) = by(auto, sd)
    countable: all(implies(all(A(n) in M for n in nat), {w for w in a if any(w in A(n) for n in nat)} in M) for A in setseqs) = by(auto, sd)
    Wa = {w for w in a if True}
    wm: Wa in M = L.event_const(sg)
    for w in a:
        c1: (w in {w for w in a if f(w) in Set[b].univ}) == (f(w) in Set[b].univ) = L.member_collect
        c2: f(w) in Set[b].univ = L.member_univ
        c3: (w in Wa) == True = L.member_collect
        i: (w in Wa) == (w in {w for w in a if f(w) in Set[b].univ}) = by(auto, c1, c2, c3)
    se: Wa == {w for w in a if f(w) in Set[b].univ} = L.set_equal_iff(i)
    pw: {w for w in a if f(w) in Set[b].univ} in M = by(se, wm)
    u: Set[b].univ in C = by(auto, mem, pw)
    for B in tsets:
        if B in C:
            bc: B in C
            pb: {w for w in a if f(w) in B} in M = by(auto, mem, bc)
            cp: diff(Set[a].univ, {w for w in a if f(w) in B}) in M = by(comp, pb)
            for w in a:
                m1: (w in {w for w in a if f(w) in diff(Set[b].univ, B)}) == (f(w) in diff(Set[b].univ, B)) = L.member_collect
                m2: (f(w) in diff(Set[b].univ, B)) == ((f(w) in Set[b].univ) and ~(f(w) in B)) = L.member_diff
                m3: (w in diff(Set[a].univ, {w for w in a if f(w) in B})) == ((w in Set[a].univ) and ~(w in {w for w in a if f(w) in B})) = L.member_diff
                m4: (w in {w for w in a if f(w) in B}) == (f(w) in B) = L.member_collect
                m5: f(w) in Set[b].univ = L.member_univ
                m6: w in Set[a].univ = L.member_univ
                j: (w in diff(Set[a].univ, {w for w in a if f(w) in B})) == (w in {w for w in a if f(w) in diff(Set[b].univ, B)}) = by(auto, m1, m2, m3, m4, m5, m6)
            s2: diff(Set[a].univ, {w for w in a if f(w) in B}) == {w for w in a if f(w) in diff(Set[b].univ, B)} = L.set_equal_iff(j)
            p2: {w for w in a if f(w) in diff(Set[b].univ, B)} in M = by(s2, cp)
            x: diff(Set[b].univ, B) in C = by(auto, mem, p2)
        n: implies(B in C, diff(Set[b].univ, B) in C) = x
    for A in tsetseqs:
        if all(A(n) in C for n in nat):
            an: all(A(n) in C for n in nat)

            def B(n: nat):
                return {w for w in a if f(w) in A(n)}

            for n in nat:
                bm: B(n) in M = by(auto, mem, an)
            un: {w for w in a if any(w in B(n) for n in nat)} in M = by(countable, bm)
            V = {y for y in b if any(y in A(n) for n in nat)}
            for w in a:
                m1: (w in {w for w in a if f(w) in V}) == (f(w) in V) = L.member_collect
                m2: (f(w) in V) == any(f(w) in A(n) for n in nat) = L.member_collect
                m3: (w in {w for w in a if any(w in B(n) for n in nat)}) == any(w in B(n) for n in nat) = L.member_collect
                for n in nat:
                    m4: (w in B(n)) == (f(w) in A(n)) = L.member_collect
                k: (w in {w for w in a if any(w in B(n) for n in nat)}) == (w in {w for w in a if f(w) in V}) = by(blast, m1, m2, m3, m4)
            s3: {w for w in a if any(w in B(n) for n in nat)} == {w for w in a if f(w) in V} = L.set_equal_iff(k)
            p3: {w for w in a if f(w) in V} in M = by(s3, un)
            x: V in C = by(auto, mem, p3)
        cu: implies(all(A(n) in C for n in nat), {y for y in b if any(y in A(n) for n in nat)} in C) = x
    return by(L.sigma_algebra_def, u, n, cu)


@theorem(theory='experiments')
def measurable_map_borel(M: Set[Set[a]], phi: Fn[a, real]):
    "A map into the reals is measurable for the Borel sets exactly when it is a random variable."
    sg = given(sigma_algebra(M))
    show(measurable_map(M, borel_reals, phi) == random_var(M, phi))
    bs: sigma_algebra(borel_reals) = L.borel_sigma
    if measurable_map(M, borel_reals, phi):
        hm: measurable_map(M, borel_reals, phi)
        d = L.measurable_map_def(hm)
        al: all(implies(B in borel_reals, {w for w in a if phi(w) in B} in M) for B in rsets) = by(auto, d)
        for c in real:
            C = {x for x in real if x <= c}
            bid: random_var(borel_reals, lambda x: x) = L.borel_id
            cb: C in borel_reals = L.rv_le(bid)
            pre: {w for w in a if phi(w) in C} in M = by(al, cb)
            for w in a:
                i1: (w in {w for w in a if phi(w) in C}) == (phi(w) in C) = L.member_collect
                i2: (phi(w) in C) == (phi(w) <= c) = L.member_collect
                i3: (w in {w for w in a if phi(w) <= c}) == (phi(w) <= c) = L.member_collect
                i: (w in {w for w in a if phi(w) in C}) == (w in {w for w in a if phi(w) <= c}) = by(i1, i2, i3)
            se: {w for w in a if phi(w) in C} == {w for w in a if phi(w) <= c} = L.set_equal_iff(i)
            x: {w for w in a if phi(w) <= c} in M = by(se, pre)
        fwd: random_var(M, phi) = by(L.random_var_def, x)
    if random_var(M, phi):
        rv: random_var(M, phi)
        C2 = {B for B in rsets if {w for w in a if phi(w) in B} in M}
        for B in rsets:
            m2: (B in C2) == ({w for w in a if phi(w) in B} in M) = L.member_collect
        sc: sigma_algebra(C2) = L.experiments_sigma_preimage(sg, m2)
        for c in real:
            E = {x for x in real if x <= c}
            pm: {w for w in a if phi(w) <= c} in M = L.rv_le(rv)
            for w in a:
                i1: (w in {w for w in a if phi(w) in E}) == (phi(w) in E) = L.member_collect
                i2: (phi(w) in E) == (phi(w) <= c) = L.member_collect
                i3: (w in {w for w in a if phi(w) <= c}) == (phi(w) <= c) = L.member_collect
                i: (w in {w for w in a if phi(w) <= c}) == (w in {w for w in a if phi(w) in E}) = by(i1, i2, i3)
            se: {w for w in a if phi(w) <= c} == {w for w in a if phi(w) in E} = L.set_equal_iff(i)
            pm2: {w for w in a if phi(w) in E} in M = by(se, pm)
            x: E in C2 = by(auto, m2, pm2)
        rc: random_var(C2, lambda x: x) = by(L.random_var_def, x)
        for B in rsets:
            if B in borel_reals:
                bb: B in borel_reals
                bc: B in C2 = L.borel_least(sc, rc, bb)
                pb: {w for w in a if phi(w) in B} in M = by(auto, m2, bc)
            al2: implies(B in borel_reals, {w for w in a if phi(w) in B} in M) = pb
        back: measurable_map(M, borel_reals, phi) = by(L.measurable_map_def, L.conjI(sg, L.conjI(bs, al2)))
    return by(auto, fwd, back)


@theorem(theory='experiments')
def prob_space_image(M: Set[Set[a]], P: "'a set ⇒ real", N: Set[Set[b]], f: Fn[a, b]):
    "The law of a measurable function of a random element is a probability."
    hp, hm = given(prob_space(M, P), measurable_map(M, N, f))
    show(prob_space(N, image_measure(f, P)))
    d = L.measurable_map_def(hm)
    sn: sigma_algebra(N) = by(auto, d)
    al: all(implies(B in N, {w for w in a if f(w) in B} in M) for B in tsets) = by(auto, d)
    for B in tsets:
        if B in N:
            bn: B in N
            pm: {w for w in a if f(w) in B} in M = by(al, bn)
            im: P({w for w in a if f(w) in B}) == image_measure(f, P, B) = by(L.image_measure_def)
            x: ({w for w in a if f(w) in B} in M) and (P({w for w in a if f(w) in B}) == image_measure(f, P, B)) = L.conjI(pm, im)
        each: implies(B in N, ({w for w in a if f(w) in B} in M) and (P({w for w in a if f(w) in B}) == image_measure(f, P, B))) = x
    mm: measure_map(M, P, N, image_measure(f, P), f) = by(L.measure_map_def, each)
    return L.image_prob(hp, sn, mm)


@theorem(theory='experiments')
def tv_coupling(M: Set[Set[a]], E: "'w set", W: "'w set set", U: "'w set ⇒ real", X: "'w ⇒ 'a", Y: "'w ⇒ 'a"):
    "Two random elements that differ only on an event E have laws within P(E) of each other."
    hu, hx, hy, hE, off = given(prob_space(W, U), measurable_map(W, M, X), measurable_map(W, M, Y), E in W, all(implies(~(w in E), X(w) == Y(w)) for w in wpts))
    show(total_variation(M, image_measure(X, U), image_measure(Y, U)) <= U(E))
    px = L.prob_space_image(hu, hx)
    py = L.prob_space_image(hu, hy)
    xd = L.measurable_map_def(hx)
    yd = L.measurable_map_def(hy)
    xal: all(implies(A in M, {w for w in wpts if X(w) in A} in W) for A in sets) = by(auto, xd)
    yal: all(implies(A in M, {w for w in wpts if Y(w) in A} in W) for A in sets) = by(auto, yd)
    for A in sets:
        if A in M:
            am: A in M
            xm: {w for w in wpts if X(w) in A} in W = by(xal, am)
            ym: {w for w in wpts if Y(w) in A} in W = by(yal, am)
            for z in wpts:
                c1: (z in {w for w in wpts if X(w) in A}) == (X(z) in A) = L.member_collect
                c2: (z in {w for w in wpts if Y(w) in A}) == (Y(z) in A) = L.member_collect
                o: implies(~(z in E), X(z) == Y(z)) = by(auto, off)
                s1: implies(z in {w for w in wpts if X(w) in A}, (z in {w for w in wpts if Y(w) in A}) | (z in E)) = by(auto, c1, c2, o)
                s2: implies(z in {w for w in wpts if Y(w) in A}, (z in {w for w in wpts if X(w) in A}) | (z in E)) = by(auto, c1, c2, o)
            u1: U({w for w in wpts if X(w) in A}) <= U({w for w in wpts if Y(w) in A}) + U(E) = L.prob_union_le(hu, ym, hE, xm, s1)
            u2: U({w for w in wpts if Y(w) in A}) <= U({w for w in wpts if X(w) in A}) + U(E) = L.prob_union_le(hu, xm, hE, ym, s2)
            i1: image_measure(X, U, A) == U({w for w in wpts if X(w) in A}) = L.image_measure_def
            i2: image_measure(Y, U, A) == U({w for w in wpts if Y(w) in A}) = L.image_measure_def
            l: -U(E) <= image_measure(X, U, A) - image_measure(Y, U, A) = linarith(u2, i1, i2)
            h: image_measure(X, U, A) - image_measure(Y, U, A) <= U(E) = linarith(u1, i1, i2)
            x: abs(image_measure(X, U, A) - image_measure(Y, U, A)) <= U(E) = by(L.real_abs_bounds, L.conjI(l, h))
        bd: implies(A in M, abs(image_measure(X, U, A) - image_measure(Y, U, A)) <= U(E)) = x
    return L.tv_least(px, py, bd)


@theorem(theory='experiments')
def tv_image(M: Set[Set[a]], P: "'a set ⇒ real", Q: "'a set ⇒ real", N: Set[Set[b]], f: Fn[a, b]):
    "A function of the observation cannot increase the total variation."
    hp, hq, hm = given(prob_space(M, P), prob_space(M, Q), measurable_map(M, N, f))
    show(total_variation(N, image_measure(f, P), image_measure(f, Q)) <= total_variation(M, P, Q))
    ip = L.prob_space_image(hp, hm)
    iq = L.prob_space_image(hq, hm)
    d = L.measurable_map_def(hm)
    al: all(implies(B in N, {w for w in a if f(w) in B} in M) for B in tsets) = by(auto, d)
    for B in tsets:
        if B in N:
            bn: B in N
            pm: {w for w in a if f(w) in B} in M = by(al, bn)
            u = L.tv_upper(hp, hq, pm)
            i1: image_measure(f, P, B) == P({w for w in a if f(w) in B}) = L.image_measure_def
            i2: image_measure(f, Q, B) == Q({w for w in a if f(w) in B}) = L.image_measure_def
            e: image_measure(f, P, B) - image_measure(f, Q, B) == P({w for w in a if f(w) in B}) - Q({w for w in a if f(w) in B}) = by(i1, i2)
            x: abs(image_measure(f, P, B) - image_measure(f, Q, B)) <= total_variation(M, P, Q) = by(e, u)
        bd: implies(B in N, abs(image_measure(f, P, B) - image_measure(f, Q, B)) <= total_variation(M, P, Q)) = x
    return L.tv_least(ip, iq, bd)


# ---------------------------------------------------------------- channels

@theorem(theory='experiments')
def channel_value(M: Set[Set[a]], P: "'a set ⇒ real", N: Set[Set[b]], K: "'a ⇒ 'b set ⇒ real", B: Set[b]):
    "The probability of seeing an outcome in B after a channel is the expectation of K x B."
    hp, hc, bn = given(prob_space(M, P), is_channel(M, N, K), B in N)
    show(has_expect(M, P, lambda x: K(x, B), channel_law(M, P, K, B)))
    c = L.is_channel_def(hc)
    pk: all(prob_space(N, K(x)) for x in a) = by(auto, c)
    rvs: all(implies(C in N, random_var(M, lambda x: K(x, C))) for C in tsets) = by(auto, c)
    rv: random_var(M, lambda x: K(x, B)) = by(rvs, bn)
    for x in a:
        px: prob_space(N, K(x)) = pk
        p0 = L.prob_nonneg(px, bn)
        p1 = L.prob_le_1(px, bn)
        lo: -1 <= K(x, B) = linarith(p0)
        hi: K(x, B) <= 1 = p1
    ex: any(has_expect(M, P, lambda x: K(x, B), r) for r in real) = L.expect_bounded(hp, rv, lo, hi)
    r, hr = choose(ex)
    hl: has_lebesgue_integral(M, P, lambda x: K(x, B), r) = by(auto, L.has_expect_lebesgue, hr)
    e: lebesgue_integral(M, P, lambda x: K(x, B)) == r = L.lebesgue_integral_eq(hl)
    d: channel_law(M, P, K, B) == lebesgue_integral(M, P, lambda x: K(x, B)) = L.channel_law_def
    q: r == channel_law(M, P, K, B) = linarith(d, e)
    for x in a:
        rf: K(x, B) == K(x, B) = L.eq_refl
    return L.expect_same(hr, rf, q)


@theorem(theory='experiments')
def channel_law_prob(M: Set[Set[a]], P: "'a set ⇒ real", N: Set[Set[b]], K: "'a ⇒ 'b set ⇒ real"):
    "The law of what one sees through a channel is a probability."
    hp, hc = given(prob_space(M, P), is_channel(M, N, K))
    show(prob_space(N, channel_law(M, P, K)))
    c = L.is_channel_def(hc)
    sn: sigma_algebra(N) = by(auto, c)
    pk: all(prob_space(N, K(x)) for x in a) = by(auto, c)
    sd = L.sigma_algebra_def(sn)
    for B in tsets:
        if B in N:
            bn: B in N
            v = L.channel_value(hp, hc, bn)
            for x in a:
                px: prob_space(N, K(x)) = pk
                p0: 0 <= K(x, B) = L.prob_nonneg(px, bn)
            x: 0 <= channel_law(M, P, K, B) = L.expect_nonneg(v, p0)
        nn: implies(B in N, 0 <= channel_law(M, P, K, B)) = x
    W = {y for y in b if True}
    wn: W in N = L.event_const(sn)
    vw = L.channel_value(hp, hc, wn)
    for x in a:
        px: prob_space(N, K(x)) = pk
        for y in bs:
            mw: (y in W) == True = L.member_collect
            m: y in W = by(auto, mw)
        one: K(x, W) == real(1) = L.prob_all(px, m)
    cst: has_expect(M, P, lambda x: real(1), real(1)) = L.expect_const(hp)
    vw1: has_expect(M, P, lambda x: real(1), channel_law(M, P, K, W)) = L.expect_same(vw, one, L.eq_refl(x=channel_law(M, P, K, W)))
    u0: channel_law(M, P, K, W) == 1 = L.expect_unique(vw1, cst)
    for y in bs:
        mw1: (y in W) == True = L.member_collect
        mu: y in Set[b].univ = L.member_univ
        sm: (y in W) == (y in Set[b].univ) = by(auto, mw1, mu)
    wu: W == Set[b].univ = L.set_equal_iff(sm)
    u1: channel_law(M, P, K, Set[b].univ) == 1 = by(wu, u0)
    for A in tsetseqs:
        if all(A(n) in N for n in nat):
            an: all(A(n) in N for n in nat)
            if all(all(implies(~(m == n), A(m) & A(n) == Set[b]()) for n in nat) for m in nat):
                ap: all(all(implies(~(m == n), A(m) & A(n) == Set[b]()) for n in nat) for m in nat)
                U = {y for y in b if any(y in A(n) for n in nat)}
                un: {y for y in b if any(y in A(n) for n in nat)} in N = by(auto, sd, an)
                uv = L.channel_value(hp, hc, un)
                for n in nat:
                    bn: A(n) in N = an
                    vn = L.channel_value(hp, hc, bn)
                for m in nat:
                    for n in nat:
                        for y in bs:
                            if (y in A(m)) & (y in A(n)):
                                both: (y in A(m)) & (y in A(n))
                                if ~(m == n):
                                    ne: ~(m == n)
                                    em: A(m) & A(n) == Set[b]() = by(ap, ne)
                                    mi: y in A(m) & A(n) = by(auto, L.member_inter_iff, both)
                                    me: y in Set[b]() = by(em, mi)
                                    nm: ~(y in Set[b]()) = L.member_empty
                                    ff: False = by(taut, me, nm)
                                eq: m == n = by(auto, ff)
                            dj: implies(y in A(m), implies(y in A(n), m == n)) = by(auto, eq)

                def S(k: nat, x: a):
                    return psum(lambda n: K(x, A(n)), k)

                for k in nat:
                    ep = L.expect_psum(hp, vn, n=k)
                    s1: has_expect(M, P, lambda x: S(k, x), psum(lambda n: channel_law(M, P, K, A(n)), k)) = by(auto, ep)
                for x in a:
                    px: prob_space(N, K(x)) = pk
                    for y in bs:
                        cc: (y in U) == any(y in A(n) for n in nat) = L.member_collect
                    pc: seq_lim(psum(lambda n: K(x, A(n))), K(x, U)) = L.prob_countable(px, an, dj, cc)
                    lim: seq_lim(lambda k: S(k, x), K(x, U)) = by(pc)
                    for k in nat:
                        bk: A(k) in N = an
                        p0: 0 <= K(x, A(k)) = L.prob_nonneg(px, bk)
                        e: psum(lambda n: K(x, A(n)), Suc(k)) == psum(lambda n: K(x, A(n)), k) + K(x, A(k)) = L.psum_def_2
                        inc: S(k, x) <= S(Suc(k), x) = linarith(e, p0)
                res: seq_lim(psum(lambda n: channel_law(M, P, K, A(n))), channel_law(M, P, K, U)) = L.expect_increasing_lim(s1, inc, lim, uv, p=psum(lambda n: channel_law(M, P, K, A(n))))
            r: implies(all(all(implies(~(m == n), A(m) & A(n) == Set[b]()) for n in nat) for m in nat), seq_lim(psum(lambda n: channel_law(M, P, K, A(n))), channel_law(M, P, K, {y for y in b if any(y in A(n) for n in nat)}))) = by(auto, res)
        ca: implies(all(A(n) in N for n in nat), implies(all(all(implies(~(m == n), A(m) & A(n) == Set[b]()) for n in nat) for m in nat), seq_lim(psum(lambda n: channel_law(M, P, K, A(n))), channel_law(M, P, K, {y for y in b if any(y in A(n) for n in nat)})))) = r
    return by(auto, L.prob_space_def(M=N, P=channel_law(M, P, K)), sd, nn, u1, ca)


@theorem(theory='experiments')
def experiments_point_mass(N: Set[Set[b]], y: b, Q: "'b set ⇒ real"):
    "A point mass is a probability."
    sn, q = given(sigma_algebra(N), all(Q(B) == (real(1) if y in B else real(0)) for B in tsets))
    show(prob_space(N, Q))
    sd = L.sigma_algebra_def(sn)
    W = {z for z in b if True}
    mw: (y in W) == True = L.member_collect
    wm: y in W = by(auto, mw)
    qw: Q(W) == (real(1) if y in W else real(0)) = q
    vw: (real(1) if y in W else real(0)) == real(1) = L.if_P1(wm)
    u0: Q(W) == 1 = linarith(qw, vw)
    for z in bs:
        mw1: (z in W) == True = L.member_collect
        mu: z in Set[b].univ = L.member_univ
        sm: (z in W) == (z in Set[b].univ) = by(auto, mw1, mu)
    wu: W == Set[b].univ = L.set_equal_iff(sm)
    u1: Q(Set[b].univ) == 1 = by(wu, u0)
    for B in tsets:
        eq: Q(B) == (real(1) if y in B else real(0)) = q
        if y in B:
            c: y in B
            v: (real(1) if y in B else real(0)) == real(1) = L.if_P1(c)
            x: 0 <= Q(B) = linarith(eq, v)
        else:
            c: ~(y in B)
            v: (real(1) if y in B else real(0)) == real(0) = L.if_not_P1(c)
            x: 0 <= Q(B) = linarith(eq, v)
        nn: implies(B in N, 0 <= Q(B)) = by(auto, x)
    for A in tsetseqs:
        if all(A(n) in N for n in nat):
            if all(all(implies(~(m == n), A(m) & A(n) == Set[b]()) for n in nat) for m in nat):
                ap: all(all(implies(~(m == n), A(m) & A(n) == Set[b]()) for n in nat) for m in nat)
                U = {z for z in b if any(z in A(n) for n in nat)}
                cc: (y in U) == any(y in A(n) for n in nat) = L.member_collect
                for k in nat:
                    if y in A(k):
                        yk: y in A(k)
                        if any((m < k) and (y in A(m)) for m in nat):
                            ex: any((m < k) and (y in A(m)) for m in nat)
                            m, hm = choose(ex)
                            lt: m < k = L.conjD1(hm)
                            ym: y in A(m) = L.conjD2(hm)
                            ne: ~(m == k) = by(arith, lt)
                            em: A(m) & A(k) == Set[b]() = by(ap, ne)
                            mi: y in A(m) & A(k) = by(auto, L.member_inter_iff, ym, yk)
                            me: y in Set[b]() = by(em, mi)
                            nm: ~(y in Set[b]()) = L.member_empty
                            ff: False = by(taut, me, nm)
                        first: ~any((m < k) and (y in A(m)) for m in nat) = by(auto, ff)
                    same: (y in A(k)) == ((y in A(k)) and ~any((m < k) and (y in A(m)) for m in nat)) = by(auto, first)
                for k in nat:
                    eq: Q(A(k)) == (real(1) if y in A(k) else real(0)) = q
                    cg: (real(1) if y in A(k) else real(0)) == (real(1) if (y in A(k)) and ~any((m < k) and (y in A(m)) for m in nat) else real(0)) = by(same)
                    term: Q(A(k)) == (real(1) if (y in A(k)) and ~any((m < k) and (y in A(m)) for m in nat) else real(0)) = by(eq, cg)
                for n in nat:
                    for i in nat:
                        ti: implies(i < n, Q(A(i)) == (real(1) if (y in A(i)) and ~any((m < i) and (y in A(m)) for m in nat) else real(0))) = by(auto, term)
                    ps: psum(lambda k: Q(A(k)), n) == psum(lambda k: real(1) if (y in A(k)) and ~any((m < k) and (y in A(m)) for m in nat) else real(0), n) = L.psum_cong(ti)
                    pf: psum(lambda k: real(1) if (y in A(k)) and ~any((m < k) and (y in A(m)) for m in nat) else real(0), n) == (real(1) if any((m < n) and (y in A(m)) for m in nat) else real(0)) = L.psum_first
                    sm: psum(lambda k: Q(A(k)), n) == (real(1) if any((m < n) and (y in A(m)) for m in nat) else real(0)) = by(ps, pf)
                uq: Q(U) == (real(1) if y in U else real(0)) = q
                if any(y in A(n) for n in nat):
                    ex: any(y in A(n) for n in nat)
                    K0, hK = choose(ex)
                    yu: y in U = by(auto, cc, ex)
                    v1: (real(1) if y in U else real(0)) == real(1) = L.if_P1(yu)
                    u2: Q(U) == 1 = linarith(uq, v1)
                    for n in nat:
                        if Suc(K0) <= n:
                            g: Suc(K0) <= n
                            lt: K0 < n = by(arith, g)
                            ex2: any((m < n) and (y in A(m)) for m in nat) = by(L.conjI(lt, hK), witness=K0)
                            v2: (real(1) if any((m < n) and (y in A(m)) for m in nat) else real(0)) == real(1) = L.if_P1(ex2)
                            z1: psum(lambda k: Q(A(k)), n) == real(1) = by(sm, v2)
                            z: psum(lambda k: Q(A(k)), n) == Q(U) = by(z1, u2)
                        ev: implies(Suc(K0) <= n, psum(lambda k: Q(A(k)), n) == Q(U)) = z
                    lim1: seq_lim(lambda n: psum(lambda k: Q(A(k)), n), Q(U)) = L.seq_lim_eventually(ev)
                    lim: seq_lim(psum(lambda n: Q(A(n))), Q(U)) = by(lim1)
                else:
                    none: ~any(y in A(n) for n in nat)
                    nu: ~(y in U) = by(auto, cc, none)
                    v1: (real(1) if y in U else real(0)) == real(0) = L.if_not_P1(nu)
                    u0: Q(U) == 0 = linarith(uq, v1)
                    for n in nat:
                        if any((m < n) and (y in A(m)) for m in nat):
                            ex3: any((m < n) and (y in A(m)) for m in nat)
                            m, hm = choose(ex3)
                            ym: y in A(m) = L.conjD2(hm)
                            ex4: any(y in A(n) for n in nat) = by(ym, witness=m)
                            ff2: False = by(taut, ex4, none)
                        ne: ~any((m < n) and (y in A(m)) for m in nat) = by(auto, ff2)
                        v2: (real(1) if any((m < n) and (y in A(m)) for m in nat) else real(0)) == real(0) = L.if_not_P1(ne)
                        z1: psum(lambda k: Q(A(k)), n) == real(0) = by(sm, v2)
                        z0: psum(lambda k: Q(A(k)), n) == Q(U) = by(z1, u0)
                    for n in nat:
                        ev0: implies(0 <= n, psum(lambda k: Q(A(k)), n) == Q(U)) = by(auto, z0)
                    lim1: seq_lim(lambda n: psum(lambda k: Q(A(k)), n), Q(U)) = L.seq_lim_eventually(ev0)
                    lim: seq_lim(psum(lambda n: Q(A(n))), Q(U)) = by(lim1)
            r: implies(all(all(implies(~(m == n), A(m) & A(n) == Set[b]()) for n in nat) for m in nat), seq_lim(psum(lambda n: Q(A(n))), Q({z for z in b if any(z in A(n) for n in nat)}))) = by(auto, lim)
        ca: implies(all(A(n) in N for n in nat), implies(all(all(implies(~(m == n), A(m) & A(n) == Set[b]()) for n in nat) for m in nat), seq_lim(psum(lambda n: Q(A(n))), Q({z for z in b if any(z in A(n) for n in nat)})))) = r
    return by(auto, L.prob_space_def(M=N, P=Q), sd, nn, u1, ca)


@theorem(theory='experiments')
def is_channel_map(M: Set[Set[a]], N: Set[Set[b]], f: Fn[a, b]):
    "A measurable function is a channel."
    hm = given(measurable_map(M, N, f))
    show(is_channel(M, N, map_channel(f)))
    d = L.measurable_map_def(hm)
    sm: sigma_algebra(M) = by(auto, d)
    sn: sigma_algebra(N) = by(auto, d)
    al: all(implies(B in N, {w for w in a if f(w) in B} in M) for B in tsets) = by(auto, d)
    for x in a:
        for B in tsets:
            e: map_channel(f, x, B) == (real(1) if f(x) in B else real(0)) = L.map_channel_def
        pm: prob_space(N, map_channel(f, x)) = L.experiments_point_mass(sn, e)
    for B in tsets:
        if B in N:
            bn: B in N
            pre: {w for w in a if f(w) in B} in M = by(al, bn)
            ind: random_var(M, lambda x: real(1) if x in {w for w in a if f(w) in B} else real(0)) = L.rv_indicator(sm, pre)
            for x in a:
                m: (x in {w for w in a if f(w) in B}) == (f(x) in B) = L.member_collect
                e: map_channel(f, x, B) == (real(1) if f(x) in B else real(0)) = L.map_channel_def
                q: (real(1) if x in {w for w in a if f(w) in B} else real(0)) == map_channel(f, x, B) = by(m, e)
            rv: random_var(M, lambda x: map_channel(f, x, B)) = L.rv_same(ind, q)
        r: implies(B in N, random_var(M, lambda x: map_channel(f, x, B))) = rv
    return by(auto, L.is_channel_def(M=M, N=N, K=map_channel(f)), sm, sn, pm, r)


@theorem(theory='experiments')
def channel_law_map(M: Set[Set[a]], P: "'a set ⇒ real", N: Set[Set[b]], B: Set[b], f: Fn[a, b]):
    "The law seen through a deterministic channel is the image of the law."
    hp, hm, bn = given(prob_space(M, P), measurable_map(M, N, f), B in N)
    show(channel_law(M, P, map_channel(f), B) == image_measure(f, P, B))
    d = L.measurable_map_def(hm)
    al: all(implies(C in N, {w for w in a if f(w) in C} in M) for C in tsets) = by(auto, d)
    pre: {w for w in a if f(w) in B} in M = by(al, bn)
    hc = L.is_channel_map(hm)
    v = L.channel_value(hp, hc, bn)
    ind = L.expect_indicator(hp, pre)
    for x in a:
        m: (x in {w for w in a if f(w) in B}) == (f(x) in B) = L.member_collect
        e: map_channel(f, x, B) == (real(1) if f(x) in B else real(0)) = L.map_channel_def
        q: (real(1) if x in {w for w in a if f(w) in B} else real(0)) == map_channel(f, x, B) = by(m, e)
    v2: has_expect(M, P, lambda x: map_channel(f, x, B), P({w for w in a if f(w) in B})) = L.expect_same(ind, q, L.eq_refl(x=P({w for w in a if f(w) in B})))
    u: channel_law(M, P, map_channel(f), B) == P({w for w in a if f(w) in B}) = L.expect_unique(v, v2)
    i: image_measure(f, P, B) == P({w for w in a if f(w) in B}) = L.image_measure_def
    return linarith(u, i)


@theorem(theory='experiments')
def is_channel_noise(M: Set[Set[a]], N: Set[Set[b]], B: Set[b], D: "'c set set", m: "'c set ⇒ real", g: "'a ⇒ 'c ⇒ 'b"):
    "A measurable function of the input and independent noise is a channel."
    sm, pm, sn, je = given(sigma_algebra(M), prob_space(D, m), sigma_algebra(N),
        all(implies(C in N, joint_event(M, D, lambda x, y: g(x, y) in C)) for C in tsets))
    show(is_channel(M, N, lambda x: image_measure(g(x), m)))
    sd = L.prob_space_sigma(pm)
    for C in tsets:
        if C in N:
            cn: C in N
            j: joint_event(M, D, lambda x, y: g(x, y) in C) = by(je, cn)
            t = L.tonelli_event(pm, j)
            x1: all({y for y in cpts if g(x, y) in C} in D for x in a) = L.conjD1(t)
            x2: random_var(M, lambda x: m({y for y in cpts if g(x, y) in C})) = L.conjD2(t)
        sl: implies(C in N, all({y for y in cpts if g(x, y) in C} in D for x in a)) = x1
        rvc: implies(C in N, random_var(M, lambda x: m({y for y in cpts if g(x, y) in C}))) = x2
    for x in a:
        for C in tsets:
            if C in N:
                cn: C in N
                s1: all({y for y in cpts if g(z, y) in C} in D for z in a) = by(sl, cn)
                s2: {y for y in cpts if g(x, y) in C} in D = s1
            al: implies(C in N, {y for y in cpts if g(x, y) in C} in D) = s2
        mm: measurable_map(D, N, g(x)) = by(L.measurable_map_def, L.conjI(sd, L.conjI(sn, al)))
        pr: prob_space(N, image_measure(g(x), m)) = L.prob_space_image(pm, mm)
    for C in tsets:
        if C in N:
            cn: C in N
            r2: random_var(M, lambda x: m({y for y in cpts if g(x, y) in C})) = by(rvc, cn)
            for x in a:
                e: image_measure(g(x), m, C) == m({y for y in cpts if g(x, y) in C}) = L.image_measure_def
                q: m({y for y in cpts if g(x, y) in C}) == image_measure(g(x), m, C) = by(e)
            rv: random_var(M, lambda x: image_measure(g(x), m, C)) = L.rv_same(r2, q)
        r: implies(C in N, random_var(M, lambda x: image_measure(g(x), m, C))) = rv
    return by(auto, L.is_channel_def(M=M, N=N, K=lambda x: image_measure(g(x), m)), sm, sn, pr, r)


@theorem(theory='experiments')
def experiment_channel(M: Set[Set[a]], N: Set[Set[b]], K: "'a ⇒ 'b set ⇒ real", T: "'t set", Pt: "'t ⇒ 'a set ⇒ real", t: "'t"):
    "Looking at an experiment through a channel gives an experiment."
    he, hc = given(is_experiment(T, M, Pt), is_channel(M, N, K))
    show(is_experiment(T, N, lambda t: channel_law(M, Pt(t), K)))
    e = L.is_experiment_def(he)
    ps: all(implies(t in T, prob_space(M, Pt(t))) for t in tpts) = by(auto, e)
    c = L.is_channel_def(hc)
    sn: sigma_algebra(N) = by(auto, c)
    for u in tpts:
        if u in T:
            ut: u in T
            pu: prob_space(M, Pt(u)) = by(ps, ut)
            x: prob_space(N, channel_law(M, Pt(u), K)) = L.channel_law_prob(pu, hc)
        r: implies(u in T, prob_space(N, channel_law(M, Pt(u), K))) = x
    return by(auto, L.is_experiment_def(T=T, M=N, P=lambda t: channel_law(M, Pt(t), K)), sn, r)


@theorem(theory='experiments')
def tv_channel(M: Set[Set[a]], P: "'a set ⇒ real", Q: "'a set ⇒ real", N: Set[Set[b]], K: "'a ⇒ 'b set ⇒ real"):
    "No channel increases the total variation."
    hp, hq, hc = given(prob_space(M, P), prob_space(M, Q), is_channel(M, N, K))
    show(total_variation(N, channel_law(M, P, K), channel_law(M, Q, K)) <= total_variation(M, P, Q))
    ip = L.channel_law_prob(hp, hc)
    iq = L.channel_law_prob(hq, hc)
    c = L.is_channel_def(hc)
    pk: all(prob_space(N, K(x)) for x in a) = by(auto, c)
    rvs: all(implies(C in N, random_var(M, lambda x: K(x, C))) for C in tsets) = by(auto, c)
    for B in tsets:
        if B in N:
            bn: B in N
            rv: random_var(M, lambda x: K(x, B)) = by(rvs, bn)
            for x in a:
                px: prob_space(N, K(x)) = pk
                p0: 0 <= K(x, B) = L.prob_nonneg(px, bn)
                p1: K(x, B) <= 1 = L.prob_le_1(px, bn)
                both: (0 <= K(x, B)) & (K(x, B) <= 1) = L.conjI(p0, p1)
            tst: is_test(M, lambda x: K(x, B)) = by(L.is_test_def, L.conjI(rv, both))
            vp = L.channel_value(hp, hc, bn)
            vq = L.channel_value(hq, hc, bn)
            x: abs(channel_law(M, P, K, B) - channel_law(M, Q, K, B)) <= total_variation(M, P, Q) = L.tv_test(tst, vp, vq)
        bd: implies(B in N, abs(channel_law(M, P, K, B) - channel_law(M, Q, K, B)) <= total_variation(M, P, Q)) = x
    return L.tv_least(ip, iq, bd)


# ---------------------------------------------------------------- Le Cam's two points

@theorem(theory='experiments')
def le_cam_test(M: Set[Set[a]], P: "'a set ⇒ real", Q: "'a set ⇒ real", phi: Fn[a, real], p: real, q: real):
    "The two error probabilities of any test add up to at least one minus the total variation."
    ht, hp, hq = given(is_test(M, phi), has_expect(M, P, phi, p), has_expect(M, Q, lambda x: 1 - phi(x), q))
    show(1 - total_variation(M, P, Q) <= p + q)
    sq = L.expect_space(hq)
    one: has_expect(M, Q, lambda x: real(1), real(1)) = L.expect_const(sq)
    d = L.expect_sub(one, hq)
    for x in a:
        e: 1 - (1 - phi(x)) == phi(x) = ring
    f: has_expect(M, Q, phi, 1 - q) = L.expect_same(d, e, L.eq_refl(x=1 - q))
    u = L.tv_test(ht, hp, f)
    b = L.real_abs_bounds(u)
    return linarith(L.conjD1(b))


@theorem(theory='experiments')
def le_cam_sharp(M: Set[Set[a]], P: "'a set ⇒ real", Q: "'a set ⇒ real", A: Set[a], e: real):
    "Some event makes the two error probabilities as small as one minus the total variation."
    hp, hq, e0 = given(prob_space(M, P), prob_space(M, Q), 0 < e)
    show(any((A in M) and (P(A) + Q({x for x in a if ~(x in A)}) < 1 - total_variation(M, P, Q) + e) for A in sets))
    sg = L.prob_space_sigma(hp)
    S = {r for r in real if any((B in M) and (r == abs(P(B) - Q(B))) for B in sets)}
    W = {w for w in a if True}
    u: W in M = L.event_const(sg)
    v = abs(P(W) - Q(W))
    mem: (v in S) == any((B in M) and (v == abs(P(B) - Q(B))) for B in sets) = L.member_collect
    rf: v == v = L.eq_refl
    ex: any((B in M) and (v == abs(P(B) - Q(B))) for B in sets) = by(L.conjI(u, rf), witness=W)
    vS: v in S = by(auto, mem, ex)
    if S == Set[real]():
        se: S == Set[real]()
        ve: v in Set[real]() = by(se, vS)
        nm: ~(v in Set[real]()) = L.member_empty
        ff: False = by(taut, ve, nm)
    ne: ~(S == Set[real]()) = by(auto, ff)
    for r in real:
        if r in S:
            rS: r in S
            m2: (r in S) == any((B in M) and (r == abs(P(B) - Q(B))) for B in sets) = L.member_collect
            ex2: any((B in M) and (r == abs(P(B) - Q(B))) for B in sets) = by(auto, m2, rS)
            B, pB = choose(ex2)
            bM: B in M = L.conjD1(pB)
            eq: r == abs(P(B) - Q(B)) = L.conjD2(pB)
            p1 = L.prob_le_1(hp, bM)
            q1 = L.prob_le_1(hq, bM)
            p0 = L.prob_nonneg(hp, bM)
            q0 = L.prob_nonneg(hq, bM)
            d1: P(B) - Q(B) <= 1 = linarith(p1, q0)
            d2: -1 <= P(B) - Q(B) = linarith(p0, q1)
            le: abs(P(B) - Q(B)) <= 1 = by(L.real_abs_bounds, L.conjI(d2, d1))
            x: r <= 1 = linarith(eq, le)
        bd: implies(r in S, r <= 1) = x
    bounded: any(all(implies(r in S, r <= c) for r in real) for c in real) = by(bd, witness=1)
    V = total_variation(M, P, Q)
    d = L.total_variation_def(M=M, P=P, Q=Q)
    lt: V - e < sup(S) = linarith(d, e0)
    got: any((r in S) and (V - e < r) for r in real) = L.sup_approach(ne, bounded, lt)
    r, hr = choose(got)
    rS: r in S = L.conjD1(hr)
    big: V - e < r = L.conjD2(hr)
    m3: (r in S) == any((B in M) and (r == abs(P(B) - Q(B))) for B in sets) = L.member_collect
    ex3: any((B in M) and (r == abs(P(B) - Q(B))) for B in sets) = by(auto, m3, rS)
    B, pB = choose(ex3)
    bM: B in M = L.conjD1(pB)
    eq: r == abs(P(B) - Q(B)) = L.conjD2(pB)
    BB = {x for x in a if ~(x in B)}
    bw: {x for x in a if x in B} in M = L.event_member(bM)
    cm: BB in M = L.event_not(sg, bw)
    pc: P(BB) == 1 - P(B) = L.prob_compl(hp, bM)
    qc: Q(BB) == 1 - Q(B) = L.prob_compl(hq, bM)
    if P(B) <= Q(B):
        c: P(B) <= Q(B)
        n0: P(B) - Q(B) <= 0 = linarith(c)
        ab: abs(P(B) - Q(B)) == -(P(B) - Q(B)) = by(auto, L.real_abs_neg_eq(n0))
        fin: P(B) + Q(BB) < 1 - V + e = linarith(qc, eq, ab, big)
        k1: (B in M) and (P(B) + Q({x for x in a if ~(x in B)}) < 1 - V + e) = L.conjI(bM, fin)
        y1: any((A in M) and (P(A) + Q({x for x in a if ~(x in A)}) < 1 - V + e) for A in sets) = by(k1, witness=B)
    else:
        c: ~(P(B) <= Q(B))
        n0: 0 <= P(B) - Q(B) = linarith(c)
        ab: abs(P(B) - Q(B)) == P(B) - Q(B) = L.real_abs_pos_eq(n0)
        C = {x for x in a if ~(x in BB)}
        for x in a:
            i1: (x in C) == ~(x in BB) = L.member_collect
            i2: (x in BB) == ~(x in B) = L.member_collect
            i: (x in C) == (x in B) = by(auto, i1, i2)
        se: C == B = L.set_equal_iff(i)
        qc2: Q(C) == Q(B) = by(se)
        fin: P(BB) + Q(C) < 1 - V + e = linarith(pc, qc2, eq, ab, big)
        k2: (BB in M) and (P(BB) + Q({x for x in a if ~(x in BB)}) < 1 - V + e) = L.conjI(cm, fin)
        y2: any((A in M) and (P(A) + Q({x for x in a if ~(x in A)}) < 1 - V + e) for A in sets) = by(k2, witness=BB)
    return by(auto, y1, y2)


@theorem(theory='experiments')
def le_cam_losses(M: Set[Set[a]], P: "'a set ⇒ real", Q: "'a set ⇒ real", p: real, q: real, s: real, l0: Fn[a, real], l1: Fn[a, real]):
    "Two losses that add up to at least s have expectations adding up to at least s times one minus the total variation."
    n0, n1, sum_, s0, hp, hq = given(all(0 <= l0(x) for x in a), all(0 <= l1(x) for x in a),
        all(s <= l0(x) + l1(x) for x in a), 0 <= s, has_expect(M, P, l0, p), has_expect(M, Q, l1, q))
    show(s * (1 - total_variation(M, P, Q)) <= p + q)
    sp = L.expect_space(hp)
    sq = L.expect_space(hq)
    sg = L.prob_space_sigma(sp)
    if 0 < s:
        sc: 0 < s
        c = 1 / s
        one1: 0 < real(1) = linarith
        cp: 0 < c = L.real_lt_div(one1, sc)
        c0: 0 <= c = linarith(cp)
        sn: ~(s == 0) = linarith(sc)
        cs: s * c == 1 = L.real_div_lmul(sn)

        def phi(x: a):
            return min(1, c * l0(x))

        rl: random_var(M, l0) = L.expect_rv(hp)
        r1: random_var(M, lambda x: c * l0(x)) = L.rv_scale(sg, rl)
        r2: random_var(M, lambda x: real(1)) = L.rv_const(sg)
        rv: random_var(M, lambda x: phi(x)) = L.rv_min(sg, r2, r1)
        for x in a:
            a0: 0 <= l0(x) = n0
            m0: 0 <= c * l0(x) = by(arith, c0, a0)
            lo: 0 <= phi(x) = by(arith, m0)
            hi: phi(x) <= 1 = by(arith)
            both: (0 <= phi(x)) & (phi(x) <= 1) = L.conjI(lo, hi)
            lob: -1 <= phi(x) = linarith(lo)
            le: phi(x) <= c * l0(x) = by(arith)
            m1: s * phi(x) <= s * (c * l0(x)) = L.real_le_lmul(s0, le)
            m2: s * (c * l0(x)) == (s * c) * l0(x) = ring
            m3: (s * c) * l0(x) == 1 * l0(x) = by(cs)
            below: s * phi(x) <= l0(x) = linarith(m1, m2, m3)
            a1: 0 <= l1(x) = n1
            sm: s <= l0(x) + l1(x) = sum_
            if c * l0(x) <= 1:
                k: c * l0(x) <= 1
                ev: phi(x) == c * l0(x) = by(arith, k)
                n2: s * phi(x) == s * (c * l0(x)) = by(ev)
                n3: s * phi(x) == l0(x) = linarith(n2, m2, m3)
                above: s * (1 - phi(x)) <= l1(x) = by(arith, n3, sm)
            else:
                k: ~(c * l0(x) <= 1)
                ev: phi(x) == 1 = by(arith, k)
                n2: s * (1 - phi(x)) == 0 = by(ev, arith)
                above: s * (1 - phi(x)) <= l1(x) = linarith(n2, a1)
        tst: is_test(M, lambda x: phi(x)) = by(L.is_test_def, L.conjI(rv, both))
        ex1: any(has_expect(M, P, lambda x: phi(x), r) for r in real) = L.expect_bounded(sp, rv, lob, hi)
        ex2: any(has_expect(M, Q, lambda x: phi(x), r) for r in real) = L.expect_bounded(sq, rv, lob, hi)
        r, hr = choose(ex1)
        t, ht = choose(ex2)
        e1 = L.expect_scale(hr, c=s)
        le1: s * r <= p = L.expect_mono(e1, hp, below)
        one: has_expect(M, Q, lambda x: real(1), real(1)) = L.expect_const(sq)
        e2 = L.expect_sub(one, ht)
        e3 = L.expect_scale(e2, c=s)
        le2: s * (1 - t) <= q = L.expect_mono(e3, hq, above)
        u = L.tv_test(tst, hr, ht)
        b = L.real_abs_bounds(u)
        dif: t - r <= total_variation(M, P, Q) = linarith(L.conjD1(b))
        k1: 1 - total_variation(M, P, Q) <= 1 - (t - r) = linarith(dif)
        k2: s * (1 - total_variation(M, P, Q)) <= s * (1 - (t - r)) = L.real_le_lmul(s0, k1)
        k3: s * (1 - (t - r)) == s * r + s * (1 - t) = ring
        pos: s * (1 - total_variation(M, P, Q)) <= p + q = linarith(k2, k3, le1, le2)
    else:
        nz: ~(0 < s)
        z: s == 0 = linarith(nz, s0)
        p0: 0 <= p = L.expect_nonneg(hp, n0)
        q0: 0 <= q = L.expect_nonneg(hq, n1)
        w: s * (1 - total_variation(M, P, Q)) == 0 = by(z, arith)
        zer: s * (1 - total_variation(M, P, Q)) <= p + q = linarith(w, p0, q0)
    return by(auto, pos, zer)


@theorem(theory='experiments')
def le_cam_minimax(M: Set[Set[a]], s: real, T: "'t set", Pt: "'t ⇒ 'a set ⇒ real", loss: "'t ⇒ 'd ⇒ real", t: "'t", u: "'t"):
    "Le Cam's lower bound: two parameters that are hard to tell apart and whose losses cannot both be small."
    tT, uT, n0, n1, sum_, s0 = given(t in T, u in T, all(0 <= loss(t, z) for z in dpts), all(0 <= loss(u, z) for z in dpts),
        all(s <= loss(t, z) + loss(u, z) for z in dpts), 0 <= s)
    show(minimax_at_least(T, M, Pt, loss, s * (1 - total_variation(M, Pt(t), Pt(u))) / 2))
    c = s * (1 - total_variation(M, Pt(t), Pt(u))) / 2
    for d in rules:
        for b_ in real:
            if risk_bound(T, M, Pt, loss, d, b_):
                rb: risk_bound(T, M, Pt, loss, d, b_)
                al: all(implies(v in T, any(has_expect(M, Pt(v), lambda x: loss(v, d(x)), r) and r <= b_ for r in real)) for v in tpts) = L.risk_bound_def(rb)
                e1: any(has_expect(M, Pt(t), lambda x: loss(t, d(x)), r) and r <= b_ for r in real) = by(al, tT)
                e2: any(has_expect(M, Pt(u), lambda x: loss(u, d(x)), r) and r <= b_ for r in real) = by(al, uT)
                r1, h1 = choose(e1)
                r2, h2 = choose(e2)
                x1: has_expect(M, Pt(t), lambda x: loss(t, d(x)), r1) = L.conjD1(h1)
                x2: has_expect(M, Pt(u), lambda x: loss(u, d(x)), r2) = L.conjD1(h2)
                b1: r1 <= b_ = L.conjD2(h1)
                b2: r2 <= b_ = L.conjD2(h2)
                for x in a:
                    m0: 0 <= loss(t, d(x)) = n0
                    m1: 0 <= loss(u, d(x)) = n1
                    sm: s <= loss(t, d(x)) + loss(u, d(x)) = sum_
                lc = L.le_cam_losses(m0, m1, sm, s0, x1, x2, l0=lambda x: loss(t, d(x)), l1=lambda x: loss(u, d(x)))
                half: c == s * (1 - total_variation(M, Pt(t), Pt(u))) / 2 = L.eq_refl
                fin: c <= b_ = linarith(lc, b1, b2)
            g: implies(risk_bound(T, M, Pt, loss, d, b_), c <= b_) = fin
    return by(L.minimax_at_least_def, g)


@theorem(theory='experiments')
def minimax_subset(M: Set[Set[a]], c: real, T: "'t set", Pt: "'t ⇒ 'a set ⇒ real", loss: "'t ⇒ 'd ⇒ real", t: "'t", S: "'t set"):
    "A lower bound for a smaller set of parameters holds for a larger one."
    sub, mm = given(all(implies(t in S, t in T) for t in tpts), minimax_at_least(S, M, Pt, loss, c))
    show(minimax_at_least(T, M, Pt, loss, c))
    al: all(implies(risk_bound(S, M, Pt, loss, d, b_), c <= b_) for d in rules for b_ in real) = L.minimax_at_least_def(mm)
    for d in rules:
        for b_ in real:
            if risk_bound(T, M, Pt, loss, d, b_):
                rb: risk_bound(T, M, Pt, loss, d, b_)
                ar: all(implies(v in T, any(has_expect(M, Pt(v), lambda x: loss(v, d(x)), r) and r <= b_ for r in real)) for v in tpts) = L.risk_bound_def(rb)
                for v in tpts:
                    if v in S:
                        vs: v in S
                        vt: v in T = by(sub, vs)
                        w: any(has_expect(M, Pt(v), lambda x: loss(v, d(x)), r) and r <= b_ for r in real) = by(ar, vt)
                    k: implies(v in S, any(has_expect(M, Pt(v), lambda x: loss(v, d(x)), r) and r <= b_ for r in real)) = w
                rs: risk_bound(S, M, Pt, loss, d, b_) = by(L.risk_bound_def, k)
                fin: c <= b_ = by(al, rs)
            g: implies(risk_bound(T, M, Pt, loss, d, b_), c <= b_) = fin
    return by(L.minimax_at_least_def, g)


@theorem(theory='experiments')
def minimax_image(M: Set[Set[a]], N: Set[Set[b]], f: Fn[a, b], c: real, T: "'t set", Pt: "'t ⇒ 'a set ⇒ real", loss: "'t ⇒ 'd ⇒ real", t: "'t"):
    "Seeing only a function of the observation cannot lower a minimax bound."
    he, hm, mm = given(is_experiment(T, M, Pt), measurable_map(M, N, f), minimax_at_least(T, M, Pt, loss, c))
    show(minimax_at_least(T, N, lambda t: image_measure(f, Pt(t)), loss, c))
    ex = L.is_experiment_def(he)
    ps: all(implies(v in T, prob_space(M, Pt(v))) for v in tpts) = by(auto, ex)
    md = L.measurable_map_def(hm)
    sm: sigma_algebra(M) = by(auto, md)
    sn: sigma_algebra(N) = by(auto, md)
    al_: all(implies(B in N, {w for w in a if f(w) in B} in M) for B in tsets) = by(auto, md)
    I = image_sets(f, M)
    for B in tsets:
        i1: (B in I) == ({w for w in a if f(w) in B} in M) = L.ae_image_mem
        sub: implies(B in N, B in I) = by(auto, al_, i1)
    si: sigma_algebra(I) = L.experiments_sigma_preimage(sm, i1)
    for B in tsets:
        pre: implies(B in I, {w for w in a if f(w) in B} in M) = by(auto, i1)
    mi: measurable_map(M, I, f) = by(L.measurable_map_def, L.conjI(sm, L.conjI(si, pre)))
    old: all(implies(risk_bound(T, M, Pt, loss, d, b_), c <= b_) for d in rules for b_ in real) = L.minimax_at_least_def(mm)
    for d in brules:
        for b_ in real:
            if risk_bound(T, N, lambda t: image_measure(f, Pt(t)), loss, d, b_):
                rb: risk_bound(T, N, lambda t: image_measure(f, Pt(t)), loss, d, b_)
                ar: all(implies(v in T, any(has_expect(N, image_measure(f, Pt(v)), lambda y: loss(v, d(y)), r) and r <= b_ for r in real)) for v in tpts) = L.risk_bound_def(rb)

                def e(x: a):
                    return d(f(x))

                for v in tpts:
                    if v in T:
                        vt: v in T
                        pv: prob_space(M, Pt(v)) = by(ps, vt)
                        w: any(has_expect(N, image_measure(f, Pt(v)), lambda y: loss(v, d(y)), r) and r <= b_ for r in real) = by(ar, vt)
                        r, hr = choose(w)
                        hx: has_expect(N, image_measure(f, Pt(v)), lambda y: loss(v, d(y)), r) = L.conjD1(hr)
                        rb_: r <= b_ = L.conjD2(hr)
                        pi = L.prob_space_image(pv, mi)
                        rvn = L.expect_rv(hx)
                        cse: has_expect(N, image_measure(f, Pt(v)), lambda y: loss(v, d(y)), r) == has_expect(I, image_measure(f, Pt(v)), lambda y: loss(v, d(y)), r) = L.cond_sub_expect(pi, sn, sub, rvn)
                        big: has_expect(I, image_measure(f, Pt(v)), lambda y: loss(v, d(y)), r) = by(cse, hx)
                        lb = L.has_expect_lebesgue(big)
                        hl: has_lebesgue_integral(I, image_measure(f, Pt(v)), lambda y: loss(v, d(y)), r) = L.conjD1(lb)
                        im = L.is_measure_prob_space(pv)
                        meas: is_measure(M, Pt(v)) = L.conjD1(L.conjD1(im))
                        un: Set[a].univ in M = L.conjD2(L.conjD1(im))
                        one: Pt(v, Set[a].univ) == 1 = L.conjD2(im)
                        li: has_lebesgue_integral(I, image_measure(f, Pt(v)), lambda y: loss(v, d(y)), r) == has_lebesgue_integral(M, Pt(v), lambda x: loss(v, e(x)), r) = L.lebesgue_integral_image(meas)
                        back: has_lebesgue_integral(M, Pt(v), lambda x: loss(v, e(x)), r) = by(li, hl)
                        he2: has_expect(M, Pt(v), lambda x: loss(v, e(x)), r) = by(L.has_expect_lebesgue, L.conjI(back, L.conjI(un, one)))
                        k0: has_expect(M, Pt(v), lambda x: loss(v, e(x)), r) and r <= b_ = L.conjI(he2, rb_)
                        k1: any(has_expect(M, Pt(v), lambda x: loss(v, e(x)), r) and r <= b_ for r in real) = by(k0, witness=r)
                    kk: implies(v in T, any(has_expect(M, Pt(v), lambda x: loss(v, e(x)), r) and r <= b_ for r in real)) = k1
                rm: risk_bound(T, M, Pt, loss, lambda x: e(x), b_) = by(L.risk_bound_def, kk)
                fin: c <= b_ = by(old, rm)
            g: implies(risk_bound(T, N, lambda t: image_measure(f, Pt(t)), loss, d, b_), c <= b_) = fin
    return by(L.minimax_at_least_def, g)


# ---------------------------------------------------------------- n adaptive rounds

@theorem(theory='experiments')
def experiments_bounded_expect(M: Set[Set[a]], P: "'a set ⇒ real", X: Fn[a, real]):
    "A bounded random variable has its Lebesgue integral as expectation."
    hp, rv, bd = given(prob_space(M, P), random_var(M, X), all((0 <= X(w)) & (X(w) <= 1) for w in a))
    show(has_expect(M, P, X, lebesgue_integral(M, P, X)))
    for w in a:
        both: (0 <= X(w)) & (X(w) <= 1) = bd
        lo: -1 <= X(w) = linarith(L.conjD1(both))
        hi: X(w) <= 1 = L.conjD2(both)
    ex: any(has_expect(M, P, X, r) for r in real) = L.expect_bounded(hp, rv, lo, hi)
    r, hr = choose(ex)
    hl: has_lebesgue_integral(M, P, X, r) = by(auto, L.has_expect_lebesgue, hr)
    e: lebesgue_integral(M, P, X) == r = L.lebesgue_integral_eq(hl)
    for w in a:
        rf: X(w) == X(w) = L.eq_refl
    q: r == lebesgue_integral(M, P, X) = linarith(e)
    return L.expect_same(hr, rf, q)


@theorem(theory='experiments')
def experiments_adaptive_round(N: Set[Set[b]], Q: "'q ⇒ 'b set ⇒ real", phi: "'s ⇒ real", s: "'s", n: nat, k: nat, xi: "'s ⇒ 'q", upd: "'s ⇒ 'b ⇒ 's"):
    "One more round is the expectation of the value of the remaining rounds."
    hp, rv, bd = given(prob_space(N, Q(xi(s))), random_var(N, lambda y: adaptive_value(N, Q, xi, upd, phi, k, upd(s, y))),
        all((0 <= adaptive_value(N, Q, xi, upd, phi, k, z)) & (adaptive_value(N, Q, xi, upd, phi, k, z) <= 1) for z in spts))
    show(has_expect(N, Q(xi(s)), lambda y: adaptive_value(N, Q, xi, upd, phi, k, upd(s, y)), adaptive_value(N, Q, xi, upd, phi, Suc(k), s)))

    def V(y: b):
        return adaptive_value(N, Q, xi, upd, phi, k, upd(s, y))

    for y in bs:
        both: (0 <= V(y)) & (V(y) <= 1) = bd
        lo: -1 <= V(y) = linarith(L.conjD1(both))
        hi: V(y) <= 1 = L.conjD2(both)
    rv2: random_var(N, lambda y: V(y)) = rv
    ex: any(has_expect(N, Q(xi(s)), lambda y: V(y), r) for r in real) = L.expect_bounded(hp, rv2, lo, hi)
    r, hr = choose(ex)
    hl: has_lebesgue_integral(N, Q(xi(s)), lambda y: V(y), r) = by(auto, L.has_expect_lebesgue, hr)
    e: lebesgue_integral(N, Q(xi(s)), lambda y: V(y)) == r = L.lebesgue_integral_eq(hl)
    st: adaptive_value(N, Q, xi, upd, phi, Suc(k), s) == lebesgue_integral(N, Q(xi(s)), lambda y: V(y)) = by(L.adaptive_value_def_2)
    q: r == adaptive_value(N, Q, xi, upd, phi, Suc(k), s) = linarith(st, e)
    for y in bs:
        rf: V(y) == V(y) = L.eq_refl
    return L.expect_same(hr, rf, q)


@theorem(theory='experiments')
def adaptive_bounds(Q: "'q ⇒ 'b set ⇒ real", N: Set[Set[b]], phi: "'s ⇒ real", s: "'s", n: nat, xi: "'s ⇒ 'q", upd: "'s ⇒ 'b ⇒ 's"):
    "The probability of accepting after n rounds lies between 0 and 1."
    ht = given(adaptive_test(N, Q, xi, upd, phi, n))
    show((0 <= adaptive_value(N, Q, xi, upd, phi, n, s)) & (adaptive_value(N, Q, xi, upd, phi, n, s) <= 1))
    t = L.adaptive_test_def(ht)
    pb: all((0 <= phi(z)) & (phi(z) <= 1) for z in spts) = by(auto, t)
    ps: all(prob_space(N, Q(xi(z))) for z in spts) = by(auto, t)
    rvs: all(implies(k < n, random_var(N, lambda y: adaptive_value(N, Q, xi, upd, phi, k, upd(z, y)))) for k in nat for z in spts) = by(auto, t)

    def H(k: nat):
        return implies(k <= n, all((0 <= adaptive_value(N, Q, xi, upd, phi, k, z)) & (adaptive_value(N, Q, xi, upd, phi, k, z) <= 1) for z in spts))

    for z in spts:
        z0: adaptive_value(N, Q, xi, upd, phi, 0, z) == phi(z) = by(L.adaptive_value_def_1)
        bp: (0 <= phi(z)) & (phi(z) <= 1) = pb
        a1: 0 <= adaptive_value(N, Q, xi, upd, phi, 0, z) = linarith(z0, L.conjD1(bp))
        a2: adaptive_value(N, Q, xi, upd, phi, 0, z) <= 1 = linarith(z0, L.conjD2(bp))
        b0: (0 <= adaptive_value(N, Q, xi, upd, phi, 0, z)) & (adaptive_value(N, Q, xi, upd, phi, 0, z) <= 1) = L.conjI(a1, a2)
    for k in nat:
        if implies(k <= n, all((0 <= adaptive_value(N, Q, xi, upd, phi, k, z)) & (adaptive_value(N, Q, xi, upd, phi, k, z) <= 1) for z in spts)):
            ih: implies(k <= n, all((0 <= adaptive_value(N, Q, xi, upd, phi, k, z)) & (adaptive_value(N, Q, xi, upd, phi, k, z) <= 1) for z in spts))
            if Suc(k) <= n:
                sk: Suc(k) <= n
                lt: k < n = by(arith, sk)
                le: k <= n = by(arith, sk)
                prev: all((0 <= adaptive_value(N, Q, xi, upd, phi, k, z)) & (adaptive_value(N, Q, xi, upd, phi, k, z) <= 1) for z in spts) = by(ih, le)
                for z in spts:
                    pz: prob_space(N, Q(xi(z))) = ps
                    rvz: random_var(N, lambda y: adaptive_value(N, Q, xi, upd, phi, k, upd(z, y))) = by(rvs, lt)
                    h = L.experiments_adaptive_round(pz, rvz, prev)
                    for y in bs:
                        both: (0 <= adaptive_value(N, Q, xi, upd, phi, k, upd(z, y))) & (adaptive_value(N, Q, xi, upd, phi, k, upd(z, y)) <= 1) = prev
                        c0: 0 <= adaptive_value(N, Q, xi, upd, phi, k, upd(z, y)) = L.conjD1(both)
                        c1: adaptive_value(N, Q, xi, upd, phi, k, upd(z, y)) <= real(1) = L.conjD2(both)
                    lo: 0 <= adaptive_value(N, Q, xi, upd, phi, Suc(k), z) = L.expect_nonneg(h, c0)
                    cst: has_expect(N, Q(xi(z)), lambda y: real(1), real(1)) = L.expect_const(pz)
                    hi: adaptive_value(N, Q, xi, upd, phi, Suc(k), z) <= 1 = L.expect_mono(h, cst, c1)
                    res: (0 <= adaptive_value(N, Q, xi, upd, phi, Suc(k), z)) & (adaptive_value(N, Q, xi, upd, phi, Suc(k), z) <= 1) = L.conjI(lo, hi)
            nx: implies(Suc(k) <= n, all((0 <= adaptive_value(N, Q, xi, upd, phi, Suc(k), z)) & (adaptive_value(N, Q, xi, upd, phi, Suc(k), z) <= 1) for z in spts)) = by(auto, res)
        step: implies(H(k), H(Suc(k))) = nx
    base: H(0) = by(auto, b0)
    nn: n <= n = linarith
    all_: all((0 <= adaptive_value(N, Q, xi, upd, phi, n, z)) & (adaptive_value(N, Q, xi, upd, phi, n, z) <= 1) for z in spts) = L.nat_induct(base, step, nn, n=n, P=lambda k: implies(k <= n, all((0 <= adaptive_value(N, Q, xi, upd, phi, k, z)) & (adaptive_value(N, Q, xi, upd, phi, k, z) <= 1) for z in spts)))
    return all_


@theorem(theory='experiments')
def experiments_adaptive_levels(Q: "'q ⇒ 'b set ⇒ real", N: Set[Set[b]], phi: "'s ⇒ real", n: nat, k: nat, xi: "'s ⇒ 'q", upd: "'s ⇒ 'b ⇒ 's"):
    "The values of fewer rounds than n also lie between 0 and 1."
    ht, le = given(adaptive_test(N, Q, xi, upd, phi, n), k <= n)
    show(all((0 <= adaptive_value(N, Q, xi, upd, phi, k, z)) & (adaptive_value(N, Q, xi, upd, phi, k, z) <= 1) for z in spts))
    t = L.adaptive_test_def(ht)
    pb: all((0 <= phi(z)) & (phi(z) <= 1) for z in spts) = by(auto, t)
    ps: all(prob_space(N, Q(xi(z))) for z in spts) = by(auto, t)
    rvs: all(implies(j < n, random_var(N, lambda y: adaptive_value(N, Q, xi, upd, phi, j, upd(z, y)))) for j in nat for z in spts) = by(auto, t)
    rvk: all(implies(j < k, random_var(N, lambda y: adaptive_value(N, Q, xi, upd, phi, j, upd(z, y)))) for j in nat for z in spts) = by(auto, rvs, le)
    tk: adaptive_test(N, Q, xi, upd, phi, k) = by(L.adaptive_test_def, L.conjI(pb, L.conjI(ps, rvk)))
    for z in spts:
        r = L.adaptive_bounds(tk, s=z)
        x: (0 <= adaptive_value(N, Q, xi, upd, phi, k, z)) & (adaptive_value(N, Q, xi, upd, phi, k, z) <= 1) = r
    return x


@theorem(theory='experiments')
def adaptive_gap(Q: "'q ⇒ 'b set ⇒ real", R: "'q ⇒ 'b set ⇒ real", N: Set[Set[b]], phi: "'s ⇒ real", e: real, s: "'s", n: nat, xi: "'s ⇒ 'q", upd: "'s ⇒ 'b ⇒ 's"):
    "Each adaptive round adds at most e to the difference between two experiments whose laws are within e."
    hq, hr, tv = given(adaptive_test(N, Q, xi, upd, phi, n), adaptive_test(N, R, xi, upd, phi, n),
        all(total_variation(N, Q(xi(z)), R(xi(z))) <= e for z in spts))
    show(abs(adaptive_value(N, Q, xi, upd, phi, n, s) - adaptive_value(N, R, xi, upd, phi, n, s)) <= real(n) * e)
    t = L.adaptive_test_def(hq)
    u = L.adaptive_test_def(hr)
    pq: all(prob_space(N, Q(xi(z))) for z in spts) = by(auto, t)
    pr: all(prob_space(N, R(xi(z))) for z in spts) = by(auto, u)
    rq: all(implies(k < n, random_var(N, lambda y: adaptive_value(N, Q, xi, upd, phi, k, upd(z, y)))) for k in nat for z in spts) = by(auto, t)
    rr: all(implies(k < n, random_var(N, lambda y: adaptive_value(N, R, xi, upd, phi, k, upd(z, y)))) for k in nat for z in spts) = by(auto, u)



    for z in spts:
        v0: adaptive_value(N, Q, xi, upd, phi, 0, z) == phi(z) = by(L.adaptive_value_def_1)
        w0: adaptive_value(N, R, xi, upd, phi, 0, z) == phi(z) = by(L.adaptive_value_def_1)
        d0: adaptive_value(N, Q, xi, upd, phi, 0, z) - adaptive_value(N, R, xi, upd, phi, 0, z) == 0 = linarith(v0, w0)
        p0: psum(lambda i: e, 0) == 0 = L.psum_def_1
        l0: -psum(lambda i: e, 0) <= adaptive_value(N, Q, xi, upd, phi, 0, z) - adaptive_value(N, R, xi, upd, phi, 0, z) = linarith(d0, p0)
        h0: adaptive_value(N, Q, xi, upd, phi, 0, z) - adaptive_value(N, R, xi, upd, phi, 0, z) <= psum(lambda i: e, 0) = linarith(d0, p0)
        b0: abs(adaptive_value(N, Q, xi, upd, phi, 0, z) - adaptive_value(N, R, xi, upd, phi, 0, z)) <= psum(lambda i: e, 0) = by(L.real_abs_bounds, L.conjI(l0, h0))

    def H(k: nat):
        return implies(k <= n, all(abs(adaptive_value(N, Q, xi, upd, phi, k, z) - adaptive_value(N, R, xi, upd, phi, k, z)) <= psum(lambda i: e, k) for z in spts))

    base: H(0) = by(auto, b0)
    for k in nat:
        if implies(k <= n, all(abs(adaptive_value(N, Q, xi, upd, phi, k, z) - adaptive_value(N, R, xi, upd, phi, k, z)) <= psum(lambda i: e, k) for z in spts)):
            ih: implies(k <= n, all(abs(adaptive_value(N, Q, xi, upd, phi, k, z) - adaptive_value(N, R, xi, upd, phi, k, z)) <= psum(lambda i: e, k) for z in spts))
            if Suc(k) <= n:
                sk: Suc(k) <= n
                lt: k < n = by(arith, sk)
                le: k <= n = by(arith, sk)
                prev: all(abs(adaptive_value(N, Q, xi, upd, phi, k, z)- adaptive_value(N, R, xi, upd, phi, k, z)) <= psum(lambda i: e, k) for z in spts) = by(ih, le)
                bq: all((0 <= adaptive_value(N, Q, xi, upd, phi, k, z)) & (adaptive_value(N, Q, xi, upd, phi, k, z) <= 1) for z in spts) = L.experiments_adaptive_levels(hq, le)
                br: all((0 <= adaptive_value(N, R, xi, upd, phi, k, z)) & (adaptive_value(N, R, xi, upd, phi, k, z) <= 1) for z in spts) = L.experiments_adaptive_levels(hr, le)
                for z in spts:
                    pz: prob_space(N, Q(xi(z))) = pq
                    qz: prob_space(N, R(xi(z))) = pr
                    rv1: random_var(N, lambda y: adaptive_value(N, Q, xi, upd, phi, k, upd(z, y))) = by(rq, lt)
                    rv2: random_var(N, lambda y: adaptive_value(N, R, xi, upd, phi, k, upd(z, y))) = by(rr, lt)
                    hV = L.experiments_adaptive_round(pz, rv1, bq)
                    hW = L.experiments_adaptive_round(qz, rv2, br)
                    for y in bs:
                        both: (0 <= adaptive_value(N, R, xi, upd, phi, k, upd(z, y))) & (adaptive_value(N, R, xi, upd, phi, k, upd(z, y)) <= 1) = br
                        lo: -1 <= adaptive_value(N, R, xi, upd, phi, k, upd(z, y)) = linarith(L.conjD1(both))
                        hi: adaptive_value(N, R, xi, upd, phi, k, upd(z, y)) <= 1 = L.conjD2(both)
                        rf: (0 <= adaptive_value(N, R, xi, upd, phi, k, upd(z, y))) & (adaptive_value(N, R, xi, upd, phi, k, upd(z, y)) <= 1) = both
                        d: abs(adaptive_value(N, Q, xi, upd, phi, k, upd(z, y)) - adaptive_value(N, R, xi, upd, phi, k, upd(z, y))) <= psum(lambda i: e, k) = prev
                        bb = L.real_abs_bounds(d)
                        dlo: -psum(lambda i: e, k) <= adaptive_value(N, Q, xi, upd, phi, k, upd(z, y)) - adaptive_value(N, R, xi, upd, phi, k, upd(z, y)) = L.conjD1(bb)
                        dhi: adaptive_value(N, Q, xi, upd, phi, k, upd(z, y)) - adaptive_value(N, R, xi, upd, phi, k, upd(z, y)) <= psum(lambda i: e, k) = L.conjD2(bb)
                    hm = L.experiments_bounded_expect(pz, rv2, rf)
                    m = lebesgue_integral(N, Q(xi(z)), lambda y: adaptive_value(N, R, xi, upd, phi, k, upd(z, y)))
                    hd = L.expect_sub(hV, hm)
                    cl: has_expect(N, Q(xi(z)), lambda y: -psum(lambda i: e, k), -psum(lambda i: e, k)) = L.expect_const(pz)
                    ch: has_expect(N, Q(xi(z)), lambda y: psum(lambda i: e, k), psum(lambda i: e, k)) = L.expect_const(pz)
                    m1: -psum(lambda i: e, k) <= adaptive_value(N, Q, xi, upd, phi, Suc(k), z) - m = L.expect_mono(cl, hd, dlo)
                    m2: adaptive_value(N, Q, xi, upd, phi, Suc(k), z) - m <= psum(lambda i: e, k) = L.expect_mono(hd, ch, dhi)
                    tst: is_test(N, lambda y: adaptive_value(N, R, xi, upd, phi, k, upd(z, y))) = by(L.is_test_def, L.conjI(rv2, rf))
                    g = L.tv_test(tst, hm, hW)
                    gv: total_variation(N, Q(xi(z)), R(xi(z))) <= e = tv
                    gb = L.real_abs_bounds(g)
                    pr2: psum(lambda i: e, Suc(k)) == psum(lambda i: e, k) + e = L.psum_def_2
                    l1: -psum(lambda i: e, Suc(k)) <= adaptive_value(N, Q, xi, upd, phi, Suc(k), z) - adaptive_value(N, R, xi, upd, phi, Suc(k), z) = linarith(m1, L.conjD1(gb), gv, pr2)
                    l2: adaptive_value(N, Q, xi, upd, phi, Suc(k), z) - adaptive_value(N, R, xi, upd, phi, Suc(k), z) <= psum(lambda i: e, Suc(k)) = linarith(m2, L.conjD2(gb), gv, pr2)
                    res: abs(adaptive_value(N, Q, xi, upd, phi, Suc(k), z) - adaptive_value(N, R, xi, upd, phi, Suc(k), z)) <= psum(lambda i: e, Suc(k)) = by(L.real_abs_bounds, L.conjI(l1, l2))
            nx: implies(Suc(k) <= n, all(abs(adaptive_value(N, Q, xi, upd, phi, Suc(k), z) - adaptive_value(N, R, xi, upd, phi, Suc(k), z)) <= psum(lambda i: e, Suc(k)) for z in spts)) = by(auto, res)
        step: implies(H(k), H(Suc(k))) = nx
    nn: n <= n = linarith
    all_: all(abs(adaptive_value(N, Q, xi, upd, phi, n, z) - adaptive_value(N, R, xi, upd, phi, n, z)) <= psum(lambda i: e, n) for z in spts) = L.nat_induct(base, step, nn, n=n, P=lambda k: implies(k <= n, all(abs(adaptive_value(N, Q, xi, upd, phi, k, z) - adaptive_value(N, R, xi, upd, phi, k, z)) <= psum(lambda i: e, k) for z in spts)))
    pc: psum(lambda i: e, n) == real(n) * e = L.experiments_psum_const
    fin: abs(adaptive_value(N, Q, xi, upd, phi, n, s) - adaptive_value(N, R, xi, upd, phi, n, s)) <= psum(lambda i: e, n) = all_
    return by(pc, fin)


@theorem(theory='experiments')
def adaptive_rounds(Q: "'q ⇒ 'b set ⇒ real", R: "'q ⇒ 'b set ⇒ real", N: Set[Set[b]], phi: "'s ⇒ real", e: real, c: real, s: "'s", n: nat, xi: "'s ⇒ 'q", upd: "'s ⇒ 'b ⇒ 's"):
    "Telling two experiments apart with error at most c needs about (1 - 2c) / e rounds, however the questions are chosen."
    hq, hr, tv, h1, h2 = given(adaptive_test(N, Q, xi, upd, phi, n), adaptive_test(N, R, xi, upd, phi, n),
        all(total_variation(N, Q(xi(z)), R(xi(z))) <= e for z in spts),
        1 - c <= adaptive_value(N, Q, xi, upd, phi, n, s), adaptive_value(N, R, xi, upd, phi, n, s) <= c)
    show(1 - 2 * c <= real(n) * e)
    g = L.adaptive_gap(hq, hr, tv, s=s)
    b = L.real_abs_bounds(g)
    return linarith(L.conjD2(b), h1, h2)


@theorem(theory='experiments')
def adaptive_one(Q: "'q ⇒ 'b set ⇒ real", N: Set[Set[b]], phi: "'s ⇒ real", s: "'s", xi: "'s ⇒ 'q", upd: "'s ⇒ 'b ⇒ 's"):
    "A single round accepts with the expected value of phi after the observation."
    hp, rv, bd = given(prob_space(N, Q(xi(s))), random_var(N, lambda y: phi(upd(s, y))), all((0 <= phi(z)) & (phi(z) <= 1) for z in spts))
    show(has_expect(N, Q(xi(s)), lambda y: phi(upd(s, y)), adaptive_value(N, Q, xi, upd, phi, 1, s)))
    for y in bs:
        z0: adaptive_value(N, Q, xi, upd, phi, 0, upd(s, y)) == phi(upd(s, y)) = by(L.adaptive_value_def_1)
    for z in spts:
        z1: adaptive_value(N, Q, xi, upd, phi, 0, z) == phi(z) = by(L.adaptive_value_def_1)
        bp: (0 <= phi(z)) & (phi(z) <= 1) = bd
        a1: 0 <= adaptive_value(N, Q, xi, upd, phi, 0, z) = linarith(z1, L.conjD1(bp))
        a2: adaptive_value(N, Q, xi, upd, phi, 0, z) <= 1 = linarith(z1, L.conjD2(bp))
        b0: (0 <= adaptive_value(N, Q, xi, upd, phi, 0, z)) & (adaptive_value(N, Q, xi, upd, phi, 0, z) <= 1) = L.conjI(a1, a2)
    for y in bs:
        q0: phi(upd(s, y)) == adaptive_value(N, Q, xi, upd, phi, 0, upd(s, y)) = by(z0)
    rv0: random_var(N, lambda y: adaptive_value(N, Q, xi, upd, phi, 0, upd(s, y))) = L.rv_same(rv, q0)
    h = L.experiments_adaptive_round(hp, rv0, b0)
    one: Suc(0) == 1 = by(arith)
    h1: has_expect(N, Q(xi(s)), lambda y: adaptive_value(N, Q, xi, upd, phi, 0, upd(s, y)), adaptive_value(N, Q, xi, upd, phi, 1, s)) = by(h, one)
    return L.expect_same(h1, z0, L.eq_refl(x=adaptive_value(N, Q, xi, upd, phi, 1, s)))


# ---------------------------------------------------------------- examples

@theorem(theory='experiments')
def experiments_trivial_sigma(G: Set[Set[a]]):
    "The empty set and the whole space form a sigma algebra."
    q = given(all((A in G) == ((A == Set[a]()) | (A == Set[a].univ)) for A in sets))
    show(sigma_algebra(G))
    e1: (Set[a].univ in G) == ((Set[a].univ == Set[a]()) | (Set[a].univ == Set[a].univ)) = q
    u: Set[a].univ in G = by(auto, e1)
    for A in sets:
        if A in G:
            ag: A in G
            eq: (A in G) == ((A == Set[a]()) | (A == Set[a].univ)) = q
            or_: (A == Set[a]()) | (A == Set[a].univ) = by(eq, ag)
            D = diff(Set[a].univ, A)
            ed: (D in G) == ((D == Set[a]()) | (D == Set[a].univ)) = q
            if A == Set[a]():
                z: A == Set[a]()
                for w in a:
                    m1: (w in diff(Set[a].univ, A)) == ((w in Set[a].univ) and ~(w in A)) = L.member_diff
                    m2: w in Set[a].univ = L.member_univ
                    m3: ~(w in Set[a]()) = L.member_empty
                    k: (w in diff(Set[a].univ, A)) == (w in Set[a].univ) = by(auto, m1, m2, m3, z)
                s1: diff(Set[a].univ, A) == Set[a].univ = L.set_equal_iff(k)
                x1: diff(Set[a].univ, A) in G = by(auto, ed, s1)
            else:
                nz: ~(A == Set[a]())
                w1: A == Set[a].univ = by(taut, or_, nz)
                for w in a:
                    n1: (w in diff(Set[a].univ, A)) == ((w in Set[a].univ) and ~(w in A)) = L.member_diff
                    n2: w in Set[a].univ = L.member_univ
                    n3: ~(w in Set[a]()) = L.member_empty
                    k2: (w in diff(Set[a].univ, A)) == (w in Set[a]()) = by(auto, n1, n2, n3, w1)
                s2: diff(Set[a].univ, A) == Set[a]() = L.set_equal_iff(k2)
                x2: diff(Set[a].univ, A) in G = by(auto, ed, s2)
            x: diff(Set[a].univ, A) in G = by(auto, x1, x2)
        n: implies(A in G, diff(Set[a].univ, A) in G) = x
    for S in setseqs:
        if all(S(n) in G for n in nat):
            an: all(S(n) in G for n in nat)
            U = {w for w in a if any(w in S(n) for n in nat)}
            eu: (U in G) == ((U == Set[a]()) | (U == Set[a].univ)) = q
            for n in nat:
                sg_: S(n) in G = an
                en: (S(n) in G) == ((S(n) == Set[a]()) | (S(n) == Set[a].univ)) = q
                or2: (S(n) == Set[a]()) | (S(n) == Set[a].univ) = by(en, sg_)
            if any(S(n) == Set[a].univ for n in nat):
                ex: any(S(n) == Set[a].univ for n in nat)
                k, hk = choose(ex)
                for w in a:
                    c1: (w in U) == any(w in S(n) for n in nat) = L.member_collect
                    wu: w in Set[a].univ = L.member_univ
                    wk: w in S(k) = by(auto, hk, wu)
                    got: any(w in S(n) for n in nat) = by(wk, witness=k)
                    i: (w in U) == (w in Set[a].univ) = by(auto, c1, got, wu)
                su: U == Set[a].univ = L.set_equal_iff(i)
                y1: U in G = by(auto, eu, su)
            else:
                none: ~any(S(n) == Set[a].univ for n in nat)
                for n in nat:
                    if S(n) == Set[a].univ:
                        su_: S(n) == Set[a].univ
                        ex2: any(S(n) == Set[a].univ for n in nat) = by(su_, witness=n)
                        ff: False = by(taut, ex2, none)
                    nu: ~(S(n) == Set[a].univ) = by(auto, ff)
                    o_: (S(n) == Set[a]()) | (S(n) == Set[a].univ) = or2
                    se_: S(n) == Set[a]() = by(taut, o_, nu)
                for w in a:
                    c1: (w in U) == any(w in S(n) for n in nat) = L.member_collect
                    ne: ~(w in Set[a]()) = L.member_empty
                    if any(w in S(n) for n in nat):
                        ex3: any(w in S(n) for n in nat)
                        k, hk = choose(ex3)
                        sk: S(k) == Set[a]() = se_
                        we: w in Set[a]() = by(sk, hk)
                        ff2: False = by(taut, we, ne)
                    no: ~any(w in S(n) for n in nat) = by(auto, ff2)
                    i: (w in U) == (w in Set[a]()) = by(auto, c1, no, ne)
                s0_: U == Set[a]() = L.set_equal_iff(i)
                y2: U in G = by(auto, eu, s0_)
            y: U in G = by(auto, y1, y2)
        cu: implies(all(S(n) in G for n in nat), {w for w in a if any(w in S(n) for n in nat)} in G) = y
    return by(L.sigma_algebra_def, u, n, cu)


@theorem(theory='experiments')
def experiments_example_point_masses(x: a, y: a, P: "'a set ⇒ real", Q: "'a set ⇒ real", G: Set[Set[a]]):
    "Two point masses are told apart completely by all events, and not at all by the empty set and the whole space."
    ne, p, q, tr = given(~(x == y), all(P(A) == (real(1) if x in A else real(0)) for A in sets),
        all(Q(A) == (real(1) if y in A else real(0)) for A in sets),
        all((A in G) == ((A == Set[a]()) | (A == Set[a].univ)) for A in sets))
    show((total_variation(Set[Set[a]].univ, P, Q) == 1) & (total_variation(G, P, Q) == 0))
    for A in sets:
        d1: diff(Set[a].univ, A) in Set[Set[a]].univ = L.member_univ
        d2: implies(A in Set[Set[a]].univ, diff(Set[a].univ, A) in Set[Set[a]].univ) = by(auto, d1)
    for S in setseqs:
        uu: {w for w in a if any(w in S(n) for n in nat)} in Set[Set[a]].univ = L.member_univ
        cu: implies(all(S(n) in Set[Set[a]].univ for n in nat), {w for w in a if any(w in S(n) for n in nat)} in Set[Set[a]].univ) = by(auto, uu)
    u0: Set[a].univ in Set[Set[a]].univ = L.member_univ
    sa: sigma_algebra(Set[Set[a]].univ) = by(L.sigma_algebra_def, u0, d2, cu)
    pa = L.experiments_point_mass(sa, p)
    qa = L.experiments_point_mass(sa, q)
    X = {z for z in a if z == x}
    xa: X in Set[Set[a]].univ = L.member_univ
    mx: (x in X) == (x == x) = L.member_collect
    my: (y in X) == (y == x) = L.member_collect
    xin: x in X = by(auto, mx)
    yout: ~(y in X) = by(auto, my, ne)
    px: P(X) == (real(1) if x in X else real(0)) = p
    qx: Q(X) == (real(1) if y in X else real(0)) = q
    v1: (real(1) if x in X else real(0)) == real(1) = L.if_P1(xin)
    v2: (real(1) if y in X else real(0)) == real(0) = L.if_not_P1(yout)
    d: P(X) - Q(X) == 1 = linarith(px, qx, v1, v2)
    n0: 0 <= P(X) - Q(X) = linarith(d)
    ab: abs(P(X) - Q(X)) == P(X) - Q(X) = L.real_abs_pos_eq(n0)
    up = L.tv_upper(pa, qa, xa)
    bb = L.tv_bounds(pa, qa)
    big: total_variation(Set[Set[a]].univ, P, Q) == 1 = linarith(up, ab, d, L.conjD2(bb))
    sg = L.experiments_trivial_sigma(tr)
    pg = L.experiments_point_mass(sg, p)
    qg = L.experiments_point_mass(sg, q)
    for A in sets:
        if A in G:
            ag: A in G
            eqa: (A in G) == ((A == Set[a]()) | (A == Set[a].univ)) = tr
            or_: (A == Set[a]()) | (A == Set[a].univ) = by(eqa, ag)
            pa_: P(A) == (real(1) if x in A else real(0)) = p
            qa_: Q(A) == (real(1) if y in A else real(0)) = q
            if A == Set[a]():
                z: A == Set[a]()
                nx: ~(x in Set[a]()) = L.member_empty
                ny: ~(y in Set[a]()) = L.member_empty
                xo: ~(x in A) = by(auto, z, nx)
                yo: ~(y in A) = by(auto, z, ny)
                a1: (real(1) if x in A else real(0)) == real(0) = L.if_not_P1(xo)
                a2: (real(1) if y in A else real(0)) == real(0) = L.if_not_P1(yo)
                s1: P(A) - Q(A) == 0 = linarith(pa_, qa_, a1, a2)
            else:
                nz: ~(A == Set[a]())
                w1: A == Set[a].univ = by(taut, or_, nz)
                ux: x in Set[a].univ = L.member_univ
                uy: y in Set[a].univ = L.member_univ
                xi_: x in A = by(auto, w1, ux)
                yi: y in A = by(auto, w1, uy)
                b1: (real(1) if x in A else real(0)) == real(1) = L.if_P1(xi_)
                b2: (real(1) if y in A else real(0)) == real(1) = L.if_P1(yi)
                s2: P(A) - Q(A) == 0 = linarith(pa_, qa_, b1, b2)
            s: P(A) - Q(A) == 0 = by(auto, s1, s2)
            l: -0 <= P(A) - Q(A) = linarith(s)
            h: P(A) - Q(A) <= 0 = linarith(s)
            r: abs(P(A) - Q(A)) <= 0 = by(L.real_abs_bounds, L.conjI(l, h))
        bd: implies(A in G, abs(P(A) - Q(A)) <= 0) = r
    le: total_variation(G, P, Q) <= 0 = L.tv_least(pg, qg, bd)
    ge = L.tv_bounds(pg, qg)
    small: total_variation(G, P, Q) == 0 = linarith(le, L.conjD1(ge))
    return L.conjI(big, small)


@theorem(theory='experiments')
def experiments_example_ignoring_channel(M: Set[Set[a]], P: "'a set ⇒ real", Q: "'a set ⇒ real", N: Set[Set[b]], R: "'b set ⇒ real"):
    "After a channel that ignores its input, no two laws can be told apart."
    hp, hq, hr = given(prob_space(M, P), prob_space(M, Q), prob_space(N, R))
    show(total_variation(N, channel_law(M, P, lambda x: R), channel_law(M, Q, lambda x: R)) == 0)
    sm = L.prob_space_sigma(hp)
    sn = L.prob_space_sigma(hr)
    for x in a:
        pk: prob_space(N, R) = hr
    for B in tsets:
        rvb: random_var(M, lambda x: R(B)) = L.rv_const(sm)
        r: implies(B in N, random_var(M, lambda x: R(B))) = by(auto, rvb)
    hc: is_channel(M, N, lambda x: R) = by(L.is_channel_def, sm, sn, pk, r)
    ip = L.channel_law_prob(hp, hc)
    iq = L.channel_law_prob(hq, hc)
    for B in tsets:
        if B in N:
            bn: B in N
            vp = L.channel_value(hp, hc, bn)
            vq = L.channel_value(hq, hc, bn)
            cp: has_expect(M, P, lambda x: R(B), R(B)) = L.expect_const(hp)
            cq: has_expect(M, Q, lambda x: R(B), R(B)) = L.expect_const(hq)
            e1: channel_law(M, P, lambda x: R, B) == R(B) = L.expect_unique(vp, cp)
            e2: channel_law(M, Q, lambda x: R, B) == R(B) = L.expect_unique(vq, cq)
            e: channel_law(M, P, lambda x: R, B) == channel_law(M, Q, lambda x: R, B) = by(e1, e2)
        same: implies(B in N, channel_law(M, P, lambda x: R, B) == channel_law(M, Q, lambda x: R, B)) = e
    z = L.tv_zero(ip, iq)
    return by(z, same)


@theorem(theory='experiments')
def experiments_example_zero_loss(M: Set[Set[a]], T: "'t set", Pt: "'t ⇒ 'a set ⇒ real", loss: "'t ⇒ 'd ⇒ real", t: "'t", d: "'a ⇒ 'd", c: real):
    "With one parameter and a rule without loss, the minimax bound is zero."
    one, hp, pos, zero, c0 = given(all((u in T) == (u == t) for u in tpts), prob_space(M, Pt(t)), all(0 <= loss(t, z) for z in dpts),
        all(loss(t, d(x)) == 0 for x in a), 0 < c)
    show(minimax_at_least(T, M, Pt, loss, 0) & ~minimax_at_least(T, M, Pt, loss, c))
    et: (t in T) == (t == t) = one
    tt: t in T = by(auto, et)
    for e in rules:
        for b_ in real:
            if risk_bound(T, M, Pt, loss, e, b_):
                rb: risk_bound(T, M, Pt, loss, e, b_)
                al: all(implies(v in T, any(has_expect(M, Pt(v), lambda x: loss(v, e(x)), r) and r <= b_ for r in real)) for v in tpts) = L.risk_bound_def(rb)
                ex: any(has_expect(M, Pt(t), lambda x: loss(t, e(x)), r) and r <= b_ for r in real) = by(al, tt)
                r, hr = choose(ex)
                h1: has_expect(M, Pt(t), lambda x: loss(t, e(x)), r) = L.conjD1(hr)
                h2: r <= b_ = L.conjD2(hr)
                for x in a:
                    p0: 0 <= loss(t, e(x)) = pos
                n0: 0 <= r = L.expect_nonneg(h1, p0)
                fin: 0 <= b_ = linarith(n0, h2)
            g: implies(risk_bound(T, M, Pt, loss, e, b_), 0 <= b_) = fin
    low: minimax_at_least(T, M, Pt, loss, 0) = by(L.minimax_at_least_def, g)
    cst: has_expect(M, Pt(t), lambda x: real(0), real(0)) = L.expect_const(hp)
    for x in a:
        z1: loss(t, d(x)) == 0 = zero
        z2: real(0) == loss(t, d(x)) = by(z1)
    z3: real(0) == 0 = L.eq_refl
    h0: has_expect(M, Pt(t), lambda x: loss(t, d(x)), 0) = L.expect_same(cst, z2, z3)
    z4: real(0) <= 0 = linarith
    for v in tpts:
        if v in T:
            vt: v in T
            ev: (v in T) == (v == t) = one
            vv: v == t = by(ev, vt)
            h0v: has_expect(M, Pt(v), lambda x: loss(v, d(x)), 0) = by(vv, h0)
            k0: has_expect(M, Pt(v), lambda x: loss(v, d(x)), 0) and 0 <= real(0) = L.conjI(h0v, z4)
            k1: any(has_expect(M, Pt(v), lambda x: loss(v, d(x)), r) and r <= real(0) for r in real) = by(k0, witness=0)
        kk: implies(v in T, any(has_expect(M, Pt(v), lambda x: loss(v, d(x)), r) and r <= real(0) for r in real)) = k1
    rb0: risk_bound(T, M, Pt, loss, d, 0) = by(L.risk_bound_def, kk)
    if minimax_at_least(T, M, Pt, loss, c):
        mc: minimax_at_least(T, M, Pt, loss, c)
        al2: all(implies(risk_bound(T, M, Pt, loss, e, b_), c <= b_) for e in rules for b_ in real) = L.minimax_at_least_def(mc)
        cl: c <= 0 = by(al2, rb0)
        ff: False = linarith(cl, c0)
    high: ~minimax_at_least(T, M, Pt, loss, c) = by(auto, ff)
    return L.conjI(low, high)


@theorem(theory='experiments')
def experiments_example_not_measurable(G: Set[Set[a]], A: Set[a], T: "'t set", Pt: "'t ⇒ 'a set ⇒ real", loss: "'t ⇒ real ⇒ real", t: "'t", b: real):
    "A rule that cannot be decided from the events at hand has no risk bound, although its loss is at most 1."
    tr, ne, nu, lq, tt = given(all((B in G) == ((B == Set[a]()) | (B == Set[a].univ)) for B in sets), ~(A == Set[a]()), ~(A == Set[a].univ),
        all(loss(t, r) == r for r in real), t in T)
    show(~risk_bound(T, G, Pt, loss, lambda x: real(1) if x in A else real(0), b))
    if risk_bound(T, G, Pt, loss, lambda x: real(1) if x in A else real(0), b):
        rb: risk_bound(T, G, Pt, loss, lambda x: real(1) if x in A else real(0), b)
        al: all(implies(v in T, any(has_expect(G, Pt(v), lambda x: loss(v, real(1) if x in A else real(0)), r) and r <= b for r in real)) for v in tpts) = L.risk_bound_def(rb)
        ex: any(has_expect(G, Pt(t), lambda x: loss(t, real(1) if x in A else real(0)), r) and r <= b for r in real) = by(al, tt)
        r, hr = choose(ex)
        h1: has_expect(G, Pt(t), lambda x: loss(t, real(1) if x in A else real(0)), r) = L.conjD1(hr)
        rv: random_var(G, lambda x: loss(t, real(1) if x in A else real(0))) = L.expect_rv(h1)
        for x in a:
            q: loss(t, real(1) if x in A else real(0)) == (real(1) if x in A else real(0)) = lq
        rv2: random_var(G, lambda x: real(1) if x in A else real(0)) = L.rv_same(rv, q)
        le: {w for w in a if (real(1) if w in A else real(0)) <= 0} in G = L.rv_le(rv2)
        L0 = {w for w in a if (real(1) if w in A else real(0)) <= 0}
        e0: (L0 in G) == ((L0 == Set[a]()) | (L0 == Set[a].univ)) = tr
        or_: (L0 == Set[a]()) | (L0 == Set[a].univ) = by(e0, le)
        for w in a:
            m1: (w in L0) == ((real(1) if w in A else real(0)) <= 0) = L.member_collect
            if w in A:
                y: w in A
                v1: (real(1) if w in A else real(0)) == real(1) = L.if_P1(y)
                if w in L0:
                    wl: w in L0
                    c1: (real(1) if w in A else real(0)) <= 0 = by(m1, wl)
                    f1: False = linarith(c1, v1)
                k1: (w in L0) == ~(w in A) = by(auto, f1, y)
            else:
                y: ~(w in A)
                v0: (real(1) if w in A else real(0)) == real(0) = L.if_not_P1(y)
                c0: (real(1) if w in A else real(0)) <= 0 = linarith(v0)
                wl2: w in L0 = by(m1, c0)
                k2: (w in L0) == ~(w in A) = by(auto, wl2, y)
            cm: (w in L0) == ~(w in A) = by(auto, k1, k2)
        if L0 == Set[a]():
            z: L0 == Set[a]()
            for w in a:
                em: ~(w in Set[a]()) = L.member_empty
                uu: w in Set[a].univ = L.member_univ
                c_: (w in L0) == ~(w in A) = cm
                m_: (w in L0) == (w in Set[a]()) = by(z)
                i: (w in A) == (w in Set[a].univ) = by(auto, c_, m_, em, uu)
            au: A == Set[a].univ = L.set_equal_iff(i)
            f2: False = by(taut, au, nu)
        else:
            nz: ~(L0 == Set[a]())
            w1: L0 == Set[a].univ = by(taut, or_, nz)
            for w in a:
                em: ~(w in Set[a]()) = L.member_empty
                uu: w in Set[a].univ = L.member_univ
                c_: (w in L0) == ~(w in A) = cm
                m_: (w in L0) == (w in Set[a].univ) = by(w1)
                i2: (w in A) == (w in Set[a]()) = by(auto, c_, m_, uu, em)
            ae: A == Set[a]() = L.set_equal_iff(i2)
            f3: False = by(taut, ae, ne)
        f: False = by(auto, f2, f3)
    return by(auto, f)


NEW = [
    ('adaptive_test',
     {'name': 'tv_upper', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "('a set ⇒ real)", 'Q': "('a set ⇒ real)", 'A': "'a set"}, 'prop': 'prob_space M P ⟶ prob_space M Q ⟶ A ∈ M ⟶ abs (P A - Q A) ≤ total_variation M P Q'}),
    ('tv_upper',
     {'name': 'tv_least', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "('a set ⇒ real)", 'Q': "('a set ⇒ real)", 'A': "'a set", 'e': 'real'}, 'prop': 'prob_space M P ⟶ prob_space M Q ⟶ (∀A. A ∈ M ⟶ abs (P A - Q A) ≤ e) ⟶ total_variation M P Q ≤ e'}),
    ('tv_least',
     {'name': 'tv_bounds', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "('a set ⇒ real)", 'Q': "('a set ⇒ real)"}, 'prop': 'prob_space M P ⟶ prob_space M Q ⟶ 0 ≤ total_variation M P Q ∧ total_variation M P Q ≤ 1'}),
    ('tv_bounds',
     {'name': 'tv_sym', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "('a set ⇒ real)", 'Q': "('a set ⇒ real)"}, 'prop': 'prob_space M P ⟶ prob_space M Q ⟶ total_variation M P Q = total_variation M Q P'}),
    ('tv_sym',
     {'name': 'tv_triangle', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "('a set ⇒ real)", 'Q': "('a set ⇒ real)", 'R': "('a set ⇒ real)"}, 'prop': 'prob_space M P ⟶ prob_space M Q ⟶ prob_space M R ⟶ total_variation M P R ≤ total_variation M P Q + total_variation M Q R'}),
    ('tv_triangle',
     {'name': 'tv_zero', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "('a set ⇒ real)", 'Q': "('a set ⇒ real)", 'A': "'a set"}, 'prop': 'prob_space M P ⟶ prob_space M Q ⟶ total_variation M P Q = 0 ⟷ (∀A. A ∈ M ⟶ P A = Q A)'}),
    ('tv_zero',
     {'name': 'tv_sub', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "('a set ⇒ real)", 'Q': "('a set ⇒ real)", 'A': "'a set", 'F': "'a set set"}, 'prop': 'prob_space M P ⟶ prob_space M Q ⟶ sigma_algebra F ⟶ (∀A. A ∈ F ⟶ A ∈ M) ⟶ total_variation F P Q ≤ total_variation M P Q'}),
    ('tv_sub',
     {'name': 'experiments_psum_const', 'ty': 'thm', 'vars': {'c': 'real', 'n': 'nat'}, 'prop': 'psum (λi. c) n = of_nat n * c'}),
    ('experiments_psum_const',
     {'name': 'tv_test', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "('a set ⇒ real)", 'Q': "('a set ⇒ real)", 'phi': "'a ⇒ real", 'p': 'real', 'q': 'real'}, 'prop': 'is_test M phi ⟶ has_expect M P phi p ⟶ has_expect M Q phi q ⟶ abs (p - q) ≤ total_variation M P Q'}),
    ('tv_test',
     {'name': 'experiments_sigma_preimage', 'ty': 'thm', 'vars': {'M': "'a set set", 'C': "'b set set", 'f': "'a ⇒ 'b"}, 'prop': 'sigma_algebra M ⟶ (∀B. B ∈ C ⟷ {w. f w ∈ B} ∈ M) ⟶ sigma_algebra C'}),
    ('experiments_sigma_preimage',
     {'name': 'measurable_map_borel', 'ty': 'thm', 'vars': {'M': "'a set set", 'phi': "'a ⇒ real"}, 'prop': 'sigma_algebra M ⟶ measurable_map M borel_reals phi ⟷ random_var M phi'}),
    ('measurable_map_borel',
     {'name': 'prob_space_image', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "('a set ⇒ real)", 'N': "'b set set", 'f': "'a ⇒ 'b"}, 'prop': 'prob_space M P ⟶ measurable_map M N f ⟶ prob_space N (image_measure f P)'}),
    ('prob_space_image',
     {'name': 'tv_coupling', 'ty': 'thm', 'vars': {'M': "'a set set", 'E': "'w set", 'W': "'w set set", 'U': "'w set ⇒ real", 'X': "'w ⇒ 'a", 'Y': "'w ⇒ 'a"}, 'prop': 'prob_space W U ⟶ measurable_map W M X ⟶ measurable_map W M Y ⟶ E ∈ W ⟶ (∀w. ¬(w ∈ E) ⟶ X w = Y w) ⟶ total_variation M (image_measure X U) (image_measure Y U) ≤ U E'}),
    ('tv_coupling',
     {'name': 'tv_image', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "('a set ⇒ real)", 'Q': "('a set ⇒ real)", 'N': "'b set set", 'f': "'a ⇒ 'b"}, 'prop': 'prob_space M P ⟶ prob_space M Q ⟶ measurable_map M N f ⟶ total_variation N (image_measure f P) (image_measure f Q) ≤ total_variation M P Q'}),
    ('tv_image',
     {'name': 'channel_value', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "('a set ⇒ real)", 'N': "'b set set", 'K': "'a ⇒ 'b set ⇒ real", 'B': "'b set"}, 'prop': 'prob_space M P ⟶ is_channel M N K ⟶ B ∈ N ⟶ has_expect M P (λx. K x B) (channel_law M P K B)'}),
    ('channel_value',
     {'name': 'channel_law_prob', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "('a set ⇒ real)", 'N': "'b set set", 'K': "'a ⇒ 'b set ⇒ real"}, 'prop': 'prob_space M P ⟶ is_channel M N K ⟶ prob_space N (channel_law M P K)'}),
    ('channel_law_prob',
     {'name': 'experiments_point_mass', 'ty': 'thm', 'vars': {'N': "'b set set", 'y': "'b", 'Q': "'b set ⇒ real"}, 'prop': 'sigma_algebra N ⟶ (∀B. Q B = (if y ∈ B then 1 else 0)) ⟶ prob_space N Q'}),
    ('experiments_point_mass',
     {'name': 'is_channel_map', 'ty': 'thm', 'vars': {'M': "'a set set", 'N': "'b set set", 'f': "'a ⇒ 'b"}, 'prop': 'measurable_map M N f ⟶ is_channel M N (map_channel f)'}),
    ('is_channel_map',
     {'name': 'channel_law_map', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "('a set ⇒ real)", 'N': "'b set set", 'B': "'b set", 'f': "'a ⇒ 'b"}, 'prop': 'prob_space M P ⟶ measurable_map M N f ⟶ B ∈ N ⟶ channel_law M P (map_channel f) B = image_measure f P B'}),
    ('channel_law_map',
     {'name': 'is_channel_noise', 'ty': 'thm', 'vars': {'M': "'a set set", 'N': "'b set set", 'B': "'b set", 'D': "'c set set", 'm': "'c set ⇒ real", 'g': "'a ⇒ 'c ⇒ 'b"}, 'prop': 'sigma_algebra M ⟶ prob_space D m ⟶ sigma_algebra N ⟶ (∀B. B ∈ N ⟶ joint_event M D (λx. λy. g x y ∈ B)) ⟶ is_channel M N (λx. image_measure (g x) m)'}),
    ('is_channel_noise',
     {'name': 'experiment_channel', 'ty': 'thm', 'vars': {'M': "'a set set", 'N': "'b set set", 'K': "'a ⇒ 'b set ⇒ real", 'T': "'t set", 'Pt': "'t ⇒ 'a set ⇒ real", 't': "'t"}, 'prop': 'is_experiment T M Pt ⟶ is_channel M N K ⟶ is_experiment T N (λt. channel_law M (Pt t) K)'}),
    ('experiment_channel',
     {'name': 'tv_channel', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "('a set ⇒ real)", 'Q': "('a set ⇒ real)", 'N': "'b set set", 'K': "'a ⇒ 'b set ⇒ real"}, 'prop': 'prob_space M P ⟶ prob_space M Q ⟶ is_channel M N K ⟶ total_variation N (channel_law M P K) (channel_law M Q K) ≤ total_variation M P Q'}),
    ('tv_channel',
     {'name': 'le_cam_test', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "('a set ⇒ real)", 'Q': "('a set ⇒ real)", 'phi': "'a ⇒ real", 'p': 'real', 'q': 'real'}, 'prop': 'is_test M phi ⟶ has_expect M P phi p ⟶ has_expect M Q (λx. 1 - phi x) q ⟶ 1 - total_variation M P Q ≤ p + q'}),
    ('le_cam_test',
     {'name': 'le_cam_sharp', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "('a set ⇒ real)", 'Q': "('a set ⇒ real)", 'A': "'a set", 'e': 'real'}, 'prop': 'prob_space M P ⟶ prob_space M Q ⟶ 0 < e ⟶ (∃A. A ∈ M ∧ P A + Q {x. ¬(x ∈ A)} < 1 - total_variation M P Q + e)'}),
    ('le_cam_sharp',
     {'name': 'le_cam_losses', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "('a set ⇒ real)", 'Q': "('a set ⇒ real)", 'p': 'real', 'q': 'real', 's': 'real', 'l0': "'a ⇒ real", 'l1': "'a ⇒ real"}, 'prop': '(∀x. 0 ≤ l0 x) ⟶ (∀x. 0 ≤ l1 x) ⟶ (∀x. s ≤ l0 x + l1 x) ⟶ 0 ≤ s ⟶ has_expect M P l0 p ⟶ has_expect M Q l1 q ⟶ s * (1 - total_variation M P Q) ≤ p + q'}),
    ('le_cam_losses',
     {'name': 'le_cam_minimax', 'ty': 'thm', 'vars': {'M': "'a set set", 's': 'real', 'T': "'t set", 'Pt': "'t ⇒ 'a set ⇒ real", 'loss': "'t ⇒ 'd ⇒ real", 't': "'t", 'u': "'t"}, 'prop': 't ∈ T ⟶ u ∈ T ⟶ (∀a. 0 ≤ loss t a) ⟶ (∀a. 0 ≤ loss u a) ⟶ (∀a. s ≤ loss t a + loss u a) ⟶ 0 ≤ s ⟶ minimax_at_least T M Pt loss (s * (1 - total_variation M (Pt t) (Pt u)) / 2)'}),
    ('le_cam_minimax',
     {'name': 'minimax_subset', 'ty': 'thm', 'vars': {'M': "'a set set", 'c': 'real', 'T': "'t set", 'Pt': "'t ⇒ 'a set ⇒ real", 'loss': "'t ⇒ 'd ⇒ real", 't': "'t", 'S': "'t set"}, 'prop': '(∀t. t ∈ S ⟶ t ∈ T) ⟶ minimax_at_least S M Pt loss c ⟶ minimax_at_least T M Pt loss c'}),
    ('minimax_subset',
     {'name': 'minimax_image', 'ty': 'thm', 'vars': {'M': "'a set set", 'N': "'b set set", 'f': "'a ⇒ 'b", 'c': 'real', 'T': "'t set", 'Pt': "'t ⇒ 'a set ⇒ real", 'loss': "'t ⇒ 'd ⇒ real", 't': "'t"}, 'prop': 'is_experiment T M Pt ⟶ measurable_map M N f ⟶ minimax_at_least T M Pt loss c ⟶ minimax_at_least T N (λt. image_measure f (Pt t)) loss c'}),
    ('minimax_image',
     {'name': 'experiments_bounded_expect', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "'a set ⇒ real", 'X': "'a ⇒ real"}, 'prop': 'prob_space M P ⟶ random_var M X ⟶ (∀w. 0 ≤ X w ∧ X w ≤ 1) ⟶ has_expect M P X (lebesgue_integral M P X)'}),
    ('experiments_bounded_expect',
     {'name': 'experiments_adaptive_round', 'ty': 'thm', 'vars': {'N': "'b set set", 'Q': "'q ⇒ 'b set ⇒ real", 'phi': "'s ⇒ real", 's': "'s", 'n': 'nat', 'k': 'nat', 'xi': "'s ⇒ 'q", 'upd': "'s ⇒ 'b ⇒ 's"}, 'prop': 'prob_space N (Q (xi s)) ⟶ random_var N (λy. adaptive_value N Q xi upd phi k (upd s y)) ⟶ (∀z. 0 ≤ adaptive_value N Q xi upd phi k z ∧ adaptive_value N Q xi upd phi k z ≤ 1) ⟶ has_expect N (Q (xi s)) (λy. adaptive_value N Q xi upd phi k (upd s y)) (adaptive_value N Q xi upd phi (Suc k) s)'}),
    ('experiments_adaptive_round',
     {'name': 'adaptive_bounds', 'ty': 'thm', 'vars': {'Q': "'q ⇒ 'b set ⇒ real", 'N': "'b set set", 'phi': "'s ⇒ real", 's': "'s", 'n': 'nat', 'xi': "'s ⇒ 'q", 'upd': "'s ⇒ 'b ⇒ 's"}, 'prop': 'adaptive_test N Q xi upd phi n ⟶ 0 ≤ adaptive_value N Q xi upd phi n s ∧ adaptive_value N Q xi upd phi n s ≤ 1'}),
    ('adaptive_bounds',
     {'name': 'experiments_adaptive_levels', 'ty': 'thm', 'vars': {'Q': "'q ⇒ 'b set ⇒ real", 'N': "'b set set", 'phi': "'s ⇒ real", 'n': 'nat', 'k': 'nat', 'xi': "'s ⇒ 'q", 'upd': "'s ⇒ 'b ⇒ 's"}, 'prop': 'adaptive_test N Q xi upd phi n ⟶ k ≤ n ⟶ (∀z. 0 ≤ adaptive_value N Q xi upd phi k z ∧ adaptive_value N Q xi upd phi k z ≤ 1)'}),
    ('experiments_adaptive_levels',
     {'name': 'adaptive_gap', 'ty': 'thm', 'vars': {'Q': "'q ⇒ 'b set ⇒ real", 'R': "'q ⇒ 'b set ⇒ real", 'N': "'b set set", 'phi': "'s ⇒ real", 'e': 'real', 's': "'s", 'n': 'nat', 'xi': "'s ⇒ 'q", 'upd': "'s ⇒ 'b ⇒ 's"}, 'prop': 'adaptive_test N Q xi upd phi n ⟶ adaptive_test N R xi upd phi n ⟶ (∀s. total_variation N (Q (xi s)) (R (xi s)) ≤ e) ⟶ abs (adaptive_value N Q xi upd phi n s - adaptive_value N R xi upd phi n s) ≤ of_nat n * e'}),
    ('adaptive_gap',
     {'name': 'adaptive_rounds', 'ty': 'thm', 'vars': {'Q': "'q ⇒ 'b set ⇒ real", 'R': "'q ⇒ 'b set ⇒ real", 'N': "'b set set", 'phi': "'s ⇒ real", 'e': 'real', 'c': 'real', 's': "'s", 'n': 'nat', 'xi': "'s ⇒ 'q", 'upd': "'s ⇒ 'b ⇒ 's"}, 'prop': 'adaptive_test N Q xi upd phi n ⟶ adaptive_test N R xi upd phi n ⟶ (∀s. total_variation N (Q (xi s)) (R (xi s)) ≤ e) ⟶ 1 - c ≤ adaptive_value N Q xi upd phi n s ⟶ adaptive_value N R xi upd phi n s ≤ c ⟶ 1 - 2 * c ≤ of_nat n * e'}),
    ('adaptive_rounds',
     {'name': 'adaptive_one', 'ty': 'thm', 'vars': {'Q': "'q ⇒ 'b set ⇒ real", 'N': "'b set set", 'phi': "'s ⇒ real", 's': "'s", 'xi': "'s ⇒ 'q", 'upd': "'s ⇒ 'b ⇒ 's"}, 'prop': 'prob_space N (Q (xi s)) ⟶ random_var N (λy. phi (upd s y)) ⟶ (∀s. 0 ≤ phi s ∧ phi s ≤ 1) ⟶ has_expect N (Q (xi s)) (λy. phi (upd s y)) (adaptive_value N Q xi upd phi 1 s)'}),
    ('adaptive_one',
     {'name': 'experiments_trivial_sigma', 'ty': 'thm', 'vars': {'G': "'a set set"}, 'prop': "(∀A. A ∈ G ⟷ A = (∅::'a set) ∨ A = (univ::'a set)) ⟶ sigma_algebra G"}),
    ('experiments_trivial_sigma',
     {'name': 'experiments_example_point_masses', 'ty': 'thm', 'vars': {'x': "'a", 'y': "'a", 'P': "'a set ⇒ real", 'Q': "'a set ⇒ real", 'G': "'a set set"}, 'prop': "¬(x = y) ⟶ (∀A. P A = (if x ∈ A then 1 else 0)) ⟶ (∀A. Q A = (if y ∈ A then 1 else 0)) ⟶ (∀A. A ∈ G ⟷ A = (∅::'a set) ∨ A = (univ::'a set)) ⟶ total_variation (univ::'a set set) P Q = 1 ∧ total_variation G P Q = 0"}),
    ('experiments_example_point_masses',
     {'name': 'experiments_example_ignoring_channel', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "'a set ⇒ real", 'Q': "'a set ⇒ real", 'N': "'b set set", 'R': "'b set ⇒ real"}, 'prop': 'prob_space M P ⟶ prob_space M Q ⟶ prob_space N R ⟶ total_variation N (channel_law M P (λx. R)) (channel_law M Q (λx. R)) = 0'}),
    ('experiments_example_ignoring_channel',
     {'name': 'experiments_example_zero_loss', 'ty': 'thm', 'vars': {'M': "'a set set", 'T': "'t set", 'Pt': "'t ⇒ 'a set ⇒ real", 'loss': "'t ⇒ 'd ⇒ real", 't': "'t", 'd': "'a ⇒ 'd", 'c': 'real'}, 'prop': '(∀u. u ∈ T ⟷ u = t) ⟶ prob_space M (Pt t) ⟶ (∀z. 0 ≤ loss t z) ⟶ (∀x. loss t (d x) = 0) ⟶ 0 < c ⟶ minimax_at_least T M Pt loss 0 ∧ ¬(minimax_at_least T M Pt loss c)'}),
    ('experiments_example_zero_loss',
     {'name': 'experiments_example_not_measurable', 'ty': 'thm', 'vars': {'G': "'a set set", 'A': "'a set", 'T': "'t set", 'Pt': "'t ⇒ 'a set ⇒ real", 'loss': "'t ⇒ real ⇒ real", 't': "'t", 'b': 'real'}, 'prop': "(∀B. B ∈ G ⟷ B = (∅::'a set) ∨ B = (univ::'a set)) ⟶ ¬(A = (∅::'a set)) ⟶ ¬(A = (univ::'a set)) ⟶ (∀r. loss t r = r) ⟶ t ∈ T ⟶ ¬(risk_bound T G Pt loss (λx. if x ∈ A then 1 else 0) b)"}),
]
