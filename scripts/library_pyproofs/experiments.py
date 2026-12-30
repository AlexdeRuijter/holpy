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
]
