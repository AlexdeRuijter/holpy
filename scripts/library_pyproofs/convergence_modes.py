"""Proofs of the ``convergence_modes`` theorems. Convergence in measure, almost uniform and in L1, uniform integrability."""
# ruff: noqa: F821, F722, F841, F842

from __future__ import annotations

from typing import TypeVar
from holpy.kernel.type import TVar, TFun, RealType, NatType, BoolType, TConst
from holpy.pyproof import *
from holpy.pyproof.library import *
from holpy.pyproof import Domain, register_domain

a = TypeVar('a')
SET = TConst('set', TVar('a'))
register_domain('sets')(lambda _c, _e: Domain(SET))
register_domain('setseqs')(lambda _c, _e: Domain(TFun(NatType, SET)))
register_domain('coeffs')(lambda _c, _e: Domain(TFun(NatType, RealType)))
register_domain('funs')(lambda _c, _e: Domain(TFun(TVar('a'), RealType)))
register_domain('processes')(lambda _c, _e: Domain(TFun(NatType, TVar('a'), RealType)))
register_domain('seqs')(lambda _c, _e: Domain(TFun(NatType, TFun(TVar('a'), RealType))))
register_domain('natfuns')(lambda _c, _e: Domain(TFun(NatType, NatType)))


@theorem(theory='convergence_modes')
def modes_choice_bound(N: "nat ⇒ nat", r: "nat ⇒ nat", k: nat):
    "The indices dominate the thresholds."
    z, st = given(r(0) == N(0) + 1, all(r(Suc(n)) == r(n) + (N(Suc(n)) + 1) for n in nat))
    show(N(k) <= r(k))
    match k:
        case 0:
            return by(arith, z)
        case Suc(m):
            s = st(m)
            return by(arith, s)


@theorem(theory='convergence_modes')
def modes_increasing_choice(P: "nat ⇒ nat ⇒ bool"):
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
    steps: all(r(Suc(k)) == r(k) + (N(Suc(k)) + 1) for k in nat) = auto(step)
    for k in nat:
        s1: r(Suc(k)) == r(k) + (N(Suc(k)) + 1) = step
        inc: r(k) < r(Suc(k)) = by(arith, s1)
        ge0: N(k) <= r(k) = modes_choice_bound(e0, steps, r=Fn[nat, nat](lambda j: r(j)), N=N, k=k)
        pk: P(k, r(k)) = by(hN, ge0)
        both: r(k) < r(Suc(k)) and P(k, r(k)) = L.conjI(inc, pk)
    al: all(r(k) < r(Suc(k)) and P(k, r(k)) for k in nat) = auto(both)
    return by(al, witness=lambda k: r(k))


@theorem(theory='convergence_modes')
def modes_level_in(D: Set[Set[a]], m: "'a set ⇒ real", Y: Fn[a, real], e: real, B: Set[a]):
    "A level set of a measurable function inside a set of finite measure has finite measure."
    h, rv, hB, sub = given(is_measure(D, m), random_var(measurable_sets(D), Y), B in D,
        all(implies(e <= abs(Y(w)), w in B) for w in a))
    show({w for w in a if e <= abs(Y(w))} in D)
    sg = L.sigma_algebra_measurable_sets(h)
    ra: random_var(measurable_sets(D), lambda w: abs(Y(w))) = L.rv_abs(sg, rv)
    am: {w for w in a if e <= abs(Y(w))} in measurable_sets(D) = L.rv_ge(sg, ra)
    for w in a:
        c: (w in {w for w in a if e <= abs(Y(w))}) == (e <= abs(Y(w))) = L.member_collect
        s: implies(w in {w for w in a if e <= abs(Y(w))}, w in B) = by(blast, c, sub)
    return L.measure_measurable_subset(am, hB, s)


@theorem(theory='convergence_modes')
def modes_div_lt(c: real, x: real, y: real, e: real):
    "If c times x is at most y and y is below c times e, then x is below e."
    c0, le, lt = given(0 < c, c * x <= y, y < c * e)
    show(x < e)
    if e <= x:
        ex: e <= x
        k: c * e <= c * x = by(arith, c0, ex)
        f: False = linarith(k, le, lt)
        r: x < e = by(auto, f)
    else:
        nx: ~(e <= x)
        r: x < e = linarith(nx)
    return r


@theorem(theory='convergence_modes')
def modes_l1_in_measure(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: Fn[a, real]):
    "Convergence in L1 implies convergence in measure (Markov)."
    hc = given(converges_in_l1(D, m, X, Z))
    show(converges_in_measure(D, m, X, Z))
    d = L.converges_in_l1_def(hc)
    d1 = L.conjD1(d)
    g, hg = choose(L.conjD2(d))
    ig = L.conjD1(hg)
    lim = L.conjD2(hg)
    for n in nat:
        s, hs = choose(d1(n))
        rv: random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) = L.random_var_measurable_sets(hs)
    rvs: all(random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) for n in nat) = auto(rv)
    hm: is_measure(D, m) = L.lint_measure(ig(0))
    for e in real:
        if 0 < e:
            ep: 0 < e
            for n in nat:
                mk = L.markov_inequality(ig(n), ep)
                mem: {w for w in a if e <= abs(X(n, w) - Z(w))} in D = L.conjD1(mk)
                bd: e * m({w for w in a if e <= abs(X(n, w) - Z(w))}) <= g(n) = L.conjD2(mk)
                pos: 0 <= m({w for w in a if e <= abs(X(n, w) - Z(w))}) = L.measure_nonneg(hm, mem)
                late: implies(0 <= n, {w for w in a if e <= abs(X(n, w) - Z(w))} in D) = by(auto, mem)
            first: any(all(implies(N <= n, {w for w in a if e <= abs(X(n, w) - Z(w))} in D) for n in nat) for N in nat) = by(late, witness=0)
            ul = L.seq_lim_def(lim)
            for d0 in real:
                if 0 < d0:
                    dp: 0 < d0
                    ed: 0 < e * d0 = by(arith, ep, dp)
                    near: any(all(implies(N <= n, abs(g(n) - 0) < e * d0) for n in nat) for N in nat) = ul(e * d0)
                    N, hN = choose(near)
                    for n in nat:
                        if N <= n:
                            ge: N <= n
                            nr: abs(g(n) - 0) < e * d0 = by(hN, ge)
                            gl: g(n) < e * d0 = by(arith, nr)
                            sm: m({w for w in a if e <= abs(X(n, w) - Z(w))}) < d0 = modes_div_lt(ep, bd(n), gl)
                            fin: abs(m({w for w in a if e <= abs(X(n, w) - Z(w))}) - 0) < d0 = by(arith, sm, pos(n))
                    w: any(all(implies(N <= n, abs(m({w for w in a if e <= abs(X(n, w) - Z(w))}) - 0) < d0) for n in nat) for N in nat) = by(witness=N)
            all0: all(implies(0 < d0, any(all(implies(N <= n, abs(m({w for w in a if e <= abs(X(n, w) - Z(w))}) - 0) < d0) for n in nat) for N in nat)) for d0 in real) = auto(w)
            sl: seq_lim(lambda n: m({w for w in a if e <= abs(X(n, w) - Z(w))}), 0) = by(L.seq_lim_def, all0)
            both = L.conjI(first, sl)
    rest: all(implies(0 < e, any(all(implies(N <= n, {w for w in a if e <= abs(X(n, w) - Z(w))} in D) for n in nat) for N in nat) and seq_lim(lambda n: m({w for w in a if e <= abs(X(n, w) - Z(w))}), 0)) for e in real) = auto(both)
    return by(L.converges_in_measure_def, L.conjI(rvs, rest))


@theorem(theory='convergence_modes')
def modes_au_in_measure(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: Fn[a, real]):
    "Almost uniform convergence implies convergence in measure (Tao, Exercise 1.5.2)."
    h, hc = given(is_measure(D, m), converges_almost_uniformly(D, m, X, Z))
    show(converges_in_measure(D, m, X, Z))
    d = L.converges_almost_uniformly_def(hc)
    rvs: all(random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) for n in nat) = L.conjD1(d)
    un = L.conjD2(d)
    for e in real:
        if 0 < e:
            ep: 0 < e
            for d0 in real:
                if 0 < d0:
                    dp: 0 < d0
                    dh: 0 < d0 / 2 = linarith
                    A, hA = choose(un(d0 / 2, dh))
                    AD: A in D = L.conjD1(hA)
                    mA: m(A) <= d0 / 2 = L.conjD1(L.conjD2(hA))
                    off = L.conjD2(L.conjD2(hA))
                    ox = off(e)
                    near: any(all(all(implies(N <= n, implies(~(w in A), abs(X(n, w) - Z(w)) < e)) for w in a) for n in nat) for N in nat) = by(ox, ep)
                    N, hN = choose(near)
                    for n in nat:
                        if N <= n:
                            ge: N <= n
                            for w in a:
                                if e <= abs(X(n, w) - Z(w)):
                                    big: e <= abs(X(n, w) - Z(w))
                                    if ~(w in A):
                                        out: ~(w in A)
                                        sm: abs(X(n, w) - Z(w)) < e = by(hN, ge, out)
                                        f: False = linarith(big, sm)
                                    q: w in A = by(auto, f)
                                s: implies(e <= abs(X(n, w) - Z(w)), w in A) = auto(q)
                            rvn: random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) = rvs
                            mem: {w for w in a if e <= abs(X(n, w) - Z(w))} in D = modes_level_in(h, rvn, AD, s)
                            for w in a:
                                c: (w in {w for w in a if e <= abs(X(n, w) - Z(w))}) == (e <= abs(X(n, w) - Z(w))) = L.member_collect
                                s2: implies(w in {w for w in a if e <= abs(X(n, w) - Z(w))}, w in A) = by(blast, c, s)
                            le: m({w for w in a if e <= abs(X(n, w) - Z(w))}) <= m(A) = L.measure_mono(h, mem, AD, s2)
                            pos: 0 <= m({w for w in a if e <= abs(X(n, w) - Z(w))}) = L.measure_nonneg(h, mem)
                            fin: abs(m({w for w in a if e <= abs(X(n, w) - Z(w))}) - 0) < d0 = by(arith, le, mA, pos, dp)
                        m1: implies(N <= n, {w for w in a if e <= abs(X(n, w) - Z(w))} in D) = auto(mem)
                        m2: implies(N <= n, abs(m({w for w in a if e <= abs(X(n, w) - Z(w))}) - 0) < d0) = auto(fin)
                    w1: any(all(implies(N <= n, {w for w in a if e <= abs(X(n, w) - Z(w))} in D) for n in nat) for N in nat) = by(m1, witness=N)
                    w2: any(all(implies(N <= n, abs(m({w for w in a if e <= abs(X(n, w) - Z(w))}) - 0) < d0) for n in nat) for N in nat) = by(m2, witness=N)
            all0: all(implies(0 < d0, any(all(implies(N <= n, abs(m({w for w in a if e <= abs(X(n, w) - Z(w))}) - 0) < d0) for n in nat) for N in nat)) for d0 in real) = auto(w2)
            sl: seq_lim(lambda n: m({w for w in a if e <= abs(X(n, w) - Z(w))}), 0) = by(L.seq_lim_def, all0)
            one: 0 < real(1) = linarith
            first: any(all(implies(N <= n, {w for w in a if e <= abs(X(n, w) - Z(w))} in D) for n in nat) for N in nat) = by(w1, one)
            p = L.conjI(first, sl)
    rest: all(implies(0 < e, any(all(implies(N <= n, {w for w in a if e <= abs(X(n, w) - Z(w))} in D) for n in nat) for N in nat) and seq_lim(lambda n: m({w for w in a if e <= abs(X(n, w) - Z(w))}), 0)) for e in real) = auto(p)
    return by(L.converges_in_measure_def, L.conjI(rvs, rest))


@theorem(theory='convergence_modes')
def modes_nat_nonneg(n: nat):
    "The image of a natural number is not negative."
    show(0 <= real(n))
    le: nat(0) <= n = by(arith)
    k: real(nat(0)) <= real(n) = by(L.real_of_nat_le, le)
    z: real(nat(0)) == 0 = L.real_zero_def
    return by(arith, k, z)


@theorem(theory='convergence_modes')
def modes_half_linear(n: nat):
    "A power of one half is at most one over n plus one."
    show(power(real(1) / 2, n) * (real(n) + 1) <= 1)
    match n:
        case 0:
            p0: power(real(1) / 2, 0) == 1 = L.real_nat_power_def_1
            n0: real(nat(0)) == 0 = L.real_zero_def
            r: power(real(1) / 2, 0) * (real(nat(0)) + 1) <= 1 = by(arith, p0, n0)
            return by(r)
        case Suc(k):
            ih: power(real(1) / 2, k) * (real(k) + 1) <= 1 = modes_half_linear(k)
            hp = L.banach_half_powers(n=k)
            p: 0 < power(real(1) / 2, k) = L.conjD1(hp)
            q: power(real(1) / 2, Suc(k)) == power(real(1) / 2, k) / 2 = L.conjD2(hp)
            c: real(Suc(k)) == real(k) + 1 = L.real_of_nat_suc
            k0: 0 <= real(k) = modes_nat_nonneg(k)
            pk: 0 <= power(real(1) / 2, k) * real(k) = by(arith, p, k0)
            t: power(real(1) / 2, k) / 2 * (real(k) + 1 + 1) <= power(real(1) / 2, k) * (real(k) + 1) = by(arith, pk)
            e2: power(real(1) / 2, Suc(k)) * (real(Suc(k)) + 1) == power(real(1) / 2, k) / 2 * (real(k) + 1 + 1) = by(q, c)
            r: power(real(1) / 2, Suc(k)) * (real(Suc(k)) + 1) <= 1 = linarith(e2, t, ih)
            e1: Suc(k) == k + 1 = by(arith)
            return by(e1, r)


@theorem(theory='convergence_modes')
def modes_half_small(e: real):
    "Powers of one half become small."
    h = given(0 < e)
    show(any(power(real(1) / 2, n) < e for n in nat))
    ar = L.real_arch(h)
    ex: any(1 < real(n) * e for n in nat) = by(ar)
    n, hn = choose(ex)
    lin = modes_half_linear(n)
    hp = L.banach_half_powers(n=n)
    p: 0 < power(real(1) / 2, n) = L.conjD1(hp)
    if e <= power(real(1) / 2, n):
        big: e <= power(real(1) / 2, n)
        n0: 0 <= real(n) = modes_nat_nonneg(n)
        t: e * (real(n) + 1) <= power(real(1) / 2, n) * (real(n) + 1) = by(arith, big, n0)
        f: False = by(arith, t, lin, hn, h)
        r: power(real(1) / 2, n) < e = by(auto, f)
    else:
        nb: ~(e <= power(real(1) / 2, n))
        r: power(real(1) / 2, n) < e = linarith(nb)
    return by(r, witness=n)


@theorem(theory='convergence_modes')
def modes_half_le(n: nat, j: nat):
    "Powers of one half decrease."
    show(power(real(1) / 2, n + j) <= power(real(1) / 2, n))
    match j:
        case 0:
            z: n + 0 == n = by(arith)
            r: power(real(1) / 2, n + 0) <= power(real(1) / 2, n + 0) = linarith
            return by(z, r)
        case Suc(k):
            ih: power(real(1) / 2, n + k) <= power(real(1) / 2, n) = modes_half_le(n=n, j=k)
            z: n + Suc(k) == Suc(n + k) = by(arith)
            hp = L.banach_half_powers(n=n + k)
            p: 0 < power(real(1) / 2, n + k) = L.conjD1(hp)
            s: power(real(1) / 2, Suc(n + k)) == power(real(1) / 2, n + k) / 2 = L.conjD2(hp)
            r: power(real(1) / 2, Suc(n + k)) <= power(real(1) / 2, n) = linarith(s, p, ih)
            r2: power(real(1) / 2, n + Suc(k)) <= power(real(1) / 2, n) = by(z, r)
            e1: Suc(k) == k + 1 = by(arith)
            return by(e1, r2)


@theorem(theory='convergence_modes')
def modes_geo_tail(K: nat, n: nat):
    "A tail of the geometric series."
    show(psum(lambda j: power(real(1) / 2, K + j), n) == 2 * power(real(1) / 2, K) - 2 * power(real(1) / 2, K + n))
    match n:
        case 0:
            z: K + 0 == K = by(arith)
            a0: psum(lambda j: power(real(1) / 2, K + j), 0) == 0 = L.psum_def_1
            r: 2 * power(real(1) / 2, K) - 2 * power(real(1) / 2, K) == 0 = ring
            return by(z, a0, r)
        case Suc(k):
            ih: psum(lambda j: power(real(1) / 2, K + j), k) == 2 * power(real(1) / 2, K) - 2 * power(real(1) / 2, K + k) = modes_geo_tail(K=K, n=k)
            s: psum(lambda j: power(real(1) / 2, K + j), Suc(k)) == psum(lambda j: power(real(1) / 2, K + j), k) + power(real(1) / 2, K + k) = L.psum_def_2
            z: K + Suc(k) == Suc(K + k) = by(arith)
            hp = L.banach_half_powers(n=K + k)
            q: power(real(1) / 2, Suc(K + k)) == power(real(1) / 2, K + k) / 2 = L.conjD2(hp)
            r: psum(lambda j: power(real(1) / 2, K + j), Suc(k)) == 2 * power(real(1) / 2, K) - 2 * power(real(1) / 2, Suc(K + k)) = linarith(s, ih, q)
            r2: psum(lambda j: power(real(1) / 2, K + j), Suc(k)) == 2 * power(real(1) / 2, K) - 2 * power(real(1) / 2, K + Suc(k)) = by(z, r)
            e1: Suc(k) == k + 1 = by(arith)
            return by(e1, r2)


@theorem(theory='convergence_modes')
def modes_union_bound(D: Set[Set[a]], m: "'a set ⇒ real", B: Fn[nat, Set[a]], b: real):
    "Countable subadditivity: a union of sets whose measures have bounded sums."
    h, hB, bd = given(is_measure(D, m), all(B(n) in D for n in nat), all(psum(lambda n: m(B(n)), k) <= b for k in nat))
    show(({w for w in a if any(w in B(n) for n in nat)} in D) and (m({w for w in a if any(w in B(n) for n in nat)}) <= b))

    def T(n: nat):
        return {w for w in a if any(k < n and w in B(k) for k in nat)}

    U = {w for w in a if any(w in B(n) for n in nat)}
    for n in nat:
        bf = L.measure_before(h, hB, n=n)
        td: T(n) in D = by(L.conjD1(bf))
        sm: psum(lambda j: m(diff(B(j), {w for w in a if any(k < j and w in B(k) for k in nat)})), n) == m(T(n)) = by(L.conjD2(bf))
        for j in nat:
            bj = L.measure_before(h, hB, n=j)
            pd: {w for w in a if any(k < j and w in B(k) for k in nat)} in D = L.conjD1(bj)
            bjd: B(j) in D = hB
            dd: diff(B(j), {w for w in a if any(k < j and w in B(k) for k in nat)}) in D = L.measure_diff(h, bjd, pd)
            for w in a:
                mm: (w in diff(B(j), {w for w in a if any(k < j and w in B(k) for k in nat)})) == ((w in B(j)) & ~(w in {w for w in a if any(k < j and w in B(k) for k in nat)})) = L.member_diff
                sub: implies(w in diff(B(j), {w for w in a if any(k < j and w in B(k) for k in nat)}), w in B(j)) = by(blast, mm)
            le: m(diff(B(j), {w for w in a if any(k < j and w in B(k) for k in nat)})) <= m(B(j)) = L.measure_mono(h, dd, bjd, sub)
        les: all(m(diff(B(j), {w for w in a if any(k < j and w in B(k) for k in nat)})) <= m(B(j)) for j in nat) = auto(le)
        pm: psum(lambda j: m(diff(B(j), {w for w in a if any(k < j and w in B(k) for k in nat)})), n) <= psum(lambda j: m(B(j)), n) = L.psum_mono(les)
        tb: m(T(n)) <= b = by(linarith, sm, pm, bd(n))
    tds: all(T(n) in D for n in nat) = auto(td)
    tbs: all(m(T(n)) <= b for n in nat) = auto(tb)
    for n in nat:
        for w in a:
            c1: (w in T(n)) == any(k < n and w in B(k) for k in nat) = L.member_collect
            c2: (w in T(Suc(n))) == any(k < Suc(n) and w in B(k) for k in nat) = L.member_collect
            if w in T(n):
                wi: w in T(n)
                ex0: any(k < n and w in B(k) for k in nat) = by(c1, wi)
                k, hk = choose(ex0)
                lt: k < n = L.conjD1(hk)
                lt2: k < Suc(n) = by(arith, lt)
                both: k < Suc(n) and w in B(k) = L.conjI(lt2, L.conjD2(hk))
                ex: any(k < Suc(n) and w in B(k) for k in nat) = by(both, witness=k)
                r: w in T(Suc(n)) = by(c2, ex)
            up: implies(w in T(n), w in T(Suc(n))) = auto(r)
    ups: all(all(implies(w in T(n), w in T(Suc(n))) for w in a) for n in nat) = auto(up)
    for w in a:
        cu: (w in U) == any(w in B(n) for n in nat) = L.member_collect
        if w in U:
            wu: w in U
            ex0: any(w in B(n) for n in nat) = by(cu, wu)
            n, hn = choose(ex0)
            c: (w in T(Suc(n))) == any(k < Suc(n) and w in B(k) for k in nat) = L.member_collect
            lt: n < Suc(n) = by(arith)
            both: n < Suc(n) and w in B(n) = L.conjI(lt, hn)
            ex: any(k < Suc(n) and w in B(k) for k in nat) = by(both, witness=n)
            in_: w in T(Suc(n)) = by(c, ex)
            fw: any(w in T(j) for j in nat) = by(in_, witness=Suc(n))
        if any(w in T(j) for j in nat):
            wt: any(w in T(j) for j in nat)
            j, hj = choose(wt)
            c: (w in T(j)) == any(k < j and w in B(k) for k in nat) = L.member_collect
            ex1: any(k < j and w in B(k) for k in nat) = by(c, hj)
            k, hk = choose(ex1)
            wb: w in B(k) = L.conjD2(hk)
            ex: any(w in B(n) for n in nat) = by(wb, witness=k)
            bw: w in U = by(cu, ex)
        eq: (w in U) == any(w in T(j) for j in nat) = by(taut, fw, bw)
    res = L.measure_continuity_increasing(h, tds, ups, tbs, eq)
    ud: U in D = L.conjD1(res)
    lm: seq_lim(lambda n: m(T(n)), m(U)) = L.conjD2(res)
    cb: seq_lim(lambda n: b, b) = L.seq_lim_const
    le: m(U) <= b = L.seq_lim_le(lm, cb, tbs)
    return L.conjI(ud, le)


@theorem(theory='convergence_modes')
def modes_fast_union(D: Set[Set[a]], m: "'a set ⇒ real", Y: "nat ⇒ 'a ⇒ real", e: real):
    "If the k-th function is larger than 2^-k on a set of measure at most 2^-k, then off a small set all later ones are small."
    h, mem, small, ep = given(is_measure(D, m), all({w for w in a if power(real(1) / 2, k) <= abs(Y(k, w))} in D for k in nat),
        all(m({w for w in a if power(real(1) / 2, k) <= abs(Y(k, w))}) <= power(real(1) / 2, k) for k in nat), 0 < e)
    show(any((A in D) and (m(A) <= e) and any(all(all(implies(K <= k, implies(~(w in A), abs(Y(k, w)) < power(real(1) / 2, k))) for w in a) for k in nat) for K in nat) for A in sets))
    eh: 0 < e / 2 = linarith
    hs = modes_half_small(eh)
    K, hK = choose(hs)

    def B(j: nat):
        return {w for w in a if power(real(1) / 2, K + j) <= abs(Y(K + j, w))}

    for j in nat:
        md: B(j) in D = by(mem(K + j))
        ms: m(B(j)) <= power(real(1) / 2, K + j) = by(small(K + j))
    mds: all(B(j) in D for j in nat) = auto(md)
    mss: all(m(B(j)) <= power(real(1) / 2, K + j) for j in nat) = auto(ms)
    hpK = L.banach_half_powers(n=K)
    pK: 0 < power(real(1) / 2, K) = L.conjD1(hpK)
    for n in nat:
        a1: psum(lambda j: m(B(j)), n) <= psum(lambda j: power(real(1) / 2, K + j), n) = L.psum_mono(mss)
        a2: psum(lambda j: power(real(1) / 2, K + j), n) == 2 * power(real(1) / 2, K) - 2 * power(real(1) / 2, K + n) = modes_geo_tail(K=K, n=n)
        hp = L.banach_half_powers(n=K + n)
        p: 0 < power(real(1) / 2, K + n) = L.conjD1(hp)
        a3: psum(lambda j: m(B(j)), n) <= 2 * power(real(1) / 2, K) = linarith(a1, a2, p)
    bds: all(psum(lambda j: m(B(j)), n) <= 2 * power(real(1) / 2, K) for n in nat) = auto(a3)
    ub = modes_union_bound(h, mds, bds)
    A = {w for w in a if any(w in B(j) for j in nat)}
    AD: A in D = L.conjD1(ub)
    mA0: m(A) <= 2 * power(real(1) / 2, K) = L.conjD2(ub)
    mA: m(A) <= e = linarith(mA0, hK)
    for k in nat:
        for w in a:
            if K <= k:
                ge: K <= k
                if ~(w in A):
                    out: ~(w in A)
                    if power(real(1) / 2, k) <= abs(Y(k, w)):
                        big: power(real(1) / 2, k) <= abs(Y(k, w))
                        j = k - K
                        hj: k == K + (k - K) = by(arith, ge)
                        c: (w in B(k - K)) == (power(real(1) / 2, K + (k - K)) <= abs(Y(K + (k - K), w))) = L.member_collect
                        b2: power(real(1) / 2, K + (k - K)) <= abs(Y(K + (k - K), w)) = by(hj, big)
                        inb: w in B(k - K) = by(c, b2)
                        ex: any(w in B(i) for i in nat) = by(inb, witness=k - K)
                        ca: (w in A) == any(w in B(i) for i in nat) = L.member_collect
                        inA: w in A = by(ca, ex)
                        f: False = by(taut, inA, out)
                        r0: abs(Y(k, w)) < power(real(1) / 2, k) = by(auto, f)
                    else:
                        nb: ~(power(real(1) / 2, k) <= abs(Y(k, w)))
                        r0: abs(Y(k, w)) < power(real(1) / 2, k) = linarith(nb)
                    r1: abs(Y(k, w)) < power(real(1) / 2, k) = r0
            r: implies(K <= k, implies(~(w in A), abs(Y(k, w)) < power(real(1) / 2, k))) = auto(r1)
    al: all(all(implies(K <= k, implies(~(w in A), abs(Y(k, w)) < power(real(1) / 2, k))) for w in a) for k in nat) = auto(r)
    ex: any(all(all(implies(N <= k, implies(~(w in A), abs(Y(k, w)) < power(real(1) / 2, k))) for w in a) for k in nat) for N in nat) = by(al, witness=K)
    res = L.conjI(AD, L.conjI(mA, ex))
    return by(res, witness=A)


@theorem(theory='convergence_modes')
def modes_au_of_fast(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: Fn[a, real]):
    "Fast convergence in measure gives almost uniform convergence."
    h, rvs, mem, small = given(is_measure(D, m), all(random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) for n in nat),
        all({w for w in a if power(real(1) / 2, k) <= abs(X(k, w) - Z(w))} in D for k in nat),
        all(m({w for w in a if power(real(1) / 2, k) <= abs(X(k, w) - Z(w))}) <= power(real(1) / 2, k) for k in nat))
    show(converges_almost_uniformly(D, m, X, Z))

    def Y(k: nat, w: a):
        return X(k, w) - Z(w)

    for k in nat:
        a1: {w for w in a if power(real(1) / 2, k) <= abs(Y(k, w))} in D = by(mem(k))
        a2: m({w for w in a if power(real(1) / 2, k) <= abs(Y(k, w))}) <= power(real(1) / 2, k) = by(small(k))
    c1: all({w for w in a if power(real(1) / 2, k) <= abs(Y(k, w))} in D for k in nat) = auto(a1)
    c2: all(m({w for w in a if power(real(1) / 2, k) <= abs(Y(k, w))}) <= power(real(1) / 2, k) for k in nat) = auto(a2)
    for e in real:
        if 0 < e:
            ep: 0 < e
            fu = modes_fast_union(h, c1, c2, ep)
            A, hA = choose(fu)
            AD: A in D = L.conjD1(hA)
            mA: m(A) <= e = L.conjD1(L.conjD2(hA))
            ex = L.conjD2(L.conjD2(hA))
            K, hK = choose(ex)
            for d in real:
                if 0 < d:
                    dp: 0 < d
                    hs = modes_half_small(dp)
                    J, hJ = choose(hs)
                    for n in nat:
                        for w in a:
                            if K + J <= n:
                                ge: K + J <= n
                                if ~(w in A):
                                    out: ~(w in A)
                                    g1: K <= n = by(arith, ge)
                                    sm: abs(Y(n, w)) < power(real(1) / 2, n) = by(hK, g1, out)
                                    e2: n == J + (n - J) = by(arith, ge)
                                    le: power(real(1) / 2, J + (n - J)) <= power(real(1) / 2, J) = modes_half_le(n=J, j=n - J)
                                    le2: power(real(1) / 2, n) <= power(real(1) / 2, J) = by(e2, le)
                                    y: Y(n, w) == X(n, w) - Z(w) = auto
                                    r0: abs(X(n, w) - Z(w)) < d = linarith(y, sm, le2, hJ)
                            r: implies(K + J <= n, implies(~(w in A), abs(X(n, w) - Z(w)) < d)) = auto(r0)
                    al: all(all(implies(K + J <= n, implies(~(w in A), abs(X(n, w) - Z(w)) < d)) for w in a) for n in nat) = auto(r)
                    ex2: any(all(all(implies(N <= n, implies(~(w in A), abs(X(n, w) - Z(w)) < d)) for w in a) for n in nat) for N in nat) = by(al, witness=K + J)
            un: all(implies(0 < d, any(all(all(implies(N <= n, implies(~(w in A), abs(X(n, w) - Z(w)) < d)) for w in a) for n in nat) for N in nat)) for d in real) = auto(ex2)
            res = L.conjI(AD, L.conjI(mA, un))
            exa: any((E in D) and (m(E) <= e) and all(implies(0 < d, any(all(all(implies(N <= n, implies(~(w in E), abs(X(n, w) - Z(w)) < d)) for w in a) for n in nat) for N in nat)) for d in real) for E in sets) = by(res, witness=A)
    all_e: all(implies(0 < e, any((E in D) and (m(E) <= e) and all(implies(0 < d, any(all(all(implies(N <= n, implies(~(w in E), abs(X(n, w) - Z(w)) < d)) for w in a) for n in nat) for N in nat)) for d in real) for E in sets)) for e in real) = auto(exa)
    return by(L.converges_almost_uniformly_def, L.conjI(rvs, all_e))


@theorem(theory='convergence_modes')
def modes_au_ae(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: Fn[a, real]):
    "Almost uniform convergence implies convergence almost everywhere (Tao, Exercise 1.5.2)."
    h, hc = given(is_measure(D, m), converges_almost_uniformly(D, m, X, Z))
    show(almost_everywhere(D, m, lambda w: seq_lim(lambda n: X(n, w), Z(w))))
    d = L.converges_almost_uniformly_def(hc)
    un = L.conjD2(d)
    for k in nat:
        hp = L.banach_half_powers(n=k)
        p: 0 < power(real(1) / 2, k) = L.conjD1(hp)
        ux = un(power(real(1) / 2, k))
        ex: any((E in D) and (m(E) <= power(real(1) / 2, k)) and all(implies(0 < e, any(all(all(implies(N <= n, implies(~(w in E), abs(X(n, w) - Z(w)) < e)) for w in a) for n in nat) for N in nat)) for e in real) for E in sets) = by(ux, p)
    exs: all(any((E in D) and (m(E) <= power(real(1) / 2, k)) and all(implies(0 < e, any(all(all(implies(N <= n, implies(~(w in E), abs(X(n, w) - Z(w)) < e)) for w in a) for n in nat) for N in nat)) for e in real) for E in sets) for k in nat) = auto(ex)
    sk: any(all((A(k) in D) and (m(A(k)) <= power(real(1) / 2, k)) and all(implies(0 < e, any(all(all(implies(N <= n, implies(~(w in A(k)), abs(X(n, w) - Z(w)) < e)) for w in a) for n in nat) for N in nat)) for e in real) for k in nat) for A in setseqs) = by(L.skolem_thm, exs)
    A, hA = choose(sk)
    for k in nat:
        pk: (A(k) in D) and (m(A(k)) <= power(real(1) / 2, k)) and all(implies(0 < e, any(all(all(implies(N <= n, implies(~(w in A(k)), abs(X(n, w) - Z(w)) < e)) for w in a) for n in nat) for N in nat)) for e in real) = hA
        ad: A(k) in D = L.conjD1(pk)
        am: m(A(k)) <= power(real(1) / 2, k) = L.conjD1(L.conjD2(pk))
        au = L.conjD2(L.conjD2(pk))

    def S(k: nat):
        return diff(A(0), A(k))

    a0: A(0) in D = ad
    for k in nat:
        ak: A(k) in D = ad
        sd: S(k) in D = L.measure_diff(h, a0, ak)
        for w in a:
            dm: (w in diff(A(0), A(k))) == ((w in A(0)) & ~(w in A(k))) = L.member_diff
            sub: implies(w in S(k), w in A(0)) = by(blast, dm)
    sds: all(S(k) in D for k in nat) = auto(sd)
    subs: all(all(implies(w in S(k), w in A(0)) for w in a) for k in nat) = auto(sub)
    ud: {w for w in a if any(w in S(k) for k in nat)} in D = L.measure_bounded_union(h, sds, a0, subs)
    U = {w for w in a if any(w in S(k) for k in nat)}
    N0 = diff(A(0), U)
    nd: N0 in D = L.measure_diff(h, a0, ud)
    for k in nat:
        ak: A(k) in D = ad
        for w in a:
            c1: (w in diff(A(0), U)) == ((w in A(0)) & ~(w in U)) = L.member_diff
            c2: (w in U) == any(w in S(i) for i in nat) = L.member_collect
            dm: (w in diff(A(0), A(k))) == ((w in A(0)) & ~(w in A(k))) = L.member_diff
            if w in N0:
                wn: w in N0
                wa: w in A(0) = by(blast, c1, wn)
                nu: ~(w in U) = by(blast, c1, wn)
                if ~(w in A(k)):
                    out: ~(w in A(k))
                    ins: w in S(k) = by(blast, dm, wa, out)
                    ex: any(w in S(i) for i in nat) = by(ins, witness=k)
                    inu: w in U = by(c2, ex)
                    f: False = by(taut, inu, nu)
                q: w in A(k) = by(auto, f)
            s: implies(w in N0, w in A(k)) = auto(q)
        le: m(N0) <= m(A(k)) = L.measure_mono(h, nd, ak, s)
        le2: m(N0) <= power(real(1) / 2, k) = linarith(le, am(k))
    le2s: all(m(N0) <= power(real(1) / 2, k) for k in nat) = auto(le2)
    pos: 0 <= m(N0) = L.measure_nonneg(h, nd)
    if 0 < m(N0):
        mp: 0 < m(N0)
        hs = modes_half_small(mp)
        j, hj = choose(hs)
        f: False = linarith(hj, le2s(j))
    mz: m(N0) == 0 = by(arith, pos, f)
    for w in a:
        if ~(w in N0):
            out: ~(w in N0)
            if ~any(~(w in A(k)) for k in nat):
                no: ~any(~(w in A(k)) for k in nat)
                for k in nat:
                    if ~(w in A(k)):
                        o: ~(w in A(k))
                        ex0: any(~(w in A(i)) for i in nat) = by(o, witness=k)
                        f3: False = by(taut, ex0, no)
                    q3: w in A(k) = by(auto, f3)
                al3: all(w in A(k) for k in nat) = auto(q3)
                w0: w in A(0) = al3
                c1: (w in diff(A(0), U)) == ((w in A(0)) & ~(w in U)) = L.member_diff
                c2: (w in U) == any(w in S(i) for i in nat) = L.member_collect
                if w in U:
                    wu: w in U
                    ex1: any(w in S(i) for i in nat) = by(c2, wu)
                    i, hi = choose(ex1)
                    dm: (w in diff(A(0), A(i))) == ((w in A(0)) & ~(w in A(i))) = L.member_diff
                    wi: w in A(i) = al3
                    f4: False = by(taut, dm, hi, wi)
                nu: ~(w in U) = by(auto, f4)
                inn: w in N0 = by(blast, c1, w0, nu)
                f2: False = by(taut, inn, out)
            exk: any(~(w in A(k)) for k in nat) = by(auto, f2)
            k, hk = choose(exk)
            au_k: all(implies(0 < e, any(all(all(implies(N <= n, implies(~(v in A(k)), abs(X(n, v) - Z(v)) < e)) for v in a) for n in nat) for N in nat)) for e in real) = au(k)
            for e in real:
                if 0 < e:
                    ep: 0 < e
                    ux = au_k(e)
                    near: any(all(all(implies(N <= n, implies(~(v in A(k)), abs(X(n, v) - Z(v)) < e)) for v in a) for n in nat) for N in nat) = by(ux, ep)
                    N, hN = choose(near)
                    for n in nat:
                        if N <= n:
                            ge: N <= n
                            r0: abs(X(n, w) - Z(w)) < e = by(hN, ge, hk)
                        r: implies(N <= n, abs(X(n, w) - Z(w)) < e) = auto(r0)
                    al2: all(implies(N <= n, abs(X(n, w) - Z(w)) < e) for n in nat) = auto(r)
                    ex2: any(all(implies(N <= n, abs(X(n, w) - Z(w)) < e) for n in nat) for N in nat) = by(al2, witness=N)
            all_e: all(implies(0 < e, any(all(implies(N <= n, abs(X(n, w) - Z(w)) < e) for n in nat) for N in nat)) for e in real) = auto(ex2)
            lim: seq_lim(lambda n: X(n, w), Z(w)) = by(L.seq_lim_def, all_e)
    return L.ae_intro(nd, mz, lim, Q=lambda w: seq_lim(lambda n: X(n, w), Z(w)))


@theorem(theory='convergence_modes')
def riesz_subsequence(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: Fn[a, real]):
    "Convergence in measure gives a subsequence that converges almost uniformly and almost everywhere (Tao, Exercise 1.5.6)."
    h, hc = given(is_measure(D, m), converges_in_measure(D, m, X, Z))
    show(any(all(r(k) < r(Suc(k)) for k in nat) and (converges_almost_uniformly(D, m, lambda k: X(r(k)), Z) and almost_everywhere(D, m, lambda w: seq_lim(lambda k: X(r(k), w), Z(w)))) for r in natfuns))
    d = L.converges_in_measure_def(hc)
    rvs: all(random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) for n in nat) = L.conjD1(d)
    rest = L.conjD2(d)

    def P(k: nat, n: nat) -> bool:
        return ({w for w in a if power(real(1) / 2, k) <= abs(X(n, w) - Z(w))} in D) and (m({w for w in a if power(real(1) / 2, k) <= abs(X(n, w) - Z(w))}) <= power(real(1) / 2, k))

    for k in nat:
        hp = L.banach_half_powers(n=k)
        p: 0 < power(real(1) / 2, k) = L.conjD1(hp)
        rx = rest(power(real(1) / 2, k))
        both: any(all(implies(N <= n, {w for w in a if power(real(1) / 2, k) <= abs(X(n, w) - Z(w))} in D) for n in nat) for N in nat) and seq_lim(lambda n: m({w for w in a if power(real(1) / 2, k) <= abs(X(n, w) - Z(w))}), 0) = by(rx, p)
        N1, h1 = choose(L.conjD1(both))
        sl = L.seq_lim_def(L.conjD2(both))
        near: any(all(implies(N <= n, abs(m({w for w in a if power(real(1) / 2, k) <= abs(X(n, w) - Z(w))}) - 0) < power(real(1) / 2, k)) for n in nat) for N in nat) = by(sl, p)
        N2, h2 = choose(near)
        for n in nat:
            if N1 + N2 <= n:
                ge: N1 + N2 <= n
                g1: N1 <= n = by(arith, ge)
                g2: N2 <= n = by(arith, ge)
                md: {w for w in a if power(real(1) / 2, k) <= abs(X(n, w) - Z(w))} in D = by(h1, g1)
                ab: abs(m({w for w in a if power(real(1) / 2, k) <= abs(X(n, w) - Z(w))}) - 0) < power(real(1) / 2, k) = by(h2, g2)
                le: m({w for w in a if power(real(1) / 2, k) <= abs(X(n, w) - Z(w))}) <= power(real(1) / 2, k) = by(arith, ab)
                pr: P(k, n) = L.conjI(md, le)
            r: implies(N1 + N2 <= n, P(k, n)) = auto(pr)
        al: all(implies(N1 + N2 <= n, P(k, n)) for n in nat) = auto(r)
        ex: any(all(implies(N <= n, P(k, n)) for n in nat) for N in nat) = by(al, witness=N1 + N2)
    exs: all(any(all(implies(N <= n, P(k, n)) for n in nat) for N in nat) for k in nat) = auto(ex)
    ch: any(all(r(k) < r(Suc(k)) and P(k, r(k)) for k in nat) for r in natfuns) = modes_increasing_choice(exs, P=Fn[nat, nat, bool](lambda k, n: ({w for w in a if power(real(1) / 2, k) <= abs(X(n, w) - Z(w))} in D) and (m({w for w in a if power(real(1) / 2, k) <= abs(X(n, w) - Z(w))}) <= power(real(1) / 2, k))))
    r, hr = choose(ch)
    for k in nat:
        both: (r(k) < r(Suc(k))) and P(k, r(k)) = hr
        inc: r(k) < r(Suc(k)) = L.conjD1(both)
        pk: P(k, r(k)) = L.conjD2(both)
        md: {w for w in a if power(real(1) / 2, k) <= abs(X(r(k), w) - Z(w))} in D = L.conjD1(pk)
        le: m({w for w in a if power(real(1) / 2, k) <= abs(X(r(k), w) - Z(w))}) <= power(real(1) / 2, k) = L.conjD2(pk)
        rk: random_var(measurable_sets(D), lambda w: X(r(k), w) - Z(w)) = rvs(r(k))
    incs: all(r(k) < r(Suc(k)) for k in nat) = auto(inc)
    mds: all({w for w in a if power(real(1) / 2, k) <= abs(X(r(k), w) - Z(w))} in D for k in nat) = auto(md)
    les: all(m({w for w in a if power(real(1) / 2, k) <= abs(X(r(k), w) - Z(w))}) <= power(real(1) / 2, k) for k in nat) = auto(le)
    rks: all(random_var(measurable_sets(D), lambda w: X(r(k), w) - Z(w)) for k in nat) = auto(rk)

    def Xr(k: nat):
        return X(r(k))

    au: converges_almost_uniformly(D, m, Xr, Z) = modes_au_of_fast(h, rks, mds, les)
    ae: almost_everywhere(D, m, lambda w: seq_lim(lambda k: Xr(k, w), Z(w))) = modes_au_ae(h, au)
    res = L.conjI(incs, L.conjI(au, ae))
    return by(res, witness=lambda k: r(k))


@theorem(theory='convergence_modes')
def egorov(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: Fn[a, real], E: Set[a]):
    "Egorov: on a set of finite measure convergence almost everywhere is almost uniform (Tao, Theorem 1.3.26, Exercise 1.5.4)."
    h, ED, rvs, off, hae = given(is_measure(D, m), E in D, all(random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) for n in nat),
        all(implies(~(w in E), X(n, w) == Z(w)) for w in a for n in nat), almost_everywhere(D, m, lambda w: seq_lim(lambda n: X(n, w), Z(w))))
    show(converges_almost_uniformly(D, m, X, Z))
    ex0: any((N in D) and (m(N) == 0) and all(implies(~(w in N), seq_lim(lambda n: X(n, w), Z(w))) for w in a) for N in sets) = L.almost_everywhere_def(hae)
    N0, hN0 = choose(ex0)
    ND: N0 in D = L.conjD1(hN0)
    Nz: m(N0) == 0 = L.conjD1(L.conjD2(hN0))
    conv = L.conjD2(L.conjD2(hN0))

    def Y(n: nat, w: a):
        return X(n, w) - Z(w)

    def S(k: nat, n: nat, i: nat):
        return {w for w in a if power(real(1) / 2, k) <= abs(Y(n + i, w))}

    def B(k: nat, n: nat):
        return {w for w in a if any(w in S(k, n, i) for i in nat)}

    for k in nat:
        hp = L.banach_half_powers(n=k)
        p: 0 < power(real(1) / 2, k) = L.conjD1(hp)
        for n in nat:
            for i in nat:
                rv: random_var(measurable_sets(D), lambda w: Y(n + i, w)) = rvs(n + i)
                for w in a:
                    if power(real(1) / 2, k) <= abs(Y(n + i, w)):
                        big: power(real(1) / 2, k) <= abs(Y(n + i, w))
                        if ~(w in E):
                            o: ~(w in E)
                            q: X(n + i, w) == Z(w) = by(off, o)
                            z: Y(n + i, w) == 0 = by(arith, q)
                            f: False = by(arith, z, big, p)
                        inE: w in E = by(auto, f)
                    s0: implies(power(real(1) / 2, k) <= abs(Y(n + i, w)), w in E) = auto(inE)
                    c: (w in S(k, n, i)) == (power(real(1) / 2, k) <= abs(Y(n + i, w))) = L.member_collect
                    s1: implies(w in S(k, n, i), w in E) = by(blast, c, s0)
                sa: all(implies(power(real(1) / 2, k) <= abs(Y(n + i, w)), w in E) for w in a) = auto(s0)
                sd: S(k, n, i) in D = modes_level_in(h, rv, ED, sa)
                sb: all(implies(w in S(k, n, i), w in E) for w in a) = auto(s1)
            sds: all(S(k, n, i) in D for i in nat) = auto(sd)
            sbs: all(all(implies(w in S(k, n, i), w in E) for w in a) for i in nat) = auto(sb)
            bd: B(k, n) in D = L.measure_bounded_union(h, sds, ED, sbs)
            for w in a:
                cb: (w in B(k, n)) == any(w in S(k, n, i) for i in nat) = L.member_collect
                if w in B(k, n):
                    wb: w in B(k, n)
                    ex1: any(w in S(k, n, i) for i in nat) = by(cb, wb)
                    i, hi = choose(ex1)
                    r: w in E = by(sb(i), hi)
                sub: implies(w in B(k, n), w in E) = auto(r)
            subE: all(implies(w in B(k, n), w in E) for w in a) = auto(sub)

        def T(n: nat):
            return diff(E, B(k, n))

        U = {w for w in a if any(w in T(n) for n in nat)}
        for n in nat:
            td: T(n) in D = L.measure_diff(h, ED, bd(n))
            for w in a:
                c1: (w in diff(E, B(k, n))) == ((w in E) & ~(w in B(k, n))) = L.member_diff
                c2: (w in diff(E, B(k, Suc(n)))) == ((w in E) & ~(w in B(k, Suc(n)))) = L.member_diff
                c3: (w in B(k, n)) == any(w in S(k, n, i) for i in nat) = L.member_collect
                c4: (w in B(k, Suc(n))) == any(w in S(k, Suc(n), i) for i in nat) = L.member_collect
                if w in B(k, Suc(n)):
                    wb: w in B(k, Suc(n))
                    ex1: any(w in S(k, Suc(n), i) for i in nat) = by(c4, wb)
                    i, hi = choose(ex1)
                    d1: (w in S(k, Suc(n), i)) == (power(real(1) / 2, k) <= abs(Y(Suc(n) + i, w))) = L.member_collect
                    d2: (w in S(k, n, Suc(i))) == (power(real(1) / 2, k) <= abs(Y(n + Suc(i), w))) = L.member_collect
                    e1: n + Suc(i) == Suc(n) + i = by(arith)
                    y1: power(real(1) / 2, k) <= abs(Y(Suc(n) + i, w)) = by(d1, hi)
                    y2: power(real(1) / 2, k) <= abs(Y(n + Suc(i), w)) = by(e1, y1)
                    y3: w in S(k, n, Suc(i)) = by(d2, y2)
                    ex2: any(w in S(k, n, j) for j in nat) = by(y3, witness=Suc(i))
                    r: w in B(k, n) = by(c3, ex2)
                dec: implies(w in B(k, Suc(n)), w in B(k, n)) = auto(r)
                up: implies(w in T(n), w in T(Suc(n))) = by(blast, c1, c2, dec)
        tds: all(T(n) in D for n in nat) = auto(td)
        ups: all(all(implies(w in T(n), w in T(Suc(n))) for w in a) for n in nat) = auto(up)
        for n in nat:
            for w in a:
                c1: (w in diff(E, B(k, n))) == ((w in E) & ~(w in B(k, n))) = L.member_diff
                ss: implies(w in T(n), w in E) = by(blast, c1)
            sse: all(implies(w in T(n), w in E) for w in a) = auto(ss)
            tm: m(T(n)) <= m(E) = L.measure_mono(h, tds(n), ED, sse)
        tms: all(m(T(n)) <= m(E) for n in nat) = auto(tm)
        for w in a:
            cu: (w in U) == any(w in T(n) for n in nat) = L.member_collect
        ueq: all((w in U) == any(w in T(n) for n in nat) for w in a) = auto(cu)
        res = L.measure_continuity_increasing(h, tds, ups, tms, ueq)
        UD: U in D = L.conjD1(res)
        lim: seq_lim(lambda n: m(T(n)), m(U)) = L.conjD2(res)
        dn: diff(E, N0) in D = L.measure_diff(h, ED, ND)
        for w in a:
            c1: (w in diff(E, N0)) == ((w in E) & ~(w in N0)) = L.member_diff
            if w in diff(E, N0):
                wd: w in diff(E, N0)
                wE: w in E = by(blast, c1, wd)
                wN: ~(w in N0) = by(blast, c1, wd)
                sl: seq_lim(lambda n: X(n, w), Z(w)) = by(conv, wN)
                ul = L.seq_lim_def(sl)
                ux = ul(power(real(1) / 2, k))
                near: any(all(implies(N <= n, abs(X(n, w) - Z(w)) < power(real(1) / 2, k)) for n in nat) for N in nat) = by(ux, p)
                N, hN = choose(near)
                c2: (w in diff(E, B(k, N))) == ((w in E) & ~(w in B(k, N))) = L.member_diff
                c3: (w in B(k, N)) == any(w in S(k, N, i) for i in nat) = L.member_collect
                if w in B(k, N):
                    wb: w in B(k, N)
                    ex1: any(w in S(k, N, i) for i in nat) = by(c3, wb)
                    i, hi = choose(ex1)
                    d1: (w in S(k, N, i)) == (power(real(1) / 2, k) <= abs(Y(N + i, w))) = L.member_collect
                    y1: power(real(1) / 2, k) <= abs(Y(N + i, w)) = by(d1, hi)
                    ge: N <= N + i = by(arith)
                    y2: abs(X(N + i, w) - Z(w)) < power(real(1) / 2, k) = by(hN, ge)
                    y3: Y(N + i, w) == X(N + i, w) - Z(w) = auto
                    f: False = linarith(y1, y2, y3)
                nb: ~(w in B(k, N)) = by(auto, f)
                it: w in T(N) = by(blast, c2, wE, nb)
                ex3: any(w in T(n) for n in nat) = by(it, witness=N)
                cu2: (w in U) == any(w in T(n) for n in nat) = L.member_collect
                r: w in U = by(cu2, ex3)
            s: implies(w in diff(E, N0), w in U) = auto(r)
        s2: all(implies(w in diff(E, N0), w in U) for w in a) = auto(s)
        le1: m(diff(E, N0)) <= m(U) = L.measure_mono(h, dn, UD, s2)
        nn: N0 & E in D = L.measure_inter(h, ND, ED)
        for w in a:
            i1: (w in N0 & E) == ((w in N0) & (w in E)) = L.member_inter_iff
            c1: (w in diff(E, N0)) == ((w in E) & ~(w in N0)) = L.member_diff
            u1: (w in E) == ((w in N0 & E) | (w in diff(E, N0))) = by(blast, i1, c1)
            u2: implies(w in N0 & E, w in N0) = by(blast, i1)
            u3: implies((w in N0 & E) & (w in diff(E, N0)), False) = by(blast, i1, c1)
        u1s: all((w in E) == ((w in N0 & E) | (w in diff(E, N0))) for w in a) = auto(u1)
        u3s: all(~((w in N0 & E) & (w in diff(E, N0))) for w in a) = by(blast, u3)
        two = L.measure_two(h, nn, dn, u3s, u1s)
        me: m(E) == m(N0 & E) + m(diff(E, N0)) = L.conjD2(two)
        u2s: all(implies(w in N0 & E, w in N0) for w in a) = auto(u2)
        le2: m(N0 & E) <= m(N0) = L.measure_mono(h, nn, ND, u2s)
        full: m(E) <= m(U) = linarith(me, le1, le2, Nz)
        for e in real:
            if 0 < e:
                ep: 0 < e
                ul = L.seq_lim_def(lim)
                ux = ul(e)
                near: any(all(implies(N <= n, abs(m(T(n)) - m(U)) < e) for n in nat) for N in nat) = by(ux, ep)
                N, hN = choose(near)
                ge: N <= N = by(arith)
                y: abs(m(T(N)) - m(U)) < e = by(hN, ge)
                for w in a:
                    c1: (w in diff(E, B(k, N))) == ((w in E) & ~(w in B(k, N))) = L.member_diff
                    d1: (w in E) == ((w in B(k, N)) | (w in T(N))) = by(blast, c1, subE(N))
                    d2: ~((w in B(k, N)) & (w in T(N))) = by(blast, c1)
                d1s: all((w in E) == ((w in B(k, N)) | (w in T(N))) for w in a) = auto(d1)
                d2s: all(~((w in B(k, N)) & (w in T(N))) for w in a) = auto(d2)
                two2 = L.measure_two(h, bd(N), tds(N), d2s, d1s)
                me2: m(E) == m(B(k, N)) + m(T(N)) = L.conjD2(two2)
                sm: m(B(k, N)) <= e = by(arith, me2, y, full)
                ex4: any(m(B(k, n)) <= e for n in nat) = by(sm, witness=N)
        small: all(implies(0 < e, any(m(B(k, n)) <= e for n in nat)) for e in real) = auto(ex4)
    for e in real:
        if 0 < e:
            ep: 0 < e
            for k in nat:
                hp = L.banach_half_powers(n=k)
                p: 0 < power(real(1) / 2, k) = L.conjD1(hp)
                t: 0 < e / 2 * power(real(1) / 2, k) = by(arith, p, ep)
                ex5: any(m(B(k, n)) <= e / 2 * power(real(1) / 2, k) for n in nat) = by(small, t)
            exs: all(any(m(B(k, n)) <= e / 2 * power(real(1) / 2, k) for n in nat) for k in nat) = auto(ex5)
            sk: any(all(m(B(k, r(k))) <= e / 2 * power(real(1) / 2, k) for k in nat) for r in natfuns) = by(L.skolem_thm, exs)
            r, hr = choose(sk)

            def C(k: nat):
                return B(k, r(k))

            for k in nat:
                cd: C(k) in D = bd(k, r(k))
                cm: m(C(k)) <= e / 2 * power(real(1) / 2, k) = hr
            cds: all(C(k) in D for k in nat) = auto(cd)
            cms: all(m(C(k)) <= e / 2 * power(real(1) / 2, k) for k in nat) = auto(cm)
            for n in nat:
                a1: psum(lambda k: m(C(k)), n) <= psum(lambda k: e / 2 * power(real(1) / 2, k), n) = L.psum_mono(cms)
                a2: psum(lambda k: e / 2 * power(real(1) / 2, k), n) == e / 2 * psum(lambda k: power(real(1) / 2, k), n) = L.psum_scale
                a3: psum(lambda k: power(real(1) / 2, 0 + k), n) == 2 * power(real(1) / 2, 0) - 2 * power(real(1) / 2, 0 + n) = modes_geo_tail(K=0, n=n)
                for k in nat:
                    z: 0 + k == k = by(arith)
                    y: power(real(1) / 2, 0 + k) == power(real(1) / 2, k) = by(z)
                a4: Fn[nat, real](lambda k: power(real(1) / 2, 0 + k)) == Fn[nat, real](lambda k: power(real(1) / 2, k)) = L.extension(y)
                a5: psum(lambda k: power(real(1) / 2, k), n) == 2 * power(real(1) / 2, 0) - 2 * power(real(1) / 2, 0 + n) = by(a4, a3)
                p0: power(real(1) / 2, 0) == 1 = L.real_nat_power_def_1
                hp = L.banach_half_powers(n=0 + n)
                pn: 0 < power(real(1) / 2, 0 + n) = L.conjD1(hp)
                a6: psum(lambda k: power(real(1) / 2, k), n) <= 2 = linarith(a5, p0, pn)
                a7: e / 2 * psum(lambda k: power(real(1) / 2, k), n) <= e = by(arith, a6, ep)
                a8: psum(lambda k: m(C(k)), n) <= e = linarith(a1, a2, a7)
            tot: all(psum(lambda k: m(C(k)), n) <= e for n in nat) = auto(a8)
            ub = modes_union_bound(h, cds, tot)
            A = {w for w in a if any(w in C(k) for k in nat)}
            AD: A in D = L.conjD1(ub)
            mA: m(A) <= e = L.conjD2(ub)
            for d in real:
                if 0 < d:
                    dp: 0 < d
                    hs = modes_half_small(dp)
                    J, hJ = choose(hs)
                    for n in nat:
                        for w in a:
                            if r(J) <= n:
                                ge: r(J) <= n
                                if ~(w in A):
                                    out: ~(w in A)
                                    ca: (w in A) == any(w in C(k) for k in nat) = L.member_collect
                                    cc: (w in B(J, r(J))) == any(w in S(J, r(J), i) for i in nat) = L.member_collect
                                    d1: (w in S(J, r(J), n - r(J))) == (power(real(1) / 2, J) <= abs(Y(r(J) + (n - r(J)), w))) = L.member_collect
                                    e2: r(J) + (n - r(J)) == n = by(arith, ge)
                                    if power(real(1) / 2, J) <= abs(Y(n, w)):
                                        big: power(real(1) / 2, J) <= abs(Y(n, w))
                                        b2: power(real(1) / 2, J) <= abs(Y(r(J) + (n - r(J)), w)) = by(e2, big)
                                        b3: w in S(J, r(J), n - r(J)) = by(d1, b2)
                                        b4: any(w in S(J, r(J), i) for i in nat) = by(b3, witness=n - r(J))
                                        b5: w in C(J) = by(cc, b4)
                                        b6: any(w in C(k) for k in nat) = by(b5, witness=J)
                                        b7: w in A = by(ca, b6)
                                        f: False = by(taut, b7, out)
                                        r0: abs(Y(n, w)) < power(real(1) / 2, J) = by(auto, f)
                                    else:
                                        nb: ~(power(real(1) / 2, J) <= abs(Y(n, w)))
                                        r0: abs(Y(n, w)) < power(real(1) / 2, J) = linarith(nb)
                                    y: Y(n, w) == X(n, w) - Z(w) = auto
                                    r1: abs(X(n, w) - Z(w)) < d = linarith(y, r0, hJ)
                            r2: implies(r(J) <= n, implies(~(w in A), abs(X(n, w) - Z(w)) < d)) = auto(r1)
                    al: all(all(implies(r(J) <= n, implies(~(w in A), abs(X(n, w) - Z(w)) < d)) for w in a) for n in nat) = auto(r2)
                    ex2: any(all(all(implies(N <= n, implies(~(w in A), abs(X(n, w) - Z(w)) < d)) for w in a) for n in nat) for N in nat) = by(al, witness=r(J))
            un: all(implies(0 < d, any(all(all(implies(N <= n, implies(~(w in A), abs(X(n, w) - Z(w)) < d)) for w in a) for n in nat) for N in nat)) for d in real) = auto(ex2)
            res = L.conjI(AD, L.conjI(mA, un))
            exa: any((F in D) and (m(F) <= e) and all(implies(0 < d, any(all(all(implies(N <= n, implies(~(w in F), abs(X(n, w) - Z(w)) < d)) for w in a) for n in nat) for N in nat)) for d in real) for F in sets) = by(res, witness=A)
    all_e: all(implies(0 < e, any((F in D) and (m(F) <= e) and all(implies(0 < d, any(all(all(implies(N <= n, implies(~(w in F), abs(X(n, w) - Z(w)) < d)) for w in a) for n in nat) for N in nat)) for d in real) for F in sets)) for e in real) = auto(exa)
    return by(L.converges_almost_uniformly_def, L.conjI(rvs, all_e))


@theorem(theory='convergence_modes')
def modes_ae_in_measure(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: Fn[a, real], E: Set[a]):
    "On a set of finite measure convergence almost everywhere implies convergence in measure."
    h, ED, rvs, off, hae = given(is_measure(D, m), E in D, all(random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) for n in nat),
        all(implies(~(w in E), X(n, w) == Z(w)) for w in a for n in nat), almost_everywhere(D, m, lambda w: seq_lim(lambda n: X(n, w), Z(w))))
    show(converges_in_measure(D, m, X, Z))
    au = egorov(h, ED, rvs, off, hae)
    return modes_au_in_measure(h, au)


@theorem(theory='convergence_modes')
def modes_vec_psum_at(u: "nat ⇒ 'a ⇒ real", n: nat, w: a):
    "The partial sums of functions are taken value by value."
    show(vec_psum(u, n)(w) == psum(lambda j: u(j, w), n))
    match n:
        case 0:
            d: vec_psum(u, 0) == scale(0, u(0)) = L.vec_psum_def_1
            z: scale(0, u(0))(w) == 0 = L.vec_zero_at
            p: psum(lambda j: u(j, w), 0) == 0 = L.psum_def_1
            r: vec_psum(u, 0)(w) == psum(lambda j: u(j, w), 0) = by(d, z, p)
            return by(r)
        case Suc(k):
            ih: vec_psum(u, k)(w) == psum(lambda j: u(j, w), k) = modes_vec_psum_at(u=u, n=k, w=w)
            d: vec_psum(u, Suc(k)) == vec_psum(u, k) + u(k) = L.vec_psum_def_2
            z: (vec_psum(u, k) + u(k))(w) == vec_psum(u, k)(w) + u(k, w) = L.vec_plus_at
            p: psum(lambda j: u(j, w), Suc(k)) == psum(lambda j: u(j, w), k) + u(k, w) = L.psum_def_2
            r: vec_psum(u, Suc(k))(w) == psum(lambda j: u(j, w), Suc(k)) = by(d, z, ih, p)
            e1: Suc(k) == k + 1 = by(arith)
            return by(e1, r)


@theorem(theory='convergence_modes')
def modes_vec_psum_real(u: "nat ⇒ real", n: nat):
    "On the real numbers the two partial sums agree."
    show(vec_psum(u, n) == psum(u, n))
    match n:
        case 0:
            d: vec_psum(u, 0) == scale(0, u(0)) = L.vec_psum_def_1
            z: scale(real(0), u(0)) == 0 * u(0) = L.real_scale_def
            z2: 0 * u(0) == 0 = ring
            p: psum(u, 0) == 0 = L.psum_def_1
            r: vec_psum(u, 0) == psum(u, 0) = by(d, z, z2, p)
            return by(r)
        case Suc(k):
            ih: vec_psum(u, k) == psum(u, k) = modes_vec_psum_real(u=u, n=k)
            d: vec_psum(u, Suc(k)) == vec_psum(u, k) + u(k) = L.vec_psum_def_2
            p: psum(u, Suc(k)) == psum(u, k) + u(k) = L.psum_def_2
            r: vec_psum(u, Suc(k)) == psum(u, Suc(k)) = by(d, ih, p)
            e1: Suc(k) == k + 1 = by(arith)
            return by(e1, r)


@theorem(theory='convergence_modes')
def modes_abs_psum(u: "nat ⇒ real", n: nat):
    "The size of a partial sum is at most the partial sum of the sizes."
    show(abs(psum(u, n)) <= psum(lambda j: abs(u(j)), n))
    match n:
        case 0:
            p0: psum(u, 0) == 0 = L.psum_def_1
            q0: psum(lambda j: abs(u(j)), 0) == 0 = L.psum_def_1
            le: abs(psum(u, 0)) <= psum(lambda j: abs(u(j)), 0) = by(arith, p0, q0)
            return by(le)
        case Suc(k):
            ih: abs(psum(u, k)) <= psum(lambda j: abs(u(j)), k) = modes_abs_psum(u=u, n=k)
            a1: psum(u, Suc(k)) == psum(u, k) + u(k) = L.psum_def_2
            a2: psum(lambda j: abs(u(j)), Suc(k)) == psum(lambda j: abs(u(j)), k) + abs(u(k)) = L.psum_def_2
            le: abs(psum(u, Suc(k))) <= psum(lambda j: abs(u(j)), Suc(k)) = by(arith, a1, a2, ih)
            e1: Suc(k) == k + 1 = by(arith)
            return by(e1, le)


@theorem(theory='convergence_modes')
def is_banach_l1_space(D: Set[Set[a]], m: "'a set ⇒ real"):
    "The integrable functions with the integral of the absolute value form a Banach space."
    h = given(is_measure(D, m))
    show(is_banach(l1_space(D, m)))
    sv = L.is_nspace_l1_space(h)
    for u in seqs:
        if all(u(i) in nset(l1_space(D, m)) for i in nat):
            um: all(u(i) in nset(l1_space(D, m)) for i in nat)
            if any(all(vec_psum(lambda j: nnorm(l1_space(D, m), u(j)), n) <= B for n in nat) for B in real):
                hb: any(all(vec_psum(lambda j: nnorm(l1_space(D, m), u(j)), n) <= B for n in nat) for B in real)
                B, hB = choose(hb)
                for n in nat:
                    ui: u(n) in nset(l1_space(D, m)) = um
                    ex1: any(has_lebesgue_integral(D, m, u(n), r) for r in real) = by(L.measure_l1_mem, ui)
                    r0, hr = choose(ex1)
                    ab = L.lebesgue_integral_abs(hr)
                    s0, hs = choose(ab)
                    ha: has_lebesgue_integral(D, m, lambda w: abs(u(n, w)), s0) = L.conjD1(hs)
                    nm: nnorm(l1_space(D, m), u(n)) == s0 = L.measure_l1_norm(ha)
                    ha2: has_lebesgue_integral(D, m, lambda w: abs(u(n, w)), nnorm(l1_space(D, m), u(n))) = by(nm, ha)
                    both: any(has_lebesgue_integral(D, m, u(n), r) and has_lebesgue_integral(D, m, lambda w: abs(u(n, w)), nnorm(l1_space(D, m), u(n))) for r in real) = by(L.conjI(hr, ha2), witness=r0)
                exs: all(any(has_lebesgue_integral(D, m, u(n), r) and has_lebesgue_integral(D, m, lambda w: abs(u(n, w)), nnorm(l1_space(D, m), u(n))) for r in real) for n in nat) = auto(both)
                sk: any(all(has_lebesgue_integral(D, m, u(n), p(n)) and has_lebesgue_integral(D, m, lambda w: abs(u(n, w)), nnorm(l1_space(D, m), u(n))) for n in nat) for p in coeffs) = by(L.skolem_thm, exs)
                p, hp = choose(sk)

                def q(n: nat):
                    return nnorm(l1_space(D, m), u(n))

                def v(n: nat, w: a):
                    return abs(u(n, w))

                for n in nat:
                    pn: has_lebesgue_integral(D, m, u(n), p(n)) = L.conjD1(hp(n))
                    qn: has_lebesgue_integral(D, m, lambda w: abs(u(n, w)), q(n)) = L.conjD2(hp(n))
                    vn: has_lebesgue_integral(D, m, v(n), q(n)) = by(qn)
                    for w in a:
                        eabs: abs(v(n, w)) == abs(u(n, w)) = by(L.real_abs_abs)
                    e2: Fn[a, real](lambda w: abs(v(n, w))) == Fn[a, real](lambda w: abs(u(n, w))) = L.extension(eabs)
                    wn: has_lebesgue_integral(D, m, lambda w: abs(v(n, w)), q(n)) = by(e2, qn)
                pns: all(has_lebesgue_integral(D, m, u(n), p(n)) for n in nat) = auto(pn)
                qns: all(has_lebesgue_integral(D, m, lambda w: abs(u(n, w)), q(n)) for n in nat) = auto(qn)
                vns: all(has_lebesgue_integral(D, m, v(n), q(n)) for n in nat) = auto(vn)
                wns: all(has_lebesgue_integral(D, m, lambda w: abs(v(n, w)), q(n)) for n in nat) = auto(wn)
                for k in nat:
                    b1: vec_psum(q, k) <= B = by(hB(k))
                    b2: vec_psum(q, k) == psum(q, k) = modes_vec_psum_real(u=q, n=k)
                    b3: psum(q, k) <= B = linarith(b1, b2)
                bds: all(psum(q, k) <= B for k in nat) = auto(b3)
                r1 = L.lebesgue_integral_series(h, pns, qns, bds)
                Z, hZ = choose(r1)
                z, hz = choose(hZ)
                r2 = L.lebesgue_integral_series(h, vns, wns, bds)
                G, hG = choose(r2)
                g, hg = choose(hG)
                zi: has_lebesgue_integral(D, m, Z, z) = L.conjD1(hz)
                gi: has_lebesgue_integral(D, m, G, g) = L.conjD1(hg)
                zae = L.conjD1(L.conjD2(hz))
                gae = L.conjD1(L.conjD2(hg))

                def Sn(k: nat, w: a):
                    return psum(lambda j: u(j, w), k)

                for k in nat:
                    si: has_lebesgue_integral(D, m, lambda w: psum(lambda j: u(j, w), k), psum(p, k)) = L.ae_psum_integral(h, pns)
                    sj: has_lebesgue_integral(D, m, Sn(k), psum(p, k)) = by(si)
                sis: all(has_lebesgue_integral(D, m, Sn(k), psum(p, k)) for k in nat) = auto(sj)
                for k in nat:
                    for w in a:
                        if seq_lim(lambda i: psum(lambda j: abs(u(j, w)), i), G(w)) and any(all(psum(lambda j: abs(abs(u(j, w))), i) <= c for i in nat) for c in real):
                            both: seq_lim(lambda i: psum(lambda j: abs(u(j, w)), i), G(w)) and any(all(psum(lambda j: abs(abs(u(j, w))), i) <= c for i in nat) for c in real)
                            gl: seq_lim(lambda i: psum(lambda j: abs(u(j, w)), i), G(w)) = L.conjD1(both)
                            for i in nat:
                                a1: psum(lambda j: abs(u(j, w)), Suc(i)) == psum(lambda j: abs(u(j, w)), i) + abs(u(i, w)) = L.psum_def_2
                                a2: 0 <= abs(u(i, w)) = L.real_abs_pos
                                up: psum(lambda j: abs(u(j, w)), i) <= psum(lambda j: abs(u(j, w)), Suc(i)) = by(arith, a1, a2)
                            ups: all(psum(lambda j: abs(u(j, w)), i) <= psum(lambda j: abs(u(j, w)), Suc(i)) for i in nat) = auto(up)
                            le: psum(lambda j: abs(u(j, w)), k) <= G(w) = L.ae_increasing_le(ups, gl, u=Fn[nat, real](lambda i: psum(lambda j: abs(u(j, w)), i)))
                            ab: abs(psum(lambda j: u(j, w), k)) <= psum(lambda j: abs(u(j, w)), k) = modes_abs_psum(u=Fn[nat, real](lambda j: u(j, w)), n=k)
                            r0: abs(Sn(k, w)) <= G(w) = by(linarith, ab, le)
                        q: implies(seq_lim(lambda i: psum(lambda j: abs(u(j, w)), i), G(w)) and any(all(psum(lambda j: abs(abs(u(j, w))), i) <= c for i in nat) for c in real), abs(Sn(k, w)) <= G(w)) = auto(r0)
                    qs: all(implies(seq_lim(lambda i: psum(lambda j: abs(u(j, w)), i), G(w)) and any(all(psum(lambda j: abs(abs(u(j, w))), i) <= c for i in nat) for c in real), abs(Sn(k, w)) <= G(w)) for w in a) = auto(q)
                    dae: almost_everywhere(D, m, lambda w: abs(Sn(k, w)) <= G(w)) = L.ae_mono(gae, qs)
                daes: all(almost_everywhere(D, m, lambda w: abs(Sn(k, w)) <= G(w)) for k in nat) = auto(dae)
                for w in a:
                    if seq_lim(lambda i: psum(lambda j: u(j, w), i), Z(w)) and any(all(psum(lambda j: abs(u(j, w)), i) <= c for i in nat) for c in real):
                        bothz: seq_lim(lambda i: psum(lambda j: u(j, w), i), Z(w)) and any(all(psum(lambda j: abs(u(j, w)), i) <= c for i in nat) for c in real)
                        zl: seq_lim(lambda i: psum(lambda j: u(j, w), i), Z(w)) = L.conjD1(bothz)
                        r1a: seq_lim(lambda k: Sn(k, w), Z(w)) = by(zl)
                    q2: implies(seq_lim(lambda i: psum(lambda j: u(j, w), i), Z(w)) and any(all(psum(lambda j: abs(u(j, w)), i) <= c for i in nat) for c in real), seq_lim(lambda k: Sn(k, w), Z(w))) = auto(r1a)
                q2s: all(implies(seq_lim(lambda i: psum(lambda j: u(j, w), i), Z(w)) and any(all(psum(lambda j: abs(u(j, w)), i) <= c for i in nat) for c in real), seq_lim(lambda k: Sn(k, w), Z(w))) for w in a) = auto(q2)
                lae: almost_everywhere(D, m, lambda w: seq_lim(lambda k: Sn(k, w), Z(w))) = L.ae_mono(zae, q2s)
                zrv: random_var(measurable_sets(D), Z) = L.random_var_measurable_sets(zi)
                dc = L.dominated_convergence_ae(sis, gi, daes, lae, zrv)
                z2, hz2 = choose(dc)
                lim0 = L.conjD2(L.conjD2(hz2))
                gs, hgs = choose(lim0)
                diffs = L.conjD1(hgs)
                dlim = L.conjD2(hgs)
                zex: any(has_lebesgue_integral(D, m, Z, r) for r in real) = by(zi, witness=z)
                Zm: Z in nset(l1_space(D, m)) = by(L.measure_l1_mem, zex)
                for k in nat:
                    dk: has_lebesgue_integral(D, m, lambda w: abs(Sn(k, w) - Z(w)), gs(k)) = diffs(k)
                    for w in a:
                        v1: vec_psum(u, k)(w) == psum(lambda j: u(j, w), k) = modes_vec_psum_at(u=u, n=k, w=w)
                        v2: (vec_psum(u, k) - Z)(w) == vec_psum(u, k)(w) - Z(w) = L.vec_minus_at
                        v3: abs(Sn(k, w) - Z(w)) == abs((vec_psum(u, k) - Z)(w)) = by(v1, v2)
                    v4: Fn[a, real](lambda w: abs(Sn(k, w) - Z(w))) == Fn[a, real](lambda w: abs((vec_psum(u, k) - Z)(w))) = L.extension(v3)
                    dk2: has_lebesgue_integral(D, m, lambda w: abs((vec_psum(u, k) - Z)(w)), gs(k)) = by(v4, dk)
                    nk: nnorm(l1_space(D, m), vec_psum(u, k) - Z) == gs(k) = L.measure_l1_norm(dk2)
                    sumin: vec_psum(u, k) in nset(l1_space(D, m)) = L.banach_vec_psum_in(sv, um)
                vin: all(vec_psum(u, k) in nset(l1_space(D, m)) for k in nat) = auto(sumin)
                for e in real:
                    if 0 < e:
                        ep: 0 < e
                        ul = L.seq_lim_def(dlim)
                        ux = ul(e)
                        near: any(all(implies(N <= k, abs(gs(k) - 0) < e) for k in nat) for N in nat) = by(ux, ep)
                        N, hN = choose(near)
                        for k in nat:
                            if N <= k:
                                ge: N <= k
                                y: abs(gs(k) - 0) < e = by(hN, ge)
                                y2: gs(k) < e = by(arith, y)
                                r3: nnorm(l1_space(D, m), vec_psum(u, k) - Z) < e = by(nk, y2)
                            r4: implies(N <= k, nnorm(l1_space(D, m), vec_psum(u, k) - Z) < e) = auto(r3)
                        al: all(implies(N <= k, nnorm(l1_space(D, m), vec_psum(u, k) - Z) < e) for k in nat) = auto(r4)
                        ex6: any(all(implies(N <= k, nnorm(l1_space(D, m), vec_psum(u, k) - Z) < e) for k in nat) for N in nat) = by(al, witness=N)
                near2: all(implies(0 < e, any(all(implies(N <= k, nnorm(l1_space(D, m), vec_psum(u, k) - Z) < e) for k in nat) for N in nat)) for e in real) = auto(ex6)
                eq = L.banach_nlimit_sequentially(sv, vin, Zm)
                nl: nlimit(l1_space(D, m), vec_psum(u), Z, sequentially) = by(eq, near2)
                fin: any((l in nset(l1_space(D, m))) and nlimit(l1_space(D, m), vec_psum(u), l, sequentially) for l in funs) = by(L.conjI(Zm, nl), witness=Z)
            imp1: implies(any(all(vec_psum(lambda j: nnorm(l1_space(D, m), u(j)), n) <= B for n in nat) for B in real), any((l in nset(l1_space(D, m))) and nlimit(l1_space(D, m), vec_psum(u), l, sequentially) for l in funs)) = auto(fin)
        imp2: implies(all(u(i) in nset(l1_space(D, m)) for i in nat), implies(any(all(vec_psum(lambda j: nnorm(l1_space(D, m), u(j)), n) <= B for n in nat) for B in real), any((l in nset(l1_space(D, m))) and nlimit(l1_space(D, m), vec_psum(u), l, sequentially) for l in funs))) = auto(imp1)
    ser: all(implies(all(u(i) in nset(l1_space(D, m)) for i in nat), implies(any(all(vec_psum(lambda j: nnorm(l1_space(D, m), u(j)), n) <= B for n in nat) for B in real), any((l in nset(l1_space(D, m))) and nlimit(l1_space(D, m), vec_psum(u), l, sequentially) for l in funs))) for u in seqs) = auto(imp2)
    bs = L.banach_of_series(sv)
    return by(bs, ser)


@theorem(theory='convergence_modes')
def modes_l1_ae_subsequence(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: Fn[a, real]):
    "A sequence that converges in L1 has a subsequence that converges almost everywhere (Tao, Corollary 1.5.10)."
    h, hc = given(is_measure(D, m), converges_in_l1(D, m, X, Z))
    show(any(all(r(k) < r(Suc(k)) for k in nat) and (converges_almost_uniformly(D, m, lambda k: X(r(k)), Z) and almost_everywhere(D, m, lambda w: seq_lim(lambda k: X(r(k), w), Z(w)))) for r in natfuns))
    cm = modes_l1_in_measure(hc)
    return riesz_subsequence(h, cm)

NEW = [
    ('uniformly_integrable', {'name': 'modes_choice_bound', 'ty': 'thm', 'vars': {'N': 'nat ⇒ nat', 'r': 'nat ⇒ nat', 'k': 'nat'}, 'prop': 'r 0 = N 0 + 1 ⟶ (∀n. r (Suc n) = r n + (N (Suc n) + 1)) ⟶ N k ≤ r k'}),
    ('modes_choice_bound', {'name': 'modes_increasing_choice', 'ty': 'thm', 'vars': {'P': 'nat ⇒ nat ⇒ bool'}, 'prop': '(∀k. ∃N. ∀n. N ≤ n ⟶ P k n) ⟶ (∃r. ∀k. r k < r (Suc k) ∧ P k (r k))'}),
    ('modes_increasing_choice', {'name': 'modes_level_in', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'Y': "'a ⇒ real", 'e': 'real', 'B': "'a set"}, 'prop': ['is_measure D m ', '⟶ random_var (measurable_sets D) Y ', '   ⟶ B ∈ D ⟶ (∀w. e ≤ abs (Y w) ⟶ w ∈ B) ⟶ {w. e ≤ abs (Y w)} ∈ D']}),
    ('modes_level_in', {'name': 'modes_div_lt', 'ty': 'thm', 'vars': {'c': 'real', 'x': 'real', 'y': 'real', 'e': 'real'}, 'prop': '0 < c ⟶ c * x ≤ y ⟶ y < c * e ⟶ x < e'}),
    ('modes_div_lt', {'name': 'modes_l1_in_measure', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real"}, 'prop': 'converges_in_l1 D m X Z ⟶ converges_in_measure D m X Z'}),
    ('modes_l1_in_measure', {'name': 'modes_au_in_measure', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ converges_almost_uniformly D m X Z ⟶ converges_in_measure D m X Z']}),
    ('modes_au_in_measure', {'name': 'modes_nat_nonneg', 'ty': 'thm', 'vars': {'n': 'nat'}, 'prop': '(0::real) ≤ of_nat n'}),
    ('modes_nat_nonneg', {'name': 'modes_half_linear', 'ty': 'thm', 'vars': {'n': 'nat'}, 'prop': '(1 / 2) ^ n * (of_nat n + 1) ≤ 1'}),
    ('modes_half_linear', {'name': 'modes_half_small', 'ty': 'thm', 'vars': {'e': 'real'}, 'prop': '0 < e ⟶ (∃n::nat. (1 / 2) ^ n < e)'}),
    ('modes_half_small', {'name': 'modes_half_le', 'ty': 'thm', 'vars': {'n': 'nat', 'j': 'nat'}, 'prop': '(1 / 2) ^ (n + j) ≤ (1 / 2) ^ n'}),
    ('modes_half_le', {'name': 'modes_geo_tail', 'ty': 'thm', 'vars': {'K': 'nat', 'n': 'nat'}, 'prop': 'psum (λj. (1 / 2) ^ (K + j)) n = 2 * (1 / 2) ^ K - 2 * (1 / 2) ^ (K + n)'}),
    ('modes_geo_tail', {'name': 'modes_union_bound', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'B': "nat ⇒ 'a set", 'b': 'real'}, 'prop': ['is_measure D m ', '⟶ (∀n. B n ∈ D) ', '   ⟶ (∀k. psum (λn. m (B n)) k ≤ b) ⟶ {w. ∃n. w ∈ B n} ∈ D ∧ m ({w. ∃n. w ∈ B n}) ≤ b']}),
    ('modes_union_bound', {'name': 'modes_fast_union', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'Y': "nat ⇒ 'a ⇒ real", 'e': 'real'}, 'prop': ['is_measure D m ', '⟶ (∀k. {w. (1 / 2) ^ k ≤ abs (Y k w)} ∈ D) ', '   ⟶ (∀k. m ({w. (1 / 2) ^ k ≤ abs (Y k w)}) ≤ (1 / 2) ^ k) ', '      ⟶ 0 < e ', '         ⟶ (∃A. A ∈ D ∧ m A ≤ e ∧ (∃K. ∀k. ∀w. K ≤ k ⟶ ¬(w ∈ A) ⟶ abs (Y k w) < (1 / 2) ^ k))']}),
    ('modes_fast_union', {'name': 'modes_au_of_fast', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ (∀n. random_var (measurable_sets D) (λw. X n w - Z w)) ', '   ⟶ (∀k. {w. (1 / 2) ^ k ≤ abs (X k w - Z w)} ∈ D) ', '      ⟶ (∀k. m ({w. (1 / 2) ^ k ≤ abs (X k w - Z w)}) ≤ (1 / 2) ^ k) ', '         ⟶ converges_almost_uniformly D m X Z']}),
    ('modes_au_of_fast', {'name': 'modes_au_ae', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ converges_almost_uniformly D m X Z ', '   ⟶ almost_everywhere D m (λw. seq_lim (λn. X n w) (Z w))']}),
    ('modes_au_ae', {'name': 'riesz_subsequence', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ converges_in_measure D m X Z ', '   ⟶ (∃r. (∀k. r k < r (Suc k)) ∧ ', '         converges_almost_uniformly D m (λk. X (r k)) Z ∧ ', '         almost_everywhere D m (λw. seq_lim (λk. X (r k) w) (Z w)))']}),
    ('riesz_subsequence', {'name': 'egorov', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real", 'E': "'a set"}, 'prop': ['is_measure D m ', '⟶ E ∈ D ', '   ⟶ (∀n. random_var (measurable_sets D) (λw. X n w - Z w)) ', '      ⟶ (∀w. ∀n. ¬(w ∈ E) ⟶ X n w = Z w) ', '         ⟶ almost_everywhere D m (λw. seq_lim (λn. X n w) (Z w)) ', '            ⟶ converges_almost_uniformly D m X Z']}),
    ('egorov', {'name': 'modes_ae_in_measure', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real", 'E': "'a set"}, 'prop': ['is_measure D m ', '⟶ E ∈ D ', '   ⟶ (∀n. random_var (measurable_sets D) (λw. X n w - Z w)) ', '      ⟶ (∀w. ∀n. ¬(w ∈ E) ⟶ X n w = Z w) ', '         ⟶ almost_everywhere D m (λw. seq_lim (λn. X n w) (Z w)) ', '            ⟶ converges_in_measure D m X Z']}),
    ('modes_ae_in_measure', {'name': 'modes_vec_psum_at', 'ty': 'thm', 'vars': {'u': "nat ⇒ 'a ⇒ real", 'n': 'nat', 'w': "'a"}, 'prop': 'vec_psum u n w = psum (λj. u j w) n'}),
    ('modes_vec_psum_at', {'name': 'modes_vec_psum_real', 'ty': 'thm', 'vars': {'u': 'nat ⇒ real', 'n': 'nat'}, 'prop': 'vec_psum u n = psum u n'}),
    ('modes_vec_psum_real', {'name': 'modes_abs_psum', 'ty': 'thm', 'vars': {'u': 'nat ⇒ real', 'n': 'nat'}, 'prop': 'abs (psum u n) ≤ psum (λj. abs (u j)) n'}),
    ('modes_abs_psum', {'name': 'is_banach_l1_space', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real"}, 'prop': 'is_measure D m ⟶ is_banach (l1_space D m)'}),
    ('is_banach_l1_space', {'name': 'modes_l1_ae_subsequence', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ converges_in_l1 D m X Z ', '   ⟶ (∃r. (∀k. r k < r (Suc k)) ∧ ', '         converges_almost_uniformly D m (λk. X (r k)) Z ∧ ', '         almost_everywhere D m (λw. seq_lim (λk. X (r k) w) (Z w)))']}),
]
