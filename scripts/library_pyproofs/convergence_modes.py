"""Proofs of the ``convergence_modes`` theorems. Convergence in measure, almost uniform and in L1, uniform integrability."""
# ruff: noqa: F821, F722, F841, F842

from __future__ import annotations

from typing import TypeVar
from holpy.kernel.type import TVar, TFun, RealType, NatType, TConst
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
register_domain('idx')(lambda _c, _e: Domain(TVar('i')))
register_domain('jdx')(lambda _c, _e: Domain(TVar('j')))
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
def is_semi_banach_l1_space(D: Set[Set[a]], m: "'a set ⇒ real"):
    "The integrable functions with the integral of the absolute value form a Banach space."
    h = given(is_measure(D, m))
    show(is_semi_banach(l1_space(D, m)))
    sv = L.is_semi_nspace_l1_space(h)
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


# --- uniform integrability -----------------------------------------------------------------------


@theorem(theory='convergence_modes')
def modes_tail_integral(D: Set[Set[a]], m: "'a set ⇒ real", Y: Fn[a, real], r: real, c: real):
    "The part of an integrable function where it is large, and where it is small, are integrable."
    hr = given(has_lebesgue_integral(D, m, lambda w: abs(Y(w)), r))
    show(any(has_lebesgue_integral(D, m, lambda w: abs(Y(w)) if c <= abs(Y(w)) else 0, s) for s in real) and any(has_lebesgue_integral(D, m, lambda w: abs(Y(w)) if abs(Y(w)) <= c else 0, s) for s in real))
    h: is_measure(D, m) = L.lint_measure(hr)
    sg = L.sigma_algebra_measurable_sets(h)
    rv: random_var(measurable_sets(D), lambda w: abs(Y(w))) = L.random_var_measurable_sets(hr)
    am: {w for w in a if c <= abs(Y(w))} in measurable_sets(D) = L.rv_ge(sg, rv)
    bm: {w for w in a if abs(Y(w)) <= c} in measurable_sets(D) = L.rv_le(rv)
    s1ex: any(has_lebesgue_integral(D, m, lambda w: abs(Y(w)) if w in {w for w in a if c <= abs(Y(w))} else 0, s) for s in real) = L.lint_restrict(hr, am)
    s2ex: any(has_lebesgue_integral(D, m, lambda w: abs(Y(w)) if w in {w for w in a if abs(Y(w)) <= c} else 0, s) for s in real) = L.lint_restrict(hr, bm)
    s1, h1 = choose(s1ex)
    s2, h2 = choose(s2ex)
    for w in a:
        c1: (w in {w for w in a if c <= abs(Y(w))}) == (c <= abs(Y(w))) = L.member_collect
        c2: (w in {w for w in a if abs(Y(w)) <= c}) == (abs(Y(w)) <= c) = L.member_collect
        g1: (abs(Y(w)) if w in {w for w in a if c <= abs(Y(w))} else 0) == (abs(Y(w)) if c <= abs(Y(w)) else 0) = by(c1)
        g2: (abs(Y(w)) if w in {w for w in a if abs(Y(w)) <= c} else 0) == (abs(Y(w)) if abs(Y(w)) <= c else 0) = by(c2)
    k1: s1 == s1 = L.eq_refl
    k2: s2 == s2 = L.eq_refl
    n1: has_lebesgue_integral(D, m, lambda w: abs(Y(w)) if c <= abs(Y(w)) else 0, s1) = L.lint_same(h1, g1, k1)
    n2: has_lebesgue_integral(D, m, lambda w: abs(Y(w)) if abs(Y(w)) <= c else 0, s2) = L.lint_same(h2, g2, k2)
    e1: any(has_lebesgue_integral(D, m, lambda w: abs(Y(w)) if c <= abs(Y(w)) else 0, s) for s in real) = by(n1, witness=s1)
    e2: any(has_lebesgue_integral(D, m, lambda w: abs(Y(w)) if abs(Y(w)) <= c else 0, s) for s in real) = by(n2, witness=s2)
    return L.conjI(e1, e2)


@theorem(theory='convergence_modes')
def modes_min_integral(D: Set[Set[a]], m: "'a set ⇒ real", Y: Fn[a, real], r: real, c: real):
    "The smaller of the size of an integrable function and a nonnegative constant is integrable."
    hr, c0 = given(has_lebesgue_integral(D, m, lambda w: abs(Y(w)), r), 0 <= c)
    show(any(has_lebesgue_integral(D, m, lambda w: min(abs(Y(w)), c), s) for s in real))
    h: is_measure(D, m) = L.lint_measure(hr)
    sg = L.sigma_algebra_measurable_sets(h)
    rv: random_var(measurable_sets(D), lambda w: abs(Y(w))) = L.random_var_measurable_sets(hr)
    rc: random_var(measurable_sets(D), lambda w: c) = L.rv_const(sg)
    rm: random_var(measurable_sets(D), lambda w: min(abs(Y(w)), c)) = L.rv_min(sg, rv, rc)
    for w in a:
        p: 0 <= abs(Y(w)) = L.real_abs_pos
        u1: min(abs(Y(w)), c) <= abs(Y(w)) = by(arith)
        u2: -(abs(Y(w))) <= min(abs(Y(w)), c) = by(arith, p, c0)
    return L.lebesgue_integral_dominated(hr, rm, u2, u1)


@theorem(theory='convergence_modes')
def modes_one_tail(D: Set[Set[a]], m: "'a set ⇒ real", G: Fn[a, real], r: real, e: real):
    "For one integrable function the integral over the set where it is large tends to zero."
    hr, ep = given(has_lebesgue_integral(D, m, lambda w: abs(G(w)), r), 0 < e)
    show(any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(G(w)) if c <= abs(G(w)) else 0, s), s <= e) for s in real) for c in real))
    h: is_measure(D, m) = L.lint_measure(hr)

    def X(n: nat, w: a):
        return abs(G(w)) if real(n) + 1 <= abs(G(w)) else 0

    for n in nat:
        ti = modes_tail_integral(hr, c=real(n) + 1)
        ex: any(has_lebesgue_integral(D, m, lambda w: X(n, w), s) for s in real) = by(L.conjD1(ti))
    exs: all(any(has_lebesgue_integral(D, m, lambda w: X(n, w), s) for s in real) for n in nat) = auto(ex)
    sk: any(all(has_lebesgue_integral(D, m, lambda w: X(n, w), p(n)) for n in nat) for p in coeffs) = by(L.skolem_thm, exs)
    p, hp = choose(sk)

    def Xf(n: nat):
        return lambda w: X(n, w)

    for n in nat:
        pn: has_lebesgue_integral(D, m, Xf(n), p(n)) = by(hp(n))
        for w in a:
            z: 0 <= abs(G(w)) = L.real_abs_pos
            if real(n) + 1 <= abs(G(w)):
                big: real(n) + 1 <= abs(G(w))
                v1: X(n, w) == abs(G(w)) = L.if_P1(big)
                le0: abs(X(n, w)) <= abs(G(w)) = by(arith, v1, z)
            else:
                nbig: ~(real(n) + 1 <= abs(G(w)))
                v0: X(n, w) == 0 = L.if_not_P1(nbig)
                le0: abs(X(n, w)) <= abs(G(w)) = by(arith, v0, z)
            le: abs(X(n, w)) <= abs(G(w)) = le0
        ae: almost_everywhere(D, m, lambda w: abs(X(n, w)) <= abs(G(w))) = L.ae_all(h, le)
    pns: all(has_lebesgue_integral(D, m, Xf(n), p(n)) for n in nat) = auto(pn)
    aes: all(almost_everywhere(D, m, lambda w: abs(X(n, w)) <= abs(G(w))) for n in nat) = auto(ae)
    for w in a:
        K, hK = choose(L.real_arch_simple(x=abs(G(w))))
        for n in nat:
            if K <= n:
                g: K <= n
                g1: real(K) <= real(n) = by(L.real_of_nat_le, g)
                nb: ~(real(n) + 1 <= abs(G(w))) = by(arith, hK, g1)
                v: Xf(n, w) == 0 = L.if_not_P1(nb)
            q: implies(K <= n, Xf(n, w) == 0) = auto(v)
        qs: all(implies(K <= n, Xf(n, w) == 0) for n in nat) = auto(q)
        lim: seq_lim(lambda n: Xf(n, w), 0) = L.seq_lim_eventually(qs)
    lims: all(seq_lim(lambda n: Xf(n, w), 0) for w in a) = auto(lim)
    aelim: almost_everywhere(D, m, lambda w: seq_lim(lambda n: Xf(n, w), 0)) = L.ae_all(h, lims)
    zz: 0 <= real(0) = linarith
    e0 = L.conjD1(L.measure_empty(h))
    i0 = L.lebesgue_integral_indicator(h, e0, zz)
    zrv: random_var(measurable_sets(D), lambda w: real(0)) = L.rv_const(L.sigma_algebra_measurable_sets(h))
    dc = L.dominated_convergence_ae(pns, hr, aes, aelim, zrv)
    z, hz = choose(dc)
    zi: has_lebesgue_integral(D, m, lambda w: real(0), z) = L.conjD1(hz)
    pl: seq_lim(p, z) = L.conjD1(L.conjD2(hz))
    m0: 0 * m(Set[a]()) == 0 = ring
    for w in a:
        ne: ~(w in Set[a]()) = L.member_empty
        v: (real(0) if w in Set[a]() else 0) == 0 = L.if_not_P1(ne)
    i00: has_lebesgue_integral(D, m, lambda w: real(0), 0) = L.lint_same(i0, v, m0)
    z0: z == 0 = L.lebesgue_integral_unique(zi, i00)
    pl0: seq_lim(p, 0) = by(z0, pl)
    ul = L.seq_lim_def(pl0)
    ux = ul(e)
    near: any(all(implies(N <= n, abs(p(n) - 0) < e) for n in nat) for N in nat) = by(ux, ep)
    N, hN = choose(near)
    ge: N <= N = by(arith)
    y: abs(p(N) - 0) < e = by(hN, ge)
    c = real(N) + 1
    n0: 0 <= real(N) = modes_nat_nonneg(k=N)
    cp: 0 < real(N) + 1 = linarith(n0)
    for s in real:
        if has_lebesgue_integral(D, m, lambda w: abs(G(w)) if real(N) + 1 <= abs(G(w)) else 0, s):
            hs: has_lebesgue_integral(D, m, lambda w: abs(G(w)) if real(N) + 1 <= abs(G(w)) else 0, s)
            hs2: has_lebesgue_integral(D, m, Xf(N), s) = by(hs)
            q: s == p(N) = L.lebesgue_integral_unique(hs2, pns(N))
            r0: s <= e = by(arith, q, y)
        r1: implies(has_lebesgue_integral(D, m, lambda w: abs(G(w)) if real(N) + 1 <= abs(G(w)) else 0, s), s <= e) = auto(r0)
    al: all(implies(has_lebesgue_integral(D, m, lambda w: abs(G(w)) if real(N) + 1 <= abs(G(w)) else 0, s), s <= e) for s in real) = auto(r1)
    res = L.conjI(cp, al)
    return by(res, witness=real(N) + 1)


@theorem(theory='convergence_modes')
def modes_one_small(D: Set[Set[a]], m: "'a set ⇒ real", G: Fn[a, real], r: real, e: real):
    "For one integrable function the integral of the part below a small constant tends to zero."
    hr, ep = given(has_lebesgue_integral(D, m, lambda w: abs(G(w)), r), 0 < e)
    show(any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: min(abs(G(w)), c), s), s <= e) for s in real) for c in real))
    h: is_measure(D, m) = L.lint_measure(hr)

    def X(n: nat, w: a):
        return min(abs(G(w)), power(real(1) / 2, n))

    for n in nat:
        hp = L.banach_half_powers(n=n)
        pp: 0 < power(real(1) / 2, n) = L.conjD1(hp)
        c0: 0 <= power(real(1) / 2, n) = linarith(pp)
        ex: any(has_lebesgue_integral(D, m, lambda w: X(n, w), s) for s in real) = modes_min_integral(hr, c0)
    exs: all(any(has_lebesgue_integral(D, m, lambda w: X(n, w), s) for s in real) for n in nat) = auto(ex)
    sk: any(all(has_lebesgue_integral(D, m, lambda w: X(n, w), p(n)) for n in nat) for p in coeffs) = by(L.skolem_thm, exs)
    p, hp = choose(sk)

    def Xf(n: nat):
        return lambda w: X(n, w)

    for n in nat:
        pn: has_lebesgue_integral(D, m, Xf(n), p(n)) = by(hp(n))
        hpn = L.banach_half_powers(n=n)
        ppn: 0 < power(real(1) / 2, n) = L.conjD1(hpn)
        for w in a:
            z: 0 <= abs(G(w)) = L.real_abs_pos
            le: abs(X(n, w)) <= abs(G(w)) = by(arith, z, ppn)
        ae: almost_everywhere(D, m, lambda w: abs(X(n, w)) <= abs(G(w))) = L.ae_all(h, le)
    pns: all(has_lebesgue_integral(D, m, Xf(n), p(n)) for n in nat) = auto(pn)
    aes: all(almost_everywhere(D, m, lambda w: abs(X(n, w)) <= abs(G(w))) for n in nat) = auto(ae)
    for w in a:
        z: 0 <= abs(G(w)) = L.real_abs_pos
        for d in real:
            if 0 < d:
                dp: 0 < d
                hs = modes_half_small(dp)
                J, hJ = choose(hs)
                for n in nat:
                    if J <= n:
                        g: J <= n
                        le: power(real(1) / 2, J + (n - J)) <= power(real(1) / 2, J) = modes_half_le(n=J, j=n - J)
                        e2: J + (n - J) == n = by(arith, g)
                        le2: power(real(1) / 2, n) <= power(real(1) / 2, J) = by(e2, le)
                        hpn = L.banach_half_powers(n=n)
                        ppn: 0 < power(real(1) / 2, n) = L.conjD1(hpn)
                        v: abs(Xf(n, w) - 0) < d = by(arith, le2, hJ, ppn, z)
                    q: implies(J <= n, abs(Xf(n, w) - 0) < d) = auto(v)
                al0: all(implies(J <= n, abs(Xf(n, w) - 0) < d) for n in nat) = auto(q)
                ex0: any(all(implies(N <= n, abs(Xf(n, w) - 0) < d) for n in nat) for N in nat) = by(al0, witness=J)
        al1: all(implies(0 < d, any(all(implies(N <= n, abs(Xf(n, w) - 0) < d) for n in nat) for N in nat)) for d in real) = auto(ex0)
        lim: seq_lim(lambda n: Xf(n, w), 0) = by(L.seq_lim_def, al1)
    lims: all(seq_lim(lambda n: Xf(n, w), 0) for w in a) = auto(lim)
    aelim: almost_everywhere(D, m, lambda w: seq_lim(lambda n: Xf(n, w), 0)) = L.ae_all(h, lims)
    zz: 0 <= real(0) = linarith
    e0 = L.conjD1(L.measure_empty(h))
    i0 = L.lebesgue_integral_indicator(h, e0, zz)
    zrv: random_var(measurable_sets(D), lambda w: real(0)) = L.rv_const(L.sigma_algebra_measurable_sets(h))
    dc = L.dominated_convergence_ae(pns, hr, aes, aelim, zrv)
    z, hz = choose(dc)
    zi: has_lebesgue_integral(D, m, lambda w: real(0), z) = L.conjD1(hz)
    pl: seq_lim(p, z) = L.conjD1(L.conjD2(hz))
    m0: 0 * m(Set[a]()) == 0 = ring
    for w in a:
        ne: ~(w in Set[a]()) = L.member_empty
        v: (real(0) if w in Set[a]() else 0) == 0 = L.if_not_P1(ne)
    i00: has_lebesgue_integral(D, m, lambda w: real(0), 0) = L.lint_same(i0, v, m0)
    z0: z == 0 = L.lebesgue_integral_unique(zi, i00)
    pl0: seq_lim(p, 0) = by(z0, pl)
    ul = L.seq_lim_def(pl0)
    ux = ul(e)
    near: any(all(implies(N <= n, abs(p(n) - 0) < e) for n in nat) for N in nat) = by(ux, ep)
    N, hN = choose(near)
    ge: N <= N = by(arith)
    y: abs(p(N) - 0) < e = by(hN, ge)
    hpN = L.banach_half_powers(n=N)
    cp: 0 < power(real(1) / 2, N) = L.conjD1(hpN)
    for s in real:
        if has_lebesgue_integral(D, m, lambda w: min(abs(G(w)), power(real(1) / 2, N)), s):
            hs: has_lebesgue_integral(D, m, lambda w: min(abs(G(w)), power(real(1) / 2, N)), s)
            hs2: has_lebesgue_integral(D, m, Xf(N), s) = by(hs)
            q: s == p(N) = L.lebesgue_integral_unique(hs2, pns(N))
            r0: s <= e = by(arith, q, y)
        r1: implies(has_lebesgue_integral(D, m, lambda w: min(abs(G(w)), power(real(1) / 2, N)), s), s <= e) = auto(r0)
    al: all(implies(has_lebesgue_integral(D, m, lambda w: min(abs(G(w)), power(real(1) / 2, N)), s), s <= e) for s in real) = auto(r1)
    res = L.conjI(cp, al)
    return by(res, witness=power(real(1) / 2, N))


@theorem(theory='convergence_modes')
def modes_small_factor(e: real, b: real):
    "A positive factor that brings a nonnegative number below a given bound."
    ep, b0 = given(0 < e, 0 <= b)
    show(any((0 < k) and (k * b <= e) for k in real))
    bp: 0 < b + 1 = linarith(b0)
    nz: ~(b + 1 == 0) = linarith(bp)
    kp: 0 < e / (b + 1) = L.real_lt_div(ep, bp)
    q: e / (b + 1) * (b + 1) == e = L.real_div_rmul(nz)
    le: e / (b + 1) * b <= e = by(arith, q, kp)
    r = L.conjI(kp, le)
    return by(r, witness=e / (b + 1))


@theorem(theory='convergence_modes')
def uniformly_integrable_dominated(D: Set[Set[a]], m: "'a set ⇒ real", X: "'i ⇒ 'a ⇒ real", G: Fn[a, real], g: real):
    "A family that is dominated by one integrable function is uniformly integrable. Domination is not needed: on an infinite measure the indicators of [n, n+1] are uniformly integrable in this sense, though no one integrable function dominates them up to a small error."
    hg, hi, hd = given(has_lebesgue_integral(D, m, G, g), all(any(has_lebesgue_integral(D, m, X(i), r) for r in real) for i in idx),
        all(almost_everywhere(D, m, lambda w: abs(X(i, w)) <= G(w)) for i in idx))
    show(uniformly_integrable(D, m, X))
    h: is_measure(D, m) = L.lint_measure(hg)
    ab = L.lebesgue_integral_abs(hg)
    A, hA = choose(ab)
    ha: has_lebesgue_integral(D, m, lambda w: abs(G(w)), A) = L.conjD1(hA)
    for i in idx:
        dom: almost_everywhere(D, m, lambda w: abs(X(i, w)) <= G(w)) = hd
        for w in a:
            im: implies(abs(X(i, w)) <= G(w), abs(X(i, w)) <= abs(G(w))) = by(arith)
        ims: all(implies(abs(X(i, w)) <= G(w), abs(X(i, w)) <= abs(G(w))) for w in a) = auto(im)
        dab: almost_everywhere(D, m, lambda w: abs(X(i, w)) <= abs(G(w))) = L.ae_mono(dom, ims)
    dabs: all(almost_everywhere(D, m, lambda w: abs(X(i, w)) <= abs(G(w))) for i in idx) = auto(dab)
    for i in idx:
        for r in real:
            if has_lebesgue_integral(D, m, lambda w: abs(X(i, w)), r):
                hr: has_lebesgue_integral(D, m, lambda w: abs(X(i, w)), r)
                le: r <= A = L.lebesgue_integral_ae_mono(hr, ha, dabs(i))
            q: implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)), r), r <= A) = auto(le)
    bal: all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)), r), r <= A) for i in idx for r in real) = auto(q)
    bex: any(all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)), r), r <= b) for i in idx for r in real) for b in real) = by(bal, witness=A)
    for e in real:
        if 0 < e:
            ep: 0 < e
            t = modes_one_tail(ha, ep)
            c, hc = choose(t)
            cp: 0 < c = L.conjD1(hc)
            ct = L.conjD2(hc)
            ti = modes_tail_integral(ha, c=c)
            s, hs = choose(L.conjD1(ti))
            sle: s <= e = by(ct(s), hs)
            for i in idx:
                for r in real:
                    if has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if c <= abs(X(i, w)) else 0, r):
                        hr: has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if c <= abs(X(i, w)) else 0, r)
                        for w in a:
                            z: 0 <= abs(G(w)) = L.real_abs_pos
                            if abs(X(i, w)) <= abs(G(w)):
                                d0: abs(X(i, w)) <= abs(G(w))
                                if c <= abs(X(i, w)):
                                    big: c <= abs(X(i, w))
                                    big2: c <= abs(G(w)) = linarith(big, d0)
                                    v1: (abs(X(i, w)) if c <= abs(X(i, w)) else 0) == abs(X(i, w)) = L.if_P1(big)
                                    v2: (abs(G(w)) if c <= abs(G(w)) else 0) == abs(G(w)) = L.if_P1(big2)
                                    p0: (abs(X(i, w)) if c <= abs(X(i, w)) else 0) <= (abs(G(w)) if c <= abs(G(w)) else 0) = linarith(v1, v2, d0)
                                else:
                                    nb: ~(c <= abs(X(i, w)))
                                    v1: (abs(X(i, w)) if c <= abs(X(i, w)) else 0) == 0 = L.if_not_P1(nb)
                                    if c <= abs(G(w)):
                                        g1: c <= abs(G(w))
                                        v2: (abs(G(w)) if c <= abs(G(w)) else 0) == abs(G(w)) = L.if_P1(g1)
                                        p1: (abs(X(i, w)) if c <= abs(X(i, w)) else 0) <= (abs(G(w)) if c <= abs(G(w)) else 0) = linarith(v1, v2, z)
                                    else:
                                        g2: ~(c <= abs(G(w)))
                                        v2: (abs(G(w)) if c <= abs(G(w)) else 0) == 0 = L.if_not_P1(g2)
                                        p1: (abs(X(i, w)) if c <= abs(X(i, w)) else 0) <= (abs(G(w)) if c <= abs(G(w)) else 0) = linarith(v1, v2)
                                    p0: (abs(X(i, w)) if c <= abs(X(i, w)) else 0) <= (abs(G(w)) if c <= abs(G(w)) else 0) = p1
                            pw: implies(abs(X(i, w)) <= abs(G(w)), (abs(X(i, w)) if c <= abs(X(i, w)) else 0) <= (abs(G(w)) if c <= abs(G(w)) else 0)) = auto(p0)
                        pws: all(implies(abs(X(i, w)) <= abs(G(w)), (abs(X(i, w)) if c <= abs(X(i, w)) else 0) <= (abs(G(w)) if c <= abs(G(w)) else 0)) for w in a) = auto(pw)
                        aem: almost_everywhere(D, m, lambda w: (abs(X(i, w)) if c <= abs(X(i, w)) else 0) <= (abs(G(w)) if c <= abs(G(w)) else 0)) = L.ae_mono(dabs(i), pws)
                        rs: r <= s = L.lebesgue_integral_ae_mono(hr, hs, aem)
                        re: r <= e = linarith(rs, sle)
                    q1: implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if c <= abs(X(i, w)) else 0, r), r <= e) = auto(re)
            al: all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if c <= abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) = auto(q1)
            ex1: any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if c <= abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for c in real) = by(L.conjI(cp, al), witness=c)
    tail: all(implies(0 < e, any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if c <= abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for c in real)) for e in real) = auto(ex1)
    for e in real:
        if 0 < e:
            ep: 0 < e
            t = modes_one_small(ha, ep)
            c, hc = choose(t)
            cp: 0 < c = L.conjD1(hc)
            ct = L.conjD2(hc)
            c0: 0 <= c = linarith(cp)
            mi = modes_min_integral(ha, c0)
            s, hs = choose(mi)
            sle: s <= e = by(ct(s), hs)
            for i in idx:
                for r in real:
                    if has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if abs(X(i, w)) <= c else 0, r):
                        hr: has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if abs(X(i, w)) <= c else 0, r)
                        for w in a:
                            z: 0 <= abs(G(w)) = L.real_abs_pos
                            if abs(X(i, w)) <= abs(G(w)):
                                d0: abs(X(i, w)) <= abs(G(w))
                                if abs(X(i, w)) <= c:
                                    small: abs(X(i, w)) <= c
                                    v1: (abs(X(i, w)) if abs(X(i, w)) <= c else 0) == abs(X(i, w)) = L.if_P1(small)
                                    p1: (abs(X(i, w)) if abs(X(i, w)) <= c else 0) <= min(abs(G(w)), c) = by(arith, v1, d0, small)
                                else:
                                    ns: ~(abs(X(i, w)) <= c)
                                    v1: (abs(X(i, w)) if abs(X(i, w)) <= c else 0) == 0 = L.if_not_P1(ns)
                                    p1: (abs(X(i, w)) if abs(X(i, w)) <= c else 0) <= min(abs(G(w)), c) = by(arith, v1, z, c0)
                                p0: (abs(X(i, w)) if abs(X(i, w)) <= c else 0) <= min(abs(G(w)), c) = p1
                            pw: implies(abs(X(i, w)) <= abs(G(w)), (abs(X(i, w)) if abs(X(i, w)) <= c else 0) <= min(abs(G(w)), c)) = auto(p0)
                        pws: all(implies(abs(X(i, w)) <= abs(G(w)), (abs(X(i, w)) if abs(X(i, w)) <= c else 0) <= min(abs(G(w)), c)) for w in a) = auto(pw)
                        aem: almost_everywhere(D, m, lambda w: (abs(X(i, w)) if abs(X(i, w)) <= c else 0) <= min(abs(G(w)), c)) = L.ae_mono(dabs(i), pws)
                        rs: r <= s = L.lebesgue_integral_ae_mono(hr, hs, aem)
                        re: r <= e = linarith(rs, sle)
                    q1: implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if abs(X(i, w)) <= c else 0, r), r <= e) = auto(re)
            al: all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if abs(X(i, w)) <= c else 0, r), r <= e) for i in idx for r in real) = auto(q1)
            ex2: any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if abs(X(i, w)) <= c else 0, r), r <= e) for i in idx for r in real) for c in real) = by(L.conjI(cp, al), witness=c)
    small: all(implies(0 < e, any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if abs(X(i, w)) <= c else 0, r), r <= e) for i in idx for r in real) for c in real)) for e in real) = auto(ex2)
    return by(L.uniformly_integrable_def, L.conjI(hi, L.conjI(bex, L.conjI(tail, small))))


@theorem(theory='convergence_modes')
def uniformly_integrable_one(D: Set[Set[a]], m: "'a set ⇒ real", Z: Fn[a, real], z: real, i: "'i"):
    "One integrable function, repeated, is uniformly integrable."
    hz = given(has_lebesgue_integral(D, m, Z, z))
    show(uniformly_integrable(D, m, Fn["'i", a, real](lambda j, w: Z(w))))

    def X(j: "'i", w: a):
        return Z(w)

    h: is_measure(D, m) = L.lint_measure(hz)
    ab = L.lebesgue_integral_abs(hz)
    A, hA = choose(ab)
    ha: has_lebesgue_integral(D, m, lambda w: abs(Z(w)), A) = L.conjD1(hA)
    for j in idx:
        ex: any(has_lebesgue_integral(D, m, X(j), r) for r in real) = by(hz, witness=z)
        for w in a:
            z0: 0 <= abs(Z(w)) = L.real_abs_pos
            le: abs(X(j, w)) <= abs(Z(w)) = by(arith)
        ae: almost_everywhere(D, m, lambda w: abs(X(j, w)) <= abs(Z(w))) = L.ae_all(h, le)
    exs: all(any(has_lebesgue_integral(D, m, X(j), r) for r in real) for j in idx) = auto(ex)
    aes: all(almost_everywhere(D, m, lambda w: abs(X(j, w)) <= abs(Z(w))) for j in idx) = auto(ae)
    return uniformly_integrable_dominated(ha, exs, aes)


@theorem(theory='convergence_modes')
def modes_ui_parts(D: Set[Set[a]], m: "'a set ⇒ real", X: "'i ⇒ 'a ⇒ real"):
    "The four conditions of uniform integrability."
    h = given(uniformly_integrable(D, m, X))
    show(all(any(has_lebesgue_integral(D, m, X(i), r) for r in real) for i in idx) and (any(all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)), r), r <= b) for i in idx for r in real) for b in real) and (all(implies(0 < e, any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if c <= abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for c in real)) for e in real) and all(implies(0 < e, any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if abs(X(i, w)) <= c else 0, r), r <= e) for i in idx for r in real) for c in real)) for e in real))))
    return by(L.uniformly_integrable_def, h)


@theorem(theory='convergence_modes')
def uniformly_integrable_subfamily(D: Set[Set[a]], m: "'a set ⇒ real", X: "'i ⇒ 'a ⇒ real", f: "'j ⇒ 'i"):
    "A subfamily of a uniformly integrable family is uniformly integrable."
    h = given(uniformly_integrable(D, m, X))
    show(uniformly_integrable(D, m, Fn["'j", "'a ⇒ real"](lambda j: X(f(j)))))
    p = modes_ui_parts(h)
    p1 = L.conjD1(p)
    p2 = L.conjD1(L.conjD2(p))
    p3 = L.conjD1(L.conjD2(L.conjD2(p)))
    p4 = L.conjD2(L.conjD2(L.conjD2(p)))

    for j in jdx:
        base: any(has_lebesgue_integral(D, m, X(f(j)), r) for r in real) = p1(f(j))
        q1: any(has_lebesgue_integral(D, m, X(f(j)), r) for r in real) = base
    c1: all(any(has_lebesgue_integral(D, m, X(f(j)), r) for r in real) for j in jdx) = auto(q1)
    b, hb = choose(p2)
    for j in jdx:
        for r in real:
            q2: implies(has_lebesgue_integral(D, m, lambda w: abs(X(f(j), w)), r), r <= b) = by(hb(f(j), r))
    c2a: all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(f(j), w)), r), r <= b) for j in jdx for r in real) = auto(q2)
    c2: any(all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(f(j), w)), r), r <= b) for j in jdx for r in real) for b in real) = by(c2a, witness=b)
    for e in real:
        if 0 < e:
            ep: 0 < e
            x3 = p3(e)
            ex3: any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if c <= abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for c in real) = by(x3, ep)
            c, hc = choose(ex3)
            cp: 0 < c = L.conjD1(hc)
            ct = L.conjD2(hc)
            for j in jdx:
                for r in real:
                    q3: implies(has_lebesgue_integral(D, m, lambda w: abs(X(f(j), w)) if c <= abs(X(f(j), w)) else 0, r), r <= e) = by(ct(f(j), r))
            al3: all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(f(j), w)) if c <= abs(X(f(j), w)) else 0, r), r <= e) for j in jdx for r in real) = auto(q3)
            r3: any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(f(j), w)) if c <= abs(X(f(j), w)) else 0, r), r <= e) for j in jdx for r in real) for c in real) = by(L.conjI(cp, al3), witness=c)
    c3: all(implies(0 < e, any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(f(j), w)) if c <= abs(X(f(j), w)) else 0, r), r <= e) for j in jdx for r in real) for c in real)) for e in real) = auto(r3)
    for e in real:
        if 0 < e:
            ep: 0 < e
            x4 = p4(e)
            ex4: any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if abs(X(i, w)) <= c else 0, r), r <= e) for i in idx for r in real) for c in real) = by(x4, ep)
            c, hc = choose(ex4)
            cp: 0 < c = L.conjD1(hc)
            ct = L.conjD2(hc)
            for j in jdx:
                for r in real:
                    q4: implies(has_lebesgue_integral(D, m, lambda w: abs(X(f(j), w)) if abs(X(f(j), w)) <= c else 0, r), r <= e) = by(ct(f(j), r))
            al4: all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(f(j), w)) if abs(X(f(j), w)) <= c else 0, r), r <= e) for j in jdx for r in real) = auto(q4)
            r4: any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(f(j), w)) if abs(X(f(j), w)) <= c else 0, r), r <= e) for j in jdx for r in real) for c in real) = by(L.conjI(cp, al4), witness=c)
    c4: all(implies(0 < e, any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(f(j), w)) if abs(X(f(j), w)) <= c else 0, r), r <= e) for j in jdx for r in real) for c in real)) for e in real) = auto(r4)
    return by(L.uniformly_integrable_def, L.conjI(c1, L.conjI(c2, L.conjI(c3, c4))))


@theorem(theory='convergence_modes')
def modes_term_le_psum(u: "nat ⇒ real", k: nat, n: nat):
    "One term of a sum of nonnegative numbers is at most the sum."
    show(implies(all(0 <= u(i) for i in nat), implies(k < n, u(k) <= psum(u, n))))
    match n:
        case 0:
            if k < 0:
                lt: k < 0
                f: False = L.all_less_0(lt, P=Fn[nat, bool](lambda i: False))
                r: u(k) <= psum(u, 0) = by(auto, f)
            q: implies(k < 0, u(k) <= psum(u, 0)) = auto(r)
            return by(auto, q)
        case Suc(j):
            if all(0 <= u(i) for i in nat):
                nn: all(0 <= u(i) for i in nat)
                if k < Suc(j):
                    lt: k < Suc(j)
                    d: psum(u, Suc(j)) == psum(u, j) + u(j) = L.psum_def_2
                    pj: 0 <= psum(u, j) = L.psum_nonneg(nn)
                    uj: 0 <= u(j) = nn
                    if k < j:
                        l1: k < j
                        ih = modes_term_le_psum(u=u, k=k, n=j)
                        i1: u(k) <= psum(u, j) = by(ih, nn, l1)
                        r0: u(k) <= psum(u, Suc(j)) = by(arith, i1, d, uj)
                    else:
                        nl: ~(k < j)
                        e: k == j = by(arith, nl, lt)
                        r1: u(j) <= psum(u, Suc(j)) = by(arith, d, pj)
                        r0: u(k) <= psum(u, Suc(j)) = by(e, r1)
                    r2: u(k) <= psum(u, Suc(j)) = r0
                r3: implies(k < Suc(j), u(k) <= psum(u, Suc(j))) = auto(r2)
            r4: implies(all(0 <= u(i) for i in nat), implies(k < Suc(j), u(k) <= psum(u, Suc(j)))) = auto(r3)
            e1: Suc(j) == j + 1 = by(arith)
            return by(e1, r4)


@theorem(theory='convergence_modes')
def uniformly_integrable_finite(D: Set[Set[a]], m: "'a set ⇒ real", Y: "nat ⇒ 'a ⇒ real", f: "'i ⇒ nat", N: nat):
    "A family of finitely many integrable functions is uniformly integrable."
    h, hi, hf = given(is_measure(D, m), all(any(has_lebesgue_integral(D, m, Y(n), r) for r in real) for n in nat), all(f(i) < N for i in idx))
    show(uniformly_integrable(D, m, Fn["'i", "'a ⇒ real"](lambda i: Y(f(i)))))

    def X(i: "'i", w: a):
        return Y(f(i), w)

    for n in nat:
        y1: any(has_lebesgue_integral(D, m, Y(n), r) for r in real) = hi
        r0, h0 = choose(y1)
        ab = L.lebesgue_integral_abs(h0)
        s, hs = choose(ab)
        ex: any(has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)), s) for s in real) = by(L.conjD1(hs), witness=s)
    exs: all(any(has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)), s) for s in real) for n in nat) = auto(ex)
    sk: any(all(has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)), p(n)) for n in nat) for p in coeffs) = by(L.skolem_thm, exs)
    p, hp = choose(sk)

    def V(n: nat, w: a):
        return abs(Y(n, w))

    for n in nat:
        vn: has_lebesgue_integral(D, m, V(n), p(n)) = by(hp(n))
    vns: all(has_lebesgue_integral(D, m, V(n), p(n)) for n in nat) = auto(vn)

    def G(w: a):
        return psum(lambda n: abs(Y(n, w)), N)

    gi0: has_lebesgue_integral(D, m, lambda w: psum(lambda n: V(n, w), N), psum(p, N)) = L.ae_psum_integral(h, vns)
    gi: has_lebesgue_integral(D, m, G, psum(p, N)) = by(gi0)
    for i in idx:
        base: any(has_lebesgue_integral(D, m, Y(f(i)), r) for r in real) = hi(f(i))
        ex2: any(has_lebesgue_integral(D, m, Y(f(i)), r) for r in real) = base
        for w in a:
            lt: f(i) < N = hf
            for n in nat:
                p0: 0 <= abs(Y(n, w)) = L.real_abs_pos
            nn: all(0 <= abs(Y(n, w)) for n in nat) = auto(p0)
            th = modes_term_le_psum(u=Fn[nat, real](lambda n: abs(Y(n, w))), k=f(i), n=N)
            t: abs(Y(f(i), w)) <= psum(lambda n: abs(Y(n, w)), N) = by(th, nn, lt)
            le0: abs(Y(f(i), w)) <= psum(lambda n: abs(Y(n, w)), N) = t
            le: abs(X(i, w)) <= G(w) = by(le0)
        ae: almost_everywhere(D, m, lambda w: abs(X(i, w)) <= G(w)) = L.ae_all(h, le)
    xs: all(any(has_lebesgue_integral(D, m, Y(f(i)), r) for r in real) for i in idx) = auto(ex2)
    aes: all(almost_everywhere(D, m, lambda w: abs(X(i, w)) <= G(w)) for i in idx) = auto(ae)
    return uniformly_integrable_dominated(gi, xs, aes)


@theorem(theory='convergence_modes')
def modes_ui_min(D: Set[Set[a]], m: "'a set ⇒ real", X: "'i ⇒ 'a ⇒ real", e: real):
    "In a uniformly integrable family the integrals of the part below a small constant are uniformly small."
    h, hu, ep = given(is_measure(D, m), uniformly_integrable(D, m, X), 0 < e)
    show(any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: min(abs(X(i, w)), c), r), r <= e) for i in idx for r in real) for c in real))
    p = modes_ui_parts(hu)
    p1 = L.conjD1(p)
    p2 = L.conjD1(L.conjD2(p))
    p4 = L.conjD2(L.conjD2(L.conjD2(p)))
    b, hb = choose(p2)
    e2: 0 < e / 2 = linarith(ep)
    x4 = p4(e / 2)
    ex4: any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if abs(X(i, w)) <= c else 0, r), r <= e / 2) for i in idx for r in real) for c in real) = by(x4, e2)
    d, hd = choose(ex4)
    dp: 0 < d = L.conjD1(hd)
    dt = L.conjD2(hd)
    b0: 0 <= abs(b) = L.real_abs_pos
    sf = modes_small_factor(e2, b0)
    k, hk = choose(sf)
    kp: 0 < k = L.conjD1(hk)
    kb: k * abs(b) <= e / 2 = L.conjD2(hk)
    c = d * k
    cp: 0 < d * k = by(arith, dp, kp)
    c0: 0 <= d * k = linarith(cp)
    for i in idx:
        ex1: any(has_lebesgue_integral(D, m, X(i), r) for r in real) = p1(i)
        r0, h0 = choose(ex1)
        ab = L.lebesgue_integral_abs(h0)
        s, hs = choose(ab)
        ha: has_lebesgue_integral(D, m, lambda w: abs(X(i, w)), s) = L.conjD1(hs)
        sb: s <= b = by(hb(i, s), ha)
        ti = modes_tail_integral(ha, c=d)
        t, ht = choose(L.conjD2(ti))
        te: t <= e / 2 = by(dt(i, t), ht)
        sc = L.lebesgue_integral_scale(ha, c=k)
        sm = L.lebesgue_integral_add(ht, sc)
        for r in real:
            if has_lebesgue_integral(D, m, lambda w: min(abs(X(i, w)), d * k), r):
                hr: has_lebesgue_integral(D, m, lambda w: min(abs(X(i, w)), d * k), r)
                for w in a:
                    z: 0 <= abs(X(i, w)) = L.real_abs_pos
                    kz: 0 <= k * abs(X(i, w)) = by(arith, z, kp)
                    if abs(X(i, w)) <= d:
                        small: abs(X(i, w)) <= d
                        v: (abs(X(i, w)) if abs(X(i, w)) <= d else 0) == abs(X(i, w)) = L.if_P1(small)
                        p0: min(abs(X(i, w)), d * k) <= (abs(X(i, w)) if abs(X(i, w)) <= d else 0) + k * abs(X(i, w)) = by(arith, v, kz)
                    else:
                        big: ~(abs(X(i, w)) <= d)
                        v: (abs(X(i, w)) if abs(X(i, w)) <= d else 0) == 0 = L.if_not_P1(big)
                        dx: d <= abs(X(i, w)) = linarith(big)
                        km: d * k <= k * abs(X(i, w)) = by(arith, dx, kp)
                        p0: min(abs(X(i, w)), d * k) <= (abs(X(i, w)) if abs(X(i, w)) <= d else 0) + k * abs(X(i, w)) = by(arith, v, km)
                    pw: min(abs(X(i, w)), d * k) <= (abs(X(i, w)) if abs(X(i, w)) <= d else 0) + k * abs(X(i, w)) = p0
                le: r <= t + k * s = L.lebesgue_integral_mono(hr, sm, pw)
                sle: s <= abs(b) = by(arith, sb)
                ks: k * s <= k * abs(b) = by(arith, sle, kp)
                re: r <= e = linarith(le, ks, kb, te)
            q: implies(has_lebesgue_integral(D, m, lambda w: min(abs(X(i, w)), d * k), r), r <= e) = auto(re)
    al: all(implies(has_lebesgue_integral(D, m, lambda w: min(abs(X(i, w)), d * k), r), r <= e) for i in idx for r in real) = auto(q)
    return by(L.conjI(cp, al), witness=d * k)


@theorem(theory='convergence_modes')
def modes_ui_of_min(D: Set[Set[a]], m: "'a set ⇒ real", X: "'i ⇒ 'a ⇒ real", b: real):
    "A bounded family with uniformly small tails and uniformly small parts below a small constant is uniformly integrable."
    h, hi, hb, ht, hm = given(is_measure(D, m), all(any(has_lebesgue_integral(D, m, X(i), r) for r in real) for i in idx),
        all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)), r), r <= b) for i in idx for r in real),
        all(implies(0 < e, any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if c <= abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for c in real)) for e in real),
        all(implies(0 < e, any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: min(abs(X(i, w)), c), r), r <= e) for i in idx for r in real) for c in real)) for e in real))
    show(uniformly_integrable(D, m, X))
    bex: any(all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)), r), r <= b) for i in idx for r in real) for b in real) = by(hb, witness=b)
    for e in real:
        if 0 < e:
            ep: 0 < e
            ex1: any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: min(abs(X(i, w)), c), r), r <= e) for i in idx for r in real) for c in real) = by(hm(e), ep)
            c, hc = choose(ex1)
            cp: 0 < c = L.conjD1(hc)
            ct = L.conjD2(hc)
            c0: 0 <= c = linarith(cp)
            for i in idx:
                x1: any(has_lebesgue_integral(D, m, X(i), r) for r in real) = hi(i)
                r0, h0 = choose(x1)
                ab = L.lebesgue_integral_abs(h0)
                s, hs = choose(ab)
                ha: has_lebesgue_integral(D, m, lambda w: abs(X(i, w)), s) = L.conjD1(hs)
                mi = modes_min_integral(ha, c0)
                t, htt = choose(mi)
                te: t <= e = by(ct(i, t), htt)
                for r in real:
                    if has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if abs(X(i, w)) <= c else 0, r):
                        hr: has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if abs(X(i, w)) <= c else 0, r)
                        for w in a:
                            z: 0 <= abs(X(i, w)) = L.real_abs_pos
                            if abs(X(i, w)) <= c:
                                small: abs(X(i, w)) <= c
                                v: (abs(X(i, w)) if abs(X(i, w)) <= c else 0) == abs(X(i, w)) = L.if_P1(small)
                                p0: (abs(X(i, w)) if abs(X(i, w)) <= c else 0) <= min(abs(X(i, w)), c) = by(arith, v, small)
                            else:
                                big: ~(abs(X(i, w)) <= c)
                                v: (abs(X(i, w)) if abs(X(i, w)) <= c else 0) == 0 = L.if_not_P1(big)
                                p0: (abs(X(i, w)) if abs(X(i, w)) <= c else 0) <= min(abs(X(i, w)), c) = by(arith, v, z, c0)
                            pw: (abs(X(i, w)) if abs(X(i, w)) <= c else 0) <= min(abs(X(i, w)), c) = p0
                        le: r <= t = L.lebesgue_integral_mono(hr, htt, pw)
                        re: r <= e = linarith(le, te)
                    q: implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if abs(X(i, w)) <= c else 0, r), r <= e) = auto(re)
            al: all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if abs(X(i, w)) <= c else 0, r), r <= e) for i in idx for r in real) = auto(q)
            ex2: any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if abs(X(i, w)) <= c else 0, r), r <= e) for i in idx for r in real) for c in real) = by(L.conjI(cp, al), witness=c)
    small: all(implies(0 < e, any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if abs(X(i, w)) <= c else 0, r), r <= e) for i in idx for r in real) for c in real)) for e in real) = auto(ex2)
    return by(L.uniformly_integrable_def, L.conjI(hi, L.conjI(bex, L.conjI(ht, small))))


@theorem(theory='convergence_modes')
def modes_tail_mono(D: Set[Set[a]], m: "'a set ⇒ real", Y: Fn[a, real], c: real, d: real, r: real, s: real):
    "The integral over the set where a function is large decreases when the level rises."
    cd, hr, hs = given(c <= d, has_lebesgue_integral(D, m, lambda w: abs(Y(w)) if d <= abs(Y(w)) else 0, r),
        has_lebesgue_integral(D, m, lambda w: abs(Y(w)) if c <= abs(Y(w)) else 0, s))
    show(r <= s)
    for w in a:
        z: 0 <= abs(Y(w)) = L.real_abs_pos
        if d <= abs(Y(w)):
            big: d <= abs(Y(w))
            big2: c <= abs(Y(w)) = linarith(big, cd)
            v1: (abs(Y(w)) if d <= abs(Y(w)) else 0) == abs(Y(w)) = L.if_P1(big)
            v2: (abs(Y(w)) if c <= abs(Y(w)) else 0) == abs(Y(w)) = L.if_P1(big2)
            p0: (abs(Y(w)) if d <= abs(Y(w)) else 0) <= (abs(Y(w)) if c <= abs(Y(w)) else 0) = linarith(v1, v2)
        else:
            nb: ~(d <= abs(Y(w)))
            v1: (abs(Y(w)) if d <= abs(Y(w)) else 0) == 0 = L.if_not_P1(nb)
            if c <= abs(Y(w)):
                g1: c <= abs(Y(w))
                v2: (abs(Y(w)) if c <= abs(Y(w)) else 0) == abs(Y(w)) = L.if_P1(g1)
                p1: (abs(Y(w)) if d <= abs(Y(w)) else 0) <= (abs(Y(w)) if c <= abs(Y(w)) else 0) = linarith(v1, v2, z)
            else:
                g2: ~(c <= abs(Y(w)))
                v2: (abs(Y(w)) if c <= abs(Y(w)) else 0) == 0 = L.if_not_P1(g2)
                p1: (abs(Y(w)) if d <= abs(Y(w)) else 0) <= (abs(Y(w)) if c <= abs(Y(w)) else 0) = linarith(v1, v2)
            p0: (abs(Y(w)) if d <= abs(Y(w)) else 0) <= (abs(Y(w)) if c <= abs(Y(w)) else 0) = p1
        pw: (abs(Y(w)) if d <= abs(Y(w)) else 0) <= (abs(Y(w)) if c <= abs(Y(w)) else 0) = p0
    return L.lebesgue_integral_mono(hr, hs, pw)


@theorem(theory='convergence_modes')
def modes_part_nonneg(x: real, P: bool):
    "A part of a nonnegative number is nonnegative."
    show(implies(0 <= x, 0 <= (x if P else 0)))
    if 0 <= x:
        x0: 0 <= x
        if P:
            p: P
            v: (x if P else 0) == x = L.if_P1(p)
            r: 0 <= (x if P else 0) = linarith(v, x0)
        else:
            np: ~P
            v: (x if P else 0) == 0 = L.if_not_P1(np)
            r: 0 <= (x if P else 0) = linarith(v)
        r2: 0 <= (x if P else 0) = r
    return auto(r2)


@theorem(theory='convergence_modes')
def uniformly_integrable_add(D: Set[Set[a]], m: "'a set ⇒ real", X: "'i ⇒ 'a ⇒ real", Y: "'i ⇒ 'a ⇒ real"):
    "The sum of two uniformly integrable families is uniformly integrable."
    h, hx, hy = given(is_measure(D, m), uniformly_integrable(D, m, X), uniformly_integrable(D, m, Y))
    show(uniformly_integrable(D, m, Fn["'i", a, real](lambda i, w: X(i, w) + Y(i, w))))

    def Z(i: "'i", w: a):
        return X(i, w) + Y(i, w)

    px = modes_ui_parts(hx)
    x1 = L.conjD1(px)
    x2 = L.conjD1(L.conjD2(px))
    x3 = L.conjD1(L.conjD2(L.conjD2(px)))
    py = modes_ui_parts(hy)
    y1 = L.conjD1(py)
    y2 = L.conjD1(L.conjD2(py))
    y3 = L.conjD1(L.conjD2(L.conjD2(py)))
    bx, hbx = choose(x2)
    by_, hby = choose(y2)
    for i in idx:
        ex1: any(has_lebesgue_integral(D, m, X(i), r) for r in real) = x1(i)
        ex2: any(has_lebesgue_integral(D, m, Y(i), r) for r in real) = y1(i)
        r1, h1 = choose(ex1)
        r2, h2 = choose(ex2)
        hz = L.lebesgue_integral_add(h1, h2)
        zex: any(has_lebesgue_integral(D, m, lambda w: Z(i, w), r) for r in real) = by(hz, witness=r1 + r2)
    hi: all(any(has_lebesgue_integral(D, m, lambda w: Z(i, w), r) for r in real) for i in idx) = auto(zex)
    for i in idx:
        ex1: any(has_lebesgue_integral(D, m, X(i), r) for r in real) = x1(i)
        ex2: any(has_lebesgue_integral(D, m, Y(i), r) for r in real) = y1(i)
        r1, h1 = choose(ex1)
        r2, h2 = choose(ex2)
        ab1 = L.lebesgue_integral_abs(h1)
        s1, hs1 = choose(ab1)
        ab2 = L.lebesgue_integral_abs(h2)
        s2, hs2 = choose(ab2)
        a1: has_lebesgue_integral(D, m, lambda w: abs(X(i, w)), s1) = L.conjD1(hs1)
        a2: has_lebesgue_integral(D, m, lambda w: abs(Y(i, w)), s2) = L.conjD1(hs2)
        le1: s1 <= bx = by(hbx(i, s1), a1)
        le2: s2 <= by_ = by(hby(i, s2), a2)
        sm = L.lebesgue_integral_add(a1, a2)
        for r in real:
            if has_lebesgue_integral(D, m, lambda w: abs(Z(i, w)), r):
                hr: has_lebesgue_integral(D, m, lambda w: abs(Z(i, w)), r)
                for w in a:
                    tr: abs(Z(i, w)) <= abs(X(i, w)) + abs(Y(i, w)) = by(arith)
                le: r <= s1 + s2 = L.lebesgue_integral_mono(hr, sm, tr)
                rb: r <= bx + by_ = linarith(le, le1, le2)
            q: implies(has_lebesgue_integral(D, m, lambda w: abs(Z(i, w)), r), r <= bx + by_) = auto(rb)
    hb: all(implies(has_lebesgue_integral(D, m, lambda w: abs(Z(i, w)), r), r <= bx + by_) for i in idx for r in real) = auto(q)
    for e in real:
        if 0 < e:
            ep: 0 < e
            e4: 0 < e / 4 = linarith(ep)
            u3 = x3(e / 4)
            ex3: any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if c <= abs(X(i, w)) else 0, r), r <= e / 4) for i in idx for r in real) for c in real) = by(u3, e4)
            c1, hc1 = choose(ex3)
            v3 = y3(e / 4)
            ex4: any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(Y(i, w)) if c <= abs(Y(i, w)) else 0, r), r <= e / 4) for i in idx for r in real) for c in real) = by(v3, e4)
            c2, hc2 = choose(ex4)
            c1p: 0 < c1 = L.conjD1(hc1)
            c2p: 0 < c2 = L.conjD1(hc2)
            t1 = L.conjD2(hc1)
            t2 = L.conjD2(hc2)
            c = 2 * max(c1, c2)
            cp: 0 < 2 * max(c1, c2) = by(arith, c1p, c2p)
            for i in idx:
                ex1: any(has_lebesgue_integral(D, m, X(i), r) for r in real) = x1(i)
                ex2: any(has_lebesgue_integral(D, m, Y(i), r) for r in real) = y1(i)
                r1, h1 = choose(ex1)
                r2, h2 = choose(ex2)
                ab1 = L.lebesgue_integral_abs(h1)
                s1, hs1 = choose(ab1)
                ab2 = L.lebesgue_integral_abs(h2)
                s2, hs2 = choose(ab2)
                a1: has_lebesgue_integral(D, m, lambda w: abs(X(i, w)), s1) = L.conjD1(hs1)
                a2: has_lebesgue_integral(D, m, lambda w: abs(Y(i, w)), s2) = L.conjD1(hs2)
                ti = modes_tail_integral(a1, c=max(c1, c2))
                u, hu = choose(L.conjD1(ti))
                tj = modes_tail_integral(a2, c=max(c1, c2))
                v, hv = choose(L.conjD1(tj))
                tk = modes_tail_integral(a1, c=c1)
                u0, hu0 = choose(L.conjD1(tk))
                tl = modes_tail_integral(a2, c=c2)
                v0, hv0 = choose(L.conjD1(tl))
                u0e: u0 <= e / 4 = by(t1(i, u0), hu0)
                v0e: v0 <= e / 4 = by(t2(i, v0), hv0)
                m1: c1 <= max(c1, c2) = by(arith)
                m2: c2 <= max(c1, c2) = by(arith)
                uu: u <= u0 = modes_tail_mono(m1, hu, hu0)
                vv: v <= v0 = modes_tail_mono(m2, hv, hv0)
                su = L.lebesgue_integral_scale(hu, c=2)
                sv = L.lebesgue_integral_scale(hv, c=2)
                sm = L.lebesgue_integral_add(su, sv)
                for r in real:
                    if has_lebesgue_integral(D, m, lambda w: abs(Z(i, w)) if 2 * max(c1, c2) <= abs(Z(i, w)) else 0, r):
                        hr: has_lebesgue_integral(D, m, lambda w: abs(Z(i, w)) if 2 * max(c1, c2) <= abs(Z(i, w)) else 0, r)
                        for w in a:
                            zx: 0 <= abs(X(i, w)) = L.real_abs_pos
                            zy: 0 <= abs(Y(i, w)) = L.real_abs_pos
                            tr: abs(Z(i, w)) <= abs(X(i, w)) + abs(Y(i, w)) = by(arith)
                            thx0 = modes_part_nonneg(x=abs(X(i, w)), P=max(c1, c2) <= abs(X(i, w)))
                            x0: 0 <= (abs(X(i, w)) if max(c1, c2) <= abs(X(i, w)) else 0) = by(thx0, zx)
                            thy0 = modes_part_nonneg(x=abs(Y(i, w)), P=max(c1, c2) <= abs(Y(i, w)))
                            y0: 0 <= (abs(Y(i, w)) if max(c1, c2) <= abs(Y(i, w)) else 0) = by(thy0, zy)
                            if 2 * max(c1, c2) <= abs(Z(i, w)):
                                big: 2 * max(c1, c2) <= abs(Z(i, w))
                                v1: (abs(Z(i, w)) if 2 * max(c1, c2) <= abs(Z(i, w)) else 0) == abs(Z(i, w)) = L.if_P1(big)
                                if abs(Y(i, w)) <= abs(X(i, w)):
                                    o: abs(Y(i, w)) <= abs(X(i, w))
                                    bx1: max(c1, c2) <= abs(X(i, w)) = linarith(big, tr, o)
                                    w1: (abs(X(i, w)) if max(c1, c2) <= abs(X(i, w)) else 0) == abs(X(i, w)) = L.if_P1(bx1)
                                    p1: (abs(Z(i, w)) if 2 * max(c1, c2) <= abs(Z(i, w)) else 0) <= 2 * (abs(X(i, w)) if max(c1, c2) <= abs(X(i, w)) else 0) + 2 * (abs(Y(i, w)) if max(c1, c2) <= abs(Y(i, w)) else 0) = linarith(v1, w1, tr, o, y0)
                                else:
                                    no: ~(abs(Y(i, w)) <= abs(X(i, w)))
                                    by1: max(c1, c2) <= abs(Y(i, w)) = linarith(big, tr, no)
                                    w2: (abs(Y(i, w)) if max(c1, c2) <= abs(Y(i, w)) else 0) == abs(Y(i, w)) = L.if_P1(by1)
                                    p1: (abs(Z(i, w)) if 2 * max(c1, c2) <= abs(Z(i, w)) else 0) <= 2 * (abs(X(i, w)) if max(c1, c2) <= abs(X(i, w)) else 0) + 2 * (abs(Y(i, w)) if max(c1, c2) <= abs(Y(i, w)) else 0) = linarith(v1, w2, tr, no, x0)
                                p0: (abs(Z(i, w)) if 2 * max(c1, c2) <= abs(Z(i, w)) else 0) <= 2 * (abs(X(i, w)) if max(c1, c2) <= abs(X(i, w)) else 0) + 2 * (abs(Y(i, w)) if max(c1, c2) <= abs(Y(i, w)) else 0) = p1
                            else:
                                nb: ~(2 * max(c1, c2) <= abs(Z(i, w)))
                                v1: (abs(Z(i, w)) if 2 * max(c1, c2) <= abs(Z(i, w)) else 0) == 0 = L.if_not_P1(nb)
                                p0: (abs(Z(i, w)) if 2 * max(c1, c2) <= abs(Z(i, w)) else 0) <= 2 * (abs(X(i, w)) if max(c1, c2) <= abs(X(i, w)) else 0) + 2 * (abs(Y(i, w)) if max(c1, c2) <= abs(Y(i, w)) else 0) = linarith(v1, x0, y0)
                            pw: (abs(Z(i, w)) if 2 * max(c1, c2) <= abs(Z(i, w)) else 0) <= 2 * (abs(X(i, w)) if max(c1, c2) <= abs(X(i, w)) else 0) + 2 * (abs(Y(i, w)) if max(c1, c2) <= abs(Y(i, w)) else 0) = p0
                        le: r <= 2 * u + 2 * v = L.lebesgue_integral_mono(hr, sm, pw)
                        re: r <= e = linarith(le, uu, vv, u0e, v0e)
                    q3: implies(has_lebesgue_integral(D, m, lambda w: abs(Z(i, w)) if 2 * max(c1, c2) <= abs(Z(i, w)) else 0, r), r <= e) = auto(re)
            al: all(implies(has_lebesgue_integral(D, m, lambda w: abs(Z(i, w)) if 2 * max(c1, c2) <= abs(Z(i, w)) else 0, r), r <= e) for i in idx for r in real) = auto(q3)
            ex5: any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(Z(i, w)) if c <= abs(Z(i, w)) else 0, r), r <= e) for i in idx for r in real) for c in real) = by(L.conjI(cp, al), witness=2 * max(c1, c2))
    ht: all(implies(0 < e, any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(Z(i, w)) if c <= abs(Z(i, w)) else 0, r), r <= e) for i in idx for r in real) for c in real)) for e in real) = auto(ex5)
    for e in real:
        if 0 < e:
            ep: 0 < e
            e2: 0 < e / 2 = linarith(ep)
            mx = modes_ui_min(h, hx, e2)
            c1, hc1 = choose(mx)
            my = modes_ui_min(h, hy, e2)
            c2, hc2 = choose(my)
            c1p: 0 < c1 = L.conjD1(hc1)
            c2p: 0 < c2 = L.conjD1(hc2)
            t1 = L.conjD2(hc1)
            t2 = L.conjD2(hc2)
            cp: 0 < min(c1, c2) = by(arith, c1p, c2p)
            c0: 0 <= min(c1, c2) = linarith(cp)
            d1: 0 <= c1 = linarith(c1p)
            d2: 0 <= c2 = linarith(c2p)
            for i in idx:
                ex1: any(has_lebesgue_integral(D, m, X(i), r) for r in real) = x1(i)
                ex2: any(has_lebesgue_integral(D, m, Y(i), r) for r in real) = y1(i)
                r1, h1 = choose(ex1)
                r2, h2 = choose(ex2)
                ab1 = L.lebesgue_integral_abs(h1)
                s1, hs1 = choose(ab1)
                ab2 = L.lebesgue_integral_abs(h2)
                s2, hs2 = choose(ab2)
                a1: has_lebesgue_integral(D, m, lambda w: abs(X(i, w)), s1) = L.conjD1(hs1)
                a2: has_lebesgue_integral(D, m, lambda w: abs(Y(i, w)), s2) = L.conjD1(hs2)
                mi = modes_min_integral(a1, d1)
                u, hu = choose(mi)
                mj = modes_min_integral(a2, d2)
                v, hv = choose(mj)
                ue: u <= e / 2 = by(t1(i, u), hu)
                ve: v <= e / 2 = by(t2(i, v), hv)
                sm = L.lebesgue_integral_add(hu, hv)
                for r in real:
                    if has_lebesgue_integral(D, m, lambda w: min(abs(Z(i, w)), min(c1, c2)), r):
                        hr: has_lebesgue_integral(D, m, lambda w: min(abs(Z(i, w)), min(c1, c2)), r)
                        for w in a:
                            zx: 0 <= abs(X(i, w)) = L.real_abs_pos
                            zy: 0 <= abs(Y(i, w)) = L.real_abs_pos
                            tr: abs(Z(i, w)) <= abs(X(i, w)) + abs(Y(i, w)) = by(arith)
                            pw: min(abs(Z(i, w)), min(c1, c2)) <= min(abs(X(i, w)), c1) + min(abs(Y(i, w)), c2) = by(arith, tr, zx, zy, c1p, c2p)
                        le: r <= u + v = L.lebesgue_integral_mono(hr, sm, pw)
                        re: r <= e = linarith(le, ue, ve)
                    q4: implies(has_lebesgue_integral(D, m, lambda w: min(abs(Z(i, w)), min(c1, c2)), r), r <= e) = auto(re)
            al2: all(implies(has_lebesgue_integral(D, m, lambda w: min(abs(Z(i, w)), min(c1, c2)), r), r <= e) for i in idx for r in real) = auto(q4)
            ex6: any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: min(abs(Z(i, w)), c), r), r <= e) for i in idx for r in real) for c in real) = by(L.conjI(cp, al2), witness=min(c1, c2))
    hm: all(implies(0 < e, any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: min(abs(Z(i, w)), c), r), r <= e) for i in idx for r in real) for c in real)) for e in real) = auto(ex6)
    return modes_ui_of_min(h, hi, hb, ht, hm)


@theorem(theory='convergence_modes')
def uniformly_integrable_small_sets(D: Set[Set[a]], m: "'a set ⇒ real", X: "'i ⇒ 'a ⇒ real", e: real):
    "On sets of small measure the integrals of a uniformly integrable family are uniformly small (Tao, Exercise 1.5.11)."
    h, hu, ep = given(is_measure(D, m), uniformly_integrable(D, m, X), 0 < e)
    show(any((0 < d) and all(implies(A in D, implies(m(A) <= d, implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if w in A else 0, r), r <= e))) for i in idx for A in sets for r in real) for d in real))
    p = modes_ui_parts(hu)
    p1 = L.conjD1(p)
    p3 = L.conjD1(L.conjD2(L.conjD2(p)))
    e2: 0 < e / 2 = linarith(ep)
    x3 = p3(e / 2)
    ex3: any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if c <= abs(X(i, w)) else 0, r), r <= e / 2) for i in idx for r in real) for c in real) = by(x3, e2)
    c, hc = choose(ex3)
    cp: 0 < c = L.conjD1(hc)
    ct = L.conjD2(hc)
    c0: 0 <= c = linarith(cp)
    sf = modes_small_factor(e2, c0)
    k, hk = choose(sf)
    kp: 0 < k = L.conjD1(hk)
    kc: k * c <= e / 2 = L.conjD2(hk)
    for i in idx:
        x1: any(has_lebesgue_integral(D, m, X(i), r) for r in real) = p1(i)
        r0, h0 = choose(x1)
        ab = L.lebesgue_integral_abs(h0)
        s, hs = choose(ab)
        ha: has_lebesgue_integral(D, m, lambda w: abs(X(i, w)), s) = L.conjD1(hs)
        ti = modes_tail_integral(ha, c=c)
        t, htt = choose(L.conjD1(ti))
        te: t <= e / 2 = by(ct(i, t), htt)
        for A in sets:
            for r in real:
                if A in D:
                    hA: A in D
                    if m(A) <= k:
                        hm: m(A) <= k
                        ind = L.lebesgue_integral_indicator(h, hA, c0)
                        sm = L.lebesgue_integral_add(htt, ind)
                        if has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if w in A else 0, r):
                            hr: has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if w in A else 0, r)
                            for w in a:
                                z: 0 <= abs(X(i, w)) = L.real_abs_pos
                                th = modes_part_nonneg(x=abs(X(i, w)), P=c <= abs(X(i, w)))
                                x0: 0 <= (abs(X(i, w)) if c <= abs(X(i, w)) else 0) = by(th, z)
                                if w in A:
                                    wa: w in A
                                    v: (abs(X(i, w)) if w in A else 0) == abs(X(i, w)) = L.if_P1(wa)
                                    u: (c if w in A else 0) == c = L.if_P1(wa)
                                    if c <= abs(X(i, w)):
                                        big: c <= abs(X(i, w))
                                        u2: (abs(X(i, w)) if c <= abs(X(i, w)) else 0) == abs(X(i, w)) = L.if_P1(big)
                                        p1a: (abs(X(i, w)) if w in A else 0) <= (abs(X(i, w)) if c <= abs(X(i, w)) else 0) + (c if w in A else 0) = linarith(v, u, u2, c0)
                                    else:
                                        nb: ~(c <= abs(X(i, w)))
                                        p1a: (abs(X(i, w)) if w in A else 0) <= (abs(X(i, w)) if c <= abs(X(i, w)) else 0) + (c if w in A else 0) = linarith(v, u, nb, x0)
                                    p0: (abs(X(i, w)) if w in A else 0) <= (abs(X(i, w)) if c <= abs(X(i, w)) else 0) + (c if w in A else 0) = p1a
                                else:
                                    nwa: ~(w in A)
                                    v: (abs(X(i, w)) if w in A else 0) == 0 = L.if_not_P1(nwa)
                                    u: (c if w in A else 0) == 0 = L.if_not_P1(nwa)
                                    p0: (abs(X(i, w)) if w in A else 0) <= (abs(X(i, w)) if c <= abs(X(i, w)) else 0) + (c if w in A else 0) = linarith(v, u, x0)
                                pw: (abs(X(i, w)) if w in A else 0) <= (abs(X(i, w)) if c <= abs(X(i, w)) else 0) + (c if w in A else 0) = p0
                            le: r <= t + c * m(A) = L.lebesgue_integral_mono(hr, sm, pw)
                            mm: c * m(A) <= k * c = by(arith, hm, cp)
                            re: r <= e = linarith(le, mm, kc, te)
                q: implies(A in D, implies(m(A) <= k, implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if w in A else 0, r), r <= e))) = auto(re)
    al: all(implies(A in D, implies(m(A) <= k, implies(has_lebesgue_integral(D, m, lambda w: abs(X(i, w)) if w in A else 0, r), r <= e))) for i in idx for A in sets for r in real) = auto(q)
    return by(L.conjI(kp, al), witness=k)


@theorem(theory='convergence_modes')
def modes_null_bound(r: "nat ⇒ real"):
    "A null sequence is eventually below every positive number."
    lim = given(seq_lim(r, 0))
    show(all(implies(0 < e, any(all(implies(N <= n, r(n) <= e) for n in nat) for N in nat)) for e in real))
    ul = L.seq_lim_def(lim)
    for e in real:
        if 0 < e:
            ep: 0 < e
            ux = ul(e)
            near: any(all(implies(N <= n, abs(r(n) - 0) < e) for n in nat) for N in nat) = by(ux, ep)
            N, hN = choose(near)
            for n in nat:
                if N <= n:
                    ge: N <= n
                    y: abs(r(n) - 0) < e = by(hN, ge)
                    v: r(n) <= e = by(arith, y)
                q: implies(N <= n, r(n) <= e) = auto(v)
            al: all(implies(N <= n, r(n) <= e) for n in nat) = auto(q)
            ex: any(all(implies(N <= n, r(n) <= e) for n in nat) for N in nat) = by(al, witness=N)
    return auto(ex)


@theorem(theory='convergence_modes')
def modes_ui_of_null(D: Set[Set[a]], m: "'a set ⇒ real", Y: "nat ⇒ 'a ⇒ real", r: "nat ⇒ real"):
    "A sequence whose integrals of the absolute value tend to zero is uniformly integrable."
    h, hi, hr, lim = given(is_measure(D, m), all(any(has_lebesgue_integral(D, m, Y(n), s) for s in real) for n in nat),
        all(has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)), r(n)) for n in nat), seq_lim(r, 0))
    show(uniformly_integrable(D, m, Y))

    def V(n: nat, w: a):
        return abs(Y(n, w))

    for n in nat:
        vn: has_lebesgue_integral(D, m, V(n), r(n)) = by(hr(n))
        for w in a:
            nn0: 0 <= abs(Y(n, w)) = L.real_abs_pos
    vns: all(has_lebesgue_integral(D, m, V(n), r(n)) for n in nat) = auto(vn)
    near: all(implies(0 < e, any(all(implies(N <= n, r(n) <= e) for n in nat) for N in nat)) for e in real) = modes_null_bound(lim)
    for e in real:
        if 0 < e:
            ep: 0 < e
            x0: any(all(implies(N <= n, r(n) <= e) for n in nat) for N in nat) = by(near(e), ep)
            N, hN = choose(x0)

            def G(w: a):
                return psum(lambda n: abs(Y(n, w)), N)

            gi0: has_lebesgue_integral(D, m, lambda w: psum(lambda n: V(n, w), N), psum(r, N)) = L.ae_psum_integral(h, vns)
            gi: has_lebesgue_integral(D, m, G, psum(r, N)) = by(gi0)
            ab = L.lebesgue_integral_abs(gi)
            g, hg = choose(ab)
            ga: has_lebesgue_integral(D, m, lambda w: abs(G(w)), g) = L.conjD1(hg)
            t1 = modes_one_tail(ga, ep)
            c, hc = choose(t1)
            cp: 0 < c = L.conjD1(hc)
            ct = L.conjD2(hc)
            t2 = modes_one_small(ga, ep)
            d, hd = choose(t2)
            dp: 0 < d = L.conjD1(hd)
            dt = L.conjD2(hd)
            ti = modes_tail_integral(ga, c=c)
            tg, htg = choose(L.conjD1(ti))
            tge: tg <= e = by(ct(tg), htg)
            d0: 0 <= d = linarith(dp)
            mi = modes_min_integral(ga, d0)
            sg, hsg = choose(mi)
            sge: sg <= e = by(dt(sg), hsg)
            for n in nat:
                for w in a:
                    z: 0 <= abs(Y(n, w)) = L.real_abs_pos
                    for j in nat:
                        zj: 0 <= abs(Y(j, w)) = L.real_abs_pos
                    nn: all(0 <= abs(Y(j, w)) for j in nat) = auto(zj)
                    if n < N:
                        lt: n < N
                        th = modes_term_le_psum(u=Fn[nat, real](lambda j: abs(Y(j, w))), k=n, n=N)
                        u1: abs(Y(n, w)) <= psum(lambda j: abs(Y(j, w)), N) = by(th, nn, lt)
                        u2: abs(Y(n, w)) <= abs(G(w)) = by(arith, u1)
                    q: implies(n < N, abs(Y(n, w)) <= abs(G(w))) = auto(u2)
                under: all(implies(n < N, abs(Y(n, w)) <= abs(G(w))) for w in a) = auto(q)
                for s in real:
                    if has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)) if c <= abs(Y(n, w)) else 0, s):
                        hs: has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)) if c <= abs(Y(n, w)) else 0, s)
                        if n < N:
                            lt: n < N
                            for w in a:
                                le0: abs(Y(n, w)) <= abs(G(w)) = by(under(w), lt)
                                z: 0 <= abs(Y(n, w)) = L.real_abs_pos
                                z2: 0 <= abs(G(w)) = L.real_abs_pos
                                if c <= abs(Y(n, w)):
                                    big: c <= abs(Y(n, w))
                                    big2: c <= abs(G(w)) = linarith(big, le0)
                                    v1: (abs(Y(n, w)) if c <= abs(Y(n, w)) else 0) == abs(Y(n, w)) = L.if_P1(big)
                                    v2: (abs(G(w)) if c <= abs(G(w)) else 0) == abs(G(w)) = L.if_P1(big2)
                                    p0: (abs(Y(n, w)) if c <= abs(Y(n, w)) else 0) <= (abs(G(w)) if c <= abs(G(w)) else 0) = linarith(v1, v2, le0)
                                else:
                                    nb: ~(c <= abs(Y(n, w)))
                                    v1: (abs(Y(n, w)) if c <= abs(Y(n, w)) else 0) == 0 = L.if_not_P1(nb)
                                    th2 = modes_part_nonneg(x=abs(G(w)), P=c <= abs(G(w)))
                                    y0: 0 <= (abs(G(w)) if c <= abs(G(w)) else 0) = by(th2, z2)
                                    p0: (abs(Y(n, w)) if c <= abs(Y(n, w)) else 0) <= (abs(G(w)) if c <= abs(G(w)) else 0) = linarith(v1, y0)
                                pw: (abs(Y(n, w)) if c <= abs(Y(n, w)) else 0) <= (abs(G(w)) if c <= abs(G(w)) else 0) = p0
                            le: s <= tg = L.lebesgue_integral_mono(hs, htg, pw)
                            se0: s <= e = linarith(le, tge)
                        else:
                            ge: ~(n < N)
                            ge2: N <= n = by(arith, ge)
                            re: r(n) <= e = by(hN(n), ge2)
                            for w in a:
                                z: 0 <= abs(Y(n, w)) = L.real_abs_pos
                                if c <= abs(Y(n, w)):
                                    big: c <= abs(Y(n, w))
                                    v1: (abs(Y(n, w)) if c <= abs(Y(n, w)) else 0) == abs(Y(n, w)) = L.if_P1(big)
                                    p1: (abs(Y(n, w)) if c <= abs(Y(n, w)) else 0) <= abs(Y(n, w)) = linarith(v1)
                                else:
                                    nb: ~(c <= abs(Y(n, w)))
                                    v1: (abs(Y(n, w)) if c <= abs(Y(n, w)) else 0) == 0 = L.if_not_P1(nb)
                                    p1: (abs(Y(n, w)) if c <= abs(Y(n, w)) else 0) <= abs(Y(n, w)) = linarith(v1, z)
                                pw: (abs(Y(n, w)) if c <= abs(Y(n, w)) else 0) <= abs(Y(n, w)) = p1
                            le: s <= r(n) = L.lebesgue_integral_mono(hs, hr(n), pw)
                            se0: s <= e = linarith(le, re)
                        se: s <= e = se0
                    q2: implies(has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)) if c <= abs(Y(n, w)) else 0, s), s <= e) = auto(se)
                for s in real:
                    if has_lebesgue_integral(D, m, lambda w: min(abs(Y(n, w)), d), s):
                        hs: has_lebesgue_integral(D, m, lambda w: min(abs(Y(n, w)), d), s)
                        if n < N:
                            lt: n < N
                            for w in a:
                                le0: abs(Y(n, w)) <= abs(G(w)) = by(under(w), lt)
                                pw: min(abs(Y(n, w)), d) <= min(abs(G(w)), d) = by(arith, le0)
                            le: s <= sg = L.lebesgue_integral_mono(hs, hsg, pw)
                            se0: s <= e = linarith(le, sge)
                        else:
                            ge: ~(n < N)
                            ge2: N <= n = by(arith, ge)
                            re: r(n) <= e = by(hN(n), ge2)
                            for w in a:
                                pw: min(abs(Y(n, w)), d) <= abs(Y(n, w)) = by(arith)
                            le: s <= r(n) = L.lebesgue_integral_mono(hs, hr(n), pw)
                            se0: s <= e = linarith(le, re)
                        se: s <= e = se0
                    q3: implies(has_lebesgue_integral(D, m, lambda w: min(abs(Y(n, w)), d), s), s <= e) = auto(se)
            a1: all(implies(has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)) if c <= abs(Y(n, w)) else 0, s), s <= e) for n in nat for s in real) = auto(q2)
            a2: all(implies(has_lebesgue_integral(D, m, lambda w: min(abs(Y(n, w)), d), s), s <= e) for n in nat for s in real) = auto(q3)
            e1x: any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)) if c <= abs(Y(n, w)) else 0, s), s <= e) for n in nat for s in real) for c in real) = by(L.conjI(cp, a1), witness=c)
            e2x: any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: min(abs(Y(n, w)), c), s), s <= e) for n in nat for s in real) for c in real) = by(L.conjI(dp, a2), witness=d)
    ht: all(implies(0 < e, any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)) if c <= abs(Y(n, w)) else 0, s), s <= e) for n in nat for s in real) for c in real)) for e in real) = auto(e1x)
    hm: all(implies(0 < e, any((0 < c) and all(implies(has_lebesgue_integral(D, m, lambda w: min(abs(Y(n, w)), c), s), s <= e) for n in nat for s in real) for c in real)) for e in real) = auto(e2x)
    one: 0 < real(1) = linarith
    y0: any(all(implies(N <= n, r(n) <= 1) for n in nat) for N in nat) = by(near(1), one)
    N, hN = choose(y0)
    gi0: has_lebesgue_integral(D, m, lambda w: psum(lambda n: V(n, w), N), psum(r, N)) = L.ae_psum_integral(h, vns)

    def H(w: a):
        return psum(lambda n: abs(Y(n, w)), N)

    gi: has_lebesgue_integral(D, m, H, psum(r, N)) = by(gi0)
    for n in nat:
        for s in real:
            if has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)), s):
                hs: has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)), s)
                sr: s == r(n) = L.lebesgue_integral_unique(hs, hr(n))
                if n < N:
                    lt: n < N
                    for w in a:
                        for j in nat:
                            zj: 0 <= abs(Y(j, w)) = L.real_abs_pos
                        nn: all(0 <= abs(Y(j, w)) for j in nat) = auto(zj)
                        th = modes_term_le_psum(u=Fn[nat, real](lambda j: abs(Y(j, w))), k=n, n=N)
                        pw: abs(Y(n, w)) <= H(w) = by(th, nn, lt)
                    le: s <= psum(r, N) = L.lebesgue_integral_mono(hs, gi, pw)
                    b0: s <= max(1, psum(r, N)) = by(arith, le)
                else:
                    ge: ~(n < N)
                    ge2: N <= n = by(arith, ge)
                    re: r(n) <= 1 = by(hN(n), ge2)
                    b0: s <= max(1, psum(r, N)) = by(arith, sr, re)
                sb: s <= max(1, psum(r, N)) = b0
            q4: implies(has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)), s), s <= max(1, psum(r, N))) = auto(sb)
    hb: all(implies(has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)), s), s <= max(1, psum(r, N))) for n in nat for s in real) = auto(q4)
    return modes_ui_of_min(h, hi, hb, ht, hm)


@theorem(theory='convergence_modes')
def modes_lim_of_le(r: "nat ⇒ real"):
    "A limit at zero with a non-strict bound."
    near = given(all(implies(0 < e, any(all(implies(N <= n, abs(r(n) - 0) <= e) for n in nat) for N in nat)) for e in real))
    show(seq_lim(r, 0))
    for e in real:
        if 0 < e:
            ep: 0 < e
            e2: 0 < e / 2 = linarith(ep)
            x0 = near(e / 2)
            x1: any(all(implies(N <= n, abs(r(n) - 0) <= e / 2) for n in nat) for N in nat) = by(x0, e2)
            N, hN = choose(x1)
            for n in nat:
                if N <= n:
                    ge: N <= n
                    y: abs(r(n) - 0) <= e / 2 = by(hN(n), ge)
                    v: abs(r(n) - 0) < e = by(arith, y, ep)
                q: implies(N <= n, abs(r(n) - 0) < e) = auto(v)
            al: all(implies(N <= n, abs(r(n) - 0) < e) for n in nat) = auto(q)
            ex: any(all(implies(N <= n, abs(r(n) - 0) < e) for n in nat) for N in nat) = by(al, witness=N)
    g: all(implies(0 < e, any(all(implies(N <= n, abs(r(n) - 0) < e) for n in nat) for N in nat)) for e in real) = auto(ex)
    return by(L.seq_lim_def, g)


@theorem(theory='convergence_modes')
def modes_abs_integral_nonneg(D: Set[Set[a]], m: "'a set ⇒ real", Y: "'a ⇒ real", r: real):
    "The integral of an absolute value is not negative."
    hr = given(has_lebesgue_integral(D, m, lambda w: abs(Y(w)), r))
    show(0 <= r)
    zi = L.lebesgue_integral_scale(hr, c=real(0))
    for w in a:
        z: 0 <= abs(Y(w)) = L.real_abs_pos
        pw: real(0) * abs(Y(w)) <= abs(Y(w)) = by(arith, z)
    le: real(0) * r <= r = L.lebesgue_integral_mono(zi, hr, pw)
    return by(arith, le)


@theorem(theory='convergence_modes')
def modes_min_one(D: Set[Set[a]], m: "'a set ⇒ real", Y: "nat ⇒ 'a ⇒ real", n: nat, v: real, c: real, e: real):
    "The truncated integral of one member of a family is bounded by the family bound."
    hv, c0, ct = given(has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)), v), 0 <= c,
        all(implies(has_lebesgue_integral(D, m, lambda w: min(abs(Y(i, w)), c), s), s <= e) for i in nat for s in real))
    show(any((has_lebesgue_integral(D, m, lambda w: min(abs(Y(n, w)), c), s) and s <= e) for s in real))
    mi = modes_min_integral(hv, c0)
    s, hs = choose(mi)
    b: s <= e = by(ct(n, s), hs)
    return by(L.conjI(hs, b), witness=s)


@theorem(theory='convergence_modes')
def modes_set_integral(D: Set[Set[a]], m: "'a set ⇒ real", X: "'a ⇒ real", v: real, A: Set[a]):
    "The integral of the absolute value over a set of finite measure exists."
    h, hv, hA = given(is_measure(D, m), has_lebesgue_integral(D, m, lambda w: abs(X(w)), v), A in D)
    show(any(has_lebesgue_integral(D, m, lambda w: abs(X(w)) if w in A else 0, s) for s in real))
    am: A in measurable_sets(D) = L.measure_measurable_finite(h, hA)
    return L.lint_restrict(hv, am)


@theorem(theory='convergence_modes')
def modes_ui_null(D: Set[Set[a]], m: "'a set ⇒ real", Y: "nat ⇒ 'a ⇒ real"):
    "A uniformly integrable sequence that tends to zero in measure has integrals of the absolute value tending to zero."
    h, hu, lvl = given(is_measure(D, m), uniformly_integrable(D, m, Y),
        all(implies(0 < e, any(all(implies(N <= n, {w for w in a if e <= abs(Y(n, w))} in D) for n in nat) for N in nat) and seq_lim(lambda n: m({w for w in a if e <= abs(Y(n, w))}), 0)) for e in real))
    show(any(all(has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)), r(n)) for n in nat) and seq_lim(r, 0) for r in coeffs))
    p = modes_ui_parts(hu)
    p1 = L.conjD1(p)
    for n in nat:
        x1: any(has_lebesgue_integral(D, m, Y(n), s) for s in real) = p1(n)
        r0, h0 = choose(x1)
        ab = L.lebesgue_integral_abs(h0)
        s0, hs0 = choose(ab)
        ha: has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)), s0) = L.conjD1(hs0)
        ex: any(has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)), s) for s in real) = by(ha, witness=s0)
    pick: any(all(has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)), r(n)) for n in nat) for r in coeffs) = by(L.skolem_thm, ex)
    r, hr = choose(pick)
    for e in real:
        if 0 < e:
            ep: 0 < e
            e2: 0 < e / 2 = linarith(ep)
            t1 = modes_ui_min(h, hu, e2)
            c, hcc = choose(t1)
            cp: 0 < c = L.conjD1(hcc)
            ct = L.conjD2(hcc)
            t2 = uniformly_integrable_small_sets(h, hu, e2)
            d, hd = choose(t2)
            dp: 0 < d = L.conjD1(hd)
            dt = L.conjD2(hd)
            lc = lvl(c)
            lcc: any(all(implies(N <= n, {w for w in a if c <= abs(Y(n, w))} in D) for n in nat) for N in nat) and seq_lim(lambda n: m({w for w in a if c <= abs(Y(n, w))}), 0) = by(lc, cp)
            N1, inD = choose(L.conjD1(lcc))
            lim0 = L.conjD2(lcc)
            x0 = modes_null_bound(lim0)
            x1 = x0(d)
            x2: any(all(implies(N <= n, m({w for w in a if c <= abs(Y(n, w))}) <= d) for n in nat) for N in nat) = by(x1, dp)
            N2, hN = choose(x2)
            for n in nat:
                if N1 + N2 <= n:
                    ge: N1 + N2 <= n
                    g1: N1 <= n = by(arith, ge)
                    g2: N2 <= n = by(arith, ge)
                    mle: m({w for w in a if c <= abs(Y(n, w))}) <= d = by(hN(n), g2)
                    hA: {w for w in a if c <= abs(Y(n, w))} in D = by(inD(n), g1)
                    mi: any((has_lebesgue_integral(D, m, lambda w: min(abs(Y(n, w)), c), s) and s <= e / 2) for s in real) = by(modes_min_one(hr(n), L.real_lt_imp_le(cp), ct))
                    s1, hs1 = choose(mi)
                    h1: has_lebesgue_integral(D, m, lambda w: min(abs(Y(n, w)), c), s1) = L.conjD1(hs1)
                    b1: s1 <= e / 2 = L.conjD2(hs1)
                    si = modes_set_integral(h, hr(n), hA)
                    s2, h2 = choose(si)
                    b2: s2 <= e / 2 = by(dt(n, {w for w in a if c <= abs(Y(n, w))}, s2), hA, mle, h2)
                    sm = L.lebesgue_integral_add(h1, h2)
                    for w in a:
                        z: 0 <= abs(Y(n, w)) = L.real_abs_pos
                        if c <= abs(Y(n, w)):
                            big: c <= abs(Y(n, w))
                            mc: (w in {w for w in a if c <= abs(Y(n, w))}) == (c <= abs(Y(n, w))) = L.member_collect
                            wa: w in {w for w in a if c <= abs(Y(n, w))} = by(mc, big)
                            v: (abs(Y(n, w)) if w in {w for w in a if c <= abs(Y(n, w))} else 0) == abs(Y(n, w)) = L.if_P1(wa)
                            mn: 0 <= min(abs(Y(n, w)), c) = by(arith, z, cp)
                            p0: abs(Y(n, w)) <= min(abs(Y(n, w)), c) + (abs(Y(n, w)) if w in {w for w in a if c <= abs(Y(n, w))} else 0) = linarith(v, mn)
                        else:
                            nb: ~(c <= abs(Y(n, w)))
                            mc: (w in {w for w in a if c <= abs(Y(n, w))}) == (c <= abs(Y(n, w))) = L.member_collect
                            nwa: ~(w in {w for w in a if c <= abs(Y(n, w))}) = by(mc, nb)
                            v: (abs(Y(n, w)) if w in {w for w in a if c <= abs(Y(n, w))} else 0) == 0 = L.if_not_P1(nwa)
                            le0: abs(Y(n, w)) <= c = by(arith, nb)
                            mn: min(abs(Y(n, w)), c) == abs(Y(n, w)) = by(arith, le0)
                            p0: abs(Y(n, w)) <= min(abs(Y(n, w)), c) + (abs(Y(n, w)) if w in {w for w in a if c <= abs(Y(n, w))} else 0) = linarith(v, mn)
                        pw: abs(Y(n, w)) <= min(abs(Y(n, w)), c) + (abs(Y(n, w)) if w in {w for w in a if c <= abs(Y(n, w))} else 0) = p0
                    le: r(n) <= s1 + s2 = L.lebesgue_integral_mono(hr(n), sm, pw)
                    fin: r(n) <= e = linarith(le, b1, b2)
                    y0: 0 <= r(n) = modes_abs_integral_nonneg(hr(n))
                    y: abs(r(n) - 0) <= e = by(arith, fin, y0)
                q: implies(N1 + N2 <= n, abs(r(n) - 0) <= e) = auto(y)
            al: all(implies(N1 + N2 <= n, abs(r(n) - 0) <= e) for n in nat) = auto(q)
            near0: any(all(implies(N <= n, abs(r(n) - 0) <= e) for n in nat) for N in nat) = by(al, witness=N1 + N2)
    nr: all(implies(0 < e, any(all(implies(N <= n, abs(r(n) - 0) <= e) for n in nat) for N in nat)) for e in real) = auto(near0)
    lim: seq_lim(r, 0) = by(modes_lim_of_le, nr)
    return by(L.conjI(hr, lim), witness=r)


@theorem(theory='convergence_modes')
def modes_ui_cong(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", W: "nat ⇒ 'a ⇒ real"):
    "Pointwise equal families are uniformly integrable together."
    hu, eq = given(uniformly_integrable(D, m, X), all(X(n, w) == W(n, w) for n in nat for w in a))
    show(uniformly_integrable(D, m, W))
    for n in nat:
        for w in a:
            p: X(n, w) == W(n, w) = by(eq(n, w))
        ew: all(X(n, w) == W(n, w) for w in a) = auto(p)
        f: X(n) == W(n) = L.extension(ew)
    g: all(X(n) == W(n) for n in nat) = auto(f)
    q: X == W = L.extension(g)
    return by(q, hu)


@theorem(theory='convergence_modes')
def modes_ui_constant(D: Set[Set[a]], m: "'a set ⇒ real", Z: "'a ⇒ real"):
    "One integrable function repeated along the natural numbers is uniformly integrable."
    h, hz = given(is_measure(D, m), any(has_lebesgue_integral(D, m, Z, z) for z in real))
    show(uniformly_integrable(D, m, Fn[nat, a, real](lambda n, w: Z(w))))
    z, hzz = choose(hz)
    ab = L.lebesgue_integral_abs(hzz)
    g, hg = choose(ab)
    ha: has_lebesgue_integral(D, m, lambda w: abs(Z(w)), g) = L.conjD1(hg)
    for w in a:
        le: abs(Z(w)) <= abs(Z(w)) = by(arith)
    pt: all(abs(Z(w)) <= abs(Z(w)) for w in a) = auto(le)
    ae: almost_everywhere(D, m, lambda w: abs(Z(w)) <= abs(Z(w))) = L.ae_all(h, pt)
    zl: has_lebesgue_integral(D, m, lambda w: Z(w), z) = by(hzz)
    zx: any(has_lebesgue_integral(D, m, lambda w: Z(w), r) for r in real) = by(zl, witness=z)
    for n in nat:
        x: any(has_lebesgue_integral(D, m, lambda w: Z(w), r) for r in real) = zx
        y: almost_everywhere(D, m, lambda w: abs(Z(w)) <= abs(Z(w))) = ae
    xa: all(any(has_lebesgue_integral(D, m, lambda w: Z(w), r) for r in real) for n in nat) = auto(x)
    ya: all(almost_everywhere(D, m, lambda w: abs(Z(w)) <= abs(Z(w))) for n in nat) = auto(y)
    return uniformly_integrable_dominated(ha, xa, ya)


@theorem(theory='convergence_modes')
def modes_vitali_forward(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real"):
    "Convergence in L^1 to an integrable function makes the sequence uniformly integrable."
    h, hz, l1 = given(is_measure(D, m), any(has_lebesgue_integral(D, m, Z, z) for z in real), converges_in_l1(D, m, X, Z))
    show(uniformly_integrable(D, m, X))
    d0 = L.converges_in_l1_def(l1)
    hi = L.conjD1(d0)
    r, hr = choose(L.conjD2(d0))
    r1 = L.conjD1(hr)
    lim = L.conjD2(hr)

    def Y(n: nat, w: a):
        return X(n, w) - Z(w)

    for n in nat:
        x: any(has_lebesgue_integral(D, m, Y(n), s) for s in real) = by(hi(n))
        y: has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)), r(n)) = by(r1(n))
    xa: all(any(has_lebesgue_integral(D, m, Y(n), s) for s in real) for n in nat) = auto(x)
    ya: all(has_lebesgue_integral(D, m, lambda w: abs(Y(n, w)), r(n)) for n in nat) = auto(y)
    uy = modes_ui_of_null(h, xa, ya, lim)
    uz: uniformly_integrable(D, m, Fn[nat, a, real](lambda n, w: Z(w))) = modes_ui_constant(h, hz)
    ua = uniformly_integrable_add(h, uy, uz, X=Fn[nat, a, real](lambda n, w: X(n, w) - Z(w)), Y=Fn[nat, a, real](lambda n, w: Z(w)))
    for n in nat:
        for w in a:
            e1: (X(n, w) - Z(w)) + Z(w) == X(n, w) = by(arith)
    eq: all((X(n, w) - Z(w)) + Z(w) == X(n, w) for n in nat for w in a) = auto(e1)
    return modes_ui_cong(ua, eq)


@theorem(theory='convergence_modes')
def modes_seq_lim_abs(u: "nat ⇒ real", l: real):
    "The absolute values of a convergent sequence converge."
    lim = given(seq_lim(u, l))
    show(seq_lim(lambda n: abs(u(n)), abs(l)))
    ul = L.seq_lim_def(lim)
    for e in real:
        if 0 < e:
            ep: 0 < e
            ux = ul(e)
            near: any(all(implies(N <= n, abs(u(n) - l) < e) for n in nat) for N in nat) = by(ux, ep)
            N, hN = choose(near)
            for n in nat:
                if N <= n:
                    ge: N <= n
                    y: abs(u(n) - l) < e = by(hN, ge)
                    v: abs(abs(u(n)) - abs(l)) < e = by(arith, y)
                q: implies(N <= n, abs(abs(u(n)) - abs(l)) < e) = auto(v)
            al: all(implies(N <= n, abs(abs(u(n)) - abs(l)) < e) for n in nat) = auto(q)
            ex: any(all(implies(N <= n, abs(abs(u(n)) - abs(l)) < e) for n in nat) for N in nat) = by(al, witness=N)
    g: all(implies(0 < e, any(all(implies(N <= n, abs(abs(u(n)) - abs(l)) < e) for n in nat) for N in nat)) for e in real) = auto(ex)
    return by(L.seq_lim_def, g)


@theorem(theory='convergence_modes')
def modes_vitali_backward(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real"):
    "A uniformly integrable sequence that converges in measure converges in L^1 to an integrable function."
    h, hu, rz, hc = given(is_measure(D, m), uniformly_integrable(D, m, X), random_var(measurable_sets(D), Z), converges_in_measure(D, m, X, Z))
    show(any(has_lebesgue_integral(D, m, Z, z) for z in real) and converges_in_l1(D, m, X, Z))
    sg = L.sigma_algebra_measurable_sets(h)
    p = modes_ui_parts(hu)
    p1 = L.conjD1(p)
    b, hb = choose(L.conjD1(L.conjD2(p)))
    rs = riesz_subsequence(h, hc)
    r, hr = choose(rs)
    ae: almost_everywhere(D, m, lambda w: seq_lim(lambda k: X(r(k), w), Z(w))) = L.conjD2(L.conjD2(hr))
    for k in nat:
        x1: any(has_lebesgue_integral(D, m, X(r(k)), s) for s in real) = p1(r(k))
        r0, h0 = choose(x1)
        ab = L.lebesgue_integral_abs(h0)
        s0, hs0 = choose(ab)
        ha: has_lebesgue_integral(D, m, lambda w: abs(X(r(k), w)), s0) = L.conjD1(hs0)
        ex: any(has_lebesgue_integral(D, m, lambda w: abs(X(r(k), w)), s) for s in real) = by(ha, witness=s0)
    pick: any(all(has_lebesgue_integral(D, m, lambda w: abs(X(r(k), w)), q(k)) for k in nat) for q in coeffs) = by(L.skolem_thm, ex)
    q, hq = choose(pick)
    for k in nat:
        for w in a:
            z0: 0 <= abs(X(r(k), w)) = L.real_abs_pos
        zz: all(0 <= abs(X(r(k), w)) for w in a) = auto(z0)
        za: almost_everywhere(D, m, lambda w: 0 <= abs(X(r(k), w))) = L.ae_all(h, zz)
    pos: all(almost_everywhere(D, m, lambda w: 0 <= abs(X(r(k), w))) for k in nat) = auto(za)
    az: random_var(measurable_sets(D), lambda w: abs(Z(w))) = L.rv_abs(sg, rz)
    for w in a:
        if seq_lim(lambda k: X(r(k), w), Z(w)):
            sl: seq_lim(lambda k: X(r(k), w), Z(w))
            al: seq_lim(lambda k: abs(X(r(k), w)), abs(Z(w))) = modes_seq_lim_abs(sl)
        t: implies(seq_lim(lambda k: X(r(k), w), Z(w)), seq_lim(lambda k: abs(X(r(k), w)), abs(Z(w)))) = auto(al)
    tr: all(implies(seq_lim(lambda k: X(r(k), w), Z(w)), seq_lim(lambda k: abs(X(r(k), w)), abs(Z(w)))) for w in a) = auto(t)
    lim: almost_everywhere(D, m, lambda w: seq_lim(lambda k: abs(X(r(k), w)), abs(Z(w)))) = L.ae_mono(ae, tr)
    for d in real:
        if b < d:
            bd: b < d
            for K in nat:
                qa: has_lebesgue_integral(D, m, lambda w: abs(X(r(K), w)), q(K)) = by(hq(K))
                imp: implies(has_lebesgue_integral(D, m, lambda w: abs(X(r(K), w)), q(K)), q(K) <= b) = by(hb(r(K), q(K)))
                qb: q(K) <= b = by(imp, qa)
                qd: q(K) <= d = linarith(qb, bd)
                kk: K <= K = by(arith)
                ex2: any((K <= n) and (q(n) <= d) for n in nat) = by(L.conjI(kk, qd), witness=K)
            ak: all(any((K <= n) and (q(n) <= d) for n in nat) for K in nat) = auto(ex2)
        oq: implies(b < d, all(any((K <= n) and (q(n) <= d) for n in nat) for K in nat)) = auto(ak)
    often: all(implies(b < d, all(any((K <= n) and (q(n) <= d) for n in nat) for K in nat)) for d in real) = auto(oq)
    ft = L.fatou_limit(h, hq, pos, az, lim, often)
    z, hz = choose(ft)
    hza: has_lebesgue_integral(D, m, lambda w: abs(Z(w)), z) = L.conjD1(hz)
    for w in a:
        lo: -abs(Z(w)) <= Z(w) = by(arith)
        hi: Z(w) <= abs(Z(w)) = by(arith)
    los: all(-abs(Z(w)) <= Z(w) for w in a) = auto(lo)
    his: all(Z(w) <= abs(Z(w)) for w in a) = auto(hi)
    iz: any(has_lebesgue_integral(D, m, Z, v) for v in real) = L.lebesgue_integral_dominated(hza, rz, los, his)
    v, hv = choose(iz)
    ng = L.lebesgue_integral_neg(hv)
    nz: any(has_lebesgue_integral(D, m, lambda w: -(Z(w)), t) for t in real) = by(ng, witness=-v)
    uc = modes_ui_constant(h, nz)
    ua = uniformly_integrable_add(h, hu, uc, X=X, Y=Fn[nat, a, real](lambda n, w: -(Z(w))))
    for n in nat:
        for w in a:
            e1: X(n, w) + -(Z(w)) == X(n, w) - Z(w) = by(arith)
    eq: all(X(n, w) + -(Z(w)) == X(n, w) - Z(w) for n in nat for w in a) = auto(e1)
    uy: uniformly_integrable(D, m, Fn[nat, a, real](lambda n, w: X(n, w) - Z(w))) = modes_ui_cong(ua, eq)
    d0 = L.converges_in_measure_def(hc)
    lvl = L.conjD2(d0)
    nl = modes_ui_null(h, uy, lvl, Y=Fn[nat, a, real](lambda n, w: X(n, w) - Z(w)))
    s, hs = choose(nl)
    s1 = L.conjD1(hs)
    s2 = L.conjD2(hs)
    for n in nat:
        x1: any(has_lebesgue_integral(D, m, X(n), t) for t in real) = p1(n)
        t0, ht = choose(x1)
        df = L.lebesgue_integral_sub(ht, hv)
        dx: any(has_lebesgue_integral(D, m, lambda w: X(n, w) - Z(w), t) for t in real) = by(df, witness=t0 - v)
    dxs: all(any(has_lebesgue_integral(D, m, lambda w: X(n, w) - Z(w), t) for t in real) for n in nat) = auto(dx)
    ex3: any(all(has_lebesgue_integral(D, m, lambda w: abs(X(n, w) - Z(w)), t(n)) for n in nat) and seq_lim(t, 0) for t in coeffs) = by(L.conjI(s1, s2), witness=s)
    l1: converges_in_l1(D, m, X, Z) = by(L.converges_in_l1_def, L.conjI(dxs, ex3))
    return L.conjI(iz, l1)


@theorem(theory='convergence_modes')
def vitali_convergence(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real"):
    "Vitali's convergence theorem (Tao, Theorem 1.5.13): for integrable X n converging to Z in measure, Z is integrable and X n tends to Z in L^1 exactly when the sequence is uniformly integrable. No finiteness of the measure is needed."
    h, hi, rz, hc = given(is_measure(D, m), all(any(has_lebesgue_integral(D, m, X(n), s) for s in real) for n in nat),
        random_var(measurable_sets(D), Z), converges_in_measure(D, m, X, Z))
    show((any(has_lebesgue_integral(D, m, Z, z) for z in real) and converges_in_l1(D, m, X, Z)) == uniformly_integrable(D, m, X))
    if any(has_lebesgue_integral(D, m, Z, z) for z in real) and converges_in_l1(D, m, X, Z):
        hz: any(has_lebesgue_integral(D, m, Z, z) for z in real) and converges_in_l1(D, m, X, Z)
        fw: uniformly_integrable(D, m, X) = modes_vitali_forward(h, L.conjD1(hz), L.conjD2(hz))
    f0: implies(any(has_lebesgue_integral(D, m, Z, z) for z in real) and converges_in_l1(D, m, X, Z), uniformly_integrable(D, m, X)) = auto(fw)
    if uniformly_integrable(D, m, X):
        hu: uniformly_integrable(D, m, X)
        bw: any(has_lebesgue_integral(D, m, Z, z) for z in real) and converges_in_l1(D, m, X, Z) = modes_vitali_backward(h, hu, rz, hc)
    b0: implies(uniformly_integrable(D, m, X), any(has_lebesgue_integral(D, m, Z, z) for z in real) and converges_in_l1(D, m, X, Z)) = auto(bw)
    return by(auto, f0, b0)


@theorem(theory='convergence_modes')
def modes_seq_lim_close(u: "nat ⇒ real", l: real, v: "nat ⇒ real"):
    "A sequence that is closer to zero than a convergent one is to its limit converges to zero."
    lim, cl = given(seq_lim(u, l), all(abs(v(n) - 0) <= abs(u(n) - l) for n in nat))
    show(seq_lim(v, 0))
    ul = L.seq_lim_def(lim)
    for e in real:
        if 0 < e:
            ep: 0 < e
            ux = ul(e)
            near: any(all(implies(N <= n, abs(u(n) - l) < e) for n in nat) for N in nat) = by(ux, ep)
            N, hN = choose(near)
            for n in nat:
                if N <= n:
                    ge: N <= n
                    y: abs(u(n) - l) < e = by(hN, ge)
                    c1: abs(v(n) - 0) <= abs(u(n) - l) = by(cl(n))
                    z: abs(v(n) - 0) < e = linarith(c1, y)
                q: implies(N <= n, abs(v(n) - 0) < e) = auto(z)
            al: all(implies(N <= n, abs(v(n) - 0) < e) for n in nat) = auto(q)
            ex: any(all(implies(N <= n, abs(v(n) - 0) < e) for n in nat) for N in nat) = by(al, witness=N)
    g: all(implies(0 < e, any(all(implies(N <= n, abs(v(n) - 0) < e) for n in nat) for N in nat)) for e in real) = auto(ex)
    return by(L.seq_lim_def, g)


@theorem(theory='convergence_modes')
def l1_integrals_converge(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real", p: "nat ⇒ real", z: real):
    "Under convergence in L^1 the integrals converge."
    hc, hp, hz = given(converges_in_l1(D, m, X, Z), all(has_lebesgue_integral(D, m, X(n), p(n)) for n in nat), has_lebesgue_integral(D, m, Z, z))
    show(seq_lim(p, z))
    d0 = L.converges_in_l1_def(hc)
    r, hr = choose(L.conjD2(d0))
    r1 = L.conjD1(hr)
    lim = L.conjD2(hr)
    near = modes_null_bound(lim)
    for e in real:
        if 0 < e:
            ep: 0 < e
            e2: 0 < e / 2 = linarith(ep)
            x0 = near(e / 2)
            x1: any(all(implies(N <= n, r(n) <= e / 2) for n in nat) for N in nat) = by(x0, e2)
            N, hN = choose(x1)
            for n in nat:
                if N <= n:
                    ge: N <= n
                    re: r(n) <= e / 2 = by(hN(n), ge)
                    df = L.lebesgue_integral_sub(hp(n), hz)
                    ab = L.lebesgue_integral_abs(df)
                    s, hs = choose(ab)
                    h1: has_lebesgue_integral(D, m, lambda w: abs(X(n, w) - Z(w)), s) = L.conjD1(hs)
                    le: abs(p(n) - z) <= s = L.conjD2(hs)
                    h2: has_lebesgue_integral(D, m, lambda w: abs(X(n, w) - Z(w)), r(n)) = by(r1(n))
                    sr: s == r(n) = L.lebesgue_integral_unique(h1, h2)
                    v: abs(p(n) - z) < e = by(arith, le, sr, re, ep)
                q: implies(N <= n, abs(p(n) - z) < e) = auto(v)
            al: all(implies(N <= n, abs(p(n) - z) < e) for n in nat) = auto(q)
            ex: any(all(implies(N <= n, abs(p(n) - z) < e) for n in nat) for N in nat) = by(al, witness=N)
    g: all(implies(0 < e, any(all(implies(N <= n, abs(p(n) - z) < e) for n in nat) for N in nat)) for e in real) = auto(ex)
    return by(L.seq_lim_def, g)


@theorem(theory='convergence_modes')
def scheffe_lemma(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real", p: "nat ⇒ real", z: real):
    "Scheffé's lemma: nonnegative functions that converge almost everywhere to an integrable function, with convergent integrals, converge in L^1."
    h, hp, hz, pos, hae, lp = given(is_measure(D, m), all(has_lebesgue_integral(D, m, X(n), p(n)) for n in nat),
        has_lebesgue_integral(D, m, Z, z), all(0 <= X(n, w) for n in nat for w in a),
        almost_everywhere(D, m, lambda w: seq_lim(lambda n: X(n, w), Z(w))), seq_lim(p, z))
    show(converges_in_l1(D, m, X, Z))
    sg = L.sigma_algebra_measurable_sets(h)
    rz: random_var(measurable_sets(D), Z) = L.random_var_measurable_sets(hz)

    def V(n: nat, w: a):
        return Z(w) - min(X(n, w), Z(w))

    ab = L.lebesgue_integral_abs(hz)
    g, hg = choose(ab)
    ha: has_lebesgue_integral(D, m, lambda w: abs(Z(w)), g) = L.conjD1(hg)
    for n in nat:
        rx: random_var(measurable_sets(D), X(n)) = L.random_var_measurable_sets(hp(n))
        rm: random_var(measurable_sets(D), lambda w: min(X(n, w), Z(w))) = L.rv_min(sg, rx, rz)
        rv: random_var(measurable_sets(D), V(n)) = L.rv_sub(sg, rz, rm)
        for w in a:
            z0: 0 <= X(n, w) = by(pos(n, w))
            lo: -abs(Z(w)) <= V(n, w) = by(arith, z0)
            hi: V(n, w) <= abs(Z(w)) = by(arith, z0)
        los: all(-abs(Z(w)) <= V(n, w) for w in a) = auto(lo)
        his: all(V(n, w) <= abs(Z(w)) for w in a) = auto(hi)
        iv: any(has_lebesgue_integral(D, m, V(n), t) for t in real) = L.lebesgue_integral_dominated(ha, rv, los, his)
    pick: any(all(has_lebesgue_integral(D, m, V(n), q(n)) for n in nat) for q in coeffs) = by(L.skolem_thm, iv)
    q, hq = choose(pick)
    for n in nat:
        for w in a:
            z0: 0 <= X(n, w) = by(pos(n, w))
            bd: abs(V(n, w)) <= abs(Z(w)) = by(arith, z0)
        bds: all(abs(V(n, w)) <= abs(Z(w)) for w in a) = auto(bd)
        bae: almost_everywhere(D, m, lambda w: abs(V(n, w)) <= abs(Z(w))) = L.ae_all(h, bds)
    dom: all(almost_everywhere(D, m, lambda w: abs(V(n, w)) <= abs(Z(w))) for n in nat) = auto(bae)
    for w in a:
        if seq_lim(lambda n: X(n, w), Z(w)):
            sl: seq_lim(lambda n: X(n, w), Z(w))
            for n in nat:
                z0: 0 <= X(n, w) = by(pos(n, w))
                cl: abs(V(n, w) - 0) <= abs(X(n, w) - Z(w)) = by(arith)
            cls: all(abs(V(n, w) - 0) <= abs(X(n, w) - Z(w)) for n in nat) = auto(cl)
            vl: seq_lim(lambda n: V(n, w), real(0)) = modes_seq_lim_close(sl, cls)
        t: implies(seq_lim(lambda n: X(n, w), Z(w)), seq_lim(lambda n: V(n, w), real(0))) = auto(vl)
    tr: all(implies(seq_lim(lambda n: X(n, w), Z(w)), seq_lim(lambda n: V(n, w), real(0))) for w in a) = auto(t)
    vae: almost_everywhere(D, m, lambda w: seq_lim(lambda n: V(n, w), real(0))) = L.ae_mono(hae, tr)
    zi = L.lebesgue_integral_scale(hz, c=real(0))
    for w in a:
        e0: real(0) * Z(w) == real(0) = by(arith)
    zq: real(0) * z == real(0) = by(arith)
    zi0: has_lebesgue_integral(D, m, lambda w: real(0), real(0)) = L.lint_same(zi, e0, zq)
    r0: random_var(measurable_sets(D), lambda w: real(0)) = L.random_var_measurable_sets(zi0)
    dc = L.dominated_convergence_ae(hq, ha, dom, vae, r0)
    t, ht = choose(dc)
    it: has_lebesgue_integral(D, m, lambda w: real(0), t) = L.conjD1(ht)
    qt: seq_lim(q, t) = L.conjD1(L.conjD2(ht))
    t0: t == real(0) = L.lebesgue_integral_unique(it, zi0)
    q0: seq_lim(q, real(0)) = by(t0, qt)
    for n in nat:
        df = L.lebesgue_integral_sub(hp(n), hz)
        dx: any(has_lebesgue_integral(D, m, lambda w: X(n, w) - Z(w), s) for s in real) = by(df, witness=p(n) - z)
        tw = L.lebesgue_integral_scale(hq(n), c=real(2))
        sm = L.lebesgue_integral_add(df, tw)
        for w in a:
            z0: 0 <= X(n, w) = by(pos(n, w))
            eq: (X(n, w) - Z(w)) + real(2) * V(n, w) == abs(X(n, w) - Z(w)) = by(arith)
        ss: (p(n) - z) + real(2) * q(n) == (p(n) - z) + real(2) * q(n) = L.eq_refl
        ai: has_lebesgue_integral(D, m, lambda w: abs(X(n, w) - Z(w)), (p(n) - z) + real(2) * q(n)) = L.lint_same(sm, eq, ss)
    dxs: all(any(has_lebesgue_integral(D, m, lambda w: X(n, w) - Z(w), s) for s in real) for n in nat) = auto(dx)
    ais: all(has_lebesgue_integral(D, m, lambda w: abs(X(n, w) - Z(w)), (p(n) - z) + real(2) * q(n)) for n in nat) = auto(ai)

    def R(n: nat):
        return (p(n) - z) + real(2) * q(n)

    ais2: all(has_lebesgue_integral(D, m, lambda w: abs(X(n, w) - Z(w)), R(n)) for n in nat) = by(ais)
    pl = L.seq_lim_def(lp)
    ql = L.seq_lim_def(q0)
    for e in real:
        if 0 < e:
            ep: 0 < e
            e4: 0 < e / 4 = linarith(ep)
            x1 = pl(e / 4)
            y1: any(all(implies(N <= n, abs(p(n) - z) < e / 4) for n in nat) for N in nat) = by(x1, e4)
            x2 = ql(e / 4)
            y2: any(all(implies(N <= n, abs(q(n) - 0) < e / 4) for n in nat) for N in nat) = by(x2, e4)
            N1, h1 = choose(y1)
            N2, h2 = choose(y2)
            for n in nat:
                if N1 + N2 <= n:
                    ge: N1 + N2 <= n
                    g1: N1 <= n = by(arith, ge)
                    g2: N2 <= n = by(arith, ge)
                    a1: abs(p(n) - z) < e / 4 = by(h1, g1)
                    a2: abs(q(n) - 0) < e / 4 = by(h2, g2)
                    v: abs(R(n) - 0) <= e = by(arith, a1, a2)
                u: implies(N1 + N2 <= n, abs(R(n) - 0) <= e) = auto(v)
            al: all(implies(N1 + N2 <= n, abs(R(n) - 0) <= e) for n in nat) = auto(u)
            ex: any(all(implies(N <= n, abs(R(n) - 0) <= e) for n in nat) for N in nat) = by(al, witness=N1 + N2)
    nr: all(implies(0 < e, any(all(implies(N <= n, abs(R(n) - 0) <= e) for n in nat) for N in nat)) for e in real) = auto(ex)
    rl: seq_lim(R, 0) = by(modes_lim_of_le, nr)
    ex3: any(all(has_lebesgue_integral(D, m, lambda w: abs(X(n, w) - Z(w)), t(n)) for n in nat) and seq_lim(t, 0) for t in coeffs) = by(L.conjI(ais2, rl), witness=R)
    return by(L.converges_in_l1_def, L.conjI(dxs, ex3))


@theorem(theory='convergence_modes')
def vitali_convergence_ae(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real", E: Set[a]):
    "Vitali's theorem for convergence almost everywhere, when all the functions agree with the limit outside a set of finite measure (Tao, Theorem 1.5.13)."
    h, ED, hi, rz, off, hae = given(is_measure(D, m), E in D, all(any(has_lebesgue_integral(D, m, X(n), s) for s in real) for n in nat),
        random_var(measurable_sets(D), Z), all(implies(~(w in E), X(n, w) == Z(w)) for w in a for n in nat),
        almost_everywhere(D, m, lambda w: seq_lim(lambda n: X(n, w), Z(w))))
    show((any(has_lebesgue_integral(D, m, Z, z) for z in real) and converges_in_l1(D, m, X, Z)) == uniformly_integrable(D, m, X))
    sg = L.sigma_algebra_measurable_sets(h)
    for n in nat:
        x1: any(has_lebesgue_integral(D, m, X(n), s) for s in real) = hi(n)
        s0, h0 = choose(x1)
        rx: random_var(measurable_sets(D), X(n)) = L.random_var_measurable_sets(h0)
        rd: random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) = L.rv_sub(sg, rx, rz)
    rvs: all(random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) for n in nat) = auto(rd)
    cm = modes_ae_in_measure(h, ED, rvs, off, hae)
    return vitali_convergence(h, hi, rz, cm)


@theorem(theory='convergence_modes')
def vitali_convergence_prob(M: Set[Set[a]], P: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real"):
    "Vitali's theorem on a probability space: for integrable X n converging to Z almost everywhere, Z is integrable and X n tends to Z in L^1 exactly when the sequence is uniformly integrable."
    hp, hi, rz, hae = given(prob_space(M, P), all(any(has_lebesgue_integral(M, P, X(n), s) for s in real) for n in nat),
        random_var(measurable_sets(M), Z), almost_everywhere(M, P, lambda w: seq_lim(lambda n: X(n, w), Z(w))))
    show((any(has_lebesgue_integral(M, P, Z, z) for z in real) and converges_in_l1(M, P, X, Z)) == uniformly_integrable(M, P, X))
    pm = L.is_measure_prob_space(hp)
    ms: is_measure(M, P) = L.conjD1(L.conjD1(pm))
    un: Set[a].univ in M = L.conjD2(L.conjD1(pm))
    for w in a:
        for n in nat:
            uw: w in Set[a].univ = L.member_univ
            o: implies(~(w in Set[a].univ), X(n, w) == Z(w)) = by(auto, uw)
    off: all(implies(~(w in Set[a].univ), X(n, w) == Z(w)) for w in a for n in nat) = auto(o)
    return vitali_convergence_ae(ms, un, hi, rz, off, hae)


@theorem(theory='convergence_modes')
def modes_prob_const(M: Set[Set[a]], P: "'a set ⇒ real", d: real):
    "A nonnegative constant integrates to itself on a probability space."
    hp, dp = given(prob_space(M, P), 0 <= d)
    show(has_lebesgue_integral(M, P, lambda w: d, d))
    pm = L.is_measure_prob_space(hp)
    ms: is_measure(M, P) = L.conjD1(L.conjD1(pm))
    un: Set[a].univ in M = L.conjD2(L.conjD1(pm))
    p1: P(Set[a].univ) == 1 = L.conjD2(pm)
    k0 = L.lebesgue_integral_indicator(ms, un, dp)
    for w in a:
        uw: w in Set[a].univ = L.member_univ
        k1: (d if w in Set[a].univ else 0) == d = L.if_P1(uw)
    k2a: d * 1 == d = ring
    k2: d * P(Set[a].univ) == d = by(p1, k2a)
    return L.lint_same(k0, k1, k2)


@theorem(theory='convergence_modes')
def modes_abs_square(x: real):
    "The square of the size is the square."
    show(abs(x) * abs(x) == x * x)
    if 0 <= x:
        p: 0 <= x
        v: abs(x) == x = by(arith, p)
        r: abs(x) * abs(x) == x * x = by(v)
    else:
        n: ~(0 <= x)
        v: abs(x) == -x = by(arith, n)
        s: (-x) * (-x) == x * x = ring
        r: abs(x) * abs(x) == x * x = by(v, s)
    return r


@theorem(theory='convergence_modes')
def modes_square_tail(x: real, c: real, e: real, k: real):
    "Where a number is large, a multiple of its size is at most a multiple of its square."
    c0, ep, cm = given(0 < c, 0 < e, c * e == k)
    show(k * (abs(x) if c < abs(x) else 0) <= e * (x * x))
    sq: 0 <= x * x = L.real_le_square
    z: 0 <= e * (x * x) = L.real_le_mul(L.real_lt_imp_le(ep), sq)
    if c < abs(x):
        big: c < abs(x)
        v: (abs(x) if c < abs(x) else 0) == abs(x) = L.if_P1(big)
        ax: abs(x) * abs(x) == x * x = modes_abs_square(x=x)
        le1: c * abs(x) <= abs(x) * abs(x) = by(arith, big, c0)
        le2: c * abs(x) <= x * x = by(arith, le1, ax)
        le3: e * (c * abs(x)) <= e * (x * x) = L.real_le_lmul(L.real_lt_imp_le(ep), le2)
        e1: k * abs(x) == (c * e) * abs(x) = by(cm)
        e2: (c * e) * abs(x) == e * (c * abs(x)) = ring
        e0: k * (abs(x) if c < abs(x) else 0) == k * abs(x) = by(v)
        p0: k * (abs(x) if c < abs(x) else 0) <= e * (x * x) = linarith(e0, e1, e2, le3)
    else:
        nb: ~(c < abs(x))
        v: (abs(x) if c < abs(x) else 0) == 0 = L.if_not_P1(nb)
        e0: k * (abs(x) if c < abs(x) else 0) == k * 0 = by(v)
        e1: k * 0 == 0 = ring
        p0: k * (abs(x) if c < abs(x) else 0) <= e * (x * x) = linarith(e0, e1, z)
    return p0


@theorem(theory='convergence_modes')
def modes_square_fin(k: real, r: real, e: real, s: real, b: real):
    "Cancel the factor in the tail bound of a square."
    le, sb, ep = given((abs(b) + 1) * r <= e * s, s <= b, 0 < e)
    show(r <= e)
    bp: 0 <= abs(b) = L.real_abs_pos
    bb: b <= abs(b) = by(arith)
    s1: s <= abs(b) + 1 = linarith(sb, bb)
    m1: e * s <= e * (abs(b) + 1) = L.real_le_lmul(L.real_lt_imp_le(ep), s1)
    m2: (abs(b) + 1) * r <= (abs(b) + 1) * e = by(arith, le, m1)
    k0: 0 < abs(b) + 1 = linarith(bp)
    return by(arith, k0, m2)


@theorem(theory='convergence_modes')
def modes_ui_prob_back(M: Set[Set[a]], P: "'a set ⇒ real", X: "'i ⇒ 'a ⇒ real"):
    "On a probability space the usual tail condition gives uniform integrability."
    hp, hi, ht = given(prob_space(M, P), all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in idx),
        all(implies(0 < e, any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t < abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for t in real)) for e in real))
    show(uniformly_integrable(M, P, X))
    pm = L.is_measure_prob_space(hp)
    ms: is_measure(M, P) = L.conjD1(L.conjD1(pm))
    sg = L.sigma_algebra_measurable_sets(ms)
    one: 0 < real(1) = linarith
    t0x: any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t < abs(X(i, w)) else 0, r), r <= 1) for i in idx for r in real) for t in real) = by(ht(1), one)
    t0, ht0 = choose(t0x)
    at0: 0 <= abs(t0) = L.real_abs_pos
    for i in idx:
        x1: any(has_lebesgue_integral(M, P, X(i), r) for r in real) = hi(i)
        r0, h0 = choose(x1)
        ab = L.lebesgue_integral_abs(h0)
        s0, hs = choose(ab)
        ha: has_lebesgue_integral(M, P, lambda w: abs(X(i, w)), s0) = L.conjD1(hs)
        rv: random_var(measurable_sets(M), lambda w: abs(X(i, w))) = L.random_var_measurable_sets(ha)
        for t in real:
            am: {w for w in a if t < abs(X(i, w))} in measurable_sets(M) = L.rv_gt(sg, rv)
            rs = L.lint_restrict(ha, am)
            s3, h3 = choose(rs)
            for w in a:
                mw: (w in {w for w in a if t < abs(X(i, w))}) == (t < abs(X(i, w))) = L.member_collect
                g1: (abs(X(i, w)) if w in {w for w in a if t < abs(X(i, w))} else 0) == (abs(X(i, w)) if t < abs(X(i, w)) else 0) = by(mw)
            ss: s3 == s3 = L.eq_refl
            h4: has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t < abs(X(i, w)) else 0, s3) = L.lint_same(h3, g1, ss)
            tx: any(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t < abs(X(i, w)) else 0, r) for r in real) = by(h4, witness=s3)
        txa: all(any(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t < abs(X(i, w)) else 0, r) for r in real) for t in real) = auto(tx)
    ti: all(any(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t < abs(X(i, w)) else 0, r) for r in real) for i in idx for t in real) = auto(txa)
    k = modes_prob_const(hp, at0)
    for i in idx:
        for r in real:
            if has_lebesgue_integral(M, P, lambda w: abs(X(i, w)), r):
                hr: has_lebesgue_integral(M, P, lambda w: abs(X(i, w)), r)
                x2: any(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t0 < abs(X(i, w)) else 0, s) for s in real) = by(ti(i, t0))
                s1, hs1 = choose(x2)
                le1: s1 <= 1 = by(ht0(i, s1), hs1)
                sm = L.lebesgue_integral_add(k, hs1)
                for w in a:
                    z: 0 <= abs(X(i, w)) = L.real_abs_pos
                    if t0 < abs(X(i, w)):
                        big: t0 < abs(X(i, w))
                        v: (abs(X(i, w)) if t0 < abs(X(i, w)) else 0) == abs(X(i, w)) = L.if_P1(big)
                        q0: abs(X(i, w)) <= abs(t0) + (abs(X(i, w)) if t0 < abs(X(i, w)) else 0) = linarith(v, at0)
                    else:
                        nb: ~(t0 < abs(X(i, w)))
                        v: (abs(X(i, w)) if t0 < abs(X(i, w)) else 0) == 0 = L.if_not_P1(nb)
                        le0: abs(X(i, w)) <= abs(t0) = by(arith, nb)
                        q0: abs(X(i, w)) <= abs(t0) + (abs(X(i, w)) if t0 < abs(X(i, w)) else 0) = linarith(v, le0)
                    pw: abs(X(i, w)) <= abs(t0) + (abs(X(i, w)) if t0 < abs(X(i, w)) else 0) = q0
                le: r <= abs(t0) + s1 = L.lebesgue_integral_mono(hr, sm, pw)
                rb: r <= abs(t0) + 1 = linarith(le, le1)
            qb: implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)), r), r <= abs(t0) + 1) = auto(rb)
    hbd: all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)), r), r <= abs(t0) + 1) for i in idx for r in real) = auto(qb)
    for e in real:
        if 0 < e:
            ep: 0 < e
            tex: any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t < abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for t in real) = by(ht(e), ep)
            t1, ht1 = choose(tex)
            at1: 0 <= abs(t1) = L.real_abs_pos
            cp: 0 < abs(t1) + 1 = linarith(at1)
            for i in idx:
                x2: any(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t1 < abs(X(i, w)) else 0, s) for s in real) = by(ti(i, t1))
                s1, hs1 = choose(x2)
                le1: s1 <= e = by(ht1(i, s1), hs1)
                for r in real:
                    if has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if abs(t1) + 1 <= abs(X(i, w)) else 0, r):
                        hr: has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if abs(t1) + 1 <= abs(X(i, w)) else 0, r)
                        for w in a:
                            z: 0 <= abs(X(i, w)) = L.real_abs_pos
                            if abs(t1) + 1 <= abs(X(i, w)):
                                big: abs(t1) + 1 <= abs(X(i, w))
                                big2: t1 < abs(X(i, w)) = by(arith, big)
                                v1: (abs(X(i, w)) if abs(t1) + 1 <= abs(X(i, w)) else 0) == abs(X(i, w)) = L.if_P1(big)
                                v2: (abs(X(i, w)) if t1 < abs(X(i, w)) else 0) == abs(X(i, w)) = L.if_P1(big2)
                                q0: (abs(X(i, w)) if abs(t1) + 1 <= abs(X(i, w)) else 0) <= (abs(X(i, w)) if t1 < abs(X(i, w)) else 0) = linarith(v1, v2)
                            else:
                                nb: ~(abs(t1) + 1 <= abs(X(i, w)))
                                v1: (abs(X(i, w)) if abs(t1) + 1 <= abs(X(i, w)) else 0) == 0 = L.if_not_P1(nb)
                                th = modes_part_nonneg(x=abs(X(i, w)), P=t1 < abs(X(i, w)))
                                y0: 0 <= (abs(X(i, w)) if t1 < abs(X(i, w)) else 0) = by(th, z)
                                q0: (abs(X(i, w)) if abs(t1) + 1 <= abs(X(i, w)) else 0) <= (abs(X(i, w)) if t1 < abs(X(i, w)) else 0) = linarith(v1, y0)
                            pw: (abs(X(i, w)) if abs(t1) + 1 <= abs(X(i, w)) else 0) <= (abs(X(i, w)) if t1 < abs(X(i, w)) else 0) = q0
                        le: r <= s1 = L.lebesgue_integral_mono(hr, hs1, pw)
                        re: r <= e = linarith(le, le1)
                    q1: implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if abs(t1) + 1 <= abs(X(i, w)) else 0, r), r <= e) = auto(re)
            a1: all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if abs(t1) + 1 <= abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) = auto(q1)
            ex1: any((0 < c) and all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if c <= abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for c in real) = by(L.conjI(cp, a1), witness=abs(t1) + 1)
            ce: 0 <= e = linarith(ep)
            ke = modes_prob_const(hp, ce)
            for i in idx:
                for r in real:
                    if has_lebesgue_integral(M, P, lambda w: min(abs(X(i, w)), e), r):
                        hm: has_lebesgue_integral(M, P, lambda w: min(abs(X(i, w)), e), r)
                        for w in a:
                            pw: min(abs(X(i, w)), e) <= e = by(arith)
                        le: r <= e = L.lebesgue_integral_mono(hm, ke, pw)
                    q2: implies(has_lebesgue_integral(M, P, lambda w: min(abs(X(i, w)), e), r), r <= e) = auto(le)
            a2: all(implies(has_lebesgue_integral(M, P, lambda w: min(abs(X(i, w)), e), r), r <= e) for i in idx for r in real) = auto(q2)
            ex2: any((0 < c) and all(implies(has_lebesgue_integral(M, P, lambda w: min(abs(X(i, w)), c), r), r <= e) for i in idx for r in real) for c in real) = by(L.conjI(ep, a2), witness=e)
    tl: all(implies(0 < e, any((0 < c) and all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if c <= abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for c in real)) for e in real) = auto(ex1)
    mn: all(implies(0 < e, any((0 < c) and all(implies(has_lebesgue_integral(M, P, lambda w: min(abs(X(i, w)), c), r), r <= e) for i in idx for r in real) for c in real)) for e in real) = auto(ex2)
    return modes_ui_of_min(ms, hi, hbd, tl, mn)


@theorem(theory='convergence_modes')
def modes_markov_small(c: real, d: real, x: real, s: real, b: real):
    "A set with a small Markov bound is small."
    c0, cm, le, sb = given(0 < c, c * d == abs(b) + 1, c * x <= s, s <= b)
    show(x <= d)
    bb: b <= abs(b) = by(arith)
    m2: c * x <= c * d = by(arith, le, sb, bb, cm)
    return by(arith, c0, m2)


@theorem(theory='convergence_modes')
def modes_ui_sets_back(M: Set[Set[a]], P: "'a set ⇒ real", X: "'i ⇒ 'a ⇒ real", b: real):
    "Integrable, bounded in L^1 and uniformly small on sets of small probability give uniform integrability."
    hp, hi, hb, hs = given(prob_space(M, P), all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in idx),
        all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)), r), r <= b) for i in idx for r in real),
        all(implies(0 < e, any((0 < d) and all(implies(A in M, implies(P(A) <= d, implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if w in A else 0, r), r <= e))) for i in idx for A in sets for r in real) for d in real)) for e in real))
    show(uniformly_integrable(M, P, X))
    pm = L.is_measure_prob_space(hp)
    ms: is_measure(M, P) = L.conjD1(L.conjD1(pm))
    un: Set[a].univ in M = L.conjD2(L.conjD1(pm))
    for e in real:
        if 0 < e:
            ep: 0 < e
            dx: any((0 < d) and all(implies(A in M, implies(P(A) <= d, implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if w in A else 0, r), r <= e))) for i in idx for A in sets for r in real) for d in real) = by(hs(e), ep)
            d, hd = choose(dx)
            dp: 0 < d = L.conjD1(hd)
            dt = L.conjD2(hd)
            bp: 0 <= abs(b) = L.real_abs_pos
            b1: 0 < abs(b) + 1 = linarith(bp)
            cp: 0 < (abs(b) + 1) / d = L.real_lt_div(b1, dp)
            nz: ~(d == 0) = by(arith, dp)
            cm: (abs(b) + 1) / d * d == abs(b) + 1 = L.real_div_rmul(nz)
            for i in idx:
                x1: any(has_lebesgue_integral(M, P, X(i), r) for r in real) = hi(i)
                r0, h0 = choose(x1)
                ab = L.lebesgue_integral_abs(h0)
                s0, hs0 = choose(ab)
                ha: has_lebesgue_integral(M, P, lambda w: abs(X(i, w)), s0) = L.conjD1(hs0)
                sb: s0 <= b = by(hb(i, s0), ha)
                mk = L.markov_inequality(ha, cp)
                A0: {w for w in a if (abs(b) + 1) / d <= abs(X(i, w))} in M = L.conjD1(mk)
                bd: (abs(b) + 1) / d * P({w for w in a if (abs(b) + 1) / d <= abs(X(i, w))}) <= s0 = L.conjD2(mk)
                pa: P({w for w in a if (abs(b) + 1) / d <= abs(X(i, w))}) <= d = modes_markov_small(cp, cm, bd, sb)
                for r in real:
                    if has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if (abs(b) + 1) / d < abs(X(i, w)) else 0, r):
                        hr: has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if (abs(b) + 1) / d < abs(X(i, w)) else 0, r)
                        si = modes_set_integral(ms, ha, A0)
                        s2, h2 = choose(si)
                        b2: s2 <= e = by(dt(i, {w for w in a if (abs(b) + 1) / d <= abs(X(i, w))}, s2), A0, pa, h2)
                        for w in a:
                            z: 0 <= abs(X(i, w)) = L.real_abs_pos
                            mw: (w in {w for w in a if (abs(b) + 1) / d <= abs(X(i, w))}) == ((abs(b) + 1) / d <= abs(X(i, w))) = L.member_collect
                            if (abs(b) + 1) / d < abs(X(i, w)):
                                big: (abs(b) + 1) / d < abs(X(i, w))
                                big2: (abs(b) + 1) / d <= abs(X(i, w)) = linarith(big)
                                wa: w in {w for w in a if (abs(b) + 1) / d <= abs(X(i, w))} = by(mw, big2)
                                v1: (abs(X(i, w)) if (abs(b) + 1) / d < abs(X(i, w)) else 0) == abs(X(i, w)) = L.if_P1(big)
                                v2: (abs(X(i, w)) if w in {w for w in a if (abs(b) + 1) / d <= abs(X(i, w))} else 0) == abs(X(i, w)) = L.if_P1(wa)
                                q0: (abs(X(i, w)) if (abs(b) + 1) / d < abs(X(i, w)) else 0) <= (abs(X(i, w)) if w in {w for w in a if (abs(b) + 1) / d <= abs(X(i, w))} else 0) = linarith(v1, v2)
                            else:
                                nb: ~((abs(b) + 1) / d < abs(X(i, w)))
                                v1: (abs(X(i, w)) if (abs(b) + 1) / d < abs(X(i, w)) else 0) == 0 = L.if_not_P1(nb)
                                th = modes_part_nonneg(x=abs(X(i, w)), P=w in {w for w in a if (abs(b) + 1) / d <= abs(X(i, w))})
                                y0: 0 <= (abs(X(i, w)) if w in {w for w in a if (abs(b) + 1) / d <= abs(X(i, w))} else 0) = by(th, z)
                                q0: (abs(X(i, w)) if (abs(b) + 1) / d < abs(X(i, w)) else 0) <= (abs(X(i, w)) if w in {w for w in a if (abs(b) + 1) / d <= abs(X(i, w))} else 0) = linarith(v1, y0)
                            pw: (abs(X(i, w)) if (abs(b) + 1) / d < abs(X(i, w)) else 0) <= (abs(X(i, w)) if w in {w for w in a if (abs(b) + 1) / d <= abs(X(i, w))} else 0) = q0
                        le: r <= s2 = L.lebesgue_integral_mono(hr, h2, pw)
                        re: r <= e = linarith(le, b2)
                    q1: implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if (abs(b) + 1) / d < abs(X(i, w)) else 0, r), r <= e) = auto(re)
            a1: all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if (abs(b) + 1) / d < abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) = auto(q1)
            ex1: any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t < abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for t in real) = by(a1, witness=(abs(b) + 1) / d)
    tl: all(implies(0 < e, any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t < abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for t in real)) for e in real) = auto(ex1)
    return modes_ui_prob_back(hp, hi, tl)


@theorem(theory='convergence_modes')
def uniformly_integrable_prob(M: Set[Set[a]], P: "'a set ⇒ real", X: "'i ⇒ 'a ⇒ real"):
    "On a probability space, uniform integrability is the usual condition: all the functions are integrable and their integrals over {a < |X i|} are uniformly small (Tao, Exercise 1.5.11)."
    hp = given(prob_space(M, P))
    show(uniformly_integrable(M, P, X) == (all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in idx) and all(implies(0 < e, any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t < abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for t in real)) for e in real)))
    pm = L.is_measure_prob_space(hp)
    ms: is_measure(M, P) = L.conjD1(L.conjD1(pm))
    un: Set[a].univ in M = L.conjD2(L.conjD1(pm))
    p1: P(Set[a].univ) == 1 = L.conjD2(pm)
    sg = L.sigma_algebra_measurable_sets(ms)
    if uniformly_integrable(M, P, X):
        hu: uniformly_integrable(M, P, X)
        pa = modes_ui_parts(hu)
        hi: all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in idx) = L.conjD1(pa)
        p3 = L.conjD1(L.conjD2(L.conjD2(pa)))
        for e in real:
            if 0 < e:
                ep: 0 < e
                x3 = p3(e)
                ex3: any((0 < c) and all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if c <= abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for c in real) = by(x3, ep)
                c, hc = choose(ex3)
                ct = L.conjD2(hc)
                for i in idx:
                    x1: any(has_lebesgue_integral(M, P, X(i), r) for r in real) = hi(i)
                    r0, h0 = choose(x1)
                    ab = L.lebesgue_integral_abs(h0)
                    s0, hs = choose(ab)
                    ha: has_lebesgue_integral(M, P, lambda w: abs(X(i, w)), s0) = L.conjD1(hs)
                    ti = modes_tail_integral(ha, c=c)
                    t2, ht2 = choose(L.conjD1(ti))
                    le2: t2 <= e = by(ct(i, t2), ht2)
                    for r in real:
                        if has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if c < abs(X(i, w)) else 0, r):
                            hr: has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if c < abs(X(i, w)) else 0, r)
                            for w in a:
                                z: 0 <= abs(X(i, w)) = L.real_abs_pos
                                if c < abs(X(i, w)):
                                    big: c < abs(X(i, w))
                                    big2: c <= abs(X(i, w)) = linarith(big)
                                    v1: (abs(X(i, w)) if c < abs(X(i, w)) else 0) == abs(X(i, w)) = L.if_P1(big)
                                    v2: (abs(X(i, w)) if c <= abs(X(i, w)) else 0) == abs(X(i, w)) = L.if_P1(big2)
                                    q0: (abs(X(i, w)) if c < abs(X(i, w)) else 0) <= (abs(X(i, w)) if c <= abs(X(i, w)) else 0) = linarith(v1, v2)
                                else:
                                    nb: ~(c < abs(X(i, w)))
                                    v1: (abs(X(i, w)) if c < abs(X(i, w)) else 0) == 0 = L.if_not_P1(nb)
                                    th = modes_part_nonneg(x=abs(X(i, w)), P=c <= abs(X(i, w)))
                                    y0: 0 <= (abs(X(i, w)) if c <= abs(X(i, w)) else 0) = by(th, z)
                                    q0: (abs(X(i, w)) if c < abs(X(i, w)) else 0) <= (abs(X(i, w)) if c <= abs(X(i, w)) else 0) = linarith(v1, y0)
                                pw: (abs(X(i, w)) if c < abs(X(i, w)) else 0) <= (abs(X(i, w)) if c <= abs(X(i, w)) else 0) = q0
                            le: r <= t2 = L.lebesgue_integral_mono(hr, ht2, pw)
                            re: r <= e = linarith(le, le2)
                        q: implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if c < abs(X(i, w)) else 0, r), r <= e) = auto(re)
                al: all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if c < abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) = auto(q)
                ex: any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t < abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for t in real) = by(al, witness=c)
        tl: all(implies(0 < e, any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t < abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for t in real)) for e in real) = auto(ex)
        fw: all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in idx) and all(implies(0 < e, any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t < abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for t in real)) for e in real) = L.conjI(hi, tl)
    f0: implies(uniformly_integrable(M, P, X), all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in idx) and all(implies(0 < e, any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t < abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for t in real)) for e in real)) = auto(fw)
    if all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in idx) and all(implies(0 < e, any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t < abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for t in real)) for e in real):
        hh: all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in idx) and all(implies(0 < e, any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t < abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for t in real)) for e in real)
        bw: uniformly_integrable(M, P, X) = modes_ui_prob_back(hp, L.conjD1(hh), L.conjD2(hh))
    b0: implies(all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in idx) and all(implies(0 < e, any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t < abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for t in real)) for e in real), uniformly_integrable(M, P, X)) = auto(bw)
    return by(auto, f0, b0)


@theorem(theory='convergence_modes')
def uniformly_integrable_prob_sets(M: Set[Set[a]], P: "'a set ⇒ real", X: "'i ⇒ 'a ⇒ real"):
    "On a probability space, uniform integrability means integrable, bounded in L^1 and uniformly small integrals on sets of small probability (Tao, Exercise 1.5.11)."
    hp = given(prob_space(M, P))
    show(uniformly_integrable(M, P, X) == (all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in idx) and (any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)), r), r <= b) for i in idx for r in real) for b in real) and all(implies(0 < e, any((0 < d) and all(implies(A in M, implies(P(A) <= d, implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if w in A else 0, r), r <= e))) for i in idx for A in sets for r in real) for d in real)) for e in real))))
    pm = L.is_measure_prob_space(hp)
    ms: is_measure(M, P) = L.conjD1(L.conjD1(pm))
    if uniformly_integrable(M, P, X):
        hu: uniformly_integrable(M, P, X)
        pa = modes_ui_parts(hu)
        hi: all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in idx) = L.conjD1(pa)
        hb: any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)), r), r <= b) for i in idx for r in real) for b in real) = L.conjD1(L.conjD2(pa))
        for e in real:
            if 0 < e:
                ep: 0 < e
                x: any((0 < d) and all(implies(A in M, implies(P(A) <= d, implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if w in A else 0, r), r <= e))) for i in idx for A in sets for r in real) for d in real) = uniformly_integrable_small_sets(ms, hu, ep)
        sm: all(implies(0 < e, any((0 < d) and all(implies(A in M, implies(P(A) <= d, implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if w in A else 0, r), r <= e))) for i in idx for A in sets for r in real) for d in real)) for e in real) = auto(x)
        fw: all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in idx) and (any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)), r), r <= b) for i in idx for r in real) for b in real) and all(implies(0 < e, any((0 < d) and all(implies(A in M, implies(P(A) <= d, implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if w in A else 0, r), r <= e))) for i in idx for A in sets for r in real) for d in real)) for e in real)) = L.conjI(hi, L.conjI(hb, sm))
    f0: implies(uniformly_integrable(M, P, X), all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in idx) and (any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)), r), r <= b) for i in idx for r in real) for b in real) and all(implies(0 < e, any((0 < d) and all(implies(A in M, implies(P(A) <= d, implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if w in A else 0, r), r <= e))) for i in idx for A in sets for r in real) for d in real)) for e in real))) = auto(fw)
    if all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in idx) and (any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)), r), r <= b) for i in idx for r in real) for b in real) and all(implies(0 < e, any((0 < d) and all(implies(A in M, implies(P(A) <= d, implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if w in A else 0, r), r <= e))) for i in idx for A in sets for r in real) for d in real)) for e in real)):
        hh: all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in idx) and (any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)), r), r <= b) for i in idx for r in real) for b in real) and all(implies(0 < e, any((0 < d) and all(implies(A in M, implies(P(A) <= d, implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if w in A else 0, r), r <= e))) for i in idx for A in sets for r in real) for d in real)) for e in real))
        b, hb2 = choose(L.conjD1(L.conjD2(hh)))
        bw: uniformly_integrable(M, P, X) = modes_ui_sets_back(hp, L.conjD1(hh), hb2, L.conjD2(L.conjD2(hh)))
    b0: implies(all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in idx) and (any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)), r), r <= b) for i in idx for r in real) for b in real) and all(implies(0 < e, any((0 < d) and all(implies(A in M, implies(P(A) <= d, implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if w in A else 0, r), r <= e))) for i in idx for A in sets for r in real) for d in real)) for e in real)), uniformly_integrable(M, P, X)) = auto(bw)
    return by(auto, f0, b0)


@theorem(theory='convergence_modes')
def uniformly_integrable_l2(M: Set[Set[a]], P: "'a set ⇒ real", X: "'i ⇒ 'a ⇒ real", b: real):
    "A family that is bounded in L^2 of a probability space is uniformly integrable."
    hp, hi, h2, hb = given(prob_space(M, P), all(any(has_lebesgue_integral(M, P, X(i), r) for r in real) for i in idx),
        all(any(has_lebesgue_integral(M, P, lambda w: X(i, w) * X(i, w), r) for r in real) for i in idx),
        all(implies(has_lebesgue_integral(M, P, lambda w: X(i, w) * X(i, w), r), r <= b) for i in idx for r in real))
    show(uniformly_integrable(M, P, X))
    for e in real:
        if 0 < e:
            ep: 0 < e
            bp: 0 <= abs(b) = L.real_abs_pos
            b1: 0 < abs(b) + 1 = linarith(bp)
            c0: 0 < (abs(b) + 1) / e = L.real_lt_div(b1, ep)
            nz: ~(e == 0) = by(arith, ep)
            cm: (abs(b) + 1) / e * e == abs(b) + 1 = L.real_div_rmul(nz)
            for i in idx:
                x2: any(has_lebesgue_integral(M, P, lambda w: X(i, w) * X(i, w), r) for r in real) = h2(i)
                s2, hs2 = choose(x2)
                sb: s2 <= b = by(hb(i, s2), hs2)
                for r in real:
                    if has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if (abs(b) + 1) / e < abs(X(i, w)) else 0, r):
                        hr: has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if (abs(b) + 1) / e < abs(X(i, w)) else 0, r)
                        sc = L.lebesgue_integral_scale(hs2, c=e)
                        inv = L.lebesgue_integral_scale(hr, c=(abs(b) + 1))
                        for w in a:
                            th = modes_square_tail(x=X(i, w), c=(abs(b) + 1) / e, e=e, k=abs(b) + 1)
                            pw: (abs(b) + 1) * (abs(X(i, w)) if (abs(b) + 1) / e < abs(X(i, w)) else 0) <= e * (X(i, w) * X(i, w)) = by(th, c0, ep, cm)
                        le: (abs(b) + 1) * r <= e * s2 = L.lebesgue_integral_mono(inv, sc, pw)
                        re: r <= e = modes_square_fin(le, sb, ep)
                    q: implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if (abs(b) + 1) / e < abs(X(i, w)) else 0, r), r <= e) = auto(re)
            al: all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if (abs(b) + 1) / e < abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) = auto(q)
            ex: any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t < abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for t in real) = by(al, witness=(abs(b) + 1) / e)
    tl: all(implies(0 < e, any(all(implies(has_lebesgue_integral(M, P, lambda w: abs(X(i, w)) if t < abs(X(i, w)) else 0, r), r <= e) for i in idx for r in real) for t in real)) for e in real) = auto(ex)
    return modes_ui_prob_back(hp, hi, tl)


@theorem(theory='convergence_modes')
def modes_fast_step(u: "nat ⇒ real", K: nat, n: nat):
    "Steps below 2^-k add up to less than twice the first bound."
    show(implies(all(implies(K <= k, abs(u(k + 1) - u(k)) <= power(real(1) / 2, k)) for k in nat), abs(u(K + n) - u(K)) <= psum(lambda j: power(real(1) / 2, K + j), n)))
    match n:
        case 0:
            z: K + 0 == K = by(arith)
            a0: psum(lambda j: power(real(1) / 2, K + j), 0) == 0 = L.psum_def_1
            a1: abs(u(K) - u(K)) == 0 = by(arith)
            r: abs(u(K) - u(K)) <= psum(lambda j: power(real(1) / 2, K + j), 0) = linarith(a0, a1)
            r2: abs(u(K + 0) - u(K)) <= psum(lambda j: power(real(1) / 2, K + j), 0) = by(z, r)
            return auto(r2)
        case Suc(k):
            if all(implies(K <= k, abs(u(k + 1) - u(k)) <= power(real(1) / 2, k)) for k in nat):
                st: all(implies(K <= k, abs(u(k + 1) - u(k)) <= power(real(1) / 2, k)) for k in nat)
                ih0 = modes_fast_step(u=u, K=K, n=k)
                ih: abs(u(K + k) - u(K)) <= psum(lambda j: power(real(1) / 2, K + j), k) = by(ih0, st)
                ge: K <= K + k = by(arith)
                s1: abs(u(K + k + 1) - u(K + k)) <= power(real(1) / 2, K + k) = by(st(K + k), ge)
                a1: psum(lambda j: power(real(1) / 2, K + j), Suc(k)) == psum(lambda j: power(real(1) / 2, K + j), k) + power(real(1) / 2, K + k) = L.psum_def_2
                t: abs(u(K + k + 1) - u(K)) <= abs(u(K + k + 1) - u(K + k)) + abs(u(K + k) - u(K)) = by(arith)
                r0: abs(u(K + k + 1) - u(K)) <= psum(lambda j: power(real(1) / 2, K + j), Suc(k)) = linarith(t, ih, s1, a1)
                z: K + Suc(k) == K + k + 1 = by(arith)
                r: abs(u(K + Suc(k)) - u(K)) <= psum(lambda j: power(real(1) / 2, K + j), Suc(k)) = by(z, r0)
                e1: Suc(k) == k + 1 = by(arith)
                r1: abs(u(K + (k + 1)) - u(K)) <= psum(lambda j: power(real(1) / 2, K + j), k + 1) = by(e1, r)
            q: implies(all(implies(K <= k, abs(u(k + 1) - u(k)) <= power(real(1) / 2, k)) for k in nat), abs(u(K + (k + 1)) - u(K)) <= psum(lambda j: power(real(1) / 2, K + j), k + 1)) = auto(r1)
            return q


@theorem(theory='convergence_modes')
def modes_fast_tail(u: "nat ⇒ real", K: nat):
    "After the index K a sequence with steps below 2^-k moves by at most 2^(1-K)."
    st = given(all(implies(K <= k, abs(u(k + 1) - u(k)) <= power(real(1) / 2, k)) for k in nat))
    show(all(implies(K <= n, abs(u(n) - u(K)) <= 2 * power(real(1) / 2, K)) for n in nat))
    for n in nat:
        if K <= n:
            ge: K <= n
            b0 = modes_fast_step(u=u, K=K, n=n - K)
            b: abs(u(K + (n - K)) - u(K)) <= psum(lambda j: power(real(1) / 2, K + j), n - K) = by(b0, st)
            g = modes_geo_tail(K=K, n=n - K)
            e1: K + (n - K) == n = by(arith, ge)
            hp = L.banach_half_powers(n=K + (n - K))
            pos: 0 < power(real(1) / 2, K + (n - K)) = L.conjD1(hp)
            b2: abs(u(n) - u(K)) <= psum(lambda j: power(real(1) / 2, K + j), n - K) = by(e1, b)
            r: abs(u(n) - u(K)) <= 2 * power(real(1) / 2, K) = linarith(b2, g, pos)
        q: implies(K <= n, abs(u(n) - u(K)) <= 2 * power(real(1) / 2, K)) = auto(r)
    return auto(q)


@theorem(theory='convergence_modes')
def modes_one_pos(j: nat):
    "A successor is positive."
    show(real(0) < real(j) + 1)
    z: 0 <= real(j) = modes_nat_nonneg(j)
    return linarith(z)


@theorem(theory='convergence_modes')
def modes_fast_limit(u: "nat ⇒ real", K0: nat):
    "A sequence with steps below 2^-k converges."
    st = given(all(implies(K0 <= k, abs(u(k + 1) - u(k)) < power(real(1) / 2, k)) for k in nat))
    show(any(seq_lim(u, l) for l in real))
    for j in nat:
        one: real(0) < real(1) = linarith
        sp: real(0) < real(j) + 1 = modes_one_pos(j)
        bk: real(0) < real(1) / (real(j) + 1) = L.real_lt_div(one, sp)
        x: 0 < real(1) / (real(j) + 1) / 2 = linarith(bk)
        hs = modes_half_small(x)
        N0, hN0 = choose(hs)
        hj = modes_half_le(n=N0, j=K0)
        for k in nat:
            if N0 + K0 <= k:
                ge: N0 + K0 <= k
                g0: K0 <= k = by(arith, ge)
                y: abs(u(k + 1) - u(k)) < power(real(1) / 2, k) = by(st(k), g0)
                z: abs(u(k + 1) - u(k)) <= power(real(1) / 2, k) = linarith(y)
            w: implies(N0 + K0 <= k, abs(u(k + 1) - u(k)) <= power(real(1) / 2, k)) = auto(z)
        st2: all(implies(N0 + K0 <= k, abs(u(k + 1) - u(k)) <= power(real(1) / 2, k)) for k in nat) = auto(w)
        tl = modes_fast_tail(st2)
        small: 2 * power(real(1) / 2, N0 + K0) <= real(1) / (real(j) + 1) = linarith(hj, hN0)
        for n in nat:
            if N0 + K0 <= n:
                ge2: N0 + K0 <= n
                t1: abs(u(n) - u(N0 + K0)) <= 2 * power(real(1) / 2, N0 + K0) = by(tl(n), ge2)
                t2: abs(u(n) - u(N0 + K0)) <= real(1) / (real(j) + 1) = linarith(t1, small)
            q: implies(N0 + K0 <= n, abs(u(n) - u(N0 + K0)) <= real(1) / (real(j) + 1)) = auto(t2)
        al: all(implies(N0 + K0 <= n, abs(u(n) - u(N0 + K0)) <= real(1) / (real(j) + 1)) for n in nat) = auto(q)
        ex: any(all(implies(N <= n, abs(u(n) - u(N)) <= real(1) / (real(j) + 1)) for n in nat) for N in nat) = by(al, witness=N0 + K0)
    c: all(any(all(implies(N <= n, abs(u(n) - u(N)) <= real(1) / (real(j) + 1)) for n in nat) for N in nat) for j in nat) = auto(ex)
    return L.seq_lim_cauchy(c)


@theorem(theory='convergence_modes')
def modes_limit_close(u: "nat ⇒ real", l: real, K: nat, c: real):
    "A limit of numbers within c of a value is within c of it."
    lim, near = given(seq_lim(u, l), all(implies(K <= n, abs(u(n) - u(K)) <= c) for n in nat))
    show(abs(l - u(K)) <= c)
    ul = L.seq_lim_def(lim)
    if ~(abs(l - u(K)) <= c):
        ng: ~(abs(l - u(K)) <= c)
        ep: 0 < abs(l - u(K)) - c = by(arith, ng)
        ux = ul(abs(l - u(K)) - c)
        x: any(all(implies(N <= n, abs(u(n) - l) < abs(l - u(K)) - c) for n in nat) for N in nat) = by(ux, ep)
        N, hN = choose(x)
        g1: N <= N + K = by(arith)
        g2: K <= N + K = by(arith)
        a1: abs(u(N + K) - l) < abs(l - u(K)) - c = by(hN(N + K), g1)
        a2: abs(u(N + K) - u(K)) <= c = by(near(N + K), g2)
        f: False = by(arith, a1, a2)
    return auto(f)


@theorem(theory='convergence_modes')
def modes_le_of_increasing(r: "nat ⇒ nat", k: nat):
    "Strictly increasing indices are at least their position."
    show(implies(all(r(n) < r(n + 1) for n in nat), k <= r(k)))
    match k:
        case 0:
            z: 0 <= r(0) = by(arith)
            return auto(z)
        case Suc(j):
            if all(r(n) < r(n + 1) for n in nat):
                inc: all(r(n) < r(n + 1) for n in nat)
                ih0 = modes_le_of_increasing(r=r, k=j)
                ih: j <= r(j) = by(ih0, inc)
                s: r(j) < r(j + 1) = by(inc(j))
                t2: j + 1 <= r(j + 1) = by(arith, ih, s)
            q: implies(all(r(n) < r(n + 1) for n in nat), j + 1 <= r(j + 1)) = auto(t2)
            return q


@theorem(theory='convergence_modes')
def modes_seq_lim_const(u: "nat ⇒ real", c: real):
    "A constant sequence converges to its value."
    eq = given(all(u(n) == c for n in nat))
    show(seq_lim(u, c))
    for e in real:
        if 0 < e:
            ep: 0 < e
            for n in nat:
                if 0 <= n:
                    v0: u(n) == c = by(eq(n))
                    v: abs(u(n) - c) < e = by(arith, v0, ep)
                q: implies(0 <= n, abs(u(n) - c) < e) = auto(v)
            al: all(implies(0 <= n, abs(u(n) - c) < e) for n in nat) = auto(q)
            ex: any(all(implies(N <= n, abs(u(n) - c) < e) for n in nat) for N in nat) = by(al, witness=nat(0))
    g: all(implies(0 < e, any(all(implies(N <= n, abs(u(n) - c) < e) for n in nat) for N in nat)) for e in real) = auto(ex)
    return by(L.seq_lim_def, g)


@theorem(theory='convergence_modes')
def modes_inter_small(D: Set[Set[a]], m: "'a set ⇒ real", A: "nat ⇒ 'a set"):
    "Sets of measures below 2^-j have a common part of measure zero."
    h, AD, Am = given(is_measure(D, m), all(A(j) in D for j in nat), all(m(A(j)) <= power(real(1) / 2, j) for j in nat))
    show(any((B in D) and (m(B) == 0) and all(implies(~(w in B), any(~(w in A(j)) for j in nat)) for w in a) and all(implies(~(w in A(j)), ~(w in B)) for w in a for j in nat) for B in sets))
    a0: A(0) in D = AD(0)

    def S(j: nat):
        return diff(A(0), A(j))

    for j in nat:
        aj: A(j) in D = AD(j)
        sj: S(j) in D = L.measure_diff(h, a0, aj)
        for w in a:
            e1: (w in diff(A(0), A(j))) == ((w in A(0)) and ~(w in A(j))) = L.member_diff
            sub1: implies(w in S(j), w in A(0)) = by(auto, e1)
    SD: all(S(j) in D for j in nat) = auto(sj)
    ssub: all(implies(w in S(j), w in A(0)) for j in nat for w in a) = auto(sub1)
    U = {w for w in a if any(w in S(j) for j in nat)}
    UD: U in D = L.measure_bounded_union(h, SD, a0, ssub)
    B = diff(A(0), U)
    BD: B in D = L.measure_diff(h, a0, UD)
    for w in a:
        e1: (w in diff(A(0), U)) == ((w in A(0)) and ~(w in U)) = L.member_diff
        e2: (w in U) == any(w in S(j) for j in nat) = L.member_collect
        for j in nat:
            e3: (w in diff(A(0), A(j))) == ((w in A(0)) and ~(w in A(j))) = L.member_diff
            if w in B:
                yb: w in B
                p1: (w in A(0)) and ~(w in U) = by(e1, yb)
                a0w: w in A(0) = L.conjD1(p1)
                nu: ~(w in U) = L.conjD2(p1)
                if ~(w in A(j)):
                    na: ~(w in A(j))
                    sjw: w in S(j) = by(e3, L.conjI(a0w, na))
                    ex: any(w in S(i) for i in nat) = by(sjw, witness=j)
                    uw: w in U = by(e2, ex)
                    f: False = by(auto, uw, nu)
                inA: w in A(j) = auto(f)
            t: implies(w in B, w in A(j)) = auto(inA)
            t2: implies(~(w in A(j)), ~(w in B)) = by(auto, t)
        al: all(implies(w in B, w in A(j)) for j in nat) = auto(t)
        if ~(w in B):
            nb: ~(w in B)
            if ~any(~(w in A(j)) for j in nat):
                none: ~any(~(w in A(j)) for j in nat)
                for j in nat:
                    if ~(w in A(j)):
                        na: ~(w in A(j))
                        ex1: any(~(w in A(i)) for i in nat) = by(na, witness=j)
                        f1: False = by(auto, ex1, none)
                    ya: w in A(j) = auto(f1)
                every: all(w in A(j) for j in nat) = auto(ya)
                a0w: w in A(0) = every(0)
                if w in U:
                    uw: w in U
                    ex2: any(w in S(j) for j in nat) = by(e2, uw)
                    j, hj = choose(ex2)
                    e4: (w in diff(A(0), A(j))) == ((w in A(0)) and ~(w in A(j))) = L.member_diff
                    p2: (w in A(0)) and ~(w in A(j)) = by(e4, hj)
                    f2: False = by(auto, L.conjD2(p2), every(j))
                nu: ~(w in U) = auto(f2)
                yb: w in B = by(e1, L.conjI(a0w, nu))
                f3: False = by(auto, yb, nb)
            x: any(~(w in A(j)) for j in nat) = auto(f3)
        out: implies(~(w in B), any(~(w in A(j)) for j in nat)) = auto(x)
    outs: all(implies(~(w in B), any(~(w in A(j)) for j in nat)) for w in a) = auto(out)
    ins: all(implies(~(w in A(j)), ~(w in B)) for w in a for j in nat) = auto(t2)
    ins2: all(implies(w in B, w in A(j)) for w in a for j in nat) = auto(t)
    for j in nat:
        aj: A(j) in D = AD(j)
        sb: all(implies(w in B, w in A(j)) for w in a) = auto(ins2)
        le: m(B) <= m(A(j)) = L.measure_mono(h, BD, aj, sb)
        le2: m(B) <= power(real(1) / 2, j) = linarith(le, Am(j))
    les: all(m(B) <= power(real(1) / 2, j) for j in nat) = auto(le2)
    pos: 0 <= m(B) = L.measure_nonneg(h, BD)
    if ~(m(B) == 0):
        nz: ~(m(B) == 0)
        bp: 0 < m(B) = by(arith, pos, nz)
        hs = modes_half_small(bp)
        j, hj = choose(hs)
        f4: False = linarith(les(j), hj)
    mz: m(B) == 0 = auto(f4)
    return by(L.conjI(BD, L.conjI(mz, L.conjI(outs, ins))), witness=B)


@theorem(theory='convergence_modes')
def modes_two_cover(D: Set[Set[a]], m: "'a set ⇒ real", Y: "'a ⇒ real", e: real, d: real, P: Set[a], Q: Set[a]):
    "A level set covered by two small sets is small."
    h, rv, hP, hQ, sub, mP, mQ = given(is_measure(D, m), random_var(measurable_sets(D), Y), P in D, Q in D,
        all(implies(e <= abs(Y(w)), (w in P) or (w in Q)) for w in a), m(P) <= d / 2, m(Q) <= d / 2)
    show(({w for w in a if e <= abs(Y(w))} in D) and (m({w for w in a if e <= abs(Y(w))}) <= d))
    U = {w for w in a if (w in P) or (w in Q)}
    for w in a:
        mu: (w in U) == ((w in P) or (w in Q)) = L.member_collect
        sb: implies(e <= abs(Y(w)), w in U) = by(auto, mu, sub)
    us: all(implies(e <= abs(Y(w)), w in U) for w in a) = auto(sb)
    mus: all((w in U) == ((w in P) or (w in Q)) for w in a) = auto(mu)
    un = L.measure_union(h, hP, hQ, mus)
    UD: U in D = L.conjD1(un)
    mu_eq: m(U) == m(P) + m(diff(Q, P)) = L.conjD2(un)
    dD: diff(Q, P) in D = L.measure_diff(h, hQ, hP)
    for w in a:
        md: (w in diff(Q, P)) == ((w in Q) and ~(w in P)) = L.member_diff
        dq: implies(w in diff(Q, P), w in Q) = by(auto, md)
    dqs: all(implies(w in diff(Q, P), w in Q) for w in a) = auto(dq)
    le1: m(diff(Q, P)) <= m(Q) = L.measure_mono(h, dD, hQ, dqs)
    SD: {w for w in a if e <= abs(Y(w))} in D = modes_level_in(h, rv, UD, us)
    for w in a:
        ms: (w in {w for w in a if e <= abs(Y(w))}) == (e <= abs(Y(w))) = L.member_collect
        if w in {w for w in a if e <= abs(Y(w))}:
            inS: w in {w for w in a if e <= abs(Y(w))}
            y: e <= abs(Y(w)) = by(ms, inS)
            inU: w in U = by(us(w), y)
        su: implies(w in {w for w in a if e <= abs(Y(w))}, w in U) = auto(inU)
    sus: all(implies(w in {w for w in a if e <= abs(Y(w))}, w in U) for w in a) = auto(su)
    le2: m({w for w in a if e <= abs(Y(w))}) <= m(U) = L.measure_mono(h, SD, UD, sus)
    fin: m({w for w in a if e <= abs(Y(w))}) <= d = linarith(le2, mu_eq, le1, mP, mQ)
    return L.conjI(SD, fin)


@theorem(theory='convergence_modes')
def modes_cim_intro(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real"):
    "Convergence in measure from the statement with two positive numbers."
    h, rds, full = given(is_measure(D, m), all(random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) for n in nat),
        all(implies(0 < e, all(implies(0 < d, any(all(implies(N <= n, ({w for w in a if e <= abs(X(n, w) - Z(w))} in D) and (m({w for w in a if e <= abs(X(n, w) - Z(w))}) <= d)) for n in nat) for N in nat)) for d in real)) for e in real))
    show(converges_in_measure(D, m, X, Z))
    for e in real:
        if 0 < e:
            ep: 0 < e
            f1: all(implies(0 < d, any(all(implies(N <= n, ({w for w in a if e <= abs(X(n, w) - Z(w))} in D) and (m({w for w in a if e <= abs(X(n, w) - Z(w))}) <= d)) for n in nat) for N in nat)) for d in real) = by(full(e), ep)
            one: 0 < real(1) = linarith
            x1: any(all(implies(N <= n, ({w for w in a if e <= abs(X(n, w) - Z(w))} in D) and (m({w for w in a if e <= abs(X(n, w) - Z(w))}) <= 1)) for n in nat) for N in nat) = by(f1(1), one)
            N1, h1 = choose(x1)
            for n in nat:
                if N1 <= n:
                    g1: N1 <= n
                    y: ({w for w in a if e <= abs(X(n, w) - Z(w))} in D) and (m({w for w in a if e <= abs(X(n, w) - Z(w))}) <= 1) = by(h1(n), g1)
                    yD: {w for w in a if e <= abs(X(n, w) - Z(w))} in D = L.conjD1(y)
                q1: implies(N1 <= n, {w for w in a if e <= abs(X(n, w) - Z(w))} in D) = auto(yD)
            al1: all(implies(N1 <= n, {w for w in a if e <= abs(X(n, w) - Z(w))} in D) for n in nat) = auto(q1)
            first: any(all(implies(N <= n, {w for w in a if e <= abs(X(n, w) - Z(w))} in D) for n in nat) for N in nat) = by(al1, witness=N1)

            def V(n: nat):
                return m({w for w in a if e <= abs(X(n, w) - Z(w))})

            for d in real:
                if 0 < d:
                    dp: 0 < d
                    d2: 0 < d / 2 = linarith(dp)
                    x2: any(all(implies(N <= n, ({w for w in a if e <= abs(X(n, w) - Z(w))} in D) and (m({w for w in a if e <= abs(X(n, w) - Z(w))}) <= d / 2)) for n in nat) for N in nat) = by(f1(d / 2), d2)
                    N2, h2 = choose(x2)
                    for n in nat:
                        if N2 <= n:
                            g2: N2 <= n
                            y2: ({w for w in a if e <= abs(X(n, w) - Z(w))} in D) and (m({w for w in a if e <= abs(X(n, w) - Z(w))}) <= d / 2) = by(h2(n), g2)
                            pos: 0 <= m({w for w in a if e <= abs(X(n, w) - Z(w))}) = L.measure_nonneg(h, L.conjD1(y2))
                            v: abs(V(n) - 0) < d = by(arith, pos, L.conjD2(y2), dp)
                        q2: implies(N2 <= n, abs(V(n) - 0) < d) = auto(v)
                    al2: all(implies(N2 <= n, abs(V(n) - 0) < d) for n in nat) = auto(q2)
                    ex2: any(all(implies(N <= n, abs(V(n) - 0) < d) for n in nat) for N in nat) = by(al2, witness=N2)
            near: all(implies(0 < d, any(all(implies(N <= n, abs(V(n) - 0) < d) for n in nat) for N in nat)) for d in real) = auto(ex2)
            sl: seq_lim(V, 0) = by(L.seq_lim_def, near)
            both: any(all(implies(N <= n, {w for w in a if e <= abs(X(n, w) - Z(w))} in D) for n in nat) for N in nat) and seq_lim(lambda n: m({w for w in a if e <= abs(X(n, w) - Z(w))}), 0) = by(L.conjI(first, sl))
        b: implies(0 < e, any(all(implies(N <= n, {w for w in a if e <= abs(X(n, w) - Z(w))} in D) for n in nat) for N in nat) and seq_lim(lambda n: m({w for w in a if e <= abs(X(n, w) - Z(w))}), 0)) = auto(both)
    rest: all(implies(0 < e, any(all(implies(N <= n, {w for w in a if e <= abs(X(n, w) - Z(w))} in D) for n in nat) for N in nat) and seq_lim(lambda n: m({w for w in a if e <= abs(X(n, w) - Z(w))}), 0)) for e in real) = auto(b)
    return by(L.converges_in_measure_def, L.conjI(rds, rest))


@theorem(theory='convergence_modes')
def converges_in_measure_cauchy(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real"):
    "A sequence of measurable functions that is Cauchy in measure converges in measure to a measurable function (Tao, Exercise 1.5.10)."
    h, rvx, cau = given(is_measure(D, m), all(random_var(measurable_sets(D), X(n)) for n in nat),
        all(implies(0 < e, all(implies(0 < d, any(all(implies(N <= p, implies(N <= q, ({w for w in a if e <= abs(X(p, w) - X(q, w))} in D) and (m({w for w in a if e <= abs(X(p, w) - X(q, w))}) <= d))) for p in nat for q in nat) for N in nat)) for d in real)) for e in real))
    show(any(random_var(measurable_sets(D), Z) and converges_in_measure(D, m, X, Z) for Z in funs))
    sg = L.sigma_algebra_measurable_sets(h)

    def Q(j: nat, n: nat) -> bool:
        return all(implies(n <= p, implies(n <= q, ({w for w in a if power(real(1) / 2, j) <= abs(X(p, w) - X(q, w))} in D) and (m({w for w in a if power(real(1) / 2, j) <= abs(X(p, w) - X(q, w))}) <= power(real(1) / 2, j)))) for p in nat for q in nat)

    for j in nat:
        hp = L.banach_half_powers(n=j)
        pj: 0 < power(real(1) / 2, j) = L.conjD1(hp)
        c1 = cau(power(real(1) / 2, j))
        c2: all(implies(0 < d, any(all(implies(N <= p, implies(N <= q, ({w for w in a if power(real(1) / 2, j) <= abs(X(p, w) - X(q, w))} in D) and (m({w for w in a if power(real(1) / 2, j) <= abs(X(p, w) - X(q, w))}) <= d))) for p in nat for q in nat) for N in nat)) for d in real) = by(c1, pj)
        c3 = c2(power(real(1) / 2, j))
        c4: any(all(implies(N <= p, implies(N <= q, ({w for w in a if power(real(1) / 2, j) <= abs(X(p, w) - X(q, w))} in D) and (m({w for w in a if power(real(1) / 2, j) <= abs(X(p, w) - X(q, w))}) <= power(real(1) / 2, j)))) for p in nat for q in nat) for N in nat) = by(c3, pj)
        N, hN = choose(c4)
        for n in nat:
            if N <= n:
                ge: N <= n
                for p in nat:
                    for q in nat:
                        if n <= p:
                            np: n <= p
                            if n <= q:
                                nq: n <= q
                                gp: N <= p = by(arith, ge, np)
                                gq: N <= q = by(arith, ge, nq)
                                r: ({w for w in a if power(real(1) / 2, j) <= abs(X(p, w) - X(q, w))} in D) and (m({w for w in a if power(real(1) / 2, j) <= abs(X(p, w) - X(q, w))}) <= power(real(1) / 2, j)) = by(hN(p, q), gp, gq)
                        t: implies(n <= p, implies(n <= q, ({w for w in a if power(real(1) / 2, j) <= abs(X(p, w) - X(q, w))} in D) and (m({w for w in a if power(real(1) / 2, j) <= abs(X(p, w) - X(q, w))}) <= power(real(1) / 2, j)))) = auto(r)
                qn: Q(j, n) = auto(t)
            u: implies(N <= n, Q(j, n)) = auto(qn)
        al: all(implies(N <= n, Q(j, n)) for n in nat) = auto(u)
        ex: any(all(implies(N <= n, Q(j, n)) for n in nat) for N in nat) = by(al, witness=N)
    exs: all(any(all(implies(N <= n, Q(j, n)) for n in nat) for N in nat) for j in nat) = auto(ex)
    ch: any(all(r(k) < r(Suc(k)) and Q(k, r(k)) for k in nat) for r in natfuns) = modes_increasing_choice(exs, P=Fn[nat, nat, bool](lambda j, n: Q(j, n)))
    r, hr = choose(ch)

    def Y(k: nat, w: a):
        return X(r(Suc(k)), w) - X(r(k), w)

    for k in nat:
        hk: (r(k) < r(Suc(k))) and Q(k, r(k)) = by(hr(k))
        qk: Q(k, r(k)) = L.conjD2(hk)
        lt: r(k) < r(Suc(k)) = L.conjD1(hk)
        g1: r(k) <= r(Suc(k)) = by(arith, lt)
        g2: r(k) <= r(k) = by(arith)
        y: ({w for w in a if power(real(1) / 2, k) <= abs(X(r(Suc(k)), w) - X(r(k), w))} in D) and (m({w for w in a if power(real(1) / 2, k) <= abs(X(r(Suc(k)), w) - X(r(k), w))}) <= power(real(1) / 2, k)) = by(qk, g1, g2)
        y1: {w for w in a if power(real(1) / 2, k) <= abs(Y(k, w))} in D = L.conjD1(y)
        y2: m({w for w in a if power(real(1) / 2, k) <= abs(Y(k, w))}) <= power(real(1) / 2, k) = L.conjD2(y)
    for k in nat:
        hk2: (r(k) < r(Suc(k))) and Q(k, r(k)) = by(hr(k))
        ek: Suc(k) == k + 1 = by(arith)
        lt0: r(k) < r(Suc(k)) = L.conjD1(hk2)
        lt1: r(k) < r(k + 1) = by(ek, lt0)
    inc: all(r(k) < r(k + 1) for k in nat) = auto(lt1)
    mem: all({w for w in a if power(real(1) / 2, k) <= abs(Y(k, w))} in D for k in nat) = auto(y1)
    sml: all(m({w for w in a if power(real(1) / 2, k) <= abs(Y(k, w))}) <= power(real(1) / 2, k) for k in nat) = auto(y2)
    for j in nat:
        hp = L.banach_half_powers(n=j)
        pj: 0 < power(real(1) / 2, j) = L.conjD1(hp)
        fu = modes_fast_union(h, mem, sml, pj)
        ex: any((A in D) and (m(A) <= power(real(1) / 2, j)) and any(all(all(implies(K <= k, implies(~(w in A), abs(Y(k, w)) < power(real(1) / 2, k))) for w in a) for k in nat) for K in nat) for A in sets) = by(fu)
    exa: all(any((A in D) and (m(A) <= power(real(1) / 2, j)) and any(all(all(implies(K <= k, implies(~(w in A), abs(Y(k, w)) < power(real(1) / 2, k))) for w in a) for k in nat) for K in nat) for A in sets) for j in nat) = auto(ex)
    pa: any(all((A(j) in D) and (m(A(j)) <= power(real(1) / 2, j)) and any(all(all(implies(K <= k, implies(~(w in A(j)), abs(Y(k, w)) < power(real(1) / 2, k))) for w in a) for k in nat) for K in nat) for j in nat) for A in setseqs) = by(L.skolem_thm, exa)
    A, hA = choose(pa)
    for j in nat:
        aj: (A(j) in D) and (m(A(j)) <= power(real(1) / 2, j)) and any(all(all(implies(K <= k, implies(~(w in A(j)), abs(Y(k, w)) < power(real(1) / 2, k))) for w in a) for k in nat) for K in nat) = by(hA(j))
        aD: A(j) in D = L.conjD1(aj)
        am: m(A(j)) <= power(real(1) / 2, j) = L.conjD1(L.conjD2(aj))
        ak: any(all(all(implies(K <= k, implies(~(w in A(j)), abs(Y(k, w)) < power(real(1) / 2, k))) for w in a) for k in nat) for K in nat) = L.conjD2(L.conjD2(aj))
    AD: all(A(j) in D for j in nat) = auto(aD)
    Am: all(m(A(j)) <= power(real(1) / 2, j) for j in nat) = auto(am)
    Ak: all(any(all(all(implies(K <= k, implies(~(w in A(j)), abs(Y(k, w)) < power(real(1) / 2, k))) for w in a) for k in nat) for K in nat) for j in nat) = auto(ak)
    bx = modes_inter_small(h, AD, Am)
    B, hB = choose(bx)
    BD: B in D = L.conjD1(hB)
    B0: m(B) == 0 = L.conjD1(L.conjD2(hB))
    Bm = L.conjD2(L.conjD2(hB))
    Bm1 = L.conjD1(Bm)
    Bm2 = L.conjD2(Bm)
    Bms: B in measurable_sets(D) = L.measure_measurable_finite(h, BD)

    def W(k: nat, w: a):
        return X(r(k), w)

    for w in a:
        if ~(w in B):
            nb: ~(w in B)
            x: any(~(w in A(j)) for j in nat) = by(Bm1(w), nb)
            j, hj = choose(x)
            kk: any(all(all(implies(K <= k, implies(~(v in A(j)), abs(Y(k, v)) < power(real(1) / 2, k))) for v in a) for k in nat) for K in nat) = by(Ak(j))
            K, hK = choose(kk)
            for k in nat:
                if K <= k:
                    ge: K <= k
                    z0: abs(X(r(Suc(k)), w) - X(r(k), w)) < power(real(1) / 2, k) = by(hK(k, w), ge, hj)
                    ek: Suc(k) == k + 1 = by(arith)
                    z: abs(X(r(k + 1), w) - X(r(k), w)) < power(real(1) / 2, k) = by(ek, z0)
                s: implies(K <= k, abs(W(k + 1, w) - W(k, w)) < power(real(1) / 2, k)) = auto(z)
            st: all(implies(K <= k, abs(W(k + 1, w) - W(k, w)) < power(real(1) / 2, k)) for k in nat) = auto(s)
            fl = modes_fast_limit(st, u=Fn[nat, real](lambda k: W(k, w)), K0=K)
            l0, hl = choose(fl)
            yes: any(implies(~(w in B), seq_lim(lambda k: W(k, w), l)) and implies(w in B, l == real(0)) for l in real) = by(auto, hl, nb, witness=l0)
        else:
            yb: w in B = by(auto)
            zz: real(0) == real(0) = L.eq_refl
            yes2: implies(~(w in B), seq_lim(lambda k: W(k, w), real(0))) and implies(w in B, real(0) == real(0)) = by(auto, yb, zz)
            yes: any(implies(~(w in B), seq_lim(lambda k: W(k, w), l)) and implies(w in B, l == real(0)) for l in real) = by(yes2, witness=real(0))
    lx: all(any(implies(~(w in B), seq_lim(lambda k: W(k, w), l)) and implies(w in B, l == real(0)) for l in real) for w in a) = auto(yes)
    pz: any(all(implies(~(w in B), seq_lim(lambda k: W(k, w), Z(w))) and implies(w in B, Z(w) == real(0)) for w in a) for Z in funs) = by(L.skolem_thm, lx)
    Z, hZ = choose(pz)

    def V(k: nat, w: a):
        return 0 if w in B else X(r(k), w)

    cB: {w for w in a if ~(w in B)} in measurable_sets(D) = L.event_not(sg, L.event_member(Bms))
    for k in nat:
        rk: random_var(measurable_sets(D), X(r(k))) = rvx(r(k))
        rc: random_var(measurable_sets(D), lambda w: X(r(k), w) if w in {w for w in a if ~(w in B)} else 0) = L.rv_restrict(sg, cB, rk)
        for w in a:
            mc: (w in {w for w in a if ~(w in B)}) == ~(w in B) = L.member_collect
            if w in B:
                yb: w in B
                n1: ~(w in {w for w in a if ~(w in B)}) = by(auto, mc, yb)
                v1: (X(r(k), w) if w in {w for w in a if ~(w in B)} else 0) == 0 = L.if_not_P1(n1)
                v2: V(k, w) == 0 = L.if_P1(yb)
                ev: (X(r(k), w) if w in {w for w in a if ~(w in B)} else 0) == V(k, w) = by(v1, v2)
            else:
                nb: ~(w in B)
                y1: w in {w for w in a if ~(w in B)} = by(mc, nb)
                v1: (X(r(k), w) if w in {w for w in a if ~(w in B)} else 0) == X(r(k), w) = L.if_P1(y1)
                v2: V(k, w) == X(r(k), w) = L.if_not_P1(nb)
                ev: (X(r(k), w) if w in {w for w in a if ~(w in B)} else 0) == V(k, w) = by(v1, v2)
            ev2: (X(r(k), w) if w in {w for w in a if ~(w in B)} else 0) == V(k, w) = ev
        evs: all((X(r(k), w) if w in {w for w in a if ~(w in B)} else 0) == V(k, w) for w in a) = auto(ev2)
        fe: (lambda w: X(r(k), w) if w in {w for w in a if ~(w in B)} else 0) == V(k) = L.extension(evs)
        rv: random_var(measurable_sets(D), V(k)) = by(fe, rc)
    rvs: all(random_var(measurable_sets(D), V(k)) for k in nat) = auto(rv)
    for w in a:
        hz: implies(~(w in B), seq_lim(lambda k: W(k, w), Z(w))) and implies(w in B, Z(w) == real(0)) = by(hZ(w))
        if w in B:
            yb: w in B
            h2 = L.conjD2(hz)
            z0: Z(w) == real(0) = by(h2, yb)
            for k in nat:
                v2: V(k, w) == 0 = L.if_P1(yb)
                c: V(k, w) == Z(w) = by(v2, z0)
            cs: all(V(k, w) == Z(w) for k in nat) = auto(c)
            sl: seq_lim(lambda k: V(k, w), Z(w)) = modes_seq_lim_const(cs)
        else:
            nb: ~(w in B)
            h1 = L.conjD1(hz)
            l1: seq_lim(lambda k: W(k, w), Z(w)) = by(h1, nb)
            for k in nat:
                v2: V(k, w) == X(r(k), w) = L.if_not_P1(nb)
            es: all(V(k, w) == W(k, w) for k in nat) = auto(v2)
            fe: (lambda k: V(k, w)) == (lambda k: W(k, w)) = L.extension(es)
            sl: seq_lim(lambda k: V(k, w), Z(w)) = by(fe, l1)
        sl2: seq_lim(lambda k: V(k, w), Z(w)) = sl
    cv: all(seq_lim(lambda k: V(k, w), Z(w)) for w in a) = auto(sl2)
    rZ: random_var(measurable_sets(D), Z) = L.rv_limit(sg, rvs, cv)
    for n in nat:
        rd: random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) = L.rv_sub(sg, rvx(n), rZ)
    rds: all(random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) for n in nat) = auto(rd)
    for e in real:
        if 0 < e:
            ep: 0 < e
            e2: 0 < e / 2 = linarith(ep)
            e4: 0 < e / 4 = linarith(ep)
            for d in real:
                if 0 < d:
                    dp: 0 < d
                    d2: 0 < d / 2 = linarith(dp)
                    c1: all(implies(0 < t, any(all(implies(N <= p, implies(N <= q, ({w for w in a if e / 2 <= abs(X(p, w) - X(q, w))} in D) and (m({w for w in a if e / 2 <= abs(X(p, w) - X(q, w))}) <= t))) for p in nat for q in nat) for N in nat)) for t in real) = by(cau(e / 2), e2)
                    c2: any(all(implies(N <= p, implies(N <= q, ({w for w in a if e / 2 <= abs(X(p, w) - X(q, w))} in D) and (m({w for w in a if e / 2 <= abs(X(p, w) - X(q, w))}) <= d / 2))) for p in nat for q in nat) for N in nat) = by(c1(d / 2), d2)
                    Nc, hNc = choose(c2)
                    s1 = modes_half_small(d2)
                    j1, hj1 = choose(s1)
                    s2 = modes_half_small(e4)
                    j2, hj2 = choose(s2)
                    kk: any(all(all(implies(K <= k, implies(~(w in A(j1)), abs(Y(k, w)) < power(real(1) / 2, k))) for w in a) for k in nat) for K in nat) = by(Ak(j1))
                    K0, hK0 = choose(kk)
                    KK = K0 + j2 + Nc
                    g0: K0 <= KK = by(arith)
                    gc: Nc <= KK = by(arith)
                    hle = modes_half_le(n=j2, j=K0 + Nc)
                    eK: j2 + (K0 + Nc) == KK = by(arith)
                    hK2: power(real(1) / 2, KK) <= power(real(1) / 2, j2) = by(eK, hle)
                    rk0 = modes_le_of_increasing(r=r, k=KK)
                    rk: KK <= r(KK) = by(rk0, inc)
                    qK: Nc <= r(KK) = by(arith, gc, rk)
                    AmJ: m(A(j1)) <= d / 2 = linarith(Am(j1), hj1)
                    for n in nat:
                        if Nc <= n:
                            gn: Nc <= n
                            ca: ({w for w in a if e / 2 <= abs(X(n, w) - X(r(KK), w))} in D) and (m({w for w in a if e / 2 <= abs(X(n, w) - X(r(KK), w))}) <= d / 2) = by(hNc(n, r(KK)), gn, qK)
                            C1: {w for w in a if e / 2 <= abs(X(n, w) - X(r(KK), w))} in D = L.conjD1(ca)
                            C2: m({w for w in a if e / 2 <= abs(X(n, w) - X(r(KK), w))}) <= d / 2 = L.conjD2(ca)
                            for w in a:
                                if e <= abs(X(n, w) - Z(w)):
                                    big: e <= abs(X(n, w) - Z(w))
                                    if ~(w in A(j1)):
                                        na: ~(w in A(j1))
                                        nb: ~(w in B) = by(Bm2(w, j1), na)
                                        for k in nat:
                                            if KK <= k:
                                                gk: KK <= k
                                                g3: K0 <= k = by(arith, g0, gk)
                                                z0: abs(X(r(Suc(k)), w) - X(r(k), w)) < power(real(1) / 2, k) = by(hK0(k, w), g3, na)
                                                ek: Suc(k) == k + 1 = by(arith)
                                                z: abs(X(r(k + 1), w) - X(r(k), w)) < power(real(1) / 2, k) = by(ek, z0)
                                                z2: abs(W(k + 1, w) - W(k, w)) <= power(real(1) / 2, k) = linarith(z)
                                            sk: implies(KK <= k, abs(W(k + 1, w) - W(k, w)) <= power(real(1) / 2, k)) = auto(z2)
                                        st: all(implies(KK <= k, abs(W(k + 1, w) - W(k, w)) <= power(real(1) / 2, k)) for k in nat) = auto(sk)
                                        tl = modes_fast_tail(st, u=Fn[nat, real](lambda k: W(k, w)), K=KK)
                                        hz3: implies(~(w in B), seq_lim(lambda k: W(k, w), Z(w))) and implies(w in B, Z(w) == real(0)) = by(hZ(w))
                                        h4 = L.conjD1(hz3)
                                        l1: seq_lim(lambda k: W(k, w), Z(w)) = by(h4, nb)
                                        cl: abs(Z(w) - W(KK, w)) <= 2 * power(real(1) / 2, KK) = modes_limit_close(l1, tl, u=Fn[nat, real](lambda k: W(k, w)), l=Z(w), K=KK, c=2 * power(real(1) / 2, KK))
                                        big2: e / 2 <= abs(X(n, w) - X(r(KK), w)) = by(arith, big, cl, hK2, hj2)
                                    imp: implies(~(w in A(j1)), e / 2 <= abs(X(n, w) - X(r(KK), w))) = auto(big2)
                                mm: (w in {w for w in a if e / 2 <= abs(X(n, w) - X(r(KK), w))}) == (e / 2 <= abs(X(n, w) - X(r(KK), w))) = L.member_collect
                                t: implies(e <= abs(X(n, w) - Z(w)), (w in {w for w in a if e / 2 <= abs(X(n, w) - X(r(KK), w))}) or (w in A(j1))) = by(auto, imp, mm)
                            sub: all(implies(e <= abs(X(n, w) - Z(w)), (w in {w for w in a if e / 2 <= abs(X(n, w) - X(r(KK), w))}) or (w in A(j1))) for w in a) = auto(t)
                            rdn: random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) = rds(n)
                            AjD: A(j1) in D = AD(j1)
                            res: ({w for w in a if e <= abs(X(n, w) - Z(w))} in D) and (m({w for w in a if e <= abs(X(n, w) - Z(w))}) <= d) = modes_two_cover(h, rdn, C1, AjD, sub, C2, AmJ)
                        v: implies(Nc <= n, ({w for w in a if e <= abs(X(n, w) - Z(w))} in D) and (m({w for w in a if e <= abs(X(n, w) - Z(w))}) <= d)) = auto(res)
                    al: all(implies(Nc <= n, ({w for w in a if e <= abs(X(n, w) - Z(w))} in D) and (m({w for w in a if e <= abs(X(n, w) - Z(w))}) <= d)) for n in nat) = auto(v)
                    ex: any(all(implies(N <= n, ({w for w in a if e <= abs(X(n, w) - Z(w))} in D) and (m({w for w in a if e <= abs(X(n, w) - Z(w))}) <= d)) for n in nat) for N in nat) = by(al, witness=Nc)
                y: implies(0 < d, any(all(implies(N <= n, ({w for w in a if e <= abs(X(n, w) - Z(w))} in D) and (m({w for w in a if e <= abs(X(n, w) - Z(w))}) <= d)) for n in nat) for N in nat)) = auto(ex)
            ev: all(implies(0 < d, any(all(implies(N <= n, ({w for w in a if e <= abs(X(n, w) - Z(w))} in D) and (m({w for w in a if e <= abs(X(n, w) - Z(w))}) <= d)) for n in nat) for N in nat)) for d in real) = auto(y)
        z: implies(0 < e, all(implies(0 < d, any(all(implies(N <= n, ({w for w in a if e <= abs(X(n, w) - Z(w))} in D) and (m({w for w in a if e <= abs(X(n, w) - Z(w))}) <= d)) for n in nat) for N in nat)) for d in real)) = auto(ev)
    full: all(implies(0 < e, all(implies(0 < d, any(all(implies(N <= n, ({w for w in a if e <= abs(X(n, w) - Z(w))} in D) and (m({w for w in a if e <= abs(X(n, w) - Z(w))}) <= d)) for n in nat) for N in nat)) for d in real)) for e in real) = auto(z)
    cim: converges_in_measure(D, m, X, Z) = modes_cim_intro(h, rds, full)
    return by(L.conjI(rZ, cim), witness=Z)


@theorem(theory='convergence_modes')
def modes_seq_lim_subseq(u: "nat ⇒ real", l: real, r: "nat ⇒ nat"):
    "A subsequence of a convergent sequence has the same limit."
    lim, inc = given(seq_lim(u, l), all(r(n) < r(n + 1) for n in nat))
    show(seq_lim(lambda k: u(r(k)), l))
    ul = L.seq_lim_def(lim)
    for e in real:
        if 0 < e:
            ep: 0 < e
            ux = ul(e)
            near: any(all(implies(N <= n, abs(u(n) - l) < e) for n in nat) for N in nat) = by(ux, ep)
            N, hN = choose(near)
            for n in nat:
                if N <= n:
                    ge: N <= n
                    le0 = modes_le_of_increasing(r=r, k=n)
                    le: n <= r(n) = by(le0, inc)
                    g: N <= r(n) = by(arith, ge, le)
                    y: abs(u(r(n)) - l) < e = by(hN(r(n)), g)
                q: implies(N <= n, abs(u(r(n)) - l) < e) = auto(y)
            al: all(implies(N <= n, abs(u(r(n)) - l) < e) for n in nat) = auto(q)
            ex: any(all(implies(N <= n, abs(u(r(n)) - l) < e) for n in nat) for N in nat) = by(al, witness=N)
    g2: all(implies(0 < e, any(all(implies(N <= n, abs(u(r(n)) - l) < e) for n in nat) for N in nat)) for e in real) = auto(ex)
    return by(L.seq_lim_def, g2)


@theorem(theory='convergence_modes')
def modes_cim_subseq(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real", r: "nat ⇒ nat"):
    "A subsequence of a sequence that converges in measure converges in measure to the same limit."
    hc, inc = given(converges_in_measure(D, m, X, Z), all(r(n) < r(n + 1) for n in nat))
    show(converges_in_measure(D, m, Fn[nat, a, real](lambda k, w: X(r(k), w)), Z))
    d = L.converges_in_measure_def(hc)
    rvs: all(random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) for n in nat) = L.conjD1(d)
    rest = L.conjD2(d)
    for n in nat:
        rv: random_var(measurable_sets(D), lambda w: X(r(n), w) - Z(w)) = rvs(r(n))
    rvr: all(random_var(measurable_sets(D), lambda w: X(r(n), w) - Z(w)) for n in nat) = auto(rv)
    for e in real:
        if 0 < e:
            ep: 0 < e
            x = rest(e)
            y: any(all(implies(N <= n, {w for w in a if e <= abs(X(n, w) - Z(w))} in D) for n in nat) for N in nat) and seq_lim(lambda n: m({w for w in a if e <= abs(X(n, w) - Z(w))}), 0) = by(x, ep)
            N, hN = choose(L.conjD1(y))
            for n in nat:
                if N <= n:
                    ge: N <= n
                    le0 = modes_le_of_increasing(r=r, k=n)
                    le: n <= r(n) = by(le0, inc)
                    g: N <= r(n) = by(arith, ge, le)
                    md: {w for w in a if e <= abs(X(r(n), w) - Z(w))} in D = by(hN(r(n)), g)
                q: implies(N <= n, {w for w in a if e <= abs(X(r(n), w) - Z(w))} in D) = auto(md)
            al: all(implies(N <= n, {w for w in a if e <= abs(X(r(n), w) - Z(w))} in D) for n in nat) = auto(q)
            first: any(all(implies(N <= n, {w for w in a if e <= abs(X(r(n), w) - Z(w))} in D) for n in nat) for N in nat) = by(al, witness=N)
            sl = modes_seq_lim_subseq(L.conjD2(y), inc, u=Fn[nat, real](lambda n: m({w for w in a if e <= abs(X(n, w) - Z(w))})), r=r)
            sl2: seq_lim(lambda n: m({w for w in a if e <= abs(X(r(n), w) - Z(w))}), 0) = by(sl)
            both: any(all(implies(N <= n, {w for w in a if e <= abs(X(r(n), w) - Z(w))} in D) for n in nat) for N in nat) and seq_lim(lambda n: m({w for w in a if e <= abs(X(r(n), w) - Z(w))}), 0) = by(L.conjI(first, sl2))
        b: implies(0 < e, any(all(implies(N <= n, {w for w in a if e <= abs(X(r(n), w) - Z(w))} in D) for n in nat) for N in nat) and seq_lim(lambda n: m({w for w in a if e <= abs(X(r(n), w) - Z(w))}), 0)) = auto(both)
    full: all(implies(0 < e, any(all(implies(N <= n, {w for w in a if e <= abs(X(r(n), w) - Z(w))} in D) for n in nat) for N in nat) and seq_lim(lambda n: m({w for w in a if e <= abs(X(r(n), w) - Z(w))}), 0)) for e in real) = auto(b)
    return by(L.converges_in_measure_def, L.conjI(rvr, full))


@theorem(theory='convergence_modes')
def modes_riesz_ae(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real"):
    "Riesz's subsequence, in the form used for limits."
    h, hc = given(is_measure(D, m), converges_in_measure(D, m, X, Z))
    show(any(all(r(n) < r(n + 1) for n in nat) and almost_everywhere(D, m, lambda w: seq_lim(lambda k: X(r(k), w), Z(w))) for r in natfuns))
    rs = riesz_subsequence(h, hc)
    r, hr = choose(rs)
    i0: all(r(k) < r(Suc(k)) for k in nat) = L.conjD1(hr)
    ae: almost_everywhere(D, m, lambda w: seq_lim(lambda k: X(r(k), w), Z(w))) = L.conjD2(L.conjD2(hr))
    for n in nat:
        a1: r(n) < r(Suc(n)) = i0(n)
        e: Suc(n) == n + 1 = by(arith)
        a2: r(n) < r(n + 1) = by(e, a1)
    inc: all(r(n) < r(n + 1) for n in nat) = auto(a2)
    return by(L.conjI(inc, ae), witness=r)


@theorem(theory='convergence_modes')
def converges_in_measure_unique(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real", W: "'a ⇒ real"):
    "Limits in measure are unique almost everywhere (Tao, Exercise 1.5.3)."
    h, c1, c2 = given(is_measure(D, m), converges_in_measure(D, m, X, Z), converges_in_measure(D, m, X, W))
    show(almost_everywhere(D, m, lambda w: Z(w) == W(w)))
    x1 = modes_riesz_ae(h, c1)
    r, hr = choose(x1)
    inc = L.conjD1(hr)
    ae1: almost_everywhere(D, m, lambda w: seq_lim(lambda k: X(r(k), w), Z(w))) = L.conjD2(hr)
    c3: converges_in_measure(D, m, Fn[nat, a, real](lambda k, w: X(r(k), w)), W) = modes_cim_subseq(c2, inc)
    x2 = modes_riesz_ae(h, c3, X=Fn[nat, a, real](lambda k, w: X(r(k), w)), Z=W)
    q, hq = choose(x2)
    inq: all(q(n) < q(n + 1) for n in nat) = L.conjD1(hq)
    ae2: almost_everywhere(D, m, lambda w: seq_lim(lambda k: X(r(q(k)), w), W(w))) = L.conjD2(hq)
    both = L.ae_and(h, ae1, ae2, Q=lambda w: seq_lim(lambda k: X(r(k), w), Z(w)), R=lambda w: seq_lim(lambda k: X(r(q(k)), w), W(w)))
    for w in a:
        if seq_lim(lambda k: X(r(k), w), Z(w)) and seq_lim(lambda k: X(r(q(k)), w), W(w)):
            hh: seq_lim(lambda k: X(r(k), w), Z(w)) and seq_lim(lambda k: X(r(q(k)), w), W(w))
            l1 = L.conjD1(hh)
            l2: seq_lim(lambda k: X(r(q(k)), w), W(w)) = L.conjD2(hh)
            sub = modes_seq_lim_subseq(l1, inq, u=Fn[nat, real](lambda k: X(r(k), w)), r=q)
            l3: seq_lim(lambda k: X(r(q(k)), w), Z(w)) = by(sub)
            eq: Z(w) == W(w) = L.seq_lim_unique(l3, l2)
        t: implies(seq_lim(lambda k: X(r(k), w), Z(w)) and seq_lim(lambda k: X(r(q(k)), w), W(w)), Z(w) == W(w)) = auto(eq)
    tr: all(implies(seq_lim(lambda k: X(r(k), w), Z(w)) and seq_lim(lambda k: X(r(q(k)), w), W(w)), Z(w) == W(w)) for w in a) = auto(t)
    return L.ae_mono(both, tr)


@theorem(theory='convergence_modes')
def modes_half_split(t: real, c: real, x: real, y: real, d: real, e: real):
    "If a number at least e is at most c times a sum, one term is at least e/(2c)."
    big, bd, cp, dc = given(e <= t, t <= c * (x + y), 0 < c, d * (2 * c) == e)
    show((d <= x) or (d <= y))
    if ~((d <= x) or (d <= y)):
        n: ~((d <= x) or (d <= y))
        n1: ~(d <= x) = by(auto, n)
        n2: ~(d <= y) = by(auto, n)
        s: x + y < 2 * d = by(arith, n1, n2)
        m1: c * (x + y) < c * (2 * d) = by(arith, s, cp)
        f: False = by(arith, big, bd, m1, dc)
    return by(auto, f)


@theorem(theory='convergence_modes')
def modes_scale_bound(k: real, x: real, z: real):
    "The distance of two multiples."
    show(abs(k * x - k * z) <= (abs(k) + 1) * (abs(x - z) + abs(x - z)))
    e: k * x - k * z == k * (x - z) = ring
    m: abs(k * (x - z)) == abs(k) * abs(x - z) = L.real_abs_mul
    p: 0 <= abs(x - z) = L.real_abs_pos
    kp: 0 <= abs(k) = L.real_abs_pos
    k2: 0 <= abs(k) + 2 = linarith(kp)
    q: 0 <= (abs(k) + 2) * abs(x - z) = L.real_le_mul(k2, p)
    d: (abs(k) + 1) * (abs(x - z) + abs(x - z)) == abs(k) * abs(x - z) + (abs(k) + 2) * abs(x - z) = ring
    r: abs(k * (x - z)) <= (abs(k) + 1) * (abs(x - z) + abs(x - z)) = linarith(m, q, d)
    return by(e, r)


@theorem(theory='convergence_modes')
def modes_dom_in_measure(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real", Y: "nat ⇒ 'a ⇒ real", W: "'a ⇒ real", U: "nat ⇒ 'a ⇒ real", V: "'a ⇒ real", c: real):
    "Differences bounded by a multiple of two differences that tend to zero in measure tend to zero in measure."
    h, c1, c2, rd, cp, dom = given(is_measure(D, m), converges_in_measure(D, m, X, Z), converges_in_measure(D, m, Y, W),
        all(random_var(measurable_sets(D), lambda w: U(n, w) - V(w)) for n in nat), 0 < c,
        all(abs(U(n, w) - V(w)) <= c * (abs(X(n, w) - Z(w)) + abs(Y(n, w) - W(w))) for n in nat for w in a))
    show(converges_in_measure(D, m, U, V))
    d1 = L.conjD2(L.converges_in_measure_def(c1))
    d2 = L.conjD2(L.converges_in_measure_def(c2))
    for e in real:
        if 0 < e:
            ep: 0 < e
            c2p: 0 < 2 * c = linarith(cp)
            dp: 0 < e / (2 * c) = L.real_lt_div(c2p, ep)
            nz: ~(2 * c == 0) = by(arith, cp)
            dc: e / (2 * c) * (2 * c) == e = L.real_div_rmul(nz)
            x1 = d1(e / (2 * c))
            y1: any(all(implies(N <= n, {w for w in a if e / (2 * c) <= abs(X(n, w) - Z(w))} in D) for n in nat) for N in nat) and seq_lim(lambda n: m({w for w in a if e / (2 * c) <= abs(X(n, w) - Z(w))}), 0) = by(x1, dp)
            x2 = d2(e / (2 * c))
            y2: any(all(implies(N <= n, {w for w in a if e / (2 * c) <= abs(Y(n, w) - W(w))} in D) for n in nat) for N in nat) and seq_lim(lambda n: m({w for w in a if e / (2 * c) <= abs(Y(n, w) - W(w))}), 0) = by(x2, dp)
            N1, h1 = choose(L.conjD1(y1))
            N2, h2 = choose(L.conjD1(y2))
            l1 = modes_null_bound(L.conjD2(y1))
            l2 = modes_null_bound(L.conjD2(y2))
            for t in real:
                if 0 < t:
                    tp: 0 < t
                    t2: 0 < t / 2 = linarith(tp)
                    z1: any(all(implies(N <= n, m({w for w in a if e / (2 * c) <= abs(X(n, w) - Z(w))}) <= t / 2) for n in nat) for N in nat) = by(l1(t / 2), t2)
                    z2: any(all(implies(N <= n, m({w for w in a if e / (2 * c) <= abs(Y(n, w) - W(w))}) <= t / 2) for n in nat) for N in nat) = by(l2(t / 2), t2)
                    M1, k1 = choose(z1)
                    M2, k2 = choose(z2)
                    for n in nat:
                        if N1 + N2 + M1 + M2 <= n:
                            ge: N1 + N2 + M1 + M2 <= n
                            g1: N1 <= n = by(arith, ge)
                            g2: N2 <= n = by(arith, ge)
                            g3: M1 <= n = by(arith, ge)
                            g4: M2 <= n = by(arith, ge)
                            PD: {w for w in a if e / (2 * c) <= abs(X(n, w) - Z(w))} in D = by(h1(n), g1)
                            QD: {w for w in a if e / (2 * c) <= abs(Y(n, w) - W(w))} in D = by(h2(n), g2)
                            mP: m({w for w in a if e / (2 * c) <= abs(X(n, w) - Z(w))}) <= t / 2 = by(k1(n), g3)
                            mQ: m({w for w in a if e / (2 * c) <= abs(Y(n, w) - W(w))}) <= t / 2 = by(k2(n), g4)
                            for w in a:
                                mp: (w in {w for w in a if e / (2 * c) <= abs(X(n, w) - Z(w))}) == (e / (2 * c) <= abs(X(n, w) - Z(w))) = L.member_collect
                                mq: (w in {w for w in a if e / (2 * c) <= abs(Y(n, w) - W(w))}) == (e / (2 * c) <= abs(Y(n, w) - W(w))) = L.member_collect
                                if e <= abs(U(n, w) - V(w)):
                                    big: e <= abs(U(n, w) - V(w))
                                    bd: abs(U(n, w) - V(w)) <= c * (abs(X(n, w) - Z(w)) + abs(Y(n, w) - W(w))) = by(dom(n, w))
                                    o: (e / (2 * c) <= abs(X(n, w) - Z(w))) or (e / (2 * c) <= abs(Y(n, w) - W(w))) = modes_half_split(big, bd, cp, dc)
                                s: implies(e <= abs(U(n, w) - V(w)), (w in {w for w in a if e / (2 * c) <= abs(X(n, w) - Z(w))}) or (w in {w for w in a if e / (2 * c) <= abs(Y(n, w) - W(w))})) = by(auto, o, mp, mq)
                            sub: all(implies(e <= abs(U(n, w) - V(w)), (w in {w for w in a if e / (2 * c) <= abs(X(n, w) - Z(w))}) or (w in {w for w in a if e / (2 * c) <= abs(Y(n, w) - W(w))})) for w in a) = auto(s)
                            rdn: random_var(measurable_sets(D), lambda w: U(n, w) - V(w)) = rd(n)
                            res: ({w for w in a if e <= abs(U(n, w) - V(w))} in D) and (m({w for w in a if e <= abs(U(n, w) - V(w))}) <= t) = modes_two_cover(h, rdn, PD, QD, sub, mP, mQ)
                        v: implies(N1 + N2 + M1 + M2 <= n, ({w for w in a if e <= abs(U(n, w) - V(w))} in D) and (m({w for w in a if e <= abs(U(n, w) - V(w))}) <= t)) = auto(res)
                    al: all(implies(N1 + N2 + M1 + M2 <= n, ({w for w in a if e <= abs(U(n, w) - V(w))} in D) and (m({w for w in a if e <= abs(U(n, w) - V(w))}) <= t)) for n in nat) = auto(v)
                    ex: any(all(implies(N <= n, ({w for w in a if e <= abs(U(n, w) - V(w))} in D) and (m({w for w in a if e <= abs(U(n, w) - V(w))}) <= t)) for n in nat) for N in nat) = by(al, witness=N1 + N2 + M1 + M2)
                y: implies(0 < t, any(all(implies(N <= n, ({w for w in a if e <= abs(U(n, w) - V(w))} in D) and (m({w for w in a if e <= abs(U(n, w) - V(w))}) <= t)) for n in nat) for N in nat)) = auto(ex)
            ev: all(implies(0 < t, any(all(implies(N <= n, ({w for w in a if e <= abs(U(n, w) - V(w))} in D) and (m({w for w in a if e <= abs(U(n, w) - V(w))}) <= t)) for n in nat) for N in nat)) for t in real) = auto(y)
        z: implies(0 < e, all(implies(0 < t, any(all(implies(N <= n, ({w for w in a if e <= abs(U(n, w) - V(w))} in D) and (m({w for w in a if e <= abs(U(n, w) - V(w))}) <= t)) for n in nat) for N in nat)) for t in real)) = auto(ev)
    full: all(implies(0 < e, all(implies(0 < t, any(all(implies(N <= n, ({w for w in a if e <= abs(U(n, w) - V(w))} in D) and (m({w for w in a if e <= abs(U(n, w) - V(w))}) <= t)) for n in nat) for N in nat)) for t in real)) for e in real) = auto(z)
    return modes_cim_intro(h, rd, full)


@theorem(theory='convergence_modes')
def converges_in_measure_add(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real", Y: "nat ⇒ 'a ⇒ real", W: "'a ⇒ real"):
    "Limits in measure add (Tao, Exercise 1.5.4)."
    h, c1, c2 = given(is_measure(D, m), converges_in_measure(D, m, X, Z), converges_in_measure(D, m, Y, W))
    show(converges_in_measure(D, m, Fn[nat, a, real](lambda n, w: X(n, w) + Y(n, w)), Fn[a, real](lambda w: Z(w) + W(w))))
    sg = L.sigma_algebra_measurable_sets(h)
    r1 = L.conjD1(L.converges_in_measure_def(c1))
    r2 = L.conjD1(L.converges_in_measure_def(c2))

    def U(n: nat, w: a):
        return X(n, w) + Y(n, w)

    def V(w: a):
        return Z(w) + W(w)

    for n in nat:
        a1: random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) = r1(n)
        a2: random_var(measurable_sets(D), lambda w: Y(n, w) - W(w)) = r2(n)
        s: random_var(measurable_sets(D), lambda w: (X(n, w) - Z(w)) + (Y(n, w) - W(w))) = L.rv_add(sg, a1, a2)
        for w in a:
            e: (X(n, w) - Z(w)) + (Y(n, w) - W(w)) == U(n, w) - V(w) = by(arith)
            b: abs(U(n, w) - V(w)) <= 1 * (abs(X(n, w) - Z(w)) + abs(Y(n, w) - W(w))) = by(arith)
        es: all((X(n, w) - Z(w)) + (Y(n, w) - W(w)) == U(n, w) - V(w) for w in a) = auto(e)
        fe: (lambda w: (X(n, w) - Z(w)) + (Y(n, w) - W(w))) == (lambda w: U(n, w) - V(w)) = L.extension(es)
        rv: random_var(measurable_sets(D), lambda w: U(n, w) - V(w)) = by(fe, s)
    rvs: all(random_var(measurable_sets(D), lambda w: U(n, w) - V(w)) for n in nat) = auto(rv)
    dom: all(abs(U(n, w) - V(w)) <= 1 * (abs(X(n, w) - Z(w)) + abs(Y(n, w) - W(w))) for n in nat for w in a) = auto(b)
    one: 0 < real(1) = linarith
    return modes_dom_in_measure(h, c1, c2, rvs, one, dom)


@theorem(theory='convergence_modes')
def converges_in_measure_scale(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real", k: real):
    "A multiple of a limit in measure is the limit of the multiples (Tao, Exercise 1.5.4)."
    h, c1 = given(is_measure(D, m), converges_in_measure(D, m, X, Z))
    show(converges_in_measure(D, m, Fn[nat, a, real](lambda n, w: k * X(n, w)), Fn[a, real](lambda w: k * Z(w))))
    sg = L.sigma_algebra_measurable_sets(h)
    r1 = L.conjD1(L.converges_in_measure_def(c1))

    def U(n: nat, w: a):
        return k * X(n, w)

    def V(w: a):
        return k * Z(w)

    kp: 0 <= abs(k) = L.real_abs_pos
    cp: 0 < abs(k) + 1 = linarith(kp)
    for n in nat:
        a1: random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) = r1(n)
        s: random_var(measurable_sets(D), lambda w: k * (X(n, w) - Z(w))) = L.rv_scale(sg, a1)
        for w in a:
            e: k * (X(n, w) - Z(w)) == U(n, w) - V(w) = ring
            b: abs(U(n, w) - V(w)) <= (abs(k) + 1) * (abs(X(n, w) - Z(w)) + abs(X(n, w) - Z(w))) = modes_scale_bound(k=k, x=X(n, w), z=Z(w))
        es: all(k * (X(n, w) - Z(w)) == U(n, w) - V(w) for w in a) = auto(e)
        fe: (lambda w: k * (X(n, w) - Z(w))) == (lambda w: U(n, w) - V(w)) = L.extension(es)
        rv: random_var(measurable_sets(D), lambda w: U(n, w) - V(w)) = by(fe, s)
    rvs: all(random_var(measurable_sets(D), lambda w: U(n, w) - V(w)) for n in nat) = auto(rv)
    dom: all(abs(U(n, w) - V(w)) <= (abs(k) + 1) * (abs(X(n, w) - Z(w)) + abs(X(n, w) - Z(w))) for n in nat for w in a) = auto(b)
    return modes_dom_in_measure(h, c1, c1, rvs, cp, dom)


@theorem(theory='convergence_modes')
def converges_in_measure_abs(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real"):
    "Absolute values of functions that converge in measure converge in measure (Tao, Exercise 1.5.4)."
    h, c1, rz = given(is_measure(D, m), converges_in_measure(D, m, X, Z), random_var(measurable_sets(D), Z))
    show(converges_in_measure(D, m, Fn[nat, a, real](lambda n, w: abs(X(n, w))), Fn[a, real](lambda w: abs(Z(w)))))
    sg = L.sigma_algebra_measurable_sets(h)
    r1 = L.conjD1(L.converges_in_measure_def(c1))

    def U(n: nat, w: a):
        return abs(X(n, w))

    def V(w: a):
        return abs(Z(w))

    az: random_var(measurable_sets(D), lambda w: abs(Z(w))) = L.rv_abs(sg, rz)
    for n in nat:
        a1: random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) = r1(n)
        s: random_var(measurable_sets(D), lambda w: (X(n, w) - Z(w)) + Z(w)) = L.rv_add(sg, a1, rz)
        for w in a:
            e: (X(n, w) - Z(w)) + Z(w) == X(n, w) = by(arith)
            b: abs(U(n, w) - V(w)) <= 1 * (abs(X(n, w) - Z(w)) + abs(X(n, w) - Z(w))) = by(arith)
        es: all((X(n, w) - Z(w)) + Z(w) == X(n, w) for w in a) = auto(e)
        fe: (lambda w: (X(n, w) - Z(w)) + Z(w)) == X(n) = L.extension(es)
        rx: random_var(measurable_sets(D), X(n)) = by(fe, s)
        ax: random_var(measurable_sets(D), lambda w: abs(X(n, w))) = L.rv_abs(sg, rx)
        rv: random_var(measurable_sets(D), lambda w: U(n, w) - V(w)) = L.rv_sub(sg, ax, az)
    rvs: all(random_var(measurable_sets(D), lambda w: U(n, w) - V(w)) for n in nat) = auto(rv)
    dom: all(abs(U(n, w) - V(w)) <= 1 * (abs(X(n, w) - Z(w)) + abs(X(n, w) - Z(w))) for n in nat for w in a) = auto(b)
    one: 0 < real(1) = linarith
    return modes_dom_in_measure(h, c1, c1, rvs, one, dom)


@theorem(theory='convergence_modes')
def modes_two_bounds(q: real, c: real, r: real, s: real, d: real, e: real):
    "Two bounds of e/(2c) under a factor c give e."
    le, b1, b2, cp, dc = given(q <= c * (r + s), r <= d, s <= d, 0 < c, d * (2 * c) == e)
    show(q <= e)
    m: c * (r + s) <= c * (d + d) = by(arith, b1, b2, cp)
    return by(arith, le, m, dc)


@theorem(theory='convergence_modes')
def modes_dom_l1(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real", Y: "nat ⇒ 'a ⇒ real", W: "'a ⇒ real", U: "nat ⇒ 'a ⇒ real", V: "'a ⇒ real", c: real):
    "Differences bounded by a multiple of two differences that tend to zero in L^1 tend to zero in L^1."
    h, c1, c2, rd, cp, dom = given(is_measure(D, m), converges_in_l1(D, m, X, Z), converges_in_l1(D, m, Y, W),
        all(random_var(measurable_sets(D), lambda w: U(n, w) - V(w)) for n in nat), 0 < c,
        all(abs(U(n, w) - V(w)) <= c * (abs(X(n, w) - Z(w)) + abs(Y(n, w) - W(w))) for n in nat for w in a))
    show(converges_in_l1(D, m, U, V))
    d1 = L.converges_in_l1_def(c1)
    d2 = L.converges_in_l1_def(c2)
    r, hr = choose(L.conjD2(d1))
    s, hs = choose(L.conjD2(d2))
    r1 = L.conjD1(hr)
    s1 = L.conjD1(hs)
    for n in nat:
        a1: has_lebesgue_integral(D, m, lambda w: abs(X(n, w) - Z(w)), r(n)) = by(r1(n))
        a2: has_lebesgue_integral(D, m, lambda w: abs(Y(n, w) - W(w)), s(n)) = by(s1(n))
        sm = L.lebesgue_integral_add(a1, a2)
        big = L.lebesgue_integral_scale(sm, c=c)
        rdn: random_var(measurable_sets(D), lambda w: U(n, w) - V(w)) = rd(n)
        for w in a:
            bd: abs(U(n, w) - V(w)) <= c * (abs(X(n, w) - Z(w)) + abs(Y(n, w) - W(w))) = by(dom(n, w))
            lo: -(c * (abs(X(n, w) - Z(w)) + abs(Y(n, w) - W(w)))) <= U(n, w) - V(w) = by(arith, bd)
            hi: U(n, w) - V(w) <= c * (abs(X(n, w) - Z(w)) + abs(Y(n, w) - W(w))) = by(arith, bd)
        los: all(-(c * (abs(X(n, w) - Z(w)) + abs(Y(n, w) - W(w)))) <= U(n, w) - V(w) for w in a) = auto(lo)
        his: all(U(n, w) - V(w) <= c * (abs(X(n, w) - Z(w)) + abs(Y(n, w) - W(w))) for w in a) = auto(hi)
        iu: any(has_lebesgue_integral(D, m, lambda w: U(n, w) - V(w), t) for t in real) = L.lebesgue_integral_dominated(big, rdn, los, his)
        t0, ht = choose(iu)
        ab = L.lebesgue_integral_abs(ht)
        t1, h1 = choose(ab)
        ex: any(has_lebesgue_integral(D, m, lambda w: abs(U(n, w) - V(w)), t) for t in real) = by(L.conjD1(h1), witness=t1)
    ius: all(any(has_lebesgue_integral(D, m, lambda w: U(n, w) - V(w), t) for t in real) for n in nat) = auto(iu)
    exs: all(any(has_lebesgue_integral(D, m, lambda w: abs(U(n, w) - V(w)), t) for t in real) for n in nat) = auto(ex)
    pick: any(all(has_lebesgue_integral(D, m, lambda w: abs(U(n, w) - V(w)), q(n)) for n in nat) for q in coeffs) = by(L.skolem_thm, exs)
    q, hq = choose(pick)
    l1 = modes_null_bound(L.conjD2(hr))
    l2 = modes_null_bound(L.conjD2(hs))
    for e in real:
        if 0 < e:
            ep: 0 < e
            nz: ~(2 * c == 0) = by(arith, cp)
            c2p: 0 < 2 * c = linarith(cp)
            dp: 0 < e / (2 * c) = L.real_lt_div(c2p, ep)
            dc: e / (2 * c) * (2 * c) == e = L.real_div_rmul(nz)
            z1: any(all(implies(N <= n, r(n) <= e / (2 * c)) for n in nat) for N in nat) = by(l1(e / (2 * c)), dp)
            z2: any(all(implies(N <= n, s(n) <= e / (2 * c)) for n in nat) for N in nat) = by(l2(e / (2 * c)), dp)
            N1, k1 = choose(z1)
            N2, k2 = choose(z2)
            for n in nat:
                if N1 + N2 <= n:
                    ge: N1 + N2 <= n
                    g1: N1 <= n = by(arith, ge)
                    g2: N2 <= n = by(arith, ge)
                    b1: r(n) <= e / (2 * c) = by(k1(n), g1)
                    b2: s(n) <= e / (2 * c) = by(k2(n), g2)
                    a1: has_lebesgue_integral(D, m, lambda w: abs(X(n, w) - Z(w)), r(n)) = by(r1(n))
                    a2: has_lebesgue_integral(D, m, lambda w: abs(Y(n, w) - W(w)), s(n)) = by(s1(n))
                    sm = L.lebesgue_integral_add(a1, a2)
                    big = L.lebesgue_integral_scale(sm, c=c)
                    qn: has_lebesgue_integral(D, m, lambda w: abs(U(n, w) - V(w)), q(n)) = by(hq(n))
                    for w in a:
                        bd: abs(U(n, w) - V(w)) <= c * (abs(X(n, w) - Z(w)) + abs(Y(n, w) - W(w))) = by(dom(n, w))
                    le: q(n) <= c * (r(n) + s(n)) = L.lebesgue_integral_mono(qn, big, bd)
                    fin: q(n) <= e = modes_two_bounds(le, b1, b2, cp, dc)
                    nn: 0 <= q(n) = modes_abs_integral_nonneg(qn)
                    y: abs(q(n) - 0) <= e = by(arith, fin, nn)
                v: implies(N1 + N2 <= n, abs(q(n) - 0) <= e) = auto(y)
            al: all(implies(N1 + N2 <= n, abs(q(n) - 0) <= e) for n in nat) = auto(v)
            near: any(all(implies(N <= n, abs(q(n) - 0) <= e) for n in nat) for N in nat) = by(al, witness=N1 + N2)
    nr: all(implies(0 < e, any(all(implies(N <= n, abs(q(n) - 0) <= e) for n in nat) for N in nat)) for e in real) = auto(near)
    lim: seq_lim(q, 0) = by(modes_lim_of_le, nr)
    ex3: any(all(has_lebesgue_integral(D, m, lambda w: abs(U(n, w) - V(w)), t(n)) for n in nat) and seq_lim(t, 0) for t in coeffs) = by(L.conjI(hq, lim), witness=q)
    return by(L.converges_in_l1_def, L.conjI(ius, ex3))


@theorem(theory='convergence_modes')
def modes_l1_rv(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real"):
    "The differences of a sequence that converges in L^1 are measurable."
    hc = given(converges_in_l1(D, m, X, Z))
    show(all(random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) for n in nat))
    d = L.converges_in_l1_def(hc)
    d1 = L.conjD1(d)
    for n in nat:
        x: any(has_lebesgue_integral(D, m, lambda w: X(n, w) - Z(w), s) for s in real) = by(d1(n))
        s0, h0 = choose(x)
        rv: random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) = L.random_var_measurable_sets(h0)
    return auto(rv)


@theorem(theory='convergence_modes')
def converges_in_l1_add(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real", Y: "nat ⇒ 'a ⇒ real", W: "'a ⇒ real"):
    "Limits in L^1 add (Tao, Exercise 1.5.4)."
    h, c1, c2 = given(is_measure(D, m), converges_in_l1(D, m, X, Z), converges_in_l1(D, m, Y, W))
    show(converges_in_l1(D, m, Fn[nat, a, real](lambda n, w: X(n, w) + Y(n, w)), Fn[a, real](lambda w: Z(w) + W(w))))
    sg = L.sigma_algebra_measurable_sets(h)
    r1 = modes_l1_rv(c1)
    r2 = modes_l1_rv(c2)

    def U(n: nat, w: a):
        return X(n, w) + Y(n, w)

    def V(w: a):
        return Z(w) + W(w)

    for n in nat:
        a1: random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) = r1(n)
        a2: random_var(measurable_sets(D), lambda w: Y(n, w) - W(w)) = r2(n)
        s: random_var(measurable_sets(D), lambda w: (X(n, w) - Z(w)) + (Y(n, w) - W(w))) = L.rv_add(sg, a1, a2)
        for w in a:
            e: (X(n, w) - Z(w)) + (Y(n, w) - W(w)) == U(n, w) - V(w) = by(arith)
            b: abs(U(n, w) - V(w)) <= 1 * (abs(X(n, w) - Z(w)) + abs(Y(n, w) - W(w))) = by(arith)
        es: all((X(n, w) - Z(w)) + (Y(n, w) - W(w)) == U(n, w) - V(w) for w in a) = auto(e)
        fe: (lambda w: (X(n, w) - Z(w)) + (Y(n, w) - W(w))) == (lambda w: U(n, w) - V(w)) = L.extension(es)
        rv: random_var(measurable_sets(D), lambda w: U(n, w) - V(w)) = by(fe, s)
    rvs: all(random_var(measurable_sets(D), lambda w: U(n, w) - V(w)) for n in nat) = auto(rv)
    dom: all(abs(U(n, w) - V(w)) <= 1 * (abs(X(n, w) - Z(w)) + abs(Y(n, w) - W(w))) for n in nat for w in a) = auto(b)
    one: 0 < real(1) = linarith
    return modes_dom_l1(h, c1, c2, rvs, one, dom)


@theorem(theory='convergence_modes')
def converges_in_l1_scale(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real", k: real):
    "A multiple of a limit in L^1 is the limit of the multiples (Tao, Exercise 1.5.4)."
    h, c1 = given(is_measure(D, m), converges_in_l1(D, m, X, Z))
    show(converges_in_l1(D, m, Fn[nat, a, real](lambda n, w: k * X(n, w)), Fn[a, real](lambda w: k * Z(w))))
    sg = L.sigma_algebra_measurable_sets(h)
    r1 = modes_l1_rv(c1)

    def U(n: nat, w: a):
        return k * X(n, w)

    def V(w: a):
        return k * Z(w)

    kp: 0 <= abs(k) = L.real_abs_pos
    cp: 0 < abs(k) + 1 = linarith(kp)
    for n in nat:
        a1: random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) = r1(n)
        s: random_var(measurable_sets(D), lambda w: k * (X(n, w) - Z(w))) = L.rv_scale(sg, a1)
        for w in a:
            e: k * (X(n, w) - Z(w)) == U(n, w) - V(w) = ring
            b: abs(U(n, w) - V(w)) <= (abs(k) + 1) * (abs(X(n, w) - Z(w)) + abs(X(n, w) - Z(w))) = modes_scale_bound(k=k, x=X(n, w), z=Z(w))
        es: all(k * (X(n, w) - Z(w)) == U(n, w) - V(w) for w in a) = auto(e)
        fe: (lambda w: k * (X(n, w) - Z(w))) == (lambda w: U(n, w) - V(w)) = L.extension(es)
        rv: random_var(measurable_sets(D), lambda w: U(n, w) - V(w)) = by(fe, s)
    rvs: all(random_var(measurable_sets(D), lambda w: U(n, w) - V(w)) for n in nat) = auto(rv)
    dom: all(abs(U(n, w) - V(w)) <= (abs(k) + 1) * (abs(X(n, w) - Z(w)) + abs(X(n, w) - Z(w))) for n in nat for w in a) = auto(b)
    return modes_dom_l1(h, c1, c1, rvs, cp, dom)


@theorem(theory='convergence_modes')
def converges_in_l1_abs(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", Z: "'a ⇒ real"):
    "Absolute values of functions that converge in L^1 converge in L^1 (Tao, Exercise 1.5.4)."
    h, c1, rz = given(is_measure(D, m), converges_in_l1(D, m, X, Z), random_var(measurable_sets(D), Z))
    show(converges_in_l1(D, m, Fn[nat, a, real](lambda n, w: abs(X(n, w))), Fn[a, real](lambda w: abs(Z(w)))))
    sg = L.sigma_algebra_measurable_sets(h)
    r1 = modes_l1_rv(c1)

    def U(n: nat, w: a):
        return abs(X(n, w))

    def V(w: a):
        return abs(Z(w))

    az: random_var(measurable_sets(D), lambda w: abs(Z(w))) = L.rv_abs(sg, rz)
    for n in nat:
        a1: random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) = r1(n)
        s: random_var(measurable_sets(D), lambda w: (X(n, w) - Z(w)) + Z(w)) = L.rv_add(sg, a1, rz)
        for w in a:
            e: (X(n, w) - Z(w)) + Z(w) == X(n, w) = by(arith)
            b: abs(U(n, w) - V(w)) <= 1 * (abs(X(n, w) - Z(w)) + abs(X(n, w) - Z(w))) = by(arith)
        es: all((X(n, w) - Z(w)) + Z(w) == X(n, w) for w in a) = auto(e)
        fe: (lambda w: (X(n, w) - Z(w)) + Z(w)) == X(n) = L.extension(es)
        rx: random_var(measurable_sets(D), X(n)) = by(fe, s)
        ax: random_var(measurable_sets(D), lambda w: abs(X(n, w))) = L.rv_abs(sg, rx)
        rv: random_var(measurable_sets(D), lambda w: U(n, w) - V(w)) = L.rv_sub(sg, ax, az)
    rvs: all(random_var(measurable_sets(D), lambda w: U(n, w) - V(w)) for n in nat) = auto(rv)
    dom: all(abs(U(n, w) - V(w)) <= 1 * (abs(X(n, w) - Z(w)) + abs(X(n, w) - Z(w))) for n in nat for w in a) = auto(b)
    one: 0 < real(1) = linarith
    return modes_dom_l1(h, c1, c1, rvs, one, dom)


@theorem(theory='convergence_modes')
def modes_indicator_abs(x: real, y: real, P: bool):
    "A nonnegative multiple of an indicator is its own size."
    c0, eq = given(0 <= x, y == (x if P else 0))
    show(abs(y - 0) == y)
    if P:
        p: P
        v: (x if P else 0) == x = L.if_P1(p)
        r: abs(y - 0) == y = by(arith, v, eq, c0)
    else:
        n: ~P
        v: (x if P else 0) == 0 = L.if_not_P1(n)
        r: abs(y - 0) == y = by(arith, v, eq)
    return r


@theorem(theory='convergence_modes')
def modes_inverse_le(a: real, b: real, x: real, y: real, d: real):
    "If 1/d <= n then 1/n <= d."
    big, dc, nc, dp, wp = given(a <= b, a * d == 1, y * b == 1, 0 < d, 0 < y)
    show(y <= d)
    m1: a * d <= b * d = by(arith, big, dp)
    m2: 1 <= b * d = by(arith, m1, dc)
    m3: y * 1 <= y * (b * d) = by(arith, m2, wp)
    m4: y * (b * d) == (y * b) * d = ring
    m5: (y * b) * d == 1 * d = by(nc)
    return linarith(m3, m4, m5)


@theorem(theory='convergence_modes')
def modes_line_interval(a: real, b: real):
    "An open interval has finite measure, its length."
    le = given(a <= b)
    show((real_open_interval(a, b) in real_measurable_sets) and (real_measure(real_open_interval(a, b)) == b - a))
    rm: real_measurable(real_open_interval(a, b)) = L.real_measurable_real_interval2
    eq = L.measure_real_in(real_open_interval(a, b))
    mem: real_open_interval(a, b) in real_measurable_sets = by(auto, eq, rm)
    v0: real_measure(real_open_interval(a, b)) == max(b - a, 0) = L.real_measure_real_interval2
    v: real_measure(real_open_interval(a, b)) == b - a = by(arith, v0, le)
    return L.conjI(mem, v)


@theorem(theory='convergence_modes')
def modes_moving_bump():
    "On the line the indicators of (n, n+1) tend to 0 everywhere and not in measure (Tao, Example 1.5.2)."
    show(all(seq_lim(lambda n: real(1) if w in real_open_interval(real(n), real(n) + 1) else real(0), real(0)) for w in real) and ~converges_in_measure(real_measurable_sets, real_measure, Fn[nat, real, real](lambda n, w: real(1) if w in real_open_interval(real(n), real(n) + 1) else real(0)), Fn[real, real](lambda w: real(0))))
    h: is_measure(real_measurable_sets, real_measure) = L.is_measure_real_measure

    def B(n: nat):
        return real_open_interval(real(n), real(n) + 1)

    def X(n: nat, w: real):
        return real(1) if w in real_open_interval(real(n), real(n) + 1) else real(0)

    for w in real:
        ar = L.real_arch_simple(x=w)
        N, hN = choose(ar)
        for e in real:
            if 0 < e:
                ep: 0 < e
                for n in nat:
                    if N <= n:
                        ge: N <= n
                        le: real(N) <= real(n) = L.real_of_nat_le(ge)
                        mi: (w in real_open_interval(real(n), real(n) + 1)) == (real(n) < w and w < real(n) + 1) = L.in_real_open_interval
                        if w in real_open_interval(real(n), real(n) + 1):
                            yw: w in real_open_interval(real(n), real(n) + 1)
                            p2: real(n) < w and w < real(n) + 1 = by(mi, yw)
                            lt: real(n) < w = L.conjD1(p2)
                            f: False = by(arith, lt, hN, le)
                        nw: ~(w in real_open_interval(real(n), real(n) + 1)) = auto(f)
                        v0: X(n, w) == 0 = L.if_not_P1(nw)
                        v: abs(X(n, w) - 0) < e = by(arith, v0, ep)
                    q: implies(N <= n, abs(X(n, w) - 0) < e) = auto(v)
                al: all(implies(N <= n, abs(X(n, w) - 0) < e) for n in nat) = auto(q)
                ex: any(all(implies(N <= n, abs(X(n, w) - 0) < e) for n in nat) for N in nat) = by(al, witness=N)
        g: all(implies(0 < e, any(all(implies(N <= n, abs(X(n, w) - 0) < e) for n in nat) for N in nat)) for e in real) = auto(ex)
        sl: seq_lim(lambda n: X(n, w), real(0)) = by(L.seq_lim_def, g)
    pt: all(seq_lim(lambda n: X(n, w), real(0)) for w in real) = auto(sl)
    if converges_in_measure(real_measurable_sets, real_measure, Fn[nat, real, real](lambda n, w: X(n, w)), Fn[real, real](lambda w: real(0))):
        hc: converges_in_measure(real_measurable_sets, real_measure, Fn[nat, real, real](lambda n, w: X(n, w)), Fn[real, real](lambda w: real(0)))
        d = L.converges_in_measure_def(hc)
        rest = L.conjD2(d)
        half: 0 < real(1) / 2 = linarith
        x = rest(real(1) / 2)
        y: any(all(implies(N <= n, {w for w in real if real(1) / 2 <= abs(X(n, w) - real(0))} in real_measurable_sets) for n in nat) for N in nat) and seq_lim(lambda n: real_measure({w for w in real if real(1) / 2 <= abs(X(n, w) - real(0))}), 0) = by(x, half)
        N1, h1 = choose(L.conjD1(y))
        near = modes_null_bound(L.conjD2(y))
        x2: any(all(implies(N <= n, real_measure({w for w in real if real(1) / 2 <= abs(X(n, w) - real(0))}) <= real(1) / 2) for n in nat) for N in nat) = by(near(real(1) / 2), half)
        N2, h2 = choose(x2)
        n = N1 + N2
        g1: N1 <= n = by(arith)
        g2: N2 <= n = by(arith)
        SD: {w for w in real if real(1) / 2 <= abs(X(n, w) - real(0))} in real_measurable_sets = by(h1(n), g1)
        sm: real_measure({w for w in real if real(1) / 2 <= abs(X(n, w) - real(0))}) <= real(1) / 2 = by(h2(n), g2)
        le1: real(n) <= real(n) + 1 = by(arith)
        li = modes_line_interval(le1)
        BD: real_open_interval(real(n), real(n) + 1) in real_measurable_sets = L.conjD1(li)
        Bm: real_measure(real_open_interval(real(n), real(n) + 1)) == (real(n) + 1) - real(n) = L.conjD2(li)
        for w in real:
            mc: (w in {w for w in real if real(1) / 2 <= abs(X(n, w) - real(0))}) == (real(1) / 2 <= abs(X(n, w) - real(0))) = L.member_collect
            if w in real_open_interval(real(n), real(n) + 1):
                yw: w in real_open_interval(real(n), real(n) + 1)
                v1: X(n, w) == 1 = L.if_P1(yw)
                big: real(1) / 2 <= abs(X(n, w) - real(0)) = by(arith, v1)
                inS: w in {w for w in real if real(1) / 2 <= abs(X(n, w) - real(0))} = by(mc, big)
            sb: implies(w in real_open_interval(real(n), real(n) + 1), w in {w for w in real if real(1) / 2 <= abs(X(n, w) - real(0))}) = auto(inS)
        sub: all(implies(w in real_open_interval(real(n), real(n) + 1), w in {w for w in real if real(1) / 2 <= abs(X(n, w) - real(0))}) for w in real) = auto(sb)
        mm: real_measure(real_open_interval(real(n), real(n) + 1)) <= real_measure({w for w in real if real(1) / 2 <= abs(X(n, w) - real(0))}) = L.measure_mono(h, BD, SD, sub)
        f2: False = by(arith, mm, sm, Bm)
    nc: ~converges_in_measure(real_measurable_sets, real_measure, Fn[nat, real, real](lambda n, w: X(n, w)), Fn[real, real](lambda w: real(0))) = auto(f2)
    return L.conjI(pt, nc)


@theorem(theory='convergence_modes')
def modes_spike():
    "On the line n+1 times the indicator of (0, 1/(n+1)) tends to 0 in measure and not in L^1 (Tao, Example 1.5.4)."
    show(converges_in_measure(real_measurable_sets, real_measure, Fn[nat, real, real](lambda n, w: real(n) + 1 if w in real_open_interval(real(0), real(1) / (real(n) + 1)) else real(0)), Fn[real, real](lambda w: real(0))) and ~converges_in_l1(real_measurable_sets, real_measure, Fn[nat, real, real](lambda n, w: real(n) + 1 if w in real_open_interval(real(0), real(1) / (real(n) + 1)) else real(0)), Fn[real, real](lambda w: real(0))))
    h: is_measure(real_measurable_sets, real_measure) = L.is_measure_real_measure
    sg = L.sigma_algebra_measurable_sets(h)

    def Y(n: nat, w: real):
        return real(n) + 1 if w in real_open_interval(real(0), real(1) / (real(n) + 1)) else real(0)

    for n in nat:
        sp: real(0) < real(n) + 1 = modes_one_pos(n)
        one: real(0) < real(1) = linarith
        wp: real(0) < real(1) / (real(n) + 1) = L.real_lt_div(one, sp)
        wle: real(0) <= real(1) / (real(n) + 1) = linarith(wp)
        li = modes_line_interval(wle)
        AD: real_open_interval(real(0), real(1) / (real(n) + 1)) in real_measurable_sets = L.conjD1(li)
        Am: real_measure(real_open_interval(real(0), real(1) / (real(n) + 1))) == real(1) / (real(n) + 1) - 0 = L.conjD2(li)
        cn: 0 <= real(n) + 1 = linarith(sp)
        ind = L.lebesgue_integral_indicator(h, AD, cn)
        nz: ~(real(n) + 1 == 0) = by(arith, sp)
        cancel: real(1) / (real(n) + 1) * (real(n) + 1) == 1 = L.real_div_rmul(nz)
        Am2: real_measure(real_open_interval(real(0), real(1) / (real(n) + 1))) == real(1) / (real(n) + 1) = by(arith, Am)
        v1: (real(n) + 1) * real_measure(real_open_interval(real(0), real(1) / (real(n) + 1))) == (real(n) + 1) * (real(1) / (real(n) + 1)) = by(Am2)
        v2: (real(n) + 1) * (real(1) / (real(n) + 1)) == real(1) / (real(n) + 1) * (real(n) + 1) = ring
        val: (real(n) + 1) * real_measure(real_open_interval(real(0), real(1) / (real(n) + 1))) == 1 = linarith(v1, v2, cancel)
        for w in real:
            e0: Y(n, w) == Y(n, w) = L.eq_refl
        iy: has_lebesgue_integral(real_measurable_sets, real_measure, Y(n), real(1)) = L.lint_same(ind, e0, val)
        for w in real:
            yy: Y(n, w) == Y(n, w) = L.eq_refl
            ay: abs(Y(n, w) - 0) == Y(n, w) = modes_indicator_abs(cn, yy, x=real(n) + 1, y=Y(n, w), P=w in real_open_interval(real(0), real(1) / (real(n) + 1)))
            e1: Y(n, w) == abs(Y(n, w) - real(0)) = by(arith, ay)
            e2: Y(n, w) == Y(n, w) - real(0) = by(arith)
        one1: real(1) == real(1) = L.eq_refl
        ia: has_lebesgue_integral(real_measurable_sets, real_measure, lambda w: abs(Y(n, w) - real(0)), real(1)) = L.lint_same(iy, e1, one1)
        id0: has_lebesgue_integral(real_measurable_sets, real_measure, lambda w: Y(n, w) - real(0), real(1)) = L.lint_same(iy, e2, one1)
        rd: random_var(measurable_sets(real_measurable_sets), lambda w: Y(n, w) - real(0)) = L.random_var_measurable_sets(id0)
    rds: all(random_var(measurable_sets(real_measurable_sets), lambda w: Y(n, w) - real(0)) for n in nat) = auto(rd)
    ias: all(has_lebesgue_integral(real_measurable_sets, real_measure, lambda w: abs(Y(n, w) - real(0)), 1) for n in nat) = auto(ia)
    for e in real:
        if 0 < e:
            ep: 0 < e
            for d in real:
                if 0 < d:
                    dp: 0 < d
                    ar = L.real_arch_simple(x=real(1) / d)
                    N, hN = choose(ar)
                    for n in nat:
                        if N <= n:
                            ge: N <= n
                            le: real(N) <= real(n) = L.real_of_nat_le(ge)
                            sp: real(0) < real(n) + 1 = modes_one_pos(n)
                            one: real(0) < real(1) = linarith
                            wp: real(0) < real(1) / (real(n) + 1) = L.real_lt_div(one, sp)
                            wle: real(0) <= real(1) / (real(n) + 1) = linarith(wp)
                            li = modes_line_interval(wle)
                            AD: real_open_interval(real(0), real(1) / (real(n) + 1)) in real_measurable_sets = L.conjD1(li)
                            Am: real_measure(real_open_interval(real(0), real(1) / (real(n) + 1))) == real(1) / (real(n) + 1) - 0 = L.conjD2(li)
                            nz: ~(d == 0) = by(arith, dp)
                            dc: real(1) / d * d == 1 = L.real_div_rmul(nz)
                            nz2: ~(real(n) + 1 == 0) = by(arith, sp)
                            nc: real(1) / (real(n) + 1) * (real(n) + 1) == 1 = L.real_div_rmul(nz2)
                            big: real(1) / d <= real(n) + 1 = by(arith, hN, le)
                            small: real(1) / (real(n) + 1) <= d = modes_inverse_le(big, dc, nc, dp, wp)
                            for w in real:
                                mc: (w in {w for w in real if e <= abs(Y(n, w) - real(0))}) == (e <= abs(Y(n, w) - real(0))) = L.member_collect
                                if e <= abs(Y(n, w) - real(0)):
                                    bg: e <= abs(Y(n, w) - real(0))
                                    if ~(w in real_open_interval(real(0), real(1) / (real(n) + 1))):
                                        nw: ~(w in real_open_interval(real(0), real(1) / (real(n) + 1)))
                                        v0: Y(n, w) == 0 = L.if_not_P1(nw)
                                        f: False = by(arith, v0, bg, ep)
                                    inA: w in real_open_interval(real(0), real(1) / (real(n) + 1)) = auto(f)
                                lv: implies(e <= abs(Y(n, w) - real(0)), w in real_open_interval(real(0), real(1) / (real(n) + 1))) = auto(inA)
                                sb: implies(w in {w for w in real if e <= abs(Y(n, w) - real(0))}, w in real_open_interval(real(0), real(1) / (real(n) + 1))) = by(auto, mc, lv)
                            lvs: all(implies(e <= abs(Y(n, w) - real(0)), w in real_open_interval(real(0), real(1) / (real(n) + 1))) for w in real) = auto(lv)
                            sbs: all(implies(w in {w for w in real if e <= abs(Y(n, w) - real(0))}, w in real_open_interval(real(0), real(1) / (real(n) + 1))) for w in real) = auto(sb)
                            rdn: random_var(measurable_sets(real_measurable_sets), lambda w: Y(n, w) - real(0)) = rds(n)
                            SD: {w for w in real if e <= abs(Y(n, w) - real(0))} in real_measurable_sets = modes_level_in(h, rdn, AD, lvs)
                            mm: real_measure({w for w in real if e <= abs(Y(n, w) - real(0))}) <= real_measure(real_open_interval(real(0), real(1) / (real(n) + 1))) = L.measure_mono(h, SD, AD, sbs)
                            fin: real_measure({w for w in real if e <= abs(Y(n, w) - real(0))}) <= d = by(arith, mm, Am, small)
                            res: ({w for w in real if e <= abs(Y(n, w) - real(0))} in real_measurable_sets) and (real_measure({w for w in real if e <= abs(Y(n, w) - real(0))}) <= d) = L.conjI(SD, fin)
                        v: implies(N <= n, ({w for w in real if e <= abs(Y(n, w) - real(0))} in real_measurable_sets) and (real_measure({w for w in real if e <= abs(Y(n, w) - real(0))}) <= d)) = auto(res)
                    al: all(implies(N <= n, ({w for w in real if e <= abs(Y(n, w) - real(0))} in real_measurable_sets) and (real_measure({w for w in real if e <= abs(Y(n, w) - real(0))}) <= d)) for n in nat) = auto(v)
                    ex: any(all(implies(N <= n, ({w for w in real if e <= abs(Y(n, w) - real(0))} in real_measurable_sets) and (real_measure({w for w in real if e <= abs(Y(n, w) - real(0))}) <= d)) for n in nat) for N in nat) = by(al, witness=N)
                y1: implies(0 < d, any(all(implies(N <= n, ({w for w in real if e <= abs(Y(n, w) - real(0))} in real_measurable_sets) and (real_measure({w for w in real if e <= abs(Y(n, w) - real(0))}) <= d)) for n in nat) for N in nat)) = auto(ex)
            ev: all(implies(0 < d, any(all(implies(N <= n, ({w for w in real if e <= abs(Y(n, w) - real(0))} in real_measurable_sets) and (real_measure({w for w in real if e <= abs(Y(n, w) - real(0))}) <= d)) for n in nat) for N in nat)) for d in real) = auto(y1)
        z: implies(0 < e, all(implies(0 < d, any(all(implies(N <= n, ({w for w in real if e <= abs(Y(n, w) - real(0))} in real_measurable_sets) and (real_measure({w for w in real if e <= abs(Y(n, w) - real(0))}) <= d)) for n in nat) for N in nat)) for d in real)) = auto(ev)
    full: all(implies(0 < e, all(implies(0 < d, any(all(implies(N <= n, ({w for w in real if e <= abs(Y(n, w) - real(0))} in real_measurable_sets) and (real_measure({w for w in real if e <= abs(Y(n, w) - real(0))}) <= d)) for n in nat) for N in nat)) for d in real)) for e in real) = auto(z)
    cim: converges_in_measure(real_measurable_sets, real_measure, Fn[nat, real, real](lambda n, w: Y(n, w)), Fn[real, real](lambda w: real(0))) = modes_cim_intro(h, rds, full)
    if converges_in_l1(real_measurable_sets, real_measure, Fn[nat, real, real](lambda n, w: Y(n, w)), Fn[real, real](lambda w: real(0))):
        hl: converges_in_l1(real_measurable_sets, real_measure, Fn[nat, real, real](lambda n, w: Y(n, w)), Fn[real, real](lambda w: real(0)))
        d1 = L.converges_in_l1_def(hl)
        r, hr = choose(L.conjD2(d1))
        r1 = L.conjD1(hr)
        near = modes_null_bound(L.conjD2(hr))
        half: 0 < real(1) / 2 = linarith
        x2: any(all(implies(N <= n, r(n) <= real(1) / 2) for n in nat) for N in nat) = by(near(real(1) / 2), half)
        N, hN = choose(x2)
        g: N <= N = by(arith)
        sm: r(N) <= real(1) / 2 = by(hN(N), g)
        a1: has_lebesgue_integral(real_measurable_sets, real_measure, lambda w: abs(Y(N, w) - real(0)), r(N)) = by(r1(N))
        a2: has_lebesgue_integral(real_measurable_sets, real_measure, lambda w: abs(Y(N, w) - real(0)), 1) = by(ias(N))
        eq: r(N) == 1 = L.lebesgue_integral_unique(a1, a2)
        f3: False = by(arith, eq, sm)
    nl: ~converges_in_l1(real_measurable_sets, real_measure, Fn[nat, real, real](lambda n, w: Y(n, w)), Fn[real, real](lambda w: real(0))) = auto(f3)
    return L.conjI(cim, nl)


@theorem(theory='convergence_modes')
def modes_simple_integral(D: Set[Set[a]], m: "'a set ⇒ real", Y: "'a ⇒ real", s: real):
    "A simple function over sets of finite measure is integrable."
    h, sv = given(is_measure(D, m), simple_var(D, m, Y, s))
    show(has_lebesgue_integral(D, m, Y, s))
    x0 = L.simple_var_def(sv)
    n, x1 = choose(x0)
    c, x2 = choose(x1)
    A, x3 = choose(x2)
    c0 = L.conjD1(x3)
    AD = L.conjD1(L.conjD2(x3))
    val = L.conjD1(L.conjD2(L.conjD2(x3)))
    sq = L.conjD2(L.conjD2(L.conjD2(x3)))

    def T(i: nat, w: a):
        return c(i) if w in A(i) else 0

    def q(i: nat):
        return c(i) * m(A(i))

    for i in nat:
        ci: 0 <= c(i) = by(c0(i))
        Ai: A(i) in D = by(AD(i))
        ti: has_lebesgue_integral(D, m, T(i), q(i)) = L.lebesgue_integral_indicator(h, Ai, ci)
    ts: all(has_lebesgue_integral(D, m, T(i), q(i)) for i in nat) = auto(ti)
    big: has_lebesgue_integral(D, m, lambda w: psum(lambda i: T(i, w), n), psum(q, n)) = L.ae_psum_integral(h, ts)
    for w in a:
        e1: psum(lambda i: T(i, w), n) == Y(w) = by(val(w))
    es: all(psum(lambda i: T(i, w), n) == Y(w) for w in a) = auto(e1)
    fe: (lambda w: psum(lambda i: T(i, w), n)) == Y = L.extension(es)
    b2: has_lebesgue_integral(D, m, Y, psum(q, n)) = by(fe, big)
    e2: psum(q, n) == s = by(sq)
    return by(e2, b2)


@theorem(theory='convergence_modes')
def modes_simple_below(D: Set[Set[a]], m: "'a set ⇒ real", U: "'a ⇒ real", p: real, e: real):
    "A nonnegative integral is approached from below by simple functions."
    ex, ep = given(expect_pos(D, m, U, p), 0 < e)
    show(any(any(simple_var(D, m, Y, s) and (all(Y(w) <= U(w) for w in a) and (p - e < s)) for s in real) for Y in funs))
    if ~any(any(simple_var(D, m, Y, s) and (all(Y(w) <= U(w) for w in a) and (p - e < s)) for s in real) for Y in funs):
        none: ~any(any(simple_var(D, m, Y, s) and (all(Y(w) <= U(w) for w in a) and (p - e < s)) for s in real) for Y in funs)
        for Y in funs:
            for s in real:
                if simple_var(D, m, Y, s) and all(Y(w) <= U(w) for w in a):
                    hh: simple_var(D, m, Y, s) and all(Y(w) <= U(w) for w in a)
                    if ~(s <= p - e):
                        ns: ~(s <= p - e)
                        gt: p - e < s = by(arith, ns)
                        ex1: any(simple_var(D, m, Y, t) and (all(Y(w) <= U(w) for w in a) and (p - e < t)) for t in real) = by(L.conjI(L.conjD1(hh), L.conjI(L.conjD2(hh), gt)), witness=s)
                        ex2: any(any(simple_var(D, m, Z, t) and (all(Z(w) <= U(w) for w in a) and (p - e < t)) for t in real) for Z in funs) = by(ex1, witness=Y)
                        f: False = by(auto, ex2, none)
                    le: s <= p - e = auto(f)
                q: implies(simple_var(D, m, Y, s) and all(Y(w) <= U(w) for w in a), s <= p - e) = auto(le)
        al: all(all(implies(simple_var(D, m, Y, s) and all(Y(w) <= U(w) for w in a), s <= p - e) for s in real) for Y in funs) = auto(q)
        pl: p <= p - e = L.expect_pos_least(ex, al)
        f2: False = by(arith, pl, ep)
    return auto(f2)


@theorem(theory='convergence_modes')
def l1_simple_dense(D: Set[Set[a]], m: "'a set ⇒ real", X: "'a ⇒ real", r: real, e: real):
    "Differences of simple functions over sets of finite measure are dense in L^1 (for the line this is part of Tao, Theorem 1.3.20)."
    hx, ep = given(has_lebesgue_integral(D, m, X, r), 0 < e)
    show(any(any(any(any(simple_var(D, m, Y, s) for s in real) and (any(simple_var(D, m, Z, t) for t in real) and (has_lebesgue_integral(D, m, lambda w: abs(X(w) - (Y(w) - Z(w))), d) and (d <= e))) for d in real) for Z in funs) for Y in funs))
    h: is_measure(D, m) = L.lint_measure(hx)
    x0 = L.lint_parts(hx)
    U, u1 = choose(x0)
    V, u2 = choose(u1)
    p, u3 = choose(u2)
    q, u4 = choose(u3)
    nn = L.conjD1(u4)
    t1 = L.conjD2(u4)
    lv = L.conjD1(t1)
    t2 = L.conjD2(t1)
    eps = L.conjD1(t2)
    t3 = L.conjD2(t2)
    last = L.conjD2(t3)
    U0 = L.conjD1(nn)
    V0 = L.conjD2(nn)
    lU = L.conjD1(lv)
    lV = L.conjD2(lv)
    eU = L.conjD1(eps)
    eV = L.conjD2(eps)
    iU: has_lebesgue_integral(D, m, U, p) = L.lint_pos(h, U0, lU, eU)
    iV: has_lebesgue_integral(D, m, V, q) = L.lint_pos(h, V0, lV, eV)
    e2: 0 < e / 2 = linarith(ep)
    a1 = modes_simple_below(eU, e2)
    Y, hY = choose(a1)
    s1, hs1 = choose(hY)
    a2 = modes_simple_below(eV, e2)
    Z, hZ = choose(a2)
    s2, hs2 = choose(hZ)
    sY: simple_var(D, m, Y, s1) = L.conjD1(hs1)
    sZ: simple_var(D, m, Z, s2) = L.conjD1(hs2)
    yU = L.conjD1(L.conjD2(hs1))
    zV = L.conjD1(L.conjD2(hs2))
    g1: p - e / 2 < s1 = L.conjD2(L.conjD2(hs1))
    g2: q - e / 2 < s2 = L.conjD2(L.conjD2(hs2))
    iY = modes_simple_integral(h, sY)
    iZ = modes_simple_integral(h, sZ)
    d1 = L.lebesgue_integral_sub(iU, iY)
    d2 = L.lebesgue_integral_sub(iV, iZ)
    G = L.lebesgue_integral_add(d1, d2)
    d3 = L.lebesgue_integral_sub(iY, iZ)
    df = L.lebesgue_integral_sub(hx, d3)
    ab = L.lebesgue_integral_abs(df)
    d, hd = choose(ab)
    hdi: has_lebesgue_integral(D, m, lambda w: abs(X(w) - (Y(w) - Z(w))), d) = L.conjD1(hd)
    for w in a:
        yu: Y(w) <= U(w) = by(yU(w))
        zv: Z(w) <= V(w) = by(zV(w))
        lw = last(w)
        xv: X(w) == U(w) - V(w) = L.conjD1(lw)
        pw: abs(X(w) - (Y(w) - Z(w))) <= (U(w) - Y(w)) + (V(w) - Z(w)) = by(arith, xv, yu, zv)
    le: d <= (p - s1) + (q - s2) = L.lebesgue_integral_mono(hdi, G, pw)
    fin: d <= e = linarith(le, g1, g2)
    c1: any(simple_var(D, m, Y, s) for s in real) = by(sY, witness=s1)
    c2: any(simple_var(D, m, Z, t) for t in real) = by(sZ, witness=s2)
    all4: any(simple_var(D, m, Y, s) for s in real) and (any(simple_var(D, m, Z, t) for t in real) and (has_lebesgue_integral(D, m, lambda w: abs(X(w) - (Y(w) - Z(w))), d) and (d <= e))) = L.conjI(c1, L.conjI(c2, L.conjI(hdi, fin)))
    k1: any(any(simple_var(D, m, Y, s) for s in real) and (any(simple_var(D, m, Z, t) for t in real) and (has_lebesgue_integral(D, m, lambda w: abs(X(w) - (Y(w) - Z(w))), d0) and (d0 <= e))) for d0 in real) = by(all4, witness=d)
    k2: any(any(any(simple_var(D, m, Y, s) for s in real) and (any(simple_var(D, m, Z0, t) for t in real) and (has_lebesgue_integral(D, m, lambda w: abs(X(w) - (Y(w) - Z0(w))), d0) and (d0 <= e))) for d0 in real) for Z0 in funs) = by(k1, witness=Z)
    return by(k2, witness=Y)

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
    ('modes_abs_psum', {'name': 'is_semi_banach_l1_space', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real"}, 'prop': 'is_measure D m ⟶ is_semi_banach (l1_space D m)'}),
    ('is_semi_banach_l1_space', {'name': 'modes_l1_ae_subsequence', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ converges_in_l1 D m X Z ', '   ⟶ (∃r. (∀k. r k < r (Suc k)) ∧ ', '         converges_almost_uniformly D m (λk. X (r k)) Z ∧ ', '         almost_everywhere D m (λw. seq_lim (λk. X (r k) w) (Z w)))']}),
    ('modes_l1_ae_subsequence', {'name': 'modes_tail_integral', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'Y': "'a ⇒ real", 'r': 'real', 'c': 'real'}, 'prop': ['has_lebesgue_integral D m (λw. abs (Y w)) r ', '⟶ (∃s. has_lebesgue_integral D m (λw. if c ≤ abs (Y w) then abs (Y w) else 0) s) ∧ ', '   (∃s. has_lebesgue_integral D m (λw. if abs (Y w) ≤ c then abs (Y w) else 0) s)']}),
    ('modes_tail_integral', {'name': 'modes_min_integral', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'Y': "'a ⇒ real", 'r': 'real', 'c': 'real'}, 'prop': ['has_lebesgue_integral D m (λw. abs (Y w)) r ', '⟶ 0 ≤ c ⟶ (∃s. has_lebesgue_integral D m (λw. min (abs (Y w)) c) s)']}),
    ('modes_min_integral', {'name': 'modes_one_tail', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'G': "'a ⇒ real", 'r': 'real', 'e': 'real'}, 'prop': ['has_lebesgue_integral D m (λw. abs (G w)) r ', '⟶ 0 < e ', '   ⟶ (∃c. 0 < c ∧ ', '         (∀s. has_lebesgue_integral D m (λw. if c ≤ abs (G w) then abs (G w) else 0) s ⟶ s ≤ e))']}),
    ('modes_one_tail', {'name': 'modes_one_small', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'G': "'a ⇒ real", 'r': 'real', 'e': 'real'}, 'prop': ['has_lebesgue_integral D m (λw. abs (G w)) r ', '⟶ 0 < e ', '   ⟶ (∃c. 0 < c ∧ (∀s. has_lebesgue_integral D m (λw. min (abs (G w)) c) s ⟶ s ≤ e))']}),
    ('modes_one_small', {'name': 'modes_small_factor', 'ty': 'thm', 'vars': {'e': 'real', 'b': 'real'}, 'prop': '0 < e ⟶ 0 ≤ b ⟶ (∃k. 0 < k ∧ k * b ≤ e)'}),
    ('modes_small_factor', {'name': 'uniformly_integrable_dominated', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'i ⇒ 'a ⇒ real", 'G': "'a ⇒ real", 'g': 'real'}, 'prop': ['has_lebesgue_integral D m G g ', '⟶ (∀i. ∃r. has_lebesgue_integral D m (X i) r) ', '   ⟶ (∀i. almost_everywhere D m (λw. abs (X i w) ≤ G w)) ⟶ uniformly_integrable D m X']}),
    ('uniformly_integrable_dominated', {'name': 'uniformly_integrable_one', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'Z': "'a ⇒ real", 'z': 'real', 'i': "'i"}, 'prop': "has_lebesgue_integral D m Z z ⟶ uniformly_integrable D m (λj::'i. λw. Z w)"}),
    ('uniformly_integrable_one', {'name': 'modes_ui_parts', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'i ⇒ 'a ⇒ real"}, 'prop': ['uniformly_integrable D m X ', '⟶ (∀i. ∃r. has_lebesgue_integral D m (X i) r) ∧ ', '   (∃b. ∀i. ∀r. has_lebesgue_integral D m (λw. abs (X i w)) r ⟶ r ≤ b) ∧ ', '   (∀e. 0 < e ', '      ⟶ (∃c. 0 < c ∧ ', '            (∀i. ∀r. has_lebesgue_integral D m (λw. if c ≤ abs (X i w) then abs (X i w) else 0) r ', '                 ⟶ r ≤ e))) ∧ ', '   (∀e. 0 < e ', '      ⟶ (∃c. 0 < c ∧ ', '            (∀i. ∀r. has_lebesgue_integral D m (λw. if abs (X i w) ≤ c then abs (X i w) else 0) r ', '                 ⟶ r ≤ e)))']}),
    ('modes_ui_parts', {'name': 'uniformly_integrable_subfamily', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'i ⇒ 'a ⇒ real", 'f': "'j ⇒ 'i"}, 'prop': 'uniformly_integrable D m X ⟶ uniformly_integrable D m (λj. X (f j))'}),
    ('uniformly_integrable_subfamily', {'name': 'modes_term_le_psum', 'ty': 'thm', 'vars': {'u': 'nat ⇒ real', 'k': 'nat', 'n': 'nat'}, 'prop': '(∀i. 0 ≤ u i) ⟶ k < n ⟶ u k ≤ psum u n'}),
    ('modes_term_le_psum', {'name': 'uniformly_integrable_finite', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'Y': "nat ⇒ 'a ⇒ real", 'f': "'i ⇒ nat", 'N': 'nat'}, 'prop': ['is_measure D m ', '⟶ (∀n. ∃r. has_lebesgue_integral D m (Y n) r) ', '   ⟶ (∀i. f i < N) ⟶ uniformly_integrable D m (λi. Y (f i))']}),
    ('uniformly_integrable_finite', {'name': 'modes_ui_min', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'i ⇒ 'a ⇒ real", 'e': 'real'}, 'prop': ['is_measure D m ', '⟶ uniformly_integrable D m X ', '   ⟶ 0 < e ', '      ⟶ (∃c. 0 < c ∧ (∀i. ∀r. has_lebesgue_integral D m (λw. min (abs (X i w)) c) r ⟶ r ≤ e))']}),
    ('modes_ui_min', {'name': 'modes_ui_of_min', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'i ⇒ 'a ⇒ real", 'b': 'real'}, 'prop': ['is_measure D m ', '⟶ (∀i. ∃r. has_lebesgue_integral D m (X i) r) ', '   ⟶ (∀i. ∀r. has_lebesgue_integral D m (λw. abs (X i w)) r ⟶ r ≤ b) ', '      ⟶ (∀e. 0 < e ', '            ⟶ (∃c. 0 < c ∧ ', '                  (∀i. ∀r. has_lebesgue_integral D m (λw. if c ≤ abs (X i w) then abs (X i w) else 0) r ', '                       ⟶ r ≤ e))) ', '         ⟶ (∀e. 0 < e ', '               ⟶ (∃c. 0 < c ∧ (∀i. ∀r. has_lebesgue_integral D m (λw. min (abs (X i w)) c) r ⟶ r ≤ e))) ', '            ⟶ uniformly_integrable D m X']}),
    ('modes_ui_of_min', {'name': 'modes_tail_mono', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'Y': "'a ⇒ real", 'c': 'real', 'd': 'real', 'r': 'real', 's': 'real'}, 'prop': ['c ≤ d ', '⟶ has_lebesgue_integral D m (λw. if d ≤ abs (Y w) then abs (Y w) else 0) r ', '   ⟶ has_lebesgue_integral D m (λw. if c ≤ abs (Y w) then abs (Y w) else 0) s ⟶ r ≤ s']}),
    ('modes_tail_mono', {'name': 'modes_part_nonneg', 'ty': 'thm', 'vars': {'x': 'real', 'P': 'bool'}, 'prop': '0 ≤ x ⟶ 0 ≤ (if P then x else 0)'}),
    ('modes_part_nonneg', {'name': 'uniformly_integrable_add', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'i ⇒ 'a ⇒ real", 'Y': "'i ⇒ 'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ uniformly_integrable D m X ', '   ⟶ uniformly_integrable D m Y ⟶ uniformly_integrable D m (λi. λw. X i w + Y i w)']}),
    ('uniformly_integrable_add', {'name': 'uniformly_integrable_small_sets', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'i ⇒ 'a ⇒ real", 'e': 'real'}, 'prop': ['is_measure D m ', '⟶ uniformly_integrable D m X ', '   ⟶ 0 < e ', '      ⟶ (∃d. 0 < d ∧ ', '            (∀i. ∀A. ∀r. A ∈ D ', '                   ⟶ m A ≤ d ', '                      ⟶ has_lebesgue_integral D m (λw. if w ∈ A then abs (X i w) else 0) r ⟶ r ≤ e))']}),
    ('uniformly_integrable_small_sets', {'name': 'modes_null_bound', 'ty': 'thm', 'vars': {'r': 'nat ⇒ real'}, 'prop': 'seq_lim r 0 ⟶ (∀e. 0 < e ⟶ (∃N. ∀n. N ≤ n ⟶ r n ≤ e))'}),
    ('modes_null_bound', {'name': 'modes_ui_of_null', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'Y': "nat ⇒ 'a ⇒ real", 'r': 'nat ⇒ real'}, 'prop': ['is_measure D m ', '⟶ (∀n. ∃s. has_lebesgue_integral D m (Y n) s) ', '   ⟶ (∀n. has_lebesgue_integral D m (λw. abs (Y n w)) (r n)) ', '      ⟶ seq_lim r 0 ⟶ uniformly_integrable D m Y']}),
    ('modes_ui_of_null', {'name': 'modes_lim_of_le', 'ty': 'thm', 'vars': {'r': 'nat ⇒ real'}, 'prop': '(∀e. 0 < e ⟶ (∃N. ∀n. N ≤ n ⟶ abs (r n - 0) ≤ e)) ⟶ seq_lim r 0'}),
    ('modes_lim_of_le', {'name': 'modes_abs_integral_nonneg', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'Y': "'a ⇒ real", 'r': 'real'}, 'prop': 'has_lebesgue_integral D m (λw. abs (Y w)) r ⟶ 0 ≤ r'}),
    ('modes_abs_integral_nonneg', {'name': 'modes_min_one', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'Y': "nat ⇒ 'a ⇒ real", 'n': 'nat', 'v': 'real', 'c': 'real', 'e': 'real'}, 'prop': ['has_lebesgue_integral D m (λw. abs (Y n w)) v ', '⟶ 0 ≤ c ', '   ⟶ (∀i. ∀s. has_lebesgue_integral D m (λw. min (abs (Y i w)) c) s ⟶ s ≤ e) ', '      ⟶ (∃s. has_lebesgue_integral D m (λw. min (abs (Y n w)) c) s ∧ s ≤ e)']}),
    ('modes_min_one', {'name': 'modes_set_integral', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'v': 'real', 'A': "'a set"}, 'prop': ['is_measure D m ', '⟶ has_lebesgue_integral D m (λw. abs (X w)) v ', '   ⟶ A ∈ D ⟶ (∃s. has_lebesgue_integral D m (λw. if w ∈ A then abs (X w) else 0) s)']}),
    ('modes_set_integral', {'name': 'modes_ui_null', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'Y': "nat ⇒ 'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ uniformly_integrable D m Y ', '   ⟶ (∀e. 0 < e ', '         ⟶ (∃N. ∀n. N ≤ n ⟶ {w. e ≤ abs (Y n w)} ∈ D) ∧ ', '            seq_lim (λn. m ({w. e ≤ abs (Y n w)})) 0) ', '      ⟶ (∃r. (∀n. has_lebesgue_integral D m (λw. abs (Y n w)) (r n)) ∧ seq_lim r 0)']}),
    ('modes_ui_null', {'name': 'modes_ui_cong', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'W': "nat ⇒ 'a ⇒ real"}, 'prop': ['uniformly_integrable D m X ', '⟶ (∀n. ∀w. X n w = W n w) ⟶ uniformly_integrable D m W']}),
    ('modes_ui_cong', {'name': 'modes_ui_constant', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'Z': "'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ (∃z. has_lebesgue_integral D m Z z) ', '   ⟶ uniformly_integrable D m (λn::nat. λw. Z w)']}),
    ('modes_ui_constant', {'name': 'modes_vitali_forward', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ (∃z. has_lebesgue_integral D m Z z) ', '   ⟶ converges_in_l1 D m X Z ⟶ uniformly_integrable D m X']}),
    ('modes_vitali_forward', {'name': 'modes_seq_lim_abs', 'ty': 'thm', 'vars': {'u': 'nat ⇒ real', 'l': 'real'}, 'prop': 'seq_lim u l ⟶ seq_lim (λn. abs (u n)) (abs l)'}),
    ('modes_seq_lim_abs', {'name': 'modes_vitali_backward', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ uniformly_integrable D m X ', '   ⟶ random_var (measurable_sets D) Z ', '      ⟶ converges_in_measure D m X Z ', '         ⟶ (∃z. has_lebesgue_integral D m Z z) ∧ converges_in_l1 D m X Z']}),
    ('modes_vitali_backward', {'name': 'vitali_convergence', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ (∀n. ∃s. has_lebesgue_integral D m (X n) s) ', '   ⟶ random_var (measurable_sets D) Z ', '      ⟶ converges_in_measure D m X Z ', '         ⟶ (∃z. has_lebesgue_integral D m Z z) ∧ converges_in_l1 D m X Z ⟷ ', '            uniformly_integrable D m X']}),
    ('vitali_convergence', {'name': 'modes_seq_lim_close', 'ty': 'thm', 'vars': {'u': 'nat ⇒ real', 'l': 'real', 'v': 'nat ⇒ real'}, 'prop': 'seq_lim u l ⟶ (∀n. abs (v n - 0) ≤ abs (u n - l)) ⟶ seq_lim v 0'}),
    ('modes_seq_lim_close', {'name': 'l1_integrals_converge', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real", 'p': 'nat ⇒ real', 'z': 'real'}, 'prop': ['converges_in_l1 D m X Z ', '⟶ (∀n. has_lebesgue_integral D m (X n) (p n)) ', '   ⟶ has_lebesgue_integral D m Z z ⟶ seq_lim p z']}),
    ('l1_integrals_converge', {'name': 'scheffe_lemma', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real", 'p': 'nat ⇒ real', 'z': 'real'}, 'prop': ['is_measure D m ', '⟶ (∀n. has_lebesgue_integral D m (X n) (p n)) ', '   ⟶ has_lebesgue_integral D m Z z ', '      ⟶ (∀n. ∀w. 0 ≤ X n w) ', '         ⟶ almost_everywhere D m (λw. seq_lim (λn. X n w) (Z w)) ', '            ⟶ seq_lim p z ⟶ converges_in_l1 D m X Z']}),
    ('scheffe_lemma', {'name': 'vitali_convergence_ae', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real", 'E': "'a set"}, 'prop': ['is_measure D m ', '⟶ E ∈ D ', '   ⟶ (∀n. ∃s. has_lebesgue_integral D m (X n) s) ', '      ⟶ random_var (measurable_sets D) Z ', '         ⟶ (∀w. ∀n. ¬(w ∈ E) ⟶ X n w = Z w) ', '            ⟶ almost_everywhere D m (λw. seq_lim (λn. X n w) (Z w)) ', '               ⟶ (∃z. has_lebesgue_integral D m Z z) ∧ converges_in_l1 D m X Z ⟷ ', '                  uniformly_integrable D m X']}),
    ('vitali_convergence_ae', {'name': 'vitali_convergence_prob', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real"}, 'prop': ['prob_space M P ', '⟶ (∀n. ∃s. has_lebesgue_integral M P (X n) s) ', '   ⟶ random_var (measurable_sets M) Z ', '      ⟶ almost_everywhere M P (λw. seq_lim (λn. X n w) (Z w)) ', '         ⟶ (∃z. has_lebesgue_integral M P Z z) ∧ converges_in_l1 M P X Z ⟷ ', '            uniformly_integrable M P X']}),
    ('vitali_convergence_prob', {'name': 'modes_prob_const', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "'a set ⇒ real", 'd': 'real'}, 'prop': 'prob_space M P ⟶ 0 ≤ d ⟶ has_lebesgue_integral M P (λw. d) d'}),
    ('modes_prob_const', {'name': 'modes_abs_square', 'ty': 'thm', 'vars': {'x': 'real'}, 'prop': 'abs x * abs x = x * x'}),
    ('modes_abs_square', {'name': 'modes_square_tail', 'ty': 'thm', 'vars': {'x': 'real', 'c': 'real', 'e': 'real', 'k': 'real'}, 'prop': '0 < c ⟶ 0 < e ⟶ c * e = k ⟶ k * (if c < abs x then abs x else 0) ≤ e * (x * x)'}),
    ('modes_square_tail', {'name': 'modes_square_fin', 'ty': 'thm', 'vars': {'k': 'real', 'r': 'real', 'e': 'real', 's': 'real', 'b': 'real'}, 'prop': '(abs b + 1) * r ≤ e * s ⟶ s ≤ b ⟶ 0 < e ⟶ r ≤ e'}),
    ('modes_square_fin', {'name': 'modes_ui_prob_back', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "'a set ⇒ real", 'X': "'i ⇒ 'a ⇒ real"}, 'prop': ['prob_space M P ', '⟶ (∀i. ∃r. has_lebesgue_integral M P (X i) r) ', '   ⟶ (∀e. 0 < e ', '         ⟶ (∃t. ∀i. ∀r. has_lebesgue_integral M P (λw. if t < abs (X i w) then abs (X i w) else 0) r ', '                   ⟶ r ≤ e)) ', '      ⟶ uniformly_integrable M P X']}),
    ('modes_ui_prob_back', {'name': 'modes_markov_small', 'ty': 'thm', 'vars': {'c': 'real', 'd': 'real', 'x': 'real', 's': 'real', 'b': 'real'}, 'prop': '0 < c ⟶ c * d = abs b + 1 ⟶ c * x ≤ s ⟶ s ≤ b ⟶ x ≤ d'}),
    ('modes_markov_small', {'name': 'modes_ui_sets_back', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "'a set ⇒ real", 'X': "'i ⇒ 'a ⇒ real", 'b': 'real'}, 'prop': ['prob_space M P ', '⟶ (∀i. ∃r. has_lebesgue_integral M P (X i) r) ', '   ⟶ (∀i. ∀r. has_lebesgue_integral M P (λw. abs (X i w)) r ⟶ r ≤ b) ', '      ⟶ (∀e. 0 < e ', '            ⟶ (∃d. 0 < d ∧ ', '                  (∀i. ∀A. ∀r. A ∈ M ', '                         ⟶ P A ≤ d ', '                            ⟶ has_lebesgue_integral M P (λw. if w ∈ A then abs (X i w) else 0) r ⟶ r ≤ e))) ', '         ⟶ uniformly_integrable M P X']}),
    ('modes_ui_sets_back', {'name': 'uniformly_integrable_prob', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "'a set ⇒ real", 'X': "'i ⇒ 'a ⇒ real"}, 'prop': ['prob_space M P ', '⟶ uniformly_integrable M P X ⟷ ', '   (∀i. ∃r. has_lebesgue_integral M P (X i) r) ∧ ', '   (∀e. 0 < e ', '      ⟶ (∃t. ∀i. ∀r. has_lebesgue_integral M P (λw. if t < abs (X i w) then abs (X i w) else 0) r ', '                ⟶ r ≤ e))']}),
    ('uniformly_integrable_prob', {'name': 'uniformly_integrable_prob_sets', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "'a set ⇒ real", 'X': "'i ⇒ 'a ⇒ real"}, 'prop': ['prob_space M P ', '⟶ uniformly_integrable M P X ⟷ ', '   (∀i. ∃r. has_lebesgue_integral M P (X i) r) ∧ ', '   (∃b. ∀i. ∀r. has_lebesgue_integral M P (λw. abs (X i w)) r ⟶ r ≤ b) ∧ ', '   (∀e. 0 < e ', '      ⟶ (∃d. 0 < d ∧ ', '            (∀i. ∀A. ∀r. A ∈ M ', '                   ⟶ P A ≤ d ', '                      ⟶ has_lebesgue_integral M P (λw. if w ∈ A then abs (X i w) else 0) r ⟶ r ≤ e)))']}),
    ('uniformly_integrable_prob_sets', {'name': 'uniformly_integrable_l2', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "'a set ⇒ real", 'X': "'i ⇒ 'a ⇒ real", 'b': 'real'}, 'prop': ['prob_space M P ', '⟶ (∀i. ∃r. has_lebesgue_integral M P (X i) r) ', '   ⟶ (∀i. ∃r. has_lebesgue_integral M P (λw. X i w * X i w) r) ', '      ⟶ (∀i. ∀r. has_lebesgue_integral M P (λw. X i w * X i w) r ⟶ r ≤ b) ', '         ⟶ uniformly_integrable M P X']}),
    ('uniformly_integrable_l2', {'name': 'modes_fast_step', 'ty': 'thm', 'vars': {'u': 'nat ⇒ real', 'K': 'nat', 'n': 'nat'}, 'prop': ['(∀k. K ≤ k ⟶ abs (u (k + 1) - u k) ≤ (1 / 2) ^ k) ', '⟶ abs (u (K + n) - u K) ≤ psum (λj. (1 / 2) ^ (K + j)) n']}),
    ('modes_fast_step', {'name': 'modes_fast_tail', 'ty': 'thm', 'vars': {'u': 'nat ⇒ real', 'K': 'nat'}, 'prop': ['(∀k. K ≤ k ⟶ abs (u (k + 1) - u k) ≤ (1 / 2) ^ k) ', '⟶ (∀n. K ≤ n ⟶ abs (u n - u K) ≤ 2 * (1 / 2) ^ K)']}),
    ('modes_fast_tail', {'name': 'modes_one_pos', 'ty': 'thm', 'vars': {'j': 'nat'}, 'prop': '(0::real) < of_nat j + 1'}),
    ('modes_one_pos', {'name': 'modes_fast_limit', 'ty': 'thm', 'vars': {'u': 'nat ⇒ real', 'K0': 'nat'}, 'prop': '(∀k. K0 ≤ k ⟶ abs (u (k + 1) - u k) < (1 / 2) ^ k) ⟶ (∃l. seq_lim u l)'}),
    ('modes_fast_limit', {'name': 'modes_limit_close', 'ty': 'thm', 'vars': {'u': 'nat ⇒ real', 'l': 'real', 'K': 'nat', 'c': 'real'}, 'prop': 'seq_lim u l ⟶ (∀n. K ≤ n ⟶ abs (u n - u K) ≤ c) ⟶ abs (l - u K) ≤ c'}),
    ('modes_limit_close', {'name': 'modes_le_of_increasing', 'ty': 'thm', 'vars': {'r': 'nat ⇒ nat', 'k': 'nat'}, 'prop': '(∀n. r n < r (n + 1)) ⟶ k ≤ r k'}),
    ('modes_le_of_increasing', {'name': 'modes_seq_lim_const', 'ty': 'thm', 'vars': {'u': 'nat ⇒ real', 'c': 'real'}, 'prop': '(∀n. u n = c) ⟶ seq_lim u c'}),
    ('modes_seq_lim_const', {'name': 'modes_inter_small', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'A': "nat ⇒ 'a set"}, 'prop': ['is_measure D m ', '⟶ (∀j. A j ∈ D) ', '   ⟶ (∀j. m (A j) ≤ (1 / 2) ^ j) ', '      ⟶ (∃B. B ∈ D ∧ ', '            m B = 0 ∧ (∀w. ¬(w ∈ B) ⟶ (∃j. ¬(w ∈ A j))) ∧ (∀w. ∀j. ¬(w ∈ A j) ⟶ ¬(w ∈ B)))']}),
    ('modes_inter_small', {'name': 'modes_two_cover', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'Y': "'a ⇒ real", 'e': 'real', 'd': 'real', 'P': "'a set", 'Q': "'a set"}, 'prop': ['is_measure D m ', '⟶ random_var (measurable_sets D) Y ', '   ⟶ P ∈ D ', '      ⟶ Q ∈ D ', '         ⟶ (∀w. e ≤ abs (Y w) ⟶ w ∈ P ∨ w ∈ Q) ', '            ⟶ m P ≤ d / 2 ⟶ m Q ≤ d / 2 ⟶ {w. e ≤ abs (Y w)} ∈ D ∧ m ({w. e ≤ abs (Y w)}) ≤ d']}),
    ('modes_two_cover', {'name': 'modes_cim_intro', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ (∀n. random_var (measurable_sets D) (λw. X n w - Z w)) ', '   ⟶ (∀e. 0 < e ', '         ⟶ (∀d. 0 < d ', '               ⟶ (∃N. ∀n. N ≤ n ⟶ {w. e ≤ abs (X n w - Z w)} ∈ D ∧ m ({w. e ≤ abs (X n w - Z w)}) ≤ d))) ', '      ⟶ converges_in_measure D m X Z']}),
    ('modes_cim_intro', {'name': 'converges_in_measure_cauchy', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ (∀n. random_var (measurable_sets D) (X n)) ', '   ⟶ (∀e. 0 < e ', '         ⟶ (∀d. 0 < d ', '               ⟶ (∃N. ∀p. ∀q. N ≤ p ', '                         ⟶ N ≤ q ⟶ {w. e ≤ abs (X p w - X q w)} ∈ D ∧ m ({w. e ≤ abs (X p w - X q w)}) ≤ d))) ', '      ⟶ (∃Z. random_var (measurable_sets D) Z ∧ converges_in_measure D m X Z)']}),
    ('converges_in_measure_cauchy', {'name': 'modes_seq_lim_subseq', 'ty': 'thm', 'vars': {'u': 'nat ⇒ real', 'l': 'real', 'r': 'nat ⇒ nat'}, 'prop': 'seq_lim u l ⟶ (∀n. r n < r (n + 1)) ⟶ seq_lim (λk. u (r k)) l'}),
    ('modes_seq_lim_subseq', {'name': 'modes_cim_subseq', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real", 'r': 'nat ⇒ nat'}, 'prop': ['converges_in_measure D m X Z ', '⟶ (∀n. r n < r (n + 1)) ⟶ converges_in_measure D m (λk. λw. X (r k) w) Z']}),
    ('modes_cim_subseq', {'name': 'modes_riesz_ae', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ converges_in_measure D m X Z ', '   ⟶ (∃r. (∀n. r n < r (n + 1)) ∧ ', '         almost_everywhere D m (λw. seq_lim (λk. X (r k) w) (Z w)))']}),
    ('modes_riesz_ae', {'name': 'converges_in_measure_unique', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real", 'W': "'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ converges_in_measure D m X Z ', '   ⟶ converges_in_measure D m X W ⟶ almost_everywhere D m (λw. Z w = W w)']}),
    ('converges_in_measure_unique', {'name': 'modes_half_split', 'ty': 'thm', 'vars': {'t': 'real', 'c': 'real', 'x': 'real', 'y': 'real', 'd': 'real', 'e': 'real'}, 'prop': 'e ≤ t ⟶ t ≤ c * (x + y) ⟶ 0 < c ⟶ d * (2 * c) = e ⟶ d ≤ x ∨ d ≤ y'}),
    ('modes_half_split', {'name': 'modes_scale_bound', 'ty': 'thm', 'vars': {'k': 'real', 'x': 'real', 'z': 'real'}, 'prop': 'abs (k * x - k * z) ≤ (abs k + 1) * (abs (x - z) + abs (x - z))'}),
    ('modes_scale_bound', {'name': 'modes_dom_in_measure', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real", 'Y': "nat ⇒ 'a ⇒ real", 'W': "'a ⇒ real", 'U': "nat ⇒ 'a ⇒ real", 'V': "'a ⇒ real", 'c': 'real'}, 'prop': ['is_measure D m ', '⟶ converges_in_measure D m X Z ', '   ⟶ converges_in_measure D m Y W ', '      ⟶ (∀n. random_var (measurable_sets D) (λw. U n w - V w)) ', '         ⟶ 0 < c ', '            ⟶ (∀n. ∀w. abs (U n w - V w) ≤ c * (abs (X n w - Z w) + abs (Y n w - W w))) ', '               ⟶ converges_in_measure D m U V']}),
    ('modes_dom_in_measure', {'name': 'converges_in_measure_add', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real", 'Y': "nat ⇒ 'a ⇒ real", 'W': "'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ converges_in_measure D m X Z ', '   ⟶ converges_in_measure D m Y W ', '      ⟶ converges_in_measure D m (λn. λw. X n w + Y n w) (λw. Z w + W w)']}),
    ('converges_in_measure_add', {'name': 'converges_in_measure_scale', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real", 'k': 'real'}, 'prop': ['is_measure D m ', '⟶ converges_in_measure D m X Z ', '   ⟶ converges_in_measure D m (λn. λw. k * X n w) (λw. k * Z w)']}),
    ('converges_in_measure_scale', {'name': 'converges_in_measure_abs', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ converges_in_measure D m X Z ', '   ⟶ random_var (measurable_sets D) Z ', '      ⟶ converges_in_measure D m (λn. λw. abs (X n w)) (λw. abs (Z w))']}),
    ('converges_in_measure_abs', {'name': 'modes_two_bounds', 'ty': 'thm', 'vars': {'q': 'real', 'c': 'real', 'r': 'real', 's': 'real', 'd': 'real', 'e': 'real'}, 'prop': 'q ≤ c * (r + s) ⟶ r ≤ d ⟶ s ≤ d ⟶ 0 < c ⟶ d * (2 * c) = e ⟶ q ≤ e'}),
    ('modes_two_bounds', {'name': 'modes_dom_l1', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real", 'Y': "nat ⇒ 'a ⇒ real", 'W': "'a ⇒ real", 'U': "nat ⇒ 'a ⇒ real", 'V': "'a ⇒ real", 'c': 'real'}, 'prop': ['is_measure D m ', '⟶ converges_in_l1 D m X Z ', '   ⟶ converges_in_l1 D m Y W ', '      ⟶ (∀n. random_var (measurable_sets D) (λw. U n w - V w)) ', '         ⟶ 0 < c ', '            ⟶ (∀n. ∀w. abs (U n w - V w) ≤ c * (abs (X n w - Z w) + abs (Y n w - W w))) ', '               ⟶ converges_in_l1 D m U V']}),
    ('modes_dom_l1', {'name': 'modes_l1_rv', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real"}, 'prop': 'converges_in_l1 D m X Z ⟶ (∀n. random_var (measurable_sets D) (λw. X n w - Z w))'}),
    ('modes_l1_rv', {'name': 'converges_in_l1_add', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real", 'Y': "nat ⇒ 'a ⇒ real", 'W': "'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ converges_in_l1 D m X Z ', '   ⟶ converges_in_l1 D m Y W ', '      ⟶ converges_in_l1 D m (λn. λw. X n w + Y n w) (λw. Z w + W w)']}),
    ('converges_in_l1_add', {'name': 'converges_in_l1_scale', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real", 'k': 'real'}, 'prop': ['is_measure D m ', '⟶ converges_in_l1 D m X Z ⟶ converges_in_l1 D m (λn. λw. k * X n w) (λw. k * Z w)']}),
    ('converges_in_l1_scale', {'name': 'converges_in_l1_abs', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real"}, 'prop': ['is_measure D m ', '⟶ converges_in_l1 D m X Z ', '   ⟶ random_var (measurable_sets D) Z ', '      ⟶ converges_in_l1 D m (λn. λw. abs (X n w)) (λw. abs (Z w))']}),
    ('converges_in_l1_abs', {'name': 'modes_indicator_abs', 'ty': 'thm', 'vars': {'x': 'real', 'y': 'real', 'P': 'bool'}, 'prop': '0 ≤ x ⟶ y = (if P then x else 0) ⟶ abs (y - 0) = y'}),
    ('modes_indicator_abs', {'name': 'modes_inverse_le', 'ty': 'thm', 'vars': {'a': 'real', 'b': 'real', 'x': 'real', 'y': 'real', 'd': 'real'}, 'prop': 'a ≤ b ⟶ a * d = 1 ⟶ y * b = 1 ⟶ 0 < d ⟶ 0 < y ⟶ y ≤ d'}),
    ('modes_inverse_le', {'name': 'modes_line_interval', 'ty': 'thm', 'vars': {'a': 'real', 'b': 'real'}, 'prop': ['a ≤ b ', '⟶ real_open_interval a b ∈ real_measurable_sets ∧ ', '   real_measure (real_open_interval a b) = b - a']}),
    ('modes_line_interval', {'name': 'modes_moving_bump', 'ty': 'thm', 'vars': {}, 'prop': ['(∀w. seq_lim (λn. if w ∈ real_open_interval (of_nat n) (of_nat n + 1) then 1 else 0) ', '     0) ∧ ', '¬(converges_in_measure real_measurable_sets real_measure ', '   (λn. λw. if w ∈ real_open_interval (of_nat n) (of_nat n + 1) then 1 else 0) ', '   (λw. 0))']}),
    ('modes_moving_bump', {'name': 'modes_spike', 'ty': 'thm', 'vars': {}, 'prop': ['converges_in_measure real_measurable_sets real_measure ', '  (λn. λw. if w ∈ real_open_interval 0 (1 / (of_nat n + 1)) then of_nat n + 1 else 0) ', '  (λw. 0) ∧ ', '¬(converges_in_l1 real_measurable_sets real_measure ', '   (λn. λw. if w ∈ real_open_interval 0 (1 / (of_nat n + 1)) then of_nat n + 1 else 0) ', '   (λw. 0))']}),
    ('modes_spike', {'name': 'modes_simple_integral', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'Y': "'a ⇒ real", 's': 'real'}, 'prop': 'is_measure D m ⟶ simple_var D m Y s ⟶ has_lebesgue_integral D m Y s'}),
    ('modes_simple_integral', {'name': 'modes_simple_below', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'U': "'a ⇒ real", 'p': 'real', 'e': 'real'}, 'prop': ['expect_pos D m U p ', '⟶ 0 < e ⟶ (∃Y. ∃s. simple_var D m Y s ∧ (∀w. Y w ≤ U w) ∧ p - e < s)']}),
    ('modes_simple_below', {'name': 'l1_simple_dense', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'r': 'real', 'e': 'real'}, 'prop': ['has_lebesgue_integral D m X r ', '⟶ 0 < e ', '   ⟶ (∃Y. ∃Z. ∃d. (∃s. simple_var D m Y s) ∧ ', '             (∃t. simple_var D m Z t) ∧ ', '             has_lebesgue_integral D m (λw. abs (X w - (Y w - Z w))) d ∧ d ≤ e)']}),
]
