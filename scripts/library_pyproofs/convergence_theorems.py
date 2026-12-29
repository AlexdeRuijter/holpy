"""Proofs of the ``convergence_theorems`` theorems. Almost everywhere, limits under the Lebesgue integral, image and completion of a measure."""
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
b = TypeVar('b')
register_domain('tsets')(lambda _c, _e: Domain(TConst('set', TVar('b'))))
register_domain('rsets')(lambda _c, _e: Domain(TConst('set', RealType)))
register_domain('rseqs')(lambda _c, _e: Domain(TFun(NatType, TConst('set', RealType))))
register_domain('tsetseqs')(lambda _c, _e: Domain(TFun(NatType, TConst('set', TVar('b')))))


@theorem(theory='convergence_theorems')
def ae_intro(D: Set[Set[a]], m: "'a set ⇒ real", Q: "'a ⇒ bool", N: Set[a]):
    "A property that holds outside a set of measure zero holds almost everywhere."
    nD, z, q = given(N in D, m(N) == 0, all(implies(~(w in N), Q(w)) for w in a))
    show(almost_everywhere(D, m, lambda w: Q(w)))
    ex: any((E in D) and (m(E) == 0) and all(implies(~(w in E), Q(w)) for w in a) for E in sets) = by(L.conjI(nD, L.conjI(z, q)), witness=N)
    return by(L.almost_everywhere_def, ex)


@theorem(theory='convergence_theorems')
def ae_all(D: Set[Set[a]], m: "'a set ⇒ real", Q: "'a ⇒ bool"):
    "What holds everywhere holds almost everywhere."
    h, q = given(is_measure(D, m), all(Q(w) for w in a))
    show(almost_everywhere(D, m, lambda w: Q(w)))
    e = L.measure_empty(h)
    for w in a:
        x: implies(~(w in Set[a]()), Q(w)) = by(auto, q)
    return L.ae_intro(L.conjD1(e), L.conjD2(e), x, Q=Q)


@theorem(theory='convergence_theorems')
def ae_true(D: Set[Set[a]], m: "'a set ⇒ real"):
    "Truth holds almost everywhere."
    h = given(is_measure(D, m))
    show(almost_everywhere(D, m, Fn[a, bool](lambda w: True)))
    for w in a:
        t: True = L.trueI
    return L.ae_all(h, t, Q=Fn[a, bool](lambda w: True))


@theorem(theory='convergence_theorems')
def ae_mono(D: Set[Set[a]], m: "'a set ⇒ real", Q: "'a ⇒ bool", R: "'a ⇒ bool"):
    "What follows from an almost everywhere property holds almost everywhere."
    hq, qr = given(almost_everywhere(D, m, lambda w: Q(w)), all(implies(Q(w), R(w)) for w in a))
    show(almost_everywhere(D, m, lambda w: R(w)))
    N, p = choose(L.almost_everywhere_def(hq))
    nD: N in D = L.conjD1(p)
    z: m(N) == 0 = L.conjD1(L.conjD2(p))
    off = L.conjD2(L.conjD2(p))
    for w in a:
        x: implies(~(w in N), R(w)) = by(auto, off, qr)
    return L.ae_intro(nD, z, x, Q=R)


@theorem(theory='convergence_theorems')
def ae_and(D: Set[Set[a]], m: "'a set ⇒ real", Q: "'a ⇒ bool", R: "'a ⇒ bool"):
    "Two almost everywhere properties hold together almost everywhere."
    h, hq, hr = given(is_measure(D, m), almost_everywhere(D, m, lambda w: Q(w)), almost_everywhere(D, m, lambda w: R(w)))
    show(almost_everywhere(D, m, lambda w: Q(w) and R(w)))
    N, p = choose(L.almost_everywhere_def(hq))
    M0, q = choose(L.almost_everywhere_def(hr))
    nD: N in D = L.conjD1(p)
    mD: M0 in D = L.conjD1(q)
    zn: m(N) == 0 = L.conjD1(L.conjD2(p))
    zm: m(M0) == 0 = L.conjD1(L.conjD2(q))
    onq = L.conjD2(L.conjD2(p))
    onr = L.conjD2(L.conjD2(q))
    C = {w for w in a if (w in N) | (w in M0)}
    for w in a:
        c: (w in C) == ((w in N) | (w in M0)) = L.member_collect
    u = L.measure_union(h, nD, mD, c)
    cD: C in D = L.conjD1(u)
    dD: diff(M0, N) in D = L.measure_diff(h, mD, nD)
    for w in a:
        d1: (w in diff(M0, N)) == ((w in M0) & ~(w in N)) = L.member_diff
        sub: implies(w in diff(M0, N), w in M0) = by(auto, d1)
    le: m(diff(M0, N)) <= m(M0) = L.measure_mono(h, dD, mD, sub)
    ge: 0 <= m(diff(M0, N)) = L.measure_nonneg(h, dD)
    mc: m(C) == 0 = linarith(L.conjD2(u), le, ge, zn, zm)
    for w in a:
        if ~(w in C):
            o: ~(w in C)
            cw: (w in C) == ((w in N) | (w in M0)) = c
            o1: ~(w in N) = by(auto, cw, o)
            o2: ~(w in M0) = by(auto, cw, o)
            qq: Q(w) = by(onq, o1)
            rr: R(w) = by(onr, o2)
            x: Q(w) and R(w) = L.conjI(qq, rr)
    return L.ae_intro(cD, mc, x, Q=lambda w: Q(w) and R(w))


@theorem(theory='convergence_theorems')
def ae_countable(D: Set[Set[a]], m: "'a set ⇒ real", Q: "nat ⇒ 'a ⇒ bool"):
    "Countably many almost everywhere properties hold together almost everywhere."
    h, hq = given(is_measure(D, m), all(almost_everywhere(D, m, lambda w: Q(n, w)) for n in nat))
    show(almost_everywhere(D, m, lambda w: all(Q(n, w) for n in nat)))
    for n in nat:
        q: almost_everywhere(D, m, lambda w: Q(n, w)) = hq
        ex: any((E in D) and (m(E) == 0) and all(implies(~(w in E), Q(n, w)) for w in a) for E in sets) = L.almost_everywhere_def(q)
    sk: any(all((S(n) in D) and (m(S(n)) == 0) and all(implies(~(w in S(n)), Q(n, w)) for w in a) for n in nat) for S in setseqs) = by(L.skolem_thm, ex)
    S, p = choose(sk)
    for n in nat:
        pn: (S(n) in D) and (m(S(n)) == 0) and all(implies(~(w in S(n)), Q(n, w)) for w in a) = p
        sD: S(n) in D = L.conjD1(pn)
    for n in nat:
        pn: (S(n) in D) and (m(S(n)) == 0) and all(implies(~(w in S(n)), Q(n, w)) for w in a) = p
        z: m(S(n)) == 0 = L.conjD1(L.conjD2(pn))
    C = {w for w in a if any(w in S(n) for n in nat)}
    for w in a:
        c: (w in C) == any(w in S(n) for n in nat) = L.member_collect
    u = L.measure_null_union(h, sD, z, c)
    cD: C in D = L.conjD1(u)
    mc: m(C) == 0 = L.conjD2(u)
    for w in a:
        if ~(w in C):
            o: ~(w in C)
            cw: (w in C) == any(w in S(n) for n in nat) = c
            ne: ~any(w in S(n) for n in nat) = by(taut, cw, o)
            for n in nat:
                if w in S(n):
                    wi: w in S(n)
                    ex2: any(w in S(n) for n in nat) = by(wi, witness=n)
                    f: False = by(taut, ex2, ne)
                o1: ~(w in S(n)) = by(taut, f)
                pn: (S(n) in D) and (m(S(n)) == 0) and all(implies(~(w in S(n)), Q(n, w)) for w in a) = p
                on = L.conjD2(L.conjD2(pn))
                qn: Q(n, w) = by(on, o1)
            x: all(Q(n, w) for n in nat) = qn
    return L.ae_intro(cD, mc, x, Q=lambda w: all(Q(n, w) for n in nat))


@theorem(theory='convergence_theorems')
def ae_zero_pos(D: Set[Set[a]], m: "'a set ⇒ real", U: Fn[a, real], N: Set[a]):
    "A nonnegative measurable function that vanishes outside a set of measure zero has integral zero."
    h, nD, z, pos, rv, off = given(is_measure(D, m), N in D, m(N) == 0, all(0 <= U(w) for w in a),
        random_var(measurable_sets(D), U), all(implies(~(w in N), U(w) == 0) for w in a))
    show(has_lebesgue_integral(D, m, U, 0))
    sg = L.sigma_algebra_measurable_sets(h)
    M0 = measurable_sets(D)

    def X(n: nat, w: a):
        return min(U(w), real(n))

    for n in nat:
        rc: random_var(M0, lambda w: real(n)) = L.rv_const(sg)
        rx: random_var(M0, lambda w: X(n, w)) = L.rv_min(sg, rv, rc)
        e0: 0 <= real(n) = linarith
        ind = L.lebesgue_integral_indicator(h, nD, e0)
        m1: real(n) * m(N) == real(n) * 0 = by(z)
        m2: real(n) * real(0) == 0 = ring
        mz: real(n) * m(N) == 0 = by(m1, m2)
        for w in a:
            p: 0 <= U(w) = pos
            x0: 0 <= X(n, w) = by(arith, p, e0)
            if w in N:
                y: w in N
                y1: (real(n) if w in N else 0) == real(n) = L.if_P1(y)
                b1: X(n, w) <= (real(n) if w in N else 0) = by(arith, y1)
                b2: -(real(n) if w in N else 0) <= X(n, w) = by(arith, y1, x0, e0)
            else:
                y: ~(w in N)
                y1: (real(n) if w in N else 0) == 0 = L.if_not_P1(y)
                uz: U(w) == 0 = by(off, y)
                b1: X(n, w) <= (real(n) if w in N else 0) = by(arith, y1, uz, e0)
                b2: -(real(n) if w in N else 0) <= X(n, w) = by(arith, y1, x0)
            if ~(w in N):
                y: ~(w in N)
                uz: U(w) == 0 = by(off, y)
                xz: X(n, w) == 0 = by(arith, uz, e0)
            o: implies(~(w in N), X(n, w) == 0) = auto
        qq, hq = choose(L.lebesgue_integral_dominated(ind, rx, b2, b1))
        q0: qq == 0 = L.lint_null_support(nD, z, hq, x0, o)
        for w in a:
            rf: X(n, w) == X(n, w) = L.eq_refl
        rq: has_lebesgue_integral(D, m, lambda w: X(n, w), 0) = L.lint_same(hq, rf, q0)
    for n in nat:
        for w in a:
            s0: n <= Suc(n) = linarith
            s1: real(n) <= real(Suc(n)) = by(L.real_of_nat_le, s0)
            inc: X(n, w) <= X(Suc(n), w) = by(arith, s1)
    for w in a:
        K, hK = choose(L.real_arch_simple(x=U(w)))
        for n in nat:
            if K <= n:
                g: K <= n
                g1: real(K) <= real(n) = by(L.real_of_nat_le, g)
                ev: X(n, w) == U(w) = by(arith, hK, g1)
            e: implies(K <= n, X(n, w) == U(w)) = auto
        lim: seq_lim(lambda n: X(n, w), U(w)) = L.seq_lim_eventually(e)
    l0: seq_lim(lambda n: real(0), 0) = L.seq_lim_const
    return L.lebesgue_integral_monotone(rq, inc, lim, l0, X=lambda n: lambda w: X(n, w), p=lambda n: real(0))


@theorem(theory='convergence_theorems')
def ae_zero_integral(D: Set[Set[a]], m: "'a set ⇒ real", W: Fn[a, real], N: Set[a]):
    "A measurable function that vanishes outside a set of measure zero has integral zero."
    h, nD, z, rv, off = given(is_measure(D, m), N in D, m(N) == 0,
        random_var(measurable_sets(D), W), all(implies(~(w in N), W(w) == 0) for w in a))
    show(has_lebesgue_integral(D, m, W, 0))
    sg = L.sigma_algebra_measurable_sets(h)

    def U(w: a):
        return W(w) if 0 <= W(w) else 0

    def V(w: a):
        return 0 if 0 <= W(w) else -W(w)

    ru: random_var(measurable_sets(D), lambda w: U(w)) = L.rv_up(sg, rv)
    rd: random_var(measurable_sets(D), lambda w: V(w)) = L.rv_down(sg, rv)
    for w in a:
        if 0 <= W(w):
            c: 0 <= W(w)
            e1: U(w) == W(w) = L.if_P1(c)
            e2: V(w) == 0 = L.if_P1(c)
            u0: 0 <= U(w) = linarith(e1, c)
            v0: 0 <= V(w) = linarith(e2)
            d: U(w) - V(w) == W(w) = linarith(e1, e2)
        else:
            c: ~(0 <= W(w))
            e1: U(w) == 0 = L.if_not_P1(c)
            e2: V(w) == -W(w) = L.if_not_P1(c)
            u0: 0 <= U(w) = linarith(e1)
            v0: 0 <= V(w) = linarith(e2, c)
            d: U(w) - V(w) == W(w) = linarith(e1, e2)
        if ~(w in N):
            o: ~(w in N)
            wz: W(w) == 0 = by(off, o)
            c2: 0 <= W(w) = linarith(wz)
            a1: U(w) == W(w) = L.if_P1(c2)
            a2: V(w) == 0 = L.if_P1(c2)
            uz: U(w) == 0 = linarith(a1, wz)
            vz: V(w) == 0 = a2
            both: (U(w) == 0) & (V(w) == 0) = L.conjI(uz, vz)
        o1: implies(~(w in N), U(w) == 0) = auto
        o2: implies(~(w in N), V(w) == 0) = auto
    iu = L.ae_zero_pos(h, nD, z, u0, ru, o1, U=lambda w: U(w))
    iv = L.ae_zero_pos(h, nD, z, v0, rd, o2, U=lambda w: V(w))
    s = L.lebesgue_integral_sub(iu, iv)
    rf: real(0) - real(0) == 0 = ring
    return L.lint_same(s, d, rf)


@theorem(theory='convergence_theorems')
def lebesgue_integral_ae_eq(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Z: Fn[a, real], r: real):
    "A measurable function that equals an integrable one almost everywhere has the same integral."
    hx, rz, ae = given(has_lebesgue_integral(D, m, X, r), random_var(measurable_sets(D), Z),
        almost_everywhere(D, m, lambda w: X(w) == Z(w)))
    show(has_lebesgue_integral(D, m, Z, r))
    h = L.lint_measure(hx)
    sg = L.sigma_algebra_measurable_sets(h)
    N, p = choose(L.almost_everywhere_def(ae))
    nD: N in D = L.conjD1(p)
    zn: m(N) == 0 = L.conjD1(L.conjD2(p))
    off = L.conjD2(L.conjD2(p))
    rx = L.random_var_measurable_sets(hx)

    def W(w: a):
        return Z(w) - X(w)

    rw: random_var(measurable_sets(D), lambda w: W(w)) = L.rv_sub(sg, rz, rx)
    for w in a:
        if ~(w in N):
            o: ~(w in N)
            e: X(w) == Z(w) = by(off, o)
            wz: W(w) == 0 = linarith(e)
        o1: implies(~(w in N), W(w) == 0) = auto
    iw = L.ae_zero_integral(h, nD, zn, rw, o1, W=lambda w: W(w))
    s = L.lebesgue_integral_add(hx, iw)
    for w in a:
        e1: X(w) + W(w) == Z(w) = linarith
    rf: r + 0 == r = ring
    return L.lint_same(s, e1, rf)


@theorem(theory='convergence_theorems')
def lebesgue_integral_ae_mono(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real], r: real, s: real):
    "The integral is monotone for functions ordered almost everywhere."
    hx, hy, ae = given(has_lebesgue_integral(D, m, X, r), has_lebesgue_integral(D, m, Y, s),
        almost_everywhere(D, m, lambda w: X(w) <= Y(w)))
    show(r <= s)
    N, p = choose(L.almost_everywhere_def(ae))
    nD: N in D = L.conjD1(p)
    zn: m(N) == 0 = L.conjD1(L.conjD2(p))
    off = L.conjD2(L.conjD2(p))
    return L.lint_ae_le(nD, zn, hx, hy, off)


@theorem(theory='convergence_theorems')
def ae_cut(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], N: Set[a], r: real):
    "Setting an integrable function to zero on a set of measure zero keeps the integral."
    hx, nD, z = given(has_lebesgue_integral(D, m, X, r), N in D, m(N) == 0)
    show(has_lebesgue_integral(D, m, lambda w: 0 if w in N else X(w), r))
    h = L.lint_measure(hx)
    sg = L.sigma_algebra_measurable_sets(h)
    rx = L.random_var_measurable_sets(hx)
    nM: N in measurable_sets(D) = L.measure_measurable_finite(h, nD)

    def V(w: a):
        return X(w) if w in N else 0

    def C(w: a):
        return 0 if w in N else X(w)

    rv1: random_var(measurable_sets(D), lambda w: V(w)) = L.rv_restrict(sg, nM, rx)
    rv2: random_var(measurable_sets(D), lambda w: X(w) - V(w)) = L.rv_sub(sg, rx, rv1)
    for w in a:
        if w in N:
            y: w in N
            e1: V(w) == X(w) = L.if_P1(y)
            e2: C(w) == 0 = L.if_P1(y)
            q: X(w) - V(w) == C(w) = linarith(e1, e2)
        else:
            y: ~(w in N)
            e1: V(w) == 0 = L.if_not_P1(y)
            e2: C(w) == X(w) = L.if_not_P1(y)
            qx: X(w) == C(w) = linarith(e2)
            q: X(w) - V(w) == C(w) = linarith(e1, e2)
        if ~(w in N):
            oy: ~(w in N)
            oe: C(w) == X(w) = L.if_not_P1(oy)
            o: X(w) == C(w) = linarith(oe)
    rc: random_var(measurable_sets(D), lambda w: C(w)) = L.rv_same(rv2, q)
    ae: almost_everywhere(D, m, lambda w: X(w) == C(w)) = L.ae_intro(nD, z, o, Q=lambda w: X(w) == C(w))
    return L.lebesgue_integral_ae_eq(hx, rc, ae)


@theorem(theory='convergence_theorems')
def ae_levels_rv(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real]):
    "A nonnegative function with levels of finite measure is measurable."
    h, pos, lv = given(is_measure(D, m), all(0 <= X(w) for w in a), all(implies(0 < c, {w for w in a if c <= X(w)} in D) for c in real))
    show(random_var(measurable_sets(D), X))
    for c in real:
        for B in sets:
            if B in D:
                hB: B in D
                r1 = L.measure_cut_rv(h, hB, pos, lv)
                r5: {w for w in a if X(w) <= c} in cut_sets(D, B) = L.rv_le(r1)
            r6: implies(B in D, {w for w in a if X(w) <= c} in cut_sets(D, B)) = auto
        r7: {w for w in a if X(w) <= c} in measurable_sets(D) = by(auto, L.measure_measurable_cut(D=D, A={w for w in a if X(w) <= c}), r6)
    return by(L.random_var_def, r7)


@theorem(theory='convergence_theorems')
def markov_inequality(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], c: real, s: real):
    "Markov's inequality: the set where |X| is at least c has measure at most the integral of |X| divided by c."
    hx, c0 = given(has_lebesgue_integral(D, m, lambda w: abs(X(w)), s), 0 < c)
    show(({w for w in a if c <= abs(X(w))} in D) & (c * m({w for w in a if c <= abs(X(w))}) <= s))
    h = L.lint_measure(hx)
    d = L.has_lebesgue_integral_def(hx)
    lv: level_sets(D, lambda w: abs(X(w))) = L.conjD1(L.conjD2(d))
    ld: all(implies(0 < c, ({w for w in a if c <= abs(X(w))} in D) & ({w for w in a if abs(X(w)) <= -c} in D)) for c in real) = L.level_sets_def(lv)
    A = {w for w in a if c <= abs(X(w))}
    l1: (A in D) & ({w for w in a if abs(X(w)) <= -c} in D) = by(ld, c0)
    aD: A in D = L.conjD1(l1)
    e0: 0 <= c = linarith(c0)
    ind = L.lebesgue_integral_indicator(h, aD, e0)
    for w in a:
        mc: (w in A) == (c <= abs(X(w))) = L.member_collect
        a0: 0 <= abs(X(w)) = L.real_abs_pos
        if w in A:
            y: w in A
            y1: (c if w in A else 0) == c = L.if_P1(y)
            y2: c <= abs(X(w)) = by(auto, mc, y)
            le: (c if w in A else 0) <= abs(X(w)) = linarith(y1, y2)
        else:
            y: ~(w in A)
            y1: (c if w in A else 0) == 0 = L.if_not_P1(y)
            le: (c if w in A else 0) <= abs(X(w)) = linarith(y1, a0)
    fin: c * m(A) <= s = L.lebesgue_integral_mono(ind, hx, le)
    return L.conjI(aD, fin)


@theorem(theory='convergence_theorems')
def lebesgue_integral_zero_ae(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real]):
    "A nonnegative function has integral zero exactly when it vanishes almost everywhere."
    h, pos, lv = given(is_measure(D, m), all(0 <= X(w) for w in a), all(implies(0 < c, {w for w in a if c <= X(w)} in D) for c in real))
    show(has_lebesgue_integral(D, m, X, 0) == almost_everywhere(D, m, lambda w: X(w) == 0))
    rv = L.ae_levels_rv(h, pos, lv)
    if almost_everywhere(D, m, lambda w: X(w) == 0):
        ae: almost_everywhere(D, m, lambda w: X(w) == 0)
        N, p = choose(L.almost_everywhere_def(ae))
        nD: N in D = L.conjD1(p)
        zn: m(N) == 0 = L.conjD1(L.conjD2(p))
        off = L.conjD2(L.conjD2(p))
        back: has_lebesgue_integral(D, m, X, 0) = L.ae_zero_integral(h, nD, zn, rv, off, W=X)
    if has_lebesgue_integral(D, m, X, 0):
        hx: has_lebesgue_integral(D, m, X, 0)

        def S(n: nat):
            return {w for w in a if 1 / (real(n) + 1) <= X(w)}

        for w in a:
            p0: 0 <= X(w) = pos
            e: abs(X(w)) == X(w) = L.real_abs_pos_eq(p0)
        rf: real(0) == 0 = L.eq_refl
        for w in a:
            p0: 0 <= X(w) = pos
            ea: abs(X(w)) == X(w) = L.real_abs_pos_eq(p0)
            e2: X(w) == abs(X(w)) = linarith(ea)
        ha: has_lebesgue_integral(D, m, lambda w: abs(X(w)), 0) = L.lint_same(hx, e2, rf)
        for n in nat:
            i: 0 < 1 / (real(n) + 1) = L.small_inverse_pos
            sD: S(n) in D = by(lv, i)
            mk = L.markov_inequality(ha, i)
            A = {w for w in a if 1 / (real(n) + 1) <= abs(X(w))}
            for w in a:
                c1: (w in A) == (1 / (real(n) + 1) <= abs(X(w))) = L.member_collect
                c2: (w in S(n)) == (1 / (real(n) + 1) <= X(w)) = L.member_collect
                q: (w in A) == (w in S(n)) = by(c1, c2, e)
            ab: A in D = L.conjD1(mk)
            me = L.measure_eq(ab, q, m=m)
            mm: m(A) == m(S(n)) = L.conjD2(me)
            le: (1 / (real(n) + 1)) * m(A) <= 0 = L.conjD2(mk)
            ge: 0 <= m(A) = L.measure_nonneg(h, ab)
            le2: m(A) * (1 / (real(n) + 1)) <= 0 * (1 / (real(n) + 1)) = by(arith, le)
            m1: m(A) <= 0 = L.real_le_rcancel_imp(i, le2)
            zs: m(S(n)) == 0 = linarith(mm, m1, ge)
        C = {w for w in a if ~(X(w) == 0)}
        for w in a:
            cc: (w in C) == ~(X(w) == 0) = L.member_collect
            if w in C:
                y: w in C
                nz: ~(X(w) == 0) = by(auto, cc, y)
                p0: 0 <= X(w) = pos
                p1: 0 < X(w) = by(arith, p0, nz)
                N0, hN = choose(L.small_inverse(p1))
                y2: N0 <= N0 = linarith
                y3: 1 / (real(N0) + 1) < X(w) = by(hN, y2)
                y4: 1 / (real(N0) + 1) <= X(w) = linarith(y3)
                sn: (w in S(N0)) == (1 / (real(N0) + 1) <= X(w)) = L.member_collect
                inS: w in S(N0) = by(auto, sn, y4)
                ex: any(w in S(n) for n in nat) = by(inS, witness=N0)
            if any(w in S(n) for n in nat):
                ex1: any(w in S(n) for n in nat)
                n, hn = choose(ex1)
                sn: (w in S(n)) == (1 / (real(n) + 1) <= X(w)) = L.member_collect
                x1: 1 / (real(n) + 1) <= X(w) = by(auto, sn, hn)
                i: 0 < 1 / (real(n) + 1) = L.small_inverse_pos
                nz: ~(X(w) == 0) = linarith(x1, i)
                inC: w in C = by(auto, cc, nz)
            same: (w in C) == any(w in S(n) for n in nat) = by(auto, ex, inC)
        u = L.measure_null_union(h, sD, zs, same)
        cD: C in D = L.conjD1(u)
        cz: m(C) == 0 = L.conjD2(u)
        for w in a:
            cc: (w in C) == ~(X(w) == 0) = L.member_collect
            if ~(w in C):
                o: ~(w in C)
                xz: X(w) == 0 = by(auto, cc, o)
            o1: implies(~(w in C), X(w) == 0) = auto
        fwd: almost_everywhere(D, m, lambda w: X(w) == 0) = L.ae_intro(cD, cz, o1, Q=lambda w: X(w) == 0)
    return by(auto, back, fwd)




@theorem(theory='convergence_theorems')
def ae_increasing_le(u: "nat ⇒ real", l: real, k: nat):
    "A term of an increasing convergent sequence is at most its limit."
    inc, lim = given(all(u(n) <= u(Suc(n)) for n in nat), seq_lim(u, l))
    show(u(k) <= l)
    if l < u(k):
        c: l < u(k)
        e0: 0 < u(k) - l = linarith(c)
        N, near = choose(L.seq_lim_near(lim, e0))
        o: N <= N + k = linarith
        near2: abs(u(N + k) - l) < u(k) - l = by(near, o)
        st: u(k) <= u(k + N) = L.increasing_steps(inc, n=k, m=N)
        q: k + N == N + k = linarith
        st2: u(k) <= u(N + k) = by(q, st)
        r: u(k) <= l = by(arith, near2, st2, c)
    else:
        nc: ~(l < u(k))
        r: u(k) <= l = linarith(nc)
    return r


@theorem(theory='convergence_theorems')
def ae_psum_integral(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[nat, a, real], p: Fn[nat, real], k: nat):
    "A finite sum of integrable functions is integrable term by term."
    h, hx = given(is_measure(D, m), all(has_lebesgue_integral(D, m, X(n), p(n)) for n in nat))
    show(has_lebesgue_integral(D, m, lambda w: psum(lambda n: X(n, w), k), psum(p, k)))
    z = L.measure_empty(h)
    e0: 0 <= real(0) = linarith
    ind = L.lebesgue_integral_indicator(h, L.conjD1(z), e0)
    for w in a:
        ne: ~(w in Set[a]()) = L.member_empty
        iz: (real(0) if w in Set[a]() else 0) == real(0) = L.if_not_P1(ne)
        s0: psum(lambda n: X(n, w), 0) == 0 = L.psum_def_1
        e1: (real(0) if w in Set[a]() else 0) == psum(lambda n: X(n, w), 0) = by(iz, s0)
    p0: psum(p, 0) == 0 = L.psum_def_1
    mz: real(0) * m(Set[a]()) == 0 = ring
    e2: real(0) * m(Set[a]()) == psum(p, 0) = by(mz, p0)
    base: has_lebesgue_integral(D, m, lambda w: psum(lambda n: X(n, w), 0), psum(p, 0)) = L.lint_same(ind, e1, e2)
    for j in nat:
        if has_lebesgue_integral(D, m, lambda w: psum(lambda n: X(n, w), j), psum(p, j)):
            ih: has_lebesgue_integral(D, m, lambda w: psum(lambda n: X(n, w), j), psum(p, j))
            hj: has_lebesgue_integral(D, m, X(j), p(j)) = hx
            ad = L.lebesgue_integral_add(ih, hj)
            for w in a:
                e3: psum(lambda n: X(n, w), Suc(j)) == psum(lambda n: X(n, w), j) + X(j, w) = L.psum_def_2
                e4: psum(lambda n: X(n, w), j) + X(j, w) == psum(lambda n: X(n, w), Suc(j)) = by(e3)
            e5: psum(p, Suc(j)) == psum(p, j) + p(j) = L.psum_def_2
            e6: psum(p, j) + p(j) == psum(p, Suc(j)) = by(e5)
            nx: has_lebesgue_integral(D, m, lambda w: psum(lambda n: X(n, w), Suc(j)), psum(p, Suc(j))) = L.lint_same(ad, e4, e6)
        step: implies(has_lebesgue_integral(D, m, lambda w: psum(lambda n: X(n, w), j), psum(p, j)), has_lebesgue_integral(D, m, lambda w: psum(lambda n: X(n, w), Suc(j)), psum(p, Suc(j)))) = nx
    return L.nat_induct(base, step, n=k, P=lambda j: has_lebesgue_integral(D, m, lambda w: psum(lambda n: X(n, w), j), psum(p, j)))


@theorem(theory='convergence_theorems')
def ae_chain_mem(T: Fn[nat, Set[a]], K: nat, n: nat, w: a):
    "An element of a set of an increasing sequence lies in the later ones."
    inc, hK, g = given(all(all(implies(w in T(n), w in T(Suc(n))) for w in a) for n in nat), w in T(K), K <= n)
    show(w in T(n))

    def Q(j: nat):
        return w in T(K + j)

    e: K + 0 == K = linarith
    base: Q(0) = by(e, hK)
    for j in nat:
        if Q(j):
            ih: w in T(K + j)
            nx: w in T(Suc(K + j)) = by(inc, ih)
            q: Suc(K + j) == K + Suc(j) = linarith
            nx2: w in T(K + Suc(j)) = by(q, nx)
        step: implies(Q(j), Q(Suc(j))) = nx2
    fin: Q(n - K) = L.nat_induct(base, step, n=n - K, P=lambda j: w in T(K + j))
    q2: K + (n - K) == n = linarith(g)
    return by(q2, fin)


@theorem(theory='convergence_theorems')
def measure_continuity_increasing(D: Set[Set[a]], m: "'a set ⇒ real", T: Fn[nat, Set[a]], U: Set[a], b: real):
    "The measure of an increasing union is the limit of the measures, when they are bounded."
    h, hT, inc, bd, u = given(is_measure(D, m), all(T(n) in D for n in nat), all(all(implies(w in T(n), w in T(Suc(n))) for w in a) for n in nat),
        all(m(T(n)) <= b for n in nat), all((w in U) == any(w in T(n) for n in nat) for w in a))
    show((U in D) & seq_lim(lambda n: m(T(n)), m(U)))
    V = {w for w in a if any(w in T(n) for n in nat)}
    vD: V in D = L.measure_increasing_union(h, hT, inc, bd)
    for w in a:
        v: (w in V) == any(w in T(n) for n in nat) = L.member_collect
        uw: (w in U) == any(w in T(n) for n in nat) = u
        q: (w in V) == (w in U) = by(v, uw)
    me = L.measure_eq(vD, q, m=m)
    uD: U in D = L.conjD1(me)

    def X(n: nat, w: a):
        return real(1) if w in T(n) else real(0)

    e1: 0 <= real(1) = linarith
    for n in nat:
        tD: T(n) in D = hT
        i0 = L.lebesgue_integral_indicator(h, tD, e1)
        for w in a:
            rf: X(n, w) == X(n, w) = L.eq_refl
        rv: real(1) * m(T(n)) == m(T(n)) = ring
        xi: has_lebesgue_integral(D, m, lambda w: X(n, w), m(T(n))) = L.lint_same(i0, rf, rv)
    for n in nat:
        for w in a:
            if w in T(n):
                y: w in T(n)
                y2: w in T(Suc(n)) = by(inc, y)
                a1: X(n, w) == 1 = L.if_P1(y)
                a2: X(Suc(n), w) == 1 = L.if_P1(y2)
                le: X(n, w) <= X(Suc(n), w) = linarith(a1, a2)
            else:
                y: ~(w in T(n))
                a1: X(n, w) == 0 = L.if_not_P1(y)
                if w in T(Suc(n)):
                    y2: w in T(Suc(n))
                    a2: X(Suc(n), w) == 1 = L.if_P1(y2)
                    le: X(n, w) <= X(Suc(n), w) = linarith(a1, a2)
                else:
                    y2: ~(w in T(Suc(n)))
                    a2: X(Suc(n), w) == 0 = L.if_not_P1(y2)
                    le: X(n, w) <= X(Suc(n), w) = linarith(a1, a2)
    for n in nat:
        x1: has_lebesgue_integral(D, m, lambda w: X(n, w), m(T(n))) = xi
        x2: has_lebesgue_integral(D, m, lambda w: X(Suc(n), w), m(T(Suc(n)))) = xi
        up: m(T(n)) <= m(T(Suc(n))) = L.lebesgue_integral_mono(x1, x2, le)
    l, hl = choose(L.seq_lim_increasing(up, bd, u=lambda n: m(T(n))))
    pl: seq_lim(lambda n: m(T(n)), l) = L.conjD1(hl)

    def Y(w: a):
        return real(1) if w in U else real(0)

    for w in a:
        uw: (w in U) == any(w in T(n) for n in nat) = u
        if w in U:
            y: w in U
            ey: Y(w) == 1 = L.if_P1(y)
            ex: any(w in T(n) for n in nat) = by(uw, y)
            K, hK = choose(ex)
            for n in nat:
                if K <= n:
                    g: K <= n
                    g1: w in T(n) = L.ae_chain_mem(inc, hK, g)
                    ev: X(n, w) == 1 = L.if_P1(g1)
                    ev2: X(n, w) == Y(w) = linarith(ev, ey)
                e: implies(K <= n, X(n, w) == Y(w)) = auto
            lim: seq_lim(lambda n: X(n, w), Y(w)) = L.seq_lim_eventually(e)
        else:
            y: ~(w in U)
            ey: Y(w) == 0 = L.if_not_P1(y)
            for n in nat:
                if w in T(n):
                    wt: w in T(n)
                    ex2: any(w in T(n) for n in nat) = by(wt, witness=n)
                    yes: w in U = by(uw, ex2)
                    f: False = by(taut, yes, y)
                no: ~(w in T(n)) = by(f)
                ev: X(n, w) == 0 = L.if_not_P1(no)
                ev2: X(n, w) == Y(w) = linarith(ev, ey)
                e0: implies(nat(0) <= n, X(n, w) == Y(w)) = auto
            lim: seq_lim(lambda n: X(n, w), Y(w)) = L.seq_lim_eventually(e0)
    iy: has_lebesgue_integral(D, m, lambda w: Y(w), l) = L.lebesgue_integral_monotone(xi, le, lim, pl, X=lambda n: lambda w: X(n, w), p=lambda n: m(T(n)))
    i1 = L.lebesgue_integral_indicator(h, uD, e1)
    for w in a:
        yy: Y(w) == Y(w) = L.eq_refl
    r1: real(1) * m(U) == m(U) = ring
    i2: has_lebesgue_integral(D, m, lambda w: Y(w), m(U)) = L.lint_same(i1, yy, r1)
    q: l == m(U) = L.lebesgue_integral_unique(iy, i2)
    fin: seq_lim(lambda n: m(T(n)), m(U)) = L.seq_lim_value(pl, q)
    return L.conjI(uD, fin)


@theorem(theory='convergence_theorems')
def ae_abs_limit(u: "nat ⇒ real", l: real):
    "The distance of a convergent sequence to its limit goes to zero."
    lim = given(seq_lim(u, l))
    show(seq_lim(lambda n: abs(u(n) - l), 0))
    for e in real:
        if 0 < e:
            pos: 0 < e
            N, near = choose(L.seq_lim_near(lim, pos))
            for n in nat:
                if N <= n:
                    o: N <= n
                    t1: abs(u(n) - l) < e = near
                    a0: 0 <= abs(u(n) - l) = L.real_abs_pos
                    t2: abs(abs(u(n) - l) - 0) < e = by(arith, t1, a0)
            _: any(all(implies(N <= n, abs(abs(u(n) - l) - 0) < e) for n in nat) for N in nat) = by(t2, witness=N)
    return L.seq_lim_def


@theorem(theory='convergence_theorems')
def ae_limit_bound(u: "nat ⇒ real", l: real, b: real):
    "A limit of a sequence bounded in absolute value is at most the bound."
    d, lim = given(all(abs(u(n)) <= b for n in nat), seq_lim(u, l))
    show(l <= b)
    for n in nat:
        x: abs(u(n)) <= b = d
        y: u(n) <= b = by(arith, x)
    return L.seq_lim_le(lim, L.seq_lim_const(c=b), y)


@theorem(theory='convergence_theorems')
def ae_limit_bound_neg(u: "nat ⇒ real", l: real, b: real):
    "A limit of a sequence bounded in absolute value is at least minus the bound."
    d, lim = given(all(abs(u(n)) <= b for n in nat), seq_lim(u, l))
    show(-b <= l)
    for n in nat:
        x: abs(u(n)) <= b = d
        y: -b <= u(n) = by(arith, x)
    return L.seq_lim_le(L.seq_lim_const(c=-b), lim, y)


@theorem(theory='convergence_theorems')
def dominated_convergence_ae(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[nat, a, real], p: Fn[nat, real], Y: Fn[a, real], q: real, Z: Fn[a, real]):
    "Lebesgue's dominated convergence theorem, with the hypotheses almost everywhere (Tao, Theorem 1.4.48)."
    h, hy, d, l, rz = given(all(has_lebesgue_integral(D, m, X(n), p(n)) for n in nat), has_lebesgue_integral(D, m, Y, q),
        all(almost_everywhere(D, m, lambda w: abs(X(n, w)) <= Y(w)) for n in nat),
        almost_everywhere(D, m, lambda w: seq_lim(lambda n: X(n, w), Z(w))),
        random_var(measurable_sets(D), Z))
    show(any(has_lebesgue_integral(D, m, Z, z) and seq_lim(p, z) and any(all(has_lebesgue_integral(D, m, lambda w: abs(X(n, w) - Z(w)), g(n)) for n in nat) and seq_lim(g, 0) for g in coeffs) for z in real))
    ms = L.lint_measure(hy)
    sg = L.sigma_algebra_measurable_sets(ms)
    d1 = L.ae_countable(ms, d, Q=lambda n: lambda w: abs(X(n, w)) <= Y(w))
    d2 = L.ae_and(ms, d1, l, Q=lambda w: all(abs(X(n, w)) <= Y(w) for n in nat), R=lambda w: seq_lim(lambda n: X(n, w), Z(w)))
    N, pn = choose(L.almost_everywhere_def(d2))
    nD: N in D = L.conjD1(pn)
    zn: m(N) == 0 = L.conjD1(L.conjD2(pn))
    off = L.conjD2(L.conjD2(pn))

    def X1(n: nat, w: a):
        return 0 if w in N else X(n, w)

    def Y1(w: a):
        return 0 if w in N else Y(w)

    def Z1(w: a):
        return 0 if w in N else Z(w)

    for n in nat:
        xn: has_lebesgue_integral(D, m, X(n), p(n)) = h
        x1: has_lebesgue_integral(D, m, lambda w: X1(n, w), p(n)) = L.ae_cut(xn, nD, zn, X=X(n))
    y1: has_lebesgue_integral(D, m, lambda w: Y1(w), q) = L.ae_cut(hy, nD, zn)
    for w in a:
        if w in N:
            c: w in N
            for n in nat:
                a1: X1(n, w) == 0 = L.if_P1(c)
                b1: Y1(w) == 0 = L.if_P1(c)
                dom: abs(X1(n, w)) <= Y1(w) = by(arith, a1, b1)
            c1: Z1(w) == 0 = L.if_P1(c)
            k0: seq_lim(lambda n: real(0), 0) = L.seq_lim_const
            for n in nat:
                e1: X1(n, w) == 0 = L.if_P1(c)
                k1: real(0) == X1(n, w) = linarith(e1)
            k2: seq_lim(lambda n: X1(n, w), 0) = L.seq_lim_same(k0, k1)
            lim: seq_lim(lambda n: X1(n, w), Z1(w)) = by(c1, k2)
        else:
            c: ~(w in N)
            o: (all(abs(X(n, w)) <= Y(w) for n in nat)) and (seq_lim(lambda n: X(n, w), Z(w))) = by(off, c)
            od: all(abs(X(n, w)) <= Y(w) for n in nat) = L.conjD1(o)
            ol: seq_lim(lambda n: X(n, w), Z(w)) = L.conjD2(o)
            for n in nat:
                a1: X1(n, w) == X(n, w) = L.if_not_P1(c)
                b1: Y1(w) == Y(w) = L.if_not_P1(c)
                dd: abs(X(n, w)) <= Y(w) = od
                dom: abs(X1(n, w)) <= Y1(w) = by(arith, a1, b1, dd)
            c1: Z1(w) == Z(w) = L.if_not_P1(c)
            for n in nat:
                e1: X1(n, w) == X(n, w) = L.if_not_P1(c)
                k1: X(n, w) == X1(n, w) = linarith(e1)
            k2: seq_lim(lambda n: X1(n, w), Z(w)) = L.seq_lim_same(ol, k1)
            lim: seq_lim(lambda n: X1(n, w), Z1(w)) = by(c1, k2)
    for n in nat:
        for w in a:
            dom2: abs(X1(n, w)) <= Y1(w) = dom
    z, hz = choose(L.lebesgue_integral_dominated_convergence(x1, y1, dom2, lim, X=lambda n: lambda w: X1(n, w), p=p, Y=Y1, Z=Z1))
    iz1: has_lebesgue_integral(D, m, lambda w: Z1(w), z) = L.conjD1(hz)
    pz: seq_lim(p, z) = L.conjD2(hz)
    for w in a:
        if ~(w in N):
            c: ~(w in N)
            e: Z1(w) == Z(w) = L.if_not_P1(c)
        o1: implies(~(w in N), Z1(w) == Z(w)) = auto
    ae1: almost_everywhere(D, m, lambda w: Z1(w) == Z(w)) = L.ae_intro(nD, zn, o1, Q=lambda w: Z1(w) == Z(w))
    iz: has_lebesgue_integral(D, m, Z, z) = L.lebesgue_integral_ae_eq(iz1, rz, ae1)

    def G(n: nat, w: a):
        return abs(X1(n, w) - Z1(w))

    for n in nat:
        x2: has_lebesgue_integral(D, m, lambda w: X1(n, w), p(n)) = x1
        sb = L.lebesgue_integral_sub(x2, iz1)
        ab: any(has_lebesgue_integral(D, m, lambda w: abs(X1(n, w) - Z1(w)), s) and abs(p(n) - z) <= s for s in real) = L.lebesgue_integral_abs(sb)
        s0, hs = choose(ab)
        ex: any(has_lebesgue_integral(D, m, lambda w: G(n, w), s) for s in real) = by(L.conjD1(hs), witness=s0)
    sk: any(all(has_lebesgue_integral(D, m, lambda w: G(n, w), g(n)) for n in nat) for g in coeffs) = by(L.skolem_thm, ex)
    g, hg = choose(sk)
    for w in a:
        zz: Z(w) == Z(w) = L.eq_refl
        for n in nat:
            d0: abs(X1(n, w)) <= Y1(w) = dom
        lw: seq_lim(lambda n: X1(n, w), Z1(w)) = lim
        z1a: Z1(w) <= Y1(w) = L.ae_limit_bound(d0, lw)
        z1b: -Y1(w) <= Z1(w) = L.ae_limit_bound_neg(d0, lw)
        for n in nat:
            d3: abs(X1(n, w)) <= Y1(w) = dom
            gg: G(n, w) == abs(X1(n, w) - Z1(w)) = L.eq_refl
            gd: abs(G(n, w)) <= 2 * Y1(w) = by(arith, d3, z1a, z1b)
        gl0: seq_lim(lambda n: abs(X1(n, w) - Z1(w)), 0) = L.ae_abs_limit(lw)
        for n in nat:
            gr: abs(X1(n, w) - Z1(w)) == G(n, w) = L.eq_refl
        gl: seq_lim(lambda n: G(n, w), 0) = L.seq_lim_same(gl0, gr)
    y2: has_lebesgue_integral(D, m, lambda w: 2 * Y1(w), 2 * q) = L.lebesgue_integral_scale(y1)
    for n in nat:
        for w in a:
            gd2: abs(G(n, w)) <= 2 * Y1(w) = gd
    z0, hz0 = choose(L.lebesgue_integral_dominated_convergence(hg, y2, gd2, gl, X=lambda n: lambda w: G(n, w), p=g, Y=lambda w: 2 * Y1(w), Z=Fn[a, real](lambda w: real(0))))
    i0: has_lebesgue_integral(D, m, lambda w: real(0), z0) = L.conjD1(hz0)
    g0: seq_lim(g, z0) = L.conjD2(hz0)
    s0: has_lebesgue_integral(D, m, lambda w: 0 * Y1(w), 0 * q) = L.lebesgue_integral_scale(y1)
    for w in a:
        e0: 0 * Y1(w) == 0 = ring
    r0: 0 * q == 0 = ring
    s1: has_lebesgue_integral(D, m, lambda w: real(0), 0) = L.lint_same(s0, e0, r0)
    zq: z0 == 0 = L.lebesgue_integral_unique(i0, s1)
    gz: seq_lim(g, 0) = L.seq_lim_value(g0, zq)
    for n in nat:
        gn: has_lebesgue_integral(D, m, lambda w: G(n, w), g(n)) = hg
        xn: has_lebesgue_integral(D, m, X(n), p(n)) = h
        rx = L.random_var_measurable_sets(xn)
        rr: random_var(measurable_sets(D), lambda w: abs(X(n, w) - Z(w))) = L.rv_abs(sg, L.rv_sub(sg, rx, rz))
        for w in a:
            if ~(w in N):
                c: ~(w in N)
                a1: X1(n, w) == X(n, w) = L.if_not_P1(c)
                c1: Z1(w) == Z(w) = L.if_not_P1(c)
                e: G(n, w) == abs(X(n, w) - Z(w)) = by(a1, c1)
            o2: implies(~(w in N), G(n, w) == abs(X(n, w) - Z(w))) = auto
        ae2: almost_everywhere(D, m, lambda w: G(n, w) == abs(X(n, w) - Z(w))) = L.ae_intro(nD, zn, o2, Q=lambda w: G(n, w) == abs(X(n, w) - Z(w)))
        ga: has_lebesgue_integral(D, m, lambda w: abs(X(n, w) - Z(w)), g(n)) = L.lebesgue_integral_ae_eq(gn, rr, ae2)
    both = L.conjI(ga, gz)
    ex2: any(all(has_lebesgue_integral(D, m, lambda w: abs(X(n, w) - Z(w)), g(n)) for n in nat) and seq_lim(g, 0) for g in coeffs) = by(both, witness=g)
    fin = L.conjI(L.conjI(iz, pz), ex2)
    return by(fin, witness=z)


@theorem(theory='convergence_theorems')
def ae_unbounded_null(D: Set[Set[a]], m: "'a set ⇒ real", V: Fn[nat, a, real], v: Fn[nat, real], b: real):
    "An increasing sequence of nonnegative functions with bounded integrals is bounded almost everywhere."
    h, hv, pos, inc, bd = given(is_measure(D, m), all(has_lebesgue_integral(D, m, V(n), v(n)) for n in nat),
        all(all(0 <= V(n, w) for w in a) for n in nat), all(all(V(n, w) <= V(Suc(n), w) for w in a) for n in nat),
        all(v(n) <= b for n in nat))
    show(almost_everywhere(D, m, lambda w: any(all(V(n, w) <= c for n in nat) for c in real)))
    sg = L.sigma_algebra_measurable_sets(h)
    M0 = measurable_sets(D)

    def S(k: nat, n: nat):
        return {w for w in a if real(Suc(k)) <= V(n, w)}

    def E(k: nat):
        return {w for w in a if any(w in S(k, n) for n in nat)}

    for k in nat:
        i: 0 <= real(k) = linarith
        sk: real(Suc(k)) == real(k) + 1 = L.real_of_nat_suc
        ck: 0 < real(Suc(k)) = linarith(sk, i)
        for n in nat:
            vn: has_lebesgue_integral(D, m, V(n), v(n)) = hv
            for w in a:
                p0: 0 <= V(n, w) = pos
                e: abs(V(n, w)) == V(n, w) = L.real_abs_pos_eq(p0)
                e2: V(n, w) == abs(V(n, w)) = linarith(e)
            rf: v(n) == v(n) = L.eq_refl
            va: has_lebesgue_integral(D, m, lambda w: abs(V(n, w)), v(n)) = L.lint_same(vn, e2, rf, X=V(n))
            mk = L.markov_inequality(va, ck)
            A = {w for w in a if real(Suc(k)) <= abs(V(n, w))}
            for w in a:
                c1: (w in A) == (real(Suc(k)) <= abs(V(n, w))) = L.member_collect
                c2: (w in S(k, n)) == (real(Suc(k)) <= V(n, w)) = L.member_collect
                p0: 0 <= V(n, w) = pos
                e: abs(V(n, w)) == V(n, w) = L.real_abs_pos_eq(p0)
                q: (w in A) == (w in S(k, n)) = by(c1, c2, e)
            aD: A in D = L.conjD1(mk)
            me = L.measure_eq(aD, q, m=m)
            sD: S(k, n) in D = L.conjD1(me)
            mm: m(A) == m(S(k, n)) = L.conjD2(me)
            le0: real(Suc(k)) * m(A) <= v(n) = L.conjD2(mk)
            vb: v(n) <= b = bd
            le1: real(Suc(k)) * m(S(k, n)) <= v(n) = by(mm, le0)
            le: real(Suc(k)) * m(S(k, n)) <= b = linarith(le1, vb)
        for n in nat:
            for w in a:
                c2: (w in S(k, n)) == (real(Suc(k)) <= V(n, w)) = L.member_collect
                c3: (w in S(k, Suc(n))) == (real(Suc(k)) <= V(Suc(n), w)) = L.member_collect
                iv: V(n, w) <= V(Suc(n), w) = inc
                if w in S(k, n):
                    y: w in S(k, n)
                    y1: real(Suc(k)) <= V(n, w) = by(auto, c2, y)
                    y2: real(Suc(k)) <= V(Suc(n), w) = linarith(y1, iv)
                    y3: w in S(k, Suc(n)) = by(auto, c3, y2)
                up: implies(w in S(k, n), w in S(k, Suc(n))) = auto
        for n in nat:
            le1: real(Suc(k)) * m(S(k, n)) <= b = le
            le2: m(S(k, n)) * real(Suc(k)) <= (b / real(Suc(k))) * real(Suc(k)) = by(arith, le1, ck)
            mb: m(S(k, n)) <= b / real(Suc(k)) = L.real_le_rcancel_imp(ck, le2)
        for w in a:
            ue: (w in E(k)) == any(w in S(k, n) for n in nat) = L.member_collect
        cont = L.measure_continuity_increasing(h, sD, up, mb, ue)
        eD: E(k) in D = L.conjD1(cont)
        lim: seq_lim(lambda n: m(S(k, n)), m(E(k))) = L.conjD2(cont)
        cst: seq_lim(lambda n: b / real(Suc(k)), b / real(Suc(k))) = L.seq_lim_const
        top: m(E(k)) <= b / real(Suc(k)) = L.seq_lim_le(lim, cst, mb)
        eb: real(Suc(k)) * m(E(k)) <= b = by(arith, top, ck)
    Bad = {w for w in a if all(w in E(k) for k in nat)}
    for k in nat:
        eM: E(k) in M0 = L.measure_measurable_finite(h, eD)
        em: {w for w in a if w in E(k)} in M0 = L.event_member(eM)
    bM0: {w for w in a if all(w in E(k) for k in nat)} in M0 = L.event_all(sg, em)
    bM: Bad in M0 = bM0
    for w in a:
        bc: (w in Bad) == all(w in E(k) for k in nat) = L.member_collect
        if w in Bad:
            y: w in Bad
            al: all(w in E(k) for k in nat) = by(auto, bc, y)
            y0: w in E(0) = al
        sub0: implies(w in Bad, w in E(0)) = auto
    bD: Bad in D = L.measure_measurable_subset(bM, eD(0), sub0)
    for k in nat:
        for w in a:
            bc: (w in Bad) == all(w in E(k) for k in nat) = L.member_collect
            if w in Bad:
                y: w in Bad
                al: all(w in E(k) for k in nat) = by(auto, bc, y)
                yk: w in E(k) = al
            sub: implies(w in Bad, w in E(k)) = auto
        mono: m(Bad) <= m(E(k)) = L.measure_mono(h, bD, eD, sub)
    ge: 0 <= m(Bad) = L.measure_nonneg(h, bD)
    if 0 < m(Bad):
        pm: 0 < m(Bad)
        ar = L.real_arch(pm)
        K, hK = choose(ar(b))
        i: 0 <= real(K) = linarith
        sk: real(Suc(K)) == real(K) + 1 = L.real_of_nat_suc
        c0: 0 <= real(Suc(K)) = linarith(sk, i)
        mo: m(Bad) <= m(E(K)) = mono
        pr: real(Suc(K)) * m(Bad) <= real(Suc(K)) * m(E(K)) = L.real_le_lmul(c0, mo)
        eK: real(Suc(K)) * m(E(K)) <= b = eb
        d1: real(Suc(K)) * m(Bad) == (real(K) + 1) * m(Bad) = by(sk)
        d2: (real(K) + 1) * m(Bad) == real(K) * m(Bad) + m(Bad) = ring
        dist: real(Suc(K)) * m(Bad) == real(K) * m(Bad) + m(Bad) = by(d1, d2)
        r0: m(Bad) <= 0 = by(arith, pr, eK, dist, hK, pm)
    else:
        nn: ~(0 < m(Bad))
        r0: m(Bad) <= 0 = linarith(nn)
    bz: m(Bad) == 0 = linarith(r0, ge)
    for w in a:
        bc: (w in Bad) == all(w in E(k) for k in nat) = L.member_collect
        if ~(w in Bad):
            o: ~(w in Bad)
            ne: ~all(w in E(k) for k in nat) = by(taut, bc, o)
            ex: any(~(w in E(k)) for k in nat) = by(L.not_all, ne)
            k, hk = choose(ex)
            ue: (w in E(k)) == any(w in S(k, n) for n in nat) = L.member_collect
            for n in nat:
                if w in S(k, n):
                    ws: w in S(k, n)
                    ex2: any(w in S(k, n) for n in nat) = by(ws, witness=n)
                    f: False = by(taut, ue, ex2, hk)
                ns: ~(w in S(k, n)) = by(taut, f)
                c2: (w in S(k, n)) == (real(Suc(k)) <= V(n, w)) = L.member_collect
                nl: ~(real(Suc(k)) <= V(n, w)) = by(taut, c2, ns)
                bnd: V(n, w) <= real(Suc(k)) = linarith(nl)
            res: any(all(V(n, w) <= c for n in nat) for c in real) = by(bnd, witness=real(Suc(k)))
        o1: implies(~(w in Bad), any(all(V(n, w) <= c for n in nat) for c in real)) = auto
    return L.ae_intro(bD, bz, o1, Q=lambda w: any(all(V(n, w) <= c for n in nat) for c in real))


@theorem(theory='convergence_theorems')
def lebesgue_integral_beppo_levi(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[nat, a, real], p: Fn[nat, real], b: real):
    "Beppo Levi: an almost everywhere increasing sequence with bounded integrals converges almost everywhere to an integrable function (Tao, Theorem 1.4.43)."
    h, hx, inc, bd = given(is_measure(D, m), all(has_lebesgue_integral(D, m, X(n), p(n)) for n in nat),
        all(almost_everywhere(D, m, lambda w: X(n, w) <= X(Suc(n), w)) for n in nat), all(p(n) <= b for n in nat))
    show(any(has_lebesgue_integral(D, m, Z, z) and almost_everywhere(D, m, lambda w: seq_lim(lambda n: X(n, w), Z(w))) and seq_lim(p, z) for Z in funs for z in real))
    d1 = L.ae_countable(h, inc, Q=lambda n: lambda w: X(n, w) <= X(Suc(n), w))
    N, pn = choose(L.almost_everywhere_def(d1))
    nD: N in D = L.conjD1(pn)
    zn: m(N) == 0 = L.conjD1(L.conjD2(pn))
    off = L.conjD2(L.conjD2(pn))

    def X1(n: nat, w: a):
        return 0 if w in N else X(n, w)

    def V(n: nat, w: a):
        return X1(n, w) - X1(0, w)

    def v(n: nat):
        return p(n) - p(0)

    for n in nat:
        xn: has_lebesgue_integral(D, m, X(n), p(n)) = hx
        x1: has_lebesgue_integral(D, m, lambda w: X1(n, w), p(n)) = L.ae_cut(xn, nD, zn, X=X(n))
    for n in nat:
        for w in a:
            if w in N:
                c: w in N
                a1: X1(n, w) == 0 = L.if_P1(c)
                a2: X1(Suc(n), w) == 0 = L.if_P1(c)
                up: X1(n, w) <= X1(Suc(n), w) = linarith(a1, a2)
            else:
                c: ~(w in N)
                a1: X1(n, w) == X(n, w) = L.if_not_P1(c)
                a2: X1(Suc(n), w) == X(Suc(n), w) = L.if_not_P1(c)
                o: all(X(n, w) <= X(Suc(n), w) for n in nat) = by(off, c)
                st: X(n, w) <= X(Suc(n), w) = o
                up: X1(n, w) <= X1(Suc(n), w) = linarith(a1, a2, st)
    for n in nat:
        x1n: has_lebesgue_integral(D, m, lambda w: X1(n, w), p(n)) = x1
        x10: has_lebesgue_integral(D, m, lambda w: X1(0, w), p(0)) = x1
        sb: has_lebesgue_integral(D, m, lambda w: X1(n, w) - X1(0, w), p(n) - p(0)) = L.lebesgue_integral_sub(x1n, x10)
        for w in a:
            ev: X1(n, w) - X1(0, w) == V(n, w) = ring
        rv: p(n) - p(0) == v(n) = ring
        hv: has_lebesgue_integral(D, m, lambda w: V(n, w), v(n)) = L.lint_same(sb, ev, rv)
        pb: p(n) <= b = bd
        vb: v(n) <= b - p(0) = linarith(pb)
    for w in a:
        for n in nat:
            ui: X1(n, w) <= X1(Suc(n), w) = up
    for n in nat:
        for w in a:
            st0: X1(0, w) <= X1(nat(0) + n, w) = L.increasing_steps(ui(w), u=lambda k: X1(k, w), n=nat(0), m=n)
            q: nat(0) + n == n = linarith
            st: X1(0, w) <= X1(n, w) = by(q, st0)
            vp: 0 <= V(n, w) = linarith(st)
    for n in nat:
        for w in a:
            s: X1(n, w) <= X1(Suc(n), w) = up
            vi: V(n, w) <= V(Suc(n), w) = linarith(s)
    bdd = L.ae_unbounded_null(h, hv, vp, vi, vb, V=lambda n: lambda w: V(n, w), v=v)
    B1, pb = choose(L.almost_everywhere_def(bdd))
    bD: B1 in D = L.conjD1(pb)
    bz: m(B1) == 0 = L.conjD1(L.conjD2(pb))
    boff = L.conjD2(L.conjD2(pb))
    for w in a:
        t1: implies(~(w in N), ~(w in N)) = auto
        t2: implies(~(w in B1), ~(w in B1)) = auto
    k1: almost_everywhere(D, m, lambda w: ~(w in N)) = L.ae_intro(nD, zn, t1, Q=Fn[a, bool](lambda w: ~(w in N)))
    k2: almost_everywhere(D, m, lambda w: ~(w in B1)) = L.ae_intro(bD, bz, t2, Q=Fn[a, bool](lambda w: ~(w in B1)))
    k3 = L.ae_and(h, k1, k2, Q=Fn[a, bool](lambda w: ~(w in N)), R=Fn[a, bool](lambda w: ~(w in B1)))
    N2, p2 = choose(L.almost_everywhere_def(k3))
    cD: N2 in D = L.conjD1(p2)
    cz: m(N2) == 0 = L.conjD1(L.conjD2(p2))
    coff = L.conjD2(L.conjD2(p2))

    def X2(n: nat, w: a):
        return 0 if w in N2 else X(n, w)

    for n in nat:
        xn: has_lebesgue_integral(D, m, X(n), p(n)) = hx
        x2: has_lebesgue_integral(D, m, lambda w: X2(n, w), p(n)) = L.ae_cut(xn, cD, cz, X=X(n))
    for n in nat:
        for w in a:
            if w in N2:
                c: w in N2
                a1: X2(n, w) == 0 = L.if_P1(c)
                a2: X2(Suc(n), w) == 0 = L.if_P1(c)
                up2: X2(n, w) <= X2(Suc(n), w) = linarith(a1, a2)
            else:
                c: ~(w in N2)
                a1: X2(n, w) == X(n, w) = L.if_not_P1(c)
                a2: X2(Suc(n), w) == X(Suc(n), w) = L.if_not_P1(c)
                both: ~(w in N) and ~(w in B1) = by(coff, c)
                nn: ~(w in N) = L.conjD1(both)
                o: all(X(n, w) <= X(Suc(n), w) for n in nat) = by(off, nn)
                st: X(n, w) <= X(Suc(n), w) = o
                up2: X2(n, w) <= X2(Suc(n), w) = linarith(a1, a2, st)
    for w in a:
        if w in N2:
            c: w in N2
            for n in nat:
                a1: X2(n, w) == 0 = L.if_P1(c)
                z1: X2(n, w) <= 0 = linarith(a1)
            cb: any(all(X2(n, w) <= C for n in nat) for C in real) = by(z1, witness=real(0))
        else:
            c: ~(w in N2)
            both: ~(w in N) and ~(w in B1) = by(coff, c)
            nn: ~(w in N) = L.conjD1(both)
            nb: ~(w in B1) = L.conjD2(both)
            vbd: any(all(V(n, w) <= C for n in nat) for C in real) = by(boff, nb)
            C, hC = choose(vbd)
            for n in nat:
                a1: X2(n, w) == X(n, w) = L.if_not_P1(c)
                a2: X1(n, w) == X(n, w) = L.if_not_P1(nn)
                a3: X1(0, w) == X(0, w) = L.if_not_P1(nn)
                vc: V(n, w) <= C = hC
                z1: X2(n, w) <= C + X(0, w) = linarith(a1, a2, a3, vc)
            cb: any(all(X2(n, w) <= C for n in nat) for C in real) = by(z1, witness=C + X(0, w))
    for w in a:
        cb1: any(all(X2(n, w) <= C for n in nat) for C in real) = cb
        C, hC = choose(cb1)
        for n in nat:
            u2: X2(n, w) <= X2(Suc(n), w) = up2
        si = L.seq_lim_increasing(u2, hC, u=lambda n: X2(n, w))
        l, hl = choose(si)
        ex: any(seq_lim(lambda n: X2(n, w), l) for l in real) = by(L.conjD1(hl), witness=l)
    sk: any(all(seq_lim(lambda n: X2(n, w), Z(w)) for w in a) for Z in funs) = by(L.skolem_thm, ex)
    Z, hZ = choose(sk)
    for n in nat:
        q1: has_lebesgue_integral(D, m, lambda w: X2(n, w), p(n)) = x2
        q2: has_lebesgue_integral(D, m, lambda w: X2(Suc(n), w), p(Suc(n))) = x2
        for w in a:
            u2: X2(n, w) <= X2(Suc(n), w) = up2
        pinc: p(n) <= p(Suc(n)) = L.lebesgue_integral_mono(q1, q2, u2)
    z, hz = choose(L.seq_lim_increasing(pinc, bd, u=p))
    pz: seq_lim(p, z) = L.conjD1(hz)
    for n in nat:
        for w in a:
            u3: X2(n, w) <= X2(Suc(n), w) = up2
    for w in a:
        lz: seq_lim(lambda n: X2(n, w), Z(w)) = hZ
    iz: has_lebesgue_integral(D, m, Z, z) = L.lebesgue_integral_monotone(x2, u3, lz, pz, X=lambda n: lambda w: X2(n, w), p=p, Y=Z)
    for w in a:
        if ~(w in N2):
            c: ~(w in N2)
            for n in nat:
                a1: X2(n, w) == X(n, w) = L.if_not_P1(c)
            l2: seq_lim(lambda n: X2(n, w), Z(w)) = hZ
            res: seq_lim(lambda n: X(n, w), Z(w)) = L.seq_lim_same(l2, a1)
        o1: implies(~(w in N2), seq_lim(lambda n: X(n, w), Z(w))) = auto
    ae: almost_everywhere(D, m, lambda w: seq_lim(lambda n: X(n, w), Z(w))) = L.ae_intro(cD, cz, o1, Q=lambda w: seq_lim(lambda n: X(n, w), Z(w)))
    fin = L.conjI(iz, L.conjI(ae, pz))
    ex1: any(has_lebesgue_integral(D, m, Z, z) and almost_everywhere(D, m, lambda w: seq_lim(lambda n: X(n, w), Z(w))) and seq_lim(p, z) for z in real) = by(fin, witness=z)
    return by(ex1, witness=Z)


@theorem(theory='convergence_theorems')
def ae_partial_sums(u: "nat ⇒ real", g: "nat ⇒ real", l: real):
    "A series whose sums of absolute values are bounded converges; its partial sums stay below those."
    hg, lim = given(all(g(k) == psum(lambda n: abs(u(n)), k) for k in nat), seq_lim(g, l))
    show(all((abs(psum(u, k)) <= g(k)) and (g(k) <= l) for k in nat) and any(seq_lim(lambda k: psum(u, k), s) for s in real))
    for n in nat:
        a0: 0 <= abs(u(n)) = L.real_abs_pos
    for k in nat:
        g1: g(k) == psum(lambda n: abs(u(n)), k) = hg
        g2: g(Suc(k)) == psum(lambda n: abs(u(n)), Suc(k)) = hg
        s: psum(lambda n: abs(u(n)), Suc(k)) == psum(lambda n: abs(u(n)), k) + abs(u(k)) = L.psum_def_2
        gi: g(k) <= g(Suc(k)) = by(arith, g1, g2, s, a0(k))
    for k in nat:
        le: g(k) <= l = L.ae_increasing_le(gi, lim)
    for n in nat:
        up: u(n) <= abs(u(n)) = by(arith)
        dn: -1 * u(n) <= abs(u(n)) = by(arith)
    for k in nat:
        g1: g(k) == psum(lambda n: abs(u(n)), k) = hg
        m1: psum(u, k) <= psum(lambda n: abs(u(n)), k) = L.psum_mono(up)
        m2: psum(lambda n: -1 * u(n), k) <= psum(lambda n: abs(u(n)), k) = L.psum_mono(dn)
        sc: psum(lambda n: -1 * u(n), k) == -1 * psum(u, k) = L.psum_scale
        ab: abs(psum(u, k)) <= g(k) = by(arith, g1, m1, m2, sc)
        both = L.conjI(ab, le)

    def P(k: nat):
        return psum(u, k) + g(k)

    for k in nat:
        g1: g(k) == psum(lambda n: abs(u(n)), k) = hg
        g2: g(Suc(k)) == psum(lambda n: abs(u(n)), Suc(k)) = hg
        s: psum(lambda n: abs(u(n)), Suc(k)) == psum(lambda n: abs(u(n)), k) + abs(u(k)) = L.psum_def_2
        t: psum(u, Suc(k)) == psum(u, k) + u(k) = L.psum_def_2
        v: -u(k) <= abs(u(k)) = by(arith)
        pi: P(k) <= P(Suc(k)) = by(arith, g1, g2, s, t, v)
    for k in nat:
        l1: g(k) <= l = le
        a1: abs(psum(u, k)) <= g(k) = ab
        pb: P(k) <= 2 * l = by(arith, l1, a1)
    pl, hp = choose(L.seq_lim_increasing(pi, pb, u=lambda k: P(k)))
    lp: seq_lim(lambda k: P(k), pl) = L.conjD1(hp)
    ng: seq_lim(lambda k: -1 * g(k), -1 * l) = L.seq_lim_scale(lim)
    ad: seq_lim(lambda k: P(k) + -1 * g(k), pl + -1 * l) = L.seq_lim_add(lp, ng)
    for k in nat:
        e: P(k) + -1 * g(k) == psum(u, k) = by(arith)
    cv: seq_lim(lambda k: psum(u, k), pl + -1 * l) = L.seq_lim_same(ad, e)
    ex: any(seq_lim(lambda k: psum(u, k), s) for s in real) = by(cv, witness=pl + -1 * l)
    return L.conjI(both, ex)


@theorem(theory='convergence_theorems')
def lebesgue_integral_series(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[nat, a, real], p: Fn[nat, real], q: Fn[nat, real], b: real):
    "A series of functions whose integrals of absolute values have bounded sums converges absolutely almost everywhere and is integrated term by term (Tao, Corollary 1.4.45)."
    h, hx, hq, bd = given(is_measure(D, m), all(has_lebesgue_integral(D, m, X(n), p(n)) for n in nat),
        all(has_lebesgue_integral(D, m, lambda w: abs(X(n, w)), q(n)) for n in nat), all(psum(q, k) <= b for k in nat))
    show(any(has_lebesgue_integral(D, m, Z, z) and almost_everywhere(D, m, lambda w: seq_lim(lambda k: psum(lambda n: X(n, w), k), Z(w)) and any(all(psum(lambda n: abs(X(n, w)), k) <= c for k in nat) for c in real)) and seq_lim(lambda k: psum(p, k), z) for Z in funs for z in real))
    sg = L.sigma_algebra_measurable_sets(h)

    def G(k: nat, w: a):
        return psum(lambda n: abs(X(n, w)), k)

    def S(k: nat, w: a):
        return psum(lambda n: X(n, w), k)

    for k in nat:
        ig: has_lebesgue_integral(D, m, lambda w: G(k, w), psum(q, k)) = L.ae_psum_integral(h, hq, X=lambda n: lambda w: abs(X(n, w)), p=q, k=k)
        is_: has_lebesgue_integral(D, m, lambda w: S(k, w), psum(p, k)) = L.ae_psum_integral(h, hx, X=X, p=p, k=k)
    for k in nat:
        for w in a:
            s: G(Suc(k), w) == G(k, w) + abs(X(k, w)) = L.psum_def_2
            a0: 0 <= abs(X(k, w)) = L.real_abs_pos
            gi: G(k, w) <= G(Suc(k), w) = linarith(s, a0)
        gae: almost_everywhere(D, m, lambda w: G(k, w) <= G(Suc(k), w)) = L.ae_all(h, gi, Q=lambda w: G(k, w) <= G(Suc(k), w))
    bl = L.lebesgue_integral_beppo_levi(h, ig, gae, bd, X=lambda k: lambda w: G(k, w), p=lambda k: psum(q, k))
    H, bl1 = choose(bl)
    hh, bl2 = choose(bl1)
    iH: has_lebesgue_integral(D, m, H, hh) = L.conjD1(bl2)
    aH: almost_everywhere(D, m, lambda w: seq_lim(lambda k: G(k, w), H(w))) = L.conjD1(L.conjD2(bl2))
    N, pn = choose(L.almost_everywhere_def(aH))
    nD: N in D = L.conjD1(pn)
    zn: m(N) == 0 = L.conjD1(L.conjD2(pn))
    off = L.conjD2(L.conjD2(pn))

    def S1(k: nat, w: a):
        return 0 if w in N else S(k, w)

    for w in a:
        if w in N:
            c: w in N
            for k in nat:
                e1: S1(k, w) == 0 = L.if_P1(c)
                e2: real(0) == S1(k, w) = linarith(e1)
            k0: seq_lim(lambda k: real(0), 0) = L.seq_lim_const
            c1: seq_lim(lambda k: S1(k, w), 0) = L.seq_lim_same(k0, e2)
            ex1: any(seq_lim(lambda k: S1(k, w), s) for s in real) = by(c1, witness=real(0))
        else:
            c: ~(w in N)
            lw: seq_lim(lambda k: G(k, w), H(w)) = by(off, c)
            for k in nat:
                ge: G(k, w) == psum(lambda n: abs(X(n, w)), k) = L.eq_refl
            ps = L.ae_partial_sums(ge, lw, u=lambda n: X(n, w), g=lambda k: G(k, w))
            for k in nat:
                allk = L.conjD1(ps)
                f: (abs(S(k, w)) <= G(k, w)) and (G(k, w) <= H(w)) = allk(k)
                f1: abs(S(k, w)) <= H(w) = by(arith, L.conjD1(f), L.conjD2(f))
                f2: G(k, w) <= H(w) = L.conjD2(f)
            cv: any(seq_lim(lambda k: psum(lambda n: X(n, w), k), s) for s in real) = L.conjD2(ps)
            s0, hs = choose(cv)
            for k in nat:
                e1: S1(k, w) == S(k, w) = L.if_not_P1(c)
                e2: S(k, w) == S1(k, w) = linarith(e1)
            c1: seq_lim(lambda k: S1(k, w), s0) = L.seq_lim_same(hs, e2)
            ex1: any(seq_lim(lambda k: S1(k, w), s) for s in real) = by(c1, witness=s0)
    sk: any(all(seq_lim(lambda k: S1(k, w), Z(w)) for w in a) for Z in funs) = by(L.skolem_thm, ex1)
    Z, hZ = choose(sk)
    for k in nat:
        s1i: has_lebesgue_integral(D, m, lambda w: S1(k, w), psum(p, k)) = L.ae_cut(is_(k), nD, zn, X=lambda w: S(k, w))
        rs: random_var(measurable_sets(D), lambda w: S1(k, w)) = L.random_var_measurable_sets(s1i)
    for w in a:
        lz: seq_lim(lambda k: S1(k, w), Z(w)) = hZ
    rz: random_var(measurable_sets(D), Z) = L.rv_limit(sg, rs, lz, X=lambda k: lambda w: S1(k, w), Y=Z)
    for w in a:
        if ~(w in N):
            c: ~(w in N)
            lw: seq_lim(lambda k: G(k, w), H(w)) = by(off, c)
            for k in nat:
                ge: G(k, w) == psum(lambda n: abs(X(n, w)), k) = L.eq_refl
            ps = L.ae_partial_sums(ge, lw, u=lambda n: X(n, w), g=lambda k: G(k, w))
            for k in nat:
                allk = L.conjD1(ps)
                f: (abs(S(k, w)) <= G(k, w)) and (G(k, w) <= H(w)) = allk(k)
                f1: abs(S(k, w)) <= H(w) = by(arith, L.conjD1(f), L.conjD2(f))
                f2: psum(lambda n: abs(X(n, w)), k) <= H(w) = L.conjD2(f)
                e1: S1(k, w) == S(k, w) = L.if_not_P1(c)
            lz1: seq_lim(lambda k: S1(k, w), Z(w)) = hZ
            sz: seq_lim(lambda k: S(k, w), Z(w)) = L.seq_lim_same(lz1, e1)
            bnd: any(all(psum(lambda n: abs(X(n, w)), k) <= c for k in nat) for c in real) = by(f2, witness=H(w))
            res: seq_lim(lambda k: psum(lambda n: X(n, w), k), Z(w)) and any(all(psum(lambda n: abs(X(n, w)), k) <= c for k in nat) for c in real) = L.conjI(sz, bnd)
    for k in nat:
        for w in a:
            if ~(w in N):
                c: ~(w in N)
                lw: seq_lim(lambda k: G(k, w), H(w)) = by(off, c)
                for k in nat:
                    ge: G(k, w) == psum(lambda n: abs(X(n, w)), k) = L.eq_refl
                ps = L.ae_partial_sums(ge, lw, u=lambda n: X(n, w), g=lambda k: G(k, w))
                allk = L.conjD1(ps)
                f: (abs(S(k, w)) <= G(k, w)) and (G(k, w) <= H(w)) = allk(k)
                f3: abs(S(k, w)) <= H(w) = by(arith, L.conjD1(f), L.conjD2(f))
            o1: implies(~(w in N), abs(S(k, w)) <= H(w)) = auto
        dk: almost_everywhere(D, m, lambda w: abs(S(k, w)) <= H(w)) = L.ae_intro(nD, zn, o1, Q=lambda w: abs(S(k, w)) <= H(w))
    sae: almost_everywhere(D, m, lambda w: seq_lim(lambda k: S(k, w), Z(w))) = L.ae_intro(nD, zn, sz, Q=lambda w: seq_lim(lambda k: S(k, w), Z(w)))
    both: almost_everywhere(D, m, lambda w: seq_lim(lambda k: psum(lambda n: X(n, w), k), Z(w)) and any(all(psum(lambda n: abs(X(n, w)), k) <= c for k in nat) for c in real)) = L.ae_intro(nD, zn, res, Q=lambda w: seq_lim(lambda k: psum(lambda n: X(n, w), k), Z(w)) and any(all(psum(lambda n: abs(X(n, w)), k) <= c for k in nat) for c in real))
    dc = L.dominated_convergence_ae(is_, iH, dk, sae, rz, X=lambda k: lambda w: S(k, w), p=lambda k: psum(p, k))
    z, hz = choose(dc)
    iz: has_lebesgue_integral(D, m, Z, z) = L.conjD1(hz)
    pz: seq_lim(lambda k: psum(p, k), z) = L.conjD1(L.conjD2(hz))
    fin = L.conjI(iz, L.conjI(both, pz))
    ex1b: any(has_lebesgue_integral(D, m, Z, z) and almost_everywhere(D, m, lambda w: seq_lim(lambda k: psum(lambda n: X(n, w), k), Z(w)) and any(all(psum(lambda n: abs(X(n, w)), k) <= c for k in nat) for c in real)) and seq_lim(lambda k: psum(p, k), z) for z in real) = by(fin, witness=z)
    return by(ex1b, witness=Z)


@theorem(theory='convergence_theorems')
def ae_cut_rv(M: Set[Set[a]], N: Set[a], Z: Fn[a, real]):
    "Setting a measurable function to zero on a measurable set keeps it measurable."
    sg, nM, rz = given(sigma_algebra(M), N in M, random_var(M, Z))
    show(random_var(M, lambda w: 0 if w in N else Z(w)))

    def V(w: a):
        return Z(w) if w in N else 0

    def C(w: a):
        return 0 if w in N else Z(w)

    r1: random_var(M, lambda w: V(w)) = L.rv_restrict(sg, nM, rz)
    r2: random_var(M, lambda w: Z(w) - V(w)) = L.rv_sub(sg, rz, r1)
    for w in a:
        if w in N:
            y: w in N
            e1: V(w) == Z(w) = L.if_P1(y)
            e2: C(w) == 0 = L.if_P1(y)
            q: Z(w) - V(w) == C(w) = linarith(e1, e2)
        else:
            y: ~(w in N)
            e1: V(w) == 0 = L.if_not_P1(y)
            e2: C(w) == Z(w) = L.if_not_P1(y)
            q: Z(w) - V(w) == C(w) = linarith(e1, e2)
    return L.rv_same(r2, q)


@theorem(theory='convergence_theorems')
def ae_le_of_eps(a: real, b: real):
    "A number at most b plus every positive number is at most b."
    e_hyp = given(all(implies(0 < e, a <= b + e) for e in real))
    show(a <= b)
    if b < a:
        c: b < a
        p: 0 < (a - b) / 2 = linarith(c)
        x: a <= b + (a - b) / 2 = by(e_hyp, p)
        r: a <= b = linarith(x, c)
    else:
        nc: ~(b < a)
        r: a <= b = linarith(nc)
    return r


@theorem(theory='convergence_theorems')
def ae_tail_inf(u: "nat ⇒ real", n: nat):
    "A sequence of nonnegative numbers has a greatest lower bound from each index on."
    pos = given(all(0 <= u(k) for k in nat))
    show(any(all(implies(n <= k, y <= u(k)) for k in nat) and all(implies(all(implies(n <= k, c <= u(k)) for k in nat), c <= y) for c in real) for y in real))
    for k in nat:
        a0: 0 <= u(k) = pos
        ng: -u(k) <= 0 = linarith(a0)
    ex = L.tail_sup(ng, v=lambda k: -u(k), n=n, b=real(0))
    s, hs = choose(ex)
    up = L.conjD1(hs)
    least = L.conjD2(hs)
    for k in nat:
        if n <= k:
            o: n <= k
            x: -u(k) <= s = by(up, o)
            y: -s <= u(k) = linarith(x)
        z: implies(n <= k, -s <= u(k)) = auto
    for c in real:
        if all(implies(n <= k, c <= u(k)) for k in nat):
            lb: all(implies(n <= k, c <= u(k)) for k in nat)
            for k in nat:
                if n <= k:
                    o: n <= k
                    x: c <= u(k) = by(lb, o)
                    y: -u(k) <= -c = linarith(x)
                w: implies(n <= k, -u(k) <= -c) = auto
            v: s <= -c = by(least, w)
            r: c <= -s = linarith(v)
        g: implies(all(implies(n <= k, c <= u(k)) for k in nat), c <= -s) = auto
    both = L.conjI(z, g)
    return by(both, witness=-s)


@theorem(theory='convergence_theorems')
def fatou(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[nat, a, real], p: Fn[nat, real], Z: Fn[a, real], c: real):
    "Fatou's lemma: a measurable function below the lower limit of nonnegative integrable functions is integrable, with integral at most the lower limit of the integrals (Tao, Corollary 1.4.47)."
    h, hx, hpos, rz, zpos, low, often = given(is_measure(D, m), all(has_lebesgue_integral(D, m, X(n), p(n)) for n in nat),
        all(almost_everywhere(D, m, lambda w: 0 <= X(n, w)) for n in nat),
        random_var(measurable_sets(D), Z), almost_everywhere(D, m, lambda w: 0 <= Z(w)),
        almost_everywhere(D, m, lambda w: all(implies(0 < e, any(all(implies(K <= n, Z(w) - e <= X(n, w)) for n in nat) for K in nat)) for e in real)),
        all(implies(c < d, all(any((K <= n) and (p(n) <= d) for n in nat) for K in nat)) for d in real))
    show(any(has_lebesgue_integral(D, m, Z, z) and (z <= c) for z in real))
    sg = L.sigma_algebra_measurable_sets(h)
    d1 = L.ae_countable(h, hpos, Q=lambda n: lambda w: 0 <= X(n, w))
    d2 = L.ae_and(h, d1, zpos, Q=lambda w: all(0 <= X(n, w) for n in nat), R=lambda w: 0 <= Z(w))
    d3 = L.ae_and(h, d2, low, Q=lambda w: all(0 <= X(n, w) for n in nat) and (0 <= Z(w)), R=lambda w: all(implies(0 < e, any(all(implies(K <= n, Z(w) - e <= X(n, w)) for n in nat) for K in nat)) for e in real))
    N, pn = choose(L.almost_everywhere_def(d3))
    nD: N in D = L.conjD1(pn)
    zn: m(N) == 0 = L.conjD1(L.conjD2(pn))
    off = L.conjD2(L.conjD2(pn))
    nM: N in measurable_sets(D) = L.measure_measurable_finite(h, nD)

    def X1(n: nat, w: a):
        return 0 if w in N else X(n, w)

    for n in nat:
        xn: has_lebesgue_integral(D, m, X(n), p(n)) = hx
        x1: has_lebesgue_integral(D, m, lambda w: X1(n, w), p(n)) = L.ae_cut(xn, nD, zn, X=X(n))
    for w in a:
        if w in N:
            cn: w in N
            for n in nat:
                a1: X1(n, w) == 0 = L.if_P1(cn)
                p1: 0 <= X1(n, w) = linarith(a1)
        else:
            cn: ~(w in N)
            o: (all(0 <= X(n, w) for n in nat) and (0 <= Z(w))) and all(implies(0 < e, any(all(implies(K <= n, Z(w) - e <= X(n, w)) for n in nat) for K in nat)) for e in real) = by(off, cn)
            ox: all(0 <= X(n, w) for n in nat) = L.conjD1(L.conjD1(o))
            for n in nat:
                a1: X1(n, w) == X(n, w) = L.if_not_P1(cn)
                a2: 0 <= X(n, w) = ox
                p1: 0 <= X1(n, w) = linarith(a1, a2)
    for w in a:
        for n in nat:
            pw: 0 <= X1(n, w) = p1
    for n in nat:
        for w in a:
            pw2: all(0 <= X1(k, w) for k in nat) = pw(w)
            ti: any(all(implies(n <= k, y <= X1(k, w)) for k in nat) and all(implies(all(implies(n <= k, c <= X1(k, w)) for k in nat), c <= y) for c in real) for y in real) = L.ae_tail_inf(pw2, u=lambda k: X1(k, w), n=n)
        s1: any(all(all(implies(n <= k, V(w) <= X1(k, w)) for k in nat) and all(implies(all(implies(n <= k, c <= X1(k, w)) for k in nat), c <= V(w)) for c in real) for w in a) for V in funs) = by(L.skolem_thm, ti)
    s2: any(all(all(all(implies(n <= k, W(n, w) <= X1(k, w)) for k in nat) and all(implies(all(implies(n <= k, c <= X1(k, w)) for k in nat), c <= W(n, w)) for c in real) for w in a) for n in nat) for W in processes) = by(L.skolem_thm, s1)
    W, hw = choose(s2)
    for n in nat:
        for w in a:
            b0: all(implies(n <= k, W(n, w) <= X1(k, w)) for k in nat) and all(implies(all(implies(n <= k, c <= X1(k, w)) for k in nat), c <= W(n, w)) for c in real) = hw
            low1 = L.conjD1(b0)
            great = L.conjD2(b0)
    for n in nat:
        for w in a:
            o: n <= n = linarith
            below: W(n, w) <= X1(n, w) = by(low1, o)
            for k in nat:
                if n <= k:
                    o1: n <= k
                    pk: 0 <= X1(k, w) = pw
                z0: implies(n <= k, 0 <= X1(k, w)) = auto
            gg: all(implies(all(implies(n <= k, c <= X1(k, w)) for k in nat), c <= W(n, w)) for c in real) = great(n, w)
            wpos: 0 <= W(n, w) = by(gg, z0)
            for k in nat:
                if Suc(n) <= k:
                    o2: Suc(n) <= k
                    o3: n <= k = linarith(o2)
                    lowk_a: all(implies(n <= k, W(n, w) <= X1(k, w)) for k in nat) = low1(n, w)
                    l1: W(n, w) <= X1(k, w) = by(lowk_a, o3)
                z1: implies(Suc(n) <= k, W(n, w) <= X1(k, w)) = auto
    for n in nat:
        for w in a:
            gs: all(implies(all(implies(Suc(n) <= k, c <= X1(k, w)) for k in nat), c <= W(Suc(n), w)) for c in real) = great(Suc(n), w)
            winc: W(n, w) <= W(Suc(n), w) = by(gs, z1)
    for n in nat:
        for e in real:
            for k in nat:
                xk: has_lebesgue_integral(D, m, lambda w: X1(k, w), p(k)) = x1
                rk: random_var(measurable_sets(D), lambda w: X1(k, w)) = L.random_var_measurable_sets(xk)
                nrk: random_var(measurable_sets(D), lambda w: -X1(k, w)) = L.rv_neg(sg, rk)
                e0: {w for w in a if -X1(k, w) <= e} in measurable_sets(D) = L.rv_le(nrk)
                c0: {w for w in a if ~(n <= k)} in measurable_sets(D) = L.event_const(sg)
                e1: {w for w in a if ~(n <= k) or -X1(k, w) <= e} in measurable_sets(D) = L.event_or(sg, c0, e0)
            e2: {w for w in a if all(~(n <= k) or -X1(k, w) <= e for k in nat)} in measurable_sets(D) = L.event_all(sg, e1)
            for w in a:
                if all(~(n <= k) or -X1(k, w) <= e for k in nat):
                    al: all(~(n <= k) or -X1(k, w) <= e for k in nat)
                    for k in nat:
                        if n <= k:
                            o: n <= k
                            a1: ~(n <= k) or -X1(k, w) <= e = al
                            a2: -X1(k, w) <= e = by(auto, a1, o)
                            a3: -e <= X1(k, w) = linarith(a2)
                        a4: implies(n <= k, -e <= X1(k, w)) = auto
                    gr: all(implies(all(implies(n <= k, c <= X1(k, w)) for k in nat), c <= W(n, w)) for c in real) = great(n, w)
                    g2: -e <= W(n, w) = by(gr, a4)
                    one: -W(n, w) <= e = linarith(g2)
                if -W(n, w) <= e:
                    le: -W(n, w) <= e
                    for k in nat:
                        if n <= k:
                            o: n <= k
                            lowk_b: all(implies(n <= k, W(n, w) <= X1(k, w)) for k in nat) = low1(n, w)
                            lw: W(n, w) <= X1(k, w) = by(lowk_b, o)
                            b6: -X1(k, w) <= e = linarith(lw, le)
                        b7: ~(n <= k) or -X1(k, w) <= e = auto
                    two: all(~(n <= k) or -X1(k, w) <= e for k in nat) = b7
                j: all(~(n <= k) or -X1(k, w) <= e for k in nat) == (-W(n, w) <= e) = L.iffI
            f: {w for w in a if -W(n, w) <= e} in measurable_sets(D) = L.event_same(e2, j)
        nw: random_var(measurable_sets(D), lambda w: -W(n, w)) = L.random_var_def
    for n in nat:
        nw1: random_var(measurable_sets(D), lambda w: -W(n, w)) = nw
        nw2: random_var(measurable_sets(D), lambda w: -(-W(n, w))) = L.rv_neg(sg, nw1)
        for w in a:
            dn: -(-W(n, w)) == W(n, w) = ring
        wr: random_var(measurable_sets(D), lambda w: W(n, w)) = L.rv_same(nw2, dn)
    for n in nat:
        xn: has_lebesgue_integral(D, m, lambda w: X1(n, w), p(n)) = x1
        for w in a:
            wp: 0 <= W(n, w) = wpos
            bl1: W(n, w) <= X1(n, w) = below
            lo: -X1(n, w) <= W(n, w) = linarith(wp, bl1)
        we: any(has_lebesgue_integral(D, m, lambda w: W(n, w), r) for r in real) = L.lebesgue_integral_dominated(xn, wr, lo, bl1)
    rs: any(all(has_lebesgue_integral(D, m, lambda w: W(n, w), r(n)) for n in nat) for r in coeffs) = by(L.skolem_thm, we)
    r, hr = choose(rs)
    for n in nat:
        rn: has_lebesgue_integral(D, m, lambda w: W(n, w), r(n)) = hr
        if c < r(n):
            gt: c < r(n)
            d1c: c < (c + r(n)) / 2 = linarith(gt)
            d2c: (c + r(n)) / 2 < r(n) = linarith(gt)
            oK: all(any((K <= k) and (p(k) <= (c + r(n)) / 2) for k in nat) for K in nat) = by(often, d1c)
            ex: any((n <= k) and (p(k) <= (c + r(n)) / 2) for k in nat) = oK(n)
            k, hk = choose(ex)
            nk: n <= k = L.conjD1(hk)
            pk: p(k) <= (c + r(n)) / 2 = L.conjD2(hk)
            xk: has_lebesgue_integral(D, m, lambda w: X1(k, w), p(k)) = x1
            for w in a:
                lowk_c: all(implies(n <= k, W(n, w) <= X1(k, w)) for k in nat) = low1(n, w)
                wx: W(n, w) <= X1(k, w) = by(lowk_c, nk)
            rp: r(n) <= p(k) = L.lebesgue_integral_mono(rn, xk, wx)
            rb: r(n) <= c = by(arith, rp, pk, d2c, gt)
        else:
            ng: ~(c < r(n))
            rb: r(n) <= c = linarith(ng)
    for n in nat:
        rn: has_lebesgue_integral(D, m, lambda w: W(n, w), r(n)) = hr
        for w in a:
            wi: W(n, w) <= W(Suc(n), w) = winc
        wae: almost_everywhere(D, m, lambda w: W(n, w) <= W(Suc(n), w)) = L.ae_all(h, wi, Q=lambda w: W(n, w) <= W(Suc(n), w))
    bl = L.lebesgue_integral_beppo_levi(h, hr, wae, rb, X=lambda n: lambda w: W(n, w), p=r)
    H, bl1 = choose(bl)
    hh, bl2 = choose(bl1)
    iH: has_lebesgue_integral(D, m, H, hh) = L.conjD1(bl2)
    aH: almost_everywhere(D, m, lambda w: seq_lim(lambda n: W(n, w), H(w))) = L.conjD1(L.conjD2(bl2))
    rl: seq_lim(r, hh) = L.conjD2(L.conjD2(bl2))
    cst: seq_lim(lambda n: c, c) = L.seq_lim_const
    hc: hh <= c = L.seq_lim_le(rl, cst, rb)
    M0, pm = choose(L.almost_everywhere_def(aH))
    mD: M0 in D = L.conjD1(pm)
    mz: m(M0) == 0 = L.conjD1(L.conjD2(pm))
    moff = L.conjD2(L.conjD2(pm))
    for w in a:
        t1: implies(~(w in N), ~(w in N)) = auto
        t2: implies(~(w in M0), ~(w in M0)) = auto
    k1: almost_everywhere(D, m, lambda w: ~(w in N)) = L.ae_intro(nD, zn, t1, Q=Fn[a, bool](lambda w: ~(w in N)))
    k2: almost_everywhere(D, m, lambda w: ~(w in M0)) = L.ae_intro(mD, mz, t2, Q=Fn[a, bool](lambda w: ~(w in M0)))
    k3 = L.ae_and(h, k1, k2, Q=Fn[a, bool](lambda w: ~(w in N)), R=Fn[a, bool](lambda w: ~(w in M0)))
    N2, p2 = choose(L.almost_everywhere_def(k3))
    cD: N2 in D = L.conjD1(p2)
    cz: m(N2) == 0 = L.conjD1(L.conjD2(p2))
    coff = L.conjD2(L.conjD2(p2))
    cM: N2 in measurable_sets(D) = L.measure_measurable_finite(h, cD)

    def Z2(w: a):
        return 0 if w in N2 else Z(w)

    def H2(w: a):
        return 0 if w in N2 else H(w)

    iH2: has_lebesgue_integral(D, m, lambda w: H2(w), hh) = L.ae_cut(iH, cD, cz, X=H)
    for w in a:
        if w in N2:
            cn: w in N2
            z1: Z2(w) == 0 = L.if_P1(cn)
            h1: H2(w) == 0 = L.if_P1(cn)
            u1: Z2(w) <= H2(w) = linarith(z1, h1)
            u2: -H2(w) <= Z2(w) = linarith(z1, h1)
        else:
            cn: ~(w in N2)
            both: ~(w in N) and ~(w in M0) = by(coff, cn)
            nn: ~(w in N) = L.conjD1(both)
            nm: ~(w in M0) = L.conjD2(both)
            o: (all(0 <= X(n, w) for n in nat) and (0 <= Z(w))) and all(implies(0 < e, any(all(implies(K <= n, Z(w) - e <= X(n, w)) for n in nat) for K in nat)) for e in real) = by(off, nn)
            zp: 0 <= Z(w) = L.conjD2(L.conjD1(o))
            ol = L.conjD2(o)
            lim: seq_lim(lambda n: W(n, w), H(w)) = by(moff, nm)
            for n in nat:
                wi: W(n, w) <= W(Suc(n), w) = winc
            for n in nat:
                wh: W(n, w) <= H(w) = L.ae_increasing_le(wi, lim, u=lambda n: W(n, w), l=H(w), k=n)
            for e in real:
                if 0 < e:
                    pos: 0 < e
                    exk: any(all(implies(K <= n, Z(w) - e <= X(n, w)) for n in nat) for K in nat) = by(ol, pos)
                    K, hK = choose(exk)
                    for k in nat:
                        if K <= k:
                            o: K <= k
                            t1: Z(w) - e <= X(k, w) = by(hK, o)
                            a1: X1(k, w) == X(k, w) = L.if_not_P1(nn)
                            t2: Z(w) - e <= X1(k, w) = linarith(t1, a1)
                        t3: implies(K <= k, Z(w) - e <= X1(k, w)) = auto
                    gr: all(implies(all(implies(K <= k, c <= X1(k, w)) for k in nat), c <= W(K, w)) for c in real) = great(K, w)
                    t4: Z(w) - e <= W(K, w) = by(gr, t3)
                    t5: W(K, w) <= H(w) = wh(K)
                    t6: Z(w) <= H(w) + e = linarith(t4, t5)
                t7: implies(0 < e, Z(w) <= H(w) + e) = auto
            zh: Z(w) <= H(w) = L.ae_le_of_eps(t7, a=Z(w), b=H(w))
            hp: 0 <= H(w) = linarith(wh(0), wpos(0, w))
            z1: Z2(w) == Z(w) = L.if_not_P1(cn)
            h1: H2(w) == H(w) = L.if_not_P1(cn)
            u1: Z2(w) <= H2(w) = linarith(z1, h1, zh)
            u2: -H2(w) <= Z2(w) = linarith(z1, h1, zp, hp)
    nzr: random_var(measurable_sets(D), lambda w: Z2(w)) = L.ae_cut_rv(sg, cM, rz)
    dm = L.lebesgue_integral_dominated(iH2, nzr, u2, u1)
    z, iz2 = choose(dm)
    for w in a:
        if ~(w in N2):
            cn: ~(w in N2)
            e: Z2(w) == Z(w) = L.if_not_P1(cn)
        o2: implies(~(w in N2), Z2(w) == Z(w)) = auto
    ae2: almost_everywhere(D, m, lambda w: Z2(w) == Z(w)) = L.ae_intro(cD, cz, o2, Q=lambda w: Z2(w) == Z(w))
    iz: has_lebesgue_integral(D, m, Z, z) = L.lebesgue_integral_ae_eq(iz2, rz, ae2)
    for w in a:
        u3: Z2(w) <= H2(w) = u1
    zle: z <= hh = L.lebesgue_integral_mono(iz2, iH2, u3)
    zc: z <= c = linarith(zle, hc)
    fin = L.conjI(iz, zc)
    return by(fin, witness=z)


@theorem(theory='convergence_theorems')
def ae_limit_facts(u: "nat ⇒ real", l: real):
    "The limit of nonnegative numbers is nonnegative, and the terms are eventually above it less any margin."
    pos, lim = given(all(0 <= u(n) for n in nat), seq_lim(u, l))
    show((0 <= l) and all(implies(0 < e, any(all(implies(K <= n, l - e <= u(n)) for n in nat) for K in nat)) for e in real))
    zero: seq_lim(lambda n: real(0), 0) = L.seq_lim_const
    l0: 0 <= l = L.seq_lim_le(zero, lim, pos)
    for e in real:
        if 0 < e:
            ep: 0 < e
            N, near = choose(L.seq_lim_near(lim, ep))
            for n in nat:
                if N <= n:
                    o: N <= n
                    t: abs(u(n) - l) < e = near
                    t2: l - e <= u(n) = by(arith, t)
                t3: implies(N <= n, l - e <= u(n)) = auto
            t4: any(all(implies(K <= n, l - e <= u(n)) for n in nat) for K in nat) = by(t3, witness=N)
        t5: implies(0 < e, any(all(implies(K <= n, l - e <= u(n)) for n in nat) for K in nat)) = auto
    return L.conjI(l0, t5)


@theorem(theory='convergence_theorems')
def fatou_limit(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[nat, a, real], p: Fn[nat, real], Z: Fn[a, real], c: real):
    "Fatou's lemma for a sequence that converges almost everywhere."
    h, hx, hpos, rz, lim, often = given(is_measure(D, m), all(has_lebesgue_integral(D, m, X(n), p(n)) for n in nat),
        all(almost_everywhere(D, m, lambda w: 0 <= X(n, w)) for n in nat),
        random_var(measurable_sets(D), Z), almost_everywhere(D, m, lambda w: seq_lim(lambda n: X(n, w), Z(w))),
        all(implies(c < d, all(any((K <= n) and (p(n) <= d) for n in nat) for K in nat)) for d in real))
    show(any(has_lebesgue_integral(D, m, Z, z) and (z <= c) for z in real))
    d1 = L.ae_countable(h, hpos, Q=lambda n: lambda w: 0 <= X(n, w))
    d2 = L.ae_and(h, d1, lim, Q=lambda w: all(0 <= X(n, w) for n in nat), R=lambda w: seq_lim(lambda n: X(n, w), Z(w)))
    for w in a:
        if all(0 <= X(n, w) for n in nat) and seq_lim(lambda n: X(n, w), Z(w)):
            b: all(0 <= X(n, w) for n in nat) and seq_lim(lambda n: X(n, w), Z(w))
            f = L.ae_limit_facts(L.conjD1(b), L.conjD2(b), u=lambda n: X(n, w), l=Z(w))
            zp: 0 <= Z(w) = L.conjD1(f)
            lw: all(implies(0 < e, any(all(implies(K <= n, Z(w) - e <= X(n, w)) for n in nat) for K in nat)) for e in real) = L.conjD2(f)
        t1: implies(all(0 <= X(n, w) for n in nat) and seq_lim(lambda n: X(n, w), Z(w)), 0 <= Z(w)) = zp
        t2: implies(all(0 <= X(n, w) for n in nat) and seq_lim(lambda n: X(n, w), Z(w)), all(implies(0 < e, any(all(implies(K <= n, Z(w) - e <= X(n, w)) for n in nat) for K in nat)) for e in real)) = lw
    zpos: almost_everywhere(D, m, lambda w: 0 <= Z(w)) = L.ae_mono(d2, t1, R=lambda w: 0 <= Z(w))
    low: almost_everywhere(D, m, lambda w: all(implies(0 < e, any(all(implies(K <= n, Z(w) - e <= X(n, w)) for n in nat) for K in nat)) for e in real)) = L.ae_mono(d2, t2, R=lambda w: all(implies(0 < e, any(all(implies(K <= n, Z(w) - e <= X(n, w)) for n in nat) for K in nat)) for e in real))
    return L.fatou(h, hx, hpos, rz, zpos, low, often, X=X, p=p, Z=Z, c=c)




@theorem(theory='convergence_theorems')
def borel_cantelli_measure(D: Set[Set[a]], m: "'a set ⇒ real", A: Fn[nat, Set[a]], b: real):
    "Borel-Cantelli: when the sums of the measures are bounded, almost every point lies in only finitely many of the sets."
    h, hA, bd = given(is_measure(D, m), all(A(n) in D for n in nat), all(psum(lambda n: m(A(n)), k) <= b for k in nat))
    show(almost_everywhere(D, m, lambda w: any(all(implies(N <= n, ~(w in A(n))) for n in nat) for N in nat)))

    def X(n: nat, w: a):
        return real(1) if w in A(n) else real(0)

    e1: 0 <= real(1) = linarith
    for n in nat:
        aD: A(n) in D = hA
        i0 = L.lebesgue_integral_indicator(h, aD, e1)
        rv: real(1) * m(A(n)) == m(A(n)) = ring
        for w in a:
            rf: X(n, w) == X(n, w) = L.eq_refl
            if w in A(n):
                y: w in A(n)
                a1: X(n, w) == 1 = L.if_P1(y)
                p0: 0 <= X(n, w) = linarith(a1)
            else:
                y: ~(w in A(n))
                a1: X(n, w) == 0 = L.if_not_P1(y)
                p0: 0 <= X(n, w) = linarith(a1)
            ab: X(n, w) == abs(X(n, w)) = by(arith, p0)
        xi: has_lebesgue_integral(D, m, lambda w: X(n, w), m(A(n))) = L.lint_same(i0, rf, rv)
        rq: m(A(n)) == m(A(n)) = L.eq_refl
        xa: has_lebesgue_integral(D, m, lambda w: abs(X(n, w)), m(A(n))) = L.lint_same(xi, ab, rq)

    def q(n: nat):
        return m(A(n))

    ser = L.lebesgue_integral_series(h, xi, xa, bd, X=lambda n: lambda w: X(n, w), p=q, q=q, b=b)
    Z, s1 = choose(ser)
    z, s2 = choose(s1)
    cv: almost_everywhere(D, m, lambda w: seq_lim(lambda k: psum(lambda n: X(n, w), k), Z(w)) and any(all(psum(lambda n: abs(X(n, w)), k) <= c for k in nat) for c in real)) = L.conjD1(L.conjD2(s2))
    for w in a:
        if seq_lim(lambda k: psum(lambda n: X(n, w), k), Z(w)) and any(all(psum(lambda n: abs(X(n, w)), k) <= c for k in nat) for c in real):
            hh: seq_lim(lambda k: psum(lambda n: X(n, w), k), Z(w)) and any(all(psum(lambda n: abs(X(n, w)), k) <= c for k in nat) for c in real)

            def P(k: nat):
                return psum(lambda n: X(n, w), k)

            lp: seq_lim(lambda k: P(k), Z(w)) = L.conjD1(hh)
            ls: seq_lim(lambda k: P(Suc(k)), Z(w)) = L.seq_lim_Suc(lp, u=lambda k: P(k))
            ln: seq_lim(lambda k: -1 * P(k), -1 * Z(w)) = L.seq_lim_scale(lp, u=lambda k: P(k), c=-1)
            ad: seq_lim(lambda k: P(Suc(k)) + -1 * P(k), Z(w) + -1 * Z(w)) = L.seq_lim_add(ls, ln)
            for k in nat:
                st: P(Suc(k)) == P(k) + X(k, w) = L.psum_def_2
                e: P(Suc(k)) + -1 * P(k) == X(k, w) = by(arith, st)
            v: Z(w) + -1 * Z(w) == 0 = ring
            tm: seq_lim(lambda k: X(k, w), 0) = L.seq_lim_value(L.seq_lim_same(ad, e), v)
            half: 0 < real(1) / 2 = linarith
            N, near = choose(L.seq_lim_near(tm, half))
            for n in nat:
                if N <= n:
                    o: N <= n
                    t: abs(X(n, w) - 0) < real(1) / 2 = near
                    if w in A(n):
                        y: w in A(n)
                        a1: X(n, w) == 1 = L.if_P1(y)
                        f: False = by(arith, t, a1)
                    no: ~(w in A(n)) = by(f)
                t3: implies(N <= n, ~(w in A(n))) = auto
            res: any(all(implies(N <= n, ~(w in A(n))) for n in nat) for N in nat) = by(t3, witness=N)
        im: implies(seq_lim(lambda k: psum(lambda n: X(n, w), k), Z(w)) and any(all(psum(lambda n: abs(X(n, w)), k) <= c for k in nat) for c in real), any(all(implies(N <= n, ~(w in A(n))) for n in nat) for N in nat)) = res
    return L.ae_mono(cv, im, R=Fn[a, bool](lambda w: any(all(implies(N <= n, ~(w in A(n))) for n in nat) for N in nat)))


@theorem(theory='convergence_theorems')
def measure_subtract(D: Set[Set[a]], m: "'a set ⇒ real", A: Set[a], B: Set[a]):
    "The measure of a difference of nested sets is the difference of the measures."
    h, hA, hB, sub = given(is_measure(D, m), A in D, B in D, all(implies(w in B, w in A) for w in a))
    show(m(diff(A, B)) == m(A) - m(B))
    dD: diff(A, B) in D = L.measure_diff(h, hA, hB)
    for w in a:
        d1: (w in diff(A, B)) == ((w in A) & ~(w in B)) = L.member_diff
        sw: implies(w in B, w in A) = by(auto, sub)
        ap: ~((w in B) and (w in diff(A, B))) = by(auto, d1)
        un: (w in A) == ((w in B) or (w in diff(A, B))) = by(auto, d1, sw)
    u = L.measure_two(h, hB, dD, ap, un)
    mm: m(A) == m(B) + m(diff(A, B)) = L.conjD2(u)
    return linarith(mm)


@theorem(theory='convergence_theorems')
def measure_continuity_decreasing(D: Set[Set[a]], m: "'a set ⇒ real", T: Fn[nat, Set[a]], C: Set[a]):
    "The measure of a decreasing intersection of sets of finite measure is the limit of the measures."
    h, hT, dec, c = given(is_measure(D, m), all(T(n) in D for n in nat), all(all(implies(w in T(Suc(n)), w in T(n)) for w in a) for n in nat),
        all((w in C) == all(w in T(n) for n in nat) for w in a))
    show((C in D) & seq_lim(lambda n: m(T(n)), m(C)))

    def U(n: nat):
        return diff(T(0), T(n))

    t0: T(0) in D = hT
    for n in nat:
        tn: T(n) in D = hT
        uD: U(n) in D = L.measure_diff(h, t0, tn)
    for n in nat:
        for w in a:
            def Q(j: nat):
                return (~(w in T(j))) or (w in T(0))

            base: Q(0) = auto
            for j in nat:
                if Q(j):
                    ih: (~(w in T(j))) or (w in T(0))
                    dj: implies(w in T(Suc(j)), w in T(j)) = by(auto, dec)
                    nx: (~(w in T(Suc(j)))) or (w in T(0)) = by(taut, ih, dj)
                step: implies(Q(j), Q(Suc(j))) = nx
            sb0: Q(n) = L.nat_induct(base, step, n=n, P=lambda j: (~(w in T(j))) or (w in T(0)))
            sb: implies(w in T(n), w in T(0)) = by(taut, sb0)
    for n in nat:
        tn: T(n) in D = hT
        sn: all(implies(w in T(n), w in T(0)) for w in a) = sb(n)
        mu: m(U(n)) == m(T(0)) - m(T(n)) = L.measure_subtract(h, t0, tn, sn)
        ge: 0 <= m(T(n)) = L.measure_nonneg(h, tn)
        bnd: m(U(n)) <= m(T(0)) = linarith(mu, ge)
    for n in nat:
        for w in a:
            d1: (w in U(n)) == ((w in T(0)) & ~(w in T(n))) = L.member_diff
            d2: (w in U(Suc(n))) == ((w in T(0)) & ~(w in T(Suc(n)))) = L.member_diff
            dj: implies(w in T(Suc(n)), w in T(n)) = by(auto, dec)
            up: implies(w in U(n), w in U(Suc(n))) = by(taut, d1, d2, dj)
    V = diff(T(0), C)
    for w in a:
        dv: (w in V) == ((w in T(0)) & ~(w in C)) = L.member_diff
        cw: (w in C) == all(w in T(n) for n in nat) = c
        if w in V:
            y: w in V
            inT: w in T(0) = by(auto, dv, y)
            nc: ~(w in C) = by(auto, dv, y)
            na: ~all(w in T(n) for n in nat) = by(taut, cw, nc)
            ex: any(~(w in T(n)) for n in nat) = by(L.not_all, na)
            n0, hn = choose(ex)
            d1: (w in U(n0)) == ((w in T(0)) & ~(w in T(n0))) = L.member_diff
            uu: w in U(n0) = by(taut, d1, inT, hn)
            ex2: any(w in U(n) for n in nat) = by(uu, witness=n0)
        if any(w in U(n) for n in nat):
            y2: any(w in U(n) for n in nat)
            n1, hn1 = choose(y2)
            d1: (w in U(n1)) == ((w in T(0)) & ~(w in T(n1))) = L.member_diff
            inT: w in T(0) = by(taut, d1, hn1)
            nt: ~(w in T(n1)) = by(taut, d1, hn1)
            if w in C:
                wc: w in C
                al: all(w in T(n) for n in nat) = by(taut, cw, wc)
                at: w in T(n1) = al
                f: False = by(taut, at, nt)
            nc: ~(w in C) = by(f)
            vv: w in V = by(taut, dv, inT, nc)
        same: (w in V) == any(w in U(n) for n in nat) = by(taut, ex2, vv)
    cont = L.measure_continuity_increasing(h, uD, up, bnd, same)
    vD: V in D = L.conjD1(cont)
    lim: seq_lim(lambda n: m(U(n)), m(V)) = L.conjD2(cont)
    for w in a:
        cw: (w in C) == all(w in T(n) for n in nat) = c
        if w in C:
            wc: w in C
            al: all(w in T(n) for n in nat) = by(taut, cw, wc)
            a0: w in T(0) = al
        s0: implies(w in C, w in T(0)) = auto
    for w in a:
        dv: (w in V) == ((w in T(0)) & ~(w in C)) = L.member_diff
        dd: (w in diff(T(0), V)) == ((w in T(0)) & ~(w in V)) = L.member_diff
        sc: implies(w in C, w in T(0)) = by(auto, s0)
        q: (w in diff(T(0), V)) == (w in C) = by(taut, dv, dd, sc)
    cD2: diff(T(0), V) in D = L.measure_diff(h, t0, vD)
    me = L.measure_eq(cD2, q, m=m)
    cD: C in D = L.conjD1(me)
    mc1: m(diff(T(0), V)) == m(C) = L.conjD2(me)
    for w in a:
        dv: (w in V) == ((w in T(0)) & ~(w in C)) = L.member_diff
        vs: implies(w in V, w in T(0)) = by(taut, dv)
    mv: m(diff(T(0), V)) == m(T(0)) - m(V) = L.measure_subtract(h, t0, vD, vs)
    mC: m(C) == m(T(0)) - m(V) = linarith(mc1, mv)
    cst: seq_lim(lambda n: m(T(0)), m(T(0))) = L.seq_lim_const
    ng: seq_lim(lambda n: -1 * m(U(n)), -1 * m(V)) = L.seq_lim_scale(lim)
    ad: seq_lim(lambda n: m(T(0)) + -1 * m(U(n)), m(T(0)) + -1 * m(V)) = L.seq_lim_add(cst, ng)
    for n in nat:
        tn: T(n) in D = hT
        sn: all(implies(w in T(n), w in T(0)) for w in a) = sb(n)
        mu: m(U(n)) == m(T(0)) - m(T(n)) = L.measure_subtract(h, t0, tn, sn)
        e: m(T(0)) + -1 * m(U(n)) == m(T(n)) = by(arith, mu)
    v: m(T(0)) + -1 * m(V) == m(C) = by(arith, mC)
    fin: seq_lim(lambda n: m(T(n)), m(C)) = L.seq_lim_value(L.seq_lim_same(ad, e), v)
    return L.conjI(cD, fin)




@theorem(theory='convergence_theorems')
def ae_min_limit(t: real):
    "Truncations of a number increase to it."
    t0 = given(0 <= t)
    show(seq_lim(lambda n: min(t, real(n)), t))
    K, hK = choose(L.real_arch_simple(x=t))
    for n in nat:
        if K <= n:
            g: K <= n
            g1: real(K) <= real(n) = by(L.real_of_nat_le, g)
            ev: min(t, real(n)) == t = by(arith, hK, g1)
        e: implies(K <= n, min(t, real(n)) == t) = auto
    return L.seq_lim_eventually(e)


@theorem(theory='convergence_theorems')
def ae_abs_integrable(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real):
    "The absolute value of an integrable function is integrable."
    hx = given(has_lebesgue_integral(D, m, X, r))
    show(any(has_lebesgue_integral(D, m, lambda w: abs(X(w)), s) for s in real))
    ex = L.lebesgue_integral_abs(hx)
    s, hs = choose(ex)
    h1: has_lebesgue_integral(D, m, lambda w: abs(X(w)), s) = L.conjD1(hs)
    return by(h1, witness=s)


@theorem(theory='convergence_theorems')
def ae_truncation(D: Set[Set[a]], m: "'a set ⇒ real", Y: Fn[a, real], s: real, e: real):
    "A nonnegative integrable function is close in integral to a bounded truncation of it."
    hy, pos, ep = given(has_lebesgue_integral(D, m, Y, s), all(0 <= Y(w) for w in a), 0 < e)
    show(any(any(has_lebesgue_integral(D, m, lambda w: min(Y(w), real(n)), t) and s - t <= e for t in real) for n in nat))
    h = L.lint_measure(hy)
    sg = L.sigma_algebra_measurable_sets(h)
    ry = L.random_var_measurable_sets(hy)

    def X(n: nat, w: a):
        return min(Y(w), real(n))

    for n in nat:
        rc: random_var(measurable_sets(D), lambda w: real(n)) = L.rv_const(sg)
        rx: random_var(measurable_sets(D), lambda w: X(n, w)) = L.rv_min(sg, ry, rc)
        n0: 0 <= real(n) = linarith
        for w in a:
            p: 0 <= Y(w) = pos
            up: X(n, w) <= Y(w) = by(arith)
            lo: -Y(w) <= X(n, w) = by(arith, p, n0)
        ex: any(has_lebesgue_integral(D, m, lambda w: X(n, w), t) for t in real) = L.lebesgue_integral_dominated(hy, rx, lo, up)
    sk: any(all(has_lebesgue_integral(D, m, lambda w: X(n, w), p(n)) for n in nat) for p in coeffs) = by(L.skolem_thm, ex)
    p, hp = choose(sk)
    for n in nat:
        for w in a:
            py: 0 <= Y(w) = pos
            n0: 0 <= real(n) = linarith
            x0: 0 <= X(n, w) = by(arith, py, n0)
            x1: X(n, w) <= Y(w) = by(arith)
            ab: abs(X(n, w)) <= Y(w) = by(arith, x0, x1)
    for w in a:
        py: 0 <= Y(w) = pos
        lim: seq_lim(lambda n: X(n, w), Y(w)) = L.ae_min_limit(py)
    dc = L.lebesgue_integral_dominated_convergence(hp, hy, ab, lim, X=lambda n: lambda w: X(n, w), p=p, Y=Y, Z=Y)
    z, hz = choose(dc)
    iz: has_lebesgue_integral(D, m, Y, z) = L.conjD1(hz)
    pz: seq_lim(p, z) = L.conjD2(hz)
    zs: z == s = L.lebesgue_integral_unique(iz, hy)
    ps: seq_lim(p, s) = L.seq_lim_value(pz, zs)
    half: 0 < e = ep
    N, near = choose(L.seq_lim_near(ps, ep))
    o: N <= N = linarith
    nr: abs(p(N) - s) < e = by(near, o)
    le: s - p(N) <= e = by(arith, nr)
    hN: has_lebesgue_integral(D, m, lambda w: X(N, w), p(N)) = hp
    both = L.conjI(hN, le)
    ex1: any(has_lebesgue_integral(D, m, lambda w: min(Y(w), real(N)), t) and s - t <= e for t in real) = by(both, witness=p(N))
    return by(ex1, witness=N)


@theorem(theory='convergence_theorems')
def lebesgue_integral_absolutely_continuous(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real, e: real):
    "The integral of |X| over a set of small measure is small (absolute continuity of the integral)."
    hx, ep = given(has_lebesgue_integral(D, m, X, r), 0 < e)
    show(any(0 < d and all(implies(A in D, implies(m(A) <= d, any(has_lebesgue_integral(D, m, lambda w: abs(X(w)) if w in A else 0, t) and t <= e for t in real))) for A in sets) for d in real))
    h = L.lint_measure(hx)
    ex = L.ae_abs_integrable(hx)
    s, hs = choose(ex)

    def Y(w: a):
        return abs(X(w))

    hy: has_lebesgue_integral(D, m, lambda w: Y(w), s) = hs
    for w in a:
        py: 0 <= Y(w) = L.real_abs_pos
    half: 0 < e / 2 = linarith(ep)
    tr = L.ae_truncation(hy, py, half, Y=Y)
    N, t1 = choose(tr)
    t, ht = choose(t1)
    iN: has_lebesgue_integral(D, m, lambda w: min(Y(w), real(N)), t) = L.conjD1(ht)
    le: s - t <= e / 2 = L.conjD2(ht)
    n0: 0 <= real(N) = linarith
    n1: 0 < real(N) + 1 = linarith(n0)
    d0: 0 < e / 2 / (real(N) + 1) = L.real_lt_div(half, n1)
    for A in sets:
        if A in D:
            aD: A in D
            if m(A) <= e / 2 / (real(N) + 1):
                sm: m(A) <= e / 2 / (real(N) + 1)
                aM: A in measurable_sets(D) = L.measure_measurable_finite(h, aD)
                exr = L.lint_restrict(hy, aM)
                u, hu = choose(exr)
                ind = L.lebesgue_integral_indicator(h, aD, n0)

                def W(w: a):
                    return Y(w) if w in A else 0

                def Z(w: a):
                    return real(N) if w in A else 0

                diffi = L.lebesgue_integral_sub(hy, iN)
                su = L.lebesgue_integral_add(diffi, ind)
                for w in a:
                    py2: 0 <= Y(w) = py
                    mn: min(Y(w), real(N)) <= Y(w) = by(arith)
                    if w in A:
                        y: w in A
                        a1: W(w) == Y(w) = L.if_P1(y)
                        a2: Z(w) == real(N) = L.if_P1(y)
                        cmp: W(w) <= Y(w) - min(Y(w), real(N)) + Z(w) = by(arith, a1, a2, mn)
                    else:
                        y: ~(w in A)
                        a1: W(w) == 0 = L.if_not_P1(y)
                        a2: Z(w) == 0 = L.if_not_P1(y)
                        cmp: W(w) <= Y(w) - min(Y(w), real(N)) + Z(w) = by(arith, a1, a2, mn)
                iw: has_lebesgue_integral(D, m, lambda w: W(w), u) = hu
                mono: u <= s - t + real(N) * m(A) = L.lebesgue_integral_mono(iw, su, cmp)
                mg: 0 <= m(A) = L.measure_nonneg(h, aD)
                k1: (real(N) + 1) * m(A) <= (real(N) + 1) * (e / 2 / (real(N) + 1)) = L.real_le_lmul(L.real_lt_le(n1), sm)
                nz: ~(real(N) + 1 == 0) = linarith(n1)
                k2: (real(N) + 1) * (e / 2 / (real(N) + 1)) == e / 2 = L.real_div_lmul(nz)
                k3: real(N) * m(A) <= e / 2 = by(arith, k1, k2, mg)
                ub: u <= e = by(arith, mono, le, k3)
                both = L.conjI(iw, ub)
                res: any(has_lebesgue_integral(D, m, lambda w: abs(X(w)) if w in A else 0, t) and t <= e for t in real) = by(both, witness=u)
            step: implies(m(A) <= e / 2 / (real(N) + 1), any(has_lebesgue_integral(D, m, lambda w: abs(X(w)) if w in A else 0, t) and t <= e for t in real)) = res
        fin: implies(A in D, implies(m(A) <= e / 2 / (real(N) + 1), any(has_lebesgue_integral(D, m, lambda w: abs(X(w)) if w in A else 0, t) and t <= e for t in real))) = step
    allA: all(implies(A in D, implies(m(A) <= e / 2 / (real(N) + 1), any(has_lebesgue_integral(D, m, lambda w: abs(X(w)) if w in A else 0, t) and t <= e for t in real))) for A in sets) = fin
    both2 = L.conjI(d0, allA)
    return by(both2, witness=e / 2 / (real(N) + 1))


@theorem(theory='convergence_theorems')
def lebesgue_integral_tail(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real, e: real):
    "Outside a suitable set of finite measure the integral of |X| is small."
    hx, ep = given(has_lebesgue_integral(D, m, X, r), 0 < e)
    show(any(any((E in D) and has_lebesgue_integral(D, m, lambda w: 0 if w in E else abs(X(w)), t) and t <= e for t in real) for E in sets))
    h = L.lint_measure(hx)
    sg = L.sigma_algebra_measurable_sets(h)
    ex = L.ae_abs_integrable(hx)
    s, hs = choose(ex)

    def Y(w: a):
        return abs(X(w))

    hy: has_lebesgue_integral(D, m, lambda w: Y(w), s) = hs
    for w in a:
        py: 0 <= Y(w) = L.real_abs_pos
    d = L.has_lebesgue_integral_def(hy)
    lv: level_sets(D, lambda w: Y(w)) = L.conjD1(L.conjD2(d))
    ld: all(implies(0 < c, ({w for w in a if c <= Y(w)} in D) & ({w for w in a if Y(w) <= -c} in D)) for c in real) = L.level_sets_def(lv)

    def E(n: nat):
        return {w for w in a if 1 / (real(n) + 1) <= Y(w)}

    for n in nat:
        i: 0 < 1 / (real(n) + 1) = L.small_inverse_pos
        l1: ({w for w in a if 1 / (real(n) + 1) <= Y(w)} in D) & ({w for w in a if Y(w) <= -(1 / (real(n) + 1))} in D) = by(ld, i)
        eD: E(n) in D = L.conjD1(l1)

    def V(n: nat, w: a):
        return Y(w) if w in E(n) else 0

    ry = L.random_var_measurable_sets(hy)
    for n in nat:
        eM: E(n) in measurable_sets(D) = L.measure_measurable_finite(h, eD)
        rv: random_var(measurable_sets(D), lambda w: V(n, w)) = L.rv_restrict(sg, eM, ry)
        for w in a:
            py2: 0 <= Y(w) = py
            if w in E(n):
                y: w in E(n)
                a1: V(n, w) == Y(w) = L.if_P1(y)
                up: V(n, w) <= Y(w) = linarith(a1)
                lo: -Y(w) <= V(n, w) = linarith(a1, py2)
                ab: abs(V(n, w)) <= Y(w) = by(arith, a1, py2)
            else:
                y: ~(w in E(n))
                a1: V(n, w) == 0 = L.if_not_P1(y)
                up: V(n, w) <= Y(w) = linarith(a1, py2)
                lo: -Y(w) <= V(n, w) = linarith(a1, py2)
                ab: abs(V(n, w)) <= Y(w) = by(arith, a1, py2)
        iv: any(has_lebesgue_integral(D, m, lambda w: V(n, w), t) for t in real) = L.lebesgue_integral_dominated(hy, rv, lo, up)
    sk: any(all(has_lebesgue_integral(D, m, lambda w: V(n, w), p(n)) for n in nat) for p in coeffs) = by(L.skolem_thm, iv)
    p, hp = choose(sk)
    for w in a:
        py2: 0 <= Y(w) = py
        if 0 < Y(w):
            pos: 0 < Y(w)
            K, hK = choose(L.small_inverse(pos))
            for n in nat:
                if K <= n:
                    g: K <= n
                    t1: 1 / (real(n) + 1) < Y(w) = by(hK, g)
                    t2: 1 / (real(n) + 1) <= Y(w) = linarith(t1)
                    mc: (w in E(n)) == (1 / (real(n) + 1) <= Y(w)) = L.member_collect
                    inE: w in E(n) = by(auto, mc, t2)
                    ev: V(n, w) == Y(w) = L.if_P1(inE)
                ev1: implies(K <= n, V(n, w) == Y(w)) = auto
            lim: seq_lim(lambda n: V(n, w), Y(w)) = L.seq_lim_eventually(ev1)
        else:
            zc: ~(0 < Y(w))
            yz: Y(w) == 0 = linarith(zc, py2)
            for n in nat:
                if w in E(n):
                    y: w in E(n)
                    a1: V(n, w) == Y(w) = L.if_P1(y)
                    ev: V(n, w) == Y(w) = a1
                else:
                    y: ~(w in E(n))
                    a1: V(n, w) == 0 = L.if_not_P1(y)
                    ev: V(n, w) == Y(w) = linarith(a1, yz)
                e0: implies(nat(0) <= n, V(n, w) == Y(w)) = auto
            lim: seq_lim(lambda n: V(n, w), Y(w)) = L.seq_lim_eventually(e0)
    dc = L.lebesgue_integral_dominated_convergence(hp, hy, ab, lim, X=lambda n: lambda w: V(n, w), p=p, Y=Y, Z=Y)
    z, hz = choose(dc)
    iz: has_lebesgue_integral(D, m, Y, z) = L.conjD1(hz)
    pz: seq_lim(p, z) = L.conjD2(hz)
    zs: z == s = L.lebesgue_integral_unique(iz, hy)
    ps: seq_lim(p, s) = L.seq_lim_value(pz, zs)
    N, near = choose(L.seq_lim_near(ps, ep))
    o: N <= N = linarith
    nr: abs(p(N) - s) < e = by(near, o)
    le: s - p(N) <= e = by(arith, nr)
    hN: has_lebesgue_integral(D, m, lambda w: V(N, w), p(N)) = hp
    di = L.lebesgue_integral_sub(hy, hN)
    for w in a:
        if w in E(N):
            y: w in E(N)
            a1: V(N, w) == Y(w) = L.if_P1(y)
            a2: (0 if w in E(N) else abs(X(w))) == 0 = L.if_P1(y)
            q: Y(w) - V(N, w) == (0 if w in E(N) else abs(X(w))) = linarith(a1, a2)
        else:
            y: ~(w in E(N))
            a1: V(N, w) == 0 = L.if_not_P1(y)
            a2: (0 if w in E(N) else abs(X(w))) == abs(X(w)) = L.if_not_P1(y)
            q: Y(w) - V(N, w) == (0 if w in E(N) else abs(X(w))) = linarith(a1, a2)
    rf: s - p(N) == s - p(N) = L.eq_refl
    out: has_lebesgue_integral(D, m, lambda w: 0 if w in E(N) else abs(X(w)), s - p(N)) = L.lint_same(di, q, rf)
    eN: E(N) in D = eD
    both = L.conjI(eN, L.conjI(out, le))
    ex1: any((E(N) in D) and has_lebesgue_integral(D, m, lambda w: 0 if w in E(N) else abs(X(w)), t) and t <= e for t in real) = by(both, witness=s - p(N))
    return by(ex1, witness=E(N))


@theorem(theory='convergence_theorems')
def lebesgue_integral_density(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real):
    "A nonnegative integrable function is the density of a measure on the measurable sets."
    hx, pos = given(has_lebesgue_integral(D, m, X, r), all(0 <= X(w) for w in a))
    show(is_measure(measurable_sets(D), lambda A: lebesgue_integral(D, m, lambda w: X(w) if w in A else 0)))
    h = L.lint_measure(hx)
    sg = L.sigma_algebra_measurable_sets(h)
    M0 = measurable_sets(D)

    def nu(A: Set[a]):
        return lebesgue_integral(D, m, lambda w: X(w) if w in A else 0)

    ry = L.random_var_measurable_sets(hx)
    for A in sets:
        if A in M0:
            aM: A in M0
            exr = L.lint_restrict(hx, aM)
            u, hu = choose(exr)
            v0: nu(A) == u = L.lebesgue_integral_eq(hu)
            iA: has_lebesgue_integral(D, m, lambda w: X(w) if w in A else 0, nu(A)) = by(v0, hu)
        has: implies(A in M0, has_lebesgue_integral(D, m, lambda w: X(w) if w in A else 0, nu(A))) = iA
    z0 = L.measure_empty(h)
    e0: 0 <= real(0) = linarith
    ind = L.lebesgue_integral_indicator(h, L.conjD1(z0), e0)
    c1: Set[a]() in M0 = L.cond_empty_in(sg)
    for w in a:
        ne: ~(w in Set[a]()) = L.member_empty
        za: (real(0) if w in Set[a]() else 0) == 0 = L.if_not_P1(ne)
        zb: (X(w) if w in Set[a]() else 0) == 0 = L.if_not_P1(ne)
        iz: (real(0) if w in Set[a]() else 0) == (X(w) if w in Set[a]() else 0) = by(za, zb)
    mz: real(0) * m(Set[a]()) == 0 = ring
    zi: has_lebesgue_integral(D, m, lambda w: X(w) if w in Set[a]() else 0, 0) = L.lint_same(ind, iz, mz)
    c2: nu(Set[a]()) == 0 = L.lebesgue_integral_eq(zi)
    for A in sets:
        if A in M0:
            aM: A in M0
            iA: has_lebesgue_integral(D, m, lambda w: X(w) if w in A else 0, nu(A)) = by(has, aM)
            for w in a:
                p: 0 <= X(w) = pos
                if w in A:
                    y: w in A
                    a1: (X(w) if w in A else 0) == X(w) = L.if_P1(y)
                    ne: ~(w in Set[a]()) = L.member_empty
                    zb: (X(w) if w in Set[a]() else 0) == 0 = L.if_not_P1(ne)
                    le: (X(w) if w in Set[a]() else 0) <= (X(w) if w in A else 0) = by(arith, a1, p, zb)
                else:
                    y: ~(w in A)
                    a1: (X(w) if w in A else 0) == 0 = L.if_not_P1(y)
                    ne: ~(w in Set[a]()) = L.member_empty
                    zb: (X(w) if w in Set[a]() else 0) == 0 = L.if_not_P1(ne)
                    le: (X(w) if w in Set[a]() else 0) <= (X(w) if w in A else 0) = by(arith, a1, zb)
            ge: 0 <= nu(A) = L.lebesgue_integral_mono(zi, iA, le)
        r3: implies(A in M0, 0 <= nu(A)) = ge
    for A in sets:
        for B in sets:
            if A in M0:
                if B in M0:
                    aM: A in M0
                    bM: B in M0
                    dM: diff(A, B) in M0 = L.measure_sigma_diff(sg, aM, bM)
            r4: implies(A in M0, implies(B in M0, diff(A, B) in M0)) = auto
    for S in setseqs:
        if all(S(n) in M0 for n in nat):
            sM: all(S(n) in M0 for n in nat)
            if all(all(all(implies((w in S(i)) & (w in S(j)), i == j) for w in a) for j in nat) for i in nat):
                dj: all(all(all(implies((w in S(i)) & (w in S(j)), i == j) for w in a) for j in nat) for i in nat)
                if any(all(psum(lambda n: nu(S(n)), k) <= b for k in nat) for b in real):
                    bex: any(all(psum(lambda n: nu(S(n)), k) <= b for k in nat) for b in real)
                    b, bd = choose(bex)
                    U = {w for w in a if any(w in S(n) for n in nat)}
                    for n in nat:
                        sn: S(n) in M0 = sM
                        em: {w for w in a if w in S(n)} in M0 = L.event_member(sn)
                    uM0: {w for w in a if any(w in S(n) for n in nat)} in M0 = L.event_ex(sg, em)
                    uM: U in M0 = uM0

                    def T(n: nat, w: a):
                        return X(w) if w in S(n) else 0

                    for n in nat:
                        sn: S(n) in M0 = sM
                        iT: has_lebesgue_integral(D, m, lambda w: T(n, w), nu(S(n))) = by(has, sn)
                        for w in a:
                            p: 0 <= X(w) = pos
                            if w in S(n):
                                y: w in S(n)
                                a1: T(n, w) == X(w) = L.if_P1(y)
                                t0: 0 <= T(n, w) = linarith(a1, p)
                            else:
                                y: ~(w in S(n))
                                a1: T(n, w) == 0 = L.if_not_P1(y)
                                t0: 0 <= T(n, w) = linarith(a1)
                            ab: T(n, w) == abs(T(n, w)) = by(arith, t0)
                        rq: nu(S(n)) == nu(S(n)) = L.eq_refl
                        aT: has_lebesgue_integral(D, m, lambda w: abs(T(n, w)), nu(S(n))) = L.lint_same(iT, ab, rq)

                    def q(n: nat):
                        return nu(S(n))

                    ser = L.lebesgue_integral_series(h, iT, aT, bd, X=lambda n: lambda w: T(n, w), p=q, q=q, b=b)
                    Z, s1 = choose(ser)
                    z, s2 = choose(s1)
                    iZ: has_lebesgue_integral(D, m, Z, z) = L.conjD1(s2)
                    cv: almost_everywhere(D, m, lambda w: seq_lim(lambda k: psum(lambda n: T(n, w), k), Z(w)) and any(all(psum(lambda n: abs(T(n, w)), k) <= c for k in nat) for c in real)) = L.conjD1(L.conjD2(s2))
                    pz: seq_lim(lambda k: psum(q, k), z) = L.conjD2(L.conjD2(s2))

                    def Y(w: a):
                        return X(w) if w in U else 0

                    for w in a:
                        def Q(k: nat):
                            return w in S(k)

                        for k in nat:
                            if Q(k):
                                qk: w in S(k)
                                if any((i < k) and Q(i) for i in nat):
                                    ee: any((i < k) and Q(i) for i in nat)
                                    i, hi = choose(ee)
                                    il: i < k = L.conjD1(hi)
                                    iq: w in S(i) = L.conjD2(hi)
                                    both: (w in S(i)) & (w in S(k)) = L.conjI(iq, qk)
                                    ik: i == k = by(dj, both)
                                    f: False = linarith(il, ik)
                                nop: ~any((i < k) and Q(i) for i in nat) = by(f)
                                cnd: Q(k) and ~any((i < k) and Q(i) for i in nat) = L.conjI(qk, nop)
                                t1: T(k, w) == X(w) = L.if_P1(qk)
                                t2: (X(w) if Q(k) and ~any((i < k) and Q(i) for i in nat) else 0) == X(w) = L.if_P1(cnd)
                                te: T(k, w) == (X(w) if Q(k) and ~any((i < k) and Q(i) for i in nat) else 0) = by(t1, t2)
                            else:
                                nq: ~(w in S(k))
                                ncnd: ~(Q(k) and ~any((i < k) and Q(i) for i in nat)) = by(taut, nq)
                                t1: T(k, w) == 0 = L.if_not_P1(nq)
                                t2: (X(w) if Q(k) and ~any((i < k) and Q(i) for i in nat) else 0) == 0 = L.if_not_P1(ncnd)
                                te: T(k, w) == (X(w) if Q(k) and ~any((i < k) and Q(i) for i in nat) else 0) = by(t1, t2)
                        for n in nat:
                            for k in nat:
                                if k < n:
                                    tek: T(k, w) == (X(w) if Q(k) and ~any((i < k) and Q(i) for i in nat) else 0) = te
                                ti: implies(k < n, T(k, w) == (X(w) if Q(k) and ~any((i < k) and Q(i) for i in nat) else 0)) = auto
                            pc: psum(lambda k: T(k, w), n) == psum(lambda k: X(w) if Q(k) and ~any((i < k) and Q(i) for i in nat) else 0, n) = L.psum_cong(ti)
                            pf: psum(lambda k: X(w) if Q(k) and ~any((i < k) and Q(i) for i in nat) else 0, n) == (X(w) if any((i < n) and Q(i) for i in nat) else 0) = L.psum_first
                            pe: psum(lambda k: T(k, w), n) == (X(w) if any((i < n) and Q(i) for i in nat) else 0) = by(pc, pf)
                        uw: (w in U) == any(w in S(n) for n in nat) = L.member_collect
                        if w in U:
                            y: w in U
                            yy: Y(w) == X(w) = L.if_P1(y)
                            ex: any(w in S(n) for n in nat) = by(auto, uw, y)
                            j, hj = choose(ex)
                            for n in nat:
                                if Suc(j) <= n:
                                    g: Suc(j) <= n
                                    jn: j < n = linarith(g)
                                    jj: (j < n) and Q(j) = L.conjI(jn, hj)
                                    ej: any((i < n) and Q(i) for i in nat) = by(jj, witness=j)
                                    v1: (X(w) if any((i < n) and Q(i) for i in nat) else 0) == X(w) = L.if_P1(ej)
                                    ev: psum(lambda k: T(k, w), n) == Y(w) = by(pe, v1, yy)
                                e1: implies(Suc(j) <= n, psum(lambda k: T(k, w), n) == Y(w)) = auto
                            lm: seq_lim(lambda n: psum(lambda k: T(k, w), n), Y(w)) = L.seq_lim_eventually(e1)
                        else:
                            y: ~(w in U)
                            yy: Y(w) == 0 = L.if_not_P1(y)
                            for n in nat:
                                if any((i < n) and Q(i) for i in nat):
                                    ee: any((i < n) and Q(i) for i in nat)
                                    i, hi = choose(ee)
                                    ex: any(w in S(n) for n in nat) = by(L.conjD2(hi), witness=i)
                                    wu: w in U = by(auto, uw, ex)
                                    f: False = by(taut, wu, y)
                                ne2: ~any((i < n) and Q(i) for i in nat) = by(f)
                                v1: (X(w) if any((i < n) and Q(i) for i in nat) else 0) == 0 = L.if_not_P1(ne2)
                                ev: psum(lambda k: T(k, w), n) == Y(w) = by(pe, v1, yy)
                                e0b: implies(nat(0) <= n, psum(lambda k: T(k, w), n) == Y(w)) = auto
                            lm: seq_lim(lambda n: psum(lambda k: T(k, w), n), Y(w)) = L.seq_lim_eventually(e0b)
                    for w in a:
                        if seq_lim(lambda k: psum(lambda n: T(n, w), k), Z(w)) and any(all(psum(lambda n: abs(T(n, w)), k) <= c for k in nat) for c in real):
                            hh: seq_lim(lambda k: psum(lambda n: T(n, w), k), Z(w)) and any(all(psum(lambda n: abs(T(n, w)), k) <= c for k in nat) for c in real)
                            l1: seq_lim(lambda k: psum(lambda n: T(n, w), k), Z(w)) = L.conjD1(hh)
                            l2: seq_lim(lambda n: psum(lambda k: T(k, w), n), Y(w)) = lm
                            eq: Z(w) == Y(w) = L.seq_lim_unique(l1, l2)
                        imp: implies(seq_lim(lambda k: psum(lambda n: T(n, w), k), Z(w)) and any(all(psum(lambda n: abs(T(n, w)), k) <= c for k in nat) for c in real), Z(w) == Y(w)) = eq
                    ze: almost_everywhere(D, m, lambda w: Z(w) == Y(w)) = L.ae_mono(cv, imp, R=lambda w: Z(w) == Y(w))
                    rY: random_var(M0, lambda w: Y(w)) = L.rv_restrict(sg, uM, ry)
                    iY: has_lebesgue_integral(D, m, lambda w: Y(w), z) = L.lebesgue_integral_ae_eq(iZ, rY, ze)
                    iU: has_lebesgue_integral(D, m, lambda w: Y(w), nu(U)) = by(has, uM)
                    zu: z == nu(U) = L.lebesgue_integral_unique(iY, iU)
                    f1: seq_lim(lambda k: psum(q, k), nu(U)) = L.seq_lim_value(pz, zu)
                    for k in nat:
                        ek: psum(q, k) == psum(lambda n: nu(S(n)), k) = L.eq_refl
                    fl: seq_lim(psum(lambda n: nu(S(n))), nu(U)) = L.seq_lim_same(f1, ek, v=psum(lambda n: nu(S(n))))
                    res: (U in M0) & seq_lim(psum(lambda n: nu(S(n))), nu(U)) = L.conjI(uM, fl)
        r5: implies(all(S(n) in M0 for n in nat), implies(all(all(all(implies((w in S(i)) & (w in S(j)), i == j) for w in a) for j in nat) for i in nat), implies(any(all(psum(lambda n: nu(S(n)), k) <= b for k in nat) for b in real), ({w for w in a if any(w in S(n) for n in nat)} in M0) & seq_lim(psum(lambda n: nu(S(n))), nu({w for w in a if any(w in S(n) for n in nat)}))))) = auto
    all5 = L.conjI(c1, L.conjI(c2, L.conjI(r3, L.conjI(r4, r5))))
    return by(auto, L.is_measure_def, all5)




@theorem(theory='convergence_theorems')
def ae_image_mem(D: Set[Set[a]], f: Fn[a, b], B: Set[b]):
    "A set belongs to the image family exactly when its preimage belongs to the family."
    show((B in image_sets(f, D)) == ({w for w in a if f(w) in B} in D))
    e1: image_sets(f, D) == {C for C in tsets if {w for w in a if f(w) in C} in D} = L.image_sets_def
    e2: (B in {C for C in tsets if {w for w in a if f(w) in C} in D}) == ({w for w in a if f(w) in B} in D) = L.member_collect
    return by(e1, e2)


@theorem(theory='convergence_theorems')
def is_measure_image(D: Set[Set[a]], m: "'a set ⇒ real", f: Fn[a, b]):
    "The image of a measure under a map is a measure."
    h = given(is_measure(D, m))
    show(is_measure(image_sets(f, D), image_measure(f, m)))

    def P(B: Set[b]):
        return {w for w in a if f(w) in B}

    d = L.is_measure_def(h)
    dE: Set[a]() in D = L.conjD1(d)
    dz: m(Set[a]()) == 0 = L.conjD1(L.conjD2(d))
    for y in b:
        e1: (y in Set[b]()) == False = by(auto, L.member_empty)
    for w in a:
        p1: (w in P(Set[b]())) == (f(w) in Set[b]()) = L.member_collect
        p2: ~(f(w) in Set[b]()) = L.member_empty
        p3: ~(w in Set[a]()) = L.member_empty
        p4: (w in P(Set[b]())) == (w in Set[a]()) = by(auto, p1, p2, p3)
    pe: P(Set[b]()) == Set[a]() = L.member_ext(p4)
    ei: Set[b]() in image_sets(f, D) = by(auto, L.ae_image_mem(D=D, f=f, B=Set[b]()), pe, dE)
    im0: image_measure(f, m, Set[b]()) == m(P(Set[b]())) = L.image_measure_def
    iz: image_measure(f, m, Set[b]()) == 0 = by(im0, pe, dz)
    for B in tsets:
        if B in image_sets(f, D):
            bi: B in image_sets(f, D)
            pb: P(B) in D = by(auto, L.ae_image_mem(D=D, f=f, B=B), bi)
            n0: 0 <= m(P(B)) = L.measure_nonneg(h, pb)
            v: image_measure(f, m, B) == m(P(B)) = L.image_measure_def
            nn: 0 <= image_measure(f, m, B) = by(v, n0)
        nnn: implies(B in image_sets(f, D), 0 <= image_measure(f, m, B)) = nn
    for A in tsets:
        for B in tsets:
            if A in image_sets(f, D):
                ai: A in image_sets(f, D)
                if B in image_sets(f, D):
                    bi: B in image_sets(f, D)
                    pa: P(A) in D = by(auto, L.ae_image_mem(D=D, f=f, B=A), ai)
                    pb: P(B) in D = by(auto, L.ae_image_mem(D=D, f=f, B=B), bi)
                    pd: diff(P(A), P(B)) in D = L.measure_diff(h, pa, pb)
                    for w in a:
                        q1: (w in P(diff(A, B))) == (f(w) in diff(A, B)) = L.member_collect
                        q2: (f(w) in diff(A, B)) == ((f(w) in A) & ~(f(w) in B)) = L.member_diff
                        q3: (w in diff(P(A), P(B))) == ((w in P(A)) & ~(w in P(B))) = L.member_diff
                        q4: (w in P(A)) == (f(w) in A) = L.member_collect
                        q5: (w in P(B)) == (f(w) in B) = L.member_collect
                        q6: (w in P(diff(A, B))) == (w in diff(P(A), P(B))) = by(auto, q1, q2, q3, q4, q5)
                    q7: P(diff(A, B)) == diff(P(A), P(B)) = L.member_ext(q6)
                    y6: diff(A, B) in image_sets(f, D) = by(auto, L.ae_image_mem(D=D, f=f, B=diff(A, B)), q7, pd)
                df1: implies(B in image_sets(f, D), diff(A, B) in image_sets(f, D)) = auto
            df2: implies(A in image_sets(f, D), implies(B in image_sets(f, D), diff(A, B) in image_sets(f, D))) = auto
    for S in tsetseqs:
        if all(S(n) in image_sets(f, D) for n in nat):
            s1: all(S(n) in image_sets(f, D) for n in nat)
            if all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in b):
                s2: all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in b)
                if any(all(psum(lambda n: image_measure(f, m, S(n)), k) <= c for k in nat) for c in real):
                    c, hc = choose(any(all(psum(lambda n: image_measure(f, m, S(n)), k) <= c for k in nat) for c in real))

                    def T(n: nat):
                        return P(S(n))

                    for n in nat:
                        s3: S(n) in image_sets(f, D) = s1
                        tD: T(n) in D = by(auto, L.ae_image_mem(D=D, f=f, B=S(n)), s3)
                        tv: image_measure(f, m, S(n)) == m(T(n)) = L.image_measure_def
                    for i in nat:
                        for j in nat:
                            for v in a:
                                t1: (v in T(i)) == (f(v) in S(i)) = L.member_collect
                                t2: (v in T(j)) == (f(v) in S(j)) = L.member_collect
                                if (v in T(i)) & (v in T(j)):
                                    c0: (v in T(i)) & (v in T(j))
                                    q1: f(v) in S(i) = by(auto, t1, c0)
                                    q2: f(v) in S(j) = by(auto, t2, c0)
                                    both = L.conjI(q1, q2)
                                    r0: i == j = by(s2, both)
                                t4: implies((v in T(i)) & (v in T(j)), i == j) = r0
                    for k in nat:
                        for n in nat:
                            cg: implies(n < k, image_measure(f, m, S(n)) == m(T(n))) = by(auto, tv)
                        e1: psum(lambda n: image_measure(f, m, S(n)), k) == psum(lambda n: m(T(n)), k) = L.psum_cong(cg)
                        hk: psum(lambda n: image_measure(f, m, S(n)), k) <= c = hc
                        bk: psum(lambda n: m(T(n)), k) <= c = by(e1, hk)
                    bd: any(all(psum(lambda n: m(T(n)), k) <= e for k in nat) for e in real) = by(bk, witness=c)
                    U = {w for w in a if any(w in T(n) for n in nat)}
                    V = {y for y in b if any(y in S(n) for n in nat)}
                    ad: all(implies(all(Q(n) in D for n in nat), implies(all(implies((w in Q(i)) & (w in Q(j)), i == j) for i in nat for j in nat for w in a), implies(any(all(psum(lambda n: m(Q(n)), k) <= e for k in nat) for e in real), ({w for w in a if any(w in Q(n) for n in nat)} in D) & seq_lim(psum(lambda n: m(Q(n))), m({w for w in a if any(w in Q(n) for n in nat)}))))) for Q in setseqs) = L.conjD2(L.conjD2(L.conjD2(L.conjD2(d))))
                    ta: all(T(n) in D for n in nat) = tD
                    td: all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in a) = t4
                    ms: (U in D) & seq_lim(psum(lambda n: m(T(n))), m(U)) = by(auto, ad, ta, td, bd)
                    uD: U in D = L.conjD1(ms)
                    lim: seq_lim(psum(lambda n: m(T(n))), m(U)) = L.conjD2(ms)
                    for w in a:
                        r1: (w in P(V)) == (f(w) in V) = L.member_collect
                        r2: (f(w) in V) == any(f(w) in S(n) for n in nat) = L.member_collect
                        r3: (w in U) == any(w in T(n) for n in nat) = L.member_collect
                        for n in nat:
                            r4: (w in T(n)) == (f(w) in S(n)) = L.member_collect
                        r5: any(w in T(n) for n in nat) == any(f(w) in S(n) for n in nat) = by(blast, r4)
                        r6: (w in P(V)) == (w in U) = by(auto, r1, r2, r3, r5)
                    pv: P(V) == U = L.member_ext(r6)
                    vi: V in image_sets(f, D) = by(auto, L.ae_image_mem(D=D, f=f, B=V), pv, uD)
                    vm0: image_measure(f, m, V) == m(P(V)) = L.image_measure_def
                    vm: m(U) == image_measure(f, m, V) = by(vm0, pv)
                    for k in nat:
                        for n in nat:
                            im: image_measure(f, m, S(n)) == m(T(n)) = L.image_measure_def
                            im2: m(T(n)) == image_measure(f, m, S(n)) = by(im)
                            cg2: implies(n < k, m(T(n)) == image_measure(f, m, S(n))) = by(auto, im2)
                        e3: psum(lambda n: m(T(n)), k) == psum(lambda n: image_measure(f, m, S(n)), k) = L.psum_cong(cg2)
                    lm: seq_lim(psum(lambda n: m(T(n))), image_measure(f, m, V)) = by(vm, lim)
                    fl: seq_lim(psum(lambda n: image_measure(f, m, S(n))), image_measure(f, m, V)) = L.seq_lim_same(lm, e3, v=psum(lambda n: image_measure(f, m, S(n))))
                    res: (V in image_sets(f, D)) & seq_lim(psum(lambda n: image_measure(f, m, S(n))), image_measure(f, m, V)) = L.conjI(vi, fl)
                t5: implies(any(all(psum(lambda n: image_measure(f, m, S(n)), k) <= c for k in nat) for c in real), ({y for y in b if any(y in S(n) for n in nat)} in image_sets(f, D)) & seq_lim(psum(lambda n: image_measure(f, m, S(n))), image_measure(f, m, {y for y in b if any(y in S(n) for n in nat)}))) = auto
            t6: implies(all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in b), implies(any(all(psum(lambda n: image_measure(f, m, S(n)), k) <= c for k in nat) for c in real), ({y for y in b if any(y in S(n) for n in nat)} in image_sets(f, D)) & seq_lim(psum(lambda n: image_measure(f, m, S(n))), image_measure(f, m, {y for y in b if any(y in S(n) for n in nat)})))) = auto
        t7: implies(all(S(n) in image_sets(f, D) for n in nat), implies(all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in b), implies(any(all(psum(lambda n: image_measure(f, m, S(n)), k) <= c for k in nat) for c in real), ({y for y in b if any(y in S(n) for n in nat)} in image_sets(f, D)) & seq_lim(psum(lambda n: image_measure(f, m, S(n))), image_measure(f, m, {y for y in b if any(y in S(n) for n in nat)}))))) = auto
    r = L.conjI(ei, L.conjI(iz, L.conjI(nnn, L.conjI(df2, t7))))
    return by(L.is_measure_def, r)


@theorem(theory='convergence_theorems')
def ae_image_level(D: Set[Set[a]], f: Fn[a, b], g: Fn[b, real], c: real):
    "A level of g has finite measure in the image exactly when the level of g after f does."
    show(({y for y in b if c <= g(y)} in image_sets(f, D)) == ({w for w in a if c <= g(f(w))} in D))
    A = {y for y in b if c <= g(y)}
    for w in a:
        q1: (w in {w for w in a if f(w) in A}) == (f(w) in A) = L.member_collect
        q2: (f(w) in A) == (c <= g(f(w))) = L.member_collect
        q3: (w in {w for w in a if c <= g(f(w))}) == (c <= g(f(w))) = L.member_collect
        q4: (w in {w for w in a if f(w) in A}) == (w in {w for w in a if c <= g(f(w))}) = by(auto, q1, q2, q3)
    e: {w for w in a if f(w) in A} == {w for w in a if c <= g(f(w))} = L.member_ext(q4)
    i: (A in image_sets(f, D)) == ({w for w in a if f(w) in A} in D) = L.ae_image_mem
    return by(i, e)


@theorem(theory='convergence_theorems')
def ae_image_stair(D: Set[Set[a]], m: "'a set ⇒ real", f: Fn[a, b], g: Fn[b, real], d: real, K: nat):
    "A step function of g has the same integral under the image as the step function of g after f."
    h, d0, lv = given(is_measure(D, m), 0 < d, all(implies(0 < c, {w for w in a if c <= g(f(w))} in D) for c in real))
    show(any(has_lebesgue_integral(D, m, lambda w: psum(lambda i: d if real(Suc(i)) * d <= g(f(w)) else 0, K), t)
             and has_lebesgue_integral(image_sets(f, D), image_measure(f, m), lambda y: psum(lambda i: d if real(Suc(i)) * d <= g(y) else 0, K), t) for t in real))

    def E(i: nat):
        return {w for w in a if real(Suc(i)) * d <= g(f(w))}

    def F(i: nat):
        return {y for y in b if real(Suc(i)) * d <= g(y)}

    def p(i: nat):
        return d * m(E(i))

    hi: is_measure(image_sets(f, D), image_measure(f, m)) = L.is_measure_image(h)
    dn: 0 <= d = linarith(d0)
    for i in nat:
        n0: 0 <= real(i) = linarith
        si: real(Suc(i)) == real(i) + 1 = L.real_of_nat_Suc
        k1: 0 < real(Suc(i)) = linarith(n0, si)
        k2: 0 < real(Suc(i)) * d = L.real_lt_mul(k1, d0)
        eD: E(i) in D = by(auto, lv, k2)
        fD: F(i) in image_sets(f, D) = by(auto, L.ae_image_level(D=D, f=f, g=g, c=real(Suc(i)) * d), eD)
        ie: has_lebesgue_integral(D, m, lambda w: d if w in E(i) else 0, p(i)) = L.lebesgue_integral_indicator(h, eD, dn)
        v1: image_measure(f, m, F(i)) == m({w for w in a if f(w) in F(i)}) = L.image_measure_def
        for w in a:
            r1: (w in {w for w in a if f(w) in F(i)}) == (f(w) in F(i)) = L.member_collect
            r2: (f(w) in F(i)) == (real(Suc(i)) * d <= g(f(w))) = L.member_collect
            r3: (w in E(i)) == (real(Suc(i)) * d <= g(f(w))) = L.member_collect
            r4: (w in {w for w in a if f(w) in F(i)}) == (w in E(i)) = by(auto, r1, r2, r3)
        v2: {w for w in a if f(w) in F(i)} == E(i) = L.member_ext(r4)
        v3: d * image_measure(f, m, F(i)) == p(i) = by(v1, v2)
        fi0 = L.lebesgue_integral_indicator(hi, fD, dn)
        for y in b:
            s0: (d if y in F(i) else 0) == (d if y in F(i) else 0) = L.eq_refl
        fi: has_lebesgue_integral(image_sets(f, D), image_measure(f, m), lambda y: d if y in F(i) else 0, p(i)) = L.lint_same(fi0, s0, v3)

    def X1(i: nat, w: a):
        return d if w in E(i) else 0

    def Y1(i: nat, y: b):
        return d if y in F(i) else 0

    for i in nat:
        x1: has_lebesgue_integral(D, m, X1(i), p(i)) = ie
        y1: has_lebesgue_integral(image_sets(f, D), image_measure(f, m), Y1(i), p(i)) = fi
    s1 = L.ae_psum_integral(h, x1, k=K)
    s2 = L.ae_psum_integral(hi, y1, k=K)
    for w in a:
        for i in nat:
            c1: (w in E(i)) == (real(Suc(i)) * d <= g(f(w))) = L.member_collect
            c2: X1(i, w) == (d if real(Suc(i)) * d <= g(f(w)) else 0) = by(c1)
            cg: implies(i < K, X1(i, w) == (d if real(Suc(i)) * d <= g(f(w)) else 0)) = by(auto, c2)
        c3: psum(lambda i: X1(i, w), K) == psum(lambda i: d if real(Suc(i)) * d <= g(f(w)) else 0, K) = L.psum_cong(cg)
    for y in b:
        for i in nat:
            c1: (y in F(i)) == (real(Suc(i)) * d <= g(y)) = L.member_collect
            c2: Y1(i, y) == (d if real(Suc(i)) * d <= g(y) else 0) = by(c1)
            cg: implies(i < K, Y1(i, y) == (d if real(Suc(i)) * d <= g(y) else 0)) = by(auto, c2)
        c4: psum(lambda i: Y1(i, y), K) == psum(lambda i: d if real(Suc(i)) * d <= g(y) else 0, K) = L.psum_cong(cg)
    ev: psum(p, K) == psum(p, K) = L.eq_refl
    t1: has_lebesgue_integral(D, m, lambda w: psum(lambda i: d if real(Suc(i)) * d <= g(f(w)) else 0, K), psum(p, K)) = L.lint_same(s1, c3, ev)
    t2: has_lebesgue_integral(image_sets(f, D), image_measure(f, m), lambda y: psum(lambda i: d if real(Suc(i)) * d <= g(y) else 0, K), psum(p, K)) = L.lint_same(s2, c4, ev)
    both = L.conjI(t1, t2)
    return by(both, witness=psum(p, K))


@theorem(theory='convergence_theorems')
def ae_image_le(D: Set[Set[a]], m: "'a set ⇒ real", f: Fn[a, b], g: Fn[b, real], d: real, K: nat, t: real):
    "A step function built from g stays below g where g is nonnegative."
    d0, pos = given(0 < d, all(0 <= g(y) for y in b))
    show(all((psum(lambda i: d if real(Suc(i)) * d <= g(y) else 0, K) <= g(y))
             and implies(g(y) <= real(K) * d, g(y) - d <= psum(lambda i: d if real(Suc(i)) * d <= g(y) else 0, K))
             and (0 <= psum(lambda i: d if real(Suc(i)) * d <= g(y) else 0, K)) for y in b))
    for y in b:
        g0: 0 <= g(y) = pos
        for i in nat:
            q1: implies(real(Suc(i)) * d < g(y), real(Suc(i)) * d <= g(y)) = by(arith)
            q2: implies(real(Suc(i)) * d <= g(y), real(Suc(i)) * d <= g(y)) = auto
        st = L.cond_stair(g0, d0, q1, q2, N=K)
        a0: 0 <= psum(lambda i: d if real(Suc(i)) * d <= g(y) else 0, K) = L.conjD1(st)
        a1: psum(lambda i: d if real(Suc(i)) * d <= g(y) else 0, K) <= g(y) = L.conjD1(L.conjD2(st))
        a2: implies(g(y) <= real(K) * d, g(y) - d <= psum(lambda i: d if real(Suc(i)) * d <= g(y) else 0, K)) = L.conjD2(L.conjD2(L.conjD2(L.conjD2(st))))
        res: (psum(lambda i: d if real(Suc(i)) * d <= g(y) else 0, K) <= g(y)) and implies(g(y) <= real(K) * d, g(y) - d <= psum(lambda i: d if real(Suc(i)) * d <= g(y) else 0, K)) and (0 <= psum(lambda i: d if real(Suc(i)) * d <= g(y) else 0, K)) = L.conjI(a1, L.conjI(a2, a0))


@theorem(theory='convergence_theorems')
def ae_image_nonneg_back(D: Set[Set[a]], m: "'a set ⇒ real", f: Fn[a, b], g: Fn[b, real], r: real):
    "A nonnegative g with g after f integrable is integrable under the image, with an integral that is no larger."
    h, pos, hr = given(is_measure(D, m), all(0 <= g(y) for y in b),
        has_lebesgue_integral(D, m, lambda w: g(f(w)), r))
    show(any(has_lebesgue_integral(image_sets(f, D), image_measure(f, m), g, z) and (z <= r) for z in real))
    hi: is_measure(image_sets(f, D), image_measure(f, m)) = L.is_measure_image(h)
    hd = L.has_lebesgue_integral_def(hr)
    lv0: level_sets(D, lambda w: g(f(w))) = L.conjD1(L.conjD2(hd))
    ld: all(implies(0 < c, ({w for w in a if c <= g(f(w))} in D) & ({w for w in a if g(f(w)) <= -c} in D)) for c in real) = L.level_sets_def(lv0)
    for c in real:
        if 0 < c:
            c0: 0 < c
            l1: ({w for w in a if c <= g(f(w))} in D) & ({w for w in a if g(f(w)) <= -c} in D) = by(ld, c0)
            l3: {w for w in a if c <= g(f(w))} in D = L.conjD1(l1)
            eq = L.ae_image_level(D=D, f=f, g=g, c=c)
            l4: {y for y in b if c <= g(y)} in image_sets(f, D) = by(eq, l3)
        lv: implies(0 < c, {w for w in a if c <= g(f(w))} in D) = l3
        lvi: implies(0 < c, {y for y in b if c <= g(y)} in image_sets(f, D)) = l4

    def X(n: nat, w: a):
        return psum(lambda i: 1 / (real(n) + 1) if real(Suc(i)) * (1 / (real(n) + 1)) <= g(f(w)) else 0, Suc(n) * Suc(n))

    def Y(n: nat, y: b):
        return psum(lambda i: 1 / (real(n) + 1) if real(Suc(i)) * (1 / (real(n) + 1)) <= g(y) else 0, Suc(n) * Suc(n))

    def p(n: nat):
        return lebesgue_integral(image_sets(f, D), image_measure(f, m), lambda y: Y(n, y))

    for n in nat:
        n0: 0 <= real(n) = linarith
        n1: 0 < real(n) + 1 = linarith(n0)
        o1: 0 < 1 = linarith
        d0: 0 < 1 / (real(n) + 1) = L.real_lt_div(o1, n1)
        ex = L.ae_image_stair(h, d0, lv, g=g, K=Suc(n) * Suc(n))
        t, ht = choose(ex)
        hx0: has_lebesgue_integral(D, m, lambda w: X(n, w), t) = L.conjD1(ht)
        hy0: has_lebesgue_integral(image_sets(f, D), image_measure(f, m), lambda y: Y(n, y), t) = L.conjD2(ht)
        pe: p(n) == t = L.lebesgue_integral_eq(hy0)
        hx: has_lebesgue_integral(D, m, lambda w: X(n, w), p(n)) = by(pe, hx0)
        hy: has_lebesgue_integral(image_sets(f, D), image_measure(f, m), lambda y: Y(n, y), p(n)) = by(pe, hy0)
        bd = L.ae_image_le(d0, pos, g=g, K=Suc(n) * Suc(n))
        for w in a:
            bz: (Y(n, f(w)) <= g(f(w))) and implies(g(f(w)) <= real(Suc(n) * Suc(n)) * (1 / (real(n) + 1)), g(f(w)) - 1 / (real(n) + 1) <= Y(n, f(w))) and (0 <= Y(n, f(w))) = bd
            z1: X(n, w) <= g(f(w)) = L.conjD1(bz)
        le: p(n) <= r = L.lebesgue_integral_mono(hx, hr, z1)
        for y in b:
            by0: (Y(n, y) <= g(y)) and implies(g(y) <= real(Suc(n) * Suc(n)) * (1 / (real(n) + 1)), g(y) - 1 / (real(n) + 1) <= Y(n, y)) and (0 <= Y(n, y)) = bd
            x0: 0 <= Y(n, y) = by(by0)
        az: almost_everywhere(image_sets(f, D), image_measure(f, m), lambda y: 0 <= Y(n, y)) = L.ae_all(hi, x0, Q=lambda y: 0 <= Y(n, y))

    for y in b:
        gp: 0 <= g(y) = pos
    rz: random_var(measurable_sets(image_sets(f, D)), g) = L.ae_levels_rv(hi, gp, lvi)
    for y in b:
        ar = L.real_arch_simple(x=g(y))
        K, hK = choose(ar)
        for n in nat:
            if K <= n:
                kn: K <= n
                n0: 0 <= real(n) = linarith
                n1: 0 < real(n) + 1 = linarith(n0)
                nz: ~(real(n) + 1 == 0) = linarith(n1)
                o1: 0 < 1 = linarith
                d0: 0 < 1 / (real(n) + 1) = L.real_lt_div(o1, n1)
                kr: real(K) <= real(n) = by(L.real_of_nat_le, kn)
                sq: real(Suc(n) * Suc(n)) * (1 / (real(n) + 1)) == real(n) + 1 = L.cond_square_step
                gk: g(y) <= real(Suc(n) * Suc(n)) * (1 / (real(n) + 1)) = by(arith, sq, kr, hK)
                bd = L.ae_image_le(d0, pos, g=g, K=Suc(n) * Suc(n))
                bw: (Y(n, y) <= g(y)) and implies(g(y) <= real(Suc(n) * Suc(n)) * (1 / (real(n) + 1)), g(y) - 1 / (real(n) + 1) <= Y(n, y)) and (0 <= Y(n, y)) = bd
                up: Y(n, y) <= g(y) = L.conjD1(bw)
                imp: implies(g(y) <= real(Suc(n) * Suc(n)) * (1 / (real(n) + 1)), g(y) - 1 / (real(n) + 1) <= Y(n, y)) = L.conjD1(L.conjD2(bw))
                lo: g(y) - 1 / (real(n) + 1) <= Y(n, y) = by(auto, imp, gk)
                pair: (g(y) - 1 / (real(n) + 1) <= Y(n, y)) & (Y(n, y) <= g(y)) = L.conjI(lo, up)
            cl: implies(K <= n, (g(y) - 1 / (real(n) + 1) <= Y(n, y)) & (Y(n, y) <= g(y))) = pair
        cv: seq_lim(lambda n: Y(n, y), g(y)) = L.cond_close_limit(cl)
    lim: almost_everywhere(image_sets(f, D), image_measure(f, m), lambda y: seq_lim(lambda n: Y(n, y), g(y))) = L.ae_all(hi, cv, Q=lambda y: seq_lim(lambda n: Y(n, y), g(y)))
    for d in real:
        if r < d:
            rd: r < d
            for M in nat:
                k0: M <= M = linarith
                q1: p(M) <= r = le
                q2: p(M) <= d = linarith(q1, rd)
                ev: any((M <= n) and (p(n) <= d) for n in nat) = by(L.conjI(k0, q2), witness=M)
        oft: implies(r < d, all(any((M <= n) and (p(n) <= d) for n in nat) for M in nat)) = ev
    return L.fatou_limit(hi, hy, az, rz, lim, oft, X=Y, p=p, Z=g, c=r)


@theorem(theory='convergence_theorems')
def ae_image_nonneg(D: Set[Set[a]], m: "'a set ⇒ real", f: Fn[a, b], g: Fn[b, real], r: real):
    "A nonnegative function that is integrable under the image has, after f, an integral that is no larger."
    h, pos, hr = given(is_measure(D, m), all(0 <= g(y) for y in b),
        has_lebesgue_integral(image_sets(f, D), image_measure(f, m), g, r))
    show(any(has_lebesgue_integral(D, m, lambda w: g(f(w)), z) and (z <= r) for z in real))
    hi: is_measure(image_sets(f, D), image_measure(f, m)) = L.is_measure_image(h)
    hd = L.has_lebesgue_integral_def(hr)
    lv0: level_sets(image_sets(f, D), g) = L.conjD1(L.conjD2(hd))
    ld: all(implies(0 < c, ({y for y in b if c <= g(y)} in image_sets(f, D)) & ({y for y in b if g(y) <= -c} in image_sets(f, D))) for c in real) = L.level_sets_def(lv0)
    for c in real:
        if 0 < c:
            c0: 0 < c
            l1: ({y for y in b if c <= g(y)} in image_sets(f, D)) & ({y for y in b if g(y) <= -c} in image_sets(f, D)) = by(ld, c0)
            l2: {y for y in b if c <= g(y)} in image_sets(f, D) = L.conjD1(l1)
            eq = L.ae_image_level(D=D, f=f, g=g, c=c)
            l3: {w for w in a if c <= g(f(w))} in D = by(eq, l2)
        lv: implies(0 < c, {w for w in a if c <= g(f(w))} in D) = l3

    def X(n: nat, w: a):
        return psum(lambda i: 1 / (real(n) + 1) if real(Suc(i)) * (1 / (real(n) + 1)) <= g(f(w)) else 0, Suc(n) * Suc(n))

    def Y(n: nat, y: b):
        return psum(lambda i: 1 / (real(n) + 1) if real(Suc(i)) * (1 / (real(n) + 1)) <= g(y) else 0, Suc(n) * Suc(n))

    def p(n: nat):
        return lebesgue_integral(D, m, lambda w: X(n, w))

    for n in nat:
        n0: 0 <= real(n) = linarith
        n1: 0 < real(n) + 1 = linarith(n0)
        o1: 0 < 1 = linarith
        d0: 0 < 1 / (real(n) + 1) = L.real_lt_div(o1, n1)
        ex = L.ae_image_stair(h, d0, lv, g=g, K=Suc(n) * Suc(n))
        t, ht = choose(ex)
        hx0: has_lebesgue_integral(D, m, lambda w: X(n, w), t) = L.conjD1(ht)
        hy0: has_lebesgue_integral(image_sets(f, D), image_measure(f, m), lambda y: Y(n, y), t) = L.conjD2(ht)
        pe: p(n) == t = L.lebesgue_integral_eq(hx0)
        hx: has_lebesgue_integral(D, m, lambda w: X(n, w), p(n)) = by(pe, hx0)
        hy: has_lebesgue_integral(image_sets(f, D), image_measure(f, m), lambda y: Y(n, y), p(n)) = by(pe, hy0)
        bd = L.ae_image_le(d0, pos, g=g, K=Suc(n) * Suc(n))
        for y in b:
            by0: (Y(n, y) <= g(y)) and implies(g(y) <= real(Suc(n) * Suc(n)) * (1 / (real(n) + 1)), g(y) - 1 / (real(n) + 1) <= Y(n, y)) and (0 <= Y(n, y)) = bd
            z1: Y(n, y) <= g(y) = L.conjD1(by0)
        le: p(n) <= r = L.lebesgue_integral_mono(hy, hr, z1)
        for w in a:
            bw: (Y(n, f(w)) <= g(f(w))) and implies(g(f(w)) <= real(Suc(n) * Suc(n)) * (1 / (real(n) + 1)), g(f(w)) - 1 / (real(n) + 1) <= Y(n, f(w))) and (0 <= Y(n, f(w))) = bd
            x0: 0 <= X(n, w) = by(bw)
        az: almost_everywhere(D, m, lambda w: 0 <= X(n, w)) = L.ae_all(h, x0, Q=lambda w: 0 <= X(n, w))

    for w in a:
        gp: 0 <= g(f(w)) = pos
    rz: random_var(measurable_sets(D), lambda w: g(f(w))) = L.ae_levels_rv(h, gp, lv)
    for w in a:
        ar = L.real_arch_simple(x=g(f(w)))
        K, hK = choose(ar)
        for n in nat:
            if K <= n:
                kn: K <= n
                n0: 0 <= real(n) = linarith
                n1: 0 < real(n) + 1 = linarith(n0)
                nz: ~(real(n) + 1 == 0) = linarith(n1)
                o1: 0 < 1 = linarith
                d0: 0 < 1 / (real(n) + 1) = L.real_lt_div(o1, n1)
                kr: real(K) <= real(n) = by(L.real_of_nat_le, kn)
                sq: real(Suc(n) * Suc(n)) * (1 / (real(n) + 1)) == real(n) + 1 = L.cond_square_step
                gk: g(f(w)) <= real(Suc(n) * Suc(n)) * (1 / (real(n) + 1)) = by(arith, sq, kr, hK)
                bd = L.ae_image_le(d0, pos, g=g, K=Suc(n) * Suc(n))
                bw: (Y(n, f(w)) <= g(f(w))) and implies(g(f(w)) <= real(Suc(n) * Suc(n)) * (1 / (real(n) + 1)), g(f(w)) - 1 / (real(n) + 1) <= Y(n, f(w))) and (0 <= Y(n, f(w))) = bd
                up: Y(n, f(w)) <= g(f(w)) = L.conjD1(bw)
                imp: implies(g(f(w)) <= real(Suc(n) * Suc(n)) * (1 / (real(n) + 1)), g(f(w)) - 1 / (real(n) + 1) <= Y(n, f(w))) = L.conjD1(L.conjD2(bw))
                lo: g(f(w)) - 1 / (real(n) + 1) <= Y(n, f(w)) = by(auto, imp, gk)
                pair: (g(f(w)) - 1 / (real(n) + 1) <= X(n, w)) & (X(n, w) <= g(f(w))) = L.conjI(lo, up)
            cl: implies(K <= n, (g(f(w)) - 1 / (real(n) + 1) <= X(n, w)) & (X(n, w) <= g(f(w)))) = pair
        cv: seq_lim(lambda n: X(n, w), g(f(w))) = L.cond_close_limit(cl)
    lim: almost_everywhere(D, m, lambda w: seq_lim(lambda n: X(n, w), g(f(w)))) = L.ae_all(h, cv, Q=lambda w: seq_lim(lambda n: X(n, w), g(f(w))))
    for d in real:
        if r < d:
            rd: r < d
            for M in nat:
                k0: M <= M = linarith
                q1: p(M) <= r = le
                q2: p(M) <= d = linarith(q1, rd)
                ev: any((M <= n) and (p(n) <= d) for n in nat) = by(L.conjI(k0, q2), witness=M)
        oft: implies(r < d, all(any((M <= n) and (p(n) <= d) for n in nat) for M in nat)) = ev
    return L.fatou_limit(h, hx, az, rz, lim, oft, X=X, p=p, Z=lambda w: g(f(w)), c=r)


@theorem(theory='convergence_theorems')
def ae_image_exact(D: Set[Set[a]], m: "'a set ⇒ real", f: Fn[a, b], g: Fn[b, real], r: real):
    "For a nonnegative g the two integrals are the same."
    h, pos = given(is_measure(D, m), all(0 <= g(y) for y in b))
    show(has_lebesgue_integral(image_sets(f, D), image_measure(f, m), g, r) == has_lebesgue_integral(D, m, lambda w: g(f(w)), r))
    if has_lebesgue_integral(image_sets(f, D), image_measure(f, m), g, r):
        hr: has_lebesgue_integral(image_sets(f, D), image_measure(f, m), g, r)
        e1 = L.ae_image_nonneg(h, pos, hr)
        z, hz = choose(e1)
        i1: has_lebesgue_integral(D, m, lambda w: g(f(w)), z) = L.conjD1(hz)
        le1: z <= r = L.conjD2(hz)
        e2 = L.ae_image_nonneg_back(h, pos, i1)
        v, hv = choose(e2)
        i2: has_lebesgue_integral(image_sets(f, D), image_measure(f, m), g, v) = L.conjD1(hv)
        le2: v <= z = L.conjD2(hv)
        u: v == r = L.lebesgue_integral_unique(i2, hr)
        eq: r == z = linarith(le1, le2, u)
        res: has_lebesgue_integral(D, m, lambda w: g(f(w)), r) = by(eq, i1)
    one: implies(has_lebesgue_integral(image_sets(f, D), image_measure(f, m), g, r), has_lebesgue_integral(D, m, lambda w: g(f(w)), r)) = res
    if has_lebesgue_integral(D, m, lambda w: g(f(w)), r):
        hr2: has_lebesgue_integral(D, m, lambda w: g(f(w)), r)
        e3 = L.ae_image_nonneg_back(h, pos, hr2)
        z, hz = choose(e3)
        i3: has_lebesgue_integral(image_sets(f, D), image_measure(f, m), g, z) = L.conjD1(hz)
        le3: z <= r = L.conjD2(hz)
        e4 = L.ae_image_nonneg(h, pos, i3)
        v, hv = choose(e4)
        i4: has_lebesgue_integral(D, m, lambda w: g(f(w)), v) = L.conjD1(hv)
        le4: v <= z = L.conjD2(hv)
        u2: v == r = L.lebesgue_integral_unique(i4, hr2)
        eq2: r == z = linarith(le3, le4, u2)
        res2: has_lebesgue_integral(image_sets(f, D), image_measure(f, m), g, r) = by(eq2, i3)
    two: implies(has_lebesgue_integral(D, m, lambda w: g(f(w)), r), has_lebesgue_integral(image_sets(f, D), image_measure(f, m), g, r)) = res2
    return L.iffI(one, two)


@theorem(theory='convergence_theorems')
def ae_parts(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real):
    "The positive and negative parts of an integrable function are integrable."
    hr = given(has_lebesgue_integral(D, m, X, r))
    show(any(has_lebesgue_integral(D, m, lambda w: (abs(X(w)) + X(w)) / 2, (s + r) / 2)
             and has_lebesgue_integral(D, m, lambda w: (abs(X(w)) - X(w)) / 2, (s - r) / 2) for s in real))
    ex = L.lebesgue_integral_abs(hr)
    s, hs = choose(ex)
    ha: has_lebesgue_integral(D, m, lambda w: abs(X(w)), s) = L.conjD1(hs)
    sm = L.lebesgue_integral_add(ha, hr)
    df = L.lebesgue_integral_sub(ha, hr)
    sm2 = L.lebesgue_integral_scale(sm, c=1 / 2)
    df2 = L.lebesgue_integral_scale(df, c=1 / 2)
    for w in a:
        q1: 1 / 2 * (abs(X(w)) + X(w)) == (abs(X(w)) + X(w)) / 2 = ring
        q2: 1 / 2 * (abs(X(w)) - X(w)) == (abs(X(w)) - X(w)) / 2 = ring
    v1: 1 / 2 * (s + r) == (s + r) / 2 = ring
    v2: 1 / 2 * (s - r) == (s - r) / 2 = ring
    p1: has_lebesgue_integral(D, m, lambda w: (abs(X(w)) + X(w)) / 2, (s + r) / 2) = L.lint_same(sm2, q1, v1)
    p2: has_lebesgue_integral(D, m, lambda w: (abs(X(w)) - X(w)) / 2, (s - r) / 2) = L.lint_same(df2, q2, v2)
    both = L.conjI(p1, p2)
    return by(both, witness=s)


@theorem(theory='convergence_theorems')
def lebesgue_integral_image(D: Set[Set[a]], m: "'a set ⇒ real", f: Fn[a, b], g: Fn[b, real], r: real):
    "Change of variables: g has integral r under the image measure exactly when g after f has integral r (Tao, Exercise 1.4.38)."
    h = given(is_measure(D, m))
    show(has_lebesgue_integral(image_sets(f, D), image_measure(f, m), g, r) == has_lebesgue_integral(D, m, lambda w: g(f(w)), r))

    def P(y: b):
        return (abs(g(y)) + g(y)) / 2

    def N(y: b):
        return (abs(g(y)) - g(y)) / 2

    for y in b:
        p0: 0 <= P(y) = by(arith)
        n0: 0 <= N(y) = by(arith)
        dd: P(y) - N(y) == g(y) = by(arith)
    if has_lebesgue_integral(image_sets(f, D), image_measure(f, m), g, r):
        hr: has_lebesgue_integral(image_sets(f, D), image_measure(f, m), g, r)
        ex = L.ae_parts(hr)
        s, hs = choose(ex)
        a1: has_lebesgue_integral(image_sets(f, D), image_measure(f, m), P, (s + r) / 2) = L.conjD1(hs)
        a2: has_lebesgue_integral(image_sets(f, D), image_measure(f, m), N, (s - r) / 2) = L.conjD2(hs)
        e1 = L.ae_image_exact(h, p0, f=f, g=P, r=(s + r) / 2)
        e2 = L.ae_image_exact(h, n0, f=f, g=N, r=(s - r) / 2)
        b1: has_lebesgue_integral(D, m, lambda w: P(f(w)), (s + r) / 2) = by(e1, a1)
        b2: has_lebesgue_integral(D, m, lambda w: N(f(w)), (s - r) / 2) = by(e2, a2)
        su = L.lebesgue_integral_sub(b1, b2)
        for w in a:
            q: P(f(w)) - N(f(w)) == g(f(w)) = dd
        v: (s + r) / 2 - (s - r) / 2 == r = ring
        res: has_lebesgue_integral(D, m, lambda w: g(f(w)), r) = L.lint_same(su, q, v)
    one: implies(has_lebesgue_integral(image_sets(f, D), image_measure(f, m), g, r), has_lebesgue_integral(D, m, lambda w: g(f(w)), r)) = res
    if has_lebesgue_integral(D, m, lambda w: g(f(w)), r):
        hr2: has_lebesgue_integral(D, m, lambda w: g(f(w)), r)
        ex2 = L.ae_parts(hr2)
        s, hs = choose(ex2)
        c1: has_lebesgue_integral(D, m, lambda w: P(f(w)), (s + r) / 2) = L.conjD1(hs)
        c2: has_lebesgue_integral(D, m, lambda w: N(f(w)), (s - r) / 2) = L.conjD2(hs)
        e3 = L.ae_image_exact(h, p0, f=f, g=P, r=(s + r) / 2)
        e4 = L.ae_image_exact(h, n0, f=f, g=N, r=(s - r) / 2)
        d1: has_lebesgue_integral(image_sets(f, D), image_measure(f, m), P, (s + r) / 2) = by(e3, c1)
        d2: has_lebesgue_integral(image_sets(f, D), image_measure(f, m), N, (s - r) / 2) = by(e4, c2)
        su2 = L.lebesgue_integral_sub(d1, d2)
        v2: (s + r) / 2 - (s - r) / 2 == r = ring
        res2: has_lebesgue_integral(image_sets(f, D), image_measure(f, m), g, r) = L.lint_same(su2, dd, v2)
    two: implies(has_lebesgue_integral(D, m, lambda w: g(f(w)), r), has_lebesgue_integral(image_sets(f, D), image_measure(f, m), g, r)) = res2
    return L.iffI(one, two)




@theorem(theory='convergence_theorems')
def ae_completion_mem(D: Set[Set[a]], m: "'a set ⇒ real", A: Set[a]):
    "A set is in the completion exactly when it lies between two sets of D that differ by a null set."
    show((A in completion_sets(D, m)) == any(any((B in D) and (C in D) and (B <= A) and (A <= C) and (m(diff(C, B)) == 0) for C in sets) for B in sets))
    e1: completion_sets(D, m) == {E for E in sets if any(any((B in D) and (C in D) and (B <= E) and (E <= C) and (m(diff(C, B)) == 0) for C in sets) for B in sets)} = L.completion_sets_def
    e2: (A in {E for E in sets if any(any((B in D) and (C in D) and (B <= E) and (E <= C) and (m(diff(C, B)) == 0) for C in sets) for B in sets)}) == any(any((B in D) and (C in D) and (B <= A) and (A <= C) and (m(diff(C, B)) == 0) for C in sets) for B in sets) = L.member_collect
    return by(e1, e2)


@theorem(theory='convergence_theorems')
def ae_completion_intro(D: Set[Set[a]], m: "'a set ⇒ real", A: Set[a], B: Set[a], C: Set[a]):
    "Two sets of D around A that differ by a null set put A in the completion."
    bD, cD, sb, sc, z = given(B in D, C in D, B <= A, A <= C, m(diff(C, B)) == 0)
    show(A in completion_sets(D, m))
    w1: any((B in D) and (C2 in D) and (B <= A) and (A <= C2) and (m(diff(C2, B)) == 0) for C2 in sets) = by(L.conjI(bD, L.conjI(cD, L.conjI(sb, L.conjI(sc, z)))), witness=C)
    w2: any(any((B2 in D) and (C2 in D) and (B2 <= A) and (A <= C2) and (m(diff(C2, B2)) == 0) for C2 in sets) for B2 in sets) = by(w1, witness=B)
    eq = L.ae_completion_mem(D=D, m=m, A=A)
    return by(eq, w2)


@theorem(theory='convergence_theorems')
def ae_completion_same(D: Set[Set[a]], m: "'a set ⇒ real", B: Set[a], C: Set[a]):
    "Two sets of D, one inside the other with a null difference, have the same measure."
    h, bD, cD, sb, z = given(is_measure(D, m), B in D, C in D, B <= C, m(diff(C, B)) == 0)
    show(m(C) == m(B))
    s1: all(implies(w in B, w in C) for w in a) = by(L.subset_def, sb)
    for w in a:
        i1: implies(w in B, w in C) = by(auto, s1)
        u: (w in C) == ((w in B) or (w in C)) = by(taut, i1)
    t = L.measure_union(h, bD, cD, u)
    v: m(C) == m(B) + m(diff(C, B)) = L.conjD2(t)
    return by(arith, v, z)


@theorem(theory='convergence_theorems')
def ae_completion_value(D: Set[Set[a]], m: "'a set ⇒ real", A: Set[a], B: Set[a], C: Set[a]):
    "The completion gives a set the measure of any set of D inside it that differs from an outer one by a null set."
    h, bD, cD, sb, sc, z = given(is_measure(D, m), B in D, C in D, B <= A, A <= C, m(diff(C, B)) == 0)
    show(completion_measure(D, m, A) == m(B))
    bc: B <= C = L.subset_trans(sb, sc)
    mc: m(C) == m(B) = L.ae_completion_same(h, bD, cD, bc, z)
    for r in real:
        if any(any((B2 in D) and (C2 in D) and (B2 <= A) and (A <= C2) and (m(diff(C2, B2)) == 0) and (r == m(B2)) for C2 in sets) for B2 in sets):
            ex: any(any((B2 in D) and (C2 in D) and (B2 <= A) and (A <= C2) and (m(diff(C2, B2)) == 0) and (r == m(B2)) for C2 in sets) for B2 in sets)
            B1, e1 = choose(ex)
            C1, e2 = choose(e1)
            bD1: B1 in D = L.conjD1(e2)
            cD1: C1 in D = L.conjD1(L.conjD2(e2))
            sb1: B1 <= A = L.conjD1(L.conjD2(L.conjD2(e2)))
            sc1: A <= C1 = L.conjD1(L.conjD2(L.conjD2(L.conjD2(e2))))
            z1: m(diff(C1, B1)) == 0 = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(e2)))))
            rv1: r == m(B1) = L.conjD2(L.conjD2(L.conjD2(L.conjD2(L.conjD2(e2)))))
            b1c: B1 <= C1 = L.subset_trans(sb1, sc1)
            mc1: m(C1) == m(B1) = L.ae_completion_same(h, bD1, cD1, b1c, z1)
            x1: B1 <= C = L.subset_trans(sb1, sc)
            x2: B <= C1 = L.subset_trans(sb, sc1)
            y1: all(implies(w in B1, w in C) for w in a) = by(L.subset_def, x1)
            y2: all(implies(w in B, w in C1) for w in a) = by(L.subset_def, x2)
            l1: m(B1) <= m(C) = L.measure_mono(h, bD1, cD, y1)
            l2: m(B) <= m(C1) = L.measure_mono(h, bD, cD1, y2)
            res: r == m(B) = linarith(l1, l2, mc, mc1, rv1)
        u: implies(any(any((B2 in D) and (C2 in D) and (B2 <= A) and (A <= C2) and (m(diff(C2, B2)) == 0) and (r == m(B2)) for C2 in sets) for B2 in sets), r == m(B)) = res
    rf2: m(B) == m(B) = L.eq_refl
    ev0: any((B in D) and (C2 in D) and (B <= A) and (A <= C2) and (m(diff(C2, B)) == 0) and (m(B) == m(B)) for C2 in sets) = by(L.conjI(bD, L.conjI(cD, L.conjI(sb, L.conjI(sc, L.conjI(z, rf2))))), witness=C)
    ev: any(any((B2 in D) and (C2 in D) and (B2 <= A) and (A <= C2) and (m(diff(C2, B2)) == 0) and (m(B) == m(B2)) for C2 in sets) for B2 in sets) = by(ev0, witness=B)
    k: The(Fn[real, bool](lambda r: any(any((B2 in D) and (C2 in D) and (B2 <= A) and (A <= C2) and (m(diff(C2, B2)) == 0) and (r == m(B2)) for C2 in sets) for B2 in sets))) == m(B) = L.the_equality(ev, u)
    return by(L.completion_measure_def, k)


@theorem(theory='convergence_theorems')
def ae_completion_extends(D: Set[Set[a]], m: "'a set ⇒ real", A: Set[a]):
    "The completion extends the measure."
    h, aD = given(is_measure(D, m), A in D)
    show((A in completion_sets(D, m)) and (completion_measure(D, m, A) == m(A)))
    rf: A <= A = L.subset_refl
    for w in a:
        d1: (w in diff(A, A)) == ((w in A) & ~(w in A)) = L.member_diff
        d2: ~(w in Set[a]()) = L.member_empty
        ne: (w in diff(A, A)) == (w in Set[a]()) = by(taut, d1, d2)
    de: diff(A, A) == Set[a]() = L.member_ext(ne)
    z0 = L.measure_empty(h)
    mz: m(Set[a]()) == 0 = L.conjD2(z0)
    z: m(diff(A, A)) == 0 = by(de, mz)
    c1 = L.ae_completion_intro(aD, aD, rf, rf, z)
    c2: completion_measure(D, m, A) == m(A) = L.ae_completion_value(h, aD, aD, rf, rf, z)
    return L.conjI(c1, c2)


@theorem(theory='convergence_theorems')
def ae_completion_parts(D: Set[Set[a]], m: "'a set ⇒ real", A: Set[a]):
    "A set of the completion lies between two sets of D that differ by a null set and give its measure."
    h, aM = given(is_measure(D, m), A in completion_sets(D, m))
    show(any(any((B in D) and (C in D) and (B <= A) and (A <= C) and (m(diff(C, B)) == 0) and (completion_measure(D, m, A) == m(B)) for C in sets) for B in sets))
    eq = L.ae_completion_mem(D=D, m=m, A=A)
    ex: any(any((B in D) and (C in D) and (B <= A) and (A <= C) and (m(diff(C, B)) == 0) for C in sets) for B in sets) = by(eq, aM)
    B, e1 = choose(ex)
    C, e2 = choose(e1)
    bD: B in D = L.conjD1(e2)
    cD: C in D = L.conjD1(L.conjD2(e2))
    sb: B <= A = L.conjD1(L.conjD2(L.conjD2(e2)))
    sc: A <= C = L.conjD1(L.conjD2(L.conjD2(L.conjD2(e2))))
    z: m(diff(C, B)) == 0 = L.conjD2(L.conjD2(L.conjD2(L.conjD2(e2))))
    v: completion_measure(D, m, A) == m(B) = L.ae_completion_value(h, bD, cD, sb, sc, z)
    w1: any((B in D) and (C2 in D) and (B <= A) and (A <= C2) and (m(diff(C2, B)) == 0) and (completion_measure(D, m, A) == m(B)) for C2 in sets) = by(L.conjI(bD, L.conjI(cD, L.conjI(sb, L.conjI(sc, L.conjI(z, v))))), witness=C)
    return by(w1, witness=B)


@theorem(theory='convergence_theorems')
def is_measure_completion(D: Set[Set[a]], m: "'a set ⇒ real"):
    "The completion of a measure is a measure (Tao, Lemma 1.4.29)."
    h = given(is_measure(D, m))
    show(is_measure(completion_sets(D, m), completion_measure(D, m)))
    E = completion_sets(D, m)
    k = completion_measure(D, m)
    z0 = L.measure_empty(h)
    eD: Set[a]() in D = L.conjD1(z0)
    ex0 = L.ae_completion_extends(h, eD)
    eE: Set[a]() in E = L.conjD1(ex0)
    ez: k(Set[a]()) == m(Set[a]()) = L.conjD2(ex0)
    mz: m(Set[a]()) == 0 = L.conjD2(z0)
    ez0: k(Set[a]()) == 0 = by(ez, mz)
    for A in sets:
        if A in E:
            aE: A in E
            pa = L.ae_completion_parts(h, aE)
            B, e1 = choose(pa)
            C, e2 = choose(e1)
            bD: B in D = L.conjD1(e2)
            v: k(A) == m(B) = L.conjD2(L.conjD2(L.conjD2(L.conjD2(L.conjD2(e2)))))
            n0: 0 <= m(B) = L.measure_nonneg(h, bD)
            nn: 0 <= k(A) = by(v, n0)
        nnn: implies(A in E, 0 <= k(A)) = nn
    for A in sets:
        for A2 in sets:
            if A in E:
                aE: A in E
                if A2 in E:
                    a2E: A2 in E
                    pa = L.ae_completion_parts(h, aE)
                    B1, e1 = choose(pa)
                    C1, e2 = choose(e1)
                    bD1: B1 in D = L.conjD1(e2)
                    cD1: C1 in D = L.conjD1(L.conjD2(e2))
                    sb1: B1 <= A = L.conjD1(L.conjD2(L.conjD2(e2)))
                    sc1: A <= C1 = L.conjD1(L.conjD2(L.conjD2(L.conjD2(e2))))
                    z1: m(diff(C1, B1)) == 0 = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(e2)))))
                    pb = L.ae_completion_parts(h, a2E)
                    B2, f1 = choose(pb)
                    C2, f2 = choose(f1)
                    bD2: B2 in D = L.conjD1(f2)
                    cD2: C2 in D = L.conjD1(L.conjD2(f2))
                    sb2: B2 <= A2 = L.conjD1(L.conjD2(L.conjD2(f2)))
                    sc2: A2 <= C2 = L.conjD1(L.conjD2(L.conjD2(L.conjD2(f2))))
                    z2: m(diff(C2, B2)) == 0 = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(f2)))))
                    B = diff(B1, C2)
                    C = diff(C1, B2)
                    bD: B in D = L.measure_diff(h, bD1, cD2)
                    cD: C in D = L.measure_diff(h, cD1, bD2)
                    y1: all(implies(w in B1, w in A) for w in a) = by(L.subset_def, sb1)
                    y2: all(implies(w in A, w in C1) for w in a) = by(L.subset_def, sc1)
                    y3: all(implies(w in B2, w in A2) for w in a) = by(L.subset_def, sb2)
                    y4: all(implies(w in A2, w in C2) for w in a) = by(L.subset_def, sc2)
                    for w in a:
                        p1: (w in B) == ((w in B1) & ~(w in C2)) = L.member_diff
                        p2: (w in C) == ((w in C1) & ~(w in B2)) = L.member_diff
                        p3: (w in diff(A, A2)) == ((w in A) & ~(w in A2)) = L.member_diff
                        i1: implies(w in B1, w in A) = by(auto, y1)
                        i2: implies(w in A, w in C1) = by(auto, y2)
                        i3: implies(w in B2, w in A2) = by(auto, y3)
                        i4: implies(w in A2, w in C2) = by(auto, y4)
                        s1: implies(w in B, w in diff(A, A2)) = by(taut, p1, p3, i1, i4)
                        s2: implies(w in diff(A, A2), w in C) = by(taut, p2, p3, i2, i3)
                    sb: B <= diff(A, A2) = L.subsetI(s1)
                    sc: diff(A, A2) <= C = L.subsetI(s2)
                    d1D: diff(C1, B1) in D = L.measure_diff(h, cD1, bD1)
                    d2D: diff(C2, B2) in D = L.measure_diff(h, cD2, bD2)
                    U = diff(C1, B1) | diff(C2, B2)
                    for w in a:
                        uu: (w in U) == ((w in diff(C1, B1)) | (w in diff(C2, B2))) = L.member_union_iff
                    um = L.measure_union(h, d1D, d2D, uu)
                    uD: U in D = L.conjD1(um)
                    uv: m(U) == m(diff(C1, B1)) + m(diff(diff(C2, B2), diff(C1, B1))) = L.conjD2(um)
                    d3D: diff(diff(C2, B2), diff(C1, B1)) in D = L.measure_diff(h, d2D, d1D)
                    for w in a:
                        q0: (w in diff(diff(C2, B2), diff(C1, B1))) == ((w in diff(C2, B2)) & ~(w in diff(C1, B1))) = L.member_diff
                        q1: implies(w in diff(diff(C2, B2), diff(C1, B1)), w in diff(C2, B2)) = by(taut, q0)
                    le3: m(diff(diff(C2, B2), diff(C1, B1))) <= m(diff(C2, B2)) = L.measure_mono(h, d3D, d2D, q1)
                    n3: 0 <= m(diff(diff(C2, B2), diff(C1, B1))) = L.measure_nonneg(h, d3D)
                    um0: m(U) == 0 = linarith(uv, le3, n3, z1, z2)
                    dD: diff(C, B) in D = L.measure_diff(h, cD, bD)
                    for w in a:
                        r1: (w in diff(C, B)) == ((w in C) & ~(w in B)) = L.member_diff
                        r2: (w in C) == ((w in C1) & ~(w in B2)) = L.member_diff
                        r3: (w in B) == ((w in B1) & ~(w in C2)) = L.member_diff
                        r4: (w in diff(C1, B1)) == ((w in C1) & ~(w in B1)) = L.member_diff
                        r5: (w in diff(C2, B2)) == ((w in C2) & ~(w in B2)) = L.member_diff
                        r6: (w in U) == ((w in diff(C1, B1)) | (w in diff(C2, B2))) = L.member_union_iff
                        r7: implies(w in diff(C, B), w in U) = by(taut, r1, r2, r3, r4, r5, r6)
                    led: m(diff(C, B)) <= m(U) = L.measure_mono(h, dD, uD, r7)
                    nd: 0 <= m(diff(C, B)) = L.measure_nonneg(h, dD)
                    zz: m(diff(C, B)) == 0 = linarith(led, nd, um0)
                    res: diff(A, A2) in E = L.ae_completion_intro(bD, cD, sb, sc, zz)
                df1: implies(A2 in E, diff(A, A2) in E) = auto
            df2: implies(A in E, implies(A2 in E, diff(A, A2) in E)) = auto
    for S in setseqs:
        if all(S(n) in E for n in nat):
            s1: all(S(n) in E for n in nat)
            if all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a):
                s2: all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a)
                if any(all(psum(lambda n: k(S(n)), t) <= c for t in nat) for c in real):
                    c, hc = choose(any(all(psum(lambda n: k(S(n)), t) <= c for t in nat) for c in real))
                    for n in nat:
                        sE: S(n) in E = s1
                        ex: any(any((B in D) and (C in D) and (B <= S(n)) and (S(n) <= C) and (m(diff(C, B)) == 0) and (k(S(n)) == m(B)) for C in sets) for B in sets) = L.ae_completion_parts(h, sE)
                    sk: any(all(any((Bs(n) in D) and (C in D) and (Bs(n) <= S(n)) and (S(n) <= C) and (m(diff(C, Bs(n))) == 0) and (k(S(n)) == m(Bs(n))) for C in sets) for n in nat) for Bs in setseqs) = by(L.skolem_thm, ex)
                    Bs, pb = choose(sk)
                    for n in nat:
                        ex2: any((Bs(n) in D) and (C in D) and (Bs(n) <= S(n)) and (S(n) <= C) and (m(diff(C, Bs(n))) == 0) and (k(S(n)) == m(Bs(n))) for C in sets) = pb
                    sk2: any(all((Bs(n) in D) and (Cs(n) in D) and (Bs(n) <= S(n)) and (S(n) <= Cs(n)) and (m(diff(Cs(n), Bs(n))) == 0) and (k(S(n)) == m(Bs(n))) for n in nat) for Cs in setseqs) = by(L.skolem_thm, ex2)
                    Cs, pc = choose(sk2)
                    for n in nat:
                        p0: (Bs(n) in D) and (Cs(n) in D) and (Bs(n) <= S(n)) and (S(n) <= Cs(n)) and (m(diff(Cs(n), Bs(n))) == 0) and (k(S(n)) == m(Bs(n))) = pc
                        bD: Bs(n) in D = L.conjD1(p0)
                        cD: Cs(n) in D = L.conjD1(L.conjD2(p0))
                        sb: Bs(n) <= S(n) = L.conjD1(L.conjD2(L.conjD2(p0)))
                        sc: S(n) <= Cs(n) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(p0))))
                        zz: m(diff(Cs(n), Bs(n))) == 0 = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(p0)))))
                        kv: k(S(n)) == m(Bs(n)) = L.conjD2(L.conjD2(L.conjD2(L.conjD2(L.conjD2(p0)))))
                        z1: all(implies(w in Bs(n), w in S(n)) for w in a) = by(L.subset_def, sb)
                        z2: all(implies(w in S(n), w in Cs(n)) for w in a) = by(L.subset_def, sc)
                        dD: diff(Cs(n), Bs(n)) in D = L.measure_diff(h, cD, bD)
                    for i in nat:
                        for j in nat:
                            for v in a:
                                y1: implies(v in Bs(i), v in S(i)) = by(auto, z1)
                                y2: implies(v in Bs(j), v in S(j)) = by(auto, z1)
                                if (v in Bs(i)) & (v in Bs(j)):
                                    c0: (v in Bs(i)) & (v in Bs(j))
                                    q1: v in S(i) = by(auto, y1, c0)
                                    q2: v in S(j) = by(auto, y2, c0)
                                    both = L.conjI(q1, q2)
                                    r0: i == j = by(s2, both)
                                dj: implies((v in Bs(i)) & (v in Bs(j)), i == j) = r0
                    for t in nat:
                        for n in nat:
                            e0: k(S(n)) == m(Bs(n)) = kv
                            cg: implies(n < t, k(S(n)) == m(Bs(n))) = by(auto, e0)
                        e1: psum(lambda n: k(S(n)), t) == psum(lambda n: m(Bs(n)), t) = L.psum_cong(cg)
                        hk: psum(lambda n: k(S(n)), t) <= c = hc
                        bk: psum(lambda n: m(Bs(n)), t) <= c = by(e1, hk)
                    ct = L.measure_count(h, bD, dj, bk, S=Bs)
                    UB = {w for w in a if any(w in Bs(n) for n in nat)}
                    US = {w for w in a if any(w in S(n) for n in nat)}
                    ubD: UB in D = L.conjD1(ct)
                    lim: seq_lim(psum(lambda n: m(Bs(n))), m(UB)) = L.conjD2(ct)
                    N = {w for w in a if any(w in diff(Cs(n), Bs(n)) for n in nat)}
                    for w in a:
                        nm: (w in N) == any(w in diff(Cs(n), Bs(n)) for n in nat) = L.member_collect
                    nu = L.measure_null_union(h, dD, zz, nm)
                    nD: N in D = L.conjD1(nu)
                    nz: m(N) == 0 = L.conjD2(nu)
                    V = UB | N
                    for w in a:
                        vm: (w in V) == ((w in UB) | (w in N)) = L.member_union_iff
                    um = L.measure_union(h, ubD, nD, vm)
                    vD: V in D = L.conjD1(um)
                    uv: m(V) == m(UB) + m(diff(N, UB)) = L.conjD2(um)
                    for w in a:
                        m1: (w in UB) == any(w in Bs(n) for n in nat) = L.member_collect
                        m2: (w in US) == any(w in S(n) for n in nat) = L.member_collect
                        for n in nat:
                            m3: implies(w in Bs(n), w in S(n)) = by(auto, z1)
                        if w in UB:
                            a0: w in UB
                            a1: any(w in Bs(n) for n in nat) = by(auto, m1, a0)
                            n, a2 = choose(a1)
                            a3: w in S(n) = by(auto, m3, a2)
                            a4: any(w in S(n) for n in nat) = by(a3, witness=n)
                            a5: w in US = by(auto, m2, a4)
                        l1: implies(w in UB, w in US) = a5
                    for w in a:
                        m2: (w in US) == any(w in S(n) for n in nat) = L.member_collect
                        vm: (w in V) == ((w in UB) | (w in N)) = L.member_union_iff
                        m1: (w in UB) == any(w in Bs(n) for n in nat) = L.member_collect
                        nm: (w in N) == any(w in diff(Cs(n), Bs(n)) for n in nat) = L.member_collect
                        for n in nat:
                            m4: implies(w in S(n), w in Cs(n)) = by(auto, z2)
                        if w in US:
                            a0: w in US
                            a1: any(w in S(n) for n in nat) = by(auto, m2, a0)
                            n, a2 = choose(a1)
                            a3: w in Cs(n) = by(auto, m4, a2)
                            if w in Bs(n):
                                b0: w in Bs(n)
                                b1: any(w in Bs(n) for n in nat) = by(b0, witness=n)
                                b2: w in V = by(taut, vm, m1, b1)
                            else:
                                b3: ~(w in Bs(n))
                                df: (w in diff(Cs(n), Bs(n))) == ((w in Cs(n)) & ~(w in Bs(n))) = L.member_diff
                                d1: w in diff(Cs(n), Bs(n)) = by(taut, df, a3, b3)
                                d2: any(w in diff(Cs(n), Bs(n)) for n in nat) = by(d1, witness=n)
                                b2: w in V = by(taut, vm, nm, d2)
                            a6: w in V = b2
                        l2: implies(w in US, w in V) = a6
                    sb: UB <= US = L.subsetI(l1)
                    sc: US <= V = L.subsetI(l2)
                    dD2: diff(V, UB) in D = L.measure_diff(h, vD, ubD)
                    for w in a:
                        q0: (w in diff(V, UB)) == ((w in V) & ~(w in UB)) = L.member_diff
                        vm: (w in V) == ((w in UB) | (w in N)) = L.member_union_iff
                        q1: implies(w in diff(V, UB), w in N) = by(taut, q0, vm)
                    le5: m(diff(V, UB)) <= m(N) = L.measure_mono(h, dD2, nD, q1)
                    nn5: 0 <= m(diff(V, UB)) = L.measure_nonneg(h, dD2)
                    z5: m(diff(V, UB)) == 0 = linarith(le5, nn5, nz)
                    uE: US in E = L.ae_completion_intro(ubD, vD, sb, sc, z5)
                    uk: k(US) == m(UB) = L.ae_completion_value(h, ubD, vD, sb, sc, z5)
                    for t in nat:
                        for n in nat:
                            e2: m(Bs(n)) == k(S(n)) = by(kv)
                            cg2: implies(n < t, m(Bs(n)) == k(S(n))) = by(auto, e2)
                        e3: psum(lambda n: m(Bs(n)), t) == psum(lambda n: k(S(n)), t) = L.psum_cong(cg2)
                    lm: seq_lim(psum(lambda n: m(Bs(n))), k(US)) = by(uk, lim)
                    fl: seq_lim(psum(lambda n: k(S(n))), k(US)) = L.seq_lim_same(lm, e3, v=psum(lambda n: k(S(n))))
                    res: (US in E) & seq_lim(psum(lambda n: k(S(n))), k(US)) = L.conjI(uE, fl)
                t5: implies(any(all(psum(lambda n: k(S(n)), t) <= c for t in nat) for c in real), ({w for w in a if any(w in S(n) for n in nat)} in E) & seq_lim(psum(lambda n: k(S(n))), k({w for w in a if any(w in S(n) for n in nat)}))) = auto
            t6: implies(all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a), implies(any(all(psum(lambda n: k(S(n)), t) <= c for t in nat) for c in real), ({w for w in a if any(w in S(n) for n in nat)} in E) & seq_lim(psum(lambda n: k(S(n))), k({w for w in a if any(w in S(n) for n in nat)})))) = auto
        t7: implies(all(S(n) in E for n in nat), implies(all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a), implies(any(all(psum(lambda n: k(S(n)), t) <= c for t in nat) for c in real), ({w for w in a if any(w in S(n) for n in nat)} in E) & seq_lim(psum(lambda n: k(S(n))), k({w for w in a if any(w in S(n) for n in nat)}))))) = auto
    r = L.conjI(eE, L.conjI(ez0, L.conjI(nnn, L.conjI(df2, t7))))
    return by(L.is_measure_def, r)


@theorem(theory='convergence_theorems')
def complete_measure_completion(D: Set[Set[a]], m: "'a set ⇒ real"):
    "The completion of a measure is complete."
    h = given(is_measure(D, m))
    show(complete_measure(completion_sets(D, m), completion_measure(D, m)))
    E = completion_sets(D, m)
    k = completion_measure(D, m)
    hk: is_measure(E, k) = L.is_measure_completion(h)
    for A in sets:
        for N in sets:
            if N in E:
                nE: N in E
                if k(N) == 0:
                    kz: k(N) == 0
                    if A <= N:
                        sub: A <= N
                        pa = L.ae_completion_parts(h, nE)
                        B, e1 = choose(pa)
                        C, e2 = choose(e1)
                        bD: B in D = L.conjD1(e2)
                        cD: C in D = L.conjD1(L.conjD2(e2))
                        sb: B <= N = L.conjD1(L.conjD2(L.conjD2(e2)))
                        sc: N <= C = L.conjD1(L.conjD2(L.conjD2(L.conjD2(e2))))
                        z: m(diff(C, B)) == 0 = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(e2)))))
                        v: k(N) == m(B) = L.conjD2(L.conjD2(L.conjD2(L.conjD2(L.conjD2(e2)))))
                        bz: m(B) == 0 = linarith(kz, v)
                        bc: B <= C = L.subset_trans(sb, sc)
                        mc: m(C) == m(B) = L.ae_completion_same(h, bD, cD, bc, z)
                        cz: m(C) == 0 = linarith(mc, bz)
                        ev0 = L.measure_empty(h)
                        eD: Set[a]() in D = L.conjD1(ev0)
                        for w in a:
                            ne: ~(w in Set[a]()) = L.member_empty
                            se: implies(w in Set[a](), w in A) = by(taut, ne)
                        es: Set[a]() <= A = L.subsetI(se)
                        ac: A <= C = L.subset_trans(sub, sc)
                        for w in a:
                            q0: (w in diff(C, Set[a]())) == ((w in C) & ~(w in Set[a]())) = L.member_diff
                            q1: ~(w in Set[a]()) = L.member_empty
                            q2: (w in diff(C, Set[a]())) == (w in C) = by(taut, q0, q1)
                        de: diff(C, Set[a]()) == C = L.member_ext(q2)
                        dz: m(diff(C, Set[a]())) == 0 = by(de, cz)
                        res: A in E = L.ae_completion_intro(eD, cD, es, ac, dz)
                    s0: implies(A <= N, A in E) = res
                s1: implies(k(N) == 0, implies(A <= N, A in E)) = s0
            s2: implies(N in E, implies(k(N) == 0, implies(A <= N, A in E))) = s1
    comp: all(implies(N in E, implies(k(N) == 0, implies(A <= N, A in E))) for A in sets for N in sets) = s2
    both = L.conjI(hk, comp)
    return by(L.complete_measure_def, both)


@theorem(theory='convergence_theorems')
def ae_measure_agree(D: Set[Set[a]], m: "'a set ⇒ real", k: "'a set ⇒ real"):
    "A function that agrees with a measure on D is a measure on D."
    h, ag = given(is_measure(D, m), all(implies(A in D, k(A) == m(A)) for A in sets))
    show(is_measure(D, k))
    d = L.is_measure_def(h)
    eD: Set[a]() in D = L.conjD1(d)
    mz: m(Set[a]()) == 0 = L.conjD1(L.conjD2(d))
    g0: k(Set[a]()) == m(Set[a]()) = by(ag, eD)
    kz: k(Set[a]()) == 0 = by(g0, mz)
    for A in sets:
        if A in D:
            aD: A in D
            v: k(A) == m(A) = by(ag, aD)
            n0: 0 <= m(A) = L.measure_nonneg(h, aD)
            nn: 0 <= k(A) = by(v, n0)
        nnn: implies(A in D, 0 <= k(A)) = nn
    for A in sets:
        for B in sets:
            if A in D:
                aD: A in D
                if B in D:
                    bD: B in D
                    df: diff(A, B) in D = L.measure_diff(h, aD, bD)
                df1: implies(B in D, diff(A, B) in D) = auto
            df2: implies(A in D, implies(B in D, diff(A, B) in D)) = auto
    for S in setseqs:
        if all(S(n) in D for n in nat):
            s1: all(S(n) in D for n in nat)
            if all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a):
                s2: all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a)
                if any(all(psum(lambda n: k(S(n)), t) <= c for t in nat) for c in real):
                    c, hc = choose(any(all(psum(lambda n: k(S(n)), t) <= c for t in nat) for c in real))
                    for n in nat:
                        sD: S(n) in D = s1
                        e0: k(S(n)) == m(S(n)) = by(ag, sD)
                    for t in nat:
                        for n in nat:
                            e1: m(S(n)) == k(S(n)) = by(e0)
                            cg: implies(n < t, m(S(n)) == k(S(n))) = by(auto, e1)
                        e2: psum(lambda n: m(S(n)), t) == psum(lambda n: k(S(n)), t) = L.psum_cong(cg)
                        hk: psum(lambda n: k(S(n)), t) <= c = hc
                        bk: psum(lambda n: m(S(n)), t) <= c = by(e2, hk)
                    ct = L.measure_count(h, sD, s2, bk, S=S)
                    U = {w for w in a if any(w in S(n) for n in nat)}
                    uD: U in D = L.conjD1(ct)
                    lim: seq_lim(psum(lambda n: m(S(n))), m(U)) = L.conjD2(ct)
                    uv: k(U) == m(U) = by(ag, uD)
                    lm: seq_lim(psum(lambda n: m(S(n))), k(U)) = by(uv, lim)
                    for t in nat:
                        e3: psum(lambda n: m(S(n)), t) == psum(lambda n: k(S(n)), t) = e2
                    fl: seq_lim(psum(lambda n: k(S(n))), k(U)) = L.seq_lim_same(lm, e3, v=psum(lambda n: k(S(n))))
                    res: (U in D) & seq_lim(psum(lambda n: k(S(n))), k(U)) = L.conjI(uD, fl)
                t5: implies(any(all(psum(lambda n: k(S(n)), t) <= c for t in nat) for c in real), ({w for w in a if any(w in S(n) for n in nat)} in D) & seq_lim(psum(lambda n: k(S(n))), k({w for w in a if any(w in S(n) for n in nat)}))) = auto
            t6: implies(all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a), implies(any(all(psum(lambda n: k(S(n)), t) <= c for t in nat) for c in real), ({w for w in a if any(w in S(n) for n in nat)} in D) & seq_lim(psum(lambda n: k(S(n))), k({w for w in a if any(w in S(n) for n in nat)})))) = auto
        t7: implies(all(S(n) in D for n in nat), implies(all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a), implies(any(all(psum(lambda n: k(S(n)), t) <= c for t in nat) for c in real), ({w for w in a if any(w in S(n) for n in nat)} in D) & seq_lim(psum(lambda n: k(S(n))), k({w for w in a if any(w in S(n) for n in nat)}))))) = auto
    r = L.conjI(eD, L.conjI(kz, L.conjI(nnn, L.conjI(df2, t7))))
    return by(L.is_measure_def, r)


@theorem(theory='convergence_theorems')
def ae_lower_sum_agree(D: Set[Set[a]], m: "'a set ⇒ real", k: "'a set ⇒ real", U: Fn[a, real], s: real):
    "Lower sums only look at the measure of sets of D."
    ag = given(all(implies(A in D, k(A) == m(A)) for A in sets))
    show(implies(lower_sum(D, m, U, s), lower_sum(D, k, U, s)))
    if lower_sum(D, m, U, s):
        ls: lower_sum(D, m, U, s)
        ex: any((all(0 <= c(i) for i in nat) and all(A(i) in D for i in nat) and all(psum(lambda i: c(i) if w in A(i) else 0, n) <= U(w) for w in a) and (s == psum(lambda i: c(i) * m(A(i)), n))) for n in nat for c in coeffs for A in setseqs) = L.lower_sum_def(ls)
        n, x1 = choose(ex)
        c, x2 = choose(x1)
        A, x3 = choose(x2)
        cp: all(0 <= c(i) for i in nat) = L.conjD1(x3)
        aD: all(A(i) in D for i in nat) = L.conjD1(L.conjD2(x3))
        below: all(psum(lambda i: c(i) if w in A(i) else 0, n) <= U(w) for w in a) = L.conjD1(L.conjD2(L.conjD2(x3)))
        sv: s == psum(lambda i: c(i) * m(A(i)), n) = L.conjD2(L.conjD2(L.conjD2(x3)))
        for i in nat:
            aDi: A(i) in D = aD
            v: k(A(i)) == m(A(i)) = by(ag, aDi)
            e: c(i) * m(A(i)) == c(i) * k(A(i)) = by(v)
            cg: implies(i < n, c(i) * m(A(i)) == c(i) * k(A(i))) = by(auto, e)
        e2: psum(lambda i: c(i) * m(A(i)), n) == psum(lambda i: c(i) * k(A(i)), n) = L.psum_cong(cg)
        sv2: s == psum(lambda i: c(i) * k(A(i)), n) = by(sv, e2)
        parts = L.conjI(cp, L.conjI(aD, L.conjI(below, sv2)))
        w1: any((all(0 <= c(i) for i in nat) and all(B(i) in D for i in nat) and all(psum(lambda i: c(i) if w in B(i) else 0, n) <= U(w) for w in a) and (s == psum(lambda i: c(i) * k(B(i)), n))) for B in setseqs) = by(parts, witness=A)
        w2: any(any((all(0 <= e(i) for i in nat) and all(B(i) in D for i in nat) and all(psum(lambda i: e(i) if w in B(i) else 0, n) <= U(w) for w in a) and (s == psum(lambda i: e(i) * k(B(i)), n))) for B in setseqs) for e in coeffs) = by(w1, witness=c)
        w3: any(any(any((all(0 <= e(i) for i in nat) and all(B(i) in D for i in nat) and all(psum(lambda i: e(i) if w in B(i) else 0, j) <= U(w) for w in a) and (s == psum(lambda i: e(i) * k(B(i)), j))) for B in setseqs) for e in coeffs) for j in nat) = by(w2, witness=n)
        res: lower_sum(D, k, U, s) = by(L.lower_sum_def, w3)


@theorem(theory='convergence_theorems')
def ae_expect_extend(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[a]], k: "'a set ⇒ real", U: Fn[a, real], p: real):
    "The integral of a nonnegative function with levels in D does not change under a larger family that agrees on D."
    h1, h2, sub, ag, pos, lv, ex = given(is_measure(D, m), is_measure(E, k), all(implies(A in D, A in E) for A in sets),
        all(implies(A in D, k(A) == m(A)) for A in sets), all(0 <= U(w) for w in a),
        all(implies(0 < c, {w for w in a if c <= U(w)} in D) for c in real), expect_pos(D, m, U, p))
    show(expect_pos(E, k, U, p))
    hk: is_measure(D, k) = L.ae_measure_agree(h1, ag)
    for A in sets:
        if A in D:
            aD: A in D
            v: k(A) == m(A) = by(ag, aD)
            v2: m(A) == k(A) = by(v)
        ag2: implies(A in D, m(A) == k(A)) = v2
    for s in real:
        if lower_sum(D, m, U, s):
            h3: lower_sum(D, m, U, s)
            c3: lower_sum(D, k, U, s) = L.ae_lower_sum_agree(ag, h3)
        fw: implies(lower_sum(D, m, U, s), lower_sum(D, k, U, s)) = c3
        if lower_sum(D, k, U, s):
            h4: lower_sum(D, k, U, s)
            c4: lower_sum(D, m, U, s) = L.ae_lower_sum_agree(ag2, h4)
        bw: implies(lower_sum(D, k, U, s), lower_sum(D, m, U, s)) = c4
        ls: lower_sum(D, m, U, s) == lower_sum(D, k, U, s) = L.iffI(fw, bw)
    d = L.expect_pos_def(ex)
    u1: all(implies(lower_sum(D, m, U, s), s <= p) for s in real) = L.conjD1(d)
    u2: all(implies(all(implies(lower_sum(D, m, U, s), s <= c) for s in real), p <= c) for c in real) = L.conjD2(d)
    for s in real:
        v1: implies(lower_sum(D, k, U, s), s <= p) = by(auto, u1, ls)
    for c in real:
        if all(implies(lower_sum(D, k, U, s), s <= c) for s in real):
            ub: all(implies(lower_sum(D, k, U, s), s <= c) for s in real)
            for s in real:
                v3: implies(lower_sum(D, m, U, s), s <= c) = by(auto, ub, ls)
            v4: p <= c = by(u2, v3)
        v5: implies(all(implies(lower_sum(D, k, U, s), s <= c) for s in real), p <= c) = v4
    both = L.conjI(v1, v5)
    ek: expect_pos(D, k, U, p) = by(L.expect_pos_def, both)
    sb = L.measure_expect_pos_sub(h2, hk, sub, pos, lv, p=p)
    return by(sb, ek)


@theorem(theory='convergence_theorems')
def ae_integral_extend(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[a]], k: "'a set ⇒ real", X: Fn[a, real], r: real):
    "An integral stays the same under a larger family of sets with a measure that agrees on D."
    h2, sub, ag, hx = given(is_measure(E, k), all(implies(A in D, A in E) for A in sets),
        all(implies(A in D, k(A) == m(A)) for A in sets), has_lebesgue_integral(D, m, X, r))
    show(has_lebesgue_integral(E, k, X, r))
    d = L.has_lebesgue_integral_def(hx)
    h1: is_measure(D, m) = L.conjD1(d)
    lv: level_sets(D, X) = L.conjD1(L.conjD2(d))

    def P(w: a):
        return X(w) if 0 <= X(w) else 0

    def N(w: a):
        return 0 if 0 <= X(w) else -X(w)

    ex: any(any(expect_pos(D, m, P, p) and expect_pos(D, m, N, q) and (r == p - q) for q in real) for p in real) = L.conjD2(L.conjD2(d))
    p, x1 = choose(ex)
    q, x2 = choose(x1)
    ep: expect_pos(D, m, P, p) = L.conjD1(x2)
    eq: expect_pos(D, m, N, q) = L.conjD1(L.conjD2(x2))
    rv: r == p - q = L.conjD2(L.conjD2(x2))
    ld: all(implies(0 < c, ({w for w in a if c <= X(w)} in D) & ({w for w in a if X(w) <= -c} in D)) for c in real) = L.level_sets_def(lv)
    for c in real:
        if 0 < c:
            c0: 0 < c
            l1: ({w for w in a if c <= X(w)} in D) & ({w for w in a if X(w) <= -c} in D) = by(ld, c0)
            u1: {w for w in a if c <= X(w)} in D = L.conjD1(l1)
            u2: {w for w in a if X(w) <= -c} in D = L.conjD2(l1)
            for w in a:
                m1: (w in {w for w in a if c <= P(w)}) == (c <= P(w)) = L.member_collect
                m2: (w in {w for w in a if c <= X(w)}) == (c <= X(w)) = L.member_collect
                m3: (w in {w for w in a if c <= N(w)}) == (c <= N(w)) = L.member_collect
                m4: (w in {w for w in a if X(w) <= -c}) == (X(w) <= -c) = L.member_collect
                if 0 <= X(w):
                    y: 0 <= X(w)
                    pv: P(w) == X(w) = L.if_P1(y)
                    nv: N(w) == 0 = L.if_P1(y)
                    a1: (c <= P(w)) == (c <= X(w)) = by(pv)
                    n1: ~(c <= N(w)) = by(arith, nv, c0)
                    n2: ~(X(w) <= -c) = by(arith, y, c0)
                    a2: (c <= N(w)) == (X(w) <= -c) = by(taut, n1, n2)
                else:
                    y: ~(0 <= X(w))
                    pv: P(w) == 0 = L.if_not_P1(y)
                    nv: N(w) == -X(w) = L.if_not_P1(y)
                    n1: ~(c <= P(w)) = by(arith, pv, c0)
                    n2: ~(c <= X(w)) = by(arith, y, c0)
                    a1: (c <= P(w)) == (c <= X(w)) = by(taut, n1, n2)
                    a2: (c <= N(w)) == (X(w) <= -c) = by(arith, nv)
                e1: (w in {w for w in a if c <= P(w)}) == (w in {w for w in a if c <= X(w)}) = by(auto, m1, m2, a1)
                e2: (w in {w for w in a if c <= N(w)}) == (w in {w for w in a if X(w) <= -c}) = by(auto, m3, m4, a2)
            s1: {w for w in a if c <= P(w)} == {w for w in a if c <= X(w)} = L.member_ext(e1)
            s2: {w for w in a if c <= N(w)} == {w for w in a if X(w) <= -c} = L.member_ext(e2)
            pD: {w for w in a if c <= P(w)} in D = by(s1, u1)
            nD: {w for w in a if c <= N(w)} in D = by(s2, u2)
        lP: implies(0 < c, {w for w in a if c <= P(w)} in D) = pD
        lN: implies(0 < c, {w for w in a if c <= N(w)} in D) = nD
    for w in a:
        if 0 <= X(w):
            y: 0 <= X(w)
            pv: P(w) == X(w) = L.if_P1(y)
            nv: N(w) == 0 = L.if_P1(y)
            pp: 0 <= P(w) = by(arith, pv, y)
            np: 0 <= N(w) = by(arith, nv)
        else:
            y: ~(0 <= X(w))
            pv: P(w) == 0 = L.if_not_P1(y)
            nv: N(w) == -X(w) = L.if_not_P1(y)
            pp: 0 <= P(w) = by(arith, pv)
            np: 0 <= N(w) = by(arith, nv, y)
    ep2 = L.ae_expect_extend(h1, h2, sub, ag, pp, lP, ep)
    eq2 = L.ae_expect_extend(h1, h2, sub, ag, np, lN, eq)
    for c in real:
        if 0 < c:
            c0: 0 < c
            l1: ({w for w in a if c <= X(w)} in D) & ({w for w in a if X(w) <= -c} in D) = by(ld, c0)
            u1: {w for w in a if c <= X(w)} in D = L.conjD1(l1)
            u2: {w for w in a if X(w) <= -c} in D = L.conjD2(l1)
            g1: {w for w in a if c <= X(w)} in E = by(auto, sub, u1)
            g2: {w for w in a if X(w) <= -c} in E = by(auto, sub, u2)
            g3 = L.conjI(g1, g2)
        lE: implies(0 < c, ({w for w in a if c <= X(w)} in E) & ({w for w in a if X(w) <= -c} in E)) = g3
    lvE: level_sets(E, X) = by(L.level_sets_def, lE)
    rb = L.conjI(ep2, L.conjI(eq2, rv))
    w1: any(expect_pos(E, k, P, p) and expect_pos(E, k, N, q2) and (r == p - q2) for q2 in real) = by(rb, witness=q)
    w2: any(any(expect_pos(E, k, P, p2) and expect_pos(E, k, N, q2) and (r == p2 - q2) for q2 in real) for p2 in real) = by(w1, witness=p)
    both = L.conjI(h2, L.conjI(lvE, w2))
    return by(L.has_lebesgue_integral_def, both)


@theorem(theory='convergence_theorems')
def ae_complete_rv(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Z: Fn[a, real]):
    "For a complete measure a function equal almost everywhere to a measurable one is measurable."
    cm, rx, ae = given(complete_measure(D, m), random_var(measurable_sets(D), X), almost_everywhere(D, m, lambda w: X(w) == Z(w)))
    show(random_var(measurable_sets(D), Z))
    cd = L.complete_measure_def(cm)
    h: is_measure(D, m) = L.conjD1(cd)
    comp: all(implies(N in D, implies(m(N) == 0, implies(A <= N, A in D))) for A in sets for N in sets) = L.conjD2(cd)
    N, p = choose(L.almost_everywhere_def(ae))
    nD: N in D = L.conjD1(p)
    zn: m(N) == 0 = L.conjD1(L.conjD2(p))
    off: all(implies(~(w in N), X(w) == Z(w)) for w in a) = L.conjD2(L.conjD2(p))
    rxd = L.random_var_def(rx)
    for c in real:
        lX: {w for w in a if X(w) <= c} in measurable_sets(D) = by(auto, rxd)
        for B in sets:
            if B in D:
                bD: B in D
                P = {w for w in a if X(w) <= c} & B
                Q = {w for w in a if Z(w) <= c} & B
                R = Q & N
                im = L.measure_measurable_in(D=D, A={w for w in a if X(w) <= c})
                all_cut: all(implies(E in D, {w for w in a if X(w) <= c} & E in D) for E in sets) = by(im, lX)
                pD: P in D = by(auto, all_cut, bD)
                dD: diff(P, N) in D = L.measure_diff(h, pD, nD)
                for w in a:
                    r0: (w in R) == ((w in Q) & (w in N)) = L.member_inter_iff
                    r1: implies(w in R, w in N) = by(taut, r0)
                rs: R <= N = L.subsetI(r1)
                rD: R in D = by(comp, nD, zn, rs)
                U = diff(P, N) | R
                for w in a:
                    uu: (w in U) == ((w in diff(P, N)) | (w in R)) = L.member_union_iff
                um = L.measure_union(h, dD, rD, uu)
                uD: U in D = L.conjD1(um)
                for w in a:
                    q0: (w in {w for w in a if Z(w) <= c} & B) == ((w in {w for w in a if Z(w) <= c}) & (w in B)) = L.member_inter_iff
                    q1: (w in {w for w in a if Z(w) <= c}) == (Z(w) <= c) = L.member_collect
                    q2: (w in {w for w in a if X(w) <= c} & B) == ((w in {w for w in a if X(w) <= c}) & (w in B)) = L.member_inter_iff
                    q3: (w in {w for w in a if X(w) <= c}) == (X(w) <= c) = L.member_collect
                    q4: (w in diff(P, N)) == ((w in P) & ~(w in N)) = L.member_diff
                    q5: (w in R) == ((w in Q) & (w in N)) = L.member_inter_iff
                    q6: (w in U) == ((w in diff(P, N)) | (w in R)) = L.member_union_iff
                    if ~(w in N):
                        o: ~(w in N)
                        ov: X(w) == Z(w) = by(auto, off, o)
                        q7: (X(w) <= c) == (Z(w) <= c) = by(ov)
                        e: (w in U) == (w in Q) = by(taut, q0, q1, q2, q3, q4, q5, q6, q7, o)
                    else:
                        o: ~~(w in N)
                        e: (w in U) == (w in Q) = by(taut, q4, q5, q6, o)
                qe: U == Q = L.member_ext(e)
                res: {w for w in a if Z(w) <= c} & B in D = by(qe, uD)
            rr: implies(B in D, {w for w in a if Z(w) <= c} & B in D) = res
        iz = L.measure_measurable_in(D=D, A={w for w in a if Z(w) <= c})
        lZ: {w for w in a if Z(w) <= c} in measurable_sets(D) = by(iz, rr)
    return by(L.random_var_def, lZ)


@theorem(theory='convergence_theorems')
def lebesgue_integral_ae_eq_complete(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Z: Fn[a, real], r: real):
    "For a complete measure a function equal almost everywhere to an integrable one has the same integral."
    cm, hx, ae = given(complete_measure(D, m), has_lebesgue_integral(D, m, X, r), almost_everywhere(D, m, lambda w: X(w) == Z(w)))
    show(has_lebesgue_integral(D, m, Z, r))
    rx = L.random_var_measurable_sets(hx)
    rz: random_var(measurable_sets(D), Z) = L.ae_complete_rv(cm, rx, ae)
    return L.lebesgue_integral_ae_eq(hx, rz, ae)


@theorem(theory='convergence_theorems')
def dominated_convergence_complete(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[nat, a, real], p: Fn[nat, real], Y: Fn[a, real], q: real, Z: Fn[a, real]):
    "Dominated convergence for a complete measure: no measurability of the limit is needed."
    cm, hy, d, l = given(complete_measure(D, m), all(has_lebesgue_integral(D, m, X(n), p(n)) for n in nat) and has_lebesgue_integral(D, m, Y, q),
        all(almost_everywhere(D, m, lambda w: abs(X(n, w)) <= Y(w)) for n in nat),
        almost_everywhere(D, m, lambda w: seq_lim(lambda n: X(n, w), Z(w))))
    show(any(has_lebesgue_integral(D, m, Z, z) and seq_lim(p, z) and any(all(has_lebesgue_integral(D, m, lambda w: abs(X(n, w) - Z(w)), g(n)) for n in nat) and seq_lim(g, 0) for g in coeffs) for z in real))
    cd = L.complete_measure_def(cm)
    h: is_measure(D, m) = L.conjD1(cd)
    sg = L.sigma_algebra_measurable_sets(h)
    hxn: all(has_lebesgue_integral(D, m, X(n), p(n)) for n in nat) = L.conjD1(hy)
    hyy: has_lebesgue_integral(D, m, Y, q) = L.conjD2(hy)
    N, pn = choose(L.almost_everywhere_def(l))
    nD: N in D = L.conjD1(pn)
    zn: m(N) == 0 = L.conjD1(L.conjD2(pn))
    off: all(implies(~(w in N), seq_lim(lambda n: X(n, w), Z(w))) for w in a) = L.conjD2(L.conjD2(pn))
    nM: N in measurable_sets(D) = L.measure_measurable_finite(h, nD)

    def W(n: nat, w: a):
        return 0 if w in N else X(n, w)

    def V(w: a):
        return 0 if w in N else Z(w)

    for n in nat:
        hxx: has_lebesgue_integral(D, m, X(n), p(n)) = hxn
        rx: random_var(measurable_sets(D), X(n)) = L.random_var_measurable_sets(hxx)
        rw: random_var(measurable_sets(D), lambda w: W(n, w)) = L.ae_cut_rv(sg, nM, rx)
    for w in a:
        if w in N:
            c: w in N
            vz: V(w) == 0 = L.if_P1(c)
            for n in nat:
                wz: W(n, w) == 0 = L.if_P1(c)
                e: real(0) == W(n, w) = linarith(wz)
            k0: seq_lim(lambda n: real(0), 0) = L.seq_lim_const
            k1: seq_lim(lambda n: W(n, w), 0) = L.seq_lim_same(k0, e)
            res: seq_lim(lambda n: W(n, w), V(w)) = by(vz, k1)
        else:
            c: ~(w in N)
            vz: V(w) == Z(w) = L.if_not_P1(c)
            ol: seq_lim(lambda n: X(n, w), Z(w)) = by(auto, off, c)
            for n in nat:
                wz: W(n, w) == X(n, w) = L.if_not_P1(c)
                e: X(n, w) == W(n, w) = linarith(wz)
            k1: seq_lim(lambda n: W(n, w), Z(w)) = L.seq_lim_same(ol, e)
            res: seq_lim(lambda n: W(n, w), V(w)) = by(vz, k1)
    rv: random_var(measurable_sets(D), V) = L.rv_limit(sg, rw, res, X=lambda n: lambda w: W(n, w), Y=V)
    for w in a:
        if ~(w in N):
            c: ~(w in N)
            vz: V(w) == Z(w) = L.if_not_P1(c)
        e: implies(~(w in N), V(w) == Z(w)) = vz
    ae: almost_everywhere(D, m, lambda w: V(w) == Z(w)) = L.ae_intro(nD, zn, e, Q=lambda w: V(w) == Z(w))
    rz: random_var(measurable_sets(D), Z) = L.ae_complete_rv(cm, rv, ae, X=V)
    return L.dominated_convergence_ae(hxn, hyy, d, l, rz)


@theorem(theory='convergence_theorems')
def complete_measure_real():
    "Lebesgue measure on the line is complete."
    show(complete_measure(real_measurable_sets, real_measure))
    h: is_measure(real_measurable_sets, real_measure) = L.is_measure_real_measure
    for A in rsets:
        for N in rsets:
            if N in real_measurable_sets:
                nE: N in real_measurable_sets
                if real_measure(N) == 0:
                    kz: real_measure(N) == 0
                    if A <= N:
                        sub: A <= N
                        x1: real_measurable(N) = by(auto, L.measure_real_in(A=N), nE)
                        x2: has_real_measure(N, real_measure(N)) = L.measure_real_value(x1)
                        x3: has_real_measure(N, 0) = by(kz, x2)
                        ng: real_negligible(N) = by(auto, L.real_negligible_measure_0(s=N), x3)
                        ngA: real_negligible(A) = L.real_negligible_subset(ng, sub)
                        a1: has_real_measure(A, 0) = by(auto, L.real_negligible_measure_0(s=A), ngA)
                        a2: real_measurable(A) = L.measured(a1)
                        res: A in real_measurable_sets = by(auto, L.measure_real_in(A=A), a2)
                    s0: implies(A <= N, A in real_measurable_sets) = res
                s1: implies(real_measure(N) == 0, implies(A <= N, A in real_measurable_sets)) = s0
            s2: implies(N in real_measurable_sets, implies(real_measure(N) == 0, implies(A <= N, A in real_measurable_sets))) = s1
    comp: all(implies(N in real_measurable_sets, implies(real_measure(N) == 0, implies(A <= N, A in real_measurable_sets))) for A in rsets for N in rsets) = s2
    both = L.conjI(h, comp)
    return by(L.complete_measure_def, both)


@theorem(theory='convergence_theorems')
def lebesgue_integral_completion(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real):
    "An integrable function keeps its integral under the completion."
    hx = given(has_lebesgue_integral(D, m, X, r))
    show(has_lebesgue_integral(completion_sets(D, m), completion_measure(D, m), X, r))
    h = L.lint_measure(hx)
    hk: is_measure(completion_sets(D, m), completion_measure(D, m)) = L.is_measure_completion(h)
    for A in sets:
        if A in D:
            aD: A in D
            ex = L.ae_completion_extends(h, aD)
            p1: A in completion_sets(D, m) = L.conjD1(ex)
            p2: completion_measure(D, m, A) == m(A) = L.conjD2(ex)
        sub: implies(A in D, A in completion_sets(D, m)) = p1
        ag: implies(A in D, completion_measure(D, m, A) == m(A)) = p2
    return L.ae_integral_extend(hk, sub, ag, hx)




@theorem(theory='convergence_theorems')
def sigma_finite_real():
    "Lebesgue measure on the line is sigma finite."
    show(sigma_finite(real_measurable_sets))

    def S(n: nat):
        return real_closed_interval(-real(n), real(n))

    for n in nat:
        x1: real_measurable(S(n)) = L.real_measurable_real_interval1
        sD: S(n) in real_measurable_sets = by(auto, L.measure_real_in(A=S(n)), x1)
    for w in real:
        ar = L.real_arch_simple(x=abs(w))
        K, hK = choose(ar)
        b0: -real(K) <= w and w <= real(K) = by(L.real_abs_bounds, hK)
        inn: w in S(K) = by(auto, L.in_real_closed_interval(x=w, a=-real(K), b=real(K)), b0)
        ex: any(w in S(n) for n in nat) = by(inn, witness=K)
    both = L.conjI(sD, ex)
    w1: any(all(T(n) in real_measurable_sets for n in nat) and all(any(w in T(n) for n in nat) for w in real) for T in rseqs) = by(both, witness=S)
    return by(L.sigma_finite_def, w1)


@theorem(theory='convergence_theorems')
def sigma_finite_increasing(D: Set[Set[a]], m: "'a set ⇒ real"):
    "A sigma finite measure space is an increasing union of sets of D."
    h, sf = given(is_measure(D, m), sigma_finite(D))
    show(any(all(S(n) in D for n in nat) and all(S(n) <= S(Suc(n)) for n in nat) and all(any(w in S(n) for n in nat) for w in a) for S in setseqs))
    ex = L.sigma_finite_def(sf)
    T, ht = choose(ex)
    tD: all(T(n) in D for n in nat) = L.conjD1(ht)
    cov: all(any(w in T(n) for n in nat) for w in a) = L.conjD2(ht)

    def S(n: nat):
        return {w for w in a if any((k < Suc(n)) & (w in T(k)) for k in nat)}

    for n in nat:
        bf = L.measure_before(h, tD, n=Suc(n), S=T)
        sD: S(n) in D = L.conjD1(bf)
    for n in nat:
        for w in a:
            c1: (w in S(n)) == any((k < Suc(n)) & (w in T(k)) for k in nat) = L.member_collect
            c2: (w in S(Suc(n))) == any((k < Suc(Suc(n))) & (w in T(k)) for k in nat) = L.member_collect
            c3: any((k < Suc(Suc(n))) & (w in T(k)) for k in nat) == (any((k < Suc(n)) & (w in T(k)) for k in nat) or (w in T(Suc(n)))) = L.measure_ex_below_step(Q=lambda k: w in T(k))
            c4: implies(w in S(n), w in S(Suc(n))) = by(taut, c1, c2, c3)
        sub: S(n) <= S(Suc(n)) = L.subsetI(c4)
    for w in a:
        cw: any(w in T(n) for n in nat) = cov
        n, hn = choose(cw)
        c1: (w in S(n)) == any((k < Suc(n)) & (w in T(k)) for k in nat) = L.member_collect
        lt: n < Suc(n) = by(arith)
        p = L.conjI(lt, hn)
        e1: any((k < Suc(n)) & (w in T(k)) for k in nat) = by(p, witness=n)
        inn: w in S(n) = by(auto, c1, e1)
        cv: any(w in S(j) for j in nat) = by(inn, witness=n)
    both = L.conjI(sD, L.conjI(sub, cv))
    return by(both, witness=S)


@theorem(theory='convergence_theorems')
def sigma_finite_disjoint(D: Set[Set[a]], m: "'a set ⇒ real"):
    "A sigma finite measure space is a disjoint union of sets of D."
    h, sf = given(is_measure(D, m), sigma_finite(D))
    show(any(all(S(n) in D for n in nat) and all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a) and all(any(w in S(n) for n in nat) for w in a) for S in setseqs))
    ex = L.sigma_finite_def(sf)
    T, ht = choose(ex)
    tD: all(T(n) in D for n in nat) = L.conjD1(ht)
    cov: all(any(w in T(n) for n in nat) for w in a) = L.conjD2(ht)

    def B(n: nat):
        return {w for w in a if any((k < n) & (w in T(k)) for k in nat)}

    def S(n: nat):
        return diff(T(n), B(n))

    for n in nat:
        bf = L.measure_before(h, tD, n=n, S=T)
        bD: B(n) in D = L.conjD1(bf)
        tn: T(n) in D = tD
        sD: S(n) in D = L.measure_diff(h, tn, bD)
    for i in nat:
        for j in nat:
            for v in a:
                if (v in S(i)) & (v in S(j)):
                    c0: (v in S(i)) & (v in S(j))
                    x1: v in diff(T(i), {u for u in a if any((k < i) & (u in T(k)) for k in nat)}) = L.conjD1(c0)
                    x2: v in diff(T(j), {u for u in a if any((k < j) & (u in T(k)) for k in nat)}) = L.conjD2(c0)
                    n1: ~(i < j) = L.measure_new_apart(x1, x2, S=T)
                    n2: ~(j < i) = L.measure_new_apart(x2, x1, S=T)
                    r0: i == j = by(arith, n1, n2)
                dj: implies((v in S(i)) & (v in S(j)), i == j) = r0
    for w in a:
        for n in nat:
            for j in nat:
                c1: (w in S(j)) == ((w in T(j)) & ~(w in B(j))) = L.member_diff
    for w in a:
        for n in nat:
            cz: (w in B(0)) == any((k < 0) & (w in T(k)) for k in nat) = L.member_collect
        for k in nat:
            nk: ~(k < 0) = by(arith)
            zk: ~((k < 0) & (w in T(k))) = by(taut, nk)
        z0: ~any((k < 0) & (w in T(k)) for k in nat) = by(blast, zk)
        base: (~any((k < 0) & (w in T(k)) for k in nat)) or any(w in S(j) for j in nat) = by(taut, z0)
        for n in nat:
            if implies(any((k < n) & (w in T(k)) for k in nat), any(w in S(j) for j in nat)):
                ih: implies(any((k < n) & (w in T(k)) for k in nat), any(w in S(j) for j in nat))
                if any((k < Suc(n)) & (w in T(k)) for k in nat):
                    hyp: any((k < Suc(n)) & (w in T(k)) for k in nat)
                    st: any((k < Suc(n)) & (w in T(k)) for k in nat) == (any((k < n) & (w in T(k)) for k in nat) or (w in T(n))) = L.measure_ex_below_step(Q=lambda k: w in T(k))
                    if any((k < n) & (w in T(k)) for k in nat):
                        e: any((k < n) & (w in T(k)) for k in nat)
                        r1: any(w in S(j) for j in nat) = by(ih, e)
                    else:
                        e: ~any((k < n) & (w in T(k)) for k in nat)
                        tn: w in T(n) = by(taut, st, hyp, e)
                        cb: (w in B(n)) == any((k < n) & (w in T(k)) for k in nat) = L.member_collect
                        nb: ~(w in B(n)) = by(taut, cb, e)
                        sn: (w in S(n)) == ((w in T(n)) & ~(w in B(n))) = L.member_diff
                        inn: w in S(n) = by(taut, sn, tn, nb)
                        r1: any(w in S(j) for j in nat) = by(inn, witness=n)
                    r2: any(w in S(j) for j in nat) = r1
                nx: implies(any((k < Suc(n)) & (w in T(k)) for k in nat), any(w in S(j) for j in nat)) = r2
            step: implies((~any((k < n) & (w in T(k)) for k in nat)) or any(w in S(j) for j in nat), (~any((k < Suc(n)) & (w in T(k)) for k in nat)) or any(w in S(j) for j in nat)) = by(taut, nx)
        cw: any(w in T(n) for n in nat) = cov
        n0, hn = choose(cw)
        ind: (~any((k < Suc(n0)) & (w in T(k)) for k in nat)) or any(w in S(j) for j in nat) = L.nat_induct(base, step, n=Suc(n0), P=lambda n: (~any((k < n) & (w in T(k)) for k in nat)) or any(w in S(j) for j in nat))
        lt: n0 < Suc(n0) = by(arith)
        p = L.conjI(lt, hn)
        e1: any((k < Suc(n0)) & (w in T(k)) for k in nat) = by(p, witness=n0)
        cv: any(w in S(j) for j in nat) = by(taut, ind, e1)
    both = L.conjI(sD, L.conjI(dj, cv))
    return by(both, witness=S)


@theorem(theory='convergence_theorems')
def sigma_finite_measurable_union(D: Set[Set[a]], m: "'a set ⇒ real", A: Set[a]):
    "A measurable set of a sigma finite measure space is a countable union of sets of D."
    h, sf, aM = given(is_measure(D, m), sigma_finite(D), A in measurable_sets(D))
    show(any(all(S(n) in D for n in nat) and all((w in A) == any(w in S(n) for n in nat) for w in a) for S in setseqs))
    ex = L.sigma_finite_def(sf)
    T, ht = choose(ex)
    tD: all(T(n) in D for n in nat) = L.conjD1(ht)
    cov: all(any(w in T(n) for n in nat) for w in a) = L.conjD2(ht)
    am: all(implies(E in D, A & E in D) for E in sets) = by(L.measure_measurable_in(D=D, A=A), aM)

    def S(n: nat):
        return A & T(n)

    for n in nat:
        tn: T(n) in D = tD
        sD: S(n) in D = by(auto, am, tn)
    for w in a:
        for n in nat:
            c1: (w in S(n)) == ((w in A) & (w in T(n))) = L.member_inter_iff
        cw: any(w in T(n) for n in nat) = cov
        e: (w in A) == any(w in S(n) for n in nat) = by(blast, c1, cw)
    both = L.conjI(sD, e)
    return by(both, witness=S)


# The statements of the theorems above, each stored after the one before it.
NEW = [
    ('completion_measure',
     {'name': 'ae_intro',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'N': "'a set", 'Q': "'a ⇒ bool", 'm': "'a set ⇒ real"},
      'prop': 'N ∈ D ⟶ m N = 0 ⟶ (∀w. ¬(w ∈ N) ⟶ Q w) ⟶ almost_everywhere D m (λw. Q w)'}),
    ('ae_intro',
     {'name': 'ae_all',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'Q': "'a ⇒ bool", 'm': "'a set ⇒ real"},
      'prop': 'is_measure D m ⟶ (∀w. Q w) ⟶ almost_everywhere D m (λw. Q w)'}),
    ('ae_all',
     {'name': 'ae_true',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': 'is_measure D m ⟶ almost_everywhere D m (λw. true)'}),
    ('ae_true',
     {'name': 'ae_mono',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'Q': "'a ⇒ bool", 'R': "'a ⇒ bool", 'm': "'a set ⇒ real"},
      'prop': ['almost_everywhere D m (λw. Q w) ',
               '⟶ (∀w. Q w ⟶ R w) ⟶ almost_everywhere D m (λw. R w)']}),
    ('ae_mono',
     {'name': 'ae_and',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'Q': "'a ⇒ bool", 'R': "'a ⇒ bool", 'm': "'a set ⇒ real"},
      'prop': ['is_measure D m ',
               '⟶ almost_everywhere D m (λw. Q w) ',
               '   ⟶ almost_everywhere D m (λw. R w) ⟶ almost_everywhere D m (λw. Q w ∧ R w)']}),
    ('ae_and',
     {'name': 'ae_countable',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'Q': "nat ⇒ 'a ⇒ bool", 'm': "'a set ⇒ real"},
      'prop': ['is_measure D m ',
               '⟶ (∀n. almost_everywhere D m (λw. Q n w)) ⟶ almost_everywhere D m (λw. ∀n. Q n w)']}),
    ('ae_countable',
     {'name': 'ae_zero_pos',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'N': "'a set", 'U': "'a ⇒ real", 'm': "'a set ⇒ real"},
      'prop': ['is_measure D m ',
               '⟶ N ∈ D ',
               '   ⟶ m N = 0 ',
               '      ⟶ (∀w. 0 ≤ U w) ',
               '         ⟶ random_var (measurable_sets D) U ',
               '            ⟶ (∀w. ¬(w ∈ N) ⟶ U w = 0) ⟶ has_lebesgue_integral D m U 0']}),
    ('ae_zero_pos',
     {'name': 'ae_zero_integral',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'N': "'a set", 'W': "'a ⇒ real", 'm': "'a set ⇒ real"},
      'prop': ['is_measure D m ',
               '⟶ N ∈ D ',
               '   ⟶ m N = 0 ',
               '      ⟶ random_var (measurable_sets D) W ',
               '         ⟶ (∀w. ¬(w ∈ N) ⟶ W w = 0) ⟶ has_lebesgue_integral D m W 0']}),
    ('ae_zero_integral',
     {'name': 'lebesgue_integral_ae_eq',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'X': "'a ⇒ real",
               'Z': "'a ⇒ real",
               'm': "'a set ⇒ real",
               'r': 'real'},
      'prop': ['has_lebesgue_integral D m X r ',
               '⟶ random_var (measurable_sets D) Z ',
               '   ⟶ almost_everywhere D m (λw. X w = Z w) ⟶ has_lebesgue_integral D m Z r']}),
    ('lebesgue_integral_ae_eq',
     {'name': 'lebesgue_integral_ae_mono',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'X': "'a ⇒ real",
               'Y': "'a ⇒ real",
               'm': "'a set ⇒ real",
               'r': 'real',
               's': 'real'},
      'prop': ['has_lebesgue_integral D m X r ',
               '⟶ has_lebesgue_integral D m Y s ⟶ almost_everywhere D m (λw. X w ≤ Y w) ⟶ r ≤ s']}),
    ('lebesgue_integral_ae_mono',
     {'name': 'ae_cut',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'N': "'a set", 'X': "'a ⇒ real", 'm': "'a set ⇒ real", 'r': 'real'},
      'prop': ['has_lebesgue_integral D m X r ',
               '⟶ N ∈ D ⟶ m N = 0 ⟶ has_lebesgue_integral D m (λw. if w ∈ N then 0 else X w) r']}),
    ('ae_cut',
     {'name': 'ae_levels_rv',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'X': "'a ⇒ real", 'm': "'a set ⇒ real"},
      'prop': ['is_measure D m ',
               '⟶ (∀w. 0 ≤ X w) ',
               '   ⟶ (∀c. 0 < c ⟶ {w. c ≤ X w} ∈ D) ⟶ random_var (measurable_sets D) X']}),
    ('ae_levels_rv',
     {'name': 'markov_inequality',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'X': "'a ⇒ real", 'c': 'real', 'm': "'a set ⇒ real", 's': 'real'},
      'prop': ['has_lebesgue_integral D m (λw. abs (X w)) s ',
               '⟶ 0 < c ⟶ {w. c ≤ abs (X w)} ∈ D ∧ c * m ({w. c ≤ abs (X w)}) ≤ s']}),
    ('markov_inequality',
     {'name': 'lebesgue_integral_zero_ae',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'X': "'a ⇒ real", 'm': "'a set ⇒ real"},
      'prop': ['is_measure D m ',
               '⟶ (∀w. 0 ≤ X w) ',
               '   ⟶ (∀c. 0 < c ⟶ {w. c ≤ X w} ∈ D) ',
               '      ⟶ has_lebesgue_integral D m X 0 ⟷ almost_everywhere D m (λw. X w = 0)']}),
    ('lebesgue_integral_zero_ae',
     {'name': 'ae_increasing_le',
      'ty': 'thm',
      'vars': {'k': 'nat', 'l': 'real', 'u': 'nat ⇒ real'},
      'prop': '(∀n. u n ≤ u (Suc n)) ⟶ seq_lim u l ⟶ u k ≤ l'}),
    ('ae_increasing_le',
     {'name': 'ae_psum_integral',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'X': "nat ⇒ 'a ⇒ real",
               'k': 'nat',
               'm': "'a set ⇒ real",
               'p': 'nat ⇒ real'},
      'prop': ['is_measure D m ',
               '⟶ (∀n. has_lebesgue_integral D m (X n) (p n)) ',
               '   ⟶ has_lebesgue_integral D m (λw. psum (λn. X n w) k) (psum p k)']}),
    ('ae_psum_integral',
     {'name': 'ae_chain_mem',
      'ty': 'thm',
      'vars': {'K': 'nat', 'T': "nat ⇒ 'a set", 'n': 'nat', 'w': "'a"},
      'prop': '(∀n1. ∀w1. w1 ∈ T n1 ⟶ w1 ∈ T (Suc n1)) ⟶ w ∈ T K ⟶ K ≤ n ⟶ w ∈ T n'}),
    ('ae_chain_mem',
     {'name': 'measure_continuity_increasing',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'T': "nat ⇒ 'a set",
               'U': "'a set",
               'b': 'real',
               'm': "'a set ⇒ real"},
      'prop': ['is_measure D m ',
               '⟶ (∀n. T n ∈ D) ',
               '   ⟶ (∀n. ∀w. w ∈ T n ⟶ w ∈ T (Suc n)) ',
               '      ⟶ (∀n. m (T n) ≤ b) ',
               '         ⟶ (∀w. w ∈ U ⟷ (∃n. w ∈ T n)) ⟶ U ∈ D ∧ seq_lim (λn. m (T n)) (m U)']}),
    ('measure_continuity_increasing',
     {'name': 'ae_abs_limit',
      'ty': 'thm',
      'vars': {'l': 'real', 'u': 'nat ⇒ real'},
      'prop': 'seq_lim u l ⟶ seq_lim (λn. abs (u n - l)) 0'}),
    ('ae_abs_limit',
     {'name': 'ae_limit_bound',
      'ty': 'thm',
      'vars': {'b': 'real', 'l': 'real', 'u': 'nat ⇒ real'},
      'prop': '(∀n. abs (u n) ≤ b) ⟶ seq_lim u l ⟶ l ≤ b'}),
    ('ae_limit_bound',
     {'name': 'ae_limit_bound_neg',
      'ty': 'thm',
      'vars': {'b': 'real', 'l': 'real', 'u': 'nat ⇒ real'},
      'prop': '(∀n. abs (u n) ≤ b) ⟶ seq_lim u l ⟶ -b ≤ l'}),
    ('ae_limit_bound_neg',
     {'name': 'dominated_convergence_ae',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'X': "nat ⇒ 'a ⇒ real",
               'Y': "'a ⇒ real",
               'Z': "'a ⇒ real",
               'm': "'a set ⇒ real",
               'p': 'nat ⇒ real',
               'q': 'real'},
      'prop': ['(∀n. has_lebesgue_integral D m (X n) (p n)) ',
               '⟶ has_lebesgue_integral D m Y q ',
               '   ⟶ (∀n. almost_everywhere D m (λw. abs (X n w) ≤ Y w)) ',
               '      ⟶ almost_everywhere D m (λw. seq_lim (λn. X n w) (Z w)) ',
               '         ⟶ random_var (measurable_sets D) Z ',
               '            ⟶ (∃z. has_lebesgue_integral D m Z z ∧ ',
               '                  seq_lim p z ∧ ',
               '                  (∃g. (∀n. has_lebesgue_integral D m (λw. abs (X n w - Z w)) (g n)) ∧ '
               'seq_lim g 0))']}),
    ('dominated_convergence_ae',
     {'name': 'ae_unbounded_null',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'V': "nat ⇒ 'a ⇒ real",
               'b': 'real',
               'm': "'a set ⇒ real",
               'v': 'nat ⇒ real'},
      'prop': ['is_measure D m ',
               '⟶ (∀n. has_lebesgue_integral D m (V n) (v n)) ',
               '   ⟶ (∀n. ∀w. 0 ≤ V n w) ',
               '      ⟶ (∀n. ∀w. V n w ≤ V (Suc n) w) ',
               '         ⟶ (∀n. v n ≤ b) ⟶ almost_everywhere D m (λw. ∃c. ∀n. V n w ≤ c)']}),
    ('ae_unbounded_null',
     {'name': 'lebesgue_integral_beppo_levi',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'X': "nat ⇒ 'a ⇒ real",
               'b': 'real',
               'm': "'a set ⇒ real",
               'p': 'nat ⇒ real'},
      'prop': ['is_measure D m ',
               '⟶ (∀n. has_lebesgue_integral D m (X n) (p n)) ',
               '   ⟶ (∀n. almost_everywhere D m (λw. X n w ≤ X (Suc n) w)) ',
               '      ⟶ (∀n. p n ≤ b) ',
               '         ⟶ (∃Z. ∃z. has_lebesgue_integral D m Z z ∧ ',
               '                 almost_everywhere D m (λw. seq_lim (λn. X n w) (Z w)) ∧ seq_lim p '
               'z)']}),
    ('lebesgue_integral_beppo_levi',
     {'name': 'ae_partial_sums',
      'ty': 'thm',
      'vars': {'g': 'nat ⇒ real', 'l': 'real', 'u': 'nat ⇒ real'},
      'prop': ['(∀k. g k = psum (λn. abs (u n)) k) ',
               '⟶ seq_lim g l ',
               '   ⟶ (∀k. abs (psum u k) ≤ g k ∧ g k ≤ l) ∧ (∃s. seq_lim (λk. psum u k) s)']}),
    ('ae_partial_sums',
     {'name': 'lebesgue_integral_series',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'X': "nat ⇒ 'a ⇒ real",
               'b': 'real',
               'm': "'a set ⇒ real",
               'p': 'nat ⇒ real',
               'q': 'nat ⇒ real'},
      'prop': ['is_measure D m ',
               '⟶ (∀n. has_lebesgue_integral D m (X n) (p n)) ',
               '   ⟶ (∀n. has_lebesgue_integral D m (λw. abs (X n w)) (q n)) ',
               '      ⟶ (∀k. psum q k ≤ b) ',
               '         ⟶ (∃Z. ∃z. has_lebesgue_integral D m Z z ∧ ',
               '                 almost_everywhere D m ',
               '                   (λw. seq_lim (λk. psum (λn. X n w) k) (Z w) ∧ (∃c. ∀k. psum (λn. '
               'abs (X n w)) k ≤ c)) ∧ ',
               '                 seq_lim (λk. psum p k) z)']}),
    ('lebesgue_integral_series',
     {'name': 'ae_cut_rv',
      'ty': 'thm',
      'vars': {'M': "'a set set", 'N': "'a set", 'Z': "'a ⇒ real"},
      'prop': ['sigma_algebra M ',
               '⟶ N ∈ M ⟶ random_var M Z ⟶ random_var M (λw. if w ∈ N then 0 else Z w)']}),
    ('ae_cut_rv',
     {'name': 'ae_le_of_eps',
      'ty': 'thm',
      'vars': {'a': 'real', 'b': 'real'},
      'prop': '(∀e. 0 < e ⟶ a ≤ b + e) ⟶ a ≤ b'}),
    ('ae_le_of_eps',
     {'name': 'ae_tail_inf',
      'ty': 'thm',
      'vars': {'n': 'nat', 'u': 'nat ⇒ real'},
      'prop': ['(∀k. 0 ≤ u k) ',
               '⟶ (∃y. (∀k. n ≤ k ⟶ y ≤ u k) ∧ (∀c. (∀k. n ≤ k ⟶ c ≤ u k) ⟶ c ≤ y))']}),
    ('ae_tail_inf',
     {'name': 'fatou',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'X': "nat ⇒ 'a ⇒ real",
               'Z': "'a ⇒ real",
               'c': 'real',
               'm': "'a set ⇒ real",
               'p': 'nat ⇒ real'},
      'prop': ['is_measure D m ',
               '⟶ (∀n. has_lebesgue_integral D m (X n) (p n)) ',
               '   ⟶ (∀n. almost_everywhere D m (λw. 0 ≤ X n w)) ',
               '      ⟶ random_var (measurable_sets D) Z ',
               '         ⟶ almost_everywhere D m (λw. 0 ≤ Z w) ',
               '            ⟶ almost_everywhere D m (λw. ∀e. 0 < e ⟶ (∃K. ∀n. K ≤ n ⟶ Z w - e ≤ X n '
               'w)) ',
               '               ⟶ (∀d. c < d ⟶ (∀K. ∃n. K ≤ n ∧ p n ≤ d)) ',
               '                  ⟶ (∃z. has_lebesgue_integral D m Z z ∧ z ≤ c)']}),
    ('fatou',
     {'name': 'ae_limit_facts',
      'ty': 'thm',
      'vars': {'l': 'real', 'u': 'nat ⇒ real'},
      'prop': ['(∀n. 0 ≤ u n) ',
               '⟶ seq_lim u l ⟶ 0 ≤ l ∧ (∀e. 0 < e ⟶ (∃K. ∀n. K ≤ n ⟶ l - e ≤ u n))']}),
    ('ae_limit_facts',
     {'name': 'fatou_limit',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'X': "nat ⇒ 'a ⇒ real",
               'Z': "'a ⇒ real",
               'c': 'real',
               'm': "'a set ⇒ real",
               'p': 'nat ⇒ real'},
      'prop': ['is_measure D m ',
               '⟶ (∀n. has_lebesgue_integral D m (X n) (p n)) ',
               '   ⟶ (∀n. almost_everywhere D m (λw. 0 ≤ X n w)) ',
               '      ⟶ random_var (measurable_sets D) Z ',
               '         ⟶ almost_everywhere D m (λw. seq_lim (λn. X n w) (Z w)) ',
               '            ⟶ (∀d. c < d ⟶ (∀K. ∃n. K ≤ n ∧ p n ≤ d)) ',
               '               ⟶ (∃z. has_lebesgue_integral D m Z z ∧ z ≤ c)']}),
    ('fatou_limit',
     {'name': 'borel_cantelli_measure',
      'ty': 'thm',
      'vars': {'A': "nat ⇒ 'a set", 'D': "'a set set", 'b': 'real', 'm': "'a set ⇒ real"},
      'prop': ['is_measure D m ',
               '⟶ (∀n. A n ∈ D) ',
               '   ⟶ (∀k. psum (λn. m (A n)) k ≤ b) ',
               '      ⟶ almost_everywhere D m (λw. ∃N. ∀n. N ≤ n ⟶ ¬(w ∈ A n))']}),
    ('borel_cantelli_measure',
     {'name': 'measure_subtract',
      'ty': 'thm',
      'vars': {'A': "'a set", 'B': "'a set", 'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': 'is_measure D m ⟶ A ∈ D ⟶ B ∈ D ⟶ (∀w. w ∈ B ⟶ w ∈ A) ⟶ m (diff A B) = m A - m B'}),
    ('measure_subtract',
     {'name': 'measure_continuity_decreasing',
      'ty': 'thm',
      'vars': {'C': "'a set", 'D': "'a set set", 'T': "nat ⇒ 'a set", 'm': "'a set ⇒ real"},
      'prop': ['is_measure D m ',
               '⟶ (∀n. T n ∈ D) ',
               '   ⟶ (∀n. ∀w. w ∈ T (Suc n) ⟶ w ∈ T n) ',
               '      ⟶ (∀w. w ∈ C ⟷ (∀n. w ∈ T n)) ⟶ C ∈ D ∧ seq_lim (λn. m (T n)) (m C)']}),
    ('measure_continuity_decreasing',
     {'name': 'ae_min_limit',
      'ty': 'thm',
      'vars': {'t': 'real'},
      'prop': '0 ≤ t ⟶ seq_lim (λn. min t (of_nat n)) t'}),
    ('ae_min_limit',
     {'name': 'ae_abs_integrable',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'X': "'a ⇒ real", 'm': "'a set ⇒ real", 'r': 'real'},
      'prop': ['has_lebesgue_integral D m X r ',
               '⟶ (∃s. has_lebesgue_integral D m (λw. abs (X w)) s)']}),
    ('ae_abs_integrable',
     {'name': 'ae_truncation',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'Y': "'a ⇒ real", 'e': 'real', 'm': "'a set ⇒ real", 's': 'real'},
      'prop': ['has_lebesgue_integral D m Y s ',
               '⟶ (∀w. 0 ≤ Y w) ',
               '   ⟶ 0 < e ',
               '      ⟶ (∃n. ∃t. has_lebesgue_integral D m (λw. min (Y w) (of_nat n)) t ∧ s - t ≤ e)']}),
    ('ae_truncation',
     {'name': 'lebesgue_integral_absolutely_continuous',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'X': "'a ⇒ real", 'e': 'real', 'm': "'a set ⇒ real", 'r': 'real'},
      'prop': ['has_lebesgue_integral D m X r ',
               '⟶ 0 < e ',
               '   ⟶ (∃d. 0 < d ∧ ',
               '         (∀A. A ∈ D ',
               '            ⟶ m A ≤ d ',
               '               ⟶ (∃t. has_lebesgue_integral D m (λw. if w ∈ A then abs (X w) else 0) t '
               '∧ t ≤ e)))']}),
    ('lebesgue_integral_absolutely_continuous',
     {'name': 'lebesgue_integral_tail',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'X': "'a ⇒ real", 'e': 'real', 'm': "'a set ⇒ real", 'r': 'real'},
      'prop': ['has_lebesgue_integral D m X r ',
               '⟶ 0 < e ',
               '   ⟶ (∃E. ∃t. E ∈ D ∧ has_lebesgue_integral D m (λw. if w ∈ E then 0 else abs (X w)) t '
               '∧ t ≤ e)']}),
    ('lebesgue_integral_tail',
     {'name': 'lebesgue_integral_density',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'X': "'a ⇒ real", 'm': "'a set ⇒ real", 'r': 'real'},
      'prop': ['has_lebesgue_integral D m X r ',
               '⟶ (∀w. 0 ≤ X w) ',
               '   ⟶ is_measure (measurable_sets D) ',
               '        (λA. lebesgue_integral D m (λw. if w ∈ A then X w else 0))']}),
    ('lebesgue_integral_density',
     {'name': 'ae_image_mem',
      'ty': 'thm',
      'vars': {'B': "'b set", 'D': "'a set set", 'f': "'a ⇒ 'b"},
      'prop': 'B ∈ image_sets f D ⟷ {w. f w ∈ B} ∈ D'}),
    ('ae_image_mem',
     {'name': 'is_measure_image',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'f': "'a ⇒ 'b", 'm': "'a set ⇒ real"},
      'prop': 'is_measure D m ⟶ is_measure (image_sets f D) (image_measure f m)'}),
    ('is_measure_image',
     {'name': 'ae_image_level',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'c': 'real', 'f': "'a ⇒ 'b", 'g': "'b ⇒ real"},
      'prop': '{y. c ≤ g y} ∈ image_sets f D ⟷ {w. c ≤ g (f w)} ∈ D'}),
    ('ae_image_level',
     {'name': 'ae_image_stair',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'K': 'nat',
               'd': 'real',
               'f': "'a ⇒ 'b",
               'g': "'b ⇒ real",
               'm': "'a set ⇒ real"},
      'prop': ['is_measure D m ',
               '⟶ 0 < d ',
               '   ⟶ (∀c. 0 < c ⟶ {w. c ≤ g (f w)} ∈ D) ',
               '      ⟶ (∃t. has_lebesgue_integral D m ',
               '              (λw. psum (λi. if of_nat (Suc i) * d ≤ g (f w) then d else 0) K) ',
               '              t ∧ ',
               '            has_lebesgue_integral (image_sets f D) (image_measure f m) ',
               '              (λy. psum (λi. if of_nat (Suc i) * d ≤ g y then d else 0) K) ',
               '              t)']}),
    ('ae_image_stair',
     {'name': 'ae_image_le',
      'ty': 'thm',
      'vars': {'K': 'nat', 'd': 'real', 'g': "'b ⇒ real"},
      'prop': ['0 < d ',
               '⟶ (∀y. 0 ≤ g y) ',
               '   ⟶ (∀y. psum (λi. if of_nat (Suc i) * d ≤ g y then d else 0) K ≤ g y ∧ ',
               '         (g y ≤ of_nat K * d ',
               '          ⟶ g y - d ≤ psum (λi. if of_nat (Suc i) * d ≤ g y then d else 0) K) ∧ ',
               '         0 ≤ psum (λi. if of_nat (Suc i) * d ≤ g y then d else 0) K)']}),
    ('ae_image_le',
     {'name': 'ae_image_nonneg_back',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'f': "'a ⇒ 'b", 'g': "'b ⇒ real", 'm': "'a set ⇒ real", 'r': 'real'},
      'prop': ['is_measure D m ',
               '⟶ (∀y. 0 ≤ g y) ',
               '   ⟶ has_lebesgue_integral D m (λw. g (f w)) r ',
               '      ⟶ (∃z. has_lebesgue_integral (image_sets f D) (image_measure f m) g z ∧ z ≤ r)']}),
    ('ae_image_nonneg_back',
     {'name': 'ae_image_nonneg',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'f': "'a ⇒ 'b", 'g': "'b ⇒ real", 'm': "'a set ⇒ real", 'r': 'real'},
      'prop': ['is_measure D m ',
               '⟶ (∀y. 0 ≤ g y) ',
               '   ⟶ has_lebesgue_integral (image_sets f D) (image_measure f m) g r ',
               '      ⟶ (∃z. has_lebesgue_integral D m (λw. g (f w)) z ∧ z ≤ r)']}),
    ('ae_image_nonneg',
     {'name': 'ae_image_exact',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'f': "'a ⇒ 'b", 'g': "'b ⇒ real", 'm': "'a set ⇒ real", 'r': 'real'},
      'prop': ['is_measure D m ',
               '⟶ (∀y. 0 ≤ g y) ',
               '   ⟶ has_lebesgue_integral (image_sets f D) (image_measure f m) g r ⟷ ',
               '      has_lebesgue_integral D m (λw. g (f w)) r']}),
    ('ae_image_exact',
     {'name': 'ae_parts',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'X': "'a ⇒ real", 'm': "'a set ⇒ real", 'r': 'real'},
      'prop': ['has_lebesgue_integral D m X r ',
               '⟶ (∃s. has_lebesgue_integral D m (λw. (abs (X w) + X w) / 2) ((s + r) / 2) ∧ ',
               '      has_lebesgue_integral D m (λw. (abs (X w) - X w) / 2) ((s - r) / 2))']}),
    ('ae_parts',
     {'name': 'lebesgue_integral_image',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'f': "'a ⇒ 'b", 'g': "'b ⇒ real", 'm': "'a set ⇒ real", 'r': 'real'},
      'prop': ['is_measure D m ',
               '⟶ has_lebesgue_integral (image_sets f D) (image_measure f m) g r ⟷ ',
               '   has_lebesgue_integral D m (λw. g (f w)) r']}),
    ('lebesgue_integral_image',
     {'name': 'ae_completion_mem',
      'ty': 'thm',
      'vars': {'A': "'a set", 'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': ['A ∈ completion_sets D m ⟷ ',
               '(∃B. ∃C. B ∈ D ∧ C ∈ D ∧ B ⊆ A ∧ A ⊆ C ∧ m (diff C B) = 0)']}),
    ('ae_completion_mem',
     {'name': 'ae_completion_intro',
      'ty': 'thm',
      'vars': {'A': "'a set", 'B': "'a set", 'C': "'a set", 'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': 'B ∈ D ⟶ C ∈ D ⟶ B ⊆ A ⟶ A ⊆ C ⟶ m (diff C B) = 0 ⟶ A ∈ completion_sets D m'}),
    ('ae_completion_intro',
     {'name': 'ae_completion_same',
      'ty': 'thm',
      'vars': {'B': "'a set", 'C': "'a set", 'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': 'is_measure D m ⟶ B ∈ D ⟶ C ∈ D ⟶ B ⊆ C ⟶ m (diff C B) = 0 ⟶ m C = m B'}),
    ('ae_completion_same',
     {'name': 'ae_completion_value',
      'ty': 'thm',
      'vars': {'A': "'a set", 'B': "'a set", 'C': "'a set", 'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': ['is_measure D m ',
               '⟶ B ∈ D ',
               '   ⟶ C ∈ D ⟶ B ⊆ A ⟶ A ⊆ C ⟶ m (diff C B) = 0 ⟶ completion_measure D m A = m B']}),
    ('ae_completion_value',
     {'name': 'ae_completion_extends',
      'ty': 'thm',
      'vars': {'A': "'a set", 'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': ['is_measure D m ',
               '⟶ A ∈ D ⟶ A ∈ completion_sets D m ∧ completion_measure D m A = m A']}),
    ('ae_completion_extends',
     {'name': 'ae_completion_parts',
      'ty': 'thm',
      'vars': {'A': "'a set", 'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': ['is_measure D m ',
               '⟶ A ∈ completion_sets D m ',
               '   ⟶ (∃B. ∃C. B ∈ D ∧ ',
               '           C ∈ D ∧ B ⊆ A ∧ A ⊆ C ∧ m (diff C B) = 0 ∧ completion_measure D m A = m '
               'B)']}),
    ('ae_completion_parts',
     {'name': 'is_measure_completion',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': 'is_measure D m ⟶ is_measure (completion_sets D m) (completion_measure D m)'}),
    ('is_measure_completion',
     {'name': 'complete_measure_completion',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': 'is_measure D m ⟶ complete_measure (completion_sets D m) (completion_measure D m)'}),
    ('complete_measure_completion',
     {'name': 'ae_measure_agree',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'k': "'a set ⇒ real", 'm': "'a set ⇒ real"},
      'prop': 'is_measure D m ⟶ (∀A. A ∈ D ⟶ k A = m A) ⟶ is_measure D k'}),
    ('ae_measure_agree',
     {'name': 'ae_lower_sum_agree',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'U': "'a ⇒ real",
               'k': "'a set ⇒ real",
               'm': "'a set ⇒ real",
               's': 'real'},
      'prop': '(∀A. A ∈ D ⟶ k A = m A) ⟶ lower_sum D m U s ⟶ lower_sum D k U s'}),
    ('ae_lower_sum_agree',
     {'name': 'ae_expect_extend',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'E': "'a set set",
               'U': "'a ⇒ real",
               'k': "'a set ⇒ real",
               'm': "'a set ⇒ real",
               'p': 'real'},
      'prop': ['is_measure D m ',
               '⟶ is_measure E k ',
               '   ⟶ (∀A. A ∈ D ⟶ A ∈ E) ',
               '      ⟶ (∀A. A ∈ D ⟶ k A = m A) ',
               '         ⟶ (∀w. 0 ≤ U w) ',
               '            ⟶ (∀c. 0 < c ⟶ {w. c ≤ U w} ∈ D) ⟶ expect_pos D m U p ⟶ expect_pos E k U '
               'p']}),
    ('ae_expect_extend',
     {'name': 'ae_integral_extend',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'E': "'a set set",
               'X': "'a ⇒ real",
               'k': "'a set ⇒ real",
               'm': "'a set ⇒ real",
               'r': 'real'},
      'prop': ['is_measure E k ',
               '⟶ (∀A. A ∈ D ⟶ A ∈ E) ',
               '   ⟶ (∀A. A ∈ D ⟶ k A = m A) ',
               '      ⟶ has_lebesgue_integral D m X r ⟶ has_lebesgue_integral E k X r']}),
    ('ae_integral_extend',
     {'name': 'ae_complete_rv',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'X': "'a ⇒ real", 'Z': "'a ⇒ real", 'm': "'a set ⇒ real"},
      'prop': ['complete_measure D m ',
               '⟶ random_var (measurable_sets D) X ',
               '   ⟶ almost_everywhere D m (λw. X w = Z w) ⟶ random_var (measurable_sets D) Z']}),
    ('ae_complete_rv',
     {'name': 'lebesgue_integral_ae_eq_complete',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'X': "'a ⇒ real",
               'Z': "'a ⇒ real",
               'm': "'a set ⇒ real",
               'r': 'real'},
      'prop': ['complete_measure D m ',
               '⟶ has_lebesgue_integral D m X r ',
               '   ⟶ almost_everywhere D m (λw. X w = Z w) ⟶ has_lebesgue_integral D m Z r']}),
    ('lebesgue_integral_ae_eq_complete',
     {'name': 'dominated_convergence_complete',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'X': "nat ⇒ 'a ⇒ real",
               'Y': "'a ⇒ real",
               'Z': "'a ⇒ real",
               'm': "'a set ⇒ real",
               'p': 'nat ⇒ real',
               'q': 'real'},
      'prop': ['complete_measure D m ',
               '⟶ (∀n. has_lebesgue_integral D m (X n) (p n)) ∧ has_lebesgue_integral D m Y q ',
               '   ⟶ (∀n. almost_everywhere D m (λw. abs (X n w) ≤ Y w)) ',
               '      ⟶ almost_everywhere D m (λw. seq_lim (λn. X n w) (Z w)) ',
               '         ⟶ (∃z. has_lebesgue_integral D m Z z ∧ ',
               '               seq_lim p z ∧ ',
               '               (∃g. (∀n. has_lebesgue_integral D m (λw. abs (X n w - Z w)) (g n)) ∧ '
               'seq_lim g 0))']}),
    ('dominated_convergence_complete',
     {'name': 'complete_measure_real',
      'ty': 'thm',
      'vars': {},
      'prop': 'complete_measure real_measurable_sets real_measure'}),
    ('complete_measure_real',
     {'name': 'lebesgue_integral_completion',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'X': "'a ⇒ real", 'm': "'a set ⇒ real", 'r': 'real'},
      'prop': ['has_lebesgue_integral D m X r ',
               '⟶ has_lebesgue_integral (completion_sets D m) (completion_measure D m) X r']}),
    ('lebesgue_integral_completion',
     {'name': 'sigma_finite_real',
      'ty': 'thm',
      'vars': {},
      'prop': 'sigma_finite real_measurable_sets'}),
    ('sigma_finite_real',
     {'name': 'sigma_finite_increasing',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': ['is_measure D m ',
               '⟶ sigma_finite D ⟶ (∃S. (∀n. S n ∈ D) ∧ (∀n. S n ⊆ S (Suc n)) ∧ (∀w. ∃n. w ∈ S n))']}),
    ('sigma_finite_increasing',
     {'name': 'sigma_finite_disjoint',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': ['is_measure D m ',
               '⟶ sigma_finite D ',
               '   ⟶ (∃S. (∀n::nat. S n ∈ D) ∧ (∀i. ∀j. ∀w. w ∈ S i ∧ w ∈ S j ⟶ i = j) ∧ (∀w. ∃n. w ∈ '
               'S n))']}),
    ('sigma_finite_disjoint',
     {'name': 'sigma_finite_measurable_union',
      'ty': 'thm',
      'vars': {'A': "'a set", 'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': ['is_measure D m ',
               '⟶ sigma_finite D ',
               '   ⟶ A ∈ measurable_sets D ⟶ (∃S. (∀n::nat. S n ∈ D) ∧ (∀w. w ∈ A ⟷ (∃n. w ∈ S n)))']}),
]
