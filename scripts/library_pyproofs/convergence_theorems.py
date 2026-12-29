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
]
