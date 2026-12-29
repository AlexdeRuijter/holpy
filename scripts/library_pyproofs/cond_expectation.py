# ruff: noqa
"""Proofs of ``cond_expectation``: Redig, Martingales in Discrete Time, chapter 1.

Everything is for a probability ``P`` on ``M`` and a sigma algebra ``F`` below ``M``, with
``has_cond_expect M M P F X Y`` as the relation."""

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
register_domain('coeffs')(lambda _c, _e: Domain(TFun(NatType, RealType)))
register_domain('setseqs')(lambda _c, _e: Domain(TFun(NatType, SET)))
register_domain('rsets')(lambda _c, _e: Domain(TConst('set', RealType)))
register_domain('processes')(lambda _c, _e: Domain(TFun(NatType, TFun(TVar('a'), RealType))))


@theorem(theory='cond_expectation')
def cexp_parts(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real]):
    "What a conditional expectation for a probability says, with expectations."
    sp, h = given(prob_space(M, P), has_cond_expect(M, M, P, F, X, Y))
    show(sigma_algebra(F) and all(implies(A in F, A in M) for A in sets) and random_var(F, Y)
        and any(has_expect(M, P, X, p) and has_expect(M, P, Y, p) for p in real)
        and all(implies(A in F, implies(has_expect(M, P, lambda w: X(w) if w in A else 0, r), has_expect(M, P, lambda w: Y(w) if w in A else 0, r))) for A in sets for r in real))
    pa = L.cond_expect_parts(h)
    s = L.conjD1(pa)
    sub = L.conjD1(L.conjD2(pa))
    ex = L.conjD1(L.conjD2(L.conjD2(pa)))
    rv = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(pa)))))
    v = L.conjD2(L.conjD2(L.conjD2(L.conjD2(L.conjD2(pa)))))
    sg = L.prob_space_sigma(sp)
    uv: Set[a].univ in M = L.conjD1(L.sigma_algebra_def(sg))
    om: measure_on(M, M, P) and (P(Set[a].univ) == 1) = by(auto, L.measure_on_prob(M, P), sp)
    one: P(Set[a].univ) == 1 = L.conjD2(om)
    p, x = choose(ex)
    xk: has_integral_on(M, M, P, X, p) and (P(Set[a].univ) == 1) = L.conjI(x, one)
    hx: has_expect(M, P, X, p) = by(auto, L.has_expect_integral_on(M, P, X, p), xk)
    hy: has_expect(M, P, Y, p) = L.cond_expect_mean(h, hx)
    both: has_expect(M, P, X, p) and has_expect(M, P, Y, p) = L.conjI(hx, hy)
    e: any(has_expect(M, P, X, p) and has_expect(M, P, Y, p) for p in real) = by(both, witness=p)
    tail: (Set[a].univ in M) and (P(Set[a].univ) == 1) = L.conjI(uv, one)
    for A in sets:
        for r in real:
            if (A in F) and has_expect(M, P, lambda w: X(w) if w in A else 0, r):
                hh: (A in F) and has_expect(M, P, lambda w: X(w) if w in A else 0, r)
                hA: A in F = L.conjD1(hh)
                hr: has_expect(M, P, lambda w: X(w) if w in A else 0, r) = L.conjD2(hh)
                xl: has_lebesgue_integral(M, P, lambda w: X(w) if w in A else 0, r) and ((Set[a].univ in M) and (P(Set[a].univ) == 1)) = by(auto, L.has_expect_lebesgue(M, P, lambda w: X(w) if w in A else 0, r), hr)
                yl: has_lebesgue_integral(M, P, lambda w: Y(w) if w in A else 0, r) = by(v, hA, L.conjD1(xl))
                yy: has_lebesgue_integral(M, P, lambda w: Y(w) if w in A else 0, r) and ((Set[a].univ in M) and (P(Set[a].univ) == 1)) = L.conjI(yl, tail)
                fin: has_expect(M, P, lambda w: Y(w) if w in A else 0, r) = by(auto, L.has_expect_lebesgue(M, P, lambda w: Y(w) if w in A else 0, r), yy)
            al: implies(A in F, implies(has_expect(M, P, lambda w: X(w) if w in A else 0, r), has_expect(M, P, lambda w: Y(w) if w in A else 0, r))) = auto
    r1: sigma_algebra(F) and all(implies(A in F, A in M) for A in sets) = L.conjI(s, sub)
    r2: sigma_algebra(F) and all(implies(A in F, A in M) for A in sets) and random_var(F, Y) = by(auto, r1, rv)
    return by(auto, r2, e, al)

@theorem(theory='cond_expectation')
def cexp_ae_le(M: Set[Set[a]], P: Fn[Set[a], real], U: Fn[a, real], V: Fn[a, real], N: Set[a], p: real, q: real):
    "Expectations are ordered when the variables are ordered off a null set."
    x, y, nM, z, le = given(has_expect(M, P, U, p), has_expect(M, P, V, q), N in M, P(N) == 0, all(implies(~(w in N), U(w) <= V(w)) for w in a))
    show(p <= q)
    sp = L.expect_space(x)
    om: measure_on(M, M, P) and (P(Set[a].univ) == 1) = by(auto, L.measure_on_prob(M, P), sp)
    xl: has_lebesgue_integral(M, P, U, p) and ((Set[a].univ in M) and (P(Set[a].univ) == 1)) = by(auto, L.has_expect_lebesgue(M, P, U, p), x)
    yl: has_lebesgue_integral(M, P, V, q) and ((Set[a].univ in M) and (P(Set[a].univ) == 1)) = by(auto, L.has_expect_lebesgue(M, P, V, q), y)
    return L.lint_ae_le(nM, z, L.conjD1(xl), L.conjD1(yl), le)

@theorem(theory='cond_expectation')
def cexp_abs_expect(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], q: real):
    "The absolute value of an integrable variable is integrable."
    x = given(has_expect(M, P, X, q))
    show(any(has_expect(M, P, lambda w: abs(X(w)), p) for p in real))
    sp = L.expect_space(x)
    sg = L.prob_space_sigma(sp)
    rx: random_var(M, X) = L.expect_rv(x)
    p1, h1 = choose(L.expect_parts(x))
    q1, h2 = choose(h1)
    pp: expect_pos(M, P, lambda w: X(w) if 0 <= X(w) else 0, p1) = L.conjD1(h2)
    zero: random_var(M, lambda w: real(0)) = L.rv_const(sg)
    mx: random_var(M, lambda w: max(X(w), real(0))) = L.rv_max(sg, rx, zero)
    for w in a:
        m1: max(X(w), real(0)) == (real(0) if X(w) <= real(0) else X(w)) = L.real_max_def
        ad: abs(X(w)) == (X(w) if 0 <= X(w) else -(X(w))) = L.real_abs_def
        if 0 <= X(w):
            c: 0 <= X(w)
            i1: (X(w) if 0 <= X(w) else real(0)) == X(w) = L.if_P(c)
            i3: (X(w) if 0 <= X(w) else -(X(w))) == X(w) = L.if_P(c)
            if X(w) <= real(0):
                l: X(w) <= real(0)
                k1: (real(0) if X(w) <= real(0) else X(w)) == real(0) = L.if_P(l)
                f1: max(X(w), real(0)) == (X(w) if 0 <= X(w) else real(0)) = linarith(m1, k1, i1, c, l)
            else:
                l: ~(X(w) <= real(0))
                k2: (real(0) if X(w) <= real(0) else X(w)) == X(w) = L.if_not_P(l)
                f2: max(X(w), real(0)) == (X(w) if 0 <= X(w) else real(0)) = linarith(m1, k2, i1)
            e1: max(X(w), real(0)) == (X(w) if 0 <= X(w) else real(0)) = by(auto, f1, f2)
            a1: 2 * (X(w) if 0 <= X(w) else real(0)) - X(w) == abs(X(w)) = linarith(i1, i3, ad)
            n1: 0 <= (X(w) if 0 <= X(w) else real(0)) = linarith(i1, c)
        else:
            c: ~(0 <= X(w))
            i1: (X(w) if 0 <= X(w) else real(0)) == 0 = L.if_not_P(c)
            i3: (X(w) if 0 <= X(w) else -(X(w))) == -(X(w)) = L.if_not_P(c)
            le: X(w) <= real(0) = linarith(c)
            i4: (real(0) if X(w) <= real(0) else X(w)) == real(0) = L.if_P(le)
            e2: max(X(w), real(0)) == (X(w) if 0 <= X(w) else real(0)) = linarith(m1, i4, i1)
            a2: 2 * (X(w) if 0 <= X(w) else real(0)) - X(w) == abs(X(w)) = linarith(i1, i3, ad)
            n2: 0 <= (X(w) if 0 <= X(w) else real(0)) = linarith(i1)
        e: max(X(w), real(0)) == (X(w) if 0 <= X(w) else real(0)) = by(auto, e1, e2)
        ab: 2 * (X(w) if 0 <= X(w) else real(0)) - X(w) == abs(X(w)) = by(auto, a1, a2)
        nn: 0 <= (X(w) if 0 <= X(w) else real(0)) = by(auto, n1, n2)
    rp: random_var(M, lambda w: X(w) if 0 <= X(w) else 0) = L.rv_same(mx, e)
    xp: has_expect(M, P, lambda w: X(w) if 0 <= X(w) else 0, p1) = L.expect_of_pos(sp, rp, nn, pp)
    two: has_expect(M, P, lambda w: 2 * (X(w) if 0 <= X(w) else 0), 2 * p1) = L.expect_scale(xp, c=2)
    d: has_expect(M, P, lambda w: 2 * (X(w) if 0 <= X(w) else 0) - X(w), 2 * p1 - q) = L.expect_sub(two, x)
    same: 2 * p1 - q == 2 * p1 - q = L.eq_refl
    r: has_expect(M, P, lambda w: abs(X(w)), 2 * p1 - q) = L.expect_same(d, ab, same)
    return by(r, witness=2 * p1 - q)

@theorem(theory='cond_expectation')
def cexp_dom_lim(M: Set[Set[a]], P: Fn[Set[a], real], U: Fn[nat, Fn[a, real]], V: Fn[a, real], Z: Fn[a, real], p: Fn[nat, real], q: real, r: real):
    "Dominated convergence when the limit is known to have the expectation r."
    h, hV, dm, lim, hZ = given(all(has_expect(M, P, U(n), p(n)) for n in nat), has_expect(M, P, V, q),
        all(abs(U(n, w)) <= V(w) for n in nat for w in a),
        all(seq_lim(lambda n: U(n, w), Z(w)) for w in a), has_expect(M, P, Z, r))
    show(seq_lim(p, r))
    z, hz = choose(L.dominated_convergence(h, hV, dm, lim))
    e: z == r = L.expect_unique(L.conjD1(hz), hZ)
    return L.seq_lim_value(L.conjD2(hz), e)

@theorem(theory='cond_expectation')
def cexp_eq_mul(t: real, z: real, x: real):
    h = given(t == z)
    show(t * x == z * x)
    r: z * x == z * x = L.eq_refl
    return by(h, r)

@theorem(theory='cond_expectation')
def cexp_eq_abs(x: real, y: real):
    h = given(x == y)
    show(abs(x) == abs(y))
    r: abs(y) == abs(y) = L.eq_refl
    return by(h, r)

@theorem(theory='cond_expectation')
def cexp_cut_abs(t: real, z: real, x: real):
    h = given((t == z) or (t == 0))
    show(abs(t * x) <= abs(z * x))
    if t == z:
        c: t == z
        r1: abs(t * x) <= abs(z * x) = by(c, L.real_le_refl)
    else:
        c: ~(t == z)
        d: t == 0 = by(auto, h, c)
        z0: 0 * x == 0 = L.real_mul_lzero
        e: t * x == 0 = by(d, z0)
        a0: abs(real(0)) == 0 = L.real_abs_0
        e2: abs(t * x) == 0 = by(e, a0)
        r2: abs(t * x) <= abs(z * x) = linarith(e2, L.real_abs_pos(x=z * x))
    return by(auto, r1, r2)

@theorem(theory='cond_expectation')
def cexp_tok(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real], Z: Fn[a, real], q: real):
    "Redig, Theorem 1.2: a factor of F comes out, when the product is integrable."
    sp, h, rz, zx = given(prob_space(M, P), has_cond_expect(M, M, P, F, X, Y), random_var(F, Z), has_expect(M, P, lambda w: Z(w) * X(w), q))
    show(has_cond_expect(M, M, P, F, lambda w: Z(w) * X(w), lambda w: Z(w) * Y(w)))
    pa = L.cexp_parts(sp, h)
    s = L.conjD1(pa)
    sub = L.conjD1(L.conjD2(pa))
    ry = L.conjD1(L.conjD2(L.conjD2(pa)))
    sg = L.prob_space_sigma(sp)
    ryM: random_var(M, Y) = L.cond_rv_larger(ry, sub)
    rzM: random_var(M, Z) = L.cond_rv_larger(rz, sub)
    rzx: random_var(M, lambda w: Z(w) * X(w)) = L.expect_rv(zx)
    azx: random_var(M, lambda w: abs(Z(w) * X(w))) = L.rv_abs(sg, rzx)
    e0, he = choose(L.cexp_abs_expect(zx))

    def T(n: nat, w: a):
        return Z(w) if abs(Z(w)) <= real(n) else real(0)

    az: random_var(F, lambda w: abs(Z(w))) = L.rv_abs(s, rz)
    for n in nat:
        ev: {w for w in a if abs(Z(w)) <= real(n)} in F = L.rv_le(az)
        rr: random_var(F, lambda w: Z(w) if w in {w for w in a if abs(Z(w)) <= real(n)} else 0) = L.rv_restrict(s, ev, rz)
        for w in a:
            mm: (w in {w for w in a if abs(Z(w)) <= real(n)}) == (abs(Z(w)) <= real(n)) = L.member_collect
            if abs(Z(w)) <= real(n):
                c: abs(Z(w)) <= real(n)
                i1: T(n, w) == Z(w) = L.if_P(c)
                o1: (T(n, w) == Z(w)) or (T(n, w) == 0) = by(auto, i1)
                inn: w in {w for w in a if abs(Z(w)) <= real(n)} = by(auto, mm, c)
                i2: (Z(w) if w in {w for w in a if abs(Z(w)) <= real(n)} else 0) == Z(w) = L.if_P(inn)
                e1: (Z(w) if w in {w for w in a if abs(Z(w)) <= real(n)} else 0) == T(n, w) = by(i1, i2)
                t1: abs(T(n, w)) <= real(n) = by(i1, c)
                t2: abs(T(n, w)) <= abs(Z(w)) = linarith(i1, L.real_le_refl(x=abs(Z(w))))
            else:
                c: ~(abs(Z(w)) <= real(n))
                i1: T(n, w) == 0 = L.if_not_P(c)
                o2: (T(n, w) == Z(w)) or (T(n, w) == 0) = by(auto, i1)
                nin: ~(w in {w for w in a if abs(Z(w)) <= real(n)}) = by(auto, mm, c)
                i2: (Z(w) if w in {w for w in a if abs(Z(w)) <= real(n)} else 0) == 0 = L.if_not_P(nin)
                e2: (Z(w) if w in {w for w in a if abs(Z(w)) <= real(n)} else 0) == T(n, w) = by(i1, i2)
                t3: abs(T(n, w)) <= real(n) = linarith(i1, L.real_pos(n=n), L.real_abs_def(x=T(n, w)))
                t4: abs(T(n, w)) <= abs(Z(w)) = linarith(i1, L.real_abs_pos(x=Z(w)), L.real_abs_def(x=T(n, w)))
            ee: (Z(w) if w in {w for w in a if abs(Z(w)) <= real(n)} else 0) == T(n, w) = by(auto, e1, e2)
            tb: abs(T(n, w)) <= real(n) = by(auto, t1, t3)
            tz: abs(T(n, w)) <= abs(Z(w)) = by(auto, t2, t4)
            tt: (T(n, w) == Z(w)) or (T(n, w) == 0) = by(auto, o1, o2)
        rt: random_var(F, lambda w: T(n, w)) = L.rv_same(rr, ee)
    for n in nat:
        cn: has_cond_expect(M, M, P, F, lambda w: T(n, w) * X(w), lambda w: T(n, w) * Y(w)) = L.cond_expect_pull(h, rt, tb, K=real(n))
        pa_n = L.cexp_parts(sp, cn)
        ex_n = L.conjD1(L.conjD2(L.conjD2(L.conjD2(pa_n))))
        p_n, x_n = choose(ex_n)
        hx: has_expect(M, P, lambda w: T(n, w) * X(w), p_n) = L.conjD1(x_n)
        hy: has_expect(M, P, lambda w: T(n, w) * Y(w), p_n) = L.conjD2(x_n)
        ax, hax = choose(L.cexp_abs_expect(hx))
        ay, hay = choose(L.cexp_abs_expect(hy))
        hW = L.cond_expect_exists(hax, s, sub)
        W, cw = choose(hW)
        pw = L.cexp_parts(sp, cw)
        wm, wx = choose(L.conjD1(L.conjD2(L.conjD2(L.conjD2(pw)))))
        e1: wm == ax = L.expect_unique(L.conjD1(wx), hax)
        for w in a:
            wr: W(w) == W(w) = L.eq_refl
        hwy: has_expect(M, P, W, ax) = L.expect_same(L.conjD2(wx), wr, e1)
        ab = L.cond_expect_abs(cn, cw)
        N, hN = choose(ab)
        nF: N in F = L.conjD1(hN)
        nM: N in M = by(sub, nF)
        nz: P(N) == 0 = L.conjD1(L.conjD2(L.conjD2(hN)))
        no: all(implies(~(w in N), abs(T(n, w) * Y(w)) <= W(w)) for w in a) = L.conjD2(L.conjD2(L.conjD2(hN)))
        l1: ay <= ax = L.cexp_ae_le(hay, hwy, nM, nz, no)
        for w in a:
            or_: (T(n, w) == Z(w)) or (T(n, w) == 0) = tt
            cut: abs(T(n, w) * X(w)) <= abs(Z(w) * X(w)) = L.cexp_cut_abs(or_)
        l2: ax <= e0 = L.expect_mono(hax, he, cut)
        l3: ay <= e0 = linarith(l1, l2)
        both: has_expect(M, P, lambda w: abs(T(n, w) * Y(w)), ay) and (ay <= e0) = L.conjI(hay, l3)
        ex: any(has_expect(M, P, lambda w: abs(T(n, w) * Y(w)), r) and (r <= e0) for r in real) = by(both, witness=ay)
    sk: any(all(has_expect(M, P, lambda w: abs(T(n, w) * Y(w)), h(n)) and (h(n) <= e0) for n in nat) for h in coeffs) = by(L.skolem_thm, ex)
    b, hb = choose(sk)

    def G(n: nat, w: a):
        return abs(T(n, w) * Y(w))

    for n in nat:
        gn: has_expect(M, P, lambda w: G(n, w), b(n)) = L.conjD1(hb)
        bn: b(n) <= e0 = L.conjD2(hb)
        for w in a:
            or1: (T(n, w) == Z(w)) or (T(n, w) == 0) = tt
            lo: 0 <= abs(Z(w) * Y(w)) = L.real_abs_pos
            if abs(Z(w)) <= real(n):
                c: abs(Z(w)) <= real(n)
                i1: T(n, w) == Z(w) = L.if_P(c)
                nr: real(n) <= real(Suc(n)) = by(L.real_of_nat_le, linarith)
                c2: abs(Z(w)) <= real(Suc(n)) = linarith(c, nr)
                i2: T(Suc(n), w) == Z(w) = L.if_P(c2)
                i3: T(Suc(n), w) == T(n, w) = by(i1, i2)
                m1: G(n, w) <= G(Suc(n), w) = by(i3, L.real_le_refl)
            else:
                c: ~(abs(Z(w)) <= real(n))
                i1: T(n, w) == 0 = L.if_not_P(c)
                z0: 0 * Y(w) == 0 = L.real_mul_lzero
                i4: T(n, w) * Y(w) == 0 = by(i1, z0)
                a0: abs(real(0)) == 0 = L.real_abs_0
                i5: G(n, w) == 0 = by(i4, a0)
                m2: G(n, w) <= G(Suc(n), w) = linarith(i5, L.real_abs_pos(x=T(Suc(n), w) * Y(w)))
            mono: G(n, w) <= G(Suc(n), w) = by(auto, m1, m2)
        rc: (b(n) <= e0) = bn
    for n in nat:
        gn2: has_expect(M, P, lambda w: G(n, w), b(n)) = L.conjD1(hb)
        gs: has_expect(M, P, lambda w: G(Suc(n), w), b(Suc(n))) = L.conjD1(hb)
        step: b(n) <= b(Suc(n)) = L.expect_mono(gn2, gs, mono)
    li = L.seq_lim_increasing(step, rc)
    l, hl = choose(li)
    for w in a:
        K0, hK = choose(L.real_arch_simple(x=abs(Z(w))))
        for n in nat:
            if K0 <= n:
                kn: K0 <= n
                nr: real(K0) <= real(n) = by(L.real_of_nat_le, kn)
                c: abs(Z(w)) <= real(n) = linarith(hK, nr)
                i1: T(n, w) == Z(w) = L.if_P(c)
                q: T(n, w) * Y(w) == Z(w) * Y(w) = L.cexp_eq_mul(i1)
                ev: G(n, w) == abs(Z(w) * Y(w)) = L.cexp_eq_abs(q)
        lim: seq_lim(lambda n: G(n, w), abs(Z(w) * Y(w))) = L.seq_lim_eventually(ev)
    for n in nat:
        gn3: has_expect(M, P, lambda w: G(n, w), b(n)) = L.conjD1(hb)
    za: has_expect(M, P, lambda w: abs(Z(w) * Y(w)), l) = L.expect_monotone(gn3, mono, lim, L.conjD1(hl))
    rzy: random_var(F, lambda w: Z(w) * Y(w)) = L.rv_mult(s, rz, ry)
    rzyM: random_var(M, lambda w: Z(w) * Y(w)) = L.rv_mult(sg, rzM, ryM)
    for w in a:
        t1: (-(abs(Z(w) * Y(w))) <= Z(w) * Y(w)) and (Z(w) * Y(w) <= abs(Z(w) * Y(w))) = L.cond_abs_pm(L.real_le_refl(x=abs(Z(w) * Y(w))))
        lo2: -(abs(Z(w) * Y(w))) <= Z(w) * Y(w) = L.conjD1(t1)
        hi2: Z(w) * Y(w) <= abs(Z(w) * Y(w)) = L.conjD2(t1)
    zy, hzy = choose(L.expect_dominated(rzyM, za, lo2, hi2))

    for A in sets:
        for r in real:
            if (A in F) and has_expect(M, P, lambda w: Z(w) * X(w) if w in A else 0, r):
                hh: (A in F) and has_expect(M, P, lambda w: Z(w) * X(w) if w in A else 0, r)
                hA: A in F = L.conjD1(hh)
                hr: has_expect(M, P, lambda w: Z(w) * X(w) if w in A else 0, r) = L.conjD2(hh)
                am: A in M = by(sub, hA)
                def U(n: nat, w: a):
                    return T(n, w) * X(w) if w in A else real(0)

                def V(n: nat, w: a):
                    return T(n, w) * Y(w) if w in A else real(0)

                for n in nat:
                    cm: has_cond_expect(M, M, P, F, lambda w: T(n, w) * X(w), lambda w: T(n, w) * Y(w)) = cn
                    pan = L.cexp_parts(sp, cm)
                    pn, xp = choose(L.conjD1(L.conjD2(L.conjD2(L.conjD2(pan)))))
                    hxn: has_expect(M, P, lambda w: T(n, w) * X(w), pn) = L.conjD1(xp)
                    un, xn = choose(L.expect_restrict(hxn, am))
                    st = L.conjD2(L.conjD2(L.conjD2(L.conjD2(pan))))
                    hu: has_expect(M, P, lambda w: U(n, w), un) = xn
                    hv: has_expect(M, P, lambda w: V(n, w), un) = by(st, hA, hu)
                    both: has_expect(M, P, lambda w: U(n, w), un) and has_expect(M, P, lambda w: V(n, w), un) = L.conjI(hu, hv)
                    exu: any(has_expect(M, P, lambda w: U(n, w), v) and has_expect(M, P, lambda w: V(n, w), v) for v in real) = by(both, witness=un)
                sks: any(all(has_expect(M, P, lambda w: U(n, w), f(n)) and has_expect(M, P, lambda w: V(n, w), f(n)) for n in nat) for f in coeffs) = by(L.skolem_thm, exu)
                sv, hsv = choose(sks)
                for n in nat:
                    su: has_expect(M, P, lambda w: U(n, w), sv(n)) = L.conjD1(hsv)
                    sw: has_expect(M, P, lambda w: V(n, w), sv(n)) = L.conjD2(hsv)
                for w in a:
                    K0, hK = choose(L.real_arch_simple(x=abs(Z(w))))
                    for n in nat:
                        cut: (T(n, w) == Z(w)) or (T(n, w) == 0) = tt
                        cx: abs(T(n, w) * X(w)) <= abs(Z(w) * X(w)) = L.cexp_cut_abs(cut)
                        cy: abs(T(n, w) * Y(w)) <= abs(Z(w) * Y(w)) = L.cexp_cut_abs(cut)
                        a0: abs(real(0)) == 0 = L.real_abs_0
                        if w in A:
                            ia: w in A
                            u1: U(n, w) == T(n, w) * X(w) = L.if_P(ia)
                            v1: V(n, w) == T(n, w) * Y(w) = L.if_P(ia)
                            du1: abs(U(n, w)) <= abs(Z(w) * X(w)) = by(u1, cx)
                            dv1: abs(V(n, w)) <= abs(Z(w) * Y(w)) = by(v1, cy)
                        else:
                            ia: ~(w in A)
                            u2: U(n, w) == 0 = L.if_not_P(ia)
                            v2: V(n, w) == 0 = L.if_not_P(ia)
                            u3: abs(U(n, w)) == 0 = by(u2, a0)
                            v3: abs(V(n, w)) == 0 = by(v2, a0)
                            du2: abs(U(n, w)) <= abs(Z(w) * X(w)) = linarith(u3, L.real_abs_pos(x=Z(w) * X(w)))
                            dv2: abs(V(n, w)) <= abs(Z(w) * Y(w)) = linarith(v3, L.real_abs_pos(x=Z(w) * Y(w)))
                        du: abs(U(n, w)) <= abs(Z(w) * X(w)) = by(auto, du1, du2)
                        dv: abs(V(n, w)) <= abs(Z(w) * Y(w)) = by(auto, dv1, dv2)
                    for n in nat:
                        if K0 <= n:
                            kn: K0 <= n
                            nr: real(K0) <= real(n) = by(L.real_of_nat_le, kn)
                            c: abs(Z(w)) <= real(n) = linarith(hK, nr)
                            i1: T(n, w) == Z(w) = L.if_P(c)
                            if w in A:
                                ja: w in A
                                x1: U(n, w) == T(n, w) * X(w) = L.if_P(ja)
                                y1: V(n, w) == T(n, w) * Y(w) = L.if_P(ja)
                                x2: (Z(w) * X(w) if w in A else 0) == Z(w) * X(w) = L.if_P(ja)
                                y2: (Z(w) * Y(w) if w in A else 0) == Z(w) * Y(w) = L.if_P(ja)
                                x3: T(n, w) * X(w) == Z(w) * X(w) = L.cexp_eq_mul(i1)
                                y3: T(n, w) * Y(w) == Z(w) * Y(w) = L.cexp_eq_mul(i1)
                                eu1: U(n, w) == (Z(w) * X(w) if w in A else 0) = linarith(x1, x2, x3)
                                ev1: V(n, w) == (Z(w) * Y(w) if w in A else 0) = linarith(y1, y2, y3)
                            else:
                                ja: ~(w in A)
                                x4: U(n, w) == 0 = L.if_not_P(ja)
                                y4: V(n, w) == 0 = L.if_not_P(ja)
                                x5: (Z(w) * X(w) if w in A else 0) == 0 = L.if_not_P(ja)
                                y5: (Z(w) * Y(w) if w in A else 0) == 0 = L.if_not_P(ja)
                                eu2: U(n, w) == (Z(w) * X(w) if w in A else 0) = linarith(x4, x5)
                                ev2: V(n, w) == (Z(w) * Y(w) if w in A else 0) = linarith(y4, y5)
                            eu: U(n, w) == (Z(w) * X(w) if w in A else 0) = by(auto, eu1, eu2)
                            ev: V(n, w) == (Z(w) * Y(w) if w in A else 0) = by(auto, ev1, ev2)
                    lu: seq_lim(lambda n: U(n, w), Z(w) * X(w) if w in A else 0) = L.seq_lim_eventually(eu)
                    lv: seq_lim(lambda n: V(n, w), Z(w) * Y(w) if w in A else 0) = L.seq_lim_eventually(ev)
                l1: seq_lim(sv, r) = L.cexp_dom_lim(su, he, du, lu, hr)
                r2, hr2 = choose(L.expect_restrict(hzy, am))
                l2: seq_lim(sv, r2) = L.cexp_dom_lim(sw, za, dv, lv, hr2)
                e2: r2 == r = L.seq_lim_unique(l2, l1)
                for w in a:
                    zr: (Z(w) * Y(w) if w in A else 0) == (Z(w) * Y(w) if w in A else 0) = L.eq_refl
                zxr: has_expect(M, P, lambda w: Z(w) * Y(w) if w in A else 0, r) = L.expect_same(hr2, zr, e2)
            al: implies(A in F, implies(has_expect(M, P, lambda w: Z(w) * X(w) if w in A else 0, r), has_expect(M, P, lambda w: Z(w) * Y(w) if w in A else 0, r))) = auto
    return L.cond_expect_of_expect(zx, hzy, s, sub, rzy, al)

@theorem(theory='cond_expectation')
def cexp_union(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], Q: Fn[nat, Fn[a, bool]]):
    "Countably many statements that hold outside a null set of F hold together outside one."
    sp, s, sub, h = given(prob_space(M, P), sigma_algebra(F), all(implies(A in F, A in M) for A in sets),
        all(any((N in F) and (P(N) == 0) and all(implies(~(w in N), Q(n, w)) for w in a) for N in sets) for n in nat))
    show(any((N in F) and (P(N) == 0) and all(implies(~(w in N), all(Q(n, w) for n in nat)) for w in a) for N in sets))
    sk: any(all((S(n) in F) and (P(S(n)) == 0) and all(implies(~(w in S(n)), Q(n, w)) for w in a) for n in nat) for S in setseqs) = by(L.skolem_thm, h)
    S, hS = choose(sk)
    C = {w for w in a if any(w in S(n) for n in nat)}
    for n in nat:
        hn: (S(n) in F) and (P(S(n)) == 0) and all(implies(~(w in S(n)), Q(n, w)) for w in a) = hS
        f: S(n) in F = L.conjD1(hn)
        m: S(n) in M = by(sub, f)
        z: P(S(n)) == 0 = L.conjD1(L.conjD2(hn))
        q: all(implies(~(w in S(n)), Q(n, w)) for w in a) = L.conjD2(L.conjD2(hn))
    for w in a:
        mc: (w in C) == any(w in S(n) for n in nat) = L.member_collect
    cz: P(C) == 0 = L.prob_null_union(sp, m, z, mc)
    for n in nat:
        ev: {w for w in a if w in S(n)} in F = L.event_member(f)
    cF: C in F = L.event_ex(s, ev)
    for w in a:
        if ~(w in C):
            nc: ~(w in C)
            for n in nat:
                if w in S(n):
                    i: w in S(n)
                    ex: any(w in S(k) for k in nat) = by(i, witness=n)
                    bad: w in C = by(auto, mc, ex)
                ni: ~(w in S(n)) = by(auto, nc, bad)
                qq: Q(n, w) = by(q, ni)
        al: implies(~(w in C), all(Q(n, w) for n in nat)) = auto
    all3: (C in F) and (P(C) == 0) and all(implies(~(w in C), all(Q(n, w) for n in nat)) for w in a) = by(auto, cF, cz, al)
    return by(all3, witness=C)

@theorem(theory='cond_expectation')
def cexp_both(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], Q: Fn[a, bool], R: Fn[a, bool]):
    "Two statements that hold outside null sets of F hold together outside one."
    sp, s, sub, h, k = given(prob_space(M, P), sigma_algebra(F), all(implies(A in F, A in M) for A in sets),
        any((N in F) and (P(N) == 0) and all(implies(~(w in N), Q(w)) for w in a) for N in sets),
        any((N in F) and (P(N) == 0) and all(implies(~(w in N), R(w)) for w in a) for N in sets))
    show(any((N in F) and (P(N) == 0) and all(implies(~(w in N), Q(w) and R(w)) for w in a) for N in sets))

    def T(n: nat, w: a):
        return Q(w) if n == 0 else R(w)

    A, hA = choose(h)
    B, hB = choose(k)
    qa: all(implies(~(w in A), Q(w)) for w in a) = L.conjD2(L.conjD2(hA))
    rb: all(implies(~(w in B), R(w)) for w in a) = L.conjD2(L.conjD2(hB))
    for n in nat:
        if n == 0:
            z: n == 0
            for w in a:
                if ~(w in A):
                    oa: ~(w in A)
                    q1: Q(w) = by(qa, oa)
                    e: T(n, w) == Q(w) = L.if_P(z)
                    t1: T(n, w) = by(e, q1)
                c1: implies(~(w in A), T(n, w)) = auto
            z1: (A in F) and (P(A) == 0) and all(implies(~(w in A), T(n, w)) for w in a) = by(auto, L.conjD1(hA), L.conjD1(L.conjD2(hA)), c1)
            ex: any((N in F) and (P(N) == 0) and all(implies(~(w in N), T(n, w)) for w in a) for N in sets) = by(z1, witness=A)
        else:
            z: ~(n == 0)
            for w in a:
                if ~(w in B):
                    ob: ~(w in B)
                    r1: R(w) = by(rb, ob)
                    e2: T(n, w) == R(w) = L.if_not_P(z)
                    t2: T(n, w) = by(e2, r1)
                c2: implies(~(w in B), T(n, w)) = auto
            z2: (B in F) and (P(B) == 0) and all(implies(~(w in B), T(n, w)) for w in a) = by(auto, L.conjD1(hB), L.conjD1(L.conjD2(hB)), c2)
            ex2: any((N in F) and (P(N) == 0) and all(implies(~(w in N), T(n, w)) for w in a) for N in sets) = by(z2, witness=B)
        each: any((N in F) and (P(N) == 0) and all(implies(~(w in N), T(n, w)) for w in a) for N in sets) = by(auto, ex, ex2)
    u = L.cexp_union(sp, s, sub, each)
    N, hN = choose(u)
    nF: N in F = L.conjD1(hN)
    nz: P(N) == 0 = L.conjD1(L.conjD2(hN))
    al: all(implies(~(w in N), all(T(n, w) for n in nat)) for w in a) = L.conjD2(L.conjD2(hN))
    for w in a:
        if ~(w in N):
            off: ~(w in N)
            ts: all(T(n, w) for n in nat) = by(al, off)
            t0: T(0, w) = by(ts)
            t1: T(1, w) = by(ts)
            e0: T(0, w) == Q(w) = L.if_P1
            n1: ~(nat(1) == 0) = linarith
            e1: T(1, w) == R(w) = L.if_not_P(n1)
            q: Q(w) = by(e0, t0)
            r: R(w) = by(e1, t1)
            qr: Q(w) and R(w) = L.conjI(q, r)
        fin: implies(~(w in N), Q(w) and R(w)) = auto
    all3: (N in F) and (P(N) == 0) and all(implies(~(w in N), Q(w) and R(w)) for w in a) = by(auto, nF, nz, fin)
    return by(all3, witness=N)

@theorem(theory='cond_expectation')
def cexp_sup(u: "nat ⇒ real", n: nat, B: real):
    "The least upper bound of the tail of a bounded sequence."
    h = given(all(u(k) <= B for k in nat))
    show(all(implies(n <= k, u(k) <= sup({x for x in real if any((n <= k) and (x == u(k)) for k in nat)})) for k in nat)
        and all(implies(all(implies(n <= k, u(k) <= c) for k in nat), sup({x for x in real if any((n <= k) and (x == u(k)) for k in nat)}) <= c) for c in real))
    S = {x for x in real if any((n <= k) and (x == u(k)) for k in nat)}
    for x in real:
        mx: (x in S) == any((n <= k) and (x == u(k)) for k in nat) = L.member_collect
        if x in S:
            hx: x in S
            ex: any((n <= k) and (x == u(k)) for k in nat) = by(auto, mx, hx)
            k, hk = choose(ex)
            uk: u(k) <= B = h
            le: x <= B = linarith(uk, L.conjD2(hk))
        bd: implies(x in S, x <= B) = auto
    n0: n <= n = linarith
    r0: u(n) == u(n) = L.eq_refl
    w0: (n <= n) and (u(n) == u(n)) = L.conjI(n0, r0)
    ex0: any((n <= k) and (u(n) == u(k)) for k in nat) = by(w0, witness=n)
    m0: (u(n) in S) == any((n <= k) and (u(n) == u(k)) for k in nat) = L.member_collect
    in0: u(n) in S = by(auto, m0, ex0)
    if S == Set[real]():
        e: S == Set[real]()
        bad: u(n) in Set[real]() = by(e, in0)
        ff: False = by(auto, bad, L.member_empty(x=u(n)))
    ne: ~(S == Set[real]()) = auto
    for k in nat:
        if n <= k:
            nk: n <= k
            rk: u(k) == u(k) = L.eq_refl
            wk: (n <= k) and (u(k) == u(k)) = L.conjI(nk, rk)
            exk: any((n <= j) and (u(k) == u(j)) for j in nat) = by(wk, witness=k)
            mk: (u(k) in S) == any((n <= j) and (u(k) == u(j)) for j in nat) = L.member_collect
            ink: u(k) in S = by(auto, mk, exk)
            up: u(k) <= sup(S) = L.real_le_sup(ink, L.real_le_refl(x=u(k)), bd)
        ub: implies(n <= k, u(k) <= sup(S)) = auto
    for c in real:
        if all(implies(n <= k, u(k) <= c) for k in nat):
            hc: all(implies(n <= k, u(k) <= c) for k in nat)
            for x in real:
                mx2: (x in S) == any((n <= k) and (x == u(k)) for k in nat) = L.member_collect
                if x in S:
                    hx2: x in S
                    ex2: any((n <= k) and (x == u(k)) for k in nat) = by(auto, mx2, hx2)
                    j, hj = choose(ex2)
                    nj: n <= j = L.conjD1(hj)
                    uj: u(j) <= c = by(hc, nj)
                    le2: x <= c = linarith(uj, L.conjD2(hj))
                bd2: implies(x in S, x <= c) = auto
            lo: sup(S) <= c = L.real_sup_le(ne, bd2)
        least: implies(all(implies(n <= k, u(k) <= c) for k in nat), sup(S) <= c) = auto
    return L.conjI(ub, least)

@theorem(theory='cond_expectation')
def cexp_inc_add(u: "nat ⇒ real", n: nat, d: nat):
    h = given(all(u(k) <= u(Suc(k)) for k in nat))
    show(u(n) <= u(n + d))
    match d:
        case 0:
            z: n + 0 == n = linarith
            r: u(n) <= u(n) = L.real_le_refl
            b: u(n) <= u(n + 0) = by(z, r)
        case Suc(j):
            st: all(u(k) <= u(k + 1) for k in nat) = h
            s: u(n + j) <= u((n + j) + 1) = st
            ih = cexp_inc_add(u, n, j)
            e: n + Suc(j) == (n + j) + 1 = linarith
            t: u(n) <= u((n + j) + 1) = linarith(ih, s)
            i: u(n) <= u(n + Suc(j)) = by(e, t)

@theorem(theory='cond_expectation')
def cexp_inc_le(u: "nat ⇒ real", n: nat, l: real):
    "An increasing sequence stays below its limit."
    h, lim = given(all(u(k) <= u(Suc(k)) for k in nat), seq_lim(u, l))
    show(u(n) <= l)
    if ~(u(n) <= l):
        c: ~(u(n) <= l)
        d0: 0 < u(n) - l = linarith(c)
        N, hN = choose(L.seq_lim_near(lim, d0))
        M0 = n + N
        nM: n <= M0 = linarith(L.real_pos(n=N))
        NM: N <= M0 = linarith
        near: abs(u(M0) - l) < u(n) - l = by(hN, NM)
        le0: u(n) <= u(n + N) = L.cexp_inc_add(h)
        le: u(n) <= u(M0) = le0
        ab: -(abs(u(M0) - l)) <= u(M0) - l and u(M0) - l <= abs(u(M0) - l) = by(L.real_abs_bounds, L.real_le_refl(x=abs(u(M0) - l)))
        a1: u(M0) - l <= abs(u(M0) - l) = L.conjD2(ab)
        bad: False = linarith(near, le, a1)
    return auto

@theorem(theory='cond_expectation')
def cexp_small(e: real):
    h = given(0 < e)
    show(any(1 / (real(k) + 1) < e for k in nat))
    ys: all(any(y < real(n) * e for n in nat) for y in real) = by(L.real_arch, h)
    ex: any(real(1) < real(n) * e for n in nat) = ys
    k, hk = choose(ex)
    d: 0 < real(k) + 1 = linarith(L.real_pos(n=k))
    l: 1 < e * (real(k) + 1) = linarith(hk, h)
    r: 1 / (real(k) + 1) < e = by(L.real_lt_ldiv_eq, d, l)
    return by(r, witness=k)

@theorem(theory='cond_expectation')
def cexp_inc_step_neg(u: "nat ⇒ real", n: nat, m: nat):
    h, nm = given(all(-1 * u(k) <= -1 * u(Suc(k)) for k in nat), n <= m)
    show(-1 * u(n) <= -1 * u(m))
    d = m - n
    e: n + (m - n) == m = linarith(nm)
    le: -1 * u(n) <= -1 * u(n + (m - n)) = L.cexp_inc_add(h, u=lambda k: -1 * u(k), n=n, d=m - n)
    return by(e, le)

@theorem(theory='cond_expectation')
def cexp_dec_step(u: "nat ⇒ real", n: nat, m: nat):
    h, nm = given(all(u(Suc(k)) <= u(k) for k in nat), n <= m)
    show(u(m) <= u(n))
    for k in nat:
        st: u(Suc(k)) <= u(k) = h
        g: -1 * u(k) <= -1 * u(Suc(k)) = linarith(st)
    r: -1 * u(n) <= -1 * u(m) = L.cexp_inc_step_neg(g, nm)
    return linarith(r)

@theorem(theory='cond_expectation')
def cexp_down_zero(u: "nat ⇒ real"):
    "A nonnegative decreasing sequence that gets below every 1/(k+1) goes to zero."
    dec, pos, low = given(all(u(Suc(n)) <= u(n) for n in nat), all(0 <= u(n) for n in nat), all(~all(1 / (real(k) + 1) < u(n) for n in nat) for k in nat))
    show(seq_lim(u, 0))
    for e in real:
        if 0 < e:
            ep: 0 < e
            k, hk = choose(L.cexp_small(ep))
            nl: ~all(1 / (real(k) + 1) < u(n) for n in nat) = low
            if ~any(~(1 / (real(k) + 1) < u(n)) for n in nat):
                no: ~any(~(1 / (real(k) + 1) < u(n)) for n in nat)
                for n in nat:
                    if ~(1 / (real(k) + 1) < u(n)):
                        g: ~(1 / (real(k) + 1) < u(n))
                        ee: any(~(1 / (real(k) + 1) < u(m)) for m in nat) = by(g, witness=n)
                        bad: False = by(auto, no, ee)
                    yes: 1 / (real(k) + 1) < u(n) = auto
                ff: False = by(auto, nl, yes)
            ex: any(~(1 / (real(k) + 1) < u(n)) for n in nat) = auto
            N, hN = choose(ex)
            for n in nat:
                if N <= n:
                    nn: N <= n
                    mono: u(n) <= u(N) = L.cexp_dec_step(dec, nn)
                    ge: 0 <= u(n) = pos
                    lt: u(n) < e = linarith(mono, hN, hk)
                    ab: abs(u(n)) == u(n) = L.real_abs_pos_eq(ge)
                    r: abs(u(n) - 0) < e = linarith(ab, lt)
                imp: implies(N <= n, abs(u(n) - 0) < e) = auto
            exn: any(all(implies(M0 <= n, abs(u(n) - 0) < e) for n in nat) for M0 in nat) = by(imp, witness=N)
        out: implies(0 < e, any(all(implies(M0 <= n, abs(u(n) - 0) < e) for n in nat) for M0 in nat)) = auto
    return by(L.seq_lim_def, out)

@theorem(theory='cond_expectation')
def cexp_inv(k: nat):
    show((0 < 1 / (real(k) + 1)) and (1 / (real(k) + 1) <= 1))
    d: 0 < real(k) + 1 = linarith(L.real_pos(n=k))
    z: real(0) < 1 = linarith
    a1: 0 < 1 / (real(k) + 1) = L.real_lt_div(z, d)
    le: real(1) <= real(k) + 1 = linarith(L.real_pos(n=k))
    le2: real(1) <= 1 * (real(k) + 1) = linarith(le)
    a2: 1 / (real(k) + 1) <= 1 = by(L.real_le_ldiv_eq, d, le2)
    return L.conjI(a1, a2)

@theorem(theory='cond_expectation')
def cexp_zero_factor(c: real, x: real):
    h, k, l = given(0 < c, 0 <= x, c * x <= 0)
    show(x == 0)
    if ~(x == 0):
        n: ~(x == 0)
        p: 0 < x = linarith(k, n)
        q: 0 < c * x = L.real_lt_mul(h, p)
        bad: False = linarith(q, l)
    return auto

@theorem(theory='cond_expectation')
def cexp_off_set(F: Set[Set[a]], P: Fn[Set[a], real], Q: Fn[a, bool]):
    "A null set gives the statement that fails off it."
    hA, z = given({w for w in a if Q(w)} in F, P({w for w in a if Q(w)}) == 0)
    show(any((C in F) and (P(C) == 0) and all(implies(~(w in C), ~Q(w)) for w in a) for C in sets))
    A = {w for w in a if Q(w)}
    for w in a:
        mm: (w in A) == Q(w) = L.member_collect
        q: implies(~(w in A), ~Q(w)) = by(auto, mm)
    all3: (A in F) and (P(A) == 0) and all(implies(~(w in A), ~Q(w)) for w in a) = by(auto, hA, z, q)
    return by(all3, witness=A)

@theorem(theory='cond_expectation')
def cexp_not_le(x: real, y: real):
    show(~(x <= y) == (y < x))
    if y < x:
        c: y < x
        n1: ~(x <= y) = linarith(c)
        r1: ~(x <= y) == (y < x) = by(auto, c, n1)
    else:
        c: ~(y < x)
        d: x <= y = linarith(c)
        r2: ~(x <= y) == (y < x) = by(auto, c, d)
    return by(auto, r1, r2)

@theorem(theory='cond_expectation')
def cexp_off_set_mem(F: Set[Set[a]], P: Fn[Set[a], real], A: Set[a]):
    hA, z = given(A in F, P(A) == 0)
    show(any((C in F) and (P(C) == 0) and all(implies(~(w in C), ~(w in A)) for w in a) for C in sets))
    for w in a:
        q: implies(~(w in A), ~(w in A)) = auto
    all3: (A in F) and (P(A) == 0) and all(implies(~(w in A), ~(w in A)) for w in a) = by(auto, hA, z, q)
    return by(all3, witness=A)

@theorem(theory='cond_expectation')
def cexp_sup_rv(M: Set[Set[a]], X: Fn[nat, Fn[a, real]], n: nat, B: Fn[a, real]):
    "The least upper bound of the tail of bounded variables is a variable."
    s, rv, bd = given(sigma_algebra(M), all(random_var(M, lambda w: X(k, w)) for k in nat), all(X(k, w) <= B(w) for k in nat for w in a))
    show(random_var(M, lambda w: sup({x for x in real if any((n <= k) and (x == X(k, w)) for k in nat)})))
    for c in real:
        for k in nat:
            r: random_var(M, lambda w: X(k, w)) = rv
            d1: all({w for w in a if X(k, w) <= t} in M for t in real) = by(L.random_var_def, r)
            e: {w for w in a if X(k, w) <= c} in M = d1
            if n <= k:
                nk: n <= k
                for w in a:
                    q: (X(k, w) <= c) == implies(n <= k, X(k, w) <= c) = by(auto, nk)
                e1: {w for w in a if implies(n <= k, X(k, w) <= c)} in M = L.event_same(e, q)
            else:
                nk: ~(n <= k)
                all_: {w for w in a if True} in M = L.event_const(s)
                for w in a:
                    q2: True == implies(n <= k, X(k, w) <= c) = by(auto, nk)
                e2: {w for w in a if implies(n <= k, X(k, w) <= c)} in M = L.event_same(all_, q2)
            each: {w for w in a if implies(n <= k, X(k, w) <= c)} in M = by(auto, e1, e2)
        ev: {w for w in a if all(implies(n <= k, X(k, w) <= c) for k in nat)} in M = L.event_all(s, each)
        for w in a:
            for k in nat:
                bk: X(k, w) <= B(w) = bd
            sp = L.cexp_sup(bk, n=n)
            up = L.conjD1(sp)
            least = L.conjD2(sp)
            if all(implies(n <= k, X(k, w) <= c) for k in nat):
                hc: all(implies(n <= k, X(k, w) <= c) for k in nat)
                lo: sup({x for x in real if any((n <= k) and (x == X(k, w)) for k in nat)}) <= c = by(least, hc)
            d1: implies(all(implies(n <= k, X(k, w) <= c) for k in nat), sup({x for x in real if any((n <= k) and (x == X(k, w)) for k in nat)}) <= c) = auto
            if sup({x for x in real if any((n <= k) and (x == X(k, w)) for k in nat)}) <= c:
                hs: sup({x for x in real if any((n <= k) and (x == X(k, w)) for k in nat)}) <= c
                for k in nat:
                    if n <= k:
                        nk2: n <= k
                        u1: X(k, w) <= sup({x for x in real if any((n <= k) and (x == X(k, w)) for k in nat)}) = by(up, nk2)
                        u2: X(k, w) <= c = linarith(u1, hs)
                    al: implies(n <= k, X(k, w) <= c) = auto
            d2: implies(sup({x for x in real if any((n <= k) and (x == X(k, w)) for k in nat)}) <= c, all(implies(n <= k, X(k, w) <= c) for k in nat)) = auto
            iff: all(implies(n <= k, X(k, w) <= c) for k in nat) == (sup({x for x in real if any((n <= k) and (x == X(k, w)) for k in nat)}) <= c) = by(auto, d1, d2)
        fin: {w for w in a if sup({x for x in real if any((n <= k) and (x == X(k, w)) for k in nat)}) <= c} in M = L.event_same(ev, iff)
    return by(L.random_var_def, fin)

@theorem(theory='cond_expectation')
def cexp_ae_down(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], W: Fn[nat, Fn[a, real]], e: Fn[nat, real], N: Set[a]):
    "Variables that go down off a null set, with expectations going to zero, go to zero off a null set."
    sp, s, sub, rv, ex, lim, nF, nz, nn, dec = given(prob_space(M, P), sigma_algebra(F), all(implies(A in F, A in M) for A in sets),
        all(random_var(F, W(n)) for n in nat), all(has_expect(M, P, lambda w: W(n, w), e(n)) for n in nat),
        seq_lim(e, 0), N in F, P(N) == 0,
        all(implies(~(w in N), 0 <= W(n, w)) for n in nat for w in a),
        all(implies(~(w in N), W(Suc(n), w) <= W(n, w)) for n in nat for w in a))
    show(any((C in F) and (P(C) == 0) and all(implies(~(w in C), seq_lim(lambda n: W(n, w), 0)) for w in a) for C in sets))
    sg = L.prob_space_sigma(sp)
    nM: N in M = by(sub, nF)
    for k in nat:
        d = L.cexp_inv(k)
        dpos: 0 < 1 / (real(k) + 1) = L.conjD1(d)
        A = {w for w in a if all(1 / (real(k) + 1) < W(n, w) for n in nat)}
        for n in nat:
            r: random_var(F, W(n)) = rv
            d1: all({w for w in a if W(n, w) <= t} in F for t in real) = by(L.random_var_def, r)
            le0: {w for w in a if W(n, w) <= 1 / (real(k) + 1)} in F = d1
            nt: {w for w in a if ~(W(n, w) <= 1 / (real(k) + 1))} in F = L.event_not(s, le0)
            for w in a:
                q: ~(W(n, w) <= 1 / (real(k) + 1)) == (1 / (real(k) + 1) < W(n, w)) = L.cexp_not_le
            ev: {w for w in a if 1 / (real(k) + 1) < W(n, w)} in F = L.event_same(nt, q)
        aF: A in F = L.event_all(s, ev)
        aM: A in M = by(sub, aF)
        for n in nat:
            ia: has_expect(M, P, lambda w: real(1) if w in A else 0, P(A)) = L.expect_indicator(sp, aM)
            sc: has_expect(M, P, lambda w: (1 / (real(k) + 1)) * (real(1) if w in A else 0), (1 / (real(k) + 1)) * P(A)) = L.expect_scale(ia, c=1 / (real(k) + 1))
            en: has_expect(M, P, lambda w: W(n, w), e(n)) = ex
            for w in a:
                if ~(w in N):
                    off: ~(w in N)
                    pos: 0 <= W(n, w) = by(nn, off)
                    mm: (w in A) == all(1 / (real(k) + 1) < W(n, w) for n in nat) = L.member_collect
                    if w in A:
                        ina: w in A
                        al: all(1 / (real(k) + 1) < W(n, w) for n in nat) = by(auto, mm, ina)
                        gt: 1 / (real(k) + 1) < W(n, w) = al
                        i1: (real(1) if w in A else 0) == 1 = L.if_P(ina)
                        m1: (1 / (real(k) + 1)) * 1 == 1 / (real(k) + 1) = L.real_mul_rid
                        q1: (1 / (real(k) + 1)) * (real(1) if w in A else 0) == 1 / (real(k) + 1) = by(i1, m1)
                        le1: (1 / (real(k) + 1)) * (real(1) if w in A else 0) <= W(n, w) = linarith(q1, gt)
                    else:
                        ina: ~(w in A)
                        i0: (real(1) if w in A else 0) == 0 = L.if_not_P(ina)
                        m0: (1 / (real(k) + 1)) * 0 == 0 = L.real_mul_rzero
                        q0: (1 / (real(k) + 1)) * (real(1) if w in A else 0) == 0 = by(i0, m0)
                        le2: (1 / (real(k) + 1)) * (real(1) if w in A else 0) <= W(n, w) = linarith(q0, pos)
                    le: (1 / (real(k) + 1)) * (real(1) if w in A else 0) <= W(n, w) = by(auto, le1, le2)
                both: implies(~(w in N), (1 / (real(k) + 1)) * (real(1) if w in A else 0) <= W(n, w)) = auto
            bnd: (1 / (real(k) + 1)) * P(A) <= e(n) = L.cexp_ae_le(sc, en, nM, nz, both)
        c1: seq_lim(lambda n: (1 / (real(k) + 1)) * P(A), (1 / (real(k) + 1)) * P(A)) = L.seq_lim_const
        up: (1 / (real(k) + 1)) * P(A) <= 0 = L.seq_lim_le(c1, lim, bnd)
        p0: 0 <= P(A) = L.prob_nonneg(sp, aM)
        zA: P(A) == 0 = L.cexp_zero_factor(dpos, p0, up)
        ex1: any((C in F) and (P(C) == 0) and all(implies(~(w in C), ~all(1 / (real(k) + 1) < W(n, w) for n in nat)) for w in a) for C in sets) = L.cexp_off_set(aF, zA)
    nul: any((C in F) and (P(C) == 0) and all(implies(~(w in C), all(~all(1 / (real(k) + 1) < W(n, w) for n in nat) for k in nat)) for w in a) for C in sets) = L.cexp_union(sp, s, sub, ex1)
    exN: any((C in F) and (P(C) == 0) and all(implies(~(w in C), ~(w in N)) for w in a) for C in sets) = L.cexp_off_set_mem(nF, nz)
    bb: any((C in F) and (P(C) == 0) and all(implies(~(w in C), all(~all(1 / (real(k) + 1) < W(n, w) for n in nat) for k in nat) and ~(w in N)) for w in a) for C in sets) = L.cexp_both(sp, s, sub, nul, exN)
    C, hC = choose(bb)
    cf: C in F = L.conjD1(hC)
    cz: P(C) == 0 = L.conjD1(L.conjD2(hC))
    off_: all(implies(~(w in C), all(~all(1 / (real(k) + 1) < W(n, w) for n in nat) for k in nat) and ~(w in N)) for w in a) = L.conjD2(L.conjD2(hC))
    for w in a:
        if ~(w in C):
            oc: ~(w in C)
            h2: all(~all(1 / (real(k) + 1) < W(n, w) for n in nat) for k in nat) and ~(w in N) = by(off_, oc)
            nw: ~(w in N) = L.conjD2(h2)
            low: all(~all(1 / (real(k) + 1) < W(n, w) for n in nat) for k in nat) = L.conjD1(h2)
            for n in nat:
                pos: 0 <= W(n, w) = by(nn, nw)
                st: W(Suc(n), w) <= W(n, w) = by(dec, nw)
            lm: seq_lim(lambda n: W(n, w), 0) = L.cexp_down_zero(st, pos, low)
        fin: implies(~(w in C), seq_lim(lambda n: W(n, w), 0)) = auto
    all3: (C in F) and (P(C) == 0) and all(implies(~(w in C), seq_lim(lambda n: W(n, w), 0)) for w in a) = by(auto, cf, cz, fin)
    return by(all3, witness=C)

@theorem(theory='cond_expectation')
def cexp_squeeze(u: "nat ⇒ real", v: "nat ⇒ real", l: real):
    h, k = given(all(abs(u(n) - l) <= v(n) for n in nat), seq_lim(v, 0))
    show(seq_lim(u, l))
    for e in real:
        if 0 < e:
            ep: 0 < e
            N, hN = choose(L.seq_lim_near(k, ep))
            for n in nat:
                if N <= n:
                    nn: N <= n
                    near: abs(v(n) - 0) < e = by(hN, nn)
                    ab: -(abs(v(n) - 0)) <= v(n) - 0 and v(n) - 0 <= abs(v(n) - 0) = by(L.real_abs_bounds, L.real_le_refl(x=abs(v(n) - 0)))
                    up: v(n) - 0 <= abs(v(n) - 0) = L.conjD2(ab)
                    le: abs(u(n) - l) <= v(n) = h
                    r: abs(u(n) - l) < e = linarith(le, up, near)
                imp: implies(N <= n, abs(u(n) - l) < e) = auto
            exn: any(all(implies(M0 <= n, abs(u(n) - l) < e) for n in nat) for M0 in nat) = by(imp, witness=N)
        out: implies(0 < e, any(all(implies(M0 <= n, abs(u(n) - l) < e) for n in nat) for M0 in nat)) = auto
    return by(L.seq_lim_def, out)

@theorem(theory='cond_expectation')
def cexp_sup_zero(u: "nat ⇒ real", B: real):
    "The least upper bounds of the tails of a bounded nonnegative sequence that goes to zero go to zero."
    bd, pos, lim = given(all(u(k) <= B for k in nat), all(0 <= u(k) for k in nat), seq_lim(u, 0))
    show(seq_lim(lambda n: sup({x for x in real if any((n <= k) and (x == u(k)) for k in nat)}), 0))
    for e in real:
        if 0 < e:
            ep: 0 < e
            e2: 0 < e / 2 = linarith(ep)
            N, hN = choose(L.seq_lim_near(lim, e2))
            for n in nat:
                if N <= n:
                    nn: N <= n
                    sp = L.cexp_sup(bd, n=n)
                    up = L.conjD1(sp)
                    least = L.conjD2(sp)
                    for k in nat:
                        if n <= k:
                            nk: n <= k
                            Nk: N <= k = linarith(nn, nk)
                            near: abs(u(k) - 0) < e / 2 = by(hN, Nk)
                            ab: -(abs(u(k) - 0)) <= u(k) - 0 and u(k) - 0 <= abs(u(k) - 0) = by(L.real_abs_bounds, L.real_le_refl(x=abs(u(k) - 0)))
                            hi: u(k) - 0 <= abs(u(k) - 0) = L.conjD2(ab)
                            r: u(k) <= e / 2 = linarith(hi, near)
                        imp: implies(n <= k, u(k) <= e / 2) = auto
                    top: sup({x for x in real if any((n <= k) and (x == u(k)) for k in nat)}) <= e / 2 = by(least, imp)
                    nn2: n <= n = linarith
                    low: u(n) <= sup({x for x in real if any((n <= k) and (x == u(k)) for k in nat)}) = by(up, nn2)
                    p0: 0 <= u(n) = pos
                    nonneg: 0 <= sup({x for x in real if any((n <= k) and (x == u(k)) for k in nat)}) = linarith(p0, low)
                    nonneg2: 0 <= sup({x for x in real if any((n <= k) and (x == u(k)) for k in nat)}) - 0 = linarith(nonneg)
                    ab2: abs(sup({x for x in real if any((n <= k) and (x == u(k)) for k in nat)}) - 0) == sup({x for x in real if any((n <= k) and (x == u(k)) for k in nat)}) - 0 = L.real_abs_pos_eq(nonneg2)
                    fin: abs(sup({x for x in real if any((n <= k) and (x == u(k)) for k in nat)}) - 0) < e = linarith(ab2, top, ep)
                imp2: implies(N <= n, abs(sup({x for x in real if any((n <= k) and (x == u(k)) for k in nat)}) - 0) < e) = auto
            exn: any(all(implies(M0 <= n, abs(sup({x for x in real if any((n <= k) and (x == u(k)) for k in nat)}) - 0) < e) for n in nat) for M0 in nat) = by(imp2, witness=N)
        out: implies(0 < e, any(all(implies(M0 <= n, abs(sup({x for x in real if any((n <= k) and (x == u(k)) for k in nat)}) - 0) < e) for n in nat) for M0 in nat)) = auto
    return by(L.seq_lim_def, out)

@theorem(theory='cond_expectation')
def cexp_diff_bounds(x: real, z: real, y: real):
    h, k = given(abs(x) <= z, abs(y) <= z)
    show((0 <= abs(x - y)) and (abs(x - y) <= 2 * z))
    a1: -z <= x and x <= z = by(L.real_abs_bounds, h)
    a2: -z <= y and y <= z = by(L.real_abs_bounds, k)
    l1: -(2 * z) <= x - y = linarith(L.conjD1(a1), L.conjD2(a2))
    l2: x - y <= 2 * z = linarith(L.conjD2(a1), L.conjD1(a2))
    l3: -(2 * z) <= x - y and x - y <= 2 * z = L.conjI(l1, l2)
    up: abs(x - y) <= 2 * z = by(L.real_abs_bounds, l3)
    return L.conjI(L.real_abs_pos(x=x - y), up)

@theorem(theory='cond_expectation')
def cexp_lim_bound(u: "nat ⇒ real", l: real, z: real):
    "A limit of numbers of absolute value at most z has absolute value at most z."
    h, lim = given(all(abs(u(n)) <= z for n in nat), seq_lim(u, l))
    show(abs(l) <= z)
    for n in nat:
        b: -z <= u(n) and u(n) <= z = by(L.real_abs_bounds, h)
        lo: -z <= u(n) = L.conjD1(b)
        hi: u(n) <= z = L.conjD2(b)
    c1: seq_lim(lambda n: z, z) = L.seq_lim_const
    c2: seq_lim(lambda n: -z, -z) = L.seq_lim_const
    u1: l <= z = L.seq_lim_le(lim, c1, hi)
    l1: -z <= l = L.seq_lim_le(c2, lim, lo)
    both: -z <= l and l <= z = L.conjI(l1, u1)
    return by(L.real_abs_bounds, both)

@theorem(theory='cond_expectation')
def cexp_drop(F: Set[Set[a]], P: Fn[Set[a], real], N: Set[a], Q: Fn[a, bool]):
    "Forget that the null set of a comparison is in the family it was found in."
    h = given((N in F) and (N in F) and (P(N) == 0) and all(implies(~(w in N), Q(w)) for w in a))
    show((N in F) and (P(N) == 0) and all(implies(~(w in N), Q(w)) for w in a))
    a1: N in F = L.conjD1(h)
    t: (N in F) and (P(N) == 0) and all(implies(~(w in N), Q(w)) for w in a) = L.conjD2(h)
    return t

@theorem(theory='cond_expectation')
def cexp_abs_diff_lim(u: "nat ⇒ real", l: real):
    h = given(seq_lim(u, l))
    show(seq_lim(lambda n: abs(u(n) - l), 0))
    for e in real:
        if 0 < e:
            ep: 0 < e
            N, hN = choose(L.seq_lim_near(h, ep))
            for n in nat:
                if N <= n:
                    nn: N <= n
                    near: abs(u(n) - l) < e = by(hN, nn)
                    a0: 0 <= abs(u(n) - l) = L.real_abs_pos
                    a1: 0 <= abs(u(n) - l) - 0 = linarith(a0)
                    a2: abs(abs(u(n) - l) - 0) == abs(u(n) - l) - 0 = L.real_abs_pos_eq(a1)
                    r: abs(abs(u(n) - l) - 0) < e = linarith(a2, near)
                imp: implies(N <= n, abs(abs(u(n) - l) - 0) < e) = auto
            exn: any(all(implies(M0 <= n, abs(abs(u(n) - l) - 0) < e) for n in nat) for M0 in nat) = by(imp, witness=N)
        out: implies(0 < e, any(all(implies(M0 <= n, abs(abs(u(n) - l) - 0) < e) for n in nat) for M0 in nat)) = auto
    return by(L.seq_lim_def, out)

@theorem(theory='cond_expectation')
def cexp_dct(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], Xn: Fn[nat, Fn[a, real]], Yn: Fn[nat, Fn[a, real]], X: Fn[a, real], Y: Fn[a, real], Z: Fn[a, real], z: real):
    "Redig, Theorem 1.7 (3): conditional dominated convergence."
    sp, hn, h, hz, dm, lim = given(prob_space(M, P), all(has_cond_expect(M, M, P, F, lambda w: Xn(n, w), lambda w: Yn(n, w)) for n in nat),
        has_cond_expect(M, M, P, F, X, Y), has_expect(M, P, Z, z),
        all(abs(Xn(n, w)) <= Z(w) for n in nat for w in a),
        all(seq_lim(lambda n: Xn(n, w), X(w)) for w in a))
    show(any((N in F) and (P(N) == 0) and all(implies(~(w in N), seq_lim(lambda n: Yn(n, w), Y(w))) for w in a) for N in sets))
    pa = L.cexp_parts(sp, h)
    s = L.conjD1(pa)
    sub = L.conjD1(L.conjD2(pa))
    sg = L.prob_space_sigma(sp)
    p0, x0 = choose(L.conjD1(L.conjD2(L.conjD2(L.conjD2(pa)))))
    hx: has_expect(M, P, X, p0) = L.conjD1(x0)
    rx: random_var(M, X) = L.expect_rv(hx)
    for n in nat:
        hm: has_cond_expect(M, M, P, F, lambda w: Xn(n, w), lambda w: Yn(n, w)) = hn
        pn = L.cexp_parts(sp, hm)
        q, xq = choose(L.conjD1(L.conjD2(L.conjD2(L.conjD2(pn)))))
        hq: has_expect(M, P, lambda w: Xn(n, w), q) = L.conjD1(xq)
        rn: random_var(M, lambda w: Xn(n, w)) = L.expect_rv(hq)
    for w in a:
        for n in nat:
            d0: abs(Xn(n, w)) <= Z(w) = dm
        lw: seq_lim(lambda n: Xn(n, w), X(w)) = lim
        bX: abs(X(w)) <= Z(w) = L.cexp_lim_bound(d0, lw)

    def U(n: nat, w: a):
        return abs(Xn(n, w) - X(w))

    def B(w: a):
        return 2 * Z(w)

    for n in nat:
        r1: random_var(M, lambda w: Xn(n, w)) = rn
        r2: random_var(M, lambda w: Xn(n, w) - X(w)) = L.rv_sub(sg, r1, rx, X=lambda w: Xn(n, w), Y=X)
        ru: random_var(M, lambda w: U(n, w)) = L.rv_abs(sg, r2)
        for w in a:
            dz: abs(Xn(n, w)) <= Z(w) = dm
            bw: abs(X(w)) <= Z(w) = bX
            db = L.cexp_diff_bounds(dz, bw)
            u0: 0 <= U(n, w) = L.conjD1(db)
            u2: U(n, w) <= B(w) = L.conjD2(db)

    def V(n: nat, w: a):
        return sup({v for v in real if any((n <= k) and (v == U(k, w)) for k in nat)})

    two: has_expect(M, P, lambda w: B(w), 2 * z) = L.expect_scale(hz, c=2)
    for n in nat:
        rv: random_var(M, lambda w: V(n, w)) = L.cexp_sup_rv(sg, ru, u2, n=n, B=lambda w: B(w))
        for w in a:
            for k in nat:
                uk: U(k, w) <= B(w) = u2
            sp_ = L.cexp_sup(uk, n=n)
            up = L.conjD1(sp_)
            least = L.conjD2(sp_)
            nn0: n <= n = linarith
            low: U(n, w) <= V(n, w) = by(up, nn0)
            for k in nat:
                uk2: implies(n <= k, U(k, w) <= B(w)) = by(auto, uk)
            top: V(n, w) <= B(w) = by(least, uk2)
            pos_u: 0 <= U(n, w) = u0
            vp: 0 <= V(n, w) = linarith(pos_u, low)
            dz3: abs(Xn(n, w)) <= Z(w) = dm
            z0: 0 <= Z(w) = linarith(L.real_abs_pos(x=Xn(n, w)), dz3)
            z1: -(B(w)) <= 0 = linarith(z0)
            nb: -(B(w)) <= V(n, w) = linarith(vp, z1)
            nsn: n <= Suc(n) = linarith
            sp2 = L.cexp_sup(uk, n=Suc(n))
            up2 = L.conjD1(sp2)
            least2 = L.conjD2(sp2)
            for k in nat:
                if Suc(n) <= k:
                    g: Suc(n) <= k
                    g2: n <= k = linarith(g)
                    b: U(k, w) <= V(n, w) = by(up, g2)
                st: implies(Suc(n) <= k, U(k, w) <= V(n, w)) = auto
            dec: V(Suc(n), w) <= V(n, w) = by(least2, st)
        ev: any(has_expect(M, P, lambda w: V(n, w), e) for e in real) = L.expect_dominated(rv, two, nb, top)
    sk: any(all(has_expect(M, P, lambda w: V(n, w), e(n)) for n in nat) for e in coeffs) = by(L.skolem_thm, ev)
    e, he = choose(sk)
    for n in nat:
        hv: has_expect(M, P, lambda w: V(n, w), e(n)) = he
        for w in a:
            va: abs(V(n, w)) <= B(w) = by(L.real_abs_bounds, L.conjI(nb, top))
    for w in a:
        for k in nat:
            uk3: U(k, w) <= B(w) = u2
            uk4: 0 <= U(k, w) = u0
        lx: seq_lim(lambda n: Xn(n, w), X(w)) = lim
        lu: seq_lim(lambda n: U(n, w), 0) = L.cexp_abs_diff_lim(lx)
        lv: seq_lim(lambda n: V(n, w), 0) = L.cexp_sup_zero(uk3, uk4, lu)
    zero: has_expect(M, P, lambda w: real(0), 0) = L.expect_const(sp, c=0)
    ze: seq_lim(e, 0) = L.cexp_dom_lim(hv, two, va, lv, zero)
    for n in nat:
        hv3: has_expect(M, P, lambda w: V(n, w), e(n)) = hv
        ex: any(has_cond_expect(M, M, P, F, lambda w: V(n, w), Wn) for Wn in funs) = L.cond_expect_exists(hv3, s, sub)
    sk2: any(all(has_cond_expect(M, M, P, F, lambda w: V(n, w), W(n)) for n in nat) for W in processes) = by(L.skolem_thm, ex)
    W, hW = choose(sk2)
    c0: has_cond_expect(M, M, P, F, lambda w: real(0), lambda w: real(0)) = L.cond_expect_const(sp, s, sub, c=0)
    for n in nat:
        cw: has_cond_expect(M, M, P, F, lambda w: V(n, w), W(n)) = hW
        cs: has_cond_expect(M, M, P, F, lambda w: V(Suc(n), w), W(Suc(n))) = hW
        pw = L.cexp_parts(sp, cw)
        wr: random_var(F, W(n)) = L.conjD1(L.conjD2(L.conjD2(pw)))
        q, xq = choose(L.conjD1(L.conjD2(L.conjD2(L.conjD2(pw)))))
        hv4: has_expect(M, P, lambda w: V(n, w), e(n)) = hv
        eq: q == e(n) = L.expect_unique(L.conjD1(xq), hv4)
        for w in a:
            rr: W(n, w) == W(n, w) = L.eq_refl
        we: has_expect(M, P, lambda w: W(n, w), e(n)) = L.expect_same(L.conjD2(xq), rr, eq)
        for w in a:
            zv: real(0) <= V(n, w) = vp
        m0: any((N in F) and (N in M) and (P(N) == 0) and all(implies(~(w in N), real(0) <= W(n, w)) for w in a) for N in sets) = L.cond_expect_mono(c0, cw, zv)
        N0, h0 = choose(m0)
        g0: any((N in F) and (P(N) == 0) and all(implies(~(w in N), 0 <= W(n, w)) for w in a) for N in sets) = by(L.cexp_drop(h0), witness=N0)
        for w in a:
            zd: V(Suc(n), w) <= V(n, w) = dec
        m1: any((N in F) and (N in M) and (P(N) == 0) and all(implies(~(w in N), W(Suc(n), w) <= W(n, w)) for w in a) for N in sets) = L.cond_expect_mono(cs, cw, zd)
        N1, h1 = choose(m1)
        g1: any((N in F) and (P(N) == 0) and all(implies(~(w in N), W(Suc(n), w) <= W(n, w)) for w in a) for N in sets) = by(L.cexp_drop(h1), witness=N1)
        g01: any((N in F) and (P(N) == 0) and all(implies(~(w in N), (0 <= W(n, w)) and (W(Suc(n), w) <= W(n, w))) for w in a) for N in sets) = L.cexp_both(sp, s, sub, g0, g1)
        d1 = L.cond_expect_scale(h, c=-1)
        cm: has_cond_expect(M, M, P, F, lambda w: Xn(n, w), lambda w: Yn(n, w)) = hn
        df: has_cond_expect(M, M, P, F, lambda w: Xn(n, w) + -1 * X(w), lambda w: Yn(n, w) + -1 * Y(w)) = L.cond_expect_add(cm, d1, X=lambda w: Xn(n, w), Y=lambda w: Yn(n, w))
        ng: has_cond_expect(M, M, P, F, lambda w: -1 * (Xn(n, w) + -1 * X(w)), lambda w: -1 * (Yn(n, w) + -1 * Y(w))) = L.cond_expect_scale(df, c=-1)
        for w in a:
            un: U(n, w) <= V(n, w) = low
            ab: -(abs(Xn(n, w) - X(w))) <= Xn(n, w) - X(w) and Xn(n, w) - X(w) <= abs(Xn(n, w) - X(w)) = by(L.real_abs_bounds, L.real_le_refl(x=abs(Xn(n, w) - X(w))))
            a1: Xn(n, w) + -1 * X(w) <= V(n, w) = linarith(L.conjD2(ab), un)
            a2: -1 * (Xn(n, w) + -1 * X(w)) <= V(n, w) = linarith(L.conjD1(ab), un)
        for w in a:
            a3: Xn(n, w) + -1 * X(w) <= V(n, w) = a1
            a4: -1 * (Xn(n, w) + -1 * X(w)) <= V(n, w) = a2
        m2: any((N in F) and (N in M) and (P(N) == 0) and all(implies(~(w in N), Yn(n, w) + -1 * Y(w) <= W(n, w)) for w in a) for N in sets) = L.cond_expect_mono(df, cw, a3)
        m3: any((N in F) and (N in M) and (P(N) == 0) and all(implies(~(w in N), -1 * (Yn(n, w) + -1 * Y(w)) <= W(n, w)) for w in a) for N in sets) = L.cond_expect_mono(ng, cw, a4)
        N2, h2 = choose(m2)
        N3, h3 = choose(m3)
        g2: any((N in F) and (P(N) == 0) and all(implies(~(w in N), Yn(n, w) + -1 * Y(w) <= W(n, w)) for w in a) for N in sets) = by(L.cexp_drop(h2), witness=N2)
        g3: any((N in F) and (P(N) == 0) and all(implies(~(w in N), -1 * (Yn(n, w) + -1 * Y(w)) <= W(n, w)) for w in a) for N in sets) = by(L.cexp_drop(h3), witness=N3)
        g23: any((N in F) and (P(N) == 0) and all(implies(~(w in N), (Yn(n, w) + -1 * Y(w) <= W(n, w)) and (-1 * (Yn(n, w) + -1 * Y(w)) <= W(n, w))) for w in a) for N in sets) = L.cexp_both(sp, s, sub, g2, g3)
        gg: any((N in F) and (P(N) == 0) and all(implies(~(w in N), ((0 <= W(n, w)) and (W(Suc(n), w) <= W(n, w))) and ((Yn(n, w) + -1 * Y(w) <= W(n, w)) and (-1 * (Yn(n, w) + -1 * Y(w)) <= W(n, w)))) for w in a) for N in sets) = L.cexp_both(sp, s, sub, g01, g23)
    all_: any((N in F) and (P(N) == 0) and all(implies(~(w in N), all(((0 <= W(n, w)) and (W(Suc(n), w) <= W(n, w))) and ((Yn(n, w) + -1 * Y(w) <= W(n, w)) and (-1 * (Yn(n, w) + -1 * Y(w)) <= W(n, w))) for n in nat)) for w in a) for N in sets) = L.cexp_union(sp, s, sub, gg)
    N, hN = choose(all_)
    nF: N in F = L.conjD1(hN)
    nz: P(N) == 0 = L.conjD1(L.conjD2(hN))
    off_: all(implies(~(w in N), all(((0 <= W(n, w)) and (W(Suc(n), w) <= W(n, w))) and ((Yn(n, w) + -1 * Y(w) <= W(n, w)) and (-1 * (Yn(n, w) + -1 * Y(w)) <= W(n, w))) for n in nat)) for w in a) = L.conjD2(L.conjD2(hN))
    for n in nat:
        wr2: random_var(F, W(n)) = wr
        we2: has_expect(M, P, lambda w: W(n, w), e(n)) = we
        for w in a:
            if ~(w in N):
                o1: ~(w in N)
                al: all(((0 <= W(n, w)) and (W(Suc(n), w) <= W(n, w))) and ((Yn(n, w) + -1 * Y(w) <= W(n, w)) and (-1 * (Yn(n, w) + -1 * Y(w)) <= W(n, w))) for n in nat) = by(off_, o1)
                an: ((0 <= W(n, w)) and (W(Suc(n), w) <= W(n, w))) and ((Yn(n, w) + -1 * Y(w) <= W(n, w)) and (-1 * (Yn(n, w) + -1 * Y(w)) <= W(n, w))) = al
                p1: 0 <= W(n, w) = L.conjD1(L.conjD1(an))
                p2: W(Suc(n), w) <= W(n, w) = L.conjD2(L.conjD1(an))
                p12: (0 <= W(n, w)) and (W(Suc(n), w) <= W(n, w)) = L.conjI(p1, p2)
            i0: implies(~(w in N), (0 <= W(n, w)) and (W(Suc(n), w) <= W(n, w))) = auto
            i1: implies(~(w in N), 0 <= W(n, w)) = by(auto, i0)
            i2: implies(~(w in N), W(Suc(n), w) <= W(n, w)) = by(auto, i0)
    lim0 = L.cexp_ae_down(sp, s, sub, wr2, we2, ze, nF, nz, i1, i2)
    C, hC = choose(lim0)
    cF: C in F = L.conjD1(hC)
    cz: P(C) == 0 = L.conjD1(L.conjD2(hC))
    cl: all(implies(~(w in C), seq_lim(lambda n: W(n, w), 0)) for w in a) = L.conjD2(L.conjD2(hC))
    gn: any((D in F) and (P(D) == 0) and all(implies(~(w in D), ~(w in N)) for w in a) for D in sets) = L.cexp_off_set_mem(nF, nz)
    gc: any((D in F) and (P(D) == 0) and all(implies(~(w in D), seq_lim(lambda n: W(n, w), 0)) for w in a) for D in sets) = by(L.cexp_drop(hC), witness=C)
    gf: any((D in F) and (P(D) == 0) and all(implies(~(w in D), ~(w in N) and seq_lim(lambda n: W(n, w), 0)) for w in a) for D in sets) = L.cexp_both(sp, s, sub, gn, gc)
    D, hD = choose(gf)
    dF: D in F = L.conjD1(hD)
    dz: P(D) == 0 = L.conjD1(L.conjD2(hD))
    doff: all(implies(~(w in D), ~(w in N) and seq_lim(lambda n: W(n, w), 0)) for w in a) = L.conjD2(L.conjD2(hD))
    for w in a:
        if ~(w in D):
            od: ~(w in D)
            h2_: ~(w in N) and seq_lim(lambda n: W(n, w), 0) = by(doff, od)
            nw: ~(w in N) = L.conjD1(h2_)
            lw0: seq_lim(lambda n: W(n, w), 0) = L.conjD2(h2_)
            al2: all(((0 <= W(n, w)) and (W(Suc(n), w) <= W(n, w))) and ((Yn(n, w) + -1 * Y(w) <= W(n, w)) and (-1 * (Yn(n, w) + -1 * Y(w)) <= W(n, w))) for n in nat) = by(off_, nw)
            for n in nat:
                an2: ((0 <= W(n, w)) and (W(Suc(n), w) <= W(n, w))) and ((Yn(n, w) + -1 * Y(w) <= W(n, w)) and (-1 * (Yn(n, w) + -1 * Y(w)) <= W(n, w))) = al2
                b1: Yn(n, w) + -1 * Y(w) <= W(n, w) = L.conjD1(L.conjD2(an2))
                b2: -1 * (Yn(n, w) + -1 * Y(w)) <= W(n, w) = L.conjD2(L.conjD2(an2))
                l1: -(W(n, w)) <= Yn(n, w) - Y(w) = linarith(b2)
                l2: Yn(n, w) - Y(w) <= W(n, w) = linarith(b1)
                ab3: abs(Yn(n, w) - Y(w)) <= W(n, w) = by(L.real_abs_bounds, L.conjI(l1, l2))
            res: seq_lim(lambda n: Yn(n, w), Y(w)) = L.cexp_squeeze(ab3, lw0)
        fin: implies(~(w in D), seq_lim(lambda n: Yn(n, w), Y(w))) = auto
    all3: (D in F) and (P(D) == 0) and all(implies(~(w in D), seq_lim(lambda n: Yn(n, w), Y(w))) for w in a) = by(auto, dF, dz, fin)
    return by(all3, witness=D)

@theorem(theory='cond_expectation')
def cexp_mct(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], Xn: Fn[nat, Fn[a, real]], Yn: Fn[nat, Fn[a, real]], X: Fn[a, real], Y: Fn[a, real]):
    "Redig, Theorem 1.7 (2): conditional monotone convergence."
    sp, hn, h, mono, lim = given(prob_space(M, P), all(has_cond_expect(M, M, P, F, lambda w: Xn(n, w), lambda w: Yn(n, w)) for n in nat),
        has_cond_expect(M, M, P, F, X, Y),
        all(Xn(n, w) <= Xn(Suc(n), w) for n in nat for w in a),
        all(seq_lim(lambda n: Xn(n, w), X(w)) for w in a))
    show(any((N in F) and (P(N) == 0) and all(implies(~(w in N), all((Yn(n, w) <= Yn(Suc(n), w)) and (Yn(n, w) <= Y(w)) for n in nat) and seq_lim(lambda n: Yn(n, w), Y(w))) for w in a) for N in sets))
    pa = L.cexp_parts(sp, h)
    s = L.conjD1(pa)
    sub = L.conjD1(L.conjD2(pa))
    p0, x0 = choose(L.conjD1(L.conjD2(L.conjD2(L.conjD2(pa)))))
    hx: has_expect(M, P, X, p0) = L.conjD1(x0)
    h0: has_cond_expect(M, M, P, F, lambda w: Xn(0, w), lambda w: Yn(0, w)) = hn
    pn = L.cexp_parts(sp, h0)
    q0, y0 = choose(L.conjD1(L.conjD2(L.conjD2(L.conjD2(pn)))))
    hq: has_expect(M, P, lambda w: Xn(0, w), q0) = L.conjD1(y0)
    a1, h1 = choose(L.cexp_abs_expect(hq, X=lambda w: Xn(0, w)))
    a2, h2 = choose(L.cexp_abs_expect(hx))
    hz: has_expect(M, P, lambda w: abs(Xn(0, w)) + abs(X(w)), a1 + a2) = L.expect_add(h1, h2)
    for w in a:
        for n in nat:
            st: Xn(n, w) <= Xn(Suc(n), w) = mono
        lw: seq_lim(lambda n: Xn(n, w), X(w)) = lim
        for n in nat:
            lo: Xn(0, w) <= Xn(0 + n, w) = L.cexp_inc_add(st, u=lambda n: Xn(n, w))
            z: 0 + n == n = linarith
            lo2: Xn(0, w) <= Xn(n, w) = by(z, lo)
            hi: Xn(n, w) <= X(w) = L.cexp_inc_le(st, lw, u=lambda n: Xn(n, w), n=n)
            b0: -(abs(Xn(0, w))) <= Xn(0, w) and Xn(0, w) <= abs(Xn(0, w)) = by(L.real_abs_bounds, L.real_le_refl(x=abs(Xn(0, w))))
            bX: -(abs(X(w))) <= X(w) and X(w) <= abs(X(w)) = by(L.real_abs_bounds, L.real_le_refl(x=abs(X(w))))
            p0_: 0 <= abs(Xn(0, w)) = L.real_abs_pos
            pX: 0 <= abs(X(w)) = L.real_abs_pos
            u1: -(abs(Xn(0, w)) + abs(X(w))) <= Xn(n, w) = linarith(L.conjD1(b0), lo2, pX)
            u2: Xn(n, w) <= abs(Xn(0, w)) + abs(X(w)) = linarith(L.conjD2(bX), hi, p0_)
            dm: abs(Xn(n, w)) <= abs(Xn(0, w)) + abs(X(w)) = by(L.real_abs_bounds, L.conjI(u1, u2))
            xhi: Xn(n, w) <= X(w) = hi
    for n in nat:
        for w in a:
            dm2: abs(Xn(n, w)) <= abs(Xn(0, w)) + abs(X(w)) = dm
    d = L.cexp_dct(sp, hn, h, hz, dm2, lim)
    for n in nat:
        cn: has_cond_expect(M, M, P, F, lambda w: Xn(n, w), lambda w: Yn(n, w)) = hn
        cs: has_cond_expect(M, M, P, F, lambda w: Xn(Suc(n), w), lambda w: Yn(Suc(n), w)) = hn
        for w in a:
            m: Xn(n, w) <= Xn(Suc(n), w) = mono
            t: Xn(n, w) <= X(w) = xhi
        r1: any((N in F) and (N in M) and (P(N) == 0) and all(implies(~(w in N), Yn(n, w) <= Yn(Suc(n), w)) for w in a) for N in sets) = L.cond_expect_mono(cn, cs, m, X=lambda w: Xn(n, w), Y=lambda w: Yn(n, w), U=lambda w: Xn(Suc(n), w), V=lambda w: Yn(Suc(n), w))
        r2: any((N in F) and (N in M) and (P(N) == 0) and all(implies(~(w in N), Yn(n, w) <= Y(w)) for w in a) for N in sets) = L.cond_expect_mono(cn, h, t, X=lambda w: Xn(n, w), Y=lambda w: Yn(n, w))
        N1, k1 = choose(r1)
        N2, k2 = choose(r2)
        g1: any((N in F) and (P(N) == 0) and all(implies(~(w in N), Yn(n, w) <= Yn(Suc(n), w)) for w in a) for N in sets) = by(L.cexp_drop(k1), witness=N1)
        g2: any((N in F) and (P(N) == 0) and all(implies(~(w in N), Yn(n, w) <= Y(w)) for w in a) for N in sets) = by(L.cexp_drop(k2), witness=N2)
        g12: any((N in F) and (P(N) == 0) and all(implies(~(w in N), (Yn(n, w) <= Yn(Suc(n), w)) and (Yn(n, w) <= Y(w))) for w in a) for N in sets) = L.cexp_both(sp, s, sub, g1, g2)
    u: any((N in F) and (P(N) == 0) and all(implies(~(w in N), all((Yn(n, w) <= Yn(Suc(n), w)) and (Yn(n, w) <= Y(w)) for n in nat)) for w in a) for N in sets) = L.cexp_union(sp, s, sub, g12)
    return L.cexp_both(sp, s, sub, u, d)

@theorem(theory='cond_expectation')
def cexp_liminf(u: "nat ⇒ real", b: real):
    "The greatest lower bounds of the tails go up to the limit inferior, when it is finite."
    pos, often = given(all(0 <= u(n) for n in nat), all(any((m <= n) and (u(n) <= b) for n in nat) for m in nat))
    show(all(-1 * sup({x for x in real if any((n <= k) and (x == -1 * u(k)) for k in nat)}) <= -1 * sup({x for x in real if any((Suc(n) <= k) and (x == -1 * u(k)) for k in nat)}) for n in nat)
        and all(0 <= -1 * sup({x for x in real if any((n <= k) and (x == -1 * u(k)) for k in nat)}) for n in nat)
        and all(implies(n <= k, -1 * sup({x for x in real if any((n <= k) and (x == -1 * u(k)) for k in nat)}) <= u(k)) for n in nat for k in nat)
        and seq_lim(lambda n: -1 * sup({x for x in real if any((n <= k) and (x == -1 * u(k)) for k in nat)}), lower_lim(u))
        and (lower_lim(u) <= b))

    def G(n: nat):
        return -1 * sup({x for x in real if any((n <= k) and (x == -1 * u(k)) for k in nat)})

    for k in nat:
        p: 0 <= u(k) = pos
        ub: -1 * u(k) <= 0 = linarith(p)
    for n in nat:
        sp = L.cexp_sup(ub, n=n)
        up = L.conjD1(sp)
        least = L.conjD2(sp)
        for k in nat:
            if n <= k:
                nk: n <= k
                t: -1 * u(k) <= sup({x for x in real if any((n <= j) and (x == -1 * u(j)) for j in nat)}) = by(up, nk)
                g: G(n) <= u(k) = linarith(t)
            gk: implies(n <= k, G(n) <= u(k)) = auto
        for k in nat:
            z: implies(n <= k, -1 * u(k) <= 0) = by(auto, ub)
        top: sup({x for x in real if any((n <= k) and (x == -1 * u(k)) for k in nat)}) <= 0 = by(least, z)
        nonneg: 0 <= G(n) = linarith(top)
        sp2 = L.cexp_sup(ub, n=Suc(n))
        up2 = L.conjD1(sp2)
        least2 = L.conjD2(sp2)
        for k in nat:
            if Suc(n) <= k:
                sk: Suc(n) <= k
                nk2: n <= k = linarith(sk)
                t2: -1 * u(k) <= sup({x for x in real if any((n <= j) and (x == -1 * u(j)) for j in nat)}) = by(up, nk2)
            st: implies(Suc(n) <= k, -1 * u(k) <= sup({x for x in real if any((n <= j) and (x == -1 * u(j)) for j in nat)})) = auto
        dec: sup({x for x in real if any((Suc(n) <= k) and (x == -1 * u(k)) for k in nat)}) <= sup({x for x in real if any((n <= k) and (x == -1 * u(k)) for k in nat)}) = by(least2, st)
        inc: G(n) <= G(Suc(n)) = linarith(dec)
        om: any((n <= k) and (u(k) <= b) for k in nat) = often
        j, hj = choose(om)
        nj: n <= j = L.conjD1(hj)
        uj: u(j) <= b = L.conjD2(hj)
        lj: G(n) <= u(j) = by(gk, nj)
        gb: G(n) <= b = linarith(lj, uj)
    li = L.seq_lim_increasing(inc, gb)
    l, hl = choose(li)
    lim: seq_lim(lambda n: G(n), l) = L.conjD1(hl)
    lb: l <= b = L.conjD2(hl)
    C = {c for c in real if any(all(implies(N <= n, c <= u(n)) for n in nat) for N in nat)}
    for N in nat:
        for n in nat:
            if N <= n:
                Nn: N <= n
                a1: G(N) <= u(n) = by(gk, Nn)
            imp: implies(N <= n, G(N) <= u(n)) = auto
        ex: any(all(implies(N0 <= n, G(N) <= u(n)) for n in nat) for N0 in nat) = by(imp, witness=N)
        mm: (G(N) in C) == any(all(implies(N0 <= n, G(N) <= u(n)) for n in nat) for N0 in nat) = L.member_collect
        inC: G(N) in C = by(auto, mm, ex)
    for c in real:
        mc: (c in C) == any(all(implies(N <= n, c <= u(n)) for n in nat) for N in nat) = L.member_collect
        if c in C:
            hc: c in C
            ec: any(all(implies(N <= n, c <= u(n)) for n in nat) for N in nat) = by(auto, mc, hc)
            N, hN = choose(ec)
            sp3 = L.cexp_sup(ub, n=N)
            least3 = L.conjD2(sp3)
            for k in nat:
                if N <= k:
                    Nk: N <= k
                    cu: c <= u(k) = by(hN, Nk)
                    mu: -1 * u(k) <= -1 * c = linarith(cu)
                st3: implies(N <= k, -1 * u(k) <= -1 * c) = auto
            d3: sup({x for x in real if any((N <= k) and (x == -1 * u(k)) for k in nat)}) <= -1 * c = by(least3, st3)
            cG: c <= G(N) = linarith(d3)
            le: G(N) <= l = L.cexp_inc_le(inc, lim, u=lambda n: G(n), n=N)
            cl: c <= l = linarith(cG, le)
        bd: implies(c in C, c <= l) = auto
    if C == Set[real]():
        e: C == Set[real]()
        g0: G(0) in C = inC
        bad: G(0) in Set[real]() = by(e, g0)
        ff: False = by(auto, bad, L.member_empty(x=G(0)))
    ne: ~(C == Set[real]()) = auto
    up_: sup(C) <= l = L.real_sup_le(ne, bd)
    c0: seq_lim(lambda n: l, l) = L.seq_lim_const
    for N in nat:
        iN: G(N) in C = inC
        low: G(N) <= sup(C) = L.real_le_sup(iN, L.real_le_refl(x=G(N)), bd)
    c1: seq_lim(lambda n: sup(C), sup(C)) = L.seq_lim_const
    dn: l <= sup(C) = L.seq_lim_le(lim, c1, low)
    eq: l == sup(C) = linarith(up_, dn)
    ll: lower_lim(u) == sup({c for c in real if any(all(implies(N <= n, c <= u(n)) for n in nat) for N in nat)}) = L.lower_lim_def
    el: lower_lim(u) == l = linarith(ll, eq)
    le_: l == lower_lim(u) = linarith(el)
    lim2: seq_lim(lambda n: G(n), lower_lim(u)) = L.seq_lim_value(lim, le_)
    bnd: lower_lim(u) <= b = linarith(el, lb)
    for n in nat:
        x1: G(n) <= G(Suc(n)) = inc
        x2: 0 <= G(n) = nonneg
        for k in nat:
            if n <= k:
                nk9: n <= k
                y3: G(n) <= u(k) = by(gk, nk9)
            x3: implies(n <= k, G(n) <= u(k)) = auto
    c12: all(G(n) <= G(Suc(n)) for n in nat) and all(0 <= G(n) for n in nat) = L.conjI(x1, x2)
    c123: all(G(n) <= G(Suc(n)) for n in nat) and all(0 <= G(n) for n in nat) and all(implies(n <= k, G(n) <= u(k)) for n in nat for k in nat) = by(auto, c12, x3)
    c1234: all(G(n) <= G(Suc(n)) for n in nat) and all(0 <= G(n) for n in nat) and all(implies(n <= k, G(n) <= u(k)) for n in nat for k in nat) and seq_lim(lambda n: G(n), lower_lim(u)) = by(auto, c123, lim2)
    return by(auto, c1234, bnd)

@theorem(theory='cond_expectation')
def cexp_nat_diff(n: nat, k: nat):
    h = given(n <= k)
    show(any(n + d == k for d in nat))
    e: n + (k - n) == k = linarith(h)
    return by(e, witness=k - n)

@theorem(theory='cond_expectation')
def cexp_fatou(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], Xn: Fn[nat, Fn[a, real]], Yn: Fn[nat, Fn[a, real]], X: Fn[a, real], Y: Fn[a, real]):
    "Redig, Theorem 1.7 (1): conditional Fatou. The conclusion says Y is at most the limit inferior of the Yn."
    sp, hn, h, pos, low, often = given(prob_space(M, P), all(has_cond_expect(M, M, P, F, lambda w: Xn(n, w), lambda w: Yn(n, w)) for n in nat),
        has_cond_expect(M, M, P, F, X, Y),
        all(0 <= Xn(n, w) for n in nat for w in a),
        all(X(w) == lower_lim(lambda n: Xn(n, w)) for w in a),
        all(any(all(any((m <= n) and (Xn(n, w) <= b) for n in nat) for m in nat) for b in real) for w in a))
    show(any((N in F) and (P(N) == 0) and all(implies(~(w in N), all(implies(all(any((m <= n) and (Yn(n, w) <= b) for n in nat) for m in nat), Y(w) <= b) for b in real)) for w in a) for N in sets))
    pa = L.cexp_parts(sp, h)
    s = L.conjD1(pa)
    sub = L.conjD1(L.conjD2(pa))
    sg = L.prob_space_sigma(sp)
    p0, x0 = choose(L.conjD1(L.conjD2(L.conjD2(L.conjD2(pa)))))
    hx: has_expect(M, P, X, p0) = L.conjD1(x0)
    for n in nat:
        cn: has_cond_expect(M, M, P, F, lambda w: Xn(n, w), lambda w: Yn(n, w)) = hn
        pn = L.cexp_parts(sp, cn)
        q, xq = choose(L.conjD1(L.conjD2(L.conjD2(L.conjD2(pn)))))
        hq: has_expect(M, P, lambda w: Xn(n, w), q) = L.conjD1(xq)
        rn: random_var(M, lambda w: Xn(n, w)) = L.expect_rv(hq)
        nrn: random_var(M, lambda w: -1 * Xn(n, w)) = L.rv_scale(sg, rn, c=-1, X=lambda w: Xn(n, w))
        for w in a:
            pz: 0 <= Xn(n, w) = pos
            nub: -1 * Xn(n, w) <= 0 = linarith(pz)

    def G(n: nat, w: a):
        return -1 * sup({x for x in real if any((n <= k) and (x == -1 * Xn(k, w)) for k in nat)})

    for w in a:
        for n in nat:
            pw: 0 <= Xn(n, w) = pos
        ob: any(all(any((m <= n) and (Xn(n, w) <= b) for n in nat) for m in nat) for b in real) = often
        b, hb = choose(ob)
        k = L.cexp_liminf(pw, hb, u=lambda n: Xn(n, w))
        r1_ = L.conjD2(k)
        r2_ = L.conjD2(r1_)
        r3_ = L.conjD2(r2_)
        gi: all(G(j, w) <= G(Suc(j), w) for j in nat) = L.conjD1(k)
        g0: all(0 <= G(j, w) for j in nat) = L.conjD1(r1_)
        gk: all(implies(j <= i, G(j, w) <= Xn(i, w)) for j in nat for i in nat) = L.conjD1(r2_)
        gl: seq_lim(lambda j: G(j, w), lower_lim(lambda j: Xn(j, w))) = L.conjD1(r3_)
        xe: X(w) == lower_lim(lambda j: Xn(j, w)) = low
        ex: lower_lim(lambda j: Xn(j, w)) == X(w) = linarith(xe)
        gX: seq_lim(lambda j: G(j, w), X(w)) = L.seq_lim_value(gl, ex)
        for n in nat:
            a0_: 0 <= G(n, w) = g0
            nn: n <= n = linarith
            a1_: G(n, w) <= Xn(n, w) = by(gk, nn)
            a2_: G(n, w) <= G(Suc(n), w) = gi
            for j in nat:
                nj: n <= n + j = linarith(L.real_pos(n=j))
                a3_: G(n, w) <= Xn(n + j, w) = by(gk, nj)
    for n in nat:
        rv0: random_var(M, lambda w: sup({x for x in real if any((n <= k) and (x == -1 * Xn(k, w)) for k in nat)})) = L.cexp_sup_rv(sg, nrn, nub, n=n, X=lambda k, w: -1 * Xn(k, w), B=Fn[a, real](lambda w: real(0)))
        rv1: random_var(M, lambda w: G(n, w)) = L.rv_scale(sg, rv0, c=-1, X=lambda w: sup({x for x in real if any((n <= k) and (x == -1 * Xn(k, w)) for k in nat)}))
        cn2: has_cond_expect(M, M, P, F, lambda w: Xn(n, w), lambda w: Yn(n, w)) = hn
        pn2 = L.cexp_parts(sp, cn2)
        q2, xq2 = choose(L.conjD1(L.conjD2(L.conjD2(L.conjD2(pn2)))))
        hq2: has_expect(M, P, lambda w: Xn(n, w), q2) = L.conjD1(xq2)
        for w in a:
            lo_: 0 <= G(n, w) = a0_
            hi_: G(n, w) <= Xn(n, w) = a1_
            xp: 0 <= Xn(n, w) = pos
            d1: -(Xn(n, w)) <= G(n, w) = linarith(lo_, xp)
        gex: any(has_expect(M, P, lambda w: G(n, w), v) for v in real) = L.expect_dominated(rv1, hq2, d1, hi_)
        gv, gh = choose(gex)
        vex: any(has_cond_expect(M, M, P, F, lambda w: G(n, w), V) for V in funs) = L.cond_expect_exists(gh, s, sub)
    sk: any(all(has_cond_expect(M, M, P, F, lambda w: G(n, w), V(n)) for n in nat) for V in processes) = by(L.skolem_thm, vex)
    V, hV = choose(sk)
    for n in nat:
        for w in a:
            gm: G(n, w) <= G(Suc(n), w) = a2_
    for w in a:
        gX2: seq_lim(lambda j: G(j, w), X(w)) = gX
    def W(n: nat, w: a):
        return V(n, w) + 0

    for n in nat:
        cvn: has_cond_expect(M, M, P, F, lambda w: G(n, w), V(n)) = hV
        for w in a:
            e1: G(n, w) == G(n, w) = L.eq_refl
            e2: V(n, w) == W(n, w) = linarith
        hv2: has_cond_expect(M, M, P, F, lambda w: G(n, w), lambda w: W(n, w)) = L.cond_expect_same(cvn, e1, e2)
    mct = L.cexp_mct(sp, hv2, h, gm, gX2, Xn=lambda n, w: G(n, w), Yn=lambda n, w: W(n, w))
    for n in nat:
        cv: has_cond_expect(M, M, P, F, lambda w: G(n, w), V(n)) = hV
        for j in nat:
            cy: has_cond_expect(M, M, P, F, lambda w: Xn(n + j, w), lambda w: Yn(n + j, w)) = hn
            for w in a:
                le9: G(n, w) <= Xn(n + j, w) = a3_
            r9 = L.cond_expect_mono(cv, cy, le9, X=lambda w: G(n, w), Y=V(n), U=lambda w: Xn(n + j, w), V=lambda w: Yn(n + j, w))
            N9, k9 = choose(r9)
            f9: N9 in F = L.conjD1(k9)
            z9: P(N9) == 0 = L.conjD1(L.conjD2(L.conjD2(k9)))
            o9: all(implies(~(w in N9), V(n, w) <= Yn(n + j, w)) for w in a) = L.conjD2(L.conjD2(L.conjD2(k9)))
            for w in a:
                if ~(w in N9):
                    off9: ~(w in N9)
                    le8: V(n, w) <= Yn(n + j, w) = by(o9, off9)
                    le7: W(n, w) <= Yn(n + j, w) = linarith(le8)
                i9: implies(~(w in N9), W(n, w) <= Yn(n + j, w)) = auto
            all9: (N9 in F) and (P(N9) == 0) and all(implies(~(w in N9), W(n, w) <= Yn(n + j, w)) for w in a) = by(auto, f9, z9, i9)
            g9: any((N in F) and (P(N) == 0) and all(implies(~(w in N), W(n, w) <= Yn(n + j, w)) for w in a) for N in sets) = by(all9, witness=N9)
        u9: any((N in F) and (P(N) == 0) and all(implies(~(w in N), all(W(n, w) <= Yn(n + j, w) for j in nat)) for w in a) for N in sets) = L.cexp_union(sp, s, sub, g9)
    u10: any((N in F) and (P(N) == 0) and all(implies(~(w in N), all(all(W(n, w) <= Yn(n + j, w) for j in nat) for n in nat)) for w in a) for N in sets) = L.cexp_union(sp, s, sub, u9)
    bth: any((N in F) and (P(N) == 0) and all(implies(~(w in N), all(all(W(n, w) <= Yn(n + j, w) for j in nat) for n in nat) and (all((W(n, w) <= W(Suc(n), w)) and (W(n, w) <= Y(w)) for n in nat) and seq_lim(lambda n: W(n, w), Y(w)))) for w in a) for N in sets) = L.cexp_both(sp, s, sub, u10, mct)
    N, hN = choose(bth)
    nF: N in F = L.conjD1(hN)
    nz: P(N) == 0 = L.conjD1(L.conjD2(hN))
    off_: all(implies(~(w in N), all(all(W(n, w) <= Yn(n + j, w) for j in nat) for n in nat) and (all((W(n, w) <= W(Suc(n), w)) and (W(n, w) <= Y(w)) for n in nat) and seq_lim(lambda n: W(n, w), Y(w)))) for w in a) = L.conjD2(L.conjD2(hN))
    for w in a:
        if ~(w in N):
            on: ~(w in N)
            h3: all(all(W(n, w) <= Yn(n + j, w) for j in nat) for n in nat) and (all((W(n, w) <= W(Suc(n), w)) and (W(n, w) <= Y(w)) for n in nat) and seq_lim(lambda n: W(n, w), Y(w))) = by(off_, on)
            vy: all(all(W(n, w) <= Yn(n + j, w) for j in nat) for n in nat) = L.conjD1(h3)
            vl: seq_lim(lambda n: W(n, w), Y(w)) = L.conjD2(L.conjD2(h3))
            for b in real:
                if all(any((m <= n) and (Yn(n, w) <= b) for n in nat) for m in nat):
                    ob2: all(any((m <= n) and (Yn(n, w) <= b) for n in nat) for m in nat)
                    for n in nat:
                        om: any((n <= k) and (Yn(k, w) <= b) for k in nat) = ob2
                        k, hk = choose(om)
                        nk: n <= k = L.conjD1(hk)
                        yk: Yn(k, w) <= b = L.conjD2(hk)
                        dk, hd = choose(L.cexp_nat_diff(nk))
                        v1: W(n, w) <= Yn(n + dk, w) = vy
                        v2: W(n, w) <= Yn(k, w) = by(hd, v1)
                        vb: W(n, w) <= b = linarith(v2, yk)
                    c0: seq_lim(lambda n: b, b) = L.seq_lim_const
                    r: Y(w) <= b = L.seq_lim_le(vl, c0, vb)
                imp: implies(all(any((m <= n) and (Yn(n, w) <= b) for n in nat) for m in nat), Y(w) <= b) = auto
        fin: implies(~(w in N), all(implies(all(any((m <= n) and (Yn(n, w) <= b) for n in nat) for m in nat), Y(w) <= b) for b in real)) = auto
    all3: (N in F) and (P(N) == 0) and all(implies(~(w in N), all(implies(all(any((m <= n) and (Yn(n, w) <= b) for n in nat) for m in nat), Y(w) <= b) for b in real)) for w in a) = by(auto, nF, nz, fin)
    return by(all3, witness=N)

@theorem(theory='cond_expectation')
def cexp_of_nat_0(n: nat):
    h = given(n == 0)
    show(real(n) == 0)
    k: real(n) == real(nat(0)) = by(auto, h)
    z: real(nat(0)) == 0 = auto
    return by(k, z)

@theorem(theory='cond_expectation')
def cexp_of_nat_next(n: nat, m: nat):
    h = given(n == Suc(m))
    show(real(n) == real(m) + 1)
    c: real(Suc(m)) == real(m) + 1 = L.real_of_nat_suc
    k: real(n) == real(Suc(m)) = by(auto, h)
    return linarith(k, c)

@theorem(theory='cond_expectation')
def cexp_of_nat_pred(n: nat):
    h = given(~(n == 0))
    show(real(n - 1) == real(n) - 1)
    e: n == Suc(n - 1) = linarith(h)
    k: real(n) == real(n - 1) + 1 = L.cexp_of_nat_next(e)
    return linarith(k)

@theorem(theory='cond_expectation')
def cexp_div_mul(c: real, x: real):
    h = given(0 < c)
    show((x / c) * c == x)
    nz: ~(c == 0) = linarith(h)
    return L.real_div_rmul(nz)

@theorem(theory='cond_expectation')
def cexp_nonpos(c: real, x: real):
    h, k = given(0 < c, x * c <= 0)
    show(x <= 0)
    if ~(x <= 0):
        n: ~(x <= 0)
        p: 0 < x = linarith(n)
        q: 0 < x * c = L.real_lt_mul(p, h)
        bad: False = linarith(q, k)
    return auto

@theorem(theory='cond_expectation')
def cexp_low_div(c: real, x: real):
    h, k = given(0 < c, -1 <= x * c)
    show(-(1 / c) <= x)
    p: (1 / c) * c == 1 = L.cexp_div_mul(h)
    if ~(-(1 / c) <= x):
        n: ~(-(1 / c) <= x)
        d: 0 < -(1 / c) - x = linarith(n)
        q: 0 < (-(1 / c) - x) * c = L.real_lt_mul(d, h)
        e: (-(1 / c) - x) * c == -((1 / c) * c) - x * c = by(ring)
        bad: False = linarith(q, e, p, k)
    return auto

@theorem(theory='cond_expectation')
def cexp_pos_div(c: real):
    h = given(0 < c)
    show(0 < 1 / c)
    z: real(0) < 1 = linarith
    return L.real_lt_div(z, h)

@theorem(theory='cond_expectation')
def cexp_near(t: real, y: real, c: real):
    h, a, b = given(0 < c, -1 <= y * c - t * c, y * c - t * c <= 0)
    show(abs(t - y) <= 1 / c)
    e: (y - t) * c == y * c - t * c = by(ring)
    l1: (y - t) * c <= 0 = linarith(e, b)
    l2: -1 <= (y - t) * c = linarith(e, a)
    u1: y - t <= 0 = L.cexp_nonpos(h, l1)
    u2: -(1 / c) <= y - t = L.cexp_low_div(h, l2)
    z: 0 < 1 / c = L.cexp_pos_div(h)
    b1: -(1 / c) <= t - y = linarith(u1, z)
    b2: t - y <= 1 / c = linarith(u2)
    return by(L.real_abs_bounds, L.conjI(b1, b2))

@theorem(theory='cond_expectation')
def cexp_dense(y: real, k: nat):
    "A point of the grid of mesh 1 / (k + 1) is next to every real."
    show(any(abs((real(i) - real(j)) / (real(k) + 1) - y) <= 1 / (real(k) + 1) for i in nat for j in nat))
    d: 0 < real(k) + 1 = linarith(L.real_pos(n=k))
    s = y * (real(k) + 1)
    j, hj = choose(L.real_arch_simple(x=-s))
    i0, h0 = choose(L.real_arch_simple(x=s + real(j)))

    def Q(n: nat):
        return s + real(j) <= real(n)

    q0: Q(i0) = h0
    fi = L.first_index(q0, Q=lambda n: Q(n))
    i, hi = choose(fi)
    up: s + real(j) <= real(i) = L.conjD1(hi)
    small: ~any((m < i) and Q(m) for m in nat) = L.conjD2(hi)
    if i == 0:
        z: i == 0
        r0: real(i) == 0 = by(z, L.cexp_of_nat_0)
        lo: real(i) - 1 <= s + real(j) = linarith(r0, hj)
    else:
        nz: ~(i == 0)
        p: i - 1 < i = linarith(nz)
        if Q(i - 1):
            qq: Q(i - 1)
            both: (i - 1 < i) and Q(i - 1) = L.conjI(p, qq)
            ex: any((m < i) and Q(m) for m in nat) = by(both, witness=i - 1)
            bad: False = by(auto, ex, small)
        nq: ~Q(i - 1) = auto
        ca: real(i - 1) == real(i) - 1 = L.cexp_of_nat_pred(nz)
        lo2: real(i) - 1 <= s + real(j) = linarith(nq, ca)
    low: real(i) - 1 <= s + real(j) = by(auto, lo, lo2)
    t = (real(i) - real(j)) / (real(k) + 1)
    m: t * (real(k) + 1) == real(i) - real(j) = L.cexp_div_mul(d)
    a1: -1 <= s - t * (real(k) + 1) = linarith(m, up, low)
    a2: s - t * (real(k) + 1) <= 0 = linarith(m, up)
    res: abs(t - y) <= 1 / (real(k) + 1) = L.cexp_near(d, a1, a2)
    ex1: any(abs((real(i) - real(j1)) / (real(k) + 1) - y) <= 1 / (real(k) + 1) for j1 in nat) = by(res, witness=j)
    return by(ex1, witness=i)

@theorem(theory='cond_expectation')
def cexp_convex_bound(g: Fn[real, real], y: real, x: real):
    "A convex function is at most its larger end value near a point."
    h, lo, hi = given(all(implies(0 <= u, implies(0 <= v, implies(u + v == 1, g(u * p + v * q) <= u * g(p) + v * g(q)))) for p in real for q in real for u in real for v in real), y - 2 <= x, x <= y + 2)
    show(g(x) <= max(g(y - 2), g(y + 2)))
    u = (y + 2 - x) / 4
    v = (x - y + 2) / 4
    u0: 0 <= u = linarith(hi)
    v0: 0 <= v = linarith(lo)
    one: u + v == 1 = linarith
    e: u * (y - 2) + v * (y + 2) == x = by(ring)
    c: g(u * (y - 2) + v * (y + 2)) <= u * g(y - 2) + v * g(y + 2) = by(h, u0, v0, one)
    M2 = max(g(y - 2), g(y + 2))
    m1: g(y - 2) <= M2 = L.max_ge_left
    m2: g(y + 2) <= M2 = L.max_ge_right
    d1: 0 <= M2 - g(y - 2) = linarith(m1)
    d2: 0 <= M2 - g(y + 2) = linarith(m2)
    n1: 0 <= u * (M2 - g(y - 2)) = L.real_le_mul(u0, d1)
    n2: 0 <= v * (M2 - g(y + 2)) = L.real_le_mul(v0, d2)
    one1: (u + v) * M2 == 1 * M2 = L.cexp_eq_mul(one)
    ex: u * (M2 - g(y - 2)) + v * (M2 - g(y + 2)) == (u + v) * M2 - (u * g(y - 2) + v * g(y + 2)) = by(ring)
    top: u * g(y - 2) + v * g(y + 2) <= M2 = linarith(n1, n2, ex, one1)
    c2: g(x) <= u * g(y - 2) + v * g(y + 2) = by(e, c)
    return linarith(c2, top)

@theorem(theory='cond_expectation')
def cexp_mul_le(x: real, a: real, y: real, b: real):
    h1, h2, h3, h4 = given(0 <= x, x <= a, 0 <= y, y <= b)
    show(x * y <= a * b)
    a0: 0 <= a = linarith(h1, h2)
    d1: 0 <= a - x = linarith(h2)
    d2: 0 <= b - y = linarith(h4)
    n1: 0 <= (a - x) * y = L.real_le_mul(d1, h3)
    n2: 0 <= a * (b - y) = L.real_le_mul(a0, d2)
    e: a * b - x * y == (a - x) * y + a * (b - y) = by(ring)
    return linarith(n1, n2, e)

@theorem(theory='cond_expectation')
def cexp_prod_low(m: real, d: real, A: real):
    h1, h2, h3, h4 = given(-A <= m, m <= A, -2 <= d, d <= 2)
    show(-(2 * A) <= m * d)
    b1: abs(m) <= A = by(L.real_abs_bounds, L.conjI(h1, h2))
    b2: abs(d) <= 2 = by(L.real_abs_bounds, L.conjI(h3, h4))
    le: abs(m) * abs(d) <= A * 2 = L.cexp_mul_le(L.real_abs_pos(x=m), b1, L.real_abs_pos(x=d), b2)
    am: abs(m * d) == abs(m) * abs(d) = L.real_abs_mul
    nb: -(abs(m * d)) <= m * d and m * d <= abs(m * d) = by(L.real_abs_bounds, L.real_le_refl(x=abs(m * d)))
    return linarith(L.conjD1(nb), am, le)

@theorem(theory='cond_expectation')
def cexp_prod_low2(m: real, d: real, A: real, e: real):
    h1, h2, h3, h4 = given(-A <= m, m <= A, -e <= d, d <= e)
    show(-(A * e) <= m * d)
    b1: abs(m) <= A = by(L.real_abs_bounds, L.conjI(h1, h2))
    b2: abs(d) <= e = by(L.real_abs_bounds, L.conjI(h3, h4))
    le: abs(m) * abs(d) <= A * e = L.cexp_mul_le(L.real_abs_pos(x=m), b1, L.real_abs_pos(x=d), b2)
    am: abs(m * d) == abs(m) * abs(d) = L.real_abs_mul
    nb: -(abs(m * d)) <= m * d and m * d <= abs(m * d) = by(L.real_abs_bounds, L.real_le_refl(x=abs(m * d)))
    return linarith(L.conjD1(nb), am, le)

@theorem(theory='cond_expectation')
def cexp_mul_lt(c: real, x: real, y: real):
    h, k = given(0 < c, x < y)
    show(c * x < c * y)
    d: 0 < y - x = linarith(k)
    q: 0 < c * (y - x) = L.real_lt_mul(h, d)
    e: c * (y - x) == c * y - c * x = by(ring)
    return linarith(q, e)

@theorem(theory='cond_expectation')
def cexp_le_of_grid(x: real, c: real, K: real):
    "A number within K / (k + 1) of a bound for all k is below the bound."
    K0, h = given(0 <= K, all(x - K * (1 / (real(k) + 1)) <= c for k in nat))
    show(x <= c)
    if ~(x <= c):
        n: ~(x <= c)
        d: 0 < x - c = linarith(n)
        kp: 0 < K + 1 = linarith(K0)
        e0: 0 < (x - c) / (K + 1) = L.real_lt_div(d, kp)
        k, hk = choose(L.cexp_small(e0))
        inv = L.cexp_inv(k)
        t0: 0 <= 1 / (real(k) + 1) = linarith(L.conjD1(inv))
        dm: ((x - c) / (K + 1)) * (K + 1) == x - c = L.cexp_div_mul(kp)
        le: 1 / (real(k) + 1) <= (x - c) / (K + 1) = linarith(hk)
        k1: K <= K + 1 = linarith
        pr: K * (1 / (real(k) + 1)) <= (K + 1) * (1 / (real(k) + 1)) = L.cexp_mul_le(K0, k1, t0, L.real_le_refl(x=1 / (real(k) + 1)))
        lt: (K + 1) * (1 / (real(k) + 1)) < (K + 1) * ((x - c) / (K + 1)) = L.cexp_mul_lt(kp, hk)
        e: (K + 1) * ((x - c) / (K + 1)) == ((x - c) / (K + 1)) * (K + 1) = by(ring)
        hh: x - K * (1 / (real(k) + 1)) <= c = h
        bad: False = linarith(hh, pr, lt, e, dm)
    return auto

@theorem(theory='cond_expectation')
def cexp_convex_sup(g: Fn[real, real], y: real, c: real):
    "A convex function is below every bound of the supporting lines at the points near the argument."
    h, near = given(all(implies(0 <= u, implies(0 <= v, implies(u + v == 1, g(u * p + v * q) <= u * g(p) + v * g(q)))) for p in real for q in real for u in real for v in real),
        all(any(any((abs(p - y) <= 1 / (real(k) + 1)) and all(g(p) + m * (x - p) <= g(x) for x in real) and (g(p) + m * (y - p) <= c) for m in real) for p in real) for k in nat))
    show(g(y) <= c)
    cs = L.convex_support(h, p=y)
    my, hmy = choose(cs)
    M2 = max(g(y - 2), g(y + 2))
    A = abs(my)
    a0: 0 <= A = L.real_abs_pos
    pm: -A <= my and my <= A = by(L.real_abs_bounds, L.real_le_refl(x=A))
    Lo = g(y) - 2 * A
    C = M2 - Lo
    for x in real:
        if y - 2 <= x and x <= y + 2:
            rg: y - 2 <= x and x <= y + 2
            lo: y - 2 <= x = L.conjD1(rg)
            hi: x <= y + 2 = L.conjD2(rg)
            up: g(x) <= M2 = L.cexp_convex_bound(h, lo, hi)
            sl: g(y) + my * (x - y) <= g(x) = hmy
            dl: -2 <= x - y = linarith(lo)
            du: x - y <= 2 = linarith(hi)
            pr: -(2 * A) <= my * (x - y) = L.cexp_prod_low(L.conjD1(pm), L.conjD2(pm), dl, du)
            low: Lo <= g(x) = linarith(sl, pr)
            both: (Lo <= g(x)) and (g(x) <= M2) = L.conjI(low, up)
        bnd: implies(y - 2 <= x and x <= y + 2, (Lo <= g(x)) and (g(x) <= M2)) = auto
    q0: y - 2 <= y and y <= y + 2 = linarith
    by0: (Lo <= g(y)) and (g(y) <= M2) = by(bnd, q0)
    C0: 0 <= C = linarith(L.conjD1(by0), L.conjD2(by0))
    K = A + C
    K0: 0 <= K = linarith(a0, C0)
    for k in nat:
        r: any(any((abs(p - y) <= 1 / (real(k) + 1)) and all(g(p) + m * (x - p) <= g(x) for x in real) and (g(p) + m * (y - p) <= c) for m in real) for p in real) = near
        p, hp = choose(r)
        m, hm = choose(hp)
        dp: abs(p - y) <= 1 / (real(k) + 1) = L.conjD1(hm)
        sup: all(g(p) + m * (x - p) <= g(x) for x in real) = L.conjD1(L.conjD2(hm))
        lc: g(p) + m * (y - p) <= c = L.conjD2(L.conjD2(hm))
        inv = L.cexp_inv(k)
        le1: 1 / (real(k) + 1) <= 1 = L.conjD2(inv)
        e0: 0 <= 1 / (real(k) + 1) = linarith(L.conjD1(inv))
        dd: -(1 / (real(k) + 1)) <= p - y and p - y <= 1 / (real(k) + 1) = by(L.real_abs_bounds, dp)
        d1: -(1 / (real(k) + 1)) <= p - y = L.conjD1(dd)
        d2: p - y <= 1 / (real(k) + 1) = L.conjD2(dd)
        rp: y - 2 <= p and p <= y + 2 = linarith(d1, d2, le1)
        r1: y - 2 <= p + 1 and p + 1 <= y + 2 = linarith(d1, d2, le1)
        r2: y - 2 <= p - 1 and p - 1 <= y + 2 = linarith(d1, d2, le1)
        bp: (Lo <= g(p)) and (g(p) <= M2) = by(bnd, rp)
        bp1: (Lo <= g(p + 1)) and (g(p + 1) <= M2) = by(bnd, r1)
        bp2: (Lo <= g(p - 1)) and (g(p - 1) <= M2) = by(bnd, r2)
        s1: g(p) + m * ((p + 1) - p) <= g(p + 1) = sup
        s2: g(p) + m * ((p - 1) - p) <= g(p - 1) = sup
        e1: m * ((p + 1) - p) == m = by(ring)
        e2: m * ((p - 1) - p) == -m = by(ring)
        mu: m <= C = linarith(s1, e1, L.conjD1(bp), L.conjD2(bp1))
        ml: -C <= m = linarith(s2, e2, L.conjD1(bp), L.conjD2(bp2))
        sy: g(y) + my * (p - y) <= g(p) = hmy
        pa: -(A * (1 / (real(k) + 1))) <= my * (p - y) = L.cexp_prod_low2(L.conjD1(pm), L.conjD2(pm), d1, d2)
        e3: y - p == -(p - y) = by(ring)
        n1: -(1 / (real(k) + 1)) <= y - p = linarith(d2)
        n2: y - p <= 1 / (real(k) + 1) = linarith(d1)
        pb: -(C * (1 / (real(k) + 1))) <= m * (y - p) = L.cexp_prod_low2(ml, mu, n1, n2)
        e4: K * (1 / (real(k) + 1)) == A * (1 / (real(k) + 1)) + C * (1 / (real(k) + 1)) = by(ring)
        res: g(y) - K * (1 / (real(k) + 1)) <= c = linarith(sy, pa, pb, lc, e4)
    return L.cexp_le_of_grid(K0, res)

@theorem(theory='cond_expectation')
def cexp_jensen(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real], W: Fn[a, real], g: Fn[real, real]):
    "Redig, Theorem 1.6 (2): conditional Jensen."
    sp, h, hw, conv = given(prob_space(M, P), has_cond_expect(M, M, P, F, X, Y), has_cond_expect(M, M, P, F, lambda w: g(X(w)), W),
        all(implies(0 <= u, implies(0 <= v, implies(u + v == 1, g(u * p + v * q) <= u * g(p) + v * g(q)))) for p in real for q in real for u in real for v in real))
    show(any((N in F) and (P(N) == 0) and all(implies(~(w in N), g(Y(w)) <= W(w)) for w in a) for N in sets))
    pa = L.cexp_parts(sp, h)
    s = L.conjD1(pa)
    sub = L.conjD1(L.conjD2(pa))
    for k in nat:
        for i in nat:
            for j in nat:
                t = (real(i) - real(j)) / (real(k) + 1)
                cs = L.convex_support(conv, p=t)
                m, hm = choose(cs)
                c0 = g(t) - m * t
                cc: has_cond_expect(M, M, P, F, lambda w: c0, lambda w: c0) = L.cond_expect_const(sp, s, sub, c=c0)
                cm: has_cond_expect(M, M, P, F, lambda w: m * X(w), lambda w: m * Y(w)) = L.cond_expect_scale(h, c=m)
                line: has_cond_expect(M, M, P, F, lambda w: c0 + m * X(w), lambda w: c0 + m * Y(w)) = L.cond_expect_add(cc, cm)
                for w in a:
                    sl: g(t) + m * (X(w) - t) <= g(X(w)) = hm
                    e: m * (X(w) - t) == m * X(w) - m * t = by(ring)
                    le: c0 + m * X(w) <= g(X(w)) = linarith(sl, e)
                mono: any((N in F) and (N in M) and (P(N) == 0) and all(implies(~(w in N), c0 + m * Y(w) <= W(w)) for w in a) for N in sets) = L.cond_expect_mono(line, hw, le)
                N0, h0 = choose(mono)
                f0: N0 in F = L.conjD1(h0)
                z0: P(N0) == 0 = L.conjD1(L.conjD2(L.conjD2(h0)))
                o0: all(implies(~(w in N0), c0 + m * Y(w) <= W(w)) for w in a) = L.conjD2(L.conjD2(L.conjD2(h0)))
                for w in a:
                    if ~(w in N0):
                        off: ~(w in N0)
                        v: c0 + m * Y(w) <= W(w) = by(o0, off)
                        e2: m * (Y(w) - t) == m * Y(w) - m * t = by(ring)
                        v2: g(t) + m * (Y(w) - t) <= W(w) = linarith(v, e2)
                        both: all(g(t) + m * (x - t) <= g(x) for x in real) and (g(t) + m * (Y(w) - t) <= W(w)) = L.conjI(hm, v2)
                        ex: any(all(g((real(i) - real(j)) / (real(k) + 1)) + m1 * (x - (real(i) - real(j)) / (real(k) + 1)) <= g(x) for x in real) and (g((real(i) - real(j)) / (real(k) + 1)) + m1 * (Y(w) - (real(i) - real(j)) / (real(k) + 1)) <= W(w)) for m1 in real) = by(both, witness=m)
                    i9: implies(~(w in N0), any(all(g((real(i) - real(j)) / (real(k) + 1)) + m1 * (x - (real(i) - real(j)) / (real(k) + 1)) <= g(x) for x in real) and (g((real(i) - real(j)) / (real(k) + 1)) + m1 * (Y(w) - (real(i) - real(j)) / (real(k) + 1)) <= W(w)) for m1 in real)) = auto
                all9: (N0 in F) and (P(N0) == 0) and all(implies(~(w in N0), any(all(g((real(i) - real(j)) / (real(k) + 1)) + m1 * (x - (real(i) - real(j)) / (real(k) + 1)) <= g(x) for x in real) and (g((real(i) - real(j)) / (real(k) + 1)) + m1 * (Y(w) - (real(i) - real(j)) / (real(k) + 1)) <= W(w)) for m1 in real)) for w in a) = by(auto, f0, z0, i9)
                each_j: any((N in F) and (P(N) == 0) and all(implies(~(w in N), any(all(g((real(i) - real(j)) / (real(k) + 1)) + m1 * (x - (real(i) - real(j)) / (real(k) + 1)) <= g(x) for x in real) and (g((real(i) - real(j)) / (real(k) + 1)) + m1 * (Y(w) - (real(i) - real(j)) / (real(k) + 1)) <= W(w)) for m1 in real)) for w in a) for N in sets) = by(all9, witness=N0)
            over_j: any((N in F) and (P(N) == 0) and all(implies(~(w in N), all(any(all(g((real(i) - real(j)) / (real(k) + 1)) + m1 * (x - (real(i) - real(j)) / (real(k) + 1)) <= g(x) for x in real) and (g((real(i) - real(j)) / (real(k) + 1)) + m1 * (Y(w) - (real(i) - real(j)) / (real(k) + 1)) <= W(w)) for m1 in real) for j in nat)) for w in a) for N in sets) = L.cexp_union(sp, s, sub, each_j)
        over_i: any((N in F) and (P(N) == 0) and all(implies(~(w in N), all(all(any(all(g((real(i) - real(j)) / (real(k) + 1)) + m1 * (x - (real(i) - real(j)) / (real(k) + 1)) <= g(x) for x in real) and (g((real(i) - real(j)) / (real(k) + 1)) + m1 * (Y(w) - (real(i) - real(j)) / (real(k) + 1)) <= W(w)) for m1 in real) for j in nat) for i in nat)) for w in a) for N in sets) = L.cexp_union(sp, s, sub, over_j)
    over_k: any((N in F) and (P(N) == 0) and all(implies(~(w in N), all(all(all(any(all(g((real(i) - real(j)) / (real(k) + 1)) + m1 * (x - (real(i) - real(j)) / (real(k) + 1)) <= g(x) for x in real) and (g((real(i) - real(j)) / (real(k) + 1)) + m1 * (Y(w) - (real(i) - real(j)) / (real(k) + 1)) <= W(w)) for m1 in real) for j in nat) for i in nat) for k in nat)) for w in a) for N in sets) = L.cexp_union(sp, s, sub, over_i)
    N, hN = choose(over_k)
    nF: N in F = L.conjD1(hN)
    nz: P(N) == 0 = L.conjD1(L.conjD2(hN))
    off_: all(implies(~(w in N), all(all(all(any(all(g((real(i) - real(j)) / (real(k) + 1)) + m1 * (x - (real(i) - real(j)) / (real(k) + 1)) <= g(x) for x in real) and (g((real(i) - real(j)) / (real(k) + 1)) + m1 * (Y(w) - (real(i) - real(j)) / (real(k) + 1)) <= W(w)) for m1 in real) for j in nat) for i in nat) for k in nat)) for w in a) = L.conjD2(L.conjD2(hN))
    for w in a:
        if ~(w in N):
            on: ~(w in N)
            al: all(all(all(any(all(g((real(i) - real(j)) / (real(k) + 1)) + m1 * (x - (real(i) - real(j)) / (real(k) + 1)) <= g(x) for x in real) and (g((real(i) - real(j)) / (real(k) + 1)) + m1 * (Y(w) - (real(i) - real(j)) / (real(k) + 1)) <= W(w)) for m1 in real) for j in nat) for i in nat) for k in nat) = by(off_, on)
            for k in nat:
                di = L.cexp_dense(y=Y(w), k=k)
                i, hi = choose(di)
                j, hj = choose(hi)
                q: any(all(g((real(i) - real(j)) / (real(k) + 1)) + m1 * (x - (real(i) - real(j)) / (real(k) + 1)) <= g(x) for x in real) and (g((real(i) - real(j)) / (real(k) + 1)) + m1 * (Y(w) - (real(i) - real(j)) / (real(k) + 1)) <= W(w)) for m1 in real) = al
                m1, hm1 = choose(q)
                t = (real(i) - real(j)) / (real(k) + 1)
                c3: (abs(t - Y(w)) <= 1 / (real(k) + 1)) and all(g(t) + m1 * (x - t) <= g(x) for x in real) and (g(t) + m1 * (Y(w) - t) <= W(w)) = by(auto, hj, L.conjD1(hm1), L.conjD2(hm1))
                ex1: any((abs(t - Y(w)) <= 1 / (real(k) + 1)) and all(g(t) + m2 * (x - t) <= g(x) for x in real) and (g(t) + m2 * (Y(w) - t) <= W(w)) for m2 in real) = by(c3, witness=m1)
                ex2: any(any((abs(p - Y(w)) <= 1 / (real(k) + 1)) and all(g(p) + m2 * (x - p) <= g(x) for x in real) and (g(p) + m2 * (Y(w) - p) <= W(w)) for m2 in real) for p in real) = by(ex1, witness=t)
            res: g(Y(w)) <= W(w) = L.cexp_convex_sup(conv, ex2)
        fin: implies(~(w in N), g(Y(w)) <= W(w)) = auto
    all3: (N in F) and (P(N) == 0) and all(implies(~(w in N), g(Y(w)) <= W(w)) for w in a) = by(auto, nF, nz, fin)
    return by(all3, witness=N)

@theorem(theory='cond_expectation')
def cexp_contraction(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real]):
    "Redig, the corollary of Theorem 1.6 (2): E(|Y|) <= E(|X|)."
    sp, h = given(prob_space(M, P), has_cond_expect(M, M, P, F, X, Y))
    show(any(any(has_expect(M, P, lambda w: abs(X(w)), p) and (has_expect(M, P, lambda w: abs(Y(w)), q) and (q <= p)) for q in real) for p in real))
    pa = L.cexp_parts(sp, h)
    s = L.conjD1(pa)
    sub = L.conjD1(L.conjD2(pa))
    ex: any(has_expect(M, P, X, r) and has_expect(M, P, Y, r) for r in real) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(pa))))
    r, hr = choose(ex)
    xr: has_expect(M, P, X, r) = L.conjD1(hr)
    yr: has_expect(M, P, Y, r) = L.conjD2(hr)
    ax: any(has_expect(M, P, lambda w: abs(X(w)), p) for p in real) = L.cexp_abs_expect(xr)
    p, hp = choose(ax)
    ay: any(has_expect(M, P, lambda w: abs(Y(w)), q) for q in real) = L.cexp_abs_expect(yr)
    q, hq = choose(ay)
    ce: any(has_cond_expect(M, M, P, F, lambda w: abs(X(w)), W) for W in funs) = L.cond_expect_exists(hp, s, sub)
    W, hW = choose(ce)
    wm: has_expect(M, P, W, p) = L.cond_expect_mean(hW, hp)
    mono: any((N in F) and (N in M) and (P(N) == 0) and all(implies(~(w in N), abs(Y(w)) <= W(w)) for w in a) for N in sets) = L.cond_expect_abs(h, hW)
    N, hN = choose(mono)
    nM: N in M = L.conjD1(L.conjD2(hN))
    z: P(N) == 0 = L.conjD1(L.conjD2(L.conjD2(hN)))
    le: all(implies(~(w in N), abs(Y(w)) <= W(w)) for w in a) = L.conjD2(L.conjD2(L.conjD2(hN)))
    qp: q <= p = L.cexp_ae_le(hq, wm, nM, z, le)
    res: has_expect(M, P, lambda w: abs(X(w)), p) and (has_expect(M, P, lambda w: abs(Y(w)), q) and (q <= p)) = by(auto, hp, hq, qp)
    res1: any(has_expect(M, P, lambda w: abs(X(w)), p) and (has_expect(M, P, lambda w: abs(Y(w)), q1) and (q1 <= p)) for q1 in real) = by(res, witness=q)
    return by(res1, witness=p)

@theorem(theory='cond_expectation')
def cexp_ae_int(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], V: Fn[a, real], N: Set[a], p: real):
    "A non-negative variable below an integrable one off a null set is integrable."
    x, rx, pos, nM, z, le = given(has_expect(M, P, V, p), random_var(M, X), all(0 <= X(w) for w in a), N in M, P(N) == 0,
        all(implies(~(w in N), X(w) <= V(w)) for w in a))
    show(any(has_expect(M, P, X, q) and (q <= p) for q in real))
    sp = L.expect_space(x)
    sg = L.prob_space_sigma(sp)
    rV: random_var(M, V) = L.expect_rv(x)
    rm: random_var(M, lambda w: max(X(w), V(w))) = L.rv_max(sg, rx, rV)
    E = {w for w in a if V(w) == max(X(w), V(w))}
    em: E in M = L.rv_eq_event(sp, rV, rm)
    NE = {w for w in a if ~(w in E)}
    ne: NE in M = L.event_not(sg, L.event_member(em))
    for w in a:
        if w in NE:
            i: w in NE
            d1: (w in NE) == ~(w in E) = L.member_collect
            d2: (w in E) == (V(w) == max(X(w), V(w))) = L.member_collect
            u: ~(V(w) == max(X(w), V(w))) = by(auto, d1, d2, i)
            if ~(w in N):
                k: ~(w in N)
                l: X(w) <= V(w) = by(le, k)
                ge1: V(w) <= max(X(w), V(w)) = L.max_ge_right
                r0: V(w) <= V(w) = auto
                mm: max(X(w), V(w)) <= V(w) = L.real_max_le(L.conjI(l, r0))
                same: V(w) == max(X(w), V(w)) = linarith(ge1, mm)
                bad: False = by(auto, u, same)
            inN: w in N = auto
        cv: implies(w in NE, w in N) = auto
    mono: P(NE) <= P(N) = L.prob_mono(sp, ne, nM, cv)
    nn: 0 <= P(NE) = L.prob_nonneg(sp, ne)
    co: P(NE) == 1 - P(E) = L.prob_compl(sp, em)
    l1: P(E) <= 1 = L.prob_le_1(sp, em)
    one: P(E) == 1 = linarith(mono, nn, co, l1, z)
    dom: has_expect(M, P, lambda w: max(X(w), V(w)), p) = L.expect_ae_same(x, rm, one)
    for w in a:
        g1: X(w) <= max(X(w), V(w)) = L.max_ge_left
        p0: 0 <= X(w) = by(pos)
        up: X(w) <= max(X(w), V(w)) = g1
        lo: -(max(X(w), V(w))) <= X(w) = linarith(g1, p0)
    ex: any(has_expect(M, P, X, q) for q in real) = L.expect_dominated(rx, dom, lo, up)
    q, hq = choose(ex)
    qp: q <= p = L.cexp_ae_le(hq, x, nM, z, le)
    both: has_expect(M, P, X, q) and (q <= p) = L.conjI(hq, qp)
    return by(both, witness=q)

@theorem(theory='cond_expectation')
def cexp_square_convex(p: real, q: real, u: real, v: real):
    h, k, one = given(0 <= u, 0 <= v, u + v == 1)
    show((u * p + v * q) * (u * p + v * q) <= u * (p * p) + v * (q * q))
    vv: v == 1 - u = linarith(one)
    k2: 0 <= 1 - u = linarith(k, one)
    uv: 0 <= u * (1 - u) = L.real_le_mul(h, k2)
    sq: 0 <= (p - q) * (p - q) = L.real_le_square
    pr: 0 <= (u * (1 - u)) * ((p - q) * (p - q)) = L.real_le_mul(uv, sq)
    e: u * (p * p) + (1 - u) * (q * q) - (u * p + (1 - u) * q) * (u * p + (1 - u) * q) == (u * (1 - u)) * ((p - q) * (p - q)) = by(ring)
    c: (u * p + (1 - u) * q) * (u * p + (1 - u) * q) <= u * (p * p) + (1 - u) * (q * q) = linarith(e, pr)
    return by(vv, c)

@theorem(theory='cond_expectation')
def cexp_square_int(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real], p: real):
    "The conditional expectation of a square integrable variable is square integrable."
    sp, h, x2 = given(prob_space(M, P), has_cond_expect(M, M, P, F, X, Y), has_expect(M, P, lambda w: X(w) * X(w), p))
    show(any(has_expect(M, P, lambda w: Y(w) * Y(w), q) and (q <= p) for q in real))
    pa = L.cexp_parts(sp, h)
    s = L.conjD1(pa)
    sub = L.conjD1(L.conjD2(pa))
    ry = L.conjD1(L.conjD2(L.conjD2(pa)))
    sg = L.prob_space_sigma(sp)
    ryM: random_var(M, Y) = L.cond_rv_larger(ry, sub)
    r2: random_var(M, lambda w: Y(w) * Y(w)) = L.rv_square(sg, ryM)
    ce: any(has_cond_expect(M, M, P, F, lambda w: X(w) * X(w), W) for W in funs) = L.cond_expect_exists(x2, s, sub)
    W, hW = choose(ce)
    wm: has_expect(M, P, W, p) = L.cond_expect_mean(hW, x2)
    for p1 in real:
        for q1 in real:
            for u in real:
                for v in real:
                    if 0 <= u:
                        a1: 0 <= u
                        if 0 <= v:
                            a2: 0 <= v
                            if u + v == 1:
                                a3: u + v == 1
                                c: (u * p1 + v * q1) * (u * p1 + v * q1) <= u * (p1 * p1) + v * (q1 * q1) = L.cexp_square_convex(a1, a2, a3)
                            i3: implies(u + v == 1, (u * p1 + v * q1) * (u * p1 + v * q1) <= u * (p1 * p1) + v * (q1 * q1)) = auto
                        i2: implies(0 <= v, implies(u + v == 1, (u * p1 + v * q1) * (u * p1 + v * q1) <= u * (p1 * p1) + v * (q1 * q1))) = auto
                    i1: implies(0 <= u, implies(0 <= v, implies(u + v == 1, (u * p1 + v * q1) * (u * p1 + v * q1) <= u * (p1 * p1) + v * (q1 * q1)))) = auto
    jn: any((N in F) and (P(N) == 0) and all(implies(~(w in N), Y(w) * Y(w) <= W(w)) for w in a) for N in sets) = L.cexp_jensen(sp, h, hW, i1, g=lambda t: t * t)
    N, hN = choose(jn)
    nF: N in F = L.conjD1(hN)
    nM: N in M = by(sub, nF)
    z: P(N) == 0 = L.conjD1(L.conjD2(hN))
    le: all(implies(~(w in N), Y(w) * Y(w) <= W(w)) for w in a) = L.conjD2(L.conjD2(hN))
    for w in a:
        pos: 0 <= Y(w) * Y(w) = L.real_le_square
    return L.cexp_ae_int(wm, r2, pos, nM, z, le)

@theorem(theory='cond_expectation')
def cexp_young2(x: real, z: real):
    show(abs(x * z) <= (1 / 2) * (x * x + z * z))
    s1: 0 <= (x - z) * (x - z) = L.real_le_square
    s2: 0 <= (x + z) * (x + z) = L.real_le_square
    e1: (x - z) * (x - z) == x * x + z * z - 2 * (x * z) = by(ring)
    e2: (x + z) * (x + z) == x * x + z * z + 2 * (x * z) = by(ring)
    b1: -((1 / 2) * (x * x + z * z)) <= x * z = linarith(s2, e2)
    b2: x * z <= (1 / 2) * (x * x + z * z) = linarith(s1, e1)
    return by(L.real_abs_bounds, L.conjI(b1, b2))

@theorem(theory='cond_expectation')
def cexp_prod_int(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Z: Fn[a, real], p: real, r: real):
    "The product of two square integrable variables is integrable."
    rx, rz, x2, z2 = given(random_var(M, X), random_var(M, Z), has_expect(M, P, lambda w: X(w) * X(w), p),
        has_expect(M, P, lambda w: Z(w) * Z(w), r))
    show(any(has_expect(M, P, lambda w: Z(w) * X(w), q) for q in real))
    sp = L.expect_space(x2)
    sg = L.prob_space_sigma(sp)
    sum_: has_expect(M, P, lambda w: X(w) * X(w) + Z(w) * Z(w), p + r) = L.expect_add(x2, z2)
    half: has_expect(M, P, lambda w: (1 / 2) * (X(w) * X(w) + Z(w) * Z(w)), (1 / 2) * (p + r)) = L.expect_scale(sum_, c=1 / 2)
    rzx: random_var(M, lambda w: Z(w) * X(w)) = L.rv_mult(sg, rz, rx)
    for w in a:
        y: abs(X(w) * Z(w)) <= (1 / 2) * (X(w) * X(w) + Z(w) * Z(w)) = L.cexp_young2(x=X(w), z=Z(w))
        c: X(w) * Z(w) == Z(w) * X(w) = by(ring)
        y2: abs(Z(w) * X(w)) <= (1 / 2) * (X(w) * X(w) + Z(w) * Z(w)) = by(c, y)
        both: -((1 / 2) * (X(w) * X(w) + Z(w) * Z(w))) <= Z(w) * X(w) and (Z(w) * X(w) <= (1 / 2) * (X(w) * X(w) + Z(w) * Z(w))) = by(L.real_abs_bounds, y2)
        lo: -((1 / 2) * (X(w) * X(w) + Z(w) * Z(w))) <= Z(w) * X(w) = L.conjD1(both)
        up: Z(w) * X(w) <= (1 / 2) * (X(w) * X(w) + Z(w) * Z(w)) = L.conjD2(both)
    return L.expect_dominated(rzx, half, lo, up)

@theorem(theory='cond_expectation')
def cexp_orthogonal(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real], Z: Fn[a, real], p: real, r: real):
    "Redig, Theorem 1.4: X - E(X|F) is orthogonal to the square integrable variables of F."
    sp, h, x2, rz, z2 = given(prob_space(M, P), has_cond_expect(M, M, P, F, X, Y), has_expect(M, P, lambda w: X(w) * X(w), p),
        random_var(F, Z), has_expect(M, P, lambda w: Z(w) * Z(w), r))
    show(any(has_expect(M, P, lambda w: Z(w) * X(w), q) and (has_expect(M, P, lambda w: Z(w) * Y(w), q)
        and has_expect(M, P, lambda w: Z(w) * (X(w) - Y(w)), 0)) for q in real))
    pa = L.cexp_parts(sp, h)
    sub = L.conjD1(L.conjD2(pa))
    ex: any(has_expect(M, P, X, m) and has_expect(M, P, Y, m) for m in real) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(pa))))
    m, hm = choose(ex)
    xm: has_expect(M, P, X, m) = L.conjD1(hm)
    rx: random_var(M, X) = L.expect_rv(xm)
    rzM: random_var(M, Z) = L.cond_rv_larger(rz, sub)
    pi: any(has_expect(M, P, lambda w: Z(w) * X(w), q) for q in real) = L.cexp_prod_int(rx, rzM, x2, z2)
    q, hq = choose(pi)
    tk: has_cond_expect(M, M, P, F, lambda w: Z(w) * X(w), lambda w: Z(w) * Y(w)) = L.cexp_tok(sp, h, rz, hq)
    zy: has_expect(M, P, lambda w: Z(w) * Y(w), q) = L.cond_expect_mean(tk, hq)
    df: has_expect(M, P, lambda w: Z(w) * X(w) - Z(w) * Y(w), q - q) = L.expect_sub(hq, zy)
    zz: q - q == 0 = by(ring)
    for w in a:
        e: Z(w) * X(w) - Z(w) * Y(w) == Z(w) * (X(w) - Y(w)) = by(ring)
    orth: has_expect(M, P, lambda w: Z(w) * (X(w) - Y(w)), 0) = L.expect_same(df, e, zz, Y=lambda w: Z(w) * (X(w) - Y(w)), q=0)
    both: has_expect(M, P, lambda w: Z(w) * X(w), q) and (has_expect(M, P, lambda w: Z(w) * Y(w), q)
        and has_expect(M, P, lambda w: Z(w) * (X(w) - Y(w)), 0)) = by(auto, hq, zy, orth)
    return by(both, witness=q)

@theorem(theory='cond_expectation')
def cexp_diff_square(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Z: Fn[a, real], p: real, r: real):
    "The difference of two square integrable variables is square integrable."
    rx, rz, x2, z2 = given(random_var(M, X), random_var(M, Z), has_expect(M, P, lambda w: X(w) * X(w), p),
        has_expect(M, P, lambda w: Z(w) * Z(w), r))
    show(any(has_expect(M, P, lambda w: (X(w) - Z(w)) * (X(w) - Z(w)), q) for q in real))
    sp = L.expect_space(x2)
    sg = L.prob_space_sigma(sp)
    sum_: has_expect(M, P, lambda w: X(w) * X(w) + Z(w) * Z(w), p + r) = L.expect_add(x2, z2)
    two: has_expect(M, P, lambda w: 2 * (X(w) * X(w) + Z(w) * Z(w)), 2 * (p + r)) = L.expect_scale(sum_, c=2)
    rd: random_var(M, lambda w: X(w) - Z(w)) = L.rv_sub(sg, rx, rz)
    r2: random_var(M, lambda w: (X(w) - Z(w)) * (X(w) - Z(w))) = L.rv_square(sg, rd)
    for w in a:
        s1: 0 <= (X(w) + Z(w)) * (X(w) + Z(w)) = L.real_le_square
        s0: 0 <= (X(w) - Z(w)) * (X(w) - Z(w)) = L.real_le_square
        e: (X(w) - Z(w)) * (X(w) - Z(w)) == 2 * (X(w) * X(w) + Z(w) * Z(w)) - (X(w) + Z(w)) * (X(w) + Z(w)) = by(ring)
        up: (X(w) - Z(w)) * (X(w) - Z(w)) <= 2 * (X(w) * X(w) + Z(w) * Z(w)) = linarith(e, s1)
        lo: -(2 * (X(w) * X(w) + Z(w) * Z(w))) <= (X(w) - Z(w)) * (X(w) - Z(w)) = linarith(up, s0)
    return L.expect_dominated(r2, two, lo, up)

@theorem(theory='cond_expectation')
def cexp_pythagoras(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real], Z: Fn[a, real], p: real, r: real):
    "Redig, Remark 1.2: Pythagoras. E(X|F) is the closest to X among the square integrable variables of F."
    sp, h, x2, rz, z2 = given(prob_space(M, P), has_cond_expect(M, M, P, F, X, Y), has_expect(M, P, lambda w: X(w) * X(w), p),
        random_var(F, Z), has_expect(M, P, lambda w: Z(w) * Z(w), r))
    show(any(any(has_expect(M, P, lambda w: (X(w) - Y(w)) * (X(w) - Y(w)), u) and (has_expect(M, P, lambda w: (Y(w) - Z(w)) * (Y(w) - Z(w)), v)
        and has_expect(M, P, lambda w: (X(w) - Z(w)) * (X(w) - Z(w)), u + v)) for v in real) for u in real))
    pa = L.cexp_parts(sp, h)
    s = L.conjD1(pa)
    sub = L.conjD1(L.conjD2(pa))
    ry: random_var(F, Y) = L.conjD1(L.conjD2(L.conjD2(pa)))
    ex: any(has_expect(M, P, X, m) and has_expect(M, P, Y, m) for m in real) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(pa))))
    m, hm = choose(ex)
    xm: has_expect(M, P, X, m) = L.conjD1(hm)
    rx: random_var(M, X) = L.expect_rv(xm)
    ryM: random_var(M, Y) = L.cond_rv_larger(ry, sub)
    rzM: random_var(M, Z) = L.cond_rv_larger(rz, sub)
    sq: any(has_expect(M, P, lambda w: Y(w) * Y(w), q) and (q <= p) for q in real) = L.cexp_square_int(sp, h, x2)
    q, hq = choose(sq)
    y2: has_expect(M, P, lambda w: Y(w) * Y(w), q) = L.conjD1(hq)
    du: any(has_expect(M, P, lambda w: (X(w) - Y(w)) * (X(w) - Y(w)), u) for u in real) = L.cexp_diff_square(rx, ryM, x2, y2)
    u, hu = choose(du)
    dv: any(has_expect(M, P, lambda w: (Y(w) - Z(w)) * (Y(w) - Z(w)), v) for v in real) = L.cexp_diff_square(ryM, rzM, y2, z2)
    v, hv = choose(dv)
    rd: random_var(F, lambda w: Y(w) - Z(w)) = L.rv_sub(s, ry, rz)
    orth: any(has_expect(M, P, lambda w: (Y(w) - Z(w)) * X(w), c) and (has_expect(M, P, lambda w: (Y(w) - Z(w)) * Y(w), c)
        and has_expect(M, P, lambda w: (Y(w) - Z(w)) * (X(w) - Y(w)), 0)) for c in real) = L.cexp_orthogonal(sp, h, x2, rd, hv)
    c, hc = choose(orth)
    o0: has_expect(M, P, lambda w: (Y(w) - Z(w)) * (X(w) - Y(w)), 0) = L.conjD2(L.conjD2(hc))
    tw: has_expect(M, P, lambda w: 2 * ((Y(w) - Z(w)) * (X(w) - Y(w))), 2 * 0) = L.expect_scale(o0, c=2)
    uv: has_expect(M, P, lambda w: (X(w) - Y(w)) * (X(w) - Y(w)) + (Y(w) - Z(w)) * (Y(w) - Z(w)), u + v) = L.expect_add(hu, hv)
    all_: has_expect(M, P, lambda w: ((X(w) - Y(w)) * (X(w) - Y(w)) + (Y(w) - Z(w)) * (Y(w) - Z(w))) + 2 * ((Y(w) - Z(w)) * (X(w) - Y(w))), (u + v) + 2 * 0) = L.expect_add(uv, tw)
    zz: (u + v) + 2 * 0 == u + v = by(ring)
    for w in a:
        e: ((X(w) - Y(w)) * (X(w) - Y(w)) + (Y(w) - Z(w)) * (Y(w) - Z(w))) + 2 * ((Y(w) - Z(w)) * (X(w) - Y(w))) == (X(w) - Z(w)) * (X(w) - Z(w)) = by(ring)
    w2: has_expect(M, P, lambda w: (X(w) - Z(w)) * (X(w) - Z(w)), u + v) = L.expect_same(all_, e, zz, Y=lambda w: (X(w) - Z(w)) * (X(w) - Z(w)), q=u + v)
    both: has_expect(M, P, lambda w: (X(w) - Y(w)) * (X(w) - Y(w)), u) and (has_expect(M, P, lambda w: (Y(w) - Z(w)) * (Y(w) - Z(w)), v)
        and has_expect(M, P, lambda w: (X(w) - Z(w)) * (X(w) - Z(w)), u + v)) = by(auto, hu, hv, w2)
    b1: any(has_expect(M, P, lambda w: (X(w) - Y(w)) * (X(w) - Y(w)), u) and (has_expect(M, P, lambda w: (Y(w) - Z(w)) * (Y(w) - Z(w)), v1)
        and has_expect(M, P, lambda w: (X(w) - Z(w)) * (X(w) - Z(w)), u + v1)) for v1 in real) = by(both, witness=v)
    return by(b1, witness=u)

@theorem(theory='cond_expectation')
def cexp_variance(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real], p: real, m: real):
    "Redig, Remark 1.2: Var X = E((X - E(X|F))^2) + Var E(X|F), so Var E(X|F) <= Var X."
    sp, h, x2, xm = given(prob_space(M, P), has_cond_expect(M, M, P, F, X, Y), has_expect(M, P, lambda w: X(w) * X(w), p),
        has_expect(M, P, X, m))
    show(has_expect(M, P, Y, m) and any(any(has_expect(M, P, lambda w: (X(w) - Y(w)) * (X(w) - Y(w)), u) and (has_expect(M, P, lambda w: (Y(w) - m) * (Y(w) - m), v) and (has_expect(M, P, lambda w: (X(w) - m) * (X(w) - m), u + v) and (v <= u + v))) for v in real) for u in real))
    pa = L.cexp_parts(sp, h)
    s = L.conjD1(pa)
    ym: has_expect(M, P, Y, m) = L.cond_expect_mean(h, xm)
    rc: random_var(F, lambda w: m) = L.rv_const(s)
    c2: has_expect(M, P, lambda w: m * m, m * m) = L.expect_const(sp)
    py: any(any(has_expect(M, P, lambda w: (X(w) - Y(w)) * (X(w) - Y(w)), u) and (has_expect(M, P, lambda w: (Y(w) - m) * (Y(w) - m), v)
        and has_expect(M, P, lambda w: (X(w) - m) * (X(w) - m), u + v)) for v in real) for u in real) = L.cexp_pythagoras(sp, h, x2, rc, c2, Z=Fn[a, real](lambda w: m))
    u, h1 = choose(py)
    v, h2 = choose(h1)
    hu = L.conjD1(h2)
    hv = L.conjD1(L.conjD2(h2))
    hw = L.conjD2(L.conjD2(h2))
    z0: has_expect(M, P, lambda w: real(0), 0) = L.expect_const(sp)
    for w in a:
        pos: 0 <= (X(w) - Y(w)) * (X(w) - Y(w)) = L.real_le_square
    u0: 0 <= u = L.expect_mono(z0, hu, pos)
    le: v <= u + v = linarith(u0)
    both: has_expect(M, P, lambda w: (X(w) - Y(w)) * (X(w) - Y(w)), u) and (has_expect(M, P, lambda w: (Y(w) - m) * (Y(w) - m), v) and (has_expect(M, P, lambda w: (X(w) - m) * (X(w) - m), u + v) and (v <= u + v))) = by(auto, hu, hv, hw, le)
    b1: any(has_expect(M, P, lambda w: (X(w) - Y(w)) * (X(w) - Y(w)), u) and (has_expect(M, P, lambda w: (Y(w) - m) * (Y(w) - m), v1) and (has_expect(M, P, lambda w: (X(w) - m) * (X(w) - m), u + v1) and (v1 <= u + v1))) for v1 in real) = by(both, witness=v)
    b2: any(any(has_expect(M, P, lambda w: (X(w) - Y(w)) * (X(w) - Y(w)), u1) and (has_expect(M, P, lambda w: (Y(w) - m) * (Y(w) - m), v1) and (has_expect(M, P, lambda w: (X(w) - m) * (X(w) - m), u1 + v1) and (v1 <= u1 + v1))) for v1 in real) for u1 in real) = by(b1, witness=u)
    return L.conjI(ym, b2)

@theorem(theory='cond_expectation')
def cexp_cond_variance(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real], W: Fn[a, real], p: real):
    "The conditional variance: E((X - E(X|F))^2 | F) = E(X^2|F) - E(X|F)^2."
    sp, h, x2, hW = given(prob_space(M, P), has_cond_expect(M, M, P, F, X, Y), has_expect(M, P, lambda w: X(w) * X(w), p),
        has_cond_expect(M, M, P, F, lambda w: X(w) * X(w), W))
    show(has_cond_expect(M, M, P, F, lambda w: (X(w) - Y(w)) * (X(w) - Y(w)), lambda w: W(w) - Y(w) * Y(w)))
    pa = L.cexp_parts(sp, h)
    s = L.conjD1(pa)
    sub = L.conjD1(L.conjD2(pa))
    ry: random_var(F, Y) = L.conjD1(L.conjD2(L.conjD2(pa)))
    ex: any(has_expect(M, P, X, m) and has_expect(M, P, Y, m) for m in real) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(pa))))
    m, hm = choose(ex)
    xm: has_expect(M, P, X, m) = L.conjD1(hm)
    rx: random_var(M, X) = L.expect_rv(xm)
    ryM: random_var(M, Y) = L.cond_rv_larger(ry, sub)
    sq: any(has_expect(M, P, lambda w: Y(w) * Y(w), q) and (q <= p) for q in real) = L.cexp_square_int(sp, h, x2)
    q, hq = choose(sq)
    y2: has_expect(M, P, lambda w: Y(w) * Y(w), q) = L.conjD1(hq)
    pi: any(has_expect(M, P, lambda w: Y(w) * X(w), c) for c in real) = L.cexp_prod_int(rx, ryM, x2, y2)
    c, hc = choose(pi)
    tk: has_cond_expect(M, M, P, F, lambda w: Y(w) * X(w), lambda w: Y(w) * Y(w)) = L.cexp_tok(sp, h, ry, hc)
    ry2: random_var(F, lambda w: Y(w) * Y(w)) = L.rv_square(s, ry)
    for A in sets:
        for r in real:
            triv: implies(A in F, implies(has_expect(M, P, lambda w: Y(w) * Y(w) if w in A else 0, r), has_expect(M, P, lambda w: Y(w) * Y(w) if w in A else 0, r))) = auto
    yy: has_cond_expect(M, M, P, F, lambda w: Y(w) * Y(w), lambda w: Y(w) * Y(w)) = L.cond_expect_of_expect(y2, y2, s, sub, ry2, triv)
    sc: has_cond_expect(M, M, P, F, lambda w: -2 * (Y(w) * X(w)), lambda w: -2 * (Y(w) * Y(w))) = L.cond_expect_scale(tk, c=-2)
    s1: has_cond_expect(M, M, P, F, lambda w: X(w) * X(w) + -2 * (Y(w) * X(w)), lambda w: W(w) + -2 * (Y(w) * Y(w))) = L.cond_expect_add(hW, sc)
    s2: has_cond_expect(M, M, P, F, lambda w: (X(w) * X(w) + -2 * (Y(w) * X(w))) + Y(w) * Y(w), lambda w: (W(w) + -2 * (Y(w) * Y(w))) + Y(w) * Y(w)) = L.cond_expect_add(s1, yy)
    for w in a:
        e1: (X(w) * X(w) + -2 * (Y(w) * X(w))) + Y(w) * Y(w) == (X(w) - Y(w)) * (X(w) - Y(w)) = by(ring)
        e2: (W(w) + -2 * (Y(w) * Y(w))) + Y(w) * Y(w) == W(w) - Y(w) * Y(w) = by(ring)
    return L.cond_expect_same(s2, e1, e2, U=lambda w: (X(w) - Y(w)) * (X(w) - Y(w)), V=lambda w: W(w) - Y(w) * Y(w))

@theorem(theory='cond_expectation')
def cexp_pos_nonzero(d: real):
    h = given(0 < d)
    show(~(d == 0))
    n: ~(d == 0) = linarith(h)
    return n

@theorem(theory='cond_expectation')
def cexp_square_le(x: real, b: real):
    h = given(-b <= x and x <= b)
    show(x * x <= b * b)
    l = L.conjD1(h)
    u = L.conjD2(h)
    a1: 0 <= b - x = linarith(u)
    a2: 0 <= b + x = linarith(l)
    pr: 0 <= (b - x) * (b + x) = L.real_le_mul(a1, a2)
    e: (b - x) * (b + x) == b * b - x * x = by(ring)
    return linarith(pr, e)

@theorem(theory='cond_expectation')
def cexp_square_small(x: real):
    h, k = given(0 <= x, x <= 1)
    show(x * x <= x)
    a1: 0 <= 1 - x = linarith(k)
    pr: 0 <= x * (1 - x) = L.real_le_mul(h, a1)
    e: x * (1 - x) == x - x * x = by(ring)
    return linarith(pr, e)

@theorem(theory='cond_expectation')
def cexp_abs_prod(x: real, b: real, y: real, c: real):
    h, k = given(-b <= x and x <= b, -c <= y and y <= c)
    show(x * y <= b * c and (-(b * c) <= x * y))
    xl = L.conjD1(h)
    xu = L.conjD2(h)
    yl = L.conjD1(k)
    yu = L.conjD2(k)
    a1: 0 <= b - x = linarith(xu)
    a2: 0 <= b + x = linarith(xl)
    b1: 0 <= c - y = linarith(yu)
    b2: 0 <= c + y = linarith(yl)
    p1: 0 <= (b - x) * (c + y) = L.real_le_mul(a1, b2)
    p2: 0 <= (b + x) * (c - y) = L.real_le_mul(a2, b1)
    p3: 0 <= (b - x) * (c - y) = L.real_le_mul(a1, b1)
    p4: 0 <= (b + x) * (c + y) = L.real_le_mul(a2, b2)
    e1: (b - x) * (c + y) + (b + x) * (c - y) == 2 * (b * c) - 2 * (x * y) = by(ring)
    e2: (b - x) * (c - y) + (b + x) * (c + y) == 2 * (b * c) + 2 * (x * y) = by(ring)
    u: x * y <= b * c = linarith(p1, p2, e1)
    l: -(b * c) <= x * y = linarith(p3, p4, e2)
    return L.conjI(u, l)

@theorem(theory='cond_expectation')
def cexp_quad(U: real, V: real, W: real):
    "A quadratic that is non-negative on the grids has a non-positive discriminant."
    u0, grid = given(0 <= U, all(all(all(0 <= ((real(i) - real(j)) / (real(k) + 1)) * ((real(i) - real(j)) / (real(k) + 1)) * U
        + 2 * ((real(i) - real(j)) / (real(k) + 1)) * W + V for j in nat) for i in nat) for k in nat))
    show(W * W <= U * V)
    if ~(W * W <= U * V):
        n: ~(W * W <= U * V)
        gt: U * V < W * W = linarith(n)
        if U == 0:
            z: U == 0
            k0: U * V == 0 * V = by(auto, z)
            k1: 0 * V == 0 = by(ring)
            wpos: 0 < W * W = linarith(gt, k0, k1)
            if W == 0:
                wz: W == 0
                m1: W * W == 0 * W = by(auto, wz)
                m2: 0 * W == 0 = by(ring)
                bad0: False = linarith(wpos, m1, m2)
            nz: ~(W == 0) = auto
            nz2: ~(2 * W == 0) = linarith(nz)
            d0 = -(V + 1) / (2 * W)
            dm: d0 * (2 * W) == -(V + 1) = L.real_div_rmul(nz2)
            aw = abs(W)
            a0: 0 <= aw = L.real_abs_pos
            ab: -aw <= W and W <= aw = by(L.real_abs_bounds, L.real_le_refl(x=aw))
            d: 0 < 2 * aw + 1 = linarith(a0)
            one0: real(0) < 1 = linarith
            e0: 0 < 1 / (2 * aw + 1) = L.real_lt_div(one0, d)
            sm: any(1 / (real(k) + 1) < 1 / (2 * aw + 1) for k in nat) = L.cexp_small(e0)
            k, hk = choose(sm)
            inv = L.cexp_inv(k)
            h0: 0 <= 1 / (real(k) + 1) = linarith(L.conjD1(inv))
            dn = L.cexp_dense(y=d0, k=k)
            i, hi = choose(dn)
            j, hj = choose(hi)
            t = (real(i) - real(j)) / (real(k) + 1)
            near: -(1 / (real(k) + 1)) <= t - d0 and t - d0 <= 1 / (real(k) + 1) = by(L.real_abs_bounds, hj)
            f: 0 <= t * t * U + 2 * t * W + V = by(grid)
            tu: t * t * U == t * t * 0 = by(auto, z)
            tu0: t * t * 0 == 0 = by(ring)
            split: 2 * t * W == d0 * (2 * W) + (t - d0) * (2 * W) = by(ring)
            wl: -aw <= W = L.conjD1(ab)
            wu: W <= aw = L.conjD2(ab)
            wl2: -(2 * aw) <= 2 * W = linarith(wl)
            wu2: 2 * W <= 2 * aw = linarith(wu)
            tw: -(2 * aw) <= 2 * W and 2 * W <= 2 * aw = L.conjI(wl2, wu2)
            prod: (t - d0) * (2 * W) <= (1 / (real(k) + 1)) * (2 * aw) and -((1 / (real(k) + 1)) * (2 * aw)) <= (t - d0) * (2 * W) = L.cexp_abs_prod(near, tw)
            up: (t - d0) * (2 * W) <= (1 / (real(k) + 1)) * (2 * aw) = L.conjD1(prod)
            a2: 0 <= 2 * aw = linarith(a0)
            le1: 1 / (real(k) + 1) <= 1 / (2 * aw + 1) = linarith(hk)
            le2: 2 * aw <= 2 * aw = auto
            pr: (1 / (real(k) + 1)) * (2 * aw) <= (1 / (2 * aw + 1)) * (2 * aw) = L.cexp_mul_le(h0, le1, a2, le2)
            cm: (1 / (2 * aw + 1)) * (2 * aw + 1) == 1 = L.real_div_rmul(L.cexp_pos_nonzero(d))
            ex: (1 / (2 * aw + 1)) * (2 * aw) == (1 / (2 * aw + 1)) * (2 * aw + 1) - 1 / (2 * aw + 1) = by(ring)
            bad: False = linarith(f, tu, tu0, split, dm, up, pr, cm, ex, e0)
        else:
            nz: ~(U == 0)
            up0: 0 < U = linarith(u0, nz)
            c = 1 / U
            cu: c * U == 1 = L.real_div_rmul(nz)
            one0: real(0) < 1 = linarith
            c0: 0 < c = L.real_lt_div(one0, up0)
            disc: 0 < W * W - U * V = linarith(gt)
            pd: 0 < (W * W - U * V) * c = L.real_lt_mul(disc, c0)
            ee: (W * W - U * V) * c == W * W * c - V * (c * U) = by(ring)
            vc: V * (c * U) == V * 1 = by(auto, cu)
            v1: V * 1 == V = by(ring)
            d = W * W * c - V
            d1: 0 < d = linarith(pd, ee, vc, v1)
            up1: 0 < U + 1 = linarith(u0)
            e = d / (U + 1)
            e0: 0 < e = L.real_lt_div(d1, up1)
            sm: any(1 / (real(k) + 1) < e for k in nat) = L.cexp_small(e0)
            k, hk = choose(sm)
            inv = L.cexp_inv(k)
            h0: 0 <= 1 / (real(k) + 1) = linarith(L.conjD1(inv))
            h1: 1 / (real(k) + 1) <= 1 = L.conjD2(inv)
            d0 = -(W * c)
            dn = L.cexp_dense(y=d0, k=k)
            i, hi = choose(dn)
            j, hj = choose(hi)
            t = (real(i) - real(j)) / (real(k) + 1)
            near: -(1 / (real(k) + 1)) <= t - d0 and t - d0 <= 1 / (real(k) + 1) = by(L.real_abs_bounds, hj)
            f: 0 <= t * t * U + 2 * t * W + V = by(grid)
            idn: U * ((t - d0) * (t - d0)) + V - W * W * c == t * t * U + 2 * t * W + V + (c * U - 1) * (2 * t * W + W * W * c) = by(ring)
            cz: c * U - 1 == 0 = linarith(cu)
            z1: (c * U - 1) * (2 * t * W + W * W * c) == 0 * (2 * t * W + W * W * c) = by(auto, cz)
            z2: 0 * (2 * t * W + W * W * c) == 0 = by(ring)
            sq: (t - d0) * (t - d0) <= (1 / (real(k) + 1)) * (1 / (real(k) + 1)) = L.cexp_square_le(near)
            sq2: (1 / (real(k) + 1)) * (1 / (real(k) + 1)) <= 1 / (real(k) + 1) = L.cexp_square_small(h0, h1)
            le1: (t - d0) * (t - d0) <= e = linarith(sq, sq2, hk)
            s0: 0 <= (t - d0) * (t - d0) = L.real_le_square
            uu: U <= U = auto
            pr: U * ((t - d0) * (t - d0)) <= U * e = L.cexp_mul_le(u0, uu, s0, le1)
            de: e * (U + 1) == d = L.cexp_div_mul(up1)
            ex: U * e == e * (U + 1) - e = by(ring)
            bad: False = linarith(f, idn, z1, z2, pr, de, ex, e0)
    return auto

@theorem(theory='cond_expectation')
def cexp_cauchy_schwarz(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], X: Fn[a, real], Z: Fn[a, real], U: Fn[a, real], V: Fn[a, real], W: Fn[a, real]):
    "The conditional Cauchy-Schwarz inequality."
    sp, hU, hV, hW = given(prob_space(M, P), has_cond_expect(M, M, P, F, lambda w: X(w) * X(w), U),
        has_cond_expect(M, M, P, F, lambda w: Z(w) * Z(w), V), has_cond_expect(M, M, P, F, lambda w: X(w) * Z(w), W))
    show(any((N in F) and (P(N) == 0) and all(implies(~(w in N), W(w) * W(w) <= U(w) * V(w)) for w in a) for N in sets))
    pa = L.cexp_parts(sp, hU)
    s = L.conjD1(pa)
    sub = L.conjD1(L.conjD2(pa))
    zc: has_cond_expect(M, M, P, F, lambda w: real(0), lambda w: real(0)) = L.cond_expect_const(sp, s, sub, c=0)
    for w in a:
        x0: 0 <= X(w) * X(w) = L.real_le_square
    m0: any((N in F) and (N in M) and (P(N) == 0) and all(implies(~(w in N), 0 <= U(w)) for w in a) for N in sets) = L.cond_expect_mono(zc, hU, x0)
    N0, h0 = choose(m0)
    f0: N0 in F = L.conjD1(h0)
    z0: P(N0) == 0 = L.conjD1(L.conjD2(L.conjD2(h0)))
    o0: all(implies(~(w in N0), 0 <= U(w)) for w in a) = L.conjD2(L.conjD2(L.conjD2(h0)))
    for k in nat:
        for i in nat:
            for j in nat:
                t = (real(i) - real(j)) / (real(k) + 1)
                s1: has_cond_expect(M, M, P, F, lambda w: (t * t) * (X(w) * X(w)), lambda w: (t * t) * U(w)) = L.cond_expect_scale(hU, c=t * t)
                s2: has_cond_expect(M, M, P, F, lambda w: (2 * t) * (X(w) * Z(w)), lambda w: (2 * t) * W(w)) = L.cond_expect_scale(hW, c=2 * t)
                s3: has_cond_expect(M, M, P, F, lambda w: (t * t) * (X(w) * X(w)) + (2 * t) * (X(w) * Z(w)), lambda w: (t * t) * U(w) + (2 * t) * W(w)) = L.cond_expect_add(s1, s2)
                s4: has_cond_expect(M, M, P, F, lambda w: ((t * t) * (X(w) * X(w)) + (2 * t) * (X(w) * Z(w))) + Z(w) * Z(w), lambda w: ((t * t) * U(w) + (2 * t) * W(w)) + V(w)) = L.cond_expect_add(s3, hV)
                for w in a:
                    sq: 0 <= (t * X(w) + Z(w)) * (t * X(w) + Z(w)) = L.real_le_square
                    e: (t * X(w) + Z(w)) * (t * X(w) + Z(w)) == ((t * t) * (X(w) * X(w)) + (2 * t) * (X(w) * Z(w))) + Z(w) * Z(w) = by(ring)
                    le: 0 <= ((t * t) * (X(w) * X(w)) + (2 * t) * (X(w) * Z(w))) + Z(w) * Z(w) = linarith(sq, e)
                mono: any((N in F) and (N in M) and (P(N) == 0) and all(implies(~(w in N), 0 <= ((t * t) * U(w) + (2 * t) * W(w)) + V(w)) for w in a) for N in sets) = L.cond_expect_mono(zc, s4, le)
                N1, h1 = choose(mono)
                f1: N1 in F = L.conjD1(h1)
                z1: P(N1) == 0 = L.conjD1(L.conjD2(L.conjD2(h1)))
                o1: all(implies(~(w in N1), 0 <= ((t * t) * U(w) + (2 * t) * W(w)) + V(w)) for w in a) = L.conjD2(L.conjD2(L.conjD2(h1)))
                for w in a:
                    if ~(w in N1):
                        off: ~(w in N1)
                        v: 0 <= ((t * t) * U(w) + (2 * t) * W(w)) + V(w) = by(o1, off)
                        e2: ((t * t) * U(w) + (2 * t) * W(w)) + V(w) == t * t * U(w) + 2 * t * W(w) + V(w) = by(ring)
                        v2: 0 <= t * t * U(w) + 2 * t * W(w) + V(w) = linarith(v, e2)
                    i9: implies(~(w in N1), 0 <= ((real(i) - real(j)) / (real(k) + 1)) * ((real(i) - real(j)) / (real(k) + 1)) * U(w) + 2 * ((real(i) - real(j)) / (real(k) + 1)) * W(w) + V(w)) = auto
                all9: (N1 in F) and (P(N1) == 0) and all(implies(~(w in N1), 0 <= ((real(i) - real(j)) / (real(k) + 1)) * ((real(i) - real(j)) / (real(k) + 1)) * U(w) + 2 * ((real(i) - real(j)) / (real(k) + 1)) * W(w) + V(w)) for w in a) = by(auto, f1, z1, i9)
                each_j: any((N in F) and (P(N) == 0) and all(implies(~(w in N), 0 <= ((real(i) - real(j)) / (real(k) + 1)) * ((real(i) - real(j)) / (real(k) + 1)) * U(w) + 2 * ((real(i) - real(j)) / (real(k) + 1)) * W(w) + V(w)) for w in a) for N in sets) = by(all9, witness=N1)
            over_j: any((N in F) and (P(N) == 0) and all(implies(~(w in N), all(0 <= ((real(i) - real(j)) / (real(k) + 1)) * ((real(i) - real(j)) / (real(k) + 1)) * U(w) + 2 * ((real(i) - real(j)) / (real(k) + 1)) * W(w) + V(w) for j in nat)) for w in a) for N in sets) = L.cexp_union(sp, s, sub, each_j)
        over_i: any((N in F) and (P(N) == 0) and all(implies(~(w in N), all(all(0 <= ((real(i) - real(j)) / (real(k) + 1)) * ((real(i) - real(j)) / (real(k) + 1)) * U(w) + 2 * ((real(i) - real(j)) / (real(k) + 1)) * W(w) + V(w) for j in nat) for i in nat)) for w in a) for N in sets) = L.cexp_union(sp, s, sub, over_j)
    over_k: any((N in F) and (P(N) == 0) and all(implies(~(w in N), all(all(all(0 <= ((real(i) - real(j)) / (real(k) + 1)) * ((real(i) - real(j)) / (real(k) + 1)) * U(w) + 2 * ((real(i) - real(j)) / (real(k) + 1)) * W(w) + V(w) for j in nat) for i in nat) for k in nat)) for w in a) for N in sets) = L.cexp_union(sp, s, sub, over_i)
    N2, h2 = choose(over_k)
    f2: N2 in F = L.conjD1(h2)
    z2: P(N2) == 0 = L.conjD1(L.conjD2(h2))
    o2: all(implies(~(w in N2), all(all(all(0 <= ((real(i) - real(j)) / (real(k) + 1)) * ((real(i) - real(j)) / (real(k) + 1)) * U(w) + 2 * ((real(i) - real(j)) / (real(k) + 1)) * W(w) + V(w) for j in nat) for i in nat) for k in nat)) for w in a) = L.conjD2(L.conjD2(h2))
    e0: any((N in F) and (P(N) == 0) and all(implies(~(w in N), ~(w in N0)) for w in a) for N in sets) = L.cexp_off_set_mem(f0, z0)
    e2: any((N in F) and (P(N) == 0) and all(implies(~(w in N), ~(w in N2)) for w in a) for N in sets) = L.cexp_off_set_mem(f2, z2)
    un: any((N in F) and (P(N) == 0) and all(implies(~(w in N), ~(w in N0) and ~(w in N2)) for w in a) for N in sets) = L.cexp_both(sp, s, sub, e0, e2)
    N, hN = choose(un)
    nF: N in F = L.conjD1(hN)
    nz: P(N) == 0 = L.conjD1(L.conjD2(hN))
    off_: all(implies(~(w in N), ~(w in N0) and ~(w in N2)) for w in a) = L.conjD2(L.conjD2(hN))
    for w in a:
        if ~(w in N):
            on: ~(w in N)
            two: ~(w in N0) and ~(w in N2) = by(off_, on)
            t0: ~(w in N0) = L.conjD1(two)
            t2: ~(w in N2) = L.conjD2(two)
            up: 0 <= U(w) = by(o0, t0)
            gr: all(all(all(0 <= ((real(i) - real(j)) / (real(k) + 1)) * ((real(i) - real(j)) / (real(k) + 1)) * U(w) + 2 * ((real(i) - real(j)) / (real(k) + 1)) * W(w) + V(w) for j in nat) for i in nat) for k in nat) = by(o2, t2)
            res: W(w) * W(w) <= U(w) * V(w) = L.cexp_quad(up, gr)
        fin: implies(~(w in N), W(w) * W(w) <= U(w) * V(w)) = auto
    all3: (N in F) and (P(N) == 0) and all(implies(~(w in N), W(w) * W(w) <= U(w) * V(w)) for w in a) = by(auto, nF, nz, fin)
    return by(all3, witness=N)

@theorem(theory='cond_expectation')
def cexp_grid_null(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], Q: Fn[real, Fn[a, bool]]):
    "If Q(t) holds a.e. for every t, then a.e. it holds for all grid points t at once."
    sp, s, sub, h = given(prob_space(M, P), sigma_algebra(F), all(implies(A in F, A in M) for A in sets),
        all(any((N in F) and (P(N) == 0) and all(implies(~(w in N), Q(t)(w)) for w in a) for N in sets) for t in real))
    show(any((N in F) and (P(N) == 0) and all(implies(~(w in N), all(all(all(Q((real(i) - real(j)) / (real(k) + 1))(w) for j in nat) for i in nat) for k in nat)) for w in a) for N in sets))
    for k in nat:
        for i in nat:
            for j in nat:
                each_j: any((N in F) and (P(N) == 0) and all(implies(~(w in N), Q((real(i) - real(j)) / (real(k) + 1))(w)) for w in a) for N in sets) = by(h)
            over_j: any((N in F) and (P(N) == 0) and all(implies(~(w in N), all(Q((real(i) - real(j)) / (real(k) + 1))(w) for j in nat)) for w in a) for N in sets) = L.cexp_union(sp, s, sub, each_j)
        over_i: any((N in F) and (P(N) == 0) and all(implies(~(w in N), all(all(Q((real(i) - real(j)) / (real(k) + 1))(w) for j in nat) for i in nat)) for w in a) for N in sets) = L.cexp_union(sp, s, sub, over_j)
    return L.cexp_union(sp, s, sub, over_i)

@theorem(theory='cond_expectation')
def cexp_grid_cont(g: Fn[real, real], x: real, lo: real, hi: real, c: real):
    "A bound that holds at the grid points next to x holds at x, if the function is continuous there."
    h, a1, a2, grid = given(real_continuous(g, atreal(x)), lo <= x, x < hi,
        all(all(all(implies(lo < (real(i) - real(j)) / (real(k) + 1), implies((real(i) - real(j)) / (real(k) + 1) < hi,
            c <= g((real(i) - real(j)) / (real(k) + 1)))) for j in nat) for i in nat) for k in nat))
    show(c <= g(x))
    if ~(c <= g(x)):
        n: ~(c <= g(x))
        e0: 0 < c - g(x) = linarith(n)
        cont: all(implies(0 < e, any((0 < d) and all(implies(abs(x1 - x) < d, abs(g(x1) - g(x)) < e) for x1 in real) for d in real)) for e in real) = by(L.real_continuous_atreal1, h)
        ex: any((0 < d) and all(implies(abs(x1 - x) < d, abs(g(x1) - g(x)) < c - g(x)) for x1 in real) for d in real) = by(cont, e0)
        d, hd = choose(ex)
        d0: 0 < d = L.conjD1(hd)
        near: all(implies(abs(x1 - x) < d, abs(g(x1) - g(x)) < c - g(x)) for x1 in real) = L.conjD2(hd)
        r = min(d, hi - x)
        hx: 0 < hi - x = linarith(a2)
        r0: 0 < r = L.real_lt_min(L.conjI(d0, hx))
        rr: r <= min(d, hi - x) = auto
        rb: r <= d and r <= hi - x = by(L.real_le_min, rr)
        rd: r <= d = L.conjD1(rb)
        rh: r <= hi - x = L.conjD2(rb)
        one0: real(0) < 1 = linarith
        two: real(0) < 2 = linarith
        r2: 0 < r / 2 = L.real_lt_div(r0, two)
        sm: any(1 / (real(k) + 1) < r / 2 for k in nat) = L.cexp_small(r2)
        k, hk = choose(sm)
        dn = L.cexp_dense(y=x + r / 2, k=k)
        i, hi_ = choose(dn)
        j, hj = choose(hi_)
        t = (real(i) - real(j)) / (real(k) + 1)
        nb: -(1 / (real(k) + 1)) <= t - (x + r / 2) and t - (x + r / 2) <= 1 / (real(k) + 1) = by(L.real_abs_bounds, hj)
        half: r / 2 + r / 2 == r = by(ring)
        nl = L.conjD1(nb)
        nu = L.conjD2(nb)
        t1: x < t = linarith(nl, hk)
        t2: t < x + r = linarith(nu, hk, half)
        tl: lo < t = linarith(a1, t1)
        th: t < hi = linarith(t2, rh)
        cg: c <= g(t) = by(grid, tl, th)
        pos: 0 <= t - x = linarith(t1)
        ab: abs(t - x) == t - x = L.real_abs_pos_eq(pos)
        cl: abs(t - x) < d = linarith(ab, t2, rd)
        gg: abs(g(t) - g(x)) < c - g(x) = by(near, cl)
        z = g(t) - g(x)
        zz: -abs(z) <= z and z <= abs(z) = by(L.real_abs_bounds, L.real_le_refl(x=abs(z)))
        le: g(t) - g(x) <= abs(g(t) - g(x)) = L.conjD2(zz)
        bad: False = linarith(cg, gg, le)
    return auto

@theorem(theory='cond_expectation')
def cexp_pow_back(x: real, p: real, u: real):
    h, k = given(0 <= x, p * u == 1)
    show(power(power(x, p), u) == x)
    a1: power(power(x, p), u) == power(x, p * u) = L.rpow_rpow(h)
    a2: power(x, p * u) == power(x, real(1)) = by(auto, k)
    a3: power(x, real(1)) == x = L.rpow_1
    return auto

@theorem(theory='cond_expectation')
def cexp_pow_cancel(t: real, m: real, n: real):
    h, k = given(0 < t, m + n == 0)
    show(power(t, m) * power(t, n) == 1)
    a1: power(t, m + n) == power(t, m) * power(t, n) = L.rpow_add(h)
    a2: power(t, m + n) == power(t, real(0)) = by(auto, k)
    a3: power(t, real(0)) == 1 = L.rpow_0
    return auto

@theorem(theory='cond_expectation')
def cexp_holder_term(x: real, z: real, p: real, q: real, t: real):
    "Young's inequality with a weight."
    x0, z0, p0, q0, pq, t0 = given(0 <= x, 0 <= z, 0 < p, 0 < q, 1 / p + 1 / q == 1, 0 < t)
    show(x * z <= (1 / p) * power(t, 1 / q) * power(x, p) + (1 / q) * power(t, -(1 / p)) * power(z, q))
    u = 1 / p
    v = 1 / q
    one0: real(0) < 1 = linarith
    u0: 0 < u = L.real_lt_div(one0, p0)
    v0: 0 < v = L.real_lt_div(one0, q0)
    u1: 0 <= u = linarith(u0)
    v1: 0 <= v = linarith(v0)
    tt: 0 <= t = linarith(t0)
    pu: p * u == 1 = L.real_div_lmul(L.cexp_pos_nonzero(p0))
    qv: q * v == 1 = L.real_div_lmul(L.cexp_pos_nonzero(q0))
    xp: 0 <= power(x, p) = L.rpow_pos_le(x0)
    zq: 0 <= power(z, q) = L.rpow_pos_le(z0)
    tv: 0 <= power(t, v) = L.rpow_pos_le(tt)
    tu: 0 <= power(t, -u) = L.rpow_pos_le(tt)
    X1 = power(t, v) * power(x, p)
    Y1 = power(t, -u) * power(z, q)
    X0: 0 <= X1 = L.real_le_mul(tv, xp)
    Y0: 0 <= Y1 = L.real_le_mul(tu, zq)
    ag: power(X1, u) * power(Y1, v) <= u * X1 + v * Y1 = L.agm_2(X0, Y0, u1, v1, pq)
    a1: power(X1, u) == power(power(t, v), u) * power(power(x, p), u) = L.rpow_mul
    a2: power(power(t, v), u) == power(t, v * u) = L.rpow_rpow(tt)
    a3: power(power(x, p), u) == x = L.cexp_pow_back(x0, pu)
    b1: power(Y1, v) == power(power(t, -u), v) * power(power(z, q), v) = L.rpow_mul
    b2: power(power(t, -u), v) == power(t, -u * v) = L.rpow_rpow(tt)
    b3: power(power(z, q), v) == z = L.cexp_pow_back(z0, qv)
    A1: power(X1, u) == power(t, v * u) * x = by(auto, a1, a2, a3)
    B1: power(Y1, v) == power(t, -u * v) * z = by(auto, b1, b2, b3)
    ze: v * u + -u * v == 0 = by(ring)
    c1: power(t, v * u) * power(t, -u * v) == 1 = L.cexp_pow_cancel(t0, ze)
    m1: power(X1, u) * power(Y1, v) == (power(t, v * u) * x) * (power(t, -u * v) * z) = by(auto, A1, B1)
    m2: (power(t, v * u) * x) * (power(t, -u * v) * z) == (power(t, v * u) * power(t, -u * v)) * (x * z) = by(ring)
    m3: (power(t, v * u) * power(t, -u * v)) * (x * z) == 1 * (x * z) = by(auto, c1)
    r1: u * X1 == u * power(t, v) * power(x, p) = by(ring)
    r2: v * Y1 == v * power(t, -u) * power(z, q) = by(ring)
    one: 1 * (x * z) == x * z = by(ring)
    return linarith(ag, m1, m2, m3, one, r1, r2)

@theorem(theory='cond_expectation')
def cexp_le_one(p: real, u: real):
    p1, pu, u0 = given(1 <= p, p * u == 1, 0 < u)
    show(u <= 1)
    d: 0 <= p - 1 = linarith(p1)
    u1: 0 <= u = linarith(u0)
    pr: 0 <= (p - 1) * u = L.real_le_mul(d, u1)
    e: (p - 1) * u == p * u - u = by(ring)
    return linarith(pr, e, pu)

@theorem(theory='cond_expectation')
def cexp_mink_side(t: real, x: real, p: real, u: real):
    t0, x0, pu = given(0 < t, 0 <= x, p * u == 1)
    show(power(power(t, 1 - p) * power(x, p), u) * power(t, 1 - u) == x)
    tt: 0 <= t = linarith(t0)
    a1: power(power(t, 1 - p) * power(x, p), u) == power(power(t, 1 - p), u) * power(power(x, p), u) = L.rpow_mul
    a2: power(power(t, 1 - p), u) == power(t, (1 - p) * u) = L.rpow_rpow(tt)
    a3: power(power(x, p), u) == x = L.cexp_pow_back(x0, pu)
    A: power(power(t, 1 - p) * power(x, p), u) == power(t, (1 - p) * u) * x = by(auto, a1, a2, a3)
    ex: (1 - p) * u == u - p * u = by(ring)
    ze: (1 - p) * u + (1 - u) == 0 = linarith(ex, pu)
    c1: power(t, (1 - p) * u) * power(t, 1 - u) == 1 = L.cexp_pow_cancel(t0, ze)
    m1: power(power(t, 1 - p) * power(x, p), u) * power(t, 1 - u) == (power(t, (1 - p) * u) * x) * power(t, 1 - u) = by(auto, A)
    m2: (power(t, (1 - p) * u) * x) * power(t, 1 - u) == (power(t, (1 - p) * u) * power(t, 1 - u)) * x = by(ring)
    m3: (power(t, (1 - p) * u) * power(t, 1 - u)) * x == 1 * x = by(auto, c1)
    one: 1 * x == x = by(ring)
    return linarith(m1, m2, m3, one)

@theorem(theory='cond_expectation')
def cexp_mink_term(x: real, y: real, p: real, t: real):
    "Convexity of the p-th power, with a weight."
    x0, y0, p1, t0, t1 = given(0 <= x, 0 <= y, 1 <= p, 0 < t, t < 1)
    show(power(x + y, p) <= power(t, 1 - p) * power(x, p) + power(1 - t, 1 - p) * power(y, p))
    u = 1 / p
    v = 1 - 1 / p
    p0: 0 < p = linarith(p1)
    one0: real(0) < 1 = linarith
    u0: 0 < u = L.real_lt_div(one0, p0)
    pu: p * u == 1 = L.real_div_lmul(L.cexp_pos_nonzero(p0))
    ule: u <= 1 = L.cexp_le_one(p1, pu, u0)
    u1: 0 <= u = linarith(u0)
    v1: 0 <= v = linarith(ule)
    uv: u + v == 1 = by(ring)
    s = 1 - t
    s0: 0 < s = linarith(t1)
    a = power(t, 1 - p) * power(x, p)
    c = power(s, 1 - p) * power(y, p)
    tt: 0 <= t = linarith(t0)
    ss: 0 <= s = linarith(s0)
    ap: 0 <= power(t, 1 - p) = L.rpow_pos_le(tt)
    cp: 0 <= power(s, 1 - p) = L.rpow_pos_le(ss)
    xp: 0 <= power(x, p) = L.rpow_pos_le(x0)
    yp: 0 <= power(y, p) = L.rpow_pos_le(y0)
    a0: 0 <= a = L.real_le_mul(ap, xp)
    c0: 0 <= c = L.real_le_mul(cp, yp)
    ho: power(a, u) * power(t, v) + power(c, u) * power(s, v) <= power(a + c, u) * power(t + s, v) = L.rpow_hoelder2(a0, tt, c0, ss, u1, v1, uv)
    l1: power(a, u) * power(t, v) == x = L.cexp_mink_side(t0, x0, pu)
    l2: power(c, u) * power(s, v) == y = L.cexp_mink_side(s0, y0, pu)
    ts: t + s == 1 = by(ring)
    r1: power(t + s, v) == power(real(1), v) = by(auto, ts)
    r2: power(real(1), v) == 1 = L.rpow_one
    r3: power(a + c, u) * power(t + s, v) == power(a + c, u) * 1 = by(auto, r1, r2)
    r4: power(a + c, u) * 1 == power(a + c, u) = by(ring)
    sm: x + y <= power(a + c, u) = linarith(ho, l1, l2, r3, r4)
    xy: 0 <= x + y = linarith(x0, y0)
    pp: 0 <= p = linarith(p1)
    mo: power(x + y, p) <= power(power(a + c, u), p) = L.rpow_le2(xy, sm, pp)
    ac: 0 <= a + c = linarith(a0, c0)
    up: u * p == p * u = by(ring)
    up1: u * p == 1 = linarith(up, pu)
    back: power(power(a + c, u), p) == a + c = L.cexp_pow_back(ac, up1)
    return linarith(mo, back)

@theorem(theory='cond_expectation')
def cexp_frac_one(c: real, x: real, y: real, d: real, e: real):
    h, k, l = given(x == y / d, (y / d) * d == y, d * e == c)
    show(x * c == y * e)
    a1: x * c == (y / d) * c = by(auto, h)
    a2: (y / d) * c == (y / d) * (d * e) = by(auto, l)
    a3: (y / d) * (d * e) == ((y / d) * d) * e = by(ring)
    a4: ((y / d) * d) * e == y * e = by(auto, k)
    return linarith(a1, a2, a3, a4)

@theorem(theory='cond_expectation')
def cexp_holder_opt(a: real, b: real, u: real, v: real):
    a0, b0, uv = given(0 < a, 0 < b, u + v == 1)
    show(u * power(b / a, v) * a + v * power(b / a, -u) * b == power(a, u) * power(b, v))
    aa: 0 <= a = linarith(a0)
    bb: 0 <= b = linarith(b0)
    d1: power(b / a, v) == power(b, v) / power(a, v) = L.rpow_div
    d2: power(b / a, u) == power(b, u) / power(a, u) = L.rpow_div
    n1: power(b / a, -u) == real_inverse(power(b / a, u)) = L.rpow_neg
    e1: power(a, u + v) == power(a, u) * power(a, v) = L.rpow_add(a0)
    e2: power(a, u + v) == power(a, real(1)) = by(auto, uv)
    e3: power(a, real(1)) == a = L.rpow_1
    pa: power(a, u) * power(a, v) == a = by(auto, e1, e2, e3)
    f1: power(b, u + v) == power(b, u) * power(b, v) = L.rpow_add(b0)
    f2: power(b, u + v) == power(b, real(1)) = by(auto, uv)
    f3: power(b, real(1)) == b = L.rpow_1
    pb: power(b, u) * power(b, v) == b = by(auto, f1, f2, f3)
    au: 0 < power(a, u) = L.rpow_pos_lt(a0)
    av: 0 < power(a, v) = L.rpow_pos_lt(a0)
    bu: 0 < power(b, u) = L.rpow_pos_lt(b0)
    nav: ~(power(a, v) == 0) = L.cexp_pos_nonzero(av)
    nau: ~(power(a, u) == 0) = L.cexp_pos_nonzero(au)
    nbu: ~(power(b, u) == 0) = L.cexp_pos_nonzero(bu)
    m1: (power(b, v) / power(a, v)) * power(a, v) == power(b, v) = L.real_div_rmul(nav)
    pa2: power(a, v) * power(a, u) == power(a, u) * power(a, v) = by(ring)
    pa3: power(a, v) * power(a, u) == a = linarith(pa, pa2)
    t1: power(b / a, v) * a == power(b, v) * power(a, u) = L.cexp_frac_one(d1, m1, pa3, c=a)
    x = b / a
    x0: 0 < x = L.real_lt_div(b0, a0)
    ze: -u + u == 0 = by(ring)
    cn: power(x, -u) * power(x, u) == 1 = L.cexp_pow_cancel(x0, ze)
    m2: (power(b, u) / power(a, u)) * power(a, u) == power(b, u) = L.real_div_rmul(nau)
    q1: power(x, u) * power(a, u) == power(b, u) = by(auto, d2, m2)
    q2: power(x, -u) * power(b, u) == power(x, -u) * (power(x, u) * power(a, u)) = by(auto, q1)
    q3: power(x, -u) * (power(x, u) * power(a, u)) == (power(x, -u) * power(x, u)) * power(a, u) = by(ring)
    q4: (power(x, -u) * power(x, u)) * power(a, u) == 1 * power(a, u) = by(auto, cn)
    q5: 1 * power(a, u) == power(a, u) = by(ring)
    q6: power(x, -u) * power(b, u) == power(a, u) = linarith(q2, q3, q4, q5)
    w1: power(x, -u) * b == power(x, -u) * (power(b, u) * power(b, v)) = by(auto, pb)
    w2: power(x, -u) * (power(b, u) * power(b, v)) == (power(x, -u) * power(b, u)) * power(b, v) = by(ring)
    w3: (power(x, -u) * power(b, u)) * power(b, v) == power(a, u) * power(b, v) = by(auto, q6)
    t2: power(b / a, -u) * b == power(a, u) * power(b, v) = linarith(w1, w2, w3)
    s1: u * power(b / a, v) * a == u * (power(b / a, v) * a) = by(ring)
    s2: v * power(b / a, -u) * b == v * (power(b / a, -u) * b) = by(ring)
    s3: u * (power(b / a, v) * a) == u * (power(b, v) * power(a, u)) = by(auto, t1)
    s4: v * (power(b / a, -u) * b) == v * (power(a, u) * power(b, v)) = by(auto, t2)
    s5: u * (power(b, v) * power(a, u)) + v * (power(a, u) * power(b, v)) == (u + v) * (power(a, u) * power(b, v)) = by(ring)
    s6: (u + v) * (power(a, u) * power(b, v)) == 1 * (power(a, u) * power(b, v)) = by(auto, uv)
    s7: 1 * (power(a, u) * power(b, v)) == power(a, u) * power(b, v) = by(ring)
    return linarith(s1, s2, s3, s4, s5, s6, s7)

@theorem(theory='cond_expectation')
def cexp_holder_point(A: real, B: real, W: real, u: real, v: real):
    "A number below all the tangent planes of the weighted geometric mean is below it."
    A0, B0, u0, v0, uv, grid = given(0 <= A, 0 <= B, 0 < u, 0 < v, u + v == 1, all(all(all(implies(0 < ((real(i) - real(j)) / (real(k) + 1)), W <= u * power(((real(i) - real(j)) / (real(k) + 1)), v) * A + v * power(((real(i) - real(j)) / (real(k) + 1)), -u) * B) for j in nat) for i in nat) for k in nat))
    show(W <= power(A, u) * power(B, v))
    u1: 0 <= u = linarith(u0)
    v1: 0 <= v = linarith(v0)
    for e in real:
        if 0 < e:
            e0: 0 < e
            a = A + e
            b = B + e
            a0: 0 < a = linarith(A0, e0)
            b0: 0 < b = linarith(B0, e0)
            x = b / a
            x0: 0 < x = L.real_lt_div(b0, a0)
            imp1: implies(x == 0, 0 <= v) = auto
            imp2: implies(x == 0, 0 <= -u) = by(auto, x0)
            c1: real_continuous(lambda t: power(t, v), atreal(x)) = L.real_continuous_at_rpow(imp1)
            c2: real_continuous(lambda t: power(t, -u), atreal(x)) = L.real_continuous_at_rpow(imp2)
            d1: real_continuous(lambda t: u * power(t, v), atreal(x)) = L.real_continuous_lmul(c1, c=u)
            d2: real_continuous(lambda t: v * power(t, -u), atreal(x)) = L.real_continuous_lmul(c2, c=v)
            f1: real_continuous(lambda t: u * power(t, v) * a, atreal(x)) = L.real_continuous_rmul(d1, c=a)
            f2: real_continuous(lambda t: v * power(t, -u) * b, atreal(x)) = L.real_continuous_rmul(d2, c=b)
            cont: real_continuous(lambda t: u * power(t, v) * a + v * power(t, -u) * b, atreal(x)) = L.real_continuous_add(f1, f2)
            for k in nat:
                for i in nat:
                    for j in nat:
                        t = (real(i) - real(j)) / (real(k) + 1)
                        if 0 < t:
                            t0: 0 < t
                            if t < x + 1:
                                g1: W <= u * power(t, v) * A + v * power(t, -u) * B = by(grid, t0)
                                tt: 0 <= t = linarith(t0)
                                pv: 0 <= power(t, v) = L.rpow_pos_le(tt)
                                pu: 0 <= power(t, -u) = L.rpow_pos_le(tt)
                                k1: 0 <= u * power(t, v) = L.real_le_mul(u1, pv)
                                k2: 0 <= v * power(t, -u) = L.real_le_mul(v1, pu)
                                Aa: A <= a = linarith(e0)
                                Bb: B <= b = linarith(e0)
                                r1: u * power(t, v) <= u * power(t, v) = auto
                                r2: v * power(t, -u) <= v * power(t, -u) = auto
                                m1: u * power(t, v) * A <= u * power(t, v) * a = L.cexp_mul_le(k1, r1, A0, Aa)
                                m2: v * power(t, -u) * B <= v * power(t, -u) * b = L.cexp_mul_le(k2, r2, B0, Bb)
                                res: W <= u * power(t, v) * a + v * power(t, -u) * b = linarith(g1, m1, m2)
                            i2: implies(t < x + 1, W <= u * power(t, v) * a + v * power(t, -u) * b) = auto
                        i1: implies(0 < t, implies(t < x + 1, W <= u * power(t, v) * a + v * power(t, -u) * b)) = auto
            lo: real(0) <= x = linarith(x0)
            hi: x < x + 1 = linarith
            res1: W <= u * power(x, v) * a + v * power(x, -u) * b = L.cexp_grid_cont(cont, lo, hi, i1, g=lambda t: u * power(t, v) * a + v * power(t, -u) * b, c=W)
            opt: u * power(x, v) * a + v * power(x, -u) * b == power(a, u) * power(b, v) = L.cexp_holder_opt(a0, b0, uv)
            res2: W <= power(A + e, u) * power(B + e, v) = linarith(res1, opt)
        ie: implies(0 < e, W <= power(A + e, u) * power(B + e, v)) = auto
    t1: tendsto_real(lambda e: A + e, A + 0, atreal(0)) = L.reallim_add(L.reallim_const(a=A, net=atreal(0)), L.reallim_atreal_id(a=0))
    t2: tendsto_real(lambda e: B + e, B + 0, atreal(0)) = L.reallim_add(L.reallim_const(a=B, net=atreal(0)), L.reallim_atreal_id(a=0))
    z1: implies(A + 0 == 0, 0 <= u) = by(auto, u1)
    z2: implies(B + 0 == 0, 0 <= v) = by(auto, v1)
    p1: tendsto_real(lambda e: power(A + e, u), power(A + 0, u), atreal(0)) = L.reallim_rpow(t1, z1)
    p2: tendsto_real(lambda e: power(B + e, v), power(B + 0, v), atreal(0)) = L.reallim_rpow(t2, z2)
    pm: tendsto_real(lambda e: power(A + e, u) * power(B + e, v), power(A + 0, u) * power(B + 0, v), atreal(0)) = L.reallim_mul(p1, p2)
    hc: real_continuous(lambda e: power(A + e, u) * power(B + e, v), atreal(0)) = by(L.real_continuous_atreal, pm)
    for k in nat:
        for i in nat:
            for j in nat:
                t = (real(i) - real(j)) / (real(k) + 1)
                if 0 < t:
                    t0: 0 < t
                    q: W <= power(A + t, u) * power(B + t, v) = by(ie, t0)
                j1: implies(0 < t, implies(t < 1, W <= power(A + t, u) * power(B + t, v))) = auto
    lo: real(0) <= 0 = auto
    hi: real(0) < 1 = linarith
    res: W <= power(A + 0, u) * power(B + 0, v) = L.cexp_grid_cont(hc, lo, hi, j1, g=lambda t: power(A + t, u) * power(B + t, v), c=W)
    a1: A + 0 == A = by(ring)
    b1: B + 0 == B = by(ring)
    return by(res, a1, b1)

@theorem(theory='cond_expectation')
def cexp_mink_part(a: real, s: real, p: real):
    a0, s0 = given(0 < a, 0 < s)
    show(power(a / s, 1 - p) * power(a, p) == a / power(s, 1 - p))
    d: power(a / s, 1 - p) == power(a, 1 - p) / power(s, 1 - p) = L.rpow_div
    ad: power(a, (1 - p) + p) == power(a, 1 - p) * power(a, p) = L.rpow_add(a0)
    z: (1 - p) + p == 1 = by(ring)
    e3: power(a, real(1)) == a = L.rpow_1
    pa: power(a, 1 - p) * power(a, p) == a = by(auto, ad, z, e3)
    D = power(s, 1 - p)
    k1: power(a, 1 - p) / D == power(a, 1 - p) * real_inverse(D) = L.real_divide_def
    k2: (power(a, 1 - p) * power(a, p)) / D == (power(a, 1 - p) * power(a, p)) * real_inverse(D) = L.real_divide_def
    k3: (power(a, 1 - p) / D) * power(a, p) == (power(a, 1 - p) * real_inverse(D)) * power(a, p) = by(auto, k1)
    k4: (power(a, 1 - p) * real_inverse(D)) * power(a, p) == (power(a, 1 - p) * power(a, p)) * real_inverse(D) = by(ring)
    m: (power(a, 1 - p) / power(s, 1 - p)) * power(a, p) == (power(a, 1 - p) * power(a, p)) / power(s, 1 - p) = linarith(k2, k3, k4)
    m1: power(a / s, 1 - p) * power(a, p) == (power(a, 1 - p) / power(s, 1 - p)) * power(a, p) = by(auto, d)
    m2: (power(a, 1 - p) * power(a, p)) / power(s, 1 - p) == a / power(s, 1 - p) = by(auto, pa)
    return linarith(m1, m, m2)

@theorem(theory='cond_expectation')
def cexp_mink_opt(a: real, b: real, p: real):
    a0, b0, p0 = given(0 < a, 0 < b, 0 < p)
    show(power(a / (a + b), 1 - p) * power(a, p) + power(1 - a / (a + b), 1 - p) * power(b, p) == power(a + b, p))
    s = a + b
    s0: 0 < s = linarith(a0, b0)
    sn: ~(s == 0) = L.cexp_pos_nonzero(s0)
    ms: (a / s) * s == a = L.real_div_rmul(sn)
    one: s / s == 1 = L.real_div_refl(sn)
    i1: a / s == a * real_inverse(s) = L.real_divide_def
    i2: b / s == b * real_inverse(s) = L.real_divide_def
    i3: s / s == s * real_inverse(s) = L.real_divide_def
    i4: s * real_inverse(s) == a * real_inverse(s) + b * real_inverse(s) = by(ring)
    la: 1 - a / s == b / s = linarith(i1, i2, i3, i4, one)
    t1: power(a / s, 1 - p) * power(a, p) == a / power(s, 1 - p) = L.cexp_mink_part(a0, s0)
    t2: power(b / s, 1 - p) * power(b, p) == b / power(s, 1 - p) = L.cexp_mink_part(b0, s0)
    t2b: power(1 - a / s, 1 - p) * power(b, p) == b / power(s, 1 - p) = by(auto, la, t2)
    D = power(s, 1 - p)
    j1: a / D == a * real_inverse(D) = L.real_divide_def
    j2: b / D == b * real_inverse(D) = L.real_divide_def
    j3: s / D == s * real_inverse(D) = L.real_divide_def
    j4: s * real_inverse(D) == a * real_inverse(D) + b * real_inverse(D) = by(ring)
    ad: a / power(s, 1 - p) + b / power(s, 1 - p) == s / power(s, 1 - p) = linarith(j1, j2, j3, j4)
    e1: power(s, 1 - (1 - p)) == power(s, real(1)) / power(s, 1 - p) = L.rpow_sub(s0)
    e2: 1 - (1 - p) == p = by(ring)
    e3: power(s, real(1)) == s = L.rpow_1
    e4: power(s, p) == s / power(s, 1 - p) = by(auto, e1, e2, e3)
    return linarith(t1, t2b, ad, e4)

@theorem(theory='cond_expectation')
def cexp_mink_point(A: real, B: real, C: real, p: real):
    "A number below all the weighted sums of the p-th powers is below the p-th power of the sum of the roots."
    A0, B0, p1, grid = given(0 <= A, 0 <= B, 1 <= p, all(all(all(implies(0 < ((real(i) - real(j)) / (real(k) + 1)), implies(((real(i) - real(j)) / (real(k) + 1)) < 1, C <= power(((real(i) - real(j)) / (real(k) + 1)), 1 - p) * A + power(1 - ((real(i) - real(j)) / (real(k) + 1)), 1 - p) * B)) for j in nat) for i in nat) for k in nat))
    show(C <= power(power(A, 1 / p) + power(B, 1 / p), p))
    u = 1 / p
    p0: 0 < p = linarith(p1)
    one0: real(0) < 1 = linarith
    u0: 0 < u = L.real_lt_div(one0, p0)
    u1: 0 <= u = linarith(u0)
    pp: 0 <= p = linarith(p0)
    pu: p * u == 1 = L.real_div_lmul(L.cexp_pos_nonzero(p0))
    cm: u * p == p * u = by(ring)
    up: u * p == 1 = linarith(cm, pu)
    for e in real:
        if 0 < e:
            e0: 0 < e
            Ae: 0 < A + e = linarith(A0, e0)
            Be: 0 < B + e = linarith(B0, e0)
            a = power(A + e, u)
            b = power(B + e, u)
            a0: 0 < a = L.rpow_pos_lt(Ae)
            b0: 0 < b = L.rpow_pos_lt(Be)
            s = a + b
            s0: 0 < s = linarith(a0, b0)
            x = a / s
            x0: 0 < x = L.real_lt_div(a0, s0)
            y0: 0 < b / s = L.real_lt_div(b0, s0)
            i1: a / s == a * real_inverse(s) = L.real_divide_def
            i2: b / s == b * real_inverse(s) = L.real_divide_def
            i3: s / s == s * real_inverse(s) = L.real_divide_def
            i4: s * real_inverse(s) == a * real_inverse(s) + b * real_inverse(s) = by(ring)
            one: s / s == 1 = L.real_div_refl(L.cexp_pos_nonzero(s0))
            x1: x < 1 = linarith(i1, i2, i3, i4, one, y0)
            y1: 0 < 1 - x = linarith(x1)
            imp1: implies(x == 0, 0 <= 1 - p) = by(auto, x0)
            c1: real_continuous(lambda t: power(t, 1 - p), atreal(x)) = L.real_continuous_at_rpow(imp1)
            l1: tendsto_real(lambda t: 1 - t, 1 - x, atreal(x)) = L.reallim_sub(L.reallim_const(a=1, net=atreal(x)), L.reallim_atreal_id(a=x))
            imp2: implies(1 - x == 0, 0 <= 1 - p) = by(auto, y1)
            l2: tendsto_real(lambda t: power(1 - t, 1 - p), power(1 - x, 1 - p), atreal(x)) = L.reallim_rpow(l1, imp2)
            c2: real_continuous(lambda t: power(1 - t, 1 - p), atreal(x)) = by(L.real_continuous_atreal, l2)
            f1: real_continuous(lambda t: power(t, 1 - p) * (A + e), atreal(x)) = L.real_continuous_rmul(c1, c=A + e)
            f2: real_continuous(lambda t: power(1 - t, 1 - p) * (B + e), atreal(x)) = L.real_continuous_rmul(c2, c=B + e)
            cont: real_continuous(lambda t: power(t, 1 - p) * (A + e) + power(1 - t, 1 - p) * (B + e), atreal(x)) = L.real_continuous_add(f1, f2)
            for k in nat:
                for i in nat:
                    for j in nat:
                        t = (real(i) - real(j)) / (real(k) + 1)
                        if 0 < t:
                            t0: 0 < t
                            if t < 1:
                                t1: t < 1
                                g1: C <= power(t, 1 - p) * A + power(1 - t, 1 - p) * B = by(grid, t0, t1)
                                tt: 0 <= t = linarith(t0)
                                ss: 0 <= 1 - t = linarith(t1)
                                k1: 0 <= power(t, 1 - p) = L.rpow_pos_le(tt)
                                k2: 0 <= power(1 - t, 1 - p) = L.rpow_pos_le(ss)
                                Aa: A <= A + e = linarith(e0)
                                Bb: B <= B + e = linarith(e0)
                                r1: power(t, 1 - p) <= power(t, 1 - p) = auto
                                r2: power(1 - t, 1 - p) <= power(1 - t, 1 - p) = auto
                                m1: power(t, 1 - p) * A <= power(t, 1 - p) * (A + e) = L.cexp_mul_le(k1, r1, A0, Aa)
                                m2: power(1 - t, 1 - p) * B <= power(1 - t, 1 - p) * (B + e) = L.cexp_mul_le(k2, r2, B0, Bb)
                                res: C <= power(t, 1 - p) * (A + e) + power(1 - t, 1 - p) * (B + e) = linarith(g1, m1, m2)
                            i2_: implies(t < 1, C <= power(t, 1 - p) * (A + e) + power(1 - t, 1 - p) * (B + e)) = auto
                        i1_: implies(0 < t, implies(t < 1, C <= power(t, 1 - p) * (A + e) + power(1 - t, 1 - p) * (B + e))) = auto
            lo: real(0) <= x = linarith(x0)
            res1: C <= power(x, 1 - p) * (A + e) + power(1 - x, 1 - p) * (B + e) = L.cexp_grid_cont(cont, lo, x1, i1_, g=lambda t: power(t, 1 - p) * (A + e) + power(1 - t, 1 - p) * (B + e), c=C)
            Ape: 0 <= A + e = linarith(Ae)
            Bpe: 0 <= B + e = linarith(Be)
            ba: power(a, p) == A + e = L.cexp_pow_back(Ape, up)
            bb: power(b, p) == B + e = L.cexp_pow_back(Bpe, up)
            opt: power(x, 1 - p) * power(a, p) + power(1 - x, 1 - p) * power(b, p) == power(s, p) = L.cexp_mink_opt(a0, b0, p0)
            opt2: power(x, 1 - p) * (A + e) + power(1 - x, 1 - p) * (B + e) == power(s, p) = by(auto, opt, ba, bb)
            res2: C <= power(power(A + e, u) + power(B + e, u), p) = linarith(res1, opt2)
        ie: implies(0 < e, C <= power(power(A + e, u) + power(B + e, u), p)) = auto
    t1: tendsto_real(lambda e: A + e, A + 0, atreal(0)) = L.reallim_add(L.reallim_const(a=A, net=atreal(0)), L.reallim_atreal_id(a=0))
    t2: tendsto_real(lambda e: B + e, B + 0, atreal(0)) = L.reallim_add(L.reallim_const(a=B, net=atreal(0)), L.reallim_atreal_id(a=0))
    z1: implies(A + 0 == 0, 0 <= u) = by(auto, u1)
    z2: implies(B + 0 == 0, 0 <= u) = by(auto, u1)
    p1_: tendsto_real(lambda e: power(A + e, u), power(A + 0, u), atreal(0)) = L.reallim_rpow(t1, z1)
    p2_: tendsto_real(lambda e: power(B + e, u), power(B + 0, u), atreal(0)) = L.reallim_rpow(t2, z2)
    ps: tendsto_real(lambda e: power(A + e, u) + power(B + e, u), power(A + 0, u) + power(B + 0, u), atreal(0)) = L.reallim_add(p1_, p2_)
    z3: implies(power(A + 0, u) + power(B + 0, u) == 0, 0 <= p) = by(auto, pp)
    pm: tendsto_real(lambda e: power(power(A + e, u) + power(B + e, u), p), power(power(A + 0, u) + power(B + 0, u), p), atreal(0)) = L.reallim_rpow(ps, z3)
    hc: real_continuous(lambda e: power(power(A + e, u) + power(B + e, u), p), atreal(0)) = by(L.real_continuous_atreal, pm)
    for k in nat:
        for i in nat:
            for j in nat:
                t = (real(i) - real(j)) / (real(k) + 1)
                if 0 < t:
                    t0: 0 < t
                    q: C <= power(power(A + t, u) + power(B + t, u), p) = by(ie, t0)
                j1: implies(0 < t, implies(t < 1, C <= power(power(A + t, u) + power(B + t, u), p))) = auto
    lo: real(0) <= 0 = auto
    res: C <= power(power(A + 0, u) + power(B + 0, u), p) = L.cexp_grid_cont(hc, lo, one0, j1, g=lambda t: power(power(A + t, u) + power(B + t, u), p), c=C)
    a1: A + 0 == A = by(ring)
    b1: B + 0 == B = by(ring)
    return by(res, a1, b1)

@theorem(theory='cond_expectation')
def cexp_mono(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real], U: Fn[a, real], V: Fn[a, real]):
    "Conditional expectation is monotone."
    h, k, le = given(has_cond_expect(M, M, P, F, X, Y), has_cond_expect(M, M, P, F, U, V), all(X(w) <= U(w) for w in a))
    show(any((N in F) and (P(N) == 0) and all(implies(~(w in N), Y(w) <= V(w)) for w in a) for N in sets))
    m: any((N in F) and (N in M) and (P(N) == 0) and all(implies(~(w in N), Y(w) <= V(w)) for w in a) for N in sets) = L.cond_expect_mono(h, k, le)
    N, hN = choose(m)
    f: N in F = L.conjD1(hN)
    z: P(N) == 0 = L.conjD1(L.conjD2(L.conjD2(hN)))
    o: all(implies(~(w in N), Y(w) <= V(w)) for w in a) = L.conjD2(L.conjD2(L.conjD2(hN)))
    all3: (N in F) and (P(N) == 0) and all(implies(~(w in N), Y(w) <= V(w)) for w in a) = by(auto, f, z, o)
    return by(all3, witness=N)

@theorem(theory='cond_expectation')
def cexp_nonneg(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real]):
    "The conditional expectation of a non-negative variable is non-negative."
    sp, h, pos = given(prob_space(M, P), has_cond_expect(M, M, P, F, X, Y), all(0 <= X(w) for w in a))
    show(any((N in F) and (P(N) == 0) and all(implies(~(w in N), 0 <= Y(w)) for w in a) for N in sets))
    pa = L.cexp_parts(sp, h)
    s = L.conjD1(pa)
    sub = L.conjD1(L.conjD2(pa))
    zc: has_cond_expect(M, M, P, F, lambda w: real(0), lambda w: real(0)) = L.cond_expect_const(sp, s, sub, c=0)
    return L.cexp_mono(zc, h, pos)

@theorem(theory='cond_expectation')
def cexp_holder(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], X: Fn[a, real], Z: Fn[a, real], A: Fn[a, real], B: Fn[a, real], W: Fn[a, real], p: real, q: real):
    "Redig, Theorem 1.5, conditional Hoelder: E(|X Z| | F) <= E(|X|^p | F)^(1/p) E(|Z|^q | F)^(1/q)."
    sp, p0, q0, pq, hA, hB, hW = given(prob_space(M, P), 0 < p, 0 < q, 1 / p + 1 / q == 1,
        has_cond_expect(M, M, P, F, lambda w: power(abs(X(w)), p), A), has_cond_expect(M, M, P, F, lambda w: power(abs(Z(w)), q), B),
        has_cond_expect(M, M, P, F, lambda w: abs(X(w) * Z(w)), W))
    show(any((N in F) and (P(N) == 0) and all(implies(~(w in N), W(w) <= power(A(w), 1 / p) * power(B(w), 1 / q)) for w in a) for N in sets))
    u = 1 / p
    v = 1 / q
    one0: real(0) < 1 = linarith
    u0: 0 < u = L.real_lt_div(one0, p0)
    v0: 0 < v = L.real_lt_div(one0, q0)
    u1: 0 <= u = linarith(u0)
    v1: 0 <= v = linarith(v0)
    pa = L.cexp_parts(sp, hA)
    s = L.conjD1(pa)
    sub = L.conjD1(L.conjD2(pa))
    for w in a:
        ax: 0 <= abs(X(w)) = L.real_abs_pos
        az: 0 <= abs(Z(w)) = L.real_abs_pos
        xp: 0 <= power(abs(X(w)), p) = L.rpow_pos_le(ax)
        zq: 0 <= power(abs(Z(w)), q) = L.rpow_pos_le(az)
    nA: any((N in F) and (P(N) == 0) and all(implies(~(w in N), 0 <= A(w)) for w in a) for N in sets) = L.cexp_nonneg(sp, hA, xp)
    nB: any((N in F) and (P(N) == 0) and all(implies(~(w in N), 0 <= B(w)) for w in a) for N in sets) = L.cexp_nonneg(sp, hB, zq)
    for t in real:
        if 0 < t:
            t0: 0 < t
            c1 = u * power(t, v)
            c2 = v * power(t, -u)
            s1: has_cond_expect(M, M, P, F, lambda w: c1 * power(abs(X(w)), p), lambda w: c1 * A(w)) = L.cond_expect_scale(hA, c=c1)
            s2: has_cond_expect(M, M, P, F, lambda w: c2 * power(abs(Z(w)), q), lambda w: c2 * B(w)) = L.cond_expect_scale(hB, c=c2)
            s3: has_cond_expect(M, M, P, F, lambda w: c1 * power(abs(X(w)), p) + c2 * power(abs(Z(w)), q), lambda w: c1 * A(w) + c2 * B(w)) = L.cond_expect_add(s1, s2)
            for w in a:
                ax2: 0 <= abs(X(w)) = L.real_abs_pos
                az2: 0 <= abs(Z(w)) = L.real_abs_pos
                yg: abs(X(w)) * abs(Z(w)) <= u * power(t, v) * power(abs(X(w)), p) + v * power(t, -u) * power(abs(Z(w)), q) = L.cexp_holder_term(ax2, az2, p0, q0, pq, t0)
                am: abs(X(w) * Z(w)) == abs(X(w)) * abs(Z(w)) = L.real_abs_mul
                le: abs(X(w) * Z(w)) <= c1 * power(abs(X(w)), p) + c2 * power(abs(Z(w)), q) = linarith(yg, am)
            mo: any((N in F) and (P(N) == 0) and all(implies(~(w in N), W(w) <= c1 * A(w) + c2 * B(w)) for w in a) for N in sets) = L.cexp_mono(hW, s3, le)
            N1, h1 = choose(mo)
            f1: N1 in F = L.conjD1(h1)
            z1: P(N1) == 0 = L.conjD1(L.conjD2(h1))
            o1: all(implies(~(w in N1), W(w) <= c1 * A(w) + c2 * B(w)) for w in a) = L.conjD2(L.conjD2(h1))
            for w in a:
                if ~(w in N1):
                    off: ~(w in N1)
                    r: W(w) <= c1 * A(w) + c2 * B(w) = by(o1, off)
                    r2: implies(0 < t, W(w) <= (1 / p) * power(t, 1 / q) * A(w) + (1 / q) * power(t, -(1 / p)) * B(w)) = by(auto, r)
                i9: implies(~(w in N1), implies(0 < t, W(w) <= (1 / p) * power(t, 1 / q) * A(w) + (1 / q) * power(t, -(1 / p)) * B(w))) = auto
            a9: (N1 in F) and (P(N1) == 0) and all(implies(~(w in N1), implies(0 < t, W(w) <= (1 / p) * power(t, 1 / q) * A(w) + (1 / q) * power(t, -(1 / p)) * B(w))) for w in a) = by(auto, f1, z1, i9)
            g1: any((N in F) and (P(N) == 0) and all(implies(~(w in N), implies(0 < t, W(w) <= (1 / p) * power(t, 1 / q) * A(w) + (1 / q) * power(t, -(1 / p)) * B(w))) for w in a) for N in sets) = by(a9, witness=N1)
        else:
            nt: ~(0 < t)
            N2, h2 = choose(nA)
            f2: N2 in F = L.conjD1(h2)
            z2: P(N2) == 0 = L.conjD1(L.conjD2(h2))
            for w in a:
                i8: implies(~(w in N2), implies(0 < t, W(w) <= (1 / p) * power(t, 1 / q) * A(w) + (1 / q) * power(t, -(1 / p)) * B(w))) = by(auto, nt)
            a8: (N2 in F) and (P(N2) == 0) and all(implies(~(w in N2), implies(0 < t, W(w) <= (1 / p) * power(t, 1 / q) * A(w) + (1 / q) * power(t, -(1 / p)) * B(w))) for w in a) = by(auto, f2, z2, i8)
            g2: any((N in F) and (P(N) == 0) and all(implies(~(w in N), implies(0 < t, W(w) <= (1 / p) * power(t, 1 / q) * A(w) + (1 / q) * power(t, -(1 / p)) * B(w))) for w in a) for N in sets) = by(a8, witness=N2)
        each: any((N in F) and (P(N) == 0) and all(implies(~(w in N), implies(0 < t, W(w) <= (1 / p) * power(t, 1 / q) * A(w) + (1 / q) * power(t, -(1 / p)) * B(w))) for w in a) for N in sets) = by(auto, g1, g2)
    gr: any((N in F) and (P(N) == 0) and all(implies(~(w in N), all(all(all(implies(0 < ((real(i) - real(j)) / (real(k) + 1)), W(w) <= (1 / p) * power(((real(i) - real(j)) / (real(k) + 1)), 1 / q) * A(w) + (1 / q) * power(((real(i) - real(j)) / (real(k) + 1)), -(1 / p)) * B(w)) for j in nat) for i in nat) for k in nat)) for w in a) for N in sets) = L.cexp_grid_null(sp, s, sub, each, Q=lambda t, w: implies(0 < t, W(w) <= (1 / p) * power(t, 1 / q) * A(w) + (1 / q) * power(t, -(1 / p)) * B(w)))
    both: any((N in F) and (P(N) == 0) and all(implies(~(w in N), (0 <= A(w)) and (0 <= B(w))) for w in a) for N in sets) = L.cexp_both(sp, s, sub, nA, nB)
    all2: any((N in F) and (P(N) == 0) and all(implies(~(w in N), ((0 <= A(w)) and (0 <= B(w))) and (all(all(all(implies(0 < ((real(i) - real(j)) / (real(k) + 1)), W(w) <= (1 / p) * power(((real(i) - real(j)) / (real(k) + 1)), 1 / q) * A(w) + (1 / q) * power(((real(i) - real(j)) / (real(k) + 1)), -(1 / p)) * B(w)) for j in nat) for i in nat) for k in nat))) for w in a) for N in sets) = L.cexp_both(sp, s, sub, both, gr)
    N, hN = choose(all2)
    nF: N in F = L.conjD1(hN)
    nz: P(N) == 0 = L.conjD1(L.conjD2(hN))
    off_: all(implies(~(w in N), ((0 <= A(w)) and (0 <= B(w))) and (all(all(all(implies(0 < ((real(i) - real(j)) / (real(k) + 1)), W(w) <= (1 / p) * power(((real(i) - real(j)) / (real(k) + 1)), 1 / q) * A(w) + (1 / q) * power(((real(i) - real(j)) / (real(k) + 1)), -(1 / p)) * B(w)) for j in nat) for i in nat) for k in nat))) for w in a) = L.conjD2(L.conjD2(hN))
    for w in a:
        if ~(w in N):
            on: ~(w in N)
            three: ((0 <= A(w)) and (0 <= B(w))) and (all(all(all(implies(0 < ((real(i) - real(j)) / (real(k) + 1)), W(w) <= (1 / p) * power(((real(i) - real(j)) / (real(k) + 1)), 1 / q) * A(w) + (1 / q) * power(((real(i) - real(j)) / (real(k) + 1)), -(1 / p)) * B(w)) for j in nat) for i in nat) for k in nat)) = by(off_, on)
            ab: (0 <= A(w)) and (0 <= B(w)) = L.conjD1(three)
            a0w: 0 <= A(w) = L.conjD1(ab)
            b0w: 0 <= B(w) = L.conjD2(ab)
            grw: all(all(all(implies(0 < ((real(i) - real(j)) / (real(k) + 1)), W(w) <= (1 / p) * power(((real(i) - real(j)) / (real(k) + 1)), 1 / q) * A(w) + (1 / q) * power(((real(i) - real(j)) / (real(k) + 1)), -(1 / p)) * B(w)) for j in nat) for i in nat) for k in nat) = L.conjD2(three)
            res: W(w) <= power(A(w), u) * power(B(w), v) = L.cexp_holder_point(a0w, b0w, u0, v0, pq, grw)
        fin: implies(~(w in N), W(w) <= power(A(w), 1 / p) * power(B(w), 1 / q)) = auto
    all3: (N in F) and (P(N) == 0) and all(implies(~(w in N), W(w) <= power(A(w), 1 / p) * power(B(w), 1 / q)) for w in a) = by(auto, nF, nz, fin)
    return by(all3, witness=N)

@theorem(theory='cond_expectation')
def cexp_abs_add(x: real, y: real):
    show(abs(x + y) <= abs(x) + abs(y))
    bx: -abs(x) <= x and x <= abs(x) = by(L.real_abs_bounds, L.real_le_refl(x=abs(x)))
    by_: -abs(y) <= y and y <= abs(y) = by(L.real_abs_bounds, L.real_le_refl(x=abs(y)))
    xl: -abs(x) <= x = L.conjD1(bx)
    xu: x <= abs(x) = L.conjD2(bx)
    yl: -abs(y) <= y = L.conjD1(by_)
    yu: y <= abs(y) = L.conjD2(by_)
    l: -(abs(x) + abs(y)) <= x + y = linarith(xl, yl)
    u: x + y <= abs(x) + abs(y) = linarith(xu, yu)
    return by(L.real_abs_bounds, L.conjI(l, u))

@theorem(theory='cond_expectation')
def cexp_minkowski(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], X: Fn[a, real], Z: Fn[a, real], A: Fn[a, real], B: Fn[a, real], C: Fn[a, real], p: real):
    "Redig, Theorem 1.6 (1), conditional Minkowski."
    sp, p1, hA, hB, hC = given(prob_space(M, P), 1 <= p,
        has_cond_expect(M, M, P, F, lambda w: power(abs(X(w)), p), A), has_cond_expect(M, M, P, F, lambda w: power(abs(Z(w)), p), B),
        has_cond_expect(M, M, P, F, lambda w: power(abs(X(w) + Z(w)), p), C))
    show(any((N in F) and (P(N) == 0) and all(implies(~(w in N), power(C(w), 1 / p) <= power(A(w), 1 / p) + power(B(w), 1 / p)) for w in a) for N in sets))
    u = 1 / p
    p0: 0 < p = linarith(p1)
    pp: 0 <= p = linarith(p0)
    one0: real(0) < 1 = linarith
    u0: 0 < u = L.real_lt_div(one0, p0)
    u1: 0 <= u = linarith(u0)
    pu: p * u == 1 = L.real_div_lmul(L.cexp_pos_nonzero(p0))
    pa = L.cexp_parts(sp, hA)
    s = L.conjD1(pa)
    sub = L.conjD1(L.conjD2(pa))
    for w in a:
        ax: 0 <= abs(X(w)) = L.real_abs_pos
        az: 0 <= abs(Z(w)) = L.real_abs_pos
        axz: 0 <= abs(X(w) + Z(w)) = L.real_abs_pos
        xp: 0 <= power(abs(X(w)), p) = L.rpow_pos_le(ax)
        zp: 0 <= power(abs(Z(w)), p) = L.rpow_pos_le(az)
        cp: 0 <= power(abs(X(w) + Z(w)), p) = L.rpow_pos_le(axz)
    nA: any((N in F) and (P(N) == 0) and all(implies(~(w in N), 0 <= A(w)) for w in a) for N in sets) = L.cexp_nonneg(sp, hA, xp)
    nB: any((N in F) and (P(N) == 0) and all(implies(~(w in N), 0 <= B(w)) for w in a) for N in sets) = L.cexp_nonneg(sp, hB, zp)
    nC: any((N in F) and (P(N) == 0) and all(implies(~(w in N), 0 <= C(w)) for w in a) for N in sets) = L.cexp_nonneg(sp, hC, cp)
    for t in real:
        if (0 < t) and (t < 1):
            tb: (0 < t) and (t < 1)
            t0: 0 < t = L.conjD1(tb)
            t1: t < 1 = L.conjD2(tb)
            c1 = power(t, 1 - p)
            c2 = power(1 - t, 1 - p)
            s1: has_cond_expect(M, M, P, F, lambda w: c1 * power(abs(X(w)), p), lambda w: c1 * A(w)) = L.cond_expect_scale(hA, c=c1)
            s2: has_cond_expect(M, M, P, F, lambda w: c2 * power(abs(Z(w)), p), lambda w: c2 * B(w)) = L.cond_expect_scale(hB, c=c2)
            s3: has_cond_expect(M, M, P, F, lambda w: c1 * power(abs(X(w)), p) + c2 * power(abs(Z(w)), p), lambda w: c1 * A(w) + c2 * B(w)) = L.cond_expect_add(s1, s2)
            for w in a:
                ax2: 0 <= abs(X(w)) = L.real_abs_pos
                az2: 0 <= abs(Z(w)) = L.real_abs_pos
                ac2: 0 <= abs(X(w) + Z(w)) = L.real_abs_pos
                tri: abs(X(w) + Z(w)) <= abs(X(w)) + abs(Z(w)) = L.cexp_abs_add
                m1: power(abs(X(w) + Z(w)), p) <= power(abs(X(w)) + abs(Z(w)), p) = L.rpow_le2(ac2, tri, pp)
                m2: power(abs(X(w)) + abs(Z(w)), p) <= power(t, 1 - p) * power(abs(X(w)), p) + power(1 - t, 1 - p) * power(abs(Z(w)), p) = L.cexp_mink_term(ax2, az2, p1, t0, t1)
                le: power(abs(X(w) + Z(w)), p) <= c1 * power(abs(X(w)), p) + c2 * power(abs(Z(w)), p) = linarith(m1, m2)
            mo: any((N in F) and (P(N) == 0) and all(implies(~(w in N), C(w) <= c1 * A(w) + c2 * B(w)) for w in a) for N in sets) = L.cexp_mono(hC, s3, le)
            N1, h1 = choose(mo)
            f1: N1 in F = L.conjD1(h1)
            z1: P(N1) == 0 = L.conjD1(L.conjD2(h1))
            o1: all(implies(~(w in N1), C(w) <= c1 * A(w) + c2 * B(w)) for w in a) = L.conjD2(L.conjD2(h1))
            for w in a:
                if ~(w in N1):
                    off: ~(w in N1)
                    r: C(w) <= c1 * A(w) + c2 * B(w) = by(o1, off)
                    r2: implies(0 < t, implies(t < 1, C(w) <= power(t, 1 - p) * A(w) + power(1 - t, 1 - p) * B(w))) = by(auto, r)
                i9: implies(~(w in N1), implies(0 < t, implies(t < 1, C(w) <= power(t, 1 - p) * A(w) + power(1 - t, 1 - p) * B(w)))) = auto
            a9: (N1 in F) and (P(N1) == 0) and all(implies(~(w in N1), implies(0 < t, implies(t < 1, C(w) <= power(t, 1 - p) * A(w) + power(1 - t, 1 - p) * B(w)))) for w in a) = by(auto, f1, z1, i9)
            g1: any((N in F) and (P(N) == 0) and all(implies(~(w in N), implies(0 < t, implies(t < 1, C(w) <= power(t, 1 - p) * A(w) + power(1 - t, 1 - p) * B(w)))) for w in a) for N in sets) = by(a9, witness=N1)
        else:
            nt: ~((0 < t) and (t < 1))
            N2, h2 = choose(nA)
            f2: N2 in F = L.conjD1(h2)
            z2: P(N2) == 0 = L.conjD1(L.conjD2(h2))
            for w in a:
                i8: implies(~(w in N2), implies(0 < t, implies(t < 1, C(w) <= power(t, 1 - p) * A(w) + power(1 - t, 1 - p) * B(w)))) = by(auto, nt)
            a8: (N2 in F) and (P(N2) == 0) and all(implies(~(w in N2), implies(0 < t, implies(t < 1, C(w) <= power(t, 1 - p) * A(w) + power(1 - t, 1 - p) * B(w)))) for w in a) = by(auto, f2, z2, i8)
            g2: any((N in F) and (P(N) == 0) and all(implies(~(w in N), implies(0 < t, implies(t < 1, C(w) <= power(t, 1 - p) * A(w) + power(1 - t, 1 - p) * B(w)))) for w in a) for N in sets) = by(a8, witness=N2)
        each: any((N in F) and (P(N) == 0) and all(implies(~(w in N), implies(0 < t, implies(t < 1, C(w) <= power(t, 1 - p) * A(w) + power(1 - t, 1 - p) * B(w)))) for w in a) for N in sets) = by(auto, g1, g2)
    gr: any((N in F) and (P(N) == 0) and all(implies(~(w in N), all(all(all(implies(0 < ((real(i) - real(j)) / (real(k) + 1)), implies(((real(i) - real(j)) / (real(k) + 1)) < 1, C(w) <= power(((real(i) - real(j)) / (real(k) + 1)), 1 - p) * A(w) + power(1 - ((real(i) - real(j)) / (real(k) + 1)), 1 - p) * B(w))) for j in nat) for i in nat) for k in nat)) for w in a) for N in sets) = L.cexp_grid_null(sp, s, sub, each, Q=lambda t, w: implies(0 < t, implies(t < 1, C(w) <= power(t, 1 - p) * A(w) + power(1 - t, 1 - p) * B(w))))
    both: any((N in F) and (P(N) == 0) and all(implies(~(w in N), (0 <= A(w)) and (0 <= B(w))) for w in a) for N in sets) = L.cexp_both(sp, s, sub, nA, nB)
    both2: any((N in F) and (P(N) == 0) and all(implies(~(w in N), ((0 <= A(w)) and (0 <= B(w))) and (0 <= C(w))) for w in a) for N in sets) = L.cexp_both(sp, s, sub, both, nC)
    all2: any((N in F) and (P(N) == 0) and all(implies(~(w in N), (((0 <= A(w)) and (0 <= B(w))) and (0 <= C(w))) and (all(all(all(implies(0 < ((real(i) - real(j)) / (real(k) + 1)), implies(((real(i) - real(j)) / (real(k) + 1)) < 1, C(w) <= power(((real(i) - real(j)) / (real(k) + 1)), 1 - p) * A(w) + power(1 - ((real(i) - real(j)) / (real(k) + 1)), 1 - p) * B(w))) for j in nat) for i in nat) for k in nat))) for w in a) for N in sets) = L.cexp_both(sp, s, sub, both2, gr)
    N, hN = choose(all2)
    nF: N in F = L.conjD1(hN)
    nz: P(N) == 0 = L.conjD1(L.conjD2(hN))
    off_: all(implies(~(w in N), (((0 <= A(w)) and (0 <= B(w))) and (0 <= C(w))) and (all(all(all(implies(0 < ((real(i) - real(j)) / (real(k) + 1)), implies(((real(i) - real(j)) / (real(k) + 1)) < 1, C(w) <= power(((real(i) - real(j)) / (real(k) + 1)), 1 - p) * A(w) + power(1 - ((real(i) - real(j)) / (real(k) + 1)), 1 - p) * B(w))) for j in nat) for i in nat) for k in nat))) for w in a) = L.conjD2(L.conjD2(hN))
    for w in a:
        if ~(w in N):
            on: ~(w in N)
            four: (((0 <= A(w)) and (0 <= B(w))) and (0 <= C(w))) and (all(all(all(implies(0 < ((real(i) - real(j)) / (real(k) + 1)), implies(((real(i) - real(j)) / (real(k) + 1)) < 1, C(w) <= power(((real(i) - real(j)) / (real(k) + 1)), 1 - p) * A(w) + power(1 - ((real(i) - real(j)) / (real(k) + 1)), 1 - p) * B(w))) for j in nat) for i in nat) for k in nat)) = by(off_, on)
            abc: ((0 <= A(w)) and (0 <= B(w))) and (0 <= C(w)) = L.conjD1(four)
            ab: (0 <= A(w)) and (0 <= B(w)) = L.conjD1(abc)
            a0w: 0 <= A(w) = L.conjD1(ab)
            b0w: 0 <= B(w) = L.conjD2(ab)
            c0w: 0 <= C(w) = L.conjD2(abc)
            grw: all(all(all(implies(0 < ((real(i) - real(j)) / (real(k) + 1)), implies(((real(i) - real(j)) / (real(k) + 1)) < 1, C(w) <= power(((real(i) - real(j)) / (real(k) + 1)), 1 - p) * A(w) + power(1 - ((real(i) - real(j)) / (real(k) + 1)), 1 - p) * B(w))) for j in nat) for i in nat) for k in nat) = L.conjD2(four)
            res: C(w) <= power(power(A(w), u) + power(B(w), u), p) = L.cexp_mink_point(a0w, b0w, p1, grw)
            mo2: power(C(w), u) <= power(power(power(A(w), u) + power(B(w), u), p), u) = L.rpow_le2(c0w, res, u1)
            na: 0 <= power(A(w), u) = L.rpow_pos_le(a0w)
            nb: 0 <= power(B(w), u) = L.rpow_pos_le(b0w)
            ns: 0 <= power(A(w), u) + power(B(w), u) = linarith(na, nb)
            back: power(power(power(A(w), u) + power(B(w), u), p), u) == power(A(w), u) + power(B(w), u) = L.cexp_pow_back(ns, pu)
            res2: power(C(w), u) <= power(A(w), u) + power(B(w), u) = linarith(mo2, back)
        fin: implies(~(w in N), power(C(w), 1 / p) <= power(A(w), 1 / p) + power(B(w), 1 / p)) = auto
    all3: (N in F) and (P(N) == 0) and all(implies(~(w in N), power(C(w), 1 / p) <= power(A(w), 1 / p) + power(B(w), 1 / p)) for w in a) = by(auto, nF, nz, fin)
    return by(all3, witness=N)

@theorem(theory='cond_expectation')
def cexp_cells_sigma(M: Set[Set[a]], F: Set[Set[a]], B: Fn[nat, Set[a]]):
    "The events of M that no cell cuts form a sigma algebra, when the cells cover."
    sM, cell, cover, char = given(sigma_algebra(M), all(B(i) in M for i in nat), all(any(w in B(i) for i in nat) for w in a),
        all((A in F) == ((A in M) and all(all(implies(w in B(i), w in A) for w in a) or all(implies(w in B(i), ~(w in A)) for w in a) for i in nat)) for A in sets))
    show(sigma_algebra(F))
    U = {w for w in a if True}
    uM: U in M = L.event_const(sM, c=True)
    for i in nat:
        for w in a:
            m0: (w in U) == True = L.member_collect
            k: implies(w in B(i), w in U) = by(auto, m0)
        dU: all(implies(w in B(i), w in U) for w in a) or all(implies(w in B(i), ~(w in U)) for w in a) = auto
    cU: (U in F) == ((U in M) and all(all(implies(w in B(i), w in U) for w in a) or all(implies(w in B(i), ~(w in U)) for w in a) for i in nat)) = by(char)
    u: U in F = by(auto, cU, uM, dU)
    for A in sets:
        if A in F:
            hA: A in F
            cA: (A in F) == ((A in M) and all(all(implies(w in B(i), w in A) for w in a) or all(implies(w in B(i), ~(w in A)) for w in a) for i in nat)) = by(char)
            both: (A in M) and all(all(implies(w in B(i), w in A) for w in a) or all(implies(w in B(i), ~(w in A)) for w in a) for i in nat) = by(auto, cA, hA)
            am: A in M = L.conjD1(both)
            di: all(all(implies(w in B(i), w in A) for w in a) or all(implies(w in B(i), ~(w in A)) for w in a) for i in nat) = L.conjD2(both)
            C = {w for w in a if ~(w in A)}
            cm: C in M = L.event_not(sM, L.event_member(am))
            for i in nat:
                for w in a:
                    m1: (w in C) == ~(w in A) = L.member_collect
                d0: all(implies(w in B(i), w in A) for w in a) or all(implies(w in B(i), ~(w in A)) for w in a) = by(di)
                if all(implies(w in B(i), w in A) for w in a):
                    in_: all(implies(w in B(i), w in A) for w in a)
                    for w in a:
                        if w in B(i):
                            h1: w in B(i)
                            wa: w in A = by(in_, h1)
                            m1b: (w in C) == ~(w in A) = L.member_collect
                            nc: ~(w in C) = by(auto, m1b, wa)
                        k1: implies(w in B(i), ~(w in C)) = auto
                    r1: all(implies(w in B(i), w in C) for w in a) or all(implies(w in B(i), ~(w in C)) for w in a) = auto
                else:
                    no_in: ~all(implies(w in B(i), w in A) for w in a)
                    out: all(implies(w in B(i), ~(w in A)) for w in a) = by(auto, d0, no_in)
                    for w in a:
                        if w in B(i):
                            h2: w in B(i)
                            wo: ~(w in A) = by(out, h2)
                            m1b: (w in C) == ~(w in A) = L.member_collect
                            yc: w in C = by(auto, m1b, wo)
                        k2: implies(w in B(i), w in C) = auto
                    r2: all(implies(w in B(i), w in C) for w in a) or all(implies(w in B(i), ~(w in C)) for w in a) = auto
                dC: all(implies(w in B(i), w in C) for w in a) or all(implies(w in B(i), ~(w in C)) for w in a) = by(auto, r1, r2)
            cC: (C in F) == ((C in M) and all(all(implies(w in B(i), w in C) for w in a) or all(implies(w in B(i), ~(w in C)) for w in a) for i in nat)) = by(char)
            res: C in F = by(auto, cC, cm, dC)
        compl: implies(A in F, {w for w in a if ~(w in A)} in F) = auto
    for S in setseqs:
        if all(S(n) in F for n in nat):
            hS: all(S(n) in F for n in nat)
            def inS(n: nat, w: a):
                return w in S(n)

            for n in nat:
                sn: S(n) in F = hS
                cS: (S(n) in F) == ((S(n) in M) and all(all(implies(w in B(i), w in S(n)) for w in a) or all(implies(w in B(i), ~(w in S(n))) for w in a) for i in nat)) = by(char)
                both2: (S(n) in M) and all(all(implies(w in B(i), w in S(n)) for w in a) or all(implies(w in B(i), ~(w in S(n))) for w in a) for i in nat) = by(auto, cS, sn)
                sm: S(n) in M = L.conjD1(both2)
                sd: all(all(implies(w in B(i), w in S(n)) for w in a) or all(implies(w in B(i), ~(w in S(n))) for w in a) for i in nat) = L.conjD2(both2)
                ev: {w for w in a if inS(n, w)} in M = L.event_member(sm)
            V = {w for w in a if any(w in S(n) for n in nat)}
            vm: V in M = L.event_ex(sM, ev, Q=inS)
            for i in nat:
                for w in a:
                    mv: (w in V) == any(w in S(n) for n in nat) = L.member_collect
                if any(all(implies(w in B(i), w in S(n)) for w in a) for n in nat):
                    ex: any(all(implies(w in B(i), w in S(n)) for w in a) for n in nat)
                    n0, h0 = choose(ex)
                    for w in a:
                        if w in B(i):
                            bi: w in B(i)
                            s0: w in S(n0) = by(h0, bi)
                            e0: any(w in S(n) for n in nat) = by(s0, witness=n0)
                            v0: w in V = by(auto, mv, e0)
                        k3: implies(w in B(i), w in V) = auto
                    r3: all(implies(w in B(i), w in V) for w in a) or all(implies(w in B(i), ~(w in V)) for w in a) = auto
                else:
                    none: ~any(all(implies(w in B(i), w in S(n)) for w in a) for n in nat)
                    for w in a:
                        if w in B(i):
                            bi2: w in B(i)
                            if w in V:
                                iv: w in V
                                e1: any(w in S(n) for n in nat) = by(auto, mv, iv)
                                n1, h1 = choose(e1)
                                d1: all(implies(w in B(i), w in S(n1)) for w in a) or all(implies(w in B(i), ~(w in S(n1))) for w in a) = by(sd)
                                if all(implies(w in B(i), w in S(n1)) for w in a):
                                    y: all(implies(w in B(i), w in S(n1)) for w in a)
                                    e2: any(all(implies(w in B(i), w in S(n)) for w in a) for n in nat) = by(y, witness=n1)
                                    bad: False = by(auto, e2, none)
                                no: all(implies(w in B(i), ~(w in S(n1))) for w in a) = by(auto, d1, bad)
                                ni: ~(w in S(n1)) = by(no, bi2)
                                bad2: False = by(auto, ni, h1)
                            nv: ~(w in V) = auto
                        k4: implies(w in B(i), ~(w in V)) = auto
                    r4: all(implies(w in B(i), w in V) for w in a) or all(implies(w in B(i), ~(w in V)) for w in a) = auto
                dV: all(implies(w in B(i), w in V) for w in a) or all(implies(w in B(i), ~(w in V)) for w in a) = by(auto, r3, r4)
            cV: (V in F) == ((V in M) and all(all(implies(w in B(i), w in V) for w in a) or all(implies(w in B(i), ~(w in V)) for w in a) for i in nat)) = by(char)
            resV: V in F = by(auto, cV, vm, dV)
        unions: implies(all(S(n) in F for n in nat), {w for w in a if any(w in S(n) for n in nat)} in F) = auto
    return L.sigma_intro(u, compl, unions)

@theorem(theory='cond_expectation')
def cexp_abs_cell(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], C: Set[a], c: real, e: real, s: real):
    "The value of a cell, in absolute value, is below the mean of |X| on it."
    h, x, y, val = given(prob_space(M, P) and (C in M), has_expect(M, P, lambda w: X(w) if w in C else 0, c * P(C)),
        has_expect(M, P, lambda w: abs(X(w)) if w in C else 0, s), e == abs(c))
    show(e * P(C) <= s)
    sp = L.conjD1(h)
    cm = L.conjD2(h)
    p0: 0 <= P(C) = L.prob_nonneg(sp, cm)
    ny: has_expect(M, P, lambda w: -1 * (abs(X(w)) if w in C else 0), -1 * s) = L.expect_scale(y, c=-1)
    for w in a:
        ab: -abs(X(w)) <= X(w) and X(w) <= abs(X(w)) = by(L.real_abs_bounds, L.real_le_refl(x=abs(X(w))))
        al: -abs(X(w)) <= X(w) = L.conjD1(ab)
        au: X(w) <= abs(X(w)) = L.conjD2(ab)
        if w in C:
            i: w in C
            e1: (X(w) if w in C else 0) == X(w) = L.if_P(i)
            e2: (abs(X(w)) if w in C else 0) == abs(X(w)) = L.if_P(i)
            l1: -1 * (abs(X(w)) if w in C else 0) <= (X(w) if w in C else 0) = linarith(e1, e2, al)
            u1: (X(w) if w in C else 0) <= (abs(X(w)) if w in C else 0) = linarith(e1, e2, au)
        else:
            o: ~(w in C)
            f1: (X(w) if w in C else 0) == 0 = L.if_not_P(o)
            f2: (abs(X(w)) if w in C else 0) == 0 = L.if_not_P(o)
            l2: -1 * (abs(X(w)) if w in C else 0) <= (X(w) if w in C else 0) = linarith(f1, f2)
            u2: (X(w) if w in C else 0) <= (abs(X(w)) if w in C else 0) = linarith(f1, f2)
        lo: -1 * (abs(X(w)) if w in C else 0) <= (X(w) if w in C else 0) = by(auto, l1, l2)
        up: (X(w) if w in C else 0) <= (abs(X(w)) if w in C else 0) = by(auto, u1, u2)
    a1: -1 * s <= c * P(C) = L.expect_mono(ny, x, lo)
    a2: c * P(C) <= s = L.expect_mono(x, y, up)
    bb: -s <= c * P(C) and c * P(C) <= s = by(auto, a1, a2)
    ac: abs(c * P(C)) <= s = by(L.real_abs_bounds, bb)
    am: abs(c * P(C)) == abs(c) * abs(P(C)) = L.real_abs_mul
    ap: abs(P(C)) == P(C) = L.real_abs_pos_eq(p0)
    pr: abs(c * P(C)) == e * P(C) = by(auto, am, ap, val)
    return linarith(pr, ac)

@theorem(theory='cond_expectation')
def cexp_below_zero(Q: Fn[nat, bool]):
    show(~any((i < 0) and Q(i) for i in nat))
    if any((i < 0) and Q(i) for i in nat):
        h: any((i < 0) and Q(i) for i in nat)
        i0, hi = choose(h)
        l: i0 < 0 = L.conjD1(hi)
        bad: False = linarith(l)
    return auto

@theorem(theory='cond_expectation')
def cexp_cell_const(M: Set[Set[a]], P: Fn[Set[a], real], C: Set[a], Y: Fn[a, real], v: real):
    "A function that is v on an event has the expectation v P(C) there."
    h, val = given(prob_space(M, P) and (C in M), all(implies(w in C, Y(w) == v) for w in a))
    show(has_expect(M, P, lambda w: Y(w) if w in C else 0, v * P(C)))
    sp = L.conjD1(h)
    cm = L.conjD2(h)
    ind: has_expect(M, P, lambda w: real(1) if w in C else 0, P(C)) = L.expect_indicator(sp, cm)
    sc: has_expect(M, P, lambda w: v * (real(1) if w in C else 0), v * P(C)) = L.expect_scale(ind, c=v)
    for w in a:
        if w in C:
            i: w in C
            y: Y(w) == v = by(val, i)
            e1: (real(1) if w in C else 0) == 1 = L.if_P(i)
            e2: (Y(w) if w in C else 0) == Y(w) = L.if_P(i)
            m: v * (real(1) if w in C else 0) == v * 1 = by(auto, e1)
            one: v * 1 == v = by(ring)
            r1: v * (real(1) if w in C else 0) == (Y(w) if w in C else 0) = linarith(y, e2, m, one)
        else:
            o: ~(w in C)
            f1: (real(1) if w in C else 0) == 0 = L.if_not_P(o)
            f2: (Y(w) if w in C else 0) == 0 = L.if_not_P(o)
            m0: v * (real(1) if w in C else 0) == v * 0 = by(auto, f1)
            z: v * 0 == 0 = by(ring)
            r2: v * (real(1) if w in C else 0) == (Y(w) if w in C else 0) = linarith(f2, m0, z)
        eq: v * (real(1) if w in C else 0) == (Y(w) if w in C else 0) = by(auto, r1, r2)
    rf: v * P(C) == v * P(C) = auto
    return L.expect_same(sc, eq, rf, Y=lambda w: Y(w) if w in C else 0)

@theorem(theory='cond_expectation')
def cexp_split(B: Fn[nat, Set[a]], f: Fn[a, real], n: nat, w: a):
    disj = given(all(implies((w1 in B(i)) and (w1 in B(j)), i == j) for i in nat for j in nat for w1 in a))
    show((f(w) if any((i < n + 1) and (w in B(i)) for i in nat) else 0)
        == (f(w) if any((i < n) and (w in B(i)) for i in nat) else 0) + (f(w) if w in B(n) else 0))

    def old(m: nat):
        return any((i < m) and (w in B(i)) for i in nat)

    if old(n):
        iu0: old(n)
        e0: any((i < n) and (w in B(i)) for i in nat) = by(auto, iu0)
        i9, h9 = choose(e0)
        l9: i9 < n = L.conjD1(h9)
        b9: w in B(i9) = L.conjD2(h9)
        l10: i9 < n + 1 = linarith(l9)
        s9: old(n + 1) = by(L.conjI(l10, b9), witness=i9)
    up: implies(old(n), old(n + 1)) = auto
    if w in B(n):
        ib0: w in B(n)
        l11: n < n + 1 = linarith
        s8: old(n + 1) = by(L.conjI(l11, ib0), witness=n)
    atn: implies(w in B(n), old(n + 1)) = auto
    if old(n + 1):
        h7: old(n + 1)
        e7_: any((i < n + 1) and (w in B(i)) for i in nat) = by(auto, h7)
        i7, k7 = choose(e7_)
        l7: i7 < n + 1 = L.conjD1(k7)
        b7: w in B(i7) = L.conjD2(k7)
        if i7 == n:
            q7: i7 == n
            wn: w in B(n) = by(q7, b7)
            r7: old(n) or (w in B(n)) = by(auto, wn)
        else:
            ne7: ~(i7 == n)
            lt7: i7 < n = linarith(l7, ne7)
            o7: old(n) = by(L.conjI(lt7, b7), witness=i7)
            r8: old(n) or (w in B(n)) = by(auto, o7)
        r9: old(n) or (w in B(n)) = by(auto, r7, r8)
    down: implies(old(n + 1), old(n) or (w in B(n))) = auto
    if old(n):
        iu: old(n)
        if w in B(n):
            ib: w in B(n)
            e7: any((i < n) and (w in B(i)) for i in nat) = by(auto, iu)
            i2, h2 = choose(e7)
            l2: i2 < n = L.conjD1(h2)
            b2: w in B(i2) = L.conjD2(h2)
            two: (w in B(i2)) and (w in B(n)) = L.conjI(b2, ib)
            eq2: i2 == n = by(disj, two)
            bad: False = linarith(l2, eq2)
        nb_: ~(w in B(n)) = auto
        s1: old(n + 1) = by(up, iu)
        a1: (f(w) if old(n + 1) else 0) == f(w) = L.if_P(s1)
        a2: (f(w) if old(n) else 0) == f(w) = L.if_P(iu)
        a3: (f(w) if w in B(n) else 0) == 0 = L.if_not_P(nb_)
        r1: (f(w) if old(n + 1) else 0) == (f(w) if old(n) else 0) + (f(w) if w in B(n) else 0) = linarith(a1, a2, a3)
    else:
        no: ~old(n)
        b2_: (f(w) if old(n) else 0) == 0 = L.if_not_P(no)
        if w in B(n):
            ib2: w in B(n)
            s2: old(n + 1) = by(atn, ib2)
            c1: (f(w) if old(n + 1) else 0) == f(w) = L.if_P(s2)
            c2: (f(w) if w in B(n) else 0) == f(w) = L.if_P(ib2)
            r2: (f(w) if old(n + 1) else 0) == (f(w) if old(n) else 0) + (f(w) if w in B(n) else 0) = linarith(c1, c2, b2_)
        else:
            nb2: ~(w in B(n))
            s3: ~old(n + 1) = by(auto, down, no, nb2)
            d1: (f(w) if old(n + 1) else 0) == 0 = L.if_not_P(s3)
            d2_: (f(w) if w in B(n) else 0) == 0 = L.if_not_P(nb2)
            r3: (f(w) if old(n + 1) else 0) == (f(w) if old(n) else 0) + (f(w) if w in B(n) else 0) = linarith(d1, d2_, b2_)
    return auto

@theorem(theory='cond_expectation')
def cexp_part_abs(M: Set[Set[a]], P: Fn[Set[a], real], B: Fn[nat, Set[a]], X: Fn[a, real], Y: Fn[a, real], c: Fn[nat, real], n: nat):
    sp, bM, disj, val, mean, ax = given(prob_space(M, P), all(B(i) in M for i in nat),
        all(implies((w1 in B(i)) and (w1 in B(j)), i == j) for i in nat for j in nat for w1 in a),
        all(implies(w in B(i), Y(w) == c(i)) for i in nat for w in a),
        all(has_expect(M, P, lambda w: X(w) if w in B(i) else 0, c(i) * P(B(i))) for i in nat),
        any(has_expect(M, P, lambda w: abs(X(w)), s) for s in real))
    show(any(any(has_expect(M, P, lambda w: abs(Y(w)) if any((i < n) and (w in B(i)) for i in nat) else 0, r)
        and (has_expect(M, P, lambda w: abs(X(w)) if any((i < n) and (w in B(i)) for i in nat) else 0, s) and (r <= s)) for s in real) for r in real))
    match n:
        case 0:
            z0: has_expect(M, P, lambda w: real(0), 0) = L.expect_const(sp)
            for w in a:
                nb: ~any((i < 0) and (w in B(i)) for i in nat) = L.cexp_below_zero(Q=lambda i: w in B(i))
                y0e: (abs(Y(w)) if any((i < 0) and (w in B(i)) for i in nat) else 0) == 0 = L.if_not_P(nb)
                y0: real(0) == (abs(Y(w)) if any((i < 0) and (w in B(i)) for i in nat) else 0) = linarith(y0e)
                x0e: (abs(X(w)) if any((i < 0) and (w in B(i)) for i in nat) else 0) == 0 = L.if_not_P(nb)
                x0: real(0) == (abs(X(w)) if any((i < 0) and (w in B(i)) for i in nat) else 0) = linarith(x0e)
            rf: real(0) == 0 = auto
            yz: has_expect(M, P, lambda w: abs(Y(w)) if any((i < 0) and (w in B(i)) for i in nat) else 0, 0) = L.expect_same(z0, y0, rf, Y=lambda w: abs(Y(w)) if any((i < 0) and (w in B(i)) for i in nat) else 0)
            xz: has_expect(M, P, lambda w: abs(X(w)) if any((i < 0) and (w in B(i)) for i in nat) else 0, 0) = L.expect_same(z0, x0, rf, Y=lambda w: abs(X(w)) if any((i < 0) and (w in B(i)) for i in nat) else 0)
            le: real(0) <= 0 = auto
            b0: has_expect(M, P, lambda w: abs(Y(w)) if any((i < 0) and (w in B(i)) for i in nat) else 0, 0) and (has_expect(M, P, lambda w: abs(X(w)) if any((i < 0) and (w in B(i)) for i in nat) else 0, 0) and (real(0) <= 0)) = by(auto, yz, xz, le)
            b1: any(has_expect(M, P, lambda w: abs(Y(w)) if any((i < 0) and (w in B(i)) for i in nat) else 0, 0) and (has_expect(M, P, lambda w: abs(X(w)) if any((i < 0) and (w in B(i)) for i in nat) else 0, s) and (real(0) <= s)) for s in real) = by(b0, witness=real(0))
            return by(b1, witness=real(0))
        case Suc(k):
            ih = cexp_part_abs(M, P, B, X, Y, c, k)
            r, h1 = choose(ih)
            s, h2 = choose(h1)
            yk: has_expect(M, P, lambda w: abs(Y(w)) if any((i < k) and (w in B(i)) for i in nat) else 0, r) = L.conjD1(h2)
            xk: has_expect(M, P, lambda w: abs(X(w)) if any((i < k) and (w in B(i)) for i in nat) else 0, s) = L.conjD1(L.conjD2(h2))
            rs: r <= s = L.conjD2(L.conjD2(h2))
            bk: B(k) in M = bM
            for w in a:
                if w in B(k):
                    i: w in B(k)
                    y1: Y(w) == c(k) = by(val, i)
                    y2: abs(Y(w)) == abs(c(k)) = by(auto, y1)
                av: implies(w in B(k), abs(Y(w)) == abs(c(k))) = auto
            cb: prob_space(M, P) and (B(k) in M) = L.conjI(sp, bk)
            yc: has_expect(M, P, lambda w: abs(Y(w)) if w in B(k) else 0, abs(c(k)) * P(B(k))) = L.cexp_cell_const(cb, av, Y=lambda w: abs(Y(w)), v=abs(c(k)))
            sa, hsa = choose(ax)
            rx: any(has_expect(M, P, lambda w: abs(X(w)) if w in B(k) else 0, t) for t in real) = L.expect_restrict(hsa, bk)
            t, ht = choose(rx)
            mk: has_expect(M, P, lambda w: X(w) if w in B(k) else 0, c(k) * P(B(k))) = mean
            er: abs(c(k)) == abs(c(k)) = auto
            ct: abs(c(k)) * P(B(k)) <= t = L.cexp_abs_cell(cb, mk, ht, er)
            ya: has_expect(M, P, lambda w: (abs(Y(w)) if any((i < k) and (w in B(i)) for i in nat) else 0) + (abs(Y(w)) if w in B(k) else 0), r + abs(c(k)) * P(B(k))) = L.expect_add(yk, yc)
            xa: has_expect(M, P, lambda w: (abs(X(w)) if any((i < k) and (w in B(i)) for i in nat) else 0) + (abs(X(w)) if w in B(k) else 0), s + t) = L.expect_add(xk, ht)
            for w in a:
                sy: (abs(Y(w)) if any((i < k + 1) and (w in B(i)) for i in nat) else 0) == (abs(Y(w)) if any((i < k) and (w in B(i)) for i in nat) else 0) + (abs(Y(w)) if w in B(k) else 0) = L.cexp_split(disj, f=lambda w: abs(Y(w)), n=k, w=w)
                sx: (abs(X(w)) if any((i < k + 1) and (w in B(i)) for i in nat) else 0) == (abs(X(w)) if any((i < k) and (w in B(i)) for i in nat) else 0) + (abs(X(w)) if w in B(k) else 0) = L.cexp_split(disj, f=lambda w: abs(X(w)), n=k, w=w)
                ey: (abs(Y(w)) if any((i < k) and (w in B(i)) for i in nat) else 0) + (abs(Y(w)) if w in B(k) else 0) == (abs(Y(w)) if any((i < k + 1) and (w in B(i)) for i in nat) else 0) = linarith(sy)
                ex_: (abs(X(w)) if any((i < k) and (w in B(i)) for i in nat) else 0) + (abs(X(w)) if w in B(k) else 0) == (abs(X(w)) if any((i < k + 1) and (w in B(i)) for i in nat) else 0) = linarith(sx)
            r1: r + abs(c(k)) * P(B(k)) == r + abs(c(k)) * P(B(k)) = auto
            r2: s + t == s + t = auto
            yn: has_expect(M, P, lambda w: abs(Y(w)) if any((i < k + 1) and (w in B(i)) for i in nat) else 0, r + abs(c(k)) * P(B(k))) = L.expect_same(ya, ey, r1, Y=lambda w: abs(Y(w)) if any((i < k + 1) and (w in B(i)) for i in nat) else 0)
            xn: has_expect(M, P, lambda w: abs(X(w)) if any((i < k + 1) and (w in B(i)) for i in nat) else 0, s + t) = L.expect_same(xa, ex_, r2, Y=lambda w: abs(X(w)) if any((i < k + 1) and (w in B(i)) for i in nat) else 0)
            le2: r + abs(c(k)) * P(B(k)) <= s + t = linarith(rs, ct)
            c0: has_expect(M, P, lambda w: abs(Y(w)) if any((i < k + 1) and (w in B(i)) for i in nat) else 0, r + abs(c(k)) * P(B(k))) and (has_expect(M, P, lambda w: abs(X(w)) if any((i < k + 1) and (w in B(i)) for i in nat) else 0, s + t) and (r + abs(c(k)) * P(B(k)) <= s + t)) = by(auto, yn, xn, le2)
            c1: any(has_expect(M, P, lambda w: abs(Y(w)) if any((i < k + 1) and (w in B(i)) for i in nat) else 0, r + abs(c(k)) * P(B(k))) and (has_expect(M, P, lambda w: abs(X(w)) if any((i < k + 1) and (w in B(i)) for i in nat) else 0, s2) and (r + abs(c(k)) * P(B(k)) <= s2)) for s2 in real) = by(c0, witness=s + t)
            return by(c1, witness=r + abs(c(k)) * P(B(k)))

@theorem(theory='cond_expectation')
def cexp_part_event(M: Set[Set[a]], P: Fn[Set[a], real], B: Fn[nat, Set[a]], X: Fn[a, real], Y: Fn[a, real], c: Fn[nat, real], A: Set[a], n: nat):
    sp, bM, disj, val, mean, atom = given(prob_space(M, P), all(B(i) in M for i in nat),
        all(implies((w1 in B(i)) and (w1 in B(j)), i == j) for i in nat for j in nat for w1 in a),
        all(implies(w in B(i), Y(w) == c(i)) for i in nat for w in a),
        all(has_expect(M, P, lambda w: X(w) if w in B(i) else 0, c(i) * P(B(i))) for i in nat),
        all(all(implies(w in B(i), w in A) for w in a) or all(implies(w in B(i), ~(w in A)) for w in a) for i in nat))
    show(any(has_expect(M, P, lambda w: (X(w) if w in A else 0) if any((i < n) and (w in B(i)) for i in nat) else 0, r)
        and has_expect(M, P, lambda w: (Y(w) if w in A else 0) if any((i < n) and (w in B(i)) for i in nat) else 0, r) for r in real))
    match n:
        case 0:
            z0: has_expect(M, P, lambda w: real(0), 0) = L.expect_const(sp)
            for w in a:
                nb: ~any((i < 0) and (w in B(i)) for i in nat) = L.cexp_below_zero(Q=lambda i: w in B(i))
                x0e: ((X(w) if w in A else 0) if any((i < 0) and (w in B(i)) for i in nat) else 0) == 0 = L.if_not_P(nb)
                x0: real(0) == ((X(w) if w in A else 0) if any((i < 0) and (w in B(i)) for i in nat) else 0) = linarith(x0e)
                y0e: ((Y(w) if w in A else 0) if any((i < 0) and (w in B(i)) for i in nat) else 0) == 0 = L.if_not_P(nb)
                y0: real(0) == ((Y(w) if w in A else 0) if any((i < 0) and (w in B(i)) for i in nat) else 0) = linarith(y0e)
            rf: real(0) == 0 = auto
            xz: has_expect(M, P, lambda w: (X(w) if w in A else 0) if any((i < 0) and (w in B(i)) for i in nat) else 0, 0) = L.expect_same(z0, x0, rf, Y=lambda w: (X(w) if w in A else 0) if any((i < 0) and (w in B(i)) for i in nat) else 0)
            yz: has_expect(M, P, lambda w: (Y(w) if w in A else 0) if any((i < 0) and (w in B(i)) for i in nat) else 0, 0) = L.expect_same(z0, y0, rf, Y=lambda w: (Y(w) if w in A else 0) if any((i < 0) and (w in B(i)) for i in nat) else 0)
            b0: has_expect(M, P, lambda w: (X(w) if w in A else 0) if any((i < 0) and (w in B(i)) for i in nat) else 0, 0) and has_expect(M, P, lambda w: (Y(w) if w in A else 0) if any((i < 0) and (w in B(i)) for i in nat) else 0, 0) = L.conjI(xz, yz)
            return by(b0, witness=real(0))
        case Suc(k):
            ih = cexp_part_event(M, P, B, X, Y, c, A, k)
            r, h = choose(ih)
            xk: has_expect(M, P, lambda w: (X(w) if w in A else 0) if any((i < k) and (w in B(i)) for i in nat) else 0, r) = L.conjD1(h)
            yk: has_expect(M, P, lambda w: (Y(w) if w in A else 0) if any((i < k) and (w in B(i)) for i in nat) else 0, r) = L.conjD2(h)
            bk: B(k) in M = bM
            cb: prob_space(M, P) and (B(k) in M) = L.conjI(sp, bk)
            dk: all(implies(w in B(k), w in A) for w in a) or all(implies(w in B(k), ~(w in A)) for w in a) = atom
            if all(implies(w in B(k), w in A) for w in a):
                sub_: all(implies(w in B(k), w in A) for w in a)
                mk: has_expect(M, P, lambda w: X(w) if w in B(k) else 0, c(k) * P(B(k))) = mean
                for w in a:
                    if w in B(k):
                        i1: w in B(k)
                        ia: w in A = by(sub_, i1)
                        e1: (X(w) if w in A else 0) == X(w) = L.if_P(ia)
                        e2: (Y(w) if w in A else 0) == Y(w) = L.if_P(ia)
                        e3: (X(w) if w in B(k) else 0) == X(w) = L.if_P(i1)
                        e4: ((X(w) if w in A else 0) if w in B(k) else 0) == (X(w) if w in A else 0) = L.if_P(i1)
                        p1: (X(w) if w in B(k) else 0) == ((X(w) if w in A else 0) if w in B(k) else 0) = linarith(e1, e3, e4)
                    else:
                        o1: ~(w in B(k))
                        f1: (X(w) if w in B(k) else 0) == 0 = L.if_not_P(o1)
                        f2: ((X(w) if w in A else 0) if w in B(k) else 0) == 0 = L.if_not_P(o1)
                        p2: (X(w) if w in B(k) else 0) == ((X(w) if w in A else 0) if w in B(k) else 0) = linarith(f1, f2)
                    px: (X(w) if w in B(k) else 0) == ((X(w) if w in A else 0) if w in B(k) else 0) = by(auto, p1, p2)
                    if w in B(k):
                        i3: w in B(k)
                        ia3: w in A = by(sub_, i3)
                        e5: (Y(w) if w in A else 0) == Y(w) = L.if_P(ia3)
                        yv: Y(w) == c(k) = by(val, i3)
                        yv2: (Y(w) if w in A else 0) == c(k) = linarith(yv, e5)
                    py: implies(w in B(k), (Y(w) if w in A else 0) == c(k)) = auto
                rf1: c(k) * P(B(k)) == c(k) * P(B(k)) = auto
                xc1: has_expect(M, P, lambda w: (X(w) if w in A else 0) if w in B(k) else 0, c(k) * P(B(k))) = L.expect_same(mk, px, rf1, Y=lambda w: (X(w) if w in A else 0) if w in B(k) else 0)
                yc1: has_expect(M, P, lambda w: (Y(w) if w in A else 0) if w in B(k) else 0, c(k) * P(B(k))) = L.cexp_cell_const(cb, py, Y=lambda w: Y(w) if w in A else 0, v=c(k))
                g1: any(has_expect(M, P, lambda w: (X(w) if w in A else 0) if w in B(k) else 0, t) and has_expect(M, P, lambda w: (Y(w) if w in A else 0) if w in B(k) else 0, t) for t in real) = by(L.conjI(xc1, yc1), witness=c(k) * P(B(k)))
            else:
                ns: ~all(implies(w in B(k), w in A) for w in a)
                out: all(implies(w in B(k), ~(w in A)) for w in a) = by(auto, dk, ns)
                z1: has_expect(M, P, lambda w: real(0), 0) = L.expect_const(sp)
                for w in a:
                    if w in B(k):
                        i2: w in B(k)
                        na: ~(w in A) = by(out, i2)
                        g3: (X(w) if w in A else 0) == 0 = L.if_not_P(na)
                        g4: (Y(w) if w in A else 0) == 0 = L.if_not_P(na)
                        g5: ((X(w) if w in A else 0) if w in B(k) else 0) == (X(w) if w in A else 0) = L.if_P(i2)
                        g6: ((Y(w) if w in A else 0) if w in B(k) else 0) == (Y(w) if w in A else 0) = L.if_P(i2)
                        q1: real(0) == ((X(w) if w in A else 0) if w in B(k) else 0) = linarith(g3, g5)
                        q2: real(0) == ((Y(w) if w in A else 0) if w in B(k) else 0) = linarith(g4, g6)
                    else:
                        o2: ~(w in B(k))
                        q3e: ((X(w) if w in A else 0) if w in B(k) else 0) == 0 = L.if_not_P(o2)
                        q3: real(0) == ((X(w) if w in A else 0) if w in B(k) else 0) = linarith(q3e)
                        q4e: ((Y(w) if w in A else 0) if w in B(k) else 0) == 0 = L.if_not_P(o2)
                        q4: real(0) == ((Y(w) if w in A else 0) if w in B(k) else 0) = linarith(q4e)
                    zx: real(0) == ((X(w) if w in A else 0) if w in B(k) else 0) = by(auto, q1, q3)
                    zy: real(0) == ((Y(w) if w in A else 0) if w in B(k) else 0) = by(auto, q2, q4)
                rf2: real(0) == 0 = auto
                xc2: has_expect(M, P, lambda w: (X(w) if w in A else 0) if w in B(k) else 0, 0) = L.expect_same(z1, zx, rf2, Y=lambda w: (X(w) if w in A else 0) if w in B(k) else 0)
                yc2: has_expect(M, P, lambda w: (Y(w) if w in A else 0) if w in B(k) else 0, 0) = L.expect_same(z1, zy, rf2, Y=lambda w: (Y(w) if w in A else 0) if w in B(k) else 0)
                g2: any(has_expect(M, P, lambda w: (X(w) if w in A else 0) if w in B(k) else 0, t) and has_expect(M, P, lambda w: (Y(w) if w in A else 0) if w in B(k) else 0, t) for t in real) = by(L.conjI(xc2, yc2), witness=real(0))
            gc: any(has_expect(M, P, lambda w: (X(w) if w in A else 0) if w in B(k) else 0, t) and has_expect(M, P, lambda w: (Y(w) if w in A else 0) if w in B(k) else 0, t) for t in real) = by(auto, g1, g2)
            t, ht = choose(gc)
            xt = L.conjD1(ht)
            yt = L.conjD2(ht)
            xa: has_expect(M, P, lambda w: ((X(w) if w in A else 0) if any((i < k) and (w in B(i)) for i in nat) else 0) + ((X(w) if w in A else 0) if w in B(k) else 0), r + t) = L.expect_add(xk, xt)
            ya: has_expect(M, P, lambda w: ((Y(w) if w in A else 0) if any((i < k) and (w in B(i)) for i in nat) else 0) + ((Y(w) if w in A else 0) if w in B(k) else 0), r + t) = L.expect_add(yk, yt)
            for w in a:
                sx: ((X(w) if w in A else 0) if any((i < k + 1) and (w in B(i)) for i in nat) else 0) == ((X(w) if w in A else 0) if any((i < k) and (w in B(i)) for i in nat) else 0) + ((X(w) if w in A else 0) if w in B(k) else 0) = L.cexp_split(disj, f=lambda w: X(w) if w in A else 0, n=k, w=w)
                sy: ((Y(w) if w in A else 0) if any((i < k + 1) and (w in B(i)) for i in nat) else 0) == ((Y(w) if w in A else 0) if any((i < k) and (w in B(i)) for i in nat) else 0) + ((Y(w) if w in A else 0) if w in B(k) else 0) = L.cexp_split(disj, f=lambda w: Y(w) if w in A else 0, n=k, w=w)
                ex_: ((X(w) if w in A else 0) if any((i < k) and (w in B(i)) for i in nat) else 0) + ((X(w) if w in A else 0) if w in B(k) else 0) == ((X(w) if w in A else 0) if any((i < k + 1) and (w in B(i)) for i in nat) else 0) = linarith(sx)
                ey: ((Y(w) if w in A else 0) if any((i < k) and (w in B(i)) for i in nat) else 0) + ((Y(w) if w in A else 0) if w in B(k) else 0) == ((Y(w) if w in A else 0) if any((i < k + 1) and (w in B(i)) for i in nat) else 0) = linarith(sy)
            r3: r + t == r + t = auto
            xn: has_expect(M, P, lambda w: (X(w) if w in A else 0) if any((i < k + 1) and (w in B(i)) for i in nat) else 0, r + t) = L.expect_same(xa, ex_, r3, Y=lambda w: (X(w) if w in A else 0) if any((i < k + 1) and (w in B(i)) for i in nat) else 0)
            yn: has_expect(M, P, lambda w: (Y(w) if w in A else 0) if any((i < k + 1) and (w in B(i)) for i in nat) else 0, r + t) = L.expect_same(ya, ey, r3, Y=lambda w: (Y(w) if w in A else 0) if any((i < k + 1) and (w in B(i)) for i in nat) else 0)
            d0: has_expect(M, P, lambda w: (X(w) if w in A else 0) if any((i < k + 1) and (w in B(i)) for i in nat) else 0, r + t) and has_expect(M, P, lambda w: (Y(w) if w in A else 0) if any((i < k + 1) and (w in B(i)) for i in nat) else 0, r + t) = L.conjI(xn, yn)
            return by(d0, witness=r + t)

@theorem(theory='cond_expectation')
def cexp_abs_nested(P: bool, Q: bool, x: real):
    show(abs((x if Q else 0) if P else 0) <= abs(x))
    ap: 0 <= abs(x) = L.real_abs_pos
    z0: abs(real(0)) == 0 = auto
    if P:
        hp: P
        e1: ((x if Q else 0) if P else 0) == (x if Q else 0) = L.if_P(hp)
        if Q:
            hq: Q
            e2: (x if Q else 0) == x = L.if_P(hq)
            r1: abs((x if Q else 0) if P else 0) <= abs(x) = by(auto, e1, e2)
        else:
            nq: ~Q
            e3: (x if Q else 0) == 0 = L.if_not_P(nq)
            a3: abs((x if Q else 0) if P else 0) == 0 = by(auto, e1, e3, z0)
            r2: abs((x if Q else 0) if P else 0) <= abs(x) = linarith(a3, ap)
        r3: abs((x if Q else 0) if P else 0) <= abs(x) = by(auto, r1, r2)
    else:
        np_: ~P
        e4: ((x if Q else 0) if P else 0) == 0 = L.if_not_P(np_)
        a4: abs((x if Q else 0) if P else 0) == 0 = by(auto, e4, z0)
        r4: abs((x if Q else 0) if P else 0) <= abs(x) = linarith(a4, ap)
    return auto

@theorem(theory='cond_expectation')
def cexp_part_bound(M: Set[Set[a]], P: Fn[Set[a], real], B: Fn[nat, Set[a]], X: Fn[a, real], Y: Fn[a, real], c: Fn[nat, real], s0: real, n: nat):
    sp, bM, disj, val, mean, hs0 = given(prob_space(M, P), all(B(i) in M for i in nat),
        all(implies((w1 in B(i)) and (w1 in B(j)), i == j) for i in nat for j in nat for w1 in a),
        all(implies(w in B(i), Y(w) == c(i)) for i in nat for w in a),
        all(has_expect(M, P, lambda w: X(w) if w in B(i) else 0, c(i) * P(B(i))) for i in nat),
        has_expect(M, P, lambda w: abs(X(w)), s0))
    show(any(has_expect(M, P, lambda w: abs(Y(w)) if any((i < n) and (w in B(i)) for i in nat) else 0, r1) and (r1 <= s0) for r1 in real))
    ax: any(has_expect(M, P, lambda w: abs(X(w)), s) for s in real) = by(hs0, witness=s0)
    pt: any(any(has_expect(M, P, lambda w: abs(Y(w)) if any((i < n) and (w in B(i)) for i in nat) else 0, r)
        and (has_expect(M, P, lambda w: abs(X(w)) if any((i < n) and (w in B(i)) for i in nat) else 0, t) and (r <= t)) for t in real) for r in real) = L.cexp_part_abs(sp, bM, disj, val, mean, ax, n=n)
    r, h1 = choose(pt)
    t, h2 = choose(h1)
    yr: has_expect(M, P, lambda w: abs(Y(w)) if any((i < n) and (w in B(i)) for i in nat) else 0, r) = L.conjD1(h2)
    xt: has_expect(M, P, lambda w: abs(X(w)) if any((i < n) and (w in B(i)) for i in nat) else 0, t) = L.conjD1(L.conjD2(h2))
    rt: r <= t = L.conjD2(L.conjD2(h2))
    for w in a:
        ax0: 0 <= abs(X(w)) = L.real_abs_pos
        if any((i < n) and (w in B(i)) for i in nat):
            iu: any((i < n) and (w in B(i)) for i in nat)
            e1: (abs(X(w)) if any((i < n) and (w in B(i)) for i in nat) else 0) == abs(X(w)) = L.if_P(iu)
            l1: (abs(X(w)) if any((i < n) and (w in B(i)) for i in nat) else 0) <= abs(X(w)) = linarith(e1)
        else:
            no: ~any((i < n) and (w in B(i)) for i in nat)
            e2: (abs(X(w)) if any((i < n) and (w in B(i)) for i in nat) else 0) == 0 = L.if_not_P(no)
            l2: (abs(X(w)) if any((i < n) and (w in B(i)) for i in nat) else 0) <= abs(X(w)) = linarith(e2, ax0)
        ul: (abs(X(w)) if any((i < n) and (w in B(i)) for i in nat) else 0) <= abs(X(w)) = by(auto, l1, l2)
    ts: t <= s0 = L.expect_mono(xt, hs0, ul)
    rs: r <= s0 = linarith(rt, ts)
    yr2: has_expect(M, P, lambda w: abs(Y(w)) if any((i < n) and (w in B(i)) for i in nat) else 0, r) and (r <= s0) = L.conjI(yr, rs)
    return by(yr2, witness=r)

@theorem(theory='cond_expectation')
def cexp_partition(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], B: Fn[nat, Set[a]], X: Fn[a, real], Y: Fn[a, real], c: Fn[nat, real], q: real):
    "Redig, formula (5): conditional expectation given a countable partition. A cell of probability 0 may carry any value."
    sp, sF, sub, bF, atom, disj, cover, x, val, mean = given(prob_space(M, P), sigma_algebra(F),
        all(implies(A in F, A in M) for A in sets), all(B(i) in F for i in nat),
        all(all(implies(w in B(i), w in A) for w in a) or all(implies(w in B(i), ~(w in A)) for w in a) for i in nat for A in sets if A in F),
        all(implies((w in B(i)) and (w in B(j)), i == j) for i in nat for j in nat for w in a),
        all(any(w in B(i) for i in nat) for w in a),
        has_expect(M, P, X, q),
        all(implies(w in B(i), Y(w) == c(i)) for i in nat for w in a),
        all(has_expect(M, P, lambda w: X(w) if w in B(i) else 0, c(i) * P(B(i))) for i in nat))
    show(has_cond_expect(M, M, P, F, X, Y))
    sg = L.prob_space_sigma(sp)
    for i in nat:
        bf1: B(i) in F = bF
        bM: B(i) in M = by(sub, bf1)
    rx: random_var(M, X) = L.expect_rv(x)

    def low(i: nat, t: real, w: a):
        return (w in B(i)) and (c(i) <= t)

    for t in real:
        for i in nat:
            bi: B(i) in F = bF
            e1: {w for w in a if w in B(i)} in F = L.event_member(bi)
            e2: {w for w in a if c(i) <= t} in F = L.event_const(sF, c=c(i) <= t)
            e3: {w for w in a if (w in B(i)) and (c(i) <= t)} in F = L.event_and(sF, e1, e2)
            e4: {w for w in a if low(i, t, w)} in F = by(auto, e3)
        ex: {w for w in a if any(low(i, t, w) for i in nat)} in F = L.event_ex(sF, e4, Q=lambda i, w: low(i, t, w))
        S = {w for w in a if any(low(i, t, w) for i in nat)}
        T = {w for w in a if Y(w) <= t}
        for w in a:
            m1: (w in S) == any(low(i, t, w) for i in nat) = L.member_collect
            m2: (w in T) == (Y(w) <= t) = L.member_collect
            cv: any(w in B(i) for i in nat) = by(cover)
            i0, hi0 = choose(cv)
            y0: Y(w) == c(i0) = by(val, hi0)
            if Y(w) <= t:
                yl: Y(w) <= t
                cl: c(i0) <= t = linarith(yl, y0)
                lw: low(i0, t, w) = by(auto, hi0, cl)
                e5: any(low(i, t, w) for i in nat) = by(lw, witness=i0)
                ins: w in S = by(auto, m1, e5)
            if w in S:
                is_: w in S
                e6: any(low(i, t, w) for i in nat) = by(auto, m1, is_)
                i1, h1 = choose(e6)
                b1: w in B(i1) = L.conjD1(h1)
                c1: c(i1) <= t = L.conjD2(h1)
                y1: Y(w) == c(i1) = by(val, b1)
                yl2: Y(w) <= t = linarith(y1, c1)
            iff_: (w in T) == (w in S) = by(auto, m2, ins, yl2, m1)
        same: T == S = L.member_ext(iff_)
        res: {w for w in a if Y(w) <= t} in F = by(same, ex)
    ry: random_var(F, Y) = by(L.random_var_def, res)
    ryM: random_var(M, Y) = L.cond_rv_larger(ry, sub)
    ax: any(has_expect(M, P, lambda w: abs(X(w)), s) for s in real) = L.cexp_abs_expect(x)
    s0, hs0 = choose(ax)

    def inU(n: nat, w: a):
        return any((i < n) and (w in B(i)) for i in nat)

    def Ay(n: nat, w: a):
        return abs(Y(w)) if inU(n, w) else 0

    # the parts of |Y| have expectations below E(|X|)
    for n in nat:
        ex: any(has_expect(M, P, lambda w: abs(Y(w)) if any((i < n) and (w in B(i)) for i in nat) else 0, r1) and (r1 <= s0) for r1 in real) = L.cexp_part_bound(sp, bM, disj, val, mean, hs0, n=n)
        ex2: any(has_expect(M, P, lambda w: Ay(n, w), r1) and (r1 <= s0) for r1 in real) = by(ex)
    sk: any(all(has_expect(M, P, lambda w: Ay(n, w), p(n)) and (p(n) <= s0) for n in nat) for p in coeffs) = by(L.skolem_thm, ex2)
    p, hp = choose(sk)
    for n in nat:
        b0: has_expect(M, P, lambda w: Ay(n, w), p(n)) and (p(n) <= s0) = hp
        hy: has_expect(M, P, lambda w: Ay(n, w), p(n)) = L.conjD1(b0)
        ub: p(n) <= s0 = L.conjD2(b0)
    for n in nat:
        for w in a:
            sp_: (abs(Y(w)) if any((i < n + 1) and (w in B(i)) for i in nat) else 0) == (abs(Y(w)) if any((i < n) and (w in B(i)) for i in nat) else 0) + (abs(Y(w)) if w in B(n) else 0) = L.cexp_split(disj, f=lambda w: abs(Y(w)), n=n, w=w)
            ay0: 0 <= abs(Y(w)) = L.real_abs_pos
            if w in B(n):
                ib: w in B(n)
                e3: (abs(Y(w)) if w in B(n) else 0) == abs(Y(w)) = L.if_P(ib)
                g1: 0 <= (abs(Y(w)) if w in B(n) else 0) = linarith(e3, ay0)
            else:
                nb: ~(w in B(n))
                e4: (abs(Y(w)) if w in B(n) else 0) == 0 = L.if_not_P(nb)
                g2: 0 <= (abs(Y(w)) if w in B(n) else 0) = linarith(e4)
            gn: 0 <= (abs(Y(w)) if w in B(n) else 0) = by(auto, g1, g2)
            st0: Ay(n, w) <= Ay(n + 1, w) = linarith(sp_, gn)
            suc: Suc(n) == n + 1 = linarith
            eqs: Ay(Suc(n), w) == Ay(n + 1, w) = by(auto, suc)
            st: Ay(n, w) <= Ay(Suc(n), w) = linarith(st0, eqs)
        hn: has_expect(M, P, lambda w: Ay(n, w), p(n)) = hy
        hs: has_expect(M, P, lambda w: Ay(Suc(n), w), p(Suc(n))) = hy
        pinc: p(n) <= p(Suc(n)) = L.expect_mono(hn, hs, st)
    for n in nat:
        inc1: p(n) <= p(Suc(n)) = pinc
        ub1: p(n) <= s0 = ub
    cvg: any(seq_lim(p, l) and (l <= s0) for l in real) = L.seq_lim_increasing(inc1, ub1)
    m, hm = choose(cvg)
    pl: seq_lim(p, m) = L.conjD1(hm)
    for w in a:
        cv: any(w in B(i) for i in nat) = by(cover)
        i0, hi0 = choose(cv)
        for n in nat:
            if Suc(i0) <= n:
                le0: Suc(i0) <= n
                lt: i0 < n = linarith(le0)
                iu2: any((i < n) and (w in B(i)) for i in nat) = by(L.conjI(lt, hi0), witness=i0)
                v: Ay(n, w) == abs(Y(w)) = L.if_P(iu2)
            ev: implies(Suc(i0) <= n, Ay(n, w) == abs(Y(w))) = auto
        ylim: seq_lim(lambda n: Ay(n, w), abs(Y(w))) = L.seq_lim_eventually(ev, u=lambda n: Ay(n, w), l=abs(Y(w)), K=Suc(i0))
    ay: has_expect(M, P, lambda w: abs(Y(w)), m) = L.expect_monotone(hy, st, ylim, pl, X=lambda n, w: Ay(n, w), Y=lambda w: abs(Y(w)))
    for w in a:
        ab: -abs(Y(w)) <= Y(w) and Y(w) <= abs(Y(w)) = by(L.real_abs_bounds, L.real_le_refl(x=abs(Y(w))))
        lo: -(abs(Y(w))) <= Y(w) = L.conjD1(ab)
        up: Y(w) <= abs(Y(w)) = L.conjD2(ab)
    yi: any(has_expect(M, P, Y, p1) for p1 in real) = L.expect_dominated(ryM, ay, lo, up)
    qy, hqy = choose(yi)

    # the two integrals agree on every set of F
    for A in sets:
        for r in real:
            if A in F:
                hA: A in F
                if has_expect(M, P, lambda w: X(w) if w in A else 0, r):
                    xr: has_expect(M, P, lambda w: X(w) if w in A else 0, r)
                    am: A in M = by(sub, hA)
                    ry2: any(has_expect(M, P, lambda w: Y(w) if w in A else 0, r2) for r2 in real) = L.expect_restrict(hqy, am)
                    r2, hr2 = choose(ry2)
                    for i in nat:
                        at_: all(implies(w in B(i), w in A) for w in a) or all(implies(w in B(i), ~(w in A)) for w in a) = by(atom, hA)

                    def Xn(n: nat, w: a):
                        return (X(w) if w in A else 0) if inU(n, w) else 0

                    def Yn(n: nat, w: a):
                        return (Y(w) if w in A else 0) if inU(n, w) else 0

                    def agree(n: nat, t: real):
                        return has_expect(M, P, lambda w: Xn(n, w), t) and has_expect(M, P, lambda w: Yn(n, w), t)

                    for n in nat:
                        pe: any(has_expect(M, P, lambda w: (X(w) if w in A else 0) if any((i < n) and (w in B(i)) for i in nat) else 0, t)
                            and has_expect(M, P, lambda w: (Y(w) if w in A else 0) if any((i < n) and (w in B(i)) for i in nat) else 0, t) for t in real) = L.cexp_part_event(sp, bM, disj, val, mean, at_, n=n)
                        eg: any(agree(n, t) for t in real) = by(auto, pe)
                    sk2: any(all(agree(n, d(n)) for n in nat) for d in coeffs) = by(L.skolem_thm, eg)
                    d, hd = choose(sk2)
                    for n in nat:
                        g0: agree(n, d(n)) = hd
                        hx: has_expect(M, P, lambda w: Xn(n, w), d(n)) = L.conjD1(g0)
                        hyy: has_expect(M, P, lambda w: Yn(n, w), d(n)) = L.conjD2(g0)
                    for w in a:
                        cv2: any(w in B(i) for i in nat) = by(cover)
                        j0, hj0 = choose(cv2)
                        fx = X(w) if w in A else 0
                        fy = Y(w) if w in A else 0
                        for n in nat:
                            if Suc(j0) <= n:
                                le2: Suc(j0) <= n
                                lt2: j0 < n = linarith(le2)
                                iu3: any((i < n) and (w in B(i)) for i in nat) = by(L.conjI(lt2, hj0), witness=j0)
                                vx: Xn(n, w) == (X(w) if w in A else 0) = L.if_P(iu3)
                                vy: Yn(n, w) == (Y(w) if w in A else 0) = L.if_P(iu3)
                            ex_: implies(Suc(j0) <= n, Xn(n, w) == (X(w) if w in A else 0)) = by(auto, vx)
                            ey_: implies(Suc(j0) <= n, Yn(n, w) == (Y(w) if w in A else 0)) = by(auto, vy)
                        xl: seq_lim(lambda n: Xn(n, w), X(w) if w in A else 0) = L.seq_lim_eventually(ex_, u=lambda n: Xn(n, w), l=X(w) if w in A else 0, K=Suc(j0))
                        yl: seq_lim(lambda n: Yn(n, w), Y(w) if w in A else 0) = L.seq_lim_eventually(ey_, u=lambda n: Yn(n, w), l=Y(w) if w in A else 0, K=Suc(j0))
                    for n in nat:
                        for w in a:
                            bx: abs(Xn(n, w)) <= abs(X(w)) = L.cexp_abs_nested(P=inU(n, w), Q=w in A, x=X(w))
                            by2: abs(Yn(n, w)) <= abs(Y(w)) = L.cexp_abs_nested(P=inU(n, w), Q=w in A, x=Y(w))
                    l1: seq_lim(d, r) = L.cexp_dom_lim(hx, hs0, bx, xl, xr, U=lambda n, w: Xn(n, w), V=lambda w: abs(X(w)), Z=lambda w: X(w) if w in A else 0)
                    l2: seq_lim(d, r2) = L.cexp_dom_lim(hyy, ay, by2, yl, hr2, U=lambda n, w: Yn(n, w), V=lambda w: abs(Y(w)), Z=lambda w: Y(w) if w in A else 0)
                    same: r == r2 = L.seq_lim_unique(l1, l2)
                    res: has_expect(M, P, lambda w: Y(w) if w in A else 0, r) = by(same, hr2)
                i1: implies(has_expect(M, P, lambda w: X(w) if w in A else 0, r), has_expect(M, P, lambda w: Y(w) if w in A else 0, r)) = auto
            vf: implies(A in F, implies(has_expect(M, P, lambda w: X(w) if w in A else 0, r), has_expect(M, P, lambda w: Y(w) if w in A else 0, r))) = auto
    return L.cond_expect_of_expect(x, hqy, sF, sub, ry, vf)
