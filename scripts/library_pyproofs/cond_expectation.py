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
