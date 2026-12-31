"""Proofs of the ``banach_spaces`` theorems: limits and Cauchy sequences in a normed space,
the series test for completeness, examples of Banach spaces, bounded
linear maps, the uniform boundedness principle and the open mapping theorem.

In a seminormed space (``is_semi_nspace``, ``is_semi_banach``) a nonzero vector may have norm 0,
so a limit is unique only up to norm 0; in a normed space (``is_nspace``, ``is_banach``) it is unique."""
# ruff: noqa

from __future__ import annotations
from typing import TypeVar
from holpy.kernel.type import RealType, NatType, TFun, TVar, TConst
from holpy.pyproof import *
from holpy.pyproof import Domain, register_domain

a = TypeVar("a"); b = TypeVar("b"); t = TypeVar("t")
register_domain("va")(lambda _c, _e: Domain(TVar("a")))
register_domain("vb")(lambda _c, _e: Domain(TVar("b")))
register_domain("times")(lambda _c, _e: Domain(TVar("t")))
register_domain("subsets")(lambda _c, _e: Domain(TConst("set", TVar("a"))))
register_domain("vbsets")(lambda _c, _e: Domain(TConst("set", TVar("b"))))
register_domain("families")(lambda _c, _e: Domain(TConst("set", TConst("set", TVar("a")))))
register_domain("vecsA")(lambda _c, _e: Domain(TFun(TVar("a"), RealType)))
register_domain("realsets")(lambda _c, _e: Domain(TConst("set", RealType)))
register_domain("funs")(lambda _c, _e: Domain(TFun(TVar("a"), RealType)))
register_domain("funseqs")(lambda _c, _e: Domain(TFun(NatType, TFun(TVar("a"), RealType))))
register_domain("mapsets")(lambda _c, _e: Domain(TConst("set", TFun(TVar("a"), TVar("b")))))
register_domain("seqs")(lambda _c, _e: Domain(TFun(NatType, TVar("a"))))
register_domain("maps")(lambda _c, _e: Domain(TFun(TVar("a"), TVar("b"))))
register_domain("opseqs")(lambda _c, _e: Domain(TFun(NatType, TFun(TVar("a"), TVar("b")))))


@theorem(theory="banach_spaces")
def banach_norm_diff(V: "('a set, 'a ⇒ real) prod", x: a, y: a):
    """The norm is 1-Lipschitz."""
    sv, hx, hy = given(is_semi_nspace(V), x in nset(V), y in nset(V))
    show(abs(nnorm(V, x) - nnorm(V, y)) <= nnorm(V, x - y))
    vv = L.ns_vset(sv)
    d1: x - y in nset(V) = L.ns_sub(sv, hx, hy)
    d2: y - x in nset(V) = L.ns_sub(sv, hy, hx)
    e1: y + (x - y) == x = L.vs_add_sub(L.ns_vset(sv))
    e2: x + (y - x) == y = L.vs_add_sub(L.ns_vset(sv))
    t1: nnorm(V, y + (x - y)) <= nnorm(V, y) + nnorm(V, x - y) = L.ns_triangle(sv, hy, d1)
    t2: nnorm(V, x + (y - x)) <= nnorm(V, x) + nnorm(V, y - x) = L.ns_triangle(sv, hx, d2)
    u1: nnorm(V, x) <= nnorm(V, y) + nnorm(V, x - y) = by(e1, t1)
    u2: nnorm(V, y) <= nnorm(V, x) + nnorm(V, y - x) = by(e2, t2)
    sw: nnorm(V, x - y) == nnorm(V, y - x) = L.vs_norm_swap(sv, hx, hy)
    return by(L.real_abs_bounds, u1, u2, sw)


@theorem(theory="banach_spaces")
def banach_nlimit_squeeze(V: "('a set, 'a ⇒ real) prod", f: "'t ⇒ 'a", l: a, g: "'t ⇒ real", net: "'t net"):
    """A function whose distance to l is below a null function tends to l."""
    sv, fm, lm, le, g0 = given(is_semi_nspace(V), all(f(x) in nset(V) for x in times), l in nset(V),
                               all(nnorm(V, f(x) - l) <= g(x) for x in times), tendsto_real(g, 0, net))
    show(nlimit(V, f, l, net))
    for x in times:
        m: f(x) in nset(V) = fm
        d: f(x) - l in nset(V) = L.ns_sub(sv, m, lm)
        n0: 0 <= nnorm(V, f(x) - l) = L.ns_nonneg(sv, d)
        le1: nnorm(V, f(x) - l) <= g(x) = le
        r: abs(nnorm(V, f(x) - l)) <= g(x) = by(L.real_abs_bounds, n0, le1)
    all_: all(abs(nnorm(V, f(x) - l)) <= g(x) for x in times) = auto(r)
    ev: eventually(lambda x: abs(nnorm(V, f(x) - l)) <= g(x), net) = L.always_eventually(all_)
    z: tendsto_real(lambda x: nnorm(V, f(x) - l), 0, net) = L.reallim_null_comparison(ev, g0)
    return by(L.nlimit_def, z)


@theorem(theory="banach_spaces")
def banach_nlimit_norm_null(V: "('a set, 'a ⇒ real) prod", f: "'t ⇒ 'a", l: a, net: "'t net"):
    """The distances to a limit tend to 0."""
    h = given(nlimit(V, f, l, net))
    show(tendsto_real(lambda x: nnorm(V, f(x) - l), 0, net))
    return by(L.nlimit_def, h)


@theorem(theory="banach_spaces")
def banach_nlimit_const(V: "('a set, 'a ⇒ real) prod", l: a, net: "'t net"):
    """A constant function has its value as limit."""
    sv, lm = given(is_semi_nspace(V), l in nset(V))
    show(nlimit(V, lambda x: l, l, net))
    rf: l == l = auto
    z: nnorm(V, l - l) == 0 = L.ns_norm_diff_zero(sv, rf)
    c: tendsto_real(lambda x: real(0), 0, net) = L.reallim_const
    for x in times:
        m: l in nset(V) = auto(lm)
        le: nnorm(V, l - l) <= 0 = linarith(z)
    fm: all(l in nset(V) for x in times) = auto(lm)
    le_: all(nnorm(V, l - l) <= 0 for x in times) = auto(le)
    return banach_nlimit_squeeze(sv, fm, lm, le_, c)


@theorem(theory="banach_spaces")
def banach_nlimit_add(V: "('a set, 'a ⇒ real) prod", f: "'t ⇒ 'a", g: "'t ⇒ 'a", l: a, k: a, net: "'t net"):
    """Limits add."""
    sv, fm, gm, lm, km, lf, lg = given(is_semi_nspace(V), all(f(x) in nset(V) for x in times), all(g(x) in nset(V) for x in times),
                                       l in nset(V), k in nset(V), nlimit(V, f, l, net), nlimit(V, g, k, net))
    show(nlimit(V, lambda x: f(x) + g(x), l + k, net))
    a0: tendsto_real(lambda x: nnorm(V, f(x) - l), 0, net) = banach_nlimit_norm_null(lf)
    b0: tendsto_real(lambda x: nnorm(V, g(x) - k), 0, net) = banach_nlimit_norm_null(lg)
    s0: tendsto_real(lambda x: nnorm(V, f(x) - l) + nnorm(V, g(x) - k), 0 + 0, net) = L.reallim_add(a0, b0)
    z: real(0) + 0 == 0 = ring
    s1: tendsto_real(lambda x: nnorm(V, f(x) - l) + nnorm(V, g(x) - k), 0, net) = by(z, s0)
    lk: l + k in nset(V) = L.ns_add(sv, lm, km)
    for x in times:
        p: f(x) in nset(V) = fm
        q: g(x) in nset(V) = gm
        s: f(x) + g(x) in nset(V) = L.ns_add(sv, p, q)
        d1: f(x) - l in nset(V) = L.ns_sub(sv, p, lm)
        d2: g(x) - k in nset(V) = L.ns_sub(sv, q, km)
        e: f(x) + g(x) - (l + k) == f(x) - l + (g(x) - k) = L.vs_sub_add4(L.ns_vset(sv))
        tr: nnorm(V, f(x) - l + (g(x) - k)) <= nnorm(V, f(x) - l) + nnorm(V, g(x) - k) = L.ns_triangle(sv, d1, d2)
        le: nnorm(V, f(x) + g(x) - (l + k)) <= nnorm(V, f(x) - l) + nnorm(V, g(x) - k) = by(e, tr)
    sm: all(f(x) + g(x) in nset(V) for x in times) = auto(s)
    le_: all(nnorm(V, f(x) + g(x) - (l + k)) <= nnorm(V, f(x) - l) + nnorm(V, g(x) - k) for x in times) = auto(le)
    return banach_nlimit_squeeze(sv, sm, lk, le_, s1)


@theorem(theory="banach_spaces")
def banach_nlimit_scale(V: "('a set, 'a ⇒ real) prod", f: "'t ⇒ 'a", c0: real, l: a, net: "'t net"):
    """Limits commute with scalar multiples."""
    sv, fm, lm, lf = given(is_semi_nspace(V), all(f(x) in nset(V) for x in times), l in nset(V), nlimit(V, f, l, net))
    show(nlimit(V, lambda x: scale(c0, f(x)), scale(c0, l), net))
    a0: tendsto_real(lambda x: nnorm(V, f(x) - l), 0, net) = banach_nlimit_norm_null(lf)
    s0: tendsto_real(lambda x: abs(c0) * nnorm(V, f(x) - l), abs(c0) * 0, net) = L.reallim_lmul(a0)
    z: abs(c0) * 0 == 0 = ring
    s1: tendsto_real(lambda x: abs(c0) * nnorm(V, f(x) - l), 0, net) = by(z, s0)
    cl: scale(c0, l) in nset(V) = L.ns_scale(sv, lm)
    for x in times:
        p: f(x) in nset(V) = fm
        s: scale(c0, f(x)) in nset(V) = L.ns_scale(sv, p)
        d: f(x) - l in nset(V) = L.ns_sub(sv, p, lm)
        e: scale(c0, f(x) - l) == scale(c0, f(x)) - scale(c0, l) = L.vs_scale_sub(L.ns_vset(sv))
        n: nnorm(V, scale(c0, f(x) - l)) == abs(c0) * nnorm(V, f(x) - l) = L.ns_scale_norm(sv, d)
        e2: scale(c0, f(x)) - scale(c0, l) == scale(c0, f(x) - l) = auto(e)
        nx: nnorm(V, scale(c0, f(x)) - scale(c0, l)) == nnorm(V, scale(c0, f(x) - l)) = by(e2)
        le: nnorm(V, scale(c0, f(x)) - scale(c0, l)) <= abs(c0) * nnorm(V, f(x) - l) = by(linarith, nx, n)
    sm: all(scale(c0, f(x)) in nset(V) for x in times) = auto(s)
    le_: all(nnorm(V, scale(c0, f(x)) - scale(c0, l)) <= abs(c0) * nnorm(V, f(x) - l) for x in times) = auto(le)
    return banach_nlimit_squeeze(sv, sm, cl, le_, s1)


# --- uniqueness, linear maps, norm ---------------------------------------------------------------


@theorem(theory="banach_spaces")
def banach_vs_sub_sub(S: Set[a], p: a, q: a, l: a, k: a):
    """A rearrangement of a difference of differences."""
    h = given(is_vset(S))
    show(p - q - (l - k) == p - l + (k - q))
    e1: p + k - (q + l) == p - q + (k - l) = L.vs_sub_add4(h)
    e2: p + k - (l + q) == p - l + (k - q) = L.vs_sub_add4(h)
    c: q + l == l + q = L.vs_comm(h)
    e3: p - q + (k - l) == p - l + (k - q) = by(e1, e2, c)
    m1: p - q - (l - k) == p - q + scale(-1, l - k) = L.vs_minus(h)
    s1: scale(-1, l - k) == scale(-1, l) - scale(-1, k) = L.vs_scale_sub(h)
    m2: scale(-1, l) - scale(-1, k) == scale(-1, l) + scale(-1, scale(-1, k)) = L.vs_minus(h)
    s4: scale(-1, scale(-1, k)) == scale(-1 * -1, k) = L.vs_scale_scale(h)
    n: real(-1) * -1 == 1 = ring
    o: scale(1, k) == k = L.vs_one(h)
    s5: scale(-1, scale(-1, k)) == k = by(s4, n, o)
    cm: scale(-1, l) + k == k + scale(-1, l) = L.vs_comm(h)
    m3: k - l == k + scale(-1, l) = L.vs_minus(h)
    return by(e3, m1, s1, m2, s5, cm, m3)


@theorem(theory="banach_spaces")
def banach_nlimit_sub(V: "('a set, 'a ⇒ real) prod", f: "'t ⇒ 'a", g: "'t ⇒ 'a", l: a, k: a, net: "'t net"):
    """Limits subtract."""
    sv, fm, gm, lm, km, lf, lg = given(is_semi_nspace(V), all(f(x) in nset(V) for x in times), all(g(x) in nset(V) for x in times),
                                       l in nset(V), k in nset(V), nlimit(V, f, l, net), nlimit(V, g, k, net))
    show(nlimit(V, lambda x: f(x) - g(x), l - k, net))
    a0: tendsto_real(lambda x: nnorm(V, f(x) - l), 0, net) = banach_nlimit_norm_null(lf)
    b0: tendsto_real(lambda x: nnorm(V, g(x) - k), 0, net) = banach_nlimit_norm_null(lg)
    s0: tendsto_real(lambda x: nnorm(V, f(x) - l) + nnorm(V, g(x) - k), 0 + 0, net) = L.reallim_add(a0, b0)
    z: real(0) + 0 == 0 = ring
    s1: tendsto_real(lambda x: nnorm(V, f(x) - l) + nnorm(V, g(x) - k), 0, net) = by(z, s0)
    lk: l - k in nset(V) = L.ns_sub(sv, lm, km)
    for x in times:
        p: f(x) in nset(V) = fm
        q: g(x) in nset(V) = gm
        s: f(x) - g(x) in nset(V) = L.ns_sub(sv, p, q)
        d1: f(x) - l in nset(V) = L.ns_sub(sv, p, lm)
        d2: g(x) - k in nset(V) = L.ns_sub(sv, q, km)
        d3: k - g(x) in nset(V) = L.ns_sub(sv, km, q)
        e: f(x) - g(x) - (l - k) == f(x) - l + (k - g(x)) = banach_vs_sub_sub(L.ns_vset(sv))
        tr: nnorm(V, f(x) - l + (k - g(x))) <= nnorm(V, f(x) - l) + nnorm(V, k - g(x)) = L.ns_triangle(sv, d1, d3)
        sw: nnorm(V, k - g(x)) == nnorm(V, g(x) - k) = L.vs_norm_swap(sv, km, q)
        nx: nnorm(V, f(x) - g(x) - (l - k)) == nnorm(V, f(x) - l + (k - g(x))) = by(e)
        le: nnorm(V, f(x) - g(x) - (l - k)) <= nnorm(V, f(x) - l) + nnorm(V, g(x) - k) = by(linarith, nx, tr, sw)
    sm: all(f(x) - g(x) in nset(V) for x in times) = auto(s)
    le_: all(nnorm(V, f(x) - g(x) - (l - k)) <= nnorm(V, f(x) - l) + nnorm(V, g(x) - k) for x in times) = auto(le)
    return banach_nlimit_squeeze(sv, sm, lk, le_, s1)


@theorem(theory="banach_spaces")
def banach_nlimit_bounded_linear(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", h: "'a ⇒ 'b",
                                 f: "'t ⇒ 'a", l: a, net: "'t net"):
    """A bounded linear map is continuous for limits."""
    sv, sw, bh, fm, lm, lf = given(is_semi_nspace(V), is_semi_nspace(W), bounded_linear(V, W, h),
                                   all(f(x) in nset(V) for x in times), l in nset(V), nlimit(V, f, l, net))
    show(nlimit(W, lambda x: h(f(x)), h(l), net))
    Bh = L.bl_bound(bh)
    B, hB = choose(Bh)
    B0: 0 <= B = auto
    bb: all(implies(x in nset(V), nnorm(W, h(x)) <= B * nnorm(V, x)) for x in va) = auto
    a0: tendsto_real(lambda x: nnorm(V, f(x) - l), 0, net) = banach_nlimit_norm_null(lf)
    s0: tendsto_real(lambda x: B * nnorm(V, f(x) - l), B * 0, net) = L.reallim_lmul(a0)
    z: B * 0 == 0 = ring
    s1: tendsto_real(lambda x: B * nnorm(V, f(x) - l), 0, net) = by(z, s0)
    hl: h(l) in nset(W) = L.bl_in(bh, lm)
    for x in times:
        p: f(x) in nset(V) = fm
        hp: h(f(x)) in nset(W) = L.bl_in(bh, p)
        d: f(x) - l in nset(V) = L.ns_sub(sv, p, lm)
        e: h(f(x) - l) == h(f(x)) - h(l) = L.bl_sub(sv, sw, bh, p, lm)
        n: nnorm(W, h(f(x) - l)) <= B * nnorm(V, f(x) - l) = bb
        nx: nnorm(W, h(f(x)) - h(l)) == nnorm(W, h(f(x) - l)) = by(e)
        le: nnorm(W, h(f(x)) - h(l)) <= B * nnorm(V, f(x) - l) = by(linarith, nx, n)
    sm: all(h(f(x)) in nset(W) for x in times) = auto(hp)
    le_: all(nnorm(W, h(f(x)) - h(l)) <= B * nnorm(V, f(x) - l) for x in times) = auto(le)
    return banach_nlimit_squeeze(sw, sm, hl, le_, s1)


@theorem(theory="banach_spaces")
def banach_nlimit_unique(V: "('a set, 'a ⇒ real) prod", f: "'t ⇒ 'a", l: a, k: a, net: "'t net"):
    """Two limits of one function are at distance zero."""
    sv, tl, fm, lm, km, lf, kf = given(is_semi_nspace(V), ~trivial_limit(net), all(f(x) in nset(V) for x in times),
                                       l in nset(V), k in nset(V), nlimit(V, f, l, net), nlimit(V, f, k, net))
    show(nnorm(V, l - k) == 0)
    a0: tendsto_real(lambda x: nnorm(V, f(x) - l), 0, net) = banach_nlimit_norm_null(lf)
    b0: tendsto_real(lambda x: nnorm(V, f(x) - k), 0, net) = banach_nlimit_norm_null(kf)
    s0: tendsto_real(lambda x: nnorm(V, f(x) - l) + nnorm(V, f(x) - k), 0 + 0, net) = L.reallim_add(a0, b0)
    z: real(0) + 0 == 0 = ring
    s1: tendsto_real(lambda x: nnorm(V, f(x) - l) + nnorm(V, f(x) - k), 0, net) = by(z, s0)
    d: l - k in nset(V) = L.ns_sub(sv, lm, km)
    n0: 0 <= nnorm(V, l - k) = L.ns_nonneg(sv, d)
    for x in times:
        p: f(x) in nset(V) = fm
        d1: l - f(x) in nset(V) = L.ns_sub(sv, lm, p)
        d2: f(x) - k in nset(V) = L.ns_sub(sv, p, km)
        e: l - k == l - f(x) + (f(x) - k) = L.vs_regroup(L.ns_vset(sv))
        tr: nnorm(V, l - f(x) + (f(x) - k)) <= nnorm(V, l - f(x)) + nnorm(V, f(x) - k) = L.ns_triangle(sv, d1, d2)
        sw: nnorm(V, l - f(x)) == nnorm(V, f(x) - l) = L.vs_norm_swap(sv, lm, p)
        nx: nnorm(V, l - k) == nnorm(V, l - f(x) + (f(x) - k)) = by(e)
        le: nnorm(V, l - k) <= nnorm(V, f(x) - l) + nnorm(V, f(x) - k) = by(linarith, nx, tr, sw)
    le_: all(nnorm(V, l - k) <= nnorm(V, f(x) - l) + nnorm(V, f(x) - k) for x in times) = auto(le)
    ev: eventually(lambda x: nnorm(V, l - k) <= nnorm(V, f(x) - l) + nnorm(V, f(x) - k), net) = L.always_eventually(le_)
    cn: tendsto_real(lambda x: nnorm(V, l - k), nnorm(V, l - k), net) = L.reallim_const
    up: nnorm(V, l - k) <= 0 = L.reallim_le(cn, s1, tl, ev)
    return by(linarith, up, n0)


@theorem(theory="banach_spaces")
def banach_nlimit_unique_definite(V: "('a set, 'a ⇒ real) prod", f: "'t ⇒ 'a", l: a, k: a, net: "'t net"):
    """In a definite space limits are unique."""
    sv, dv, tl, fm, lm, km, lf, kf = given(is_semi_nspace(V), is_definite(V), ~trivial_limit(net), all(f(x) in nset(V) for x in times),
                                           l in nset(V), k in nset(V), nlimit(V, f, l, net), nlimit(V, f, k, net))
    show(l == k)
    z: nnorm(V, l - k) == 0 = banach_nlimit_unique(sv, tl, fm, lm, km, lf, kf)
    return L.vs_definite_eq(sv, dv, lm, km, z)


@theorem(theory="banach_spaces")
def banach_nlimit_norm(V: "('a set, 'a ⇒ real) prod", f: "'t ⇒ 'a", l: a, net: "'t net"):
    """The norm of a limit is the limit of the norms."""
    sv, fm, lm, lf = given(is_semi_nspace(V), all(f(x) in nset(V) for x in times), l in nset(V), nlimit(V, f, l, net))
    show(tendsto_real(lambda x: nnorm(V, f(x)), nnorm(V, l), net))
    a0: tendsto_real(lambda x: nnorm(V, f(x) - l), 0, net) = banach_nlimit_norm_null(lf)
    for x in times:
        p: f(x) in nset(V) = fm
        le: abs(nnorm(V, f(x)) - nnorm(V, l)) <= nnorm(V, f(x) - l) = banach_norm_diff(sv, p, lm)
    le_: all(abs(nnorm(V, f(x)) - nnorm(V, l)) <= nnorm(V, f(x) - l) for x in times) = auto(le)
    ev: eventually(lambda x: abs(nnorm(V, f(x)) - nnorm(V, l)) <= nnorm(V, f(x) - l), net) = L.always_eventually(le_)
    z: tendsto_real(lambda x: nnorm(V, f(x)) - nnorm(V, l), 0, net) = L.reallim_null_comparison(ev, a0)
    return by(L.reallim_shift, z)


# --- sequences -----------------------------------------------------------------------------------


@theorem(theory="banach_spaces")
def banach_nlimit_sequentially(V: "('a set, 'a ⇒ real) prod", u: "nat ⇒ 'a", l: a):
    """The limit of a sequence with epsilon and N."""
    sv, um, lm = given(is_semi_nspace(V), all(u(n) in nset(V) for n in nat), l in nset(V))
    show(nlimit(V, u, l, sequentially) == all(implies(0 < e, any(all(implies(N <= n, nnorm(V, u(n) - l) < e) for n in nat) for N in nat)) for e in real))
    d0: nlimit(V, u, l, sequentially) == tendsto_real(lambda n: nnorm(V, u(n) - l), 0, sequentially) = L.nlimit_def
    d1: tendsto_real(lambda n: nnorm(V, u(n) - l), 0, sequentially) == all(implies(0 < e, any(all(implies(N <= n, abs(nnorm(V, u(n) - l) - 0) < e) for n in nat) for N in nat)) for e in real) = L.reallim_sequentially
    for n in nat:
        p: u(n) in nset(V) = um
        d: u(n) - l in nset(V) = L.ns_sub(sv, p, lm)
        n0: 0 <= nnorm(V, u(n) - l) = L.ns_nonneg(sv, d)
        z0: nnorm(V, u(n) - l) - 0 == nnorm(V, u(n) - l) = ring
        ab0: abs(nnorm(V, u(n) - l)) == nnorm(V, u(n) - l) = by(L.real_abs_pos_eq, n0)
        ab: abs(nnorm(V, u(n) - l) - 0) == nnorm(V, u(n) - l) = by(z0, ab0)
    ab_: all(abs(nnorm(V, u(n) - l) - 0) == nnorm(V, u(n) - l) for n in nat) = auto(ab)
    return by(d0, d1, ab_)


@theorem(theory="banach_spaces")
def banach_ncauchy_parts(V: "('a set, 'a ⇒ real) prod", u: "nat ⇒ 'a"):
    """A Cauchy sequence lies in the space and its terms come together."""
    h = given(ncauchy(V, u))
    show(all(u(n) in nset(V) for n in nat) and all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(V, u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real))
    return by(L.ncauchy_def, h)


@theorem(theory="banach_spaces")
def banach_nlimit_ncauchy(V: "('a set, 'a ⇒ real) prod", u: "nat ⇒ 'a", l: a):
    """A convergent sequence is a Cauchy sequence."""
    sv, um, lm, lu = given(is_semi_nspace(V), all(u(n) in nset(V) for n in nat), l in nset(V), nlimit(V, u, l, sequentially))
    show(ncauchy(V, u))
    eq = banach_nlimit_sequentially(sv, um, lm)
    lim: all(implies(0 < e, any(all(implies(N <= n, nnorm(V, u(n) - l) < e) for n in nat) for N in nat)) for e in real) = by(eq, lu)
    for e in real:
        if 0 < e:
            e2: 0 < e / 2 = linarith
            ex: any(all(implies(N <= n, nnorm(V, u(n) - l) < e / 2) for n in nat) for N in nat) = lim(e / 2)
            N, hN = choose(ex)
            for i in nat:
                for j in nat:
                    if N <= i:
                        if N <= j:
                            x: nnorm(V, u(i) - l) < e / 2 = hN
                            y: nnorm(V, u(j) - l) < e / 2 = hN
                            pi_: u(i) in nset(V) = um
                            pj: u(j) in nset(V) = um
                            d1: u(i) - l in nset(V) = L.ns_sub(sv, pi_, lm)
                            d2: l - u(j) in nset(V) = L.ns_sub(sv, lm, pj)
                            ee: u(i) - u(j) == u(i) - l + (l - u(j)) = L.vs_regroup(L.ns_vset(sv))
                            tr: nnorm(V, u(i) - l + (l - u(j))) <= nnorm(V, u(i) - l) + nnorm(V, l - u(j)) = L.ns_triangle(sv, d1, d2)
                            sw: nnorm(V, l - u(j)) == nnorm(V, u(j) - l) = L.vs_norm_swap(sv, lm, pj)
                            nx: nnorm(V, u(i) - u(j)) == nnorm(V, u(i) - l + (l - u(j))) = by(ee)
                            fin: nnorm(V, u(i) - u(j)) < e = by(linarith, nx, tr, sw, x, y)
            r: any(all(all(implies(N <= i, implies(N <= j, nnorm(V, u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat) = by(witness=N)
    both: all(u(n) in nset(V) for n in nat) and all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(V, u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = L.conjI
    return by(L.ncauchy_def, both)


@theorem(theory="banach_spaces")
def banach_finite_bound(f: "nat ⇒ real", N: nat):
    """Finitely many reals have a common upper bound."""
    show(any(all(implies(n < N, f(n) <= B) for n in nat) for B in real))
    match N:
        case 0:
            for n in nat:
                if n < 0:
                    nn: n < 0
                    no: False = by(linarith, nn)
                    bad: f(n) <= 0 = auto(no)
            r: all(implies(n < 0, f(n) <= 0) for n in nat) = auto
            return by(r, witness=0)
        case Suc(m):
            ih = banach_finite_bound(f, m)
            B, hB = choose(ih)
            for n in nat:
                if n < m + 1:
                    if n < m:
                        c: f(n) <= B = hB
                        o1: f(n) <= B or f(n) <= f(m) = auto(c)
                        d1: f(n) <= max(B, f(m)) = by(L.real_le_max, o1)
                    if ~(n < m):
                        em: n == m = by(arith, n < m + 1, ~(n < m))
                        fe: f(n) == f(m) = by(em)
                        rf: f(n) <= f(m) = linarith(fe)
                        o2: f(n) <= B or f(n) <= f(m) = auto(rf)
                        d2: f(n) <= max(B, f(m)) = by(L.real_le_max, o2)
                    d3: f(n) <= max(B, f(m)) = by(taut, d1, d2)
            r: all(implies(n < m + 1, f(n) <= max(B, f(m))) for n in nat) = auto
            return by(r, witness=max(B, f(m)))


@theorem(theory="banach_spaces")
def banach_ncauchy_bounded(V: "('a set, 'a ⇒ real) prod", u: "nat ⇒ 'a"):
    """A Cauchy sequence is bounded."""
    sv, cu = given(is_semi_nspace(V), ncauchy(V, u))
    show(any(all(nnorm(V, u(n)) <= B for n in nat) for B in real))
    pp = banach_ncauchy_parts(cu)
    um: all(u(n) in nset(V) for n in nat) = L.conjD1(pp)
    cc: all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(V, u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = L.conjD2(pp)
    one: real(0) < 1 = linarith
    ex: any(all(all(implies(N <= i, implies(N <= j, nnorm(V, u(i) - u(j)) < 1)) for j in nat) for i in nat) for N in nat) = cc
    N, hN = choose(ex)
    fb = banach_finite_bound(f=lambda n: nnorm(V, u(n)), N=N)
    B, hB = choose(fb)
    pN: u(N) in nset(V) = um
    for n in nat:
        pn: u(n) in nset(V) = um
        if n < N:
            c: nnorm(V, u(n)) <= B = hB
            o1: nnorm(V, u(n)) <= B or nnorm(V, u(n)) <= nnorm(V, u(N)) + 1 = auto(c)
            d1: nnorm(V, u(n)) <= max(B, nnorm(V, u(N)) + 1) = by(L.real_le_max, o1)
        if ~(n < N):
            ge: N <= n = by(arith, ~(n < N))
            le_: N <= N = by(arith)
            x: nnorm(V, u(n) - u(N)) < 1 = hN
            nd: abs(nnorm(V, u(n)) - nnorm(V, u(N))) <= nnorm(V, u(n) - u(N)) = banach_norm_diff(sv, pn, pN)
            bb: -(nnorm(V, u(n) - u(N))) <= nnorm(V, u(n)) - nnorm(V, u(N)) and nnorm(V, u(n)) - nnorm(V, u(N)) <= nnorm(V, u(n) - u(N)) = by(L.real_abs_bounds, nd)
            up: nnorm(V, u(n)) - nnorm(V, u(N)) <= nnorm(V, u(n) - u(N)) = L.conjD2(bb)
            ab: nnorm(V, u(n)) <= nnorm(V, u(N)) + 1 = by(linarith, up, x)
            o2: nnorm(V, u(n)) <= B or nnorm(V, u(n)) <= nnorm(V, u(N)) + 1 = auto(ab)
            d2: nnorm(V, u(n)) <= max(B, nnorm(V, u(N)) + 1) = by(L.real_le_max, o2)
        d3: nnorm(V, u(n)) <= max(B, nnorm(V, u(N)) + 1) = by(taut, d1, d2)
    r: all(nnorm(V, u(n)) <= max(B, nnorm(V, u(N)) + 1) for n in nat) = auto
    return by(r, witness=max(B, nnorm(V, u(N)) + 1))


@theorem(theory="banach_spaces")
def banach_cauchy_subsequence(V: "('a set, 'a ⇒ real) prod", u: "nat ⇒ 'a", r: "nat ⇒ nat", l: a):
    """A Cauchy sequence with a convergent subsequence converges."""
    sv, cu, sm, lm, lr = given(is_semi_nspace(V), ncauchy(V, u), all(implies(i < j, r(i) < r(j)) for i in nat for j in nat),
                               l in nset(V), nlimit(V, lambda n: u(r(n)), l, sequentially))
    show(nlimit(V, u, l, sequentially))
    pp = banach_ncauchy_parts(cu)
    um: all(u(n) in nset(V) for n in nat) = L.conjD1(pp)
    cc: all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(V, u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = L.conjD2(pp)
    for n in nat:
        a1: u(r(n)) in nset(V) = um
    rm: all(u(r(n)) in nset(V) for n in nat) = auto(a1)
    eq = banach_nlimit_sequentially(sv, rm, lm)
    lim: all(implies(0 < e, any(all(implies(N <= n, nnorm(V, u(r(n)) - l) < e) for n in nat) for N in nat)) for e in real) = by(eq, lr)
    for e in real:
        if 0 < e:
            e2: 0 < e / 2 = linarith
            ex1: any(all(all(implies(N <= i, implies(N <= j, nnorm(V, u(i) - u(j)) < e / 2)) for j in nat) for i in nat) for N in nat) = cc(e / 2)
            M, hM = choose(ex1)
            ex2: any(all(implies(N <= n, nnorm(V, u(r(n)) - l) < e / 2) for n in nat) for N in nat) = lim(e / 2)
            K, hK = choose(ex2)
            for n in nat:
                if M <= n:
                    k = M + K
                    kM: M <= M + K = linarith
                    kK: K <= M + K = linarith
                    ge: M + K <= r(M + K) = L.seq_strict_mono_ge(sm)
                    rk: M <= r(M + K) = by(arith, ge)
                    x: nnorm(V, u(n) - u(r(M + K))) < e / 2 = hM
                    y: nnorm(V, u(r(M + K)) - l) < e / 2 = hK
                    pn: u(n) in nset(V) = um
                    pk: u(r(M + K)) in nset(V) = um
                    d1: u(n) - u(r(M + K)) in nset(V) = L.ns_sub(sv, pn, pk)
                    d2: u(r(M + K)) - l in nset(V) = L.ns_sub(sv, pk, lm)
                    ee: u(n) - l == u(n) - u(r(M + K)) + (u(r(M + K)) - l) = L.vs_regroup(L.ns_vset(sv))
                    tr: nnorm(V, u(n) - u(r(M + K)) + (u(r(M + K)) - l)) <= nnorm(V, u(n) - u(r(M + K))) + nnorm(V, u(r(M + K)) - l) = L.ns_triangle(sv, d1, d2)
                    nx: nnorm(V, u(n) - l) == nnorm(V, u(n) - u(r(M + K)) + (u(r(M + K)) - l)) = by(ee)
                    fin: nnorm(V, u(n) - l) < e = by(linarith, nx, tr, x, y)
            w: any(all(implies(N <= n, nnorm(V, u(n) - l) < e) for n in nat) for N in nat) = by(witness=M)
    done: all(implies(0 < e, any(all(implies(N <= n, nnorm(V, u(n) - l) < e) for n in nat) for N in nat)) for e in real) = auto(w)
    eq2 = banach_nlimit_sequentially(sv, um, lm)
    return by(eq2, done)


# --- series --------------------------------------------------------------------------------------


@theorem(theory="banach_spaces")
def banach_vec_psum_in(V: "('a set, 'a ⇒ real) prod", u: "nat ⇒ 'a", n: nat):
    """Partial sums of vectors of the space lie in the space."""
    sv, um = given(is_semi_nspace(V), all(u(i) in nset(V) for i in nat))
    show(vec_psum(u, n) in nset(V))
    match n:
        case 0:
            u0: u(0) in nset(V) = um
            z: scale(0, u(0)) in nset(V) = L.ns_scale(sv, u0)
            e: vec_psum(u, 0) == scale(0, u(0)) = L.vec_psum_def_1
            return by(z, e)
        case Suc(m):
            ih: vec_psum(u, m) in nset(V) = banach_vec_psum_in(V, u, m)
            um_: u(m) in nset(V) = um
            z: vec_psum(u, m) + u(m) in nset(V) = L.ns_add(sv, ih, um_)
            e: vec_psum(u, Suc(m)) == vec_psum(u, m) + u(m) = L.vec_psum_def_2
            k: m + 1 == Suc(m) = by(arith)
            return by(k, z, e)


@theorem(theory="banach_spaces")
def banach_vs_add_sub_swap(S: Set[a], p: a, q: a, l: a):
    """A rearrangement of a sum of differences."""
    h = given(is_vset(S))
    show(p + q - l == p - l + q)
    m1: p + q - l == p + q + scale(-1, l) = L.vs_minus(h)
    m2: p - l == p + scale(-1, l) = L.vs_minus(h)
    a1: p + q + scale(-1, l) == p + (q + scale(-1, l)) = L.vs_assoc(h)
    a2: p + scale(-1, l) + q == p + (scale(-1, l) + q) = L.vs_assoc(h)
    c: q + scale(-1, l) == scale(-1, l) + q = L.vs_comm(h)
    return by(m1, m2, a1, a2, c)


@theorem(theory="banach_spaces")
def banach_psum_increment(V: "('a set, 'a ⇒ real) prod", u: "nat ⇒ 'a", i: nat, k: nat):
    """A difference of partial sums is below the difference of the partial sums of the norms."""
    sv, um = given(is_semi_nspace(V), all(u(j) in nset(V) for j in nat))
    show(nnorm(V, vec_psum(u, i + k) - vec_psum(u, i)) <= vec_psum(lambda j: nnorm(V, u(j)), i + k) - vec_psum(lambda j: nnorm(V, u(j)), i))
    match k:
        case 0:
            pin: vec_psum(u, i) in nset(V) = banach_vec_psum_in(sv, um)
            e: i + 0 == i = by(arith)
            vv = L.ns_vset(sv)
            ss: vec_psum(u, i) - vec_psum(u, i) == scale(0, vec_psum(u, i)) = L.vs_sub_self(vv)
            zn: nnorm(V, scale(0, vec_psum(u, i))) == 0 = L.ns_zero_norm(sv)
            z: nnorm(V, vec_psum(u, i + 0) - vec_psum(u, i)) == 0 = by(e, ss, zn)
            r: vec_psum(lambda j: nnorm(V, u(j)), i + 0) == vec_psum(lambda j: nnorm(V, u(j)), i) = by(e)
            return linarith(z, r)
        case Suc(m):
            ih: nnorm(V, vec_psum(u, i + m) - vec_psum(u, i)) <= vec_psum(lambda j: nnorm(V, u(j)), i + m) - vec_psum(lambda j: nnorm(V, u(j)), i) = banach_psum_increment(V, u, i, m)
            pin: vec_psum(u, i) in nset(V) = banach_vec_psum_in(sv, um)
            es: i + (m + 1) == Suc(i + m) = by(arith)
            e1: vec_psum(u, Suc(i + m)) == vec_psum(u, i + m) + u(i + m) = L.vec_psum_def_2
            e2: vec_psum(lambda j: nnorm(V, u(j)), Suc(i + m)) == vec_psum(lambda j: nnorm(V, u(j)), i + m) + nnorm(V, u(i + m)) = L.vec_psum_def_2
            pm: vec_psum(u, i + m) in nset(V) = banach_vec_psum_in(sv, um)
            um_: u(i + m) in nset(V) = um
            d: vec_psum(u, i + m) - vec_psum(u, i) in nset(V) = L.ns_sub(sv, pm, pin)
            sw: vec_psum(u, i + m) + u(i + m) - vec_psum(u, i) == vec_psum(u, i + m) - vec_psum(u, i) + u(i + m) = banach_vs_add_sub_swap(L.ns_vset(sv))
            tr: nnorm(V, vec_psum(u, i + m) - vec_psum(u, i) + u(i + m)) <= nnorm(V, vec_psum(u, i + m) - vec_psum(u, i)) + nnorm(V, u(i + m)) = L.ns_triangle(sv, d, um_)
            lhs: vec_psum(u, i + (m + 1)) - vec_psum(u, i) == vec_psum(u, i + m) - vec_psum(u, i) + u(i + m) = by(es, e1, sw)
            nx: nnorm(V, vec_psum(u, i + (m + 1)) - vec_psum(u, i)) == nnorm(V, vec_psum(u, i + m) - vec_psum(u, i) + u(i + m)) = by(lhs)
            rx: vec_psum(lambda j: nnorm(V, u(j)), i + (m + 1)) == vec_psum(lambda j: nnorm(V, u(j)), i + m) + nnorm(V, u(i + m)) = by(es, e2)
            return by(linarith, nx, tr, ih, rx)


@theorem(theory="banach_spaces")
def banach_increasing_from(u: "nat ⇒ real", n: nat):
    """A sequence increasing step by step is increasing."""
    inc = given(all(u(k) <= u(Suc(k)) for k in nat))
    show(u(0) <= u(n))
    a0: u(0) <= u(0 + n) = L.real_step_mono(inc)
    e: 0 + n == n = by(arith)
    return by(e, a0)


@theorem(theory="banach_spaces")
def banach_abs_between(l: real, y: real, B: real):
    """Terms between two values are close when the values are."""
    h1, h2 = given(l <= y, y <= B)
    show(abs(y) <= max(abs(B), abs(l)))
    k1: abs(B) <= abs(B) = linarith
    b1: -(abs(B)) <= B and B <= abs(B) = by(L.real_abs_bounds, k1)
    k2: abs(l) <= abs(l) = linarith
    b2: -(abs(l)) <= l and l <= abs(l) = by(L.real_abs_bounds, k2)
    b12: B <= abs(B) = L.conjD2(b1)
    b21: -(abs(l)) <= l = L.conjD1(b2)
    a1: y <= abs(B) = by(linarith, b12, h2)
    a2: -y <= abs(l) = by(linarith, b21, h1)
    o1: y <= max(abs(B), abs(l)) = by(L.real_le_max, auto(a1))
    o2: -y <= max(abs(B), abs(l)) = by(L.real_le_max, auto(a2))
    both: -(max(abs(B), abs(l))) <= y and y <= max(abs(B), abs(l)) = by(linarith, o1, o2)
    return by(L.real_abs_bounds, both)


@theorem(theory="banach_spaces")
def banach_increasing_bounded(u: "nat ⇒ real", B: real):
    """An increasing sequence that is bounded above converges."""
    inc, bd = given(all(u(n) <= u(Suc(n)) for n in nat), all(u(n) <= B for n in nat))
    show(any(tendsto_real(u, s, sequentially) for s in real))
    for y in real:
        if y in image(u, Set[nat].univ):
            im: y in image(u, Set[nat].univ)
            ex: any(y == u(n) and n in Set[nat].univ for n in nat) = by(L.in_image, im)
            n, hn = choose(ex)
            e: y == u(n) = auto
            b: u(n) <= B = bd
            m: u(0) <= u(n) = banach_increasing_from(inc)
            r: abs(y) <= max(abs(B), abs(u(0))) = banach_abs_between(u(0), y, B)
    rb: any(all(implies(y in image(u, Set[nat].univ), abs(y) <= C) for y in real) for C in real) = by(auto(r), witness=max(abs(B), abs(u(0))))
    bb: real_bounded(image(u, Set[nat].univ)) = by(L.real_bounded_def, rb)
    either: all(u(n) <= u(Suc(n)) for n in nat) or all(u(Suc(n)) <= u(n) for n in nat) = auto(inc)
    return L.convergent_real_bounded_monotone(bb, either)


@theorem(theory="banach_spaces")
def banach_series_converges(V: "('a set, 'a ⇒ real) prod", u: "nat ⇒ 'a", B: real):
    """In a Banach space an absolutely summable series converges."""
    bv, um, bd = given(is_semi_banach(V), all(u(i) in nset(V) for i in nat), all(vec_psum(lambda j: nnorm(V, u(j)), n) <= B for n in nat))
    show(any(l in nset(V) and nlimit(V, vec_psum(u), l, sequentially) for l in va))
    pp: is_semi_nspace(V) and all(implies(ncauchy(V, w), any(l in nset(V) and nlimit(V, w, l, sequentially) for l in va)) for w in seqs) = by(L.is_semi_banach_def, bv)
    sv: is_semi_nspace(V) = L.conjD1(pp)
    cp: all(implies(ncauchy(V, w), any(l in nset(V) and nlimit(V, w, l, sequentially) for l in va)) for w in seqs) = L.conjD2(pp)
    for n in nat:
        x: vec_psum(u, n) in nset(V) = banach_vec_psum_in(sv, um)
        un: u(n) in nset(V) = um
        n0: 0 <= nnorm(V, u(n)) = L.ns_nonneg(sv, un)
        st: vec_psum(lambda j: nnorm(V, u(j)), Suc(n)) == vec_psum(lambda j: nnorm(V, u(j)), n) + nnorm(V, u(n)) = L.vec_psum_def_2
        mono: vec_psum(lambda j: nnorm(V, u(j)), n) <= vec_psum(lambda j: nnorm(V, u(j)), Suc(n)) = by(linarith, st, n0)
    pm: all(vec_psum(u, n) in nset(V) for n in nat) = auto(x)
    inc: all(vec_psum(lambda j: nnorm(V, u(j)), n) <= vec_psum(lambda j: nnorm(V, u(j)), Suc(n)) for n in nat) = auto(mono)
    lim: any(tendsto_real(lambda n: vec_psum(lambda j: nnorm(V, u(j)), n), s, sequentially) for s in real) = banach_increasing_bounded(inc, bd)
    s, hs = choose(lim)
    ce: all(implies(0 < e, any(all(implies(N <= n, abs(vec_psum(lambda j: nnorm(V, u(j)), n) - s) < e) for n in nat) for N in nat)) for e in real) = by(L.reallim_sequentially, hs)
    for e in real:
        if 0 < e:
            e2: 0 < e / 2 = linarith
            ex: any(all(implies(N <= n, abs(vec_psum(lambda j: nnorm(V, u(j)), n) - s) < e / 2) for n in nat) for N in nat) = ce(e / 2)
            N, hN = choose(ex)
            for i in nat:
                for j in nat:
                    if N <= i:
                        if N <= j:
                            a1: abs(vec_psum(lambda k: nnorm(V, u(k)), i) - s) < e / 2 = hN
                            a2: abs(vec_psum(lambda k: nnorm(V, u(k)), j) - s) < e / 2 = hN
                            b1: -(e / 2) < vec_psum(lambda k: nnorm(V, u(k)), i) - s and vec_psum(lambda k: nnorm(V, u(k)), i) - s < e / 2 = by(L.real_abs_lt, a1)
                            b2: -(e / 2) < vec_psum(lambda k: nnorm(V, u(k)), j) - s and vec_psum(lambda k: nnorm(V, u(k)), j) - s < e / 2 = by(L.real_abs_lt, a2)
                            il: -(e / 2) < vec_psum(lambda k: nnorm(V, u(k)), i) - s = L.conjD1(b1)
                            iu: vec_psum(lambda k: nnorm(V, u(k)), i) - s < e / 2 = L.conjD2(b1)
                            jl: -(e / 2) < vec_psum(lambda k: nnorm(V, u(k)), j) - s = L.conjD1(b2)
                            ju: vec_psum(lambda k: nnorm(V, u(k)), j) - s < e / 2 = L.conjD2(b2)
                            if i <= j:
                                le1: i <= j
                                k = j - i
                                ek: i + (j - i) == j = by(arith, le1)
                                inc1: nnorm(V, vec_psum(u, i + (j - i)) - vec_psum(u, i)) <= vec_psum(lambda k: nnorm(V, u(k)), i + (j - i)) - vec_psum(lambda k: nnorm(V, u(k)), i) = banach_psum_increment(sv, um)
                                inc2: nnorm(V, vec_psum(u, j) - vec_psum(u, i)) <= vec_psum(lambda k: nnorm(V, u(k)), j) - vec_psum(lambda k: nnorm(V, u(k)), i) = by(ek, inc1)
                                xi: vec_psum(u, i) in nset(V) = pm
                                xj: vec_psum(u, j) in nset(V) = pm
                                sw: nnorm(V, vec_psum(u, i) - vec_psum(u, j)) == nnorm(V, vec_psum(u, j) - vec_psum(u, i)) = L.vs_norm_swap(sv, xi, xj)
                                q1: nnorm(V, vec_psum(u, i) - vec_psum(u, j)) < e = by(linarith, sw, inc2, ju, il)
                            if ~(i <= j):
                                le2: j <= i = by(arith, ~(i <= j))
                                ek2: j + (i - j) == i = by(arith, le2)
                                inc3: nnorm(V, vec_psum(u, j + (i - j)) - vec_psum(u, j)) <= vec_psum(lambda k: nnorm(V, u(k)), j + (i - j)) - vec_psum(lambda k: nnorm(V, u(k)), j) = banach_psum_increment(sv, um)
                                inc4: nnorm(V, vec_psum(u, i) - vec_psum(u, j)) <= vec_psum(lambda k: nnorm(V, u(k)), i) - vec_psum(lambda k: nnorm(V, u(k)), j) = by(ek2, inc3)
                                q2: nnorm(V, vec_psum(u, i) - vec_psum(u, j)) < e = by(linarith, inc4, iu, jl)
                            fin: nnorm(V, vec_psum(u, i) - vec_psum(u, j)) < e = by(taut, q1, q2)
            r: any(all(all(implies(N <= i, implies(N <= j, nnorm(V, vec_psum(u, i) - vec_psum(u, j)) < e)) for j in nat) for i in nat) for N in nat) = by(witness=N)
    cc: all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(V, vec_psum(u, i) - vec_psum(u, j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = auto(r)
    both: all(vec_psum(u, n) in nset(V) for n in nat) and all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(V, vec_psum(u, i) - vec_psum(u, j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = L.conjI
    nc: ncauchy(V, vec_psum(u)) = by(L.ncauchy_def, both)
    k = cp(vec_psum(u))
    return k


@theorem(theory="banach_spaces")
def banach_psum_telescope(V: "('a set, 'a ⇒ real) prod", v: "nat ⇒ 'a", w: "nat ⇒ 'a", k: nat):
    """The partial sums of the differences of a sequence give its terms."""
    sv, wm, z, st, vm = given(is_semi_nspace(V), all(w(i) in nset(V) for i in nat), v(0) == w(0),
                              all(v(Suc(i)) == w(Suc(i)) - w(i) for i in nat), all(v(i) in nset(V) for i in nat))
    show(vec_psum(v, Suc(k)) == w(k))
    match k:
        case 0:
            e1: vec_psum(v, Suc(0)) == vec_psum(v, 0) + v(0) = L.vec_psum_def_2
            e2: vec_psum(v, 0) == scale(0, v(0)) = L.vec_psum_def_1
            e3: scale(0, v(0)) + v(0) == v(0) = L.vs_zero_add(L.ns_vset(sv))
            return by(e1, e2, e3, z)
        case Suc(m):
            ih: vec_psum(v, Suc(m)) == w(m) = banach_psum_telescope(V, v, w, m)
            e1: vec_psum(v, Suc(Suc(m))) == vec_psum(v, Suc(m)) + v(Suc(m)) = L.vec_psum_def_2
            k1: m + 1 == Suc(m) = by(arith)
            s0: v(m + 1) == w(m + 1) - w(m) = st
            s1: v(Suc(m)) == w(Suc(m)) - w(m) = by(k1, s0)
            e3: w(m) + (w(Suc(m)) - w(m)) == w(Suc(m)) = L.vs_add_sub(L.ns_vset(sv))
            t: vec_psum(v, Suc(Suc(m))) == w(Suc(m)) = by(e1, ih, s1, e3)
            k2: m + 1 + 1 == Suc(Suc(m)) = by(arith)
            return by(k1, k2, t)


@theorem(theory="banach_spaces")
def banach_half_powers(n: nat):
    """The powers of a half are positive and halve."""
    show(0 < power(real(1) / 2, n) and power(real(1) / 2, Suc(n)) == power(real(1) / 2, n) / 2)
    half: 0 < real(1) / 2 = linarith
    p: 0 < power(real(1) / 2, n) = L.real_pow_lt(half)
    q: power(real(1) / 2, Suc(n)) == real(1) / 2 * power(real(1) / 2, n) = L.real_nat_power_def_2
    r: power(real(1) / 2, Suc(n)) == power(real(1) / 2, n) / 2 = by(linarith, q)
    return L.conjI(p, r)


@theorem(theory="banach_spaces")
def banach_fast_norm_sums(a: "nat ⇒ real", k: nat):
    """Partial sums of a sequence whose terms after the first are below the powers of a half."""
    a0, hs = given(0 <= a(0), all(a(Suc(i)) <= power(real(1) / 2, i) for i in nat))
    show(vec_psum(a, Suc(k)) <= a(0) + 2 - 2 * power(real(1) / 2, k))
    match k:
        case 0:
            e1: vec_psum(a, Suc(0)) == vec_psum(a, 0) + a(0) = L.vec_psum_def_2
            e2: vec_psum(a, 0) == scale(0, a(0)) = L.vec_psum_def_1
            e3: scale(0, a(0)) == 0 * a(0) = L.real_scale_def
            e4: 0 * a(0) == 0 = ring
            p: power(real(1) / 2, 0) == 1 = L.real_nat_power_def_1
            z: scale(0, a(0)) == 0 = by(e3, e4)
            v: vec_psum(a, Suc(0)) == 0 + a(0) = by(e1, e2, z)
            return by(linarith, v, p)
        case Suc(m):
            ih: vec_psum(a, Suc(m)) <= a(0) + 2 - 2 * power(real(1) / 2, m) = banach_fast_norm_sums(a, m)
            e1: vec_psum(a, Suc(Suc(m))) == vec_psum(a, Suc(m)) + a(Suc(m)) = L.vec_psum_def_2
            k1: m + 1 == Suc(m) = by(arith)
            s0: a(m + 1) <= power(real(1) / 2, m) = hs
            s: a(Suc(m)) <= power(real(1) / 2, m) = by(k1, s0)
            hp = banach_half_powers(m)
            h: power(real(1) / 2, Suc(m)) == power(real(1) / 2, m) / 2 = L.conjD2(hp)
            t: vec_psum(a, Suc(Suc(m))) <= a(0) + 2 - 2 * power(real(1) / 2, Suc(m)) = by(linarith, e1, ih, s, h)
            k2: m + 1 + 1 == Suc(Suc(m)) = by(arith)
            return by(k1, k2, t)


@theorem(theory="banach_spaces")
def banach_nat_step(r: "nat ⇒ nat", i: nat, d: nat):
    """A sequence increasing at each step is increasing."""
    h = given(all(r(k) < r(Suc(k)) for k in nat))
    show(r(i) < r(i + Suc(d)))
    match d:
        case 0:
            e: i + Suc(0) == Suc(i) = by(arith)
            s: r(i) < r(Suc(i)) = h
            e2: i + Suc(0) == Suc(i) = by(arith)
            return by(e2, s)
        case Suc(m):
            ih: r(i) < r(i + Suc(m)) = banach_nat_step(r, i, m)
            s: r(i + Suc(m)) < r(i + Suc(m) + 1) = h
            e: i + Suc(Suc(m)) == i + Suc(m) + 1 = by(arith)
            t0: r(i) < r(i + Suc(m) + 1) = by(arith, ih, s)
            t: r(i) < r(i + Suc(Suc(m))) = by(e, t0)
            k: m + 1 + 1 == Suc(Suc(m)) = by(arith)
            return by(k, t)


@theorem(theory="banach_spaces")
def banach_nat_strict(r: "nat ⇒ nat"):
    """A strictly increasing sequence of naturals is strictly monotone."""
    h = given(all(r(k) < r(Suc(k)) for k in nat))
    show(all(implies(i < j, r(i) < r(j)) for i in nat for j in nat))
    for i in nat:
        for j in nat:
            if i < j:
                e: i + Suc(j - i - 1) == j = by(arith, i < j)
                s: r(i) < r(i + Suc(j - i - 1)) = banach_nat_step(h)
                t: r(i) < r(j) = by(e, s)
    return auto(t)


@theorem(theory="banach_spaces")
def banach_nat_at(P: "nat ⇒ bool", k: nat):
    """A strictly increasing sequence of naturals is at least its index."""
    h0, hs = given(P(0), all(P(Suc(m)) for m in nat))
    show(P(k))
    match k:
        case 0:
            return h0
        case Suc(j):
            r: P(j + 1) = hs
            return r


@theorem(theory="banach_spaces")
def banach_nat_all(P: "nat ⇒ bool"):
    """A strictly increasing sequence of naturals is at least its index, at every index."""
    h0, hs = given(P(0), all(P(Suc(m)) for m in nat))
    show(all(P(k) for k in nat))
    for k in nat:
        r: P(k) = banach_nat_at(h0, hs)
    return auto(r)


@theorem(theory="banach_spaces")
def banach_complete_of_series(V: "('a set, 'a ⇒ real) prod"):
    """A normed space in which every absolutely summable series converges is complete."""
    sv, ser = given(is_semi_nspace(V), all(implies(all(u(i) in nset(V) for i in nat),
                                             implies(any(all(vec_psum(lambda j: nnorm(V, u(j)), n) <= B for n in nat) for B in real),
                                                     any(l in nset(V) and nlimit(V, vec_psum(u), l, sequentially) for l in va))) for u in seqs))
    show(is_semi_banach(V))
    for u in seqs:
        if ncauchy(V, u):
            cu: ncauchy(V, u)
            pp = banach_ncauchy_parts(cu)
            um: all(u(n) in nset(V) for n in nat) = L.conjD1(pp)
            cc: all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(V, u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = L.conjD2(pp)
            for k in nat:
                hp = banach_half_powers(k)
                p: 0 < power(real(1) / 2, k) = L.conjD1(hp)
                kk = cc(power(real(1) / 2, k))
                ex: any(all(all(implies(N <= i, implies(N <= j, nnorm(V, u(i) - u(j)) < power(real(1) / 2, k))) for j in nat) for i in nat) for N in nat) = kk
            exs: all(any(all(all(implies(N <= i, implies(N <= j, nnorm(V, u(i) - u(j)) < power(real(1) / 2, k))) for j in nat) for i in nat) for N in nat) for k in nat) = auto(ex)
            sk: any(all(all(all(implies(N(k) <= i, implies(N(k) <= j, nnorm(V, u(i) - u(j)) < power(real(1) / 2, k))) for j in nat) for i in nat) for k in nat) for N in Fn[nat, nat]) = by(L.skolem_thm, exs)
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
            for k in nat:
                s1: r(Suc(k)) == r(k) + (N(Suc(k)) + 1) = step
                inc: r(k) < r(Suc(k)) = by(arith, s1)
                sb: N(Suc(k)) <= r(Suc(k)) = by(arith, s1)
            incs: all(r(k) < r(Suc(k)) for k in nat) = auto(inc)
            sbs: all(N(Suc(k)) <= r(Suc(k)) for k in nat) = auto(sb)
            g0: N(0) <= r(0) = by(arith, r0, s0)
            bigs: all(N(k) <= r(k) for k in nat) = banach_nat_all(lambda k: N(k) <= r(k), g0, sbs)
            sm: all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) = banach_nat_strict(incs)

            def v(k: nat):
                return u(r(0)) if k == 0 else u(r(k)) - u(r(k - 1))

            v0: v(0) == u(r(0)) = L.if_P1
            for k in nat:
                nz: ~(Suc(k) == 0) = by(arith)
                c1: v(Suc(k)) == (u(r(0)) if Suc(k) == 0 else u(r(Suc(k))) - u(r(Suc(k) - 1))) = auto
                c2: (u(r(0)) if Suc(k) == 0 else u(r(Suc(k))) - u(r(Suc(k) - 1))) == u(r(Suc(k))) - u(r(Suc(k) - 1)) = L.if_not_P1(nz)
                c3: Suc(k) - 1 == k = by(arith)
                vs: v(Suc(k)) == u(r(Suc(k))) - u(r(k)) = by(c1, c2, c3)
            vst: all(v(Suc(k)) == u(r(Suc(k))) - u(r(k)) for k in nat) = auto(vs)
            a0: u(r(0)) in nset(V) = um
            m0: v(0) in nset(V) = by(v0, a0)
            for k in nat:
                a1: u(r(Suc(k))) in nset(V) = um
                a2: u(r(k)) in nset(V) = um
                a3: u(r(Suc(k))) - u(r(k)) in nset(V) = L.ns_sub(sv, a1, a2)
                w1: v(Suc(k)) == u(r(Suc(k))) - u(r(k)) = vs
                m1: v(Suc(k)) in nset(V) = by(w1, a3)
            ms: all(v(Suc(k)) in nset(V) for k in nat) = auto(m1)
            vm: all(v(k) in nset(V) for k in nat) = banach_nat_all(lambda k: v(k) in nset(V), m0, ms)
            for k in nat:
                ur: u(r(k)) in nset(V) = um
            urm: all(u(r(k)) in nset(V) for k in nat) = auto(ur)
            for k in nat:
                tel: vec_psum(v, Suc(k)) == u(r(k)) = banach_psum_telescope(sv, urm, v0, vst, vm)
            for k in nat:
                b1: N(k) <= r(k) = bigs
                b2: r(k) < r(Suc(k)) = incs
                b3: N(k) <= r(Suc(k)) = by(arith, b1, b2)
                t1: nnorm(V, u(r(Suc(k))) - u(r(k))) < power(real(1) / 2, k) = hN
                w: v(Suc(k)) == u(r(Suc(k))) - u(r(k)) = vs
                nx: nnorm(V, v(Suc(k))) == nnorm(V, u(r(Suc(k))) - u(r(k))) = by(w)
                t2: nnorm(V, v(Suc(k))) <= power(real(1) / 2, k) = by(linarith, nx, t1)
            terms: all(nnorm(V, v(Suc(k))) <= power(real(1) / 2, k) for k in nat) = auto(t2)
            first: v(0) in nset(V) = vm
            n0: 0 <= nnorm(V, v(0)) = L.ns_nonneg(sv, first)
            for n in nat:
                un: v(n) in nset(V) = vm
                nn: 0 <= nnorm(V, v(n)) = L.ns_nonneg(sv, un)
                st: vec_psum(lambda j: nnorm(V, v(j)), Suc(n)) == vec_psum(lambda j: nnorm(V, v(j)), n) + nnorm(V, v(n)) = L.vec_psum_def_2
                fs: vec_psum(lambda j: nnorm(V, v(j)), Suc(n)) <= nnorm(V, v(0)) + 2 - 2 * power(real(1) / 2, n) = banach_fast_norm_sums(n0, terms)
                hp = banach_half_powers(n)
                pw: 0 < power(real(1) / 2, n) = L.conjD1(hp)
                bnd: vec_psum(lambda j: nnorm(V, v(j)), n) <= nnorm(V, v(0)) + 2 = by(linarith, st, nn, fs, pw)
            bnds: all(vec_psum(lambda j: nnorm(V, v(j)), n) <= nnorm(V, v(0)) + 2 for n in nat) = auto(bnd)
            exb: any(all(vec_psum(lambda j: nnorm(V, v(j)), n) <= B for n in nat) for B in real) = by(auto(bnds), witness=nnorm(V, v(0)) + 2)
            s_ = ser(v)
            sres: any(l in nset(V) and nlimit(V, vec_psum(v), l, sequentially) for l in va) = s_
            l, hl = choose(sres)
            lm: l in nset(V) = auto
            ll: nlimit(V, vec_psum(v), l, sequentially) = auto
            for n in nat:
                pin: vec_psum(v, n) in nset(V) = banach_vec_psum_in(sv, vm)
            pm: all(vec_psum(v, n) in nset(V) for n in nat) = auto(pin)
            eq = banach_nlimit_sequentially(sv, pm, lm)
            lim: all(implies(0 < e, any(all(implies(M <= n, nnorm(V, vec_psum(v, n) - l) < e) for n in nat) for M in nat)) for e in real) = by(eq, ll)
            for e in real:
                if 0 < e:
                    pos: 0 < e
                    ex2: any(all(implies(M <= n, nnorm(V, vec_psum(v, n) - l) < e) for n in nat) for M in nat) = lim
                    M, hM = choose(ex2)
                    for n in nat:
                        if M <= n:
                            sn: M <= Suc(n) = by(arith, M <= n)
                            a1: nnorm(V, vec_psum(v, Suc(n)) - l) < e = hM
                            t3: vec_psum(v, Suc(n)) == u(r(n)) = tel
                            fin: nnorm(V, u(r(n)) - l) < e = by(a1, t3)
                    w2: any(all(implies(M <= n, nnorm(V, u(r(n)) - l) < e) for n in nat) for M in nat) = by(witness=M)
            urlim: all(implies(0 < e, any(all(implies(M <= n, nnorm(V, u(r(n)) - l) < e) for n in nat) for M in nat)) for e in real) = auto(w2)
            eq2 = banach_nlimit_sequentially(sv, urm, lm)
            sub: nlimit(V, lambda n: u(r(n)), l, sequentially) = by(eq2, urlim)
            full: nlimit(V, u, l, sequentially) = banach_cauchy_subsequence(sv, cu, sm, lm, sub)
            res: any(l in nset(V) and nlimit(V, u, l, sequentially) for l in va) = by(witness=l)
    cp: all(implies(ncauchy(V, u), any(l in nset(V) and nlimit(V, u, l, sequentially) for l in va)) for u in seqs) = auto(res)
    both: is_semi_nspace(V) and all(implies(ncauchy(V, u), any(l in nset(V) and nlimit(V, u, l, sequentially) for l in va)) for u in seqs) = L.conjI(sv, cp)
    return by(L.is_semi_banach_def, both)


@theorem(theory="banach_spaces")
def banach_of_series(V: "('a set, 'a ⇒ real) prod"):
    """A normed space is complete exactly when each absolutely summable series converges."""
    sv = given(is_semi_nspace(V))
    show(is_semi_banach(V) == all(implies(all(u(i) in nset(V) for i in nat),
                                     implies(any(all(vec_psum(lambda j: nnorm(V, u(j)), n) <= B for n in nat) for B in real),
                                             any(l in nset(V) and nlimit(V, vec_psum(u), l, sequentially) for l in va))) for u in seqs))
    if is_semi_banach(V):
        bv: is_semi_banach(V)
        for u in seqs:
            if all(u(i) in nset(V) for i in nat):
                um: all(u(i) in nset(V) for i in nat)
                if any(all(vec_psum(lambda j: nnorm(V, u(j)), n) <= B for n in nat) for B in real):
                    ex: any(all(vec_psum(lambda j: nnorm(V, u(j)), n) <= B for n in nat) for B in real)
                    B, hB = choose(ex)
                    c: any(l in nset(V) and nlimit(V, vec_psum(u), l, sequentially) for l in va) = banach_series_converges(bv, um, hB)
        fwd: all(implies(all(u(i) in nset(V) for i in nat), implies(any(all(vec_psum(lambda j: nnorm(V, u(j)), n) <= B for n in nat) for B in real), any(l in nset(V) and nlimit(V, vec_psum(u), l, sequentially) for l in va))) for u in seqs) = auto(c)
    if all(implies(all(u(i) in nset(V) for i in nat), implies(any(all(vec_psum(lambda j: nnorm(V, u(j)), n) <= B for n in nat) for B in real), any(l in nset(V) and nlimit(V, vec_psum(u), l, sequentially) for l in va))) for u in seqs):
        ser: all(implies(all(u(i) in nset(V) for i in nat), implies(any(all(vec_psum(lambda j: nnorm(V, u(j)), n) <= B for n in nat) for B in real), any(l in nset(V) and nlimit(V, vec_psum(u), l, sequentially) for l in va))) for u in seqs)
        bwd: is_semi_banach(V) = banach_complete_of_series(sv, ser)
    return auto(fwd, bwd)


# --- completeness of the metric ------------------------------------------------------------------


@theorem(theory="banach_spaces")
def banach_mcauchy(V: "('a set, 'a ⇒ real) prod", u: "nat ⇒ 'a"):
    """Cauchy in the norm is Cauchy in the metric of the norm."""
    sv, dv = given(is_semi_nspace(V), is_definite(V))
    show(mcauchy(nmetric(V), u) == ncauchy(V, u))
    ms: mspace(nmetric(V)) == nset(V) = L.nmetric_mspace(sv, dv)
    for x in va:
        for y in va:
            e: mdist(nmetric(V), Pair(x, y)) == nnorm(V, x - y) = L.nmetric_mdist(sv, dv)
    ee: all(mdist(nmetric(V), Pair(x, y)) == nnorm(V, x - y) for x in va for y in va) = auto(e)
    a: mcauchy(nmetric(V), u) == (all(u(n) in mspace(nmetric(V)) for n in nat) and all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, mdist(nmetric(V), Pair(u(i), u(j))) < e)) for j in nat) for i in nat) for N in nat)) for e in real)) = L.mcauchy_def
    b: ncauchy(V, u) == (all(u(n) in nset(V) for n in nat) and all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(V, u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real)) = L.ncauchy_def
    return by(a, b, ms, ee)


@theorem(theory="banach_spaces")
def is_semi_banach_mcomplete(V: "('a set, 'a ⇒ real) prod"):
    """For a definite norm, complete normed spaces are those whose metric is complete."""
    sv, dv = given(is_semi_nspace(V), is_definite(V))
    show(is_semi_banach(V) == mcomplete(nmetric(V)))
    ms: mspace(nmetric(V)) == nset(V) = L.nmetric_mspace(sv, dv)
    a: is_semi_banach(V) == (is_semi_nspace(V) and all(implies(ncauchy(V, u), any(l in nset(V) and nlimit(V, u, l, sequentially) for l in va)) for u in seqs)) = L.is_semi_banach_def
    b: mcomplete(nmetric(V)) == all(implies(mcauchy(nmetric(V), u), any(limitin(mtopology(nmetric(V)), u, l, sequentially) for l in va)) for u in seqs) = L.mcomplete_def
    if is_semi_banach(V):
        hb: is_semi_banach(V)
        aa: is_semi_nspace(V) and all(implies(ncauchy(V, u), any(l in nset(V) and nlimit(V, u, l, sequentially) for l in va)) for u in seqs) = by(a, hb)
        cp: all(implies(ncauchy(V, u), any(l in nset(V) and nlimit(V, u, l, sequentially) for l in va)) for u in seqs) = L.conjD2(aa)
        for u in seqs:
            if mcauchy(nmetric(V), u):
                mc: mcauchy(nmetric(V), u)
                ca: mcauchy(nmetric(V), u) == ncauchy(V, u) = banach_mcauchy(sv, dv)
                cu: ncauchy(V, u) = by(ca, mc)
                pp = banach_ncauchy_parts(cu)
                um: all(u(n) in nset(V) for n in nat) = L.conjD1(pp)
                k = cp(u)
                ex: any(l in nset(V) and nlimit(V, u, l, sequentially) for l in va) = k
                l, hl = choose(ex)
                lm: l in nset(V) = auto
                nl: nlimit(V, u, l, sequentially) = auto
                q: nlimit(V, u, l, sequentially) == limitin(mtopology(nmetric(V)), u, l, sequentially) = L.nlimit_limitin(sv, dv, lm, um)
                li: limitin(mtopology(nmetric(V)), u, l, sequentially) = by(q, nl)
                r: any(limitin(mtopology(nmetric(V)), u, l, sequentially) for l in va) = by(li, witness=l)
        c: all(implies(mcauchy(nmetric(V), u), any(limitin(mtopology(nmetric(V)), u, l, sequentially) for l in va)) for u in seqs) = auto(r)
        fwd: mcomplete(nmetric(V)) = by(b, c)
    if mcomplete(nmetric(V)):
        hm: mcomplete(nmetric(V))
        bb: all(implies(mcauchy(nmetric(V), u), any(limitin(mtopology(nmetric(V)), u, l, sequentially) for l in va)) for u in seqs) = by(b, hm)
        for u in seqs:
            if ncauchy(V, u):
                cu: ncauchy(V, u)
                ca: mcauchy(nmetric(V), u) == ncauchy(V, u) = banach_mcauchy(sv, dv)
                mc: mcauchy(nmetric(V), u) = by(ca, cu)
                pp = banach_ncauchy_parts(cu)
                um: all(u(n) in nset(V) for n in nat) = L.conjD1(pp)
                k = bb(u)
                ex: any(limitin(mtopology(nmetric(V)), u, l, sequentially) for l in va) = k
                l, li = choose(ex)
                lm2: l in mspace(nmetric(V)) and all(implies(0 < e, eventually(lambda x: u(x) in mspace(nmetric(V)) and mdist(nmetric(V), Pair(u(x), l)) < e, sequentially)) for e in real) = by(L.limitin_metric, li)
                ln: l in mspace(nmetric(V)) = L.conjD1(lm2)
                lm: l in nset(V) = by(ms, ln)
                q: nlimit(V, u, l, sequentially) == limitin(mtopology(nmetric(V)), u, l, sequentially) = L.nlimit_limitin(sv, dv, lm, um)
                nl: nlimit(V, u, l, sequentially) = by(q, li)
                both: l in nset(V) and nlimit(V, u, l, sequentially) = L.conjI(lm, nl)
                r2: any(l in nset(V) and nlimit(V, u, l, sequentially) for l in va) = by(both, witness=l)
        cp2: all(implies(ncauchy(V, u), any(l in nset(V) and nlimit(V, u, l, sequentially) for l in va)) for u in seqs) = auto(r2)
        aa2: is_semi_nspace(V) and all(implies(ncauchy(V, u), any(l in nset(V) and nlimit(V, u, l, sequentially) for l in va)) for u in seqs) = L.conjI(sv, cp2)
        bwd: is_semi_banach(V) = by(a, aa2)
    return auto(fwd, bwd)


# --- the topology of a norm ----------------------------------------------------------------------


@theorem(theory="banach_spaces")
def banach_semi(V: "('a set, 'a ⇒ real) prod"):
    """A Banach space is a complete seminormed space."""
    h = given(is_banach(V))
    show(is_semi_banach(V))
    d = L.is_banach_def(h)
    n: is_nspace(V) = L.conjD1(d)
    c: all(implies(ncauchy(V, u), any(l in nset(V) and nlimit(V, u, l, sequentially) for l in va)) for u in seqs) = L.conjD2(d)
    s: is_semi_nspace(V) = L.nspace_semi(n)
    return by(L.is_semi_banach_def, L.conjI(s, c))


@theorem(theory="banach_spaces")
def banach_definite(V: "('a set, 'a ⇒ real) prod"):
    """In a Banach space only the zero vector has norm 0."""
    h = given(is_banach(V))
    show(is_definite(V))
    n: is_nspace(V) = L.conjD1(L.is_banach_def(h))
    return L.nspace_definite(n)


@theorem(theory="banach_spaces")
def banach_intro(V: "('a set, 'a ⇒ real) prod"):
    """A complete seminormed space in which only the zero vector has norm 0 is a Banach space."""
    h, z = given(is_semi_banach(V), is_definite(V))
    show(is_banach(V))
    d = L.is_semi_banach_def(h)
    s: is_semi_nspace(V) = L.conjD1(d)
    c: all(implies(ncauchy(V, u), any(l in nset(V) and nlimit(V, u, l, sequentially) for l in va)) for u in seqs) = L.conjD2(d)
    n: is_nspace(V) = L.nspace_intro(s, z)
    return by(L.is_banach_def, L.conjI(n, c))


@theorem(theory="banach_spaces")
def is_banach_mcomplete(V: "('a set, 'a ⇒ real) prod"):
    """A normed space is a Banach space exactly when the metric of its norm is complete."""
    n = given(is_nspace(V))
    show(is_banach(V) == mcomplete(nmetric(V)))
    s: is_semi_nspace(V) = L.nspace_semi(n)
    z: is_definite(V) = L.nspace_definite(n)
    e: is_semi_banach(V) == mcomplete(nmetric(V)) = is_semi_banach_mcomplete(s, z)
    if is_banach(V):
        h: is_banach(V)
        b1: is_semi_banach(V) = banach_semi(h)
        r1: mcomplete(nmetric(V)) = by(e, b1)
    if mcomplete(nmetric(V)):
        m: mcomplete(nmetric(V))
        b2: is_semi_banach(V) = by(e, m)
        r2: is_banach(V) = banach_intro(b2, z)
    return by(blast, r1, r2)


@theorem(theory="banach_spaces")
def banach_ntopology_laws(V: "('a set, 'a ⇒ real) prod"):
    """The open sets of a norm form a topology."""
    show(istopology({u for u in subsets if u <= nset(V) and all(implies(x in u, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va) for r in real)) for x in va)}))
    F = {u for u in subsets if u <= nset(V) and all(implies(x in u, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va) for r in real)) for x in va)}
    for v in subsets:
        mem: (v in F) == (v <= nset(V) and all(implies(x in v, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in v)) for y in va) for r in real)) for x in va)) = L.member_collect
    e0: Set[a]() <= nset(V) and all(implies(x in Set[a](), any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in Set[a]())) for y in va) for r in real)) for x in va) = by(blast)
    e: Set[a]() in F = by(mem, e0)
    for s in subsets:
        for t in subsets:
            if s in F and t in F:
                ms: s in F = auto
                mt: t in F = auto
                os: s <= nset(V) and all(implies(x in s, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in s)) for y in va) for r in real)) for x in va) = by(mem, ms)
                ot: t <= nset(V) and all(implies(x in t, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in t)) for y in va) for r in real)) for x in va) = by(mem, mt)
                s1: s <= nset(V) = L.conjD1(os)
                s2: all(implies(x in s, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in s)) for y in va) for r in real)) for x in va) = L.conjD2(os)
                t2: all(implies(x in t, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in t)) for y in va) for r in real)) for x in va) = L.conjD2(ot)
                sub: s & t <= nset(V) = by(blast, s1)
                for x in va:
                    if x in s & t:
                        xst: x in s & t = auto
                        xs: x in s = by(blast, xst)
                        xt: x in t = by(blast, xst)
                        rs: any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in s)) for y in va) for r in real) = s2(x)
                        rt: any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in t)) for y in va) for r in real) = t2(x)
                        p, hp = choose(rs)
                        q, hq = choose(rt)
                        p0: 0 < p = auto
                        q0: 0 < q = auto
                        bp: all(implies(y in nset(V), implies(nnorm(V, y - x) < p, y in s)) for y in va) = auto
                        bq: all(implies(y in nset(V), implies(nnorm(V, y - x) < q, y in t)) for y in va) = auto
                        pos: 0 < min(p, q) = by(linarith, p0, q0)
                        lp: min(p, q) <= p = linarith
                        lq: min(p, q) <= q = linarith
                        for y in va:
                            if y in nset(V):
                                ym: y in nset(V)
                                if nnorm(V, y - x) < min(p, q):
                                    d: nnorm(V, y - x) < min(p, q)
                                    d1: nnorm(V, y - x) < p = by(linarith, d, lp)
                                    d2: nnorm(V, y - x) < q = by(linarith, d, lq)
                                    i1: y in s = by(bp, ym, d1)
                                    i2: y in t = by(bq, ym, d2)
                                    i3: y in s & t = by(blast, i1, i2)
                        ball: all(implies(y in nset(V), implies(nnorm(V, y - x) < min(p, q), y in s & t)) for y in va) = auto(i3)
                        both: 0 < min(p, q) and all(implies(y in nset(V), implies(nnorm(V, y - x) < min(p, q), y in s & t)) for y in va) = L.conjI(pos, ball)
                        g: any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in s & t)) for y in va) for r in real) = by(both, witness=min(p, q))
                o: s & t <= nset(V) and all(implies(x in s & t, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in s & t)) for y in va) for r in real)) for x in va) = auto(sub, g)
                r1: s & t in F = by(mem, o)
    c: all(implies(s in F and t in F, s & t in F) for s in subsets for t in subsets) = auto(r1)
    for k in families:
        if k <= F:
            kf: k <= F = auto
            for w in subsets:
                if w in k:
                    wk: w in k
                    wf: w in F = by(blast, kf, wk)
                    ow: w <= nset(V) and all(implies(x in w, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in w)) for y in va) for r in real)) for x in va) = by(mem, wf)
                    ws: w <= nset(V) = L.conjD1(ow)
            for x in va:
                if x in Union(k):
                    xm: x in Union(k)
                    exa: any(x in w and w in k for w in subsets) = by(L.member_Union, xm)
                    w3, hw3 = choose(exa)
                    w3k: w3 in k = auto
                    x3: x in w3 = auto
                    ws3: w3 <= nset(V) = ws
                    xin: x in nset(V) = by(blast, ws3, x3)
            usub: Union(k) <= nset(V) = by(L.subset_def, auto(xin))
            for x in va:
                if x in Union(k):
                    xu: x in Union(k)
                    ex: any(x in w and w in k for w in subsets) = by(L.member_Union, xu)
                    w, hw = choose(ex)
                    xw: x in w = auto
                    wk2: w in k = auto
                    wf2: w in F = by(blast, kf, wk2)
                    ow2: w <= nset(V) and all(implies(x in w, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in w)) for y in va) for r in real)) for x in va) = by(mem, wf2)
                    w2: all(implies(x in w, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in w)) for y in va) for r in real)) for x in va) = L.conjD2(ow2)
                    rr: any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in w)) for y in va) for r in real) = w2(x)
                    r, hr = choose(rr)
                    r0: 0 < r = auto
                    br: all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in w)) for y in va) = auto
                    sb: w <= Union(k) = by(L.subset_Union, wk2)
                    for y in va:
                        if y in nset(V):
                            ym: y in nset(V)
                            if nnorm(V, y - x) < r:
                                d: nnorm(V, y - x) < r
                                i1: y in w = by(br, ym, d)
                                i2: y in Union(k) = by(blast, sb, i1)
                    ball: all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in Union(k))) for y in va) = auto(i2)
                    both: 0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in Union(k))) for y in va) = L.conjI(r0, ball)
                    g: any(0 < q and all(implies(y in nset(V), implies(nnorm(V, y - x) < q, y in Union(k))) for y in va) for q in real) = by(both, witness=r)
            ou: Union(k) <= nset(V) and all(implies(x in Union(k), any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in Union(k))) for y in va) for r in real)) for x in va) = auto(usub, g)
            u1: Union(k) in F = by(mem, ou)
    un: all(implies(k <= F, Union(k) in F) for k in families) = auto(u1)
    all_: Set[a]() in F and all(implies(s in F and t in F, s & t in F) for s in subsets for t in subsets) and all(implies(k <= F, Union(k) in F) for k in families) = L.conjI(e, L.conjI(c, un))
    return by(L.istopology_def, all_)


@theorem(theory="banach_spaces")
def open_in_ntopology(V: "('a set, 'a ⇒ real) prod", u: "'a set"):
    """The open sets of a norm: around each point there is a ball of the space inside the set."""
    show(open_in(ntopology(V), u) == (u <= nset(V) and all(implies(x in u, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va) for r in real)) for x in va)))
    F = Pred[Set[a]](lambda u: u <= nset(V) and all(implies(x in u, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va) for r in real)) for x in va))
    laws: istopology(collect(F)) = banach_ntopology_laws
    d: open_in(mk_topology(F)) == F = L.topology_rep_abs
    e: open_in(ntopology(V)) == F = by((L.ntopology_def, d))
    return by(auto, e)


@theorem(theory="banach_spaces")
def topspace_ntopology(V: "('a set, 'a ⇒ real) prod"):
    """The points of the topology of a norm are the vectors of the space."""
    show(topspace(ntopology(V)) == nset(V))
    one: 0 < real(1) = linarith
    for x in va:
        if x in nset(V):
            for y in va:
                if y in nset(V):
                    if nnorm(V, y - x) < 1:
                        i: y in nset(V) = auto
            b: all(implies(y in nset(V), implies(nnorm(V, y - x) < 1, y in nset(V))) for y in va) = auto(i)
            both: 0 < real(1) and all(implies(y in nset(V), implies(nnorm(V, y - x) < 1, y in nset(V))) for y in va) = L.conjI(one, b)
            w: any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in nset(V))) for y in va) for r in real) = by(both, witness=real(1))
    refl: nset(V) <= nset(V) = by(blast)
    o: nset(V) <= nset(V) and all(implies(x in nset(V), any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in nset(V))) for y in va) for r in real)) for x in va) = auto(refl, w)
    op: open_in(ntopology(V), nset(V)) = by(open_in_ntopology, o)
    s1: nset(V) <= topspace(ntopology(V)) = L.open_in_subset
    ot: open_in(ntopology(V), topspace(ntopology(V))) = L.open_in_topspace
    ot2: topspace(ntopology(V)) <= nset(V) and all(implies(x in topspace(ntopology(V)), any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in topspace(ntopology(V)))) for y in va) for r in real)) for x in va) = by(open_in_ntopology, ot)
    s2: topspace(ntopology(V)) <= nset(V) = L.conjD1(ot2)
    return by(blast, s1, s2)


@theorem(theory="banach_spaces")
def ntopology_ball_open(V: "('a set, 'a ⇒ real) prod", x: a, r: real):
    """Balls are open in the topology of a norm."""
    sv, hx = given(is_semi_nspace(V), x in nset(V))
    show(open_in(ntopology(V), {y for y in va if y in nset(V) and nnorm(V, y - x) < r}))
    B = {y for y in va if y in nset(V) and nnorm(V, y - x) < r}
    for y in va:
        mem: (y in B) == (y in nset(V) and nnorm(V, y - x) < r) = L.member_collect
    for y in va:
        if y in B:
            yb: y in B
            h: y in nset(V) and nnorm(V, y - x) < r = by(mem, yb)
            ym: y in nset(V) = L.conjD1(h)
            hn: nnorm(V, y - x) < r = L.conjD2(h)
            pos: 0 < r - nnorm(V, y - x) = by(linarith, hn)
            for z in va:
                if z in nset(V):
                    zm: z in nset(V)
                    if nnorm(V, z - y) < r - nnorm(V, y - x):
                        d: nnorm(V, z - y) < r - nnorm(V, y - x)
                        d1: z - y in nset(V) = L.ns_sub(sv, zm, ym)
                        d2: y - x in nset(V) = L.ns_sub(sv, ym, hx)
                        e: z - x == z - y + (y - x) = L.vs_regroup(L.ns_vset(sv))
                        tr: nnorm(V, z - y + (y - x)) <= nnorm(V, z - y) + nnorm(V, y - x) = L.ns_triangle(sv, d1, d2)
                        nx: nnorm(V, z - x) == nnorm(V, z - y + (y - x)) = by(e)
                        lt: nnorm(V, z - x) < r = by(linarith, nx, tr, d)
                        j: z in nset(V) and nnorm(V, z - x) < r = L.conjI(zm, lt)
                        i: z in B = by(mem, j)
            ball: all(implies(z in nset(V), implies(nnorm(V, z - y) < r - nnorm(V, y - x), z in B)) for z in va) = auto(i)
            both: 0 < r - nnorm(V, y - x) and all(implies(z in nset(V), implies(nnorm(V, z - y) < r - nnorm(V, y - x), z in B)) for z in va) = L.conjI(pos, ball)
            g: any(0 < q and all(implies(z in nset(V), implies(nnorm(V, z - y) < q, z in B)) for z in va) for q in real) = by(both, witness=r - nnorm(V, y - x))
    for y in va:
        if y in B:
            yb2: y in B
            h2: y in nset(V) and nnorm(V, y - x) < r = by(mem, yb2)
            k: y in nset(V) = L.conjD1(h2)
    sub: B <= nset(V) = by(L.subset_def, auto(k))
    o: B <= nset(V) and all(implies(y in B, any(0 < q and all(implies(z in nset(V), implies(nnorm(V, z - y) < q, z in B)) for z in va) for q in real)) for y in va) = auto(sub, g)
    return by(open_in_ntopology, o)


@theorem(theory="banach_spaces")
def limitin_ntopology(V: "('a set, 'a ⇒ real) prod", f: "'t ⇒ 'a", l: a, net: "'t net"):
    """Limits in the topology of a norm are limits of the norm, for a function that ends up in the space."""
    sv = given(is_semi_nspace(V))
    show(limitin(ntopology(V), f, l, net) == (l in nset(V) and eventually(lambda x: f(x) in nset(V), net) and nlimit(V, f, l, net)))
    tp: topspace(ntopology(V)) == nset(V) = topspace_ntopology
    d: limitin(ntopology(V), f, l, net) == (l in topspace(ntopology(V)) and all(implies(open_in(ntopology(V), u) and l in u, eventually(lambda x: f(x) in u, net)) for u in subsets)) = L.limitin_def
    n: nlimit(V, f, l, net) == tendsto_real(lambda x: nnorm(V, f(x) - l), 0, net) = L.nlimit_def
    t: tendsto_real(lambda x: nnorm(V, f(x) - l), 0, net) == all(implies(0 < e, eventually(lambda x: abs(nnorm(V, f(x) - l) - 0) < e, net)) for e in real) = L.tendsto_real_def
    if limitin(ntopology(V), f, l, net):
        h: limitin(ntopology(V), f, l, net)
        dd: l in topspace(ntopology(V)) and all(implies(open_in(ntopology(V), u) and l in u, eventually(lambda x: f(x) in u, net)) for u in subsets) = by(d, h)
        lt: l in topspace(ntopology(V)) = L.conjD1(dd)
        da: all(implies(open_in(ntopology(V), u) and l in u, eventually(lambda x: f(x) in u, net)) for u in subsets) = L.conjD2(dd)
        lm: l in nset(V) = by(tp, lt)
        o1: open_in(ntopology(V), topspace(ntopology(V))) = L.open_in_topspace
        o2: open_in(ntopology(V), nset(V)) = by(tp, o1)
        o3: open_in(ntopology(V), nset(V)) and l in nset(V) = L.conjI(o2, lm)
        k = da(nset(V))
        ev: eventually(lambda x: f(x) in nset(V), net) = by(k, o3)
        for e in real:
            if 0 < e:
                e0: 0 < e
                B = {y for y in va if y in nset(V) and nnorm(V, y - l) < e}
                ob: open_in(ntopology(V), {y for y in va if y in nset(V) and nnorm(V, y - l) < e}) = ntopology_ball_open(sv, lm)
                for y in va:
                    mem: (y in B) == (y in nset(V) and nnorm(V, y - l) < e) = L.member_collect
                rf: l == l = auto
                z: nnorm(V, l - l) == 0 = L.ns_norm_diff_zero(sv, rf)
                lz: nnorm(V, l - l) < e = by(linarith, z, e0)
                lj: l in nset(V) and nnorm(V, l - l) < e = L.conjI(lm, lz)
                lb: l in B = by(mem, lj)
                both: open_in(ntopology(V), B) and l in B = L.conjI(ob, lb)
                k2 = da(B)
                eb: eventually(lambda x: f(x) in B, net) = by(k2, both)
                for x in times:
                    if f(x) in B:
                        xb: f(x) in B
                        j: f(x) in nset(V) and nnorm(V, f(x) - l) < e = by(mem, xb)
                        fm: f(x) in nset(V) = L.conjD1(j)
                        lt2: nnorm(V, f(x) - l) < e = L.conjD2(j)
                        dm: f(x) - l in nset(V) = L.ns_sub(sv, fm, lm)
                        n0: 0 <= nnorm(V, f(x) - l) = L.ns_nonneg(sv, dm)
                        z0: nnorm(V, f(x) - l) - 0 == nnorm(V, f(x) - l) = ring
                        ab: abs(nnorm(V, f(x) - l)) == nnorm(V, f(x) - l) = by(L.real_abs_pos_eq, n0)
                        r: abs(nnorm(V, f(x) - l) - 0) < e = by(z0, ab, lt2)
                im: all(implies(f(x) in B, abs(nnorm(V, f(x) - l) - 0) < e) for x in times) = auto(r)
                q: eventually(lambda x: abs(nnorm(V, f(x) - l) - 0) < e, net) = L.eventually_mono(im, eb)
        all_: all(implies(0 < e, eventually(lambda x: abs(nnorm(V, f(x) - l) - 0) < e, net)) for e in real) = auto(q)
        tr: tendsto_real(lambda x: nnorm(V, f(x) - l), 0, net) = by(t, all_)
        nl: nlimit(V, f, l, net) = by(n, tr)
        res: l in nset(V) and eventually(lambda x: f(x) in nset(V), net) and nlimit(V, f, l, net) = L.conjI(lm, L.conjI(ev, nl))
    if l in nset(V) and eventually(lambda x: f(x) in nset(V), net) and nlimit(V, f, l, net):
        hh: l in nset(V) and eventually(lambda x: f(x) in nset(V), net) and nlimit(V, f, l, net)
        lm: l in nset(V) = L.conjD1(hh)
        r2: eventually(lambda x: f(x) in nset(V), net) and nlimit(V, f, l, net) = L.conjD2(hh)
        ev: eventually(lambda x: f(x) in nset(V), net) = L.conjD1(r2)
        nl: nlimit(V, f, l, net) = L.conjD2(r2)
        tr: tendsto_real(lambda x: nnorm(V, f(x) - l), 0, net) = by(n, nl)
        all_: all(implies(0 < e, eventually(lambda x: abs(nnorm(V, f(x) - l) - 0) < e, net)) for e in real) = by(t, tr)
        lt: l in topspace(ntopology(V)) = by(tp, lm)
        for u in subsets:
            if open_in(ntopology(V), u) and l in u:
                c: open_in(ntopology(V), u) and l in u
                ou: open_in(ntopology(V), u) = L.conjD1(c)
                lu: l in u = L.conjD2(c)
                o: u <= nset(V) and all(implies(x in u, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va) for r in real)) for x in va) = by(open_in_ntopology, ou)
                o2: all(implies(x in u, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va) for r in real)) for x in va) = L.conjD2(o)
                rr: any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - l) < r, y in u)) for y in va) for r in real) = o2(l)
                r, hr = choose(rr)
                r0: 0 < r = auto
                br: all(implies(y in nset(V), implies(nnorm(V, y - l) < r, y in u)) for y in va) = auto
                er: eventually(lambda x: abs(nnorm(V, f(x) - l) - 0) < r, net) = all_(r)
                both: eventually(lambda x: f(x) in nset(V) and abs(nnorm(V, f(x) - l) - 0) < r, net) = by(L.eventually_and, L.conjI(ev, er))
                for x in times:
                    if f(x) in nset(V) and abs(nnorm(V, f(x) - l) - 0) < r:
                        j: f(x) in nset(V) and abs(nnorm(V, f(x) - l) - 0) < r
                        fm: f(x) in nset(V) = L.conjD1(j)
                        a0: abs(nnorm(V, f(x) - l) - 0) < r = L.conjD2(j)
                        dm: f(x) - l in nset(V) = L.ns_sub(sv, fm, lm)
                        n0: 0 <= nnorm(V, f(x) - l) = L.ns_nonneg(sv, dm)
                        z0: nnorm(V, f(x) - l) - 0 == nnorm(V, f(x) - l) = ring
                        ab: abs(nnorm(V, f(x) - l)) == nnorm(V, f(x) - l) = by(L.real_abs_pos_eq, n0)
                        lt3: nnorm(V, f(x) - l) < r = by(z0, ab, a0)
                        inu: f(x) in u = by(br, fm, lt3)
                im: all(implies(f(x) in nset(V) and abs(nnorm(V, f(x) - l) - 0) < r, f(x) in u) for x in times) = auto(inu)
                q: eventually(lambda x: f(x) in u, net) = L.eventually_mono(im, both)
        da: all(implies(open_in(ntopology(V), u) and l in u, eventually(lambda x: f(x) in u, net)) for u in subsets) = auto(q)
        dd: l in topspace(ntopology(V)) and all(implies(open_in(ntopology(V), u) and l in u, eventually(lambda x: f(x) in u, net)) for u in subsets) = L.conjI(lt, da)
        lim: limitin(ntopology(V), f, l, net) = by(d, dd)
    return auto(res, lim)


@theorem(theory="banach_spaces")
def ntopology_mtopology(V: "('a set, 'a ⇒ real) prod"):
    """For a definite norm the topology of the norm is that of the metric."""
    sv, dv = given(is_semi_nspace(V), is_definite(V))
    show(ntopology(V) == mtopology(nmetric(V)))
    ms: mspace(nmetric(V)) == nset(V) = L.nmetric_mspace(sv, dv)
    for u in subsets:
        a: open_in(ntopology(V), u) == (u <= nset(V) and all(implies(x in u, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va) for r in real)) for x in va)) = open_in_ntopology
        b: open_in(mtopology(nmetric(V)), u) == (u <= mspace(nmetric(V)) and all(implies(x in u, any(0 < r and mball(nmetric(V), Pair(x, r)) <= u for r in real)) for x in va)) = L.open_in_mtopology
        if u <= nset(V):
            us: u <= nset(V)
            for x in va:
                if x in u:
                    xu: x in u
                    xm: x in nset(V) = by(blast, us, xu)
                    for r in real:
                        for y in va:
                            c: (y in mball(nmetric(V), Pair(x, r))) == (x in mspace(nmetric(V)) and y in mspace(nmetric(V)) and mdist(nmetric(V), Pair(x, y)) < r) = L.in_mball
                            if y in nset(V):
                                ym: y in nset(V)
                                dd: mdist(nmetric(V), Pair(x, y)) == nnorm(V, x - y) = L.nmetric_mdist(sv, dv)
                                sw: nnorm(V, x - y) == nnorm(V, y - x) = L.vs_norm_swap(sv, xm, ym)
                                x2: x in mspace(nmetric(V)) = by(ms, xm)
                                y2: y in mspace(nmetric(V)) = by(ms, ym)
                                md: mdist(nmetric(V), Pair(x, y)) == nnorm(V, y - x) = by(dd, sw)
                                c3: (y in mball(nmetric(V), Pair(x, r))) == (mdist(nmetric(V), Pair(x, y)) < r) = by(auto, c, x2, y2)
                                e1: (y in mball(nmetric(V), Pair(x, r))) == (nnorm(V, y - x) < r) = by(c3, md)
                            if y in mball(nmetric(V), Pair(x, r)):
                                yb: y in mball(nmetric(V), Pair(x, r))
                                c2: x in mspace(nmetric(V)) and y in mspace(nmetric(V)) and mdist(nmetric(V), Pair(x, y)) < r = by(c, yb)
                                y3: y in mspace(nmetric(V)) = L.conjD1(L.conjD2(c2))
                                ys: y in nset(V) = by(ms, y3)
                        if mball(nmetric(V), Pair(x, r)) <= u:
                            bb: mball(nmetric(V), Pair(x, r)) <= u
                            for y in va:
                                if y in nset(V):
                                    ym: y in nset(V)
                                    if nnorm(V, y - x) < r:
                                        d: nnorm(V, y - x) < r
                                        iff1: (y in mball(nmetric(V), Pair(x, r))) == (nnorm(V, y - x) < r) = e1
                                        inb: y in mball(nmetric(V), Pair(x, r)) = by(iff1, d)
                                        inu: y in u = by(blast, bb, inb)
                            f1: all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va) = auto(inu)
                        if all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va):
                            hh: all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va)
                            for y in va:
                                if y in mball(nmetric(V), Pair(x, r)):
                                    yb: y in mball(nmetric(V), Pair(x, r))
                                    ym: y in nset(V) = ys
                                    iff2: (y in mball(nmetric(V), Pair(x, r))) == (nnorm(V, y - x) < r) = e1
                                    d: nnorm(V, y - x) < r = by(iff2, yb)
                                    inu2: y in u = by(hh, ym, d)
                            f2: mball(nmetric(V), Pair(x, r)) <= u = by(L.subset_def, auto(inu2))
                    if any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va) for r in real):
                        ex1: any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va) for r in real)
                        r, hr = choose(ex1)
                        r0: 0 < r = auto
                        br: all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va) = auto
                        sub2: mball(nmetric(V), Pair(x, r)) <= u = f2
                        both: 0 < r and mball(nmetric(V), Pair(x, r)) <= u = L.conjI(r0, sub2)
                        g2: any(0 < q and mball(nmetric(V), Pair(x, q)) <= u for q in real) = by(both, witness=r)
                    if any(0 < r and mball(nmetric(V), Pair(x, r)) <= u for r in real):
                        ex2: any(0 < r and mball(nmetric(V), Pair(x, r)) <= u for r in real)
                        r, hr2 = choose(ex2)
                        r02: 0 < r = auto
                        bs: mball(nmetric(V), Pair(x, r)) <= u = auto
                        br2: all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va) = f1
                        both2: 0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va) = L.conjI(r02, br2)
                        g1: any(0 < q and all(implies(y in nset(V), implies(nnorm(V, y - x) < q, y in u)) for y in va) for q in real) = by(both2, witness=r)
            if all(implies(x in u, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va) for r in real)) for x in va):
                A1: all(implies(x in u, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va) for r in real)) for x in va)
                for x in va:
                    if x in u:
                        h1: any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va) for r in real) = A1
                        h2: any(0 < r and mball(nmetric(V), Pair(x, r)) <= u for r in real) = by(g2, h1)
                B2: all(implies(x in u, any(0 < r and mball(nmetric(V), Pair(x, r)) <= u for r in real)) for x in va) = auto(h2)
            if all(implies(x in u, any(0 < r and mball(nmetric(V), Pair(x, r)) <= u for r in real)) for x in va):
                B1: all(implies(x in u, any(0 < r and mball(nmetric(V), Pair(x, r)) <= u for r in real)) for x in va)
                for x in va:
                    if x in u:
                        k1: any(0 < r and mball(nmetric(V), Pair(x, r)) <= u for r in real) = B1
                        k2: any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va) for r in real) = by(g1, k1)
                A2: all(implies(x in u, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va) for r in real)) for x in va) = auto(k2)
            aa: all(implies(x in u, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in u)) for y in va) for r in real)) for x in va) == all(implies(x in u, any(0 < r and mball(nmetric(V), Pair(x, r)) <= u for r in real)) for x in va) = auto(B2, A2)
            b2: open_in(mtopology(nmetric(V)), u) == (u <= nset(V) and all(implies(x in u, any(0 < r and mball(nmetric(V), Pair(x, r)) <= u for r in real)) for x in va)) = by(b, ms)
            res: open_in(ntopology(V), u) == open_in(mtopology(nmetric(V)), u) = by(a, b2, aa)
        if ~(u <= nset(V)):
            nu: ~(u <= nset(V))
            na: ~(open_in(ntopology(V), u)) = by(auto, a, nu)
            b3: open_in(mtopology(nmetric(V)), u) == (u <= nset(V) and all(implies(x in u, any(0 < r and mball(nmetric(V), Pair(x, r)) <= u for r in real)) for x in va)) = by(b, ms)
            nb: ~(open_in(mtopology(nmetric(V)), u)) = by(auto, b3, nu)
            res2: open_in(ntopology(V), u) == open_in(mtopology(nmetric(V)), u) = auto(na, nb)
        r: open_in(ntopology(V), u) == open_in(mtopology(nmetric(V)), u) = by(taut, res, res2)
    all_: all(open_in(ntopology(V), u) == open_in(mtopology(nmetric(V)), u) for u in subsets) = auto(r)
    return by(L.topology_eq, all_)


# --- examples ------------------------------------------------------------------------------------


@theorem(theory="banach_spaces")
def banach_real_cauchy(u: "nat ⇒ real"):
    """A Cauchy sequence of reals converges."""
    cu = given(ncauchy(real_line, u))
    show(any(tendsto_real(u, l, sequentially) for l in real))
    sv: is_semi_nspace(real_line) = L.is_semi_nspace_real_line
    bb = banach_ncauchy_bounded(sv, cu)
    B, hB = choose(bb)
    for n in nat:
        a: nnorm(real_line, u(n)) <= B = hB
        e: nnorm(real_line, u(n)) == abs(u(n)) = L.rl_norm
        c: abs(u(n)) <= B = by(linarith, a, e)
        d: -B <= u(n) and u(n) <= B = by(L.real_abs_bounds, c)
        i: u(n) in real_closed_interval(-B, B) = by(L.in_real_closed_interval, d)
    inn: all(u(n) in real_closed_interval(-B, B) for n in nat) = auto(i)
    cp: real_compact(real_closed_interval(-B, B)) = L.real_compact_interval
    sub: any(l in real_closed_interval(-B, B) and any(all(implies(m < n, r(m) < r(n)) for m in nat for n in nat) and tendsto_real(lambda n: u(r(n)), l, sequentially) for r in Fn[nat, nat]) for l in real) = L.real_compact_subsequence(cp, inn)
    l, hl = choose(sub)
    hl2: any(all(implies(m < n, r(m) < r(n)) for m in nat for n in nat) and tendsto_real(lambda n: u(r(n)), l, sequentially) for r in Fn[nat, nat]) = auto
    r, hr = choose(hl2)
    sm: all(implies(m < n, r(m) < r(n)) for m in nat for n in nat) = L.conjD1(hr)
    tl: tendsto_real(lambda n: u(r(n)), l, sequentially) = L.conjD2(hr)
    nl: nlimit(real_line, lambda n: u(r(n)), l, sequentially) = by(L.nlimit_real_line, tl)
    lm: l in nset(real_line) = by(L.rl_nset, L.member_univ)
    full: nlimit(real_line, u, l, sequentially) = banach_cauchy_subsequence(sv, cu, sm, lm, nl)
    t: tendsto_real(u, l, sequentially) = by(L.nlimit_real_line, full)
    return by(t, witness=l)


@theorem(theory="banach_spaces")
def is_semi_banach_real_line():
    """The reals are complete."""
    show(is_semi_banach(real_line))
    sv: is_semi_nspace(real_line) = L.is_semi_nspace_real_line
    for u in Fn[nat, real]:
        if ncauchy(real_line, u):
            cu: ncauchy(real_line, u)
            ex: any(tendsto_real(u, l, sequentially) for l in real) = banach_real_cauchy(cu)
            l, hl = choose(ex)
            lm: l in nset(real_line) = by(L.rl_nset, L.member_univ)
            nl: nlimit(real_line, u, l, sequentially) = by(L.nlimit_real_line, hl)
            j: l in nset(real_line) and nlimit(real_line, u, l, sequentially) = L.conjI(lm, nl)
            r: any(k in nset(real_line) and nlimit(real_line, u, k, sequentially) for k in real) = by(j, witness=l)
    cp: all(implies(ncauchy(real_line, u), any(k in nset(real_line) and nlimit(real_line, u, k, sequentially) for k in real)) for u in Fn[nat, real]) = auto(r)
    both: is_semi_nspace(real_line) and all(implies(ncauchy(real_line, u), any(k in nset(real_line) and nlimit(real_line, u, k, sequentially) for k in real)) for u in Fn[nat, real]) = L.conjI(sv, cp)
    return by(L.is_semi_banach_def, both)


@theorem(theory="banach_spaces")
def banach_vec_limit(J: "'a set", u: "nat ⇒ 'a ⇒ real"):
    """Coordinatewise limits of a sequence whose norm differences are small."""
    fj, small = given(finite(J), all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, vec_norm(J, u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real))
    show(any(l in vecs(J) and nlimit(vec_space(J), u, l, sequentially) for l in vecsA))
    sv: is_semi_nspace(real_line) = L.is_semi_nspace_real_line
    for k in va:
        if k in J:
            kj: k in J
            for n in nat:
                m: u(n)(k) in nset(real_line) = by(L.rl_nset, L.member_univ)
            um: all(u(n)(k) in nset(real_line) for n in nat) = auto(m)
            for e in real:
                if 0 < e:
                    ex: any(all(all(implies(N <= i, implies(N <= j, vec_norm(J, u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat) = small
                    N, hN = choose(ex)
                    for i in nat:
                        for j in nat:
                            if N <= i:
                                if N <= j:
                                    s: vec_norm(J, u(i) - u(j)) < e = hN
                                    c: abs((u(i) - u(j))(k)) <= vec_norm(J, u(i) - u(j)) = L.vec_norm_coord(fj, kj)
                                    at: (u(i) - u(j))(k) == u(i)(k) - u(j)(k) = L.vec_minus_at
                                    nm: nnorm(real_line, u(i)(k) - u(j)(k)) == abs(u(i)(k) - u(j)(k)) = L.rl_norm
                                    ab: abs(u(i)(k) - u(j)(k)) <= vec_norm(J, u(i) - u(j)) = by(at, c)
                                    fin: nnorm(real_line, u(i)(k) - u(j)(k)) < e = by(linarith, nm, ab, s)
                    w: any(all(all(implies(N <= i, implies(N <= j, nnorm(real_line, u(i)(k) - u(j)(k)) < e)) for j in nat) for i in nat) for N in nat) = by(witness=N)
            cc: all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(real_line, u(i)(k) - u(j)(k)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = auto(w)
            both: all(u(n)(k) in nset(real_line) for n in nat) and all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(real_line, u(i)(k) - u(j)(k)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = L.conjI(um, cc)
            cu: ncauchy(real_line, lambda n: u(n)(k)) = by(L.ncauchy_def, both)
            lim: any(tendsto_real(lambda n: u(n)(k), l, sequentially) for l in real) = banach_real_cauchy(cu)
            l, hl = choose(lim)
            w1: any(implies(k in J, tendsto_real(lambda n: u(n)(k), m, sequentially)) for m in real) = by(auto(hl), witness=l)
        if ~(k in J):
            nk: ~(k in J)
            im0: implies(k in J, tendsto_real(lambda n: u(n)(k), 0, sequentially)) = auto(nk)
            w2: any(implies(k in J, tendsto_real(lambda n: u(n)(k), m, sequentially)) for m in real) = by(im0, witness=0)
        w3: any(implies(k in J, tendsto_real(lambda n: u(n)(k), m, sequentially)) for m in real) = by(taut, w1, w2)
    ex1: all(any(implies(k in J, tendsto_real(lambda n: u(n)(k), m, sequentially)) for m in real) for k in va) = auto(w3)
    sk: any(all(implies(k in J, tendsto_real(lambda n: u(n)(k), M(k), sequentially)) for k in va) for M in vecsA) = by(L.skolem_thm, ex1)
    M, hM = choose(sk)

    def l(k: a):
        return M(k) if k in J else 0

    for k in va:
        if ~(k in J):
            nk: ~(k in J)
            z: l(k) == 0 = L.if_not_P1(nk)
    vz: all(implies(~(k in J), l(k) == 0) for k in va) = auto(z)
    lv: l in vecs(J) = by(L.vecs_mem, vz)
    for k in va:
        if k in J:
            kj: k in J
            lk: l(k) == M(k) = L.if_P1(kj)
            t: tendsto_real(lambda n: u(n)(k), M(k), sequentially) = hM
            t2: tendsto_real(lambda n: u(n)(k), l(k), sequentially) = by(lk, t)
    ta: all(implies(k in J, tendsto_real(lambda n: u(n)(k), l(k), sequentially)) for k in va) = auto(t2)
    nl: nlimit(vec_space(J), u, l, sequentially) = by(L.nlimit_vec_space, fj, ta)
    j: l in vecs(J) and nlimit(vec_space(J), u, l, sequentially) = L.conjI(lv, nl)
    return by(j, witness=l)


@theorem(theory="banach_spaces")
def is_semi_banach_vec_space(J: "'a set"):
    """R^J with the Euclidean norm is complete."""
    fj = given(finite(J))
    show(is_semi_banach(vec_space(J)))
    sv: is_semi_nspace(vec_space(J)) = L.is_semi_nspace_vec_space(fj)
    for u in Fn[nat, Fn[a, real]]:
        if ncauchy(vec_space(J), u):
            cu: ncauchy(vec_space(J), u)
            pp = banach_ncauchy_parts(cu)
            cc: all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(vec_space(J), u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = L.conjD2(pp)
            for x in vecsA:
                nm: nnorm(vec_space(J), x) == vec_norm(J, x) = L.vec_space_norm
            nms: all(nnorm(vec_space(J), x) == vec_norm(J, x) for x in vecsA) = auto(nm)
            c2: all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, vec_norm(J, u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = by(cc, nms)
            ex: any(l in vecs(J) and nlimit(vec_space(J), u, l, sequentially) for l in vecsA) = banach_vec_limit(fj, c2)
            l, hl = choose(ex)
            lm: l in vecs(J) = auto
            nl: nlimit(vec_space(J), u, l, sequentially) = auto
            ns: nset(vec_space(J)) == vecs(J) = L.vec_space_nset
            ln: l in nset(vec_space(J)) = by(ns, lm)
            j: l in nset(vec_space(J)) and nlimit(vec_space(J), u, l, sequentially) = L.conjI(ln, nl)
            r: any(k in nset(vec_space(J)) and nlimit(vec_space(J), u, k, sequentially) for k in vecsA) = by(j, witness=l)
    cp: all(implies(ncauchy(vec_space(J), u), any(k in nset(vec_space(J)) and nlimit(vec_space(J), u, k, sequentially) for k in vecsA)) for u in Fn[nat, Fn[a, real]]) = auto(r)
    both: is_semi_nspace(vec_space(J)) and all(implies(ncauchy(vec_space(J), u), any(k in nset(vec_space(J)) and nlimit(vec_space(J), u, k, sequentially) for k in vecsA)) for u in Fn[nat, Fn[a, real]]) = L.conjI(sv, cp)
    return by(L.is_semi_banach_def, both)


@theorem(theory="banach_spaces")
def is_semi_banach_coord_space(J: "'a set"):
    """All functions with the norm over finitely many coordinates are complete."""
    fj = given(finite(J))
    show(is_semi_banach(coord_space(J)))
    sv: is_semi_nspace(coord_space(J)) = L.is_semi_nspace_coord_space(fj)
    for u in Fn[nat, Fn[a, real]]:
        if ncauchy(coord_space(J), u):
            cu: ncauchy(coord_space(J), u)
            pp = banach_ncauchy_parts(cu)
            cc: all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(coord_space(J), u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = L.conjD2(pp)
            for x in vecsA:
                nm: nnorm(coord_space(J), x) == vec_norm(J, x) = L.coord_space_norm
            nms: all(nnorm(coord_space(J), x) == vec_norm(J, x) for x in vecsA) = auto(nm)
            c2: all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, vec_norm(J, u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = by(cc, nms)
            ex: any(l in vecs(J) and nlimit(vec_space(J), u, l, sequentially) for l in vecsA) = banach_vec_limit(fj, c2)
            l, hl = choose(ex)
            nl: nlimit(vec_space(J), u, l, sequentially) = auto
            f1: nnorm(vec_space(J)) == (lambda x: vec_norm(J, x)) = L.vec_norm_fun
            f2: nnorm(coord_space(J)) == (lambda x: vec_norm(J, x)) = L.coord_norm_fun
            d1: nlimit(vec_space(J), u, l, sequentially) == tendsto_real(lambda n: nnorm(vec_space(J), u(n) - l), 0, sequentially) = L.nlimit_def
            d2: nlimit(coord_space(J), u, l, sequentially) == tendsto_real(lambda n: nnorm(coord_space(J), u(n) - l), 0, sequentially) = L.nlimit_def
            nl2: nlimit(coord_space(J), u, l, sequentially) = by(d1, d2, f1, f2, nl)
            ns: nset(coord_space(J)) == Set[Fn[a, real]].univ = L.coord_space_nset
            ln: l in nset(coord_space(J)) = by(ns, L.member_univ)
            j: l in nset(coord_space(J)) and nlimit(coord_space(J), u, l, sequentially) = L.conjI(ln, nl2)
            r: any(k in nset(coord_space(J)) and nlimit(coord_space(J), u, k, sequentially) for k in vecsA) = by(j, witness=l)
    cp: all(implies(ncauchy(coord_space(J), u), any(k in nset(coord_space(J)) and nlimit(coord_space(J), u, k, sequentially) for k in vecsA)) for u in Fn[nat, Fn[a, real]]) = auto(r)
    both: is_semi_nspace(coord_space(J)) and all(implies(ncauchy(coord_space(J), u), any(k in nset(coord_space(J)) and nlimit(coord_space(J), u, k, sequentially) for k in vecsA)) for u in Fn[nat, Fn[a, real]]) = L.conjI(sv, cp)
    return by(L.is_semi_banach_def, both)


@theorem(theory="banach_spaces")
def is_banach_real_line():
    show(is_banach(real_line))
    s: is_semi_banach(real_line) = L.is_semi_banach_real_line
    d: is_definite(real_line) = L.is_definite_real_line
    return banach_intro(s, d)


@theorem(theory="banach_spaces")
def is_banach_vec_space(J: "'a set"):
    """R^J with the Euclidean norm is a Banach space."""
    fj = given(finite(J))
    show(is_banach(vec_space(J)))
    s: is_semi_banach(vec_space(J)) = is_semi_banach_vec_space(fj)
    d: is_definite(vec_space(J)) = L.is_definite_vec_space(fj)
    return banach_intro(s, d)


@theorem(theory="banach_spaces")
def banach_subspace_nspace(V: "('a set, 'a ⇒ real) prod", S: "'a set"):
    """A subspace with the same norm is a normed space."""
    sv, sub, ne, ca, cs = given(is_semi_nspace(V), S <= nset(V), any(x in S for x in va),
                                all(implies(x in S, implies(y in S, x + y in S)) for x in va for y in va),
                                all(implies(x in S, scale(s, x) in S) for s in real for x in va))
    show(is_semi_nspace(Pair(S, nnorm(V))))
    es: nset(Pair(S, nnorm(V))) == S = by((L.nset_def, L.pair_fst_def_1))
    en: nnorm(Pair(S, nnorm(V))) == nnorm(V) = by((L.nnorm_def, L.pair_snd_def_1))
    vs: is_vset(S) = L.vs_subset(L.ns_vset(sv), ne, ca, cs)
    for x in va:
        if x in S:
            xs: x in S
            xm: x in nset(V) = by(blast, sub, xs)
            n0: 0 <= nnorm(V, x) = L.ns_nonneg(sv, xm)
            for y in va:
                if y in S:
                    ys: y in S
                    ym: y in nset(V) = by(blast, sub, ys)
                    tr: nnorm(V, x + y) <= nnorm(V, x) + nnorm(V, y) = L.ns_triangle(sv, xm, ym)
            for s in real:
                sc: nnorm(V, scale(s, x)) == abs(s) * nnorm(V, x) = L.ns_scale_norm(sv, xm)
    c1: all(implies(x in S, 0 <= nnorm(V, x)) for x in va) = auto(n0)
    c2: all(implies(x in S, implies(y in S, nnorm(V, x + y) <= nnorm(V, x) + nnorm(V, y))) for x in va for y in va) = auto(tr)
    c3: all(implies(x in S, nnorm(V, scale(s, x)) == abs(s) * nnorm(V, x)) for s in real for x in va) = auto(sc)
    nm: is_seminorm(S, nnorm(V)) = L.nm_intro(c1, c2, c3)
    vs2: is_vset(nset(Pair(S, nnorm(V)))) = by(es, vs)
    nm2: is_seminorm(nset(Pair(S, nnorm(V))), nnorm(Pair(S, nnorm(V)))) = by(es, en, nm)
    return L.ns_intro(vs2, nm2)


@theorem(theory="banach_spaces")
def banach_subspace_banach(V: "('a set, 'a ⇒ real) prod", S: "'a set"):
    """A closed subspace of a Banach space is a Banach space."""
    bv, sub, ne, ca, cs, closed = given(is_semi_banach(V), S <= nset(V), any(x in S for x in va),
                                        all(implies(x in S, implies(y in S, x + y in S)) for x in va for y in va),
                                        all(implies(x in S, scale(s, x) in S) for s in real for x in va),
                                        all(implies(all(u(n) in S for n in nat), implies(l in nset(V), implies(nlimit(V, u, l, sequentially), l in S))) for u in seqs for l in va))
    show(is_semi_banach(Pair(S, nnorm(V))))
    pp: is_semi_nspace(V) and all(implies(ncauchy(V, w), any(l in nset(V) and nlimit(V, w, l, sequentially) for l in va)) for w in seqs) = by(L.is_semi_banach_def, bv)
    sv: is_semi_nspace(V) = L.conjD1(pp)
    cp: all(implies(ncauchy(V, w), any(l in nset(V) and nlimit(V, w, l, sequentially) for l in va)) for w in seqs) = L.conjD2(pp)
    W = Pair(S, nnorm(V))
    es: nset(Pair(S, nnorm(V))) == S = by((L.nset_def, L.pair_fst_def_1))
    en: nnorm(Pair(S, nnorm(V))) == nnorm(V) = by((L.nnorm_def, L.pair_snd_def_1))
    sw: is_semi_nspace(Pair(S, nnorm(V))) = banach_subspace_nspace(sv, sub, ne, ca, cs)
    for u in seqs:
        if ncauchy(Pair(S, nnorm(V)), u):
            cu: ncauchy(Pair(S, nnorm(V)), u)
            q = banach_ncauchy_parts(cu)
            um: all(u(n) in nset(Pair(S, nnorm(V))) for n in nat) = L.conjD1(q)
            for n in nat:
                a: u(n) in nset(Pair(S, nnorm(V))) = um
                us: u(n) in S = by(es, a)
                uv: u(n) in nset(V) = by(blast, sub, us)
            usm: all(u(n) in S for n in nat) = auto(us)
            uvm: all(u(n) in nset(V) for n in nat) = auto(uv)
            cc: all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(Pair(S, nnorm(V)), u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = L.conjD2(q)
            c2: all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(V, u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = by(cc, en)
            both: all(u(n) in nset(V) for n in nat) and all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(V, u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = L.conjI(uvm, c2)
            cuv: ncauchy(V, u) = by(L.ncauchy_def, both)
            k = cp(u)
            ex: any(l in nset(V) and nlimit(V, u, l, sequentially) for l in va) = k
            l, hl = choose(ex)
            lm: l in nset(V) = auto
            nl: nlimit(V, u, l, sequentially) = auto
            ls: l in S = by(closed, usm, lm, nl)
            d1: nlimit(V, u, l, sequentially) == tendsto_real(lambda n: nnorm(V, u(n) - l), 0, sequentially) = L.nlimit_def
            d2: nlimit(Pair(S, nnorm(V)), u, l, sequentially) == tendsto_real(lambda n: nnorm(Pair(S, nnorm(V)), u(n) - l), 0, sequentially) = L.nlimit_def
            nl2: nlimit(Pair(S, nnorm(V)), u, l, sequentially) = by(d1, d2, en, nl)
            lw: l in nset(Pair(S, nnorm(V))) = by(es, ls)
            j: l in nset(Pair(S, nnorm(V))) and nlimit(Pair(S, nnorm(V)), u, l, sequentially) = L.conjI(lw, nl2)
            r: any(k in nset(Pair(S, nnorm(V))) and nlimit(Pair(S, nnorm(V)), u, k, sequentially) for k in va) = by(j, witness=l)
    cpw: all(implies(ncauchy(Pair(S, nnorm(V)), u), any(k in nset(Pair(S, nnorm(V))) and nlimit(Pair(S, nnorm(V)), u, k, sequentially) for k in va)) for u in seqs) = auto(r)
    fin: is_semi_nspace(Pair(S, nnorm(V))) and all(implies(ncauchy(Pair(S, nnorm(V)), u), any(k in nset(Pair(S, nnorm(V))) and nlimit(Pair(S, nnorm(V)), u, k, sequentially) for k in va)) for u in seqs) = L.conjI(sw, cpw)
    return by(L.is_semi_banach_def, fin)


# --- continuous bounded functions ----------------------------------------------------------------


@theorem(theory="banach_spaces")
def banach_abs_tri(a0: real, b0: real, c0: real):
    """The triangle inequality for distances of reals."""
    show(abs(a0 - c0) <= abs(a0 - b0) + abs(b0 - c0))
    k1: abs(a0 - b0) <= abs(a0 - b0) = linarith
    b1: -(abs(a0 - b0)) <= a0 - b0 and a0 - b0 <= abs(a0 - b0) = by(L.real_abs_bounds, k1)
    k2: abs(b0 - c0) <= abs(b0 - c0) = linarith
    b2: -(abs(b0 - c0)) <= b0 - c0 and b0 - c0 <= abs(b0 - c0) = by(L.real_abs_bounds, k2)
    lo: -(abs(a0 - b0)) <= a0 - b0 = L.conjD1(b1)
    hi: a0 - b0 <= abs(a0 - b0) = L.conjD2(b1)
    lo2: -(abs(b0 - c0)) <= b0 - c0 = L.conjD1(b2)
    hi2: b0 - c0 <= abs(b0 - c0) = L.conjD2(b2)
    l: -(abs(a0 - b0) + abs(b0 - c0)) <= a0 - c0 = by(linarith, lo, lo2)
    u: a0 - c0 <= abs(a0 - b0) + abs(b0 - c0) = by(linarith, hi, hi2)
    both: -(abs(a0 - b0) + abs(b0 - c0)) <= a0 - c0 and a0 - c0 <= abs(a0 - b0) + abs(b0 - c0) = L.conjI(l, u)
    return by(L.real_abs_bounds, both)


@theorem(theory="banach_spaces")
def banach_continuous_real(top: "'a topology", f: "'a ⇒ real"):
    """A real function is continuous when near each point it stays within every distance."""
    show(continuous_map(top, euclideanreal, f) == all(implies(x in topspace(top), all(implies(0 < e, any(open_in(top, U) and x in U and all(implies(y in U, abs(f(y) - f(x)) < e) for y in va) for U in subsets)) for e in real)) for x in va))
    cm: continuous_map(top, euclideanreal, f) == (all(implies(x in topspace(top), f(x) in topspace(euclideanreal)) for x in va) and all(implies(open_in(euclideanreal, u), open_in(top, {x for x in va if x in topspace(top) and f(x) in u})) for u in realsets)) = L.continuous_map_def
    if continuous_map(top, euclideanreal, f):
        hc: continuous_map(top, euclideanreal, f)
        dd: all(implies(x in topspace(top), f(x) in topspace(euclideanreal)) for x in va) and all(implies(open_in(euclideanreal, u), open_in(top, {x for x in va if x in topspace(top) and f(x) in u})) for u in realsets) = by(cm, hc)
        op: all(implies(open_in(euclideanreal, u), open_in(top, {x for x in va if x in topspace(top) and f(x) in u})) for u in realsets) = L.conjD2(dd)
        for x in va:
            if x in topspace(top):
                xt: x in topspace(top)
                for e in real:
                    if 0 < e:
                        e0: 0 < e
                        J = {z for z in real if abs(z - f(x)) < e}
                        for z in real:
                            jm: (z in J) == (abs(z - f(x)) < e) = L.member_collect
                        for z in real:
                            if z in J:
                                zj: z in J
                                zz: abs(z - f(x)) < e = by(jm, zj)
                                pos: 0 < e - abs(z - f(x)) = by(linarith, zz)
                                for z1 in real:
                                    if abs(z1 - z) < e - abs(z - f(x)):
                                        d: abs(z1 - z) < e - abs(z - f(x))
                                        tr: abs(z1 - f(x)) <= abs(z1 - z) + abs(z - f(x)) = banach_abs_tri(a0=z1, b0=z, c0=f(x))
                                        lt: abs(z1 - f(x)) < e = by(linarith, tr, d)
                                        i: z1 in J = by(jm, lt)
                                al: all(implies(abs(z1 - z) < e - abs(z - f(x)), z1 in J) for z1 in real) = auto(i)
                                both: 0 < e - abs(z - f(x)) and all(implies(abs(z1 - z) < e - abs(z - f(x)), z1 in J) for z1 in real) = L.conjI(pos, al)
                                g: any(0 < d and all(implies(abs(z1 - z) < d, z1 in J) for z1 in real) for d in real) = by(both, witness=e - abs(z - f(x)))
                        ro_: all(implies(z in J, any(0 < d and all(implies(abs(z1 - z) < d, z1 in J) for z1 in real) for d in real)) for z in real) = auto(g)
                        ro: real_open(J) = by(L.real_open_def, ro_)
                        oj: open_in(euclideanreal, J) = by(L.open_in_euclideanreal, ro)
                        U = {w for w in va if w in topspace(top) and f(w) in J}
                        k = op(J)
                        ou: open_in(top, {w for w in va if w in topspace(top) and f(w) in J}) = by(k, oj)
                        for y in va:
                            um: (y in U) == (y in topspace(top) and f(y) in J) = L.member_collect
                        z0: f(x) - f(x) == 0 = ring
                        z1a: abs(real(0)) == 0 = L.real_abs_0
                        self_: abs(f(x) - f(x)) < e = by(linarith, z0, z1a, e0)
                        fj: f(x) in J = by(jm, self_)
                        xj: x in topspace(top) and f(x) in J = L.conjI(xt, fj)
                        xu: x in U = by(um, xj)
                        for y in va:
                            if y in U:
                                yu: y in U
                                q: y in topspace(top) and f(y) in J = by(um, yu)
                                qj: f(y) in J = L.conjD2(q)
                                lt2: abs(f(y) - f(x)) < e = by(jm, qj)
                        al2: all(implies(y in U, abs(f(y) - f(x)) < e) for y in va) = auto(lt2)
                        r3: open_in(top, U) and x in U and all(implies(y in U, abs(f(y) - f(x)) < e) for y in va) = L.conjI(ou, L.conjI(xu, al2))
                        g2: any(open_in(top, W) and x in W and all(implies(y in W, abs(f(y) - f(x)) < e) for y in va) for W in subsets) = by(r3, witness=U)
                pt: all(implies(0 < e, any(open_in(top, U) and x in U and all(implies(y in U, abs(f(y) - f(x)) < e) for y in va) for U in subsets)) for e in real) = auto(g2)
        fwd: all(implies(x in topspace(top), all(implies(0 < e, any(open_in(top, U) and x in U and all(implies(y in U, abs(f(y) - f(x)) < e) for y in va) for U in subsets)) for e in real)) for x in va) = auto(pt)
    if all(implies(x in topspace(top), all(implies(0 < e, any(open_in(top, U) and x in U and all(implies(y in U, abs(f(y) - f(x)) < e) for y in va) for U in subsets)) for e in real)) for x in va):
        hp: all(implies(x in topspace(top), all(implies(0 < e, any(open_in(top, U) and x in U and all(implies(y in U, abs(f(y) - f(x)) < e) for y in va) for U in subsets)) for e in real)) for x in va)
        for x in va:
            tt: topspace(euclideanreal) == Set[real].univ = L.topspace_euclideanreal
            fi: f(x) in topspace(euclideanreal) = by(tt, L.member_univ)
        c1: all(implies(x in topspace(top), f(x) in topspace(euclideanreal)) for x in va) = auto(fi)
        for u in realsets:
            if open_in(euclideanreal, u):
                ou0: open_in(euclideanreal, u)
                ro: real_open(u) = by(L.open_in_euclideanreal, ou0)
                rr: all(implies(z in u, any(0 < d and all(implies(abs(z1 - z) < d, z1 in u) for z1 in real) for d in real)) for z in real) = by(L.real_open_def, ro)
                W = {w for w in va if w in topspace(top) and f(w) in u}
                for y in va:
                    wm: (y in W) == (y in topspace(top) and f(y) in u) = L.member_collect
                C = {V for V in subsets if open_in(top, V) and V <= W}
                for V in subsets:
                    cm2: (V in C) == (open_in(top, V) and V <= W) = L.member_collect
                for V in subsets:
                    if V in C:
                        vc: V in C
                        vv: open_in(top, V) and V <= W = by(cm2, vc)
                        vo: open_in(top, V) = L.conjD1(vv)
                cl: all(implies(V in C, open_in(top, V)) for V in subsets) = auto(vo)
                un: open_in(top, Union(C)) = L.open_in_Union(cl)
                for x in va:
                    if x in W:
                        xw: x in W
                        d0: x in topspace(top) and f(x) in u = by(wm, xw)
                        xt: x in topspace(top) = L.conjD1(d0)
                        fu: f(x) in u = L.conjD2(d0)
                        ex1: any(0 < d and all(implies(abs(z1 - f(x)) < d, z1 in u) for z1 in real) for d in real) = rr
                        d, hd = choose(ex1)
                        dp: 0 < d = auto
                        ball: all(implies(abs(z1 - f(x)) < d, z1 in u) for z1 in real) = auto
                        h5: all(implies(0 < e, any(open_in(top, U) and x in U and all(implies(y in U, abs(f(y) - f(x)) < e) for y in va) for U in subsets)) for e in real) = by(hp, xt)
                        ex2: any(open_in(top, U) and x in U and all(implies(y in U, abs(f(y) - f(x)) < d) for y in va) for U in subsets) = by(h5, dp)
                        U, hU = choose(ex2)
                        uo: open_in(top, U) = auto
                        xu: x in U = auto
                        near: all(implies(y in U, abs(f(y) - f(x)) < d) for y in va) = auto
                        sb: U <= topspace(top) = L.open_in_subset
                        for y in va:
                            if y in U:
                                yu: y in U
                                yt: y in topspace(top) = by(blast, sb, yu)
                                lt: abs(f(y) - f(x)) < d = near
                                fy: f(y) in u = by(ball, lt)
                                j: y in topspace(top) and f(y) in u = L.conjI(yt, fy)
                                yw: y in W = by(wm, j)
                        sub2: U <= W = by(L.subset_def, auto(yw))
                        cond: open_in(top, U) and U <= W = L.conjI(uo, sub2)
                        uc: U in C = by(cm2, cond)
                        s3: U <= Union(C) = by(L.subset_Union, uc)
                        xin: x in Union(C) = by(blast, s3, xu)
                wsub: W <= Union(C) = by(L.subset_def, auto(xin))
                for x in va:
                    if x in Union(C):
                        xc: x in Union(C)
                        exa: any(x in V and V in C for V in subsets) = by(L.member_Union, xc)
                        V, hV = choose(exa)
                        xv: x in V = auto
                        vc2: V in C = auto
                        vv2: open_in(top, V) and V <= W = by(cm2, vc2)
                        vs: V <= W = L.conjD2(vv2)
                        xw2: x in W = by(blast, vs, xv)
                csub: Union(C) <= W = by(L.subset_def, auto(xw2))
                eq: Union(C) == W = by(blast, wsub, csub)
                wo: open_in(top, W) = by(eq, un)
        c2: all(implies(open_in(euclideanreal, u), open_in(top, {x for x in va if x in topspace(top) and f(x) in u})) for u in realsets) = auto(wo)
        bwd: continuous_map(top, euclideanreal, f) = by(cm, L.conjI(c1, c2))
    return auto(fwd, bwd)


@theorem(theory="banach_spaces")
def banach_nonempty(S: "real set", x: real):
    """A set with a member is not empty."""
    h = given(x in S)
    show(~(S == Set[real]()))
    if S == Set[real]():
        e: S == Set[real]()
        a: x in Set[real]() = by(e, h)
        b: ~(x in Set[real]()) = L.member_empty
        bad: False = auto(a, b)
    return auto(bad)


@theorem(theory="banach_spaces")
def banach_cont_parts(top: "'a topology"):
    """The vectors and the norm of the space of bounded continuous functions."""
    show(all((f in nset(cont_space(top))) == (continuous_map(top, euclideanreal, f) and any(all(implies(x in topspace(top), abs(f(x)) <= b) for x in va) for b in real)) for f in funs) and all(nnorm(cont_space(top), f) == inf({b for b in real if 0 <= b and all(implies(x in topspace(top), abs(f(x)) <= b) for x in va)}) for f in funs))
    es: nset(cont_space(top)) == {f for f in funs if continuous_map(top, euclideanreal, f) and any(all(implies(x in topspace(top), abs(f(x)) <= b) for x in va) for b in real)} = by((L.nset_def, L.cont_space_def, L.pair_fst_def_1))
    en: nnorm(cont_space(top)) == (lambda f: inf({b for b in real if 0 <= b and all(implies(x in topspace(top), abs(f(x)) <= b) for x in va)})) = by((L.nnorm_def, L.cont_space_def, L.pair_snd_def_1))
    for f in funs:
        m: (f in {f for f in funs if continuous_map(top, euclideanreal, f) and any(all(implies(x in topspace(top), abs(f(x)) <= b) for x in va) for b in real)}) == (continuous_map(top, euclideanreal, f) and any(all(implies(x in topspace(top), abs(f(x)) <= b) for x in va) for b in real)) = L.member_collect
        a: (f in nset(cont_space(top))) == (continuous_map(top, euclideanreal, f) and any(all(implies(x in topspace(top), abs(f(x)) <= b) for x in va) for b in real)) = by(es, m)
        n: nnorm(cont_space(top), f) == inf({b for b in real if 0 <= b and all(implies(x in topspace(top), abs(f(x)) <= b) for x in va)}) = by(en)
    aa: all((f in nset(cont_space(top))) == (continuous_map(top, euclideanreal, f) and any(all(implies(x in topspace(top), abs(f(x)) <= b) for x in va) for b in real)) for f in funs) = auto(a)
    nn: all(nnorm(cont_space(top), f) == inf({b for b in real if 0 <= b and all(implies(x in topspace(top), abs(f(x)) <= b) for x in va)}) for f in funs) = auto(n)
    return L.conjI(aa, nn)


@theorem(theory="banach_spaces")
def banach_cont_bounds(top: "'a topology", f: "'a ⇒ real", b: real):
    """The norm of a bounded function is the least nonnegative bound."""
    b0, bd = given(0 <= b, all(implies(x in topspace(top), abs(f(x)) <= b) for x in va))
    show(0 <= nnorm(cont_space(top), f) and nnorm(cont_space(top), f) <= b and all(implies(x in topspace(top), abs(f(x)) <= nnorm(cont_space(top), f)) for x in va))
    pp = banach_cont_parts(top=top)
    nf: all(nnorm(cont_space(top), g) == inf({c for c in real if 0 <= c and all(implies(x in topspace(top), abs(g(x)) <= c) for x in va)}) for g in funs) = L.conjD2(pp)
    S = {c for c in real if 0 <= c and all(implies(x in topspace(top), abs(f(x)) <= c) for x in va)}
    ne: nnorm(cont_space(top), f) == inf({c for c in real if 0 <= c and all(implies(x in topspace(top), abs(f(x)) <= c) for x in va)}) = nf
    for c in real:
        mm: (c in S) == (0 <= c and all(implies(x in topspace(top), abs(f(x)) <= c) for x in va)) = L.member_collect
    jj: 0 <= b and all(implies(x in topspace(top), abs(f(x)) <= b) for x in va) = L.conjI(b0, bd)
    bin: b in S = by(mm, jj)
    for c in real:
        if c in S:
            cs: c in S
            q: 0 <= c and all(implies(x in topspace(top), abs(f(x)) <= c) for x in va) = by(mm, cs)
            c0: 0 <= c = L.conjD1(q)
    low: all(implies(c in S, 0 <= c) for c in real) = auto(c0)
    snem: ~(S == Set[real]()) = banach_nonempty(bin)
    rb: b <= b = L.real_le_refl
    up: inf(S) <= b = L.real_inf_le(bin, rb, low)
    g0: 0 <= inf(S) = L.real_le_inf(snem, low)
    for x in va:
        if x in topspace(top):
            xt: x in topspace(top)
            for c in real:
                if c in S:
                    cs: c in S
                    q: 0 <= c and all(implies(x in topspace(top), abs(f(x)) <= c) for x in va) = by(mm, cs)
                    q2: all(implies(x in topspace(top), abs(f(x)) <= c) for x in va) = L.conjD2(q)
                    le: abs(f(x)) <= c = q2
            lx: all(implies(c in S, abs(f(x)) <= c) for c in real) = auto(le)
            r: abs(f(x)) <= inf(S) = L.real_le_inf(snem, lx)
    px: all(implies(x in topspace(top), abs(f(x)) <= inf(S)) for x in va) = auto(r)
    a1: 0 <= nnorm(cont_space(top), f) = by(ne, g0)
    a2: nnorm(cont_space(top), f) <= b = by(ne, up)
    a3: all(implies(x in topspace(top), abs(f(x)) <= nnorm(cont_space(top), f)) for x in va) = by(ne, px)
    return L.conjI(a1, L.conjI(a2, a3))


@theorem(theory="banach_spaces")
def banach_cont_in(top: "'a topology", f: "'a ⇒ real", b: real):
    """A bounded continuous function is in the space."""
    cf, bd = given(continuous_map(top, euclideanreal, f), all(implies(x in topspace(top), abs(f(x)) <= b) for x in va))
    show(f in nset(cont_space(top)))
    pp = banach_cont_parts(top=top)
    mf: all((g in nset(cont_space(top))) == (continuous_map(top, euclideanreal, g) and any(all(implies(x in topspace(top), abs(g(x)) <= c) for x in va) for c in real)) for g in funs) = L.conjD1(pp)
    ex: any(all(implies(x in topspace(top), abs(f(x)) <= c) for x in va) for c in real) = by(bd, witness=b)
    j: continuous_map(top, euclideanreal, f) and any(all(implies(x in topspace(top), abs(f(x)) <= c) for x in va) for c in real) = L.conjI(cf, ex)
    e: (f in nset(cont_space(top))) == (continuous_map(top, euclideanreal, f) and any(all(implies(x in topspace(top), abs(f(x)) <= c) for x in va) for c in real)) = mf
    return by(e, j)


@theorem(theory="banach_spaces")
def banach_cont_mem(top: "'a topology", f: "'a ⇒ real"):
    """A member of the space is continuous and bounded by its norm."""
    h = given(f in nset(cont_space(top)))
    show(continuous_map(top, euclideanreal, f) and 0 <= nnorm(cont_space(top), f) and all(implies(x in topspace(top), abs(f(x)) <= nnorm(cont_space(top), f)) for x in va))
    pp = banach_cont_parts(top=top)
    mf: all((g in nset(cont_space(top))) == (continuous_map(top, euclideanreal, g) and any(all(implies(x in topspace(top), abs(g(x)) <= c) for x in va) for c in real)) for g in funs) = L.conjD1(pp)
    e: (f in nset(cont_space(top))) == (continuous_map(top, euclideanreal, f) and any(all(implies(x in topspace(top), abs(f(x)) <= c) for x in va) for c in real)) = mf
    j: continuous_map(top, euclideanreal, f) and any(all(implies(x in topspace(top), abs(f(x)) <= c) for x in va) for c in real) = by(e, h)
    cf: continuous_map(top, euclideanreal, f) = L.conjD1(j)
    ex: any(all(implies(x in topspace(top), abs(f(x)) <= c) for x in va) for c in real) = L.conjD2(j)
    c, hc = choose(ex)
    zz: real(0) <= 0 = auto
    zo: real(0) <= c or real(0) <= 0 = auto(zz)
    d0: 0 <= max(c, 0) = by(L.real_le_max, zo)
    for x in va:
        if x in topspace(top):
            a: abs(f(x)) <= c = hc
            o: abs(f(x)) <= c or abs(f(x)) <= 0 = auto(a)
            r: abs(f(x)) <= max(c, 0) = by(L.real_le_max, o)
    bd: all(implies(x in topspace(top), abs(f(x)) <= max(c, 0)) for x in va) = auto(r)
    q = banach_cont_bounds(top=top, f=f, b=max(c, 0))
    qq: 0 <= nnorm(cont_space(top), f) and nnorm(cont_space(top), f) <= max(c, 0) and all(implies(x in topspace(top), abs(f(x)) <= nnorm(cont_space(top), f)) for x in va) = by(q, d0, bd)
    n0: 0 <= nnorm(cont_space(top), f) = L.conjD1(qq)
    al: all(implies(x in topspace(top), abs(f(x)) <= nnorm(cont_space(top), f)) for x in va) = L.conjD2(L.conjD2(qq))
    return L.conjI(cf, L.conjI(n0, al))


@theorem(theory="banach_spaces")
def banach_abs_add(x: real, y: real):
    """The triangle inequality for reals."""
    show(abs(x + y) <= abs(x) + abs(y))
    t = banach_abs_tri(a0=x + y, b0=y, c0=real(0))
    a1: x + y - y == x = ring
    a2: x + y - 0 == x + y = ring
    a3: y - 0 == y = ring
    b1: abs(x + y - y) == abs(x) = by(a1)
    b2: abs(x + y - 0) == abs(x + y) = by(a2)
    b3: abs(y - 0) == abs(y) = by(a3)
    return by(linarith, t, b1, b2, b3)


@theorem(theory="banach_spaces")
def banach_cont_add(top: "'a topology", f: "'a ⇒ real", g: "'a ⇒ real"):
    """A sum of continuous real functions is continuous."""
    cf, cg = given(continuous_map(top, euclideanreal, f), continuous_map(top, euclideanreal, g))
    show(continuous_map(top, euclideanreal, f + g))
    ch = banach_continuous_real(top=top, f=f)
    cff: all(implies(x in topspace(top), all(implies(0 < e, any(open_in(top, U) and x in U and all(implies(y in U, abs(f(y) - f(x)) < e) for y in va) for U in subsets)) for e in real)) for x in va) = by(ch, cf)
    ch2 = banach_continuous_real(top=top, f=g)
    cgg: all(implies(x in topspace(top), all(implies(0 < e, any(open_in(top, U) and x in U and all(implies(y in U, abs(g(y) - g(x)) < e) for y in va) for U in subsets)) for e in real)) for x in va) = by(ch2, cg)
    for x in va:
        if x in topspace(top):
            xt: x in topspace(top)
            for e in real:
                if 0 < e:
                    e0: 0 < e
                    e2: 0 < e / 2 = by(linarith, e0)
                    k1 = cff(x)
                    k2: all(implies(0 < d, any(open_in(top, U) and x in U and all(implies(y in U, abs(f(y) - f(x)) < d) for y in va) for U in subsets)) for d in real) = by(k1, xt)
                    k3 = cgg(x)
                    k4: all(implies(0 < d, any(open_in(top, U) and x in U and all(implies(y in U, abs(g(y) - g(x)) < d) for y in va) for U in subsets)) for d in real) = by(k3, xt)
                    ex1: any(open_in(top, U) and x in U and all(implies(y in U, abs(f(y) - f(x)) < e / 2) for y in va) for U in subsets) = by(k2, e2)
                    ex2: any(open_in(top, U) and x in U and all(implies(y in U, abs(g(y) - g(x)) < e / 2) for y in va) for U in subsets) = by(k4, e2)
                    U1, h1 = choose(ex1)
                    U2, h2 = choose(ex2)
                    o1: open_in(top, U1) = L.conjD1(h1)
                    x1: x in U1 = L.conjD1(L.conjD2(h1))
                    a1: all(implies(y in U1, abs(f(y) - f(x)) < e / 2) for y in va) = L.conjD2(L.conjD2(h1))
                    o2: open_in(top, U2) = L.conjD1(h2)
                    x2: x in U2 = L.conjD1(L.conjD2(h2))
                    a2: all(implies(y in U2, abs(g(y) - g(x)) < e / 2) for y in va) = L.conjD2(L.conjD2(h2))
                    oi: open_in(top, U1 & U2) = L.open_in_inter(o1, o2)
                    for y in va:
                        im: (y in U1 & U2) == (y in U1 and y in U2) = L.member_inter_iff
                    xx: x in U1 and x in U2 = L.conjI(x1, x2)
                    im2: (x in U1 & U2) == (x in U1 and x in U2) = L.member_inter_iff
                    xi: x in U1 & U2 = by(im2, xx)
                    for y in va:
                        if y in U1 & U2:
                            yi: y in U1 & U2
                            q: y in U1 and y in U2 = by(im, yi)
                            y1: y in U1 = L.conjD1(q)
                            y2: y in U2 = L.conjD2(q)
                            b1: abs(f(y) - f(x)) < e / 2 = by(a1, y1)
                            b2: abs(g(y) - g(x)) < e / 2 = by(a2, y2)
                            p1: (f + g)(y) == f(y) + g(y) = L.vec_plus_at
                            p2: (f + g)(x) == f(x) + g(x) = L.vec_plus_at
                            r1: (f + g)(y) - (f + g)(x) == (f(y) - f(x)) + (g(y) - g(x)) = by(linarith, p1, p2)
                            tr: abs((f(y) - f(x)) + (g(y) - g(x))) <= abs(f(y) - f(x)) + abs(g(y) - g(x)) = banach_abs_add(x=f(y) - f(x), y=g(y) - g(x))
                            lt: abs((f(y) - f(x)) + (g(y) - g(x))) < e = by(linarith, tr, b1, b2)
                            res: abs((f + g)(y) - (f + g)(x)) < e = by(r1, lt)
                    al: all(implies(y in U1 & U2, abs((f + g)(y) - (f + g)(x)) < e) for y in va) = auto(res)
                    r3: open_in(top, U1 & U2) and x in U1 & U2 and all(implies(y in U1 & U2, abs((f + g)(y) - (f + g)(x)) < e) for y in va) = L.conjI(oi, L.conjI(xi, al))
                    g2: any(open_in(top, W) and x in W and all(implies(y in W, abs((f + g)(y) - (f + g)(x)) < e) for y in va) for W in subsets) = by(r3, witness=U1 & U2)
            pt: all(implies(0 < e, any(open_in(top, U) and x in U and all(implies(y in U, abs((f + g)(y) - (f + g)(x)) < e) for y in va) for U in subsets)) for e in real) = auto(g2)
    fwd: all(implies(x in topspace(top), all(implies(0 < e, any(open_in(top, U) and x in U and all(implies(y in U, abs((f + g)(y) - (f + g)(x)) < e) for y in va) for U in subsets)) for e in real)) for x in va) = auto(pt)
    ch3 = banach_continuous_real(top=top, f=f + g)
    return by(ch3, fwd)


@theorem(theory="banach_spaces")
def banach_cont_scale(top: "'a topology", f: "'a ⇒ real", s: real):
    """A multiple of a continuous real function is continuous."""
    cf = given(continuous_map(top, euclideanreal, f))
    show(continuous_map(top, euclideanreal, scale(s, f)))
    ch = banach_continuous_real(top=top, f=f)
    cff: all(implies(x in topspace(top), all(implies(0 < e, any(open_in(top, U) and x in U and all(implies(y in U, abs(f(y) - f(x)) < e) for y in va) for U in subsets)) for e in real)) for x in va) = by(ch, cf)
    a0: 0 <= abs(s) = L.real_abs_pos
    dp: 0 < abs(s) + 1 = by(linarith, a0)
    for x in va:
        if x in topspace(top):
            xt: x in topspace(top)
            for e in real:
                if 0 < e:
                    e0: 0 < e
                    ed: 0 < e / (abs(s) + 1) = L.real_lt_div(e0, dp)
                    k1 = cff(x)
                    k2: all(implies(0 < c, any(open_in(top, U) and x in U and all(implies(y in U, abs(f(y) - f(x)) < c) for y in va) for U in subsets)) for c in real) = by(k1, xt)
                    ex1: any(open_in(top, U) and x in U and all(implies(y in U, abs(f(y) - f(x)) < e / (abs(s) + 1)) for y in va) for U in subsets) = by(k2, ed)
                    U1, h1 = choose(ex1)
                    o1: open_in(top, U1) = L.conjD1(h1)
                    x1: x in U1 = L.conjD1(L.conjD2(h1))
                    a1: all(implies(y in U1, abs(f(y) - f(x)) < e / (abs(s) + 1)) for y in va) = L.conjD2(L.conjD2(h1))
                    for y in va:
                        if y in U1:
                            y1: y in U1
                            b1: abs(f(y) - f(x)) < e / (abs(s) + 1) = by(a1, y1)
                            p1: scale(s, f)(y) == s * f(y) = L.vec_scale_at
                            p2: scale(s, f)(x) == s * f(x) = L.vec_scale_at
                            d1: s * (f(y) - f(x)) == s * f(y) - s * f(x) = ring
                            r1: scale(s, f)(y) - scale(s, f)(x) == s * (f(y) - f(x)) = by(linarith, p1, p2, d1)
                            am: abs(s * (f(y) - f(x))) == abs(s) * abs(f(y) - f(x)) = L.real_abs_mul
                            n0: 0 <= abs(f(y) - f(x)) = L.real_abs_pos
                            le0: abs(f(y) - f(x)) <= e / (abs(s) + 1) = by(linarith, b1)
                            m1: abs(s) * abs(f(y) - f(x)) <= abs(s) * (e / (abs(s) + 1)) = L.real_le_lmul(a0, le0)
                            nz: ~(abs(s) + 1 == 0) = by(linarith, dp)
                            m3: (abs(s) + 1) * (e / (abs(s) + 1)) == e = L.real_div_lmul(nz)
                            m4: (abs(s) + 1) * (e / (abs(s) + 1)) == abs(s) * (e / (abs(s) + 1)) + e / (abs(s) + 1) = ring
                            lt: abs(s * (f(y) - f(x))) < e = by(linarith, am, m1, m3, m4, ed)
                            res: abs(scale(s, f)(y) - scale(s, f)(x)) < e = by(r1, lt)
                    al: all(implies(y in U1, abs(scale(s, f)(y) - scale(s, f)(x)) < e) for y in va) = auto(res)
                    r3: open_in(top, U1) and x in U1 and all(implies(y in U1, abs(scale(s, f)(y) - scale(s, f)(x)) < e) for y in va) = L.conjI(o1, L.conjI(x1, al))
                    g2: any(open_in(top, W) and x in W and all(implies(y in W, abs(scale(s, f)(y) - scale(s, f)(x)) < e) for y in va) for W in subsets) = by(r3, witness=U1)
            pt: all(implies(0 < e, any(open_in(top, U) and x in U and all(implies(y in U, abs(scale(s, f)(y) - scale(s, f)(x)) < e) for y in va) for U in subsets)) for e in real) = auto(g2)
    fwd: all(implies(x in topspace(top), all(implies(0 < e, any(open_in(top, U) and x in U and all(implies(y in U, abs(scale(s, f)(y) - scale(s, f)(x)) < e) for y in va) for U in subsets)) for e in real)) for x in va) = auto(pt)
    ch3 = banach_continuous_real(top=top, f=scale(s, f))
    return by(ch3, fwd)


@theorem(theory="banach_spaces")
def banach_cont_zero(top: "'a topology"):
    """The zero function is continuous and bounded."""
    show(all(implies(x in topspace(top), abs(real(0)) <= 0) for x in va) and continuous_map(top, euclideanreal, Fn[a, real](lambda x: real(0))))
    z: abs(real(0)) == 0 = L.real_abs_0
    zz: abs(real(0)) <= 0 = by(linarith, z)
    b: all(implies(x in topspace(top), abs(real(0)) <= 0) for x in va) = auto(zz)
    k = Fn[a, real](lambda x: real(0))
    for x in va:
        if x in topspace(top):
            xt: x in topspace(top)
            for e in real:
                if 0 < e:
                    e0: 0 < e
                    ou: open_in(top, topspace(top)) = L.open_in_topspace
                    for y in va:
                        if y in topspace(top):
                            yt: y in topspace(top)
                            d0: k(y) - k(x) == 0 = auto
                            lt: abs(k(y) - k(x)) < e = by(linarith, d0, z, e0)
                    al: all(implies(y in topspace(top), abs(k(y) - k(x)) < e) for y in va) = auto(lt)
                    r3: open_in(top, topspace(top)) and x in topspace(top) and all(implies(y in topspace(top), abs(k(y) - k(x)) < e) for y in va) = L.conjI(ou, L.conjI(xt, al))
                    g2: any(open_in(top, W) and x in W and all(implies(y in W, abs(k(y) - k(x)) < e) for y in va) for W in subsets) = by(r3, witness=topspace(top))
            pt: all(implies(0 < e, any(open_in(top, U) and x in U and all(implies(y in U, abs(k(y) - k(x)) < e) for y in va) for U in subsets)) for e in real) = auto(g2)
    fwd: all(implies(x in topspace(top), all(implies(0 < e, any(open_in(top, U) and x in U and all(implies(y in U, abs(k(y) - k(x)) < e) for y in va) for U in subsets)) for e in real)) for x in va) = auto(pt)
    ch = banach_continuous_real(top=top, f=k)
    c: continuous_map(top, euclideanreal, k) = by(ch, fwd)
    return L.conjI(b, c)


@theorem(theory="banach_spaces")
def is_semi_nspace_cont_space(top: "'a topology"):
    """The bounded continuous functions with the supremum norm form a normed space."""
    show(is_semi_nspace(cont_space(top)))
    N = nnorm(cont_space(top))
    zc = banach_cont_zero(top=top)
    zb: all(implies(x in topspace(top), abs(real(0)) <= 0) for x in va) = L.conjD1(zc)
    zz: continuous_map(top, euclideanreal, Fn[a, real](lambda x: real(0))) = L.conjD2(zc)
    for x in va:
        if x in topspace(top):
            z1: abs(Fn[a, real](lambda y: real(0))(x)) <= 0 = by(zb, beta)
    zb2: all(implies(x in topspace(top), abs(Fn[a, real](lambda y: real(0))(x)) <= 0) for x in va) = auto(z1)
    zin: (Fn[a, real](lambda x: real(0))) in nset(cont_space(top)) = banach_cont_in(top=top, f=Fn[a, real](lambda x: real(0)), b=0)
    ne: any(f in nset(cont_space(top)) for f in funs) = by(zin, witness=Fn[a, real](lambda x: real(0)))
    for f in funs:
        for g in funs:
            if f in nset(cont_space(top)):
                if g in nset(cont_space(top)):
                    fm: f in nset(cont_space(top))
                    gm: g in nset(cont_space(top))
                    pf = banach_cont_mem(top=top, f=f)
                    qf: continuous_map(top, euclideanreal, f) and 0 <= nnorm(cont_space(top), f) and all(implies(x in topspace(top), abs(f(x)) <= nnorm(cont_space(top), f)) for x in va) = by(pf, fm)
                    pg = banach_cont_mem(top=top, f=g)
                    qg: continuous_map(top, euclideanreal, g) and 0 <= nnorm(cont_space(top), g) and all(implies(x in topspace(top), abs(g(x)) <= nnorm(cont_space(top), g)) for x in va) = by(pg, gm)
                    cf: continuous_map(top, euclideanreal, f) = L.conjD1(qf)
                    cg: continuous_map(top, euclideanreal, g) = L.conjD1(qg)
                    nf: 0 <= nnorm(cont_space(top), f) = L.conjD1(L.conjD2(qf))
                    ng: 0 <= nnorm(cont_space(top), g) = L.conjD1(L.conjD2(qg))
                    bf: all(implies(x in topspace(top), abs(f(x)) <= nnorm(cont_space(top), f)) for x in va) = L.conjD2(L.conjD2(qf))
                    bg: all(implies(x in topspace(top), abs(g(x)) <= nnorm(cont_space(top), g)) for x in va) = L.conjD2(L.conjD2(qg))
                    cs: continuous_map(top, euclideanreal, f + g) = banach_cont_add(top=top, f=f, g=g)
                    for x in va:
                        if x in topspace(top):
                            xt: x in topspace(top)
                            h1: abs(f(x)) <= nnorm(cont_space(top), f) = by(bf, xt)
                            h2: abs(g(x)) <= nnorm(cont_space(top), g) = by(bg, xt)
                            p: (f + g)(x) == f(x) + g(x) = L.vec_plus_at
                            pa: abs((f + g)(x)) == abs(f(x) + g(x)) = by(p)
                            tr: abs(f(x) + g(x)) <= abs(f(x)) + abs(g(x)) = banach_abs_add(x=f(x), y=g(x))
                            le: abs((f + g)(x)) <= nnorm(cont_space(top), f) + nnorm(cont_space(top), g) = by(linarith, pa, tr, h1, h2)
                    bs: all(implies(x in topspace(top), abs((f + g)(x)) <= nnorm(cont_space(top), f) + nnorm(cont_space(top), g)) for x in va) = auto(le)
                    sin: f + g in nset(cont_space(top)) = banach_cont_in(top=top, f=f + g, b=nnorm(cont_space(top), f) + nnorm(cont_space(top), g))
                    s0: 0 <= nnorm(cont_space(top), f) + nnorm(cont_space(top), g) = by(linarith, nf, ng)
                    sb = banach_cont_bounds(top=top, f=f + g, b=nnorm(cont_space(top), f) + nnorm(cont_space(top), g))
                    sq: 0 <= nnorm(cont_space(top), f + g) and nnorm(cont_space(top), f + g) <= nnorm(cont_space(top), f) + nnorm(cont_space(top), g) and all(implies(x in topspace(top), abs((f + g)(x)) <= nnorm(cont_space(top), f + g)) for x in va) = by(sb, s0, bs)
                    tri: nnorm(cont_space(top), f + g) <= nnorm(cont_space(top), f) + nnorm(cont_space(top), g) = L.conjD1(L.conjD2(sq))
    ca: all(implies(f in nset(cont_space(top)), implies(g in nset(cont_space(top)), f + g in nset(cont_space(top)))) for f in funs for g in funs) = auto(sin)
    ct: all(implies(f in nset(cont_space(top)), implies(g in nset(cont_space(top)), nnorm(cont_space(top), f + g) <= nnorm(cont_space(top), f) + nnorm(cont_space(top), g))) for f in funs for g in funs) = auto(tri)
    for s in real:
        for f in funs:
            if f in nset(cont_space(top)):
                fm: f in nset(cont_space(top))
                pf = banach_cont_mem(top=top, f=f)
                qf: continuous_map(top, euclideanreal, f) and 0 <= nnorm(cont_space(top), f) and all(implies(x in topspace(top), abs(f(x)) <= nnorm(cont_space(top), f)) for x in va) = by(pf, fm)
                cf: continuous_map(top, euclideanreal, f) = L.conjD1(qf)
                nf: 0 <= nnorm(cont_space(top), f) = L.conjD1(L.conjD2(qf))
                bf: all(implies(x in topspace(top), abs(f(x)) <= nnorm(cont_space(top), f)) for x in va) = L.conjD2(L.conjD2(qf))
                cs: continuous_map(top, euclideanreal, scale(s, f)) = banach_cont_scale(top=top, f=f, s=s)
                sa: 0 <= abs(s) = L.real_abs_pos
                p0: 0 <= abs(s) * nnorm(cont_space(top), f) = L.real_le_mul(sa, nf)
                for x in va:
                    if x in topspace(top):
                        xt: x in topspace(top)
                        h1: abs(f(x)) <= nnorm(cont_space(top), f) = by(bf, xt)
                        p: scale(s, f)(x) == s * f(x) = L.vec_scale_at
                        pa: abs(scale(s, f)(x)) == abs(s * f(x)) = by(p)
                        am: abs(s * f(x)) == abs(s) * abs(f(x)) = L.real_abs_mul
                        m1: abs(s) * abs(f(x)) <= abs(s) * nnorm(cont_space(top), f) = L.real_le_lmul(sa, h1)
                        le: abs(scale(s, f)(x)) <= abs(s) * nnorm(cont_space(top), f) = by(linarith, pa, am, m1)
                bs: all(implies(x in topspace(top), abs(scale(s, f)(x)) <= abs(s) * nnorm(cont_space(top), f)) for x in va) = auto(le)
                sin: scale(s, f) in nset(cont_space(top)) = banach_cont_in(top=top, f=scale(s, f), b=abs(s) * nnorm(cont_space(top), f))
                sb = banach_cont_bounds(top=top, f=scale(s, f), b=abs(s) * nnorm(cont_space(top), f))
                sq: 0 <= nnorm(cont_space(top), scale(s, f)) and nnorm(cont_space(top), scale(s, f)) <= abs(s) * nnorm(cont_space(top), f) and all(implies(x in topspace(top), abs(scale(s, f)(x)) <= nnorm(cont_space(top), scale(s, f))) for x in va) = by(sb, p0, bs)
                up: nnorm(cont_space(top), scale(s, f)) <= abs(s) * nnorm(cont_space(top), f) = L.conjD1(L.conjD2(sq))
                g0: 0 <= nnorm(cont_space(top), scale(s, f)) = L.conjD1(sq)
                gb: all(implies(x in topspace(top), abs(scale(s, f)(x)) <= nnorm(cont_space(top), scale(s, f))) for x in va) = L.conjD2(L.conjD2(sq))
                if s == 0:
                    s0: s == 0
                    az0: abs(s) == abs(real(0)) = by(s0)
                    z00: abs(real(0)) == 0 = L.real_abs_0
                    az: abs(s) == 0 = by(linarith, az0, z00)
                    mz0: abs(s) * nnorm(cont_space(top), f) == 0 * nnorm(cont_space(top), f) = by(az)
                    mz1: 0 * nnorm(cont_space(top), f) == 0 = ring
                    mz: abs(s) * nnorm(cont_space(top), f) == 0 = by(linarith, mz0, mz1)
                    eqa: nnorm(cont_space(top), scale(s, f)) == abs(s) * nnorm(cont_space(top), f) = by(linarith, up, g0, mz)
                if ~(s == 0):
                    sn: ~(s == 0)
                    ap: 0 < abs(s) = L.real_abs_nz(sn)
                    an: ~(abs(s) == 0) = by(linarith, ap)
                    qz: 0 * abs(s) == 0 = ring
                    qz2: 0 * abs(s) <= nnorm(cont_space(top), scale(s, f)) = by(linarith, qz, g0)
                    qe: (0 <= nnorm(cont_space(top), scale(s, f)) / abs(s)) == (0 * abs(s) <= nnorm(cont_space(top), scale(s, f))) = L.real_le_rdiv_eq(ap)
                    q0: 0 <= nnorm(cont_space(top), scale(s, f)) / abs(s) = by(qe, qz2)
                    for x in va:
                        if x in topspace(top):
                            xt: x in topspace(top)
                            h2: abs(scale(s, f)(x)) <= nnorm(cont_space(top), scale(s, f)) = by(gb, xt)
                            p: scale(s, f)(x) == s * f(x) = L.vec_scale_at
                            pa: abs(scale(s, f)(x)) == abs(s * f(x)) = by(p)
                            am: abs(s * f(x)) == abs(s) * abs(f(x)) = L.real_abs_mul
                            cm: abs(f(x)) * abs(s) == abs(s) * abs(f(x)) = ring
                            k: abs(f(x)) * abs(s) <= nnorm(cont_space(top), scale(s, f)) = by(linarith, h2, pa, am, cm)
                            qe1: (abs(f(x)) <= nnorm(cont_space(top), scale(s, f)) / abs(s)) == (abs(f(x)) * abs(s) <= nnorm(cont_space(top), scale(s, f))) = L.real_le_rdiv_eq(ap)
                            le2: abs(f(x)) <= nnorm(cont_space(top), scale(s, f)) / abs(s) = by(qe1, k)
                    bs2: all(implies(x in topspace(top), abs(f(x)) <= nnorm(cont_space(top), scale(s, f)) / abs(s)) for x in va) = auto(le2)
                    fb = banach_cont_bounds(top=top, f=f, b=nnorm(cont_space(top), scale(s, f)) / abs(s))
                    fq: 0 <= nnorm(cont_space(top), f) and nnorm(cont_space(top), f) <= nnorm(cont_space(top), scale(s, f)) / abs(s) and all(implies(x in topspace(top), abs(f(x)) <= nnorm(cont_space(top), f)) for x in va) = by(fb, q0, bs2)
                    fu: nnorm(cont_space(top), f) <= nnorm(cont_space(top), scale(s, f)) / abs(s) = L.conjD1(L.conjD2(fq))
                    qe2: (nnorm(cont_space(top), f) <= nnorm(cont_space(top), scale(s, f)) / abs(s)) == (nnorm(cont_space(top), f) * abs(s) <= nnorm(cont_space(top), scale(s, f))) = L.real_le_rdiv_eq(ap)
                    m2: nnorm(cont_space(top), f) * abs(s) <= nnorm(cont_space(top), scale(s, f)) = by(qe2, fu)
                    cm2: nnorm(cont_space(top), f) * abs(s) == abs(s) * nnorm(cont_space(top), f) = ring
                    eqb: nnorm(cont_space(top), scale(s, f)) == abs(s) * nnorm(cont_space(top), f) = by(linarith, up, m2, cm2)
                eqq: nnorm(cont_space(top), scale(s, f)) == abs(s) * nnorm(cont_space(top), f) = by(taut, eqa, eqb)
    cc: all(implies(f in nset(cont_space(top)), scale(s, f) in nset(cont_space(top))) for s in real for f in funs) = auto(sin)
    cn: all(implies(f in nset(cont_space(top)), nnorm(cont_space(top), scale(s, f)) == abs(s) * nnorm(cont_space(top), f)) for s in real for f in funs) = auto(eqq)
    for f in funs:
        if f in nset(cont_space(top)):
            fm: f in nset(cont_space(top))
            pf = banach_cont_mem(top=top, f=f)
            qf: continuous_map(top, euclideanreal, f) and 0 <= nnorm(cont_space(top), f) and all(implies(x in topspace(top), abs(f(x)) <= nnorm(cont_space(top), f)) for x in va) = by(pf, fm)
            nf: 0 <= nnorm(cont_space(top), f) = L.conjD1(L.conjD2(qf))
    cz: all(implies(f in nset(cont_space(top)), 0 <= nnorm(cont_space(top), f)) for f in funs) = auto(nf)
    r0: is_vset(Set[real].univ) = L.is_vset_real
    f0: is_vset(Set[Fn[a, real]].univ) = L.is_vset_fun(r0)
    vs: is_vset(nset(cont_space(top))) = L.vs_subset(f0, ne, ca, cc)
    nm: is_seminorm(nset(cont_space(top)), nnorm(cont_space(top))) = L.nm_intro(cz, ct, cn)
    return L.ns_intro(vs, nm)


@theorem(theory="banach_spaces")
def banach_abs_sym(x: real, y: real):
    """The distance of two reals is symmetric."""
    show(abs(x - y) == abs(y - x))
    a: x - y == -(y - x) = ring
    b: abs(x - y) == abs(-(y - x)) = by(a)
    c: abs(-(y - x)) == abs(y - x) = L.real_abs_neg
    return by(b, c)


@theorem(theory="banach_spaces")
def banach_cont_diff(top: "'a topology", f: "'a ⇒ real", g: "'a ⇒ real", x: a):
    """Values differ by at most the norm of the difference."""
    fm, gm, xt = given(f in nset(cont_space(top)), g in nset(cont_space(top)), x in topspace(top))
    show(abs(f(x) - g(x)) <= nnorm(cont_space(top), f - g))
    sv: is_semi_nspace(cont_space(top)) = is_semi_nspace_cont_space(top=top)
    dm: f - g in nset(cont_space(top)) = L.ns_sub(sv, fm, gm)
    k = banach_cont_mem(top=top, f=f - g)
    q: continuous_map(top, euclideanreal, f - g) and 0 <= nnorm(cont_space(top), f - g) and all(implies(y in topspace(top), abs((f - g)(y)) <= nnorm(cont_space(top), f - g)) for y in va) = by(k, dm)
    b: all(implies(y in topspace(top), abs((f - g)(y)) <= nnorm(cont_space(top), f - g)) for y in va) = L.conjD2(L.conjD2(q))
    h: abs((f - g)(x)) <= nnorm(cont_space(top), f - g) = by(b, xt)
    p: (f - g)(x) == f(x) - g(x) = L.vec_minus_at
    pa: abs((f - g)(x)) == abs(f(x) - g(x)) = by(p)
    return by(linarith, h, pa)


@theorem(theory="banach_spaces")
def banach_cont_complete(top: "'a topology", u: "nat ⇒ 'a ⇒ real"):
    """A Cauchy sequence of bounded continuous functions converges in the space."""
    cu = given(ncauchy(cont_space(top), u))
    show(any(g in nset(cont_space(top)) and nlimit(cont_space(top), u, g, sequentially) for g in funs))
    sv: is_semi_nspace(cont_space(top)) = is_semi_nspace_cont_space(top=top)
    pp = banach_ncauchy_parts(cu)
    um: all(u(n) in nset(cont_space(top)) for n in nat) = L.conjD1(pp)
    cc: all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(cont_space(top), u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = L.conjD2(pp)
    for i in nat:
        for j in nat:
            for x in va:
                if x in topspace(top):
                    xt: x in topspace(top)
                    mi: u(i) in nset(cont_space(top)) = um
                    mj: u(j) in nset(cont_space(top)) = um
                    dd: abs(u(i)(x) - u(j)(x)) <= nnorm(cont_space(top), u(i) - u(j)) = banach_cont_diff(top=top, f=u(i), g=u(j), x=x)
    dif: all(all(all(implies(x in topspace(top), abs(u(i)(x) - u(j)(x)) <= nnorm(cont_space(top), u(i) - u(j))) for x in va) for j in nat) for i in nat) = auto(dd)
    for x in va:
        if x in topspace(top):
            xt: x in topspace(top)
            rv: is_semi_nspace(real_line) = L.is_semi_nspace_real_line
            for n in nat:
                m: u(n)(x) in nset(real_line) = by(L.rl_nset, L.member_univ)
            rm: all(u(n)(x) in nset(real_line) for n in nat) = auto(m)
            for e in real:
                if 0 < e:
                    e0: 0 < e
                    ex: any(all(all(implies(N <= i, implies(N <= j, nnorm(cont_space(top), u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat) = by(cc, e0)
                    N, hN = choose(ex)
                    for i in nat:
                        for j in nat:
                            if N <= i:
                                if N <= j:
                                    s: nnorm(cont_space(top), u(i) - u(j)) < e = hN
                                    c: abs(u(i)(x) - u(j)(x)) <= nnorm(cont_space(top), u(i) - u(j)) = by(dif, xt)
                                    nm: nnorm(real_line, u(i)(x) - u(j)(x)) == abs(u(i)(x) - u(j)(x)) = L.rl_norm
                                    fin: nnorm(real_line, u(i)(x) - u(j)(x)) < e = by(linarith, nm, c, s)
                    w: any(all(all(implies(N <= i, implies(N <= j, nnorm(real_line, u(i)(x) - u(j)(x)) < e)) for j in nat) for i in nat) for N in nat) = by(witness=N)
            rc: all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(real_line, u(i)(x) - u(j)(x)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = auto(w)
            both: all(u(n)(x) in nset(real_line) for n in nat) and all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(real_line, u(i)(x) - u(j)(x)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = L.conjI(rm, rc)
            cu1: ncauchy(real_line, lambda n: u(n)(x)) = by(L.ncauchy_def, both)
            lim: any(tendsto_real(lambda n: u(n)(x), l, sequentially) for l in real) = banach_real_cauchy(cu1)
            l, hl = choose(lim)
            w1: any(implies(x in topspace(top), tendsto_real(lambda n: u(n)(x), m, sequentially)) for m in real) = by(auto(hl), witness=l)
        if ~(x in topspace(top)):
            nx: ~(x in topspace(top))
            im0: implies(x in topspace(top), tendsto_real(lambda n: u(n)(x), 0, sequentially)) = auto(nx)
            w2: any(implies(x in topspace(top), tendsto_real(lambda n: u(n)(x), m, sequentially)) for m in real) = by(im0, witness=0)
        w3: any(implies(x in topspace(top), tendsto_real(lambda n: u(n)(x), m, sequentially)) for m in real) = by(taut, w1, w2)
    ex1: all(any(implies(x in topspace(top), tendsto_real(lambda n: u(n)(x), m, sequentially)) for m in real) for x in va) = auto(w3)
    sk: any(all(implies(x in topspace(top), tendsto_real(lambda n: u(n)(x), g(x), sequentially)) for x in va) for g in funs) = by(L.skolem_thm, ex1)
    g, hg = choose(sk)
    for e in real:
        if 0 < e:
            e0: 0 < e
            ex2: any(all(all(implies(N <= i, implies(N <= j, nnorm(cont_space(top), u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat) = by(cc, e0)
            N, hN = choose(ex2)
            for i in nat:
                if N <= i:
                    iN: N <= i
                    for x in va:
                        if x in topspace(top):
                            xt: x in topspace(top)
                            t0: tendsto_real(lambda n: u(n)(x), g(x), sequentially) = by(hg, xt)
                            t1: tendsto_real(lambda n: u(i)(x), u(i)(x), sequentially) = L.reallim_const
                            t2: tendsto_real(lambda n: u(i)(x) - u(n)(x), u(i)(x) - g(x), sequentially) = L.reallim_sub(t1, t0)
                            t3: tendsto_real(lambda n: abs(u(i)(x) - u(n)(x)), abs(u(i)(x) - g(x)), sequentially) = L.reallim_abs(t2)
                            for j in nat:
                                if N <= j:
                                    jN: N <= j
                                    s: nnorm(cont_space(top), u(i) - u(j)) < e = by(hN, iN, jN)
                                    c: abs(u(i)(x) - u(j)(x)) <= nnorm(cont_space(top), u(i) - u(j)) = by(dif, xt)
                                    le: abs(u(i)(x) - u(j)(x)) <= e = by(linarith, s, c)
                            al: all(implies(N <= j, abs(u(i)(x) - u(j)(x)) <= e) for j in nat) = auto(le)
                            evx: any(all(implies(M <= j, abs(u(i)(x) - u(j)(x)) <= e) for j in nat) for M in nat) = by(al, witness=N)
                            ev: eventually(lambda j: abs(u(i)(x) - u(j)(x)) <= e, sequentially) = by(L.eventually_sequentially, evx)
                            nt: ~(trivial_limit(sequentially)) = L.trivial_limit_sequentially
                            r: abs(u(i)(x) - g(x)) <= e = L.reallim_ubound(t3, nt, ev)
            unif: all(all(implies(N <= i, implies(x in topspace(top), abs(u(i)(x) - g(x)) <= e)) for x in va) for i in nat) = auto(r)
            unx: any(all(all(implies(N <= i, implies(x in topspace(top), abs(u(i)(x) - g(x)) <= e)) for x in va) for i in nat) for N in nat) = by(unif, witness=N)
    U: all(implies(0 < e, any(all(all(implies(N <= i, implies(x in topspace(top), abs(u(i)(x) - g(x)) <= e)) for x in va) for i in nat) for N in nat)) for e in real) = auto(unx)
    ch = banach_continuous_real(top=top, f=g)
    for x in va:
        if x in topspace(top):
            xt: x in topspace(top)
            for e in real:
                if 0 < e:
                    e0: 0 < e
                    e4: 0 < e / 4 = by(linarith, e0)
                    ex3: any(all(all(implies(N <= i, implies(x1 in topspace(top), abs(u(i)(x1) - g(x1)) <= e / 4)) for x1 in va) for i in nat) for N in nat) = by(U, e4)
                    N, hN = choose(ex3)
                    mN: u(N) in nset(cont_space(top)) = um
                    km = banach_cont_mem(top=top, f=u(N))
                    q: continuous_map(top, euclideanreal, u(N)) and 0 <= nnorm(cont_space(top), u(N)) and all(implies(y in topspace(top), abs(u(N)(y)) <= nnorm(cont_space(top), u(N))) for y in va) = by(km, mN)
                    cN: continuous_map(top, euclideanreal, u(N)) = L.conjD1(q)
                    ch2 = banach_continuous_real(top=top, f=u(N))
                    cff: all(implies(z in topspace(top), all(implies(0 < d, any(open_in(top, W) and z in W and all(implies(y in W, abs(u(N)(y) - u(N)(z)) < d) for y in va) for W in subsets)) for d in real)) for z in va) = by(ch2, cN)
                    k1 = cff(x)
                    k2: all(implies(0 < d, any(open_in(top, W) and x in W and all(implies(y in W, abs(u(N)(y) - u(N)(x)) < d) for y in va) for W in subsets)) for d in real) = by(k1, xt)
                    ex4: any(open_in(top, W) and x in W and all(implies(y in W, abs(u(N)(y) - u(N)(x)) < e / 4) for y in va) for W in subsets) = by(k2, e4)
                    W, hW = choose(ex4)
                    ow: open_in(top, W) = L.conjD1(hW)
                    xw: x in W = L.conjD1(L.conjD2(hW))
                    aw: all(implies(y in W, abs(u(N)(y) - u(N)(x)) < e / 4) for y in va) = L.conjD2(L.conjD2(hW))
                    ws: W <= topspace(top) = L.open_in_subset(ow)
                    nn: N <= N = arith
                    bx: abs(u(N)(x) - g(x)) <= e / 4 = by(hN, nn, xt)
                    for y in va:
                        if y in W:
                            yw: y in W
                            yt: y in topspace(top) = by(blast, ws, yw)
                            by_: abs(u(N)(y) - g(y)) <= e / 4 = by(hN, nn, yt)
                            my: abs(u(N)(y) - u(N)(x)) < e / 4 = by(aw, yw)
                            s1: abs(g(y) - g(x)) <= abs(g(y) - u(N)(y)) + abs(u(N)(y) - g(x)) = banach_abs_tri(a0=g(y), b0=u(N)(y), c0=g(x))
                            s2: abs(u(N)(y) - g(x)) <= abs(u(N)(y) - u(N)(x)) + abs(u(N)(x) - g(x)) = banach_abs_tri(a0=u(N)(y), b0=u(N)(x), c0=g(x))
                            s3: abs(g(y) - u(N)(y)) == abs(u(N)(y) - g(y)) = banach_abs_sym(x=g(y), y=u(N)(y))
                            res: abs(g(y) - g(x)) < e = by(linarith, s1, s2, s3, by_, my, bx, e0)
                    al: all(implies(y in W, abs(g(y) - g(x)) < e) for y in va) = auto(res)
                    r3: open_in(top, W) and x in W and all(implies(y in W, abs(g(y) - g(x)) < e) for y in va) = L.conjI(ow, L.conjI(xw, al))
                    g2: any(open_in(top, V) and x in V and all(implies(y in V, abs(g(y) - g(x)) < e) for y in va) for V in subsets) = by(r3, witness=W)
            pt: all(implies(0 < e, any(open_in(top, V) and x in V and all(implies(y in V, abs(g(y) - g(x)) < e) for y in va) for V in subsets)) for e in real) = auto(g2)
    fwd: all(implies(x in topspace(top), all(implies(0 < e, any(open_in(top, V) and x in V and all(implies(y in V, abs(g(y) - g(x)) < e) for y in va) for V in subsets)) for e in real)) for x in va) = auto(pt)
    cg: continuous_map(top, euclideanreal, g) = by(ch, fwd)
    one: real(0) < 1 = auto
    ex5: any(all(all(implies(N <= i, implies(x in topspace(top), abs(u(i)(x) - g(x)) <= 1)) for x in va) for i in nat) for N in nat) = by(U, one)
    N, hN = choose(ex5)
    mN: u(N) in nset(cont_space(top)) = um
    km = banach_cont_mem(top=top, f=u(N))
    q: continuous_map(top, euclideanreal, u(N)) and 0 <= nnorm(cont_space(top), u(N)) and all(implies(y in topspace(top), abs(u(N)(y)) <= nnorm(cont_space(top), u(N))) for y in va) = by(km, mN)
    bN: all(implies(y in topspace(top), abs(u(N)(y)) <= nnorm(cont_space(top), u(N))) for y in va) = L.conjD2(L.conjD2(q))
    nn: N <= N = arith
    for x in va:
        if x in topspace(top):
            xt: x in topspace(top)
            d: abs(u(N)(x) - g(x)) <= 1 = by(hN, nn, xt)
            b: abs(u(N)(x)) <= nnorm(cont_space(top), u(N)) = by(bN, xt)
            t: abs(g(x) - 0) <= abs(g(x) - u(N)(x)) + abs(u(N)(x) - 0) = banach_abs_tri(a0=g(x), b0=u(N)(x), c0=0)
            e1: g(x) - 0 == g(x) = ring
            e2: u(N)(x) - 0 == u(N)(x) = ring
            a1: abs(g(x) - 0) == abs(g(x)) = by(e1)
            a2: abs(u(N)(x) - 0) == abs(u(N)(x)) = by(e2)
            a3: abs(g(x) - u(N)(x)) == abs(u(N)(x) - g(x)) = banach_abs_sym(x=g(x), y=u(N)(x))
            res: abs(g(x)) <= nnorm(cont_space(top), u(N)) + 1 = by(linarith, t, a1, a2, a3, d, b)
    bg: all(implies(x in topspace(top), abs(g(x)) <= nnorm(cont_space(top), u(N)) + 1) for x in va) = auto(res)
    gin: g in nset(cont_space(top)) = banach_cont_in(top=top, f=g, b=nnorm(cont_space(top), u(N)) + 1)
    for e in real:
        if 0 < e:
            e0: 0 < e
            e2: 0 < e / 2 = by(linarith, e0)
            ex6: any(all(all(implies(M <= i, implies(x in topspace(top), abs(u(i)(x) - g(x)) <= e / 2)) for x in va) for i in nat) for M in nat) = by(U, e2)
            M, hM = choose(ex6)
            for n in nat:
                if M <= n:
                    nM: M <= n
                    for x in va:
                        if x in topspace(top):
                            xt: x in topspace(top)
                            d1: abs(u(n)(x) - g(x)) <= e / 2 = by(hM, nM, xt)
                            p: (u(n) - g)(x) == u(n)(x) - g(x) = L.vec_minus_at
                            pa: abs((u(n) - g)(x)) == abs(u(n)(x) - g(x)) = by(p)
                            le: abs((u(n) - g)(x)) <= e / 2 = by(linarith, d1, pa)
                    bs: all(implies(x in topspace(top), abs((u(n) - g)(x)) <= e / 2) for x in va) = auto(le)
                    h0: 0 <= e / 2 = by(linarith, e0)
                    sb = banach_cont_bounds(top=top, f=u(n) - g, b=e / 2)
                    sq: 0 <= nnorm(cont_space(top), u(n) - g) and nnorm(cont_space(top), u(n) - g) <= e / 2 and all(implies(x in topspace(top), abs((u(n) - g)(x)) <= nnorm(cont_space(top), u(n) - g)) for x in va) = by(sb, h0, bs)
                    up: nnorm(cont_space(top), u(n) - g) <= e / 2 = L.conjD1(L.conjD2(sq))
                    lt: nnorm(cont_space(top), u(n) - g) < e = by(linarith, up, e0)
            al: all(implies(M <= n, nnorm(cont_space(top), u(n) - g) < e) for n in nat) = auto(lt)
            exn: any(all(implies(K <= n, nnorm(cont_space(top), u(n) - g) < e) for n in nat) for K in nat) = by(al, witness=M)
    lm: all(implies(0 < e, any(all(implies(K <= n, nnorm(cont_space(top), u(n) - g) < e) for n in nat) for K in nat)) for e in real) = auto(exn)
    d = banach_nlimit_sequentially(sv, um, gin)
    nl: nlimit(cont_space(top), u, g, sequentially) = by(d, lm)
    j: g in nset(cont_space(top)) and nlimit(cont_space(top), u, g, sequentially) = L.conjI(gin, nl)
    return by(j, witness=g)


@theorem(theory="banach_spaces")
def is_semi_banach_cont_space(top: "'a topology"):
    """The bounded continuous real functions with the supremum norm are complete."""
    show(is_semi_banach(cont_space(top)))
    sv: is_semi_nspace(cont_space(top)) = is_semi_nspace_cont_space(top=top)
    for u in funseqs:
        if ncauchy(cont_space(top), u):
            cu: ncauchy(cont_space(top), u)
            r: any(g in nset(cont_space(top)) and nlimit(cont_space(top), u, g, sequentially) for g in funs) = banach_cont_complete(top, u)
    cp: all(implies(ncauchy(cont_space(top), u), any(g in nset(cont_space(top)) and nlimit(cont_space(top), u, g, sequentially) for g in funs)) for u in funseqs) = auto(r)
    both: is_semi_nspace(cont_space(top)) and all(implies(ncauchy(cont_space(top), u), any(g in nset(cont_space(top)) and nlimit(cont_space(top), u, g, sequentially) for g in funs)) for u in funseqs) = L.conjI(sv, cp)
    return by(L.is_semi_banach_def, both)


@theorem(theory="banach_spaces")
def banach_op_parts(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod"):
    """The vectors and the norm of the space of bounded linear maps."""
    show(all((h in nset(op_space(V, W))) == bounded_linear(V, W, h) for h in maps) and nnorm(op_space(V, W)) == op_norm(V, W))
    es: nset(op_space(V, W)) == {h for h in maps if bounded_linear(V, W, h)} = by((L.nset_def, L.op_space_def, L.pair_fst_def_1))
    en: nnorm(op_space(V, W)) == op_norm(V, W) = by((L.nnorm_def, L.op_space_def, L.pair_snd_def_1))
    for h in maps:
        m: (h in {h for h in maps if bounded_linear(V, W, h)}) == bounded_linear(V, W, h) = L.member_collect
        a: (h in nset(op_space(V, W))) == bounded_linear(V, W, h) = by(es, m)
    aa: all((h in nset(op_space(V, W))) == bounded_linear(V, W, h) for h in maps) = auto(a)
    return L.conjI(aa, en)


@theorem(theory="banach_spaces")
def op_norm_least(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", h: "'a ⇒ 'b", b: real):
    """The operator norm is at most any nonnegative bound."""
    b0, bd = given(0 <= b, all(implies(x in nset(V), nnorm(W, h(x)) <= b * nnorm(V, x)) for x in va))
    show(op_norm(V, W, h) <= b)
    S = {c for c in real if 0 <= c and all(implies(x in nset(V), nnorm(W, h(x)) <= c * nnorm(V, x)) for x in va)}
    ne: op_norm(V, W, h) == inf({c for c in real if 0 <= c and all(implies(x in nset(V), nnorm(W, h(x)) <= c * nnorm(V, x)) for x in va)}) = L.op_norm_def
    for c in real:
        mm: (c in S) == (0 <= c and all(implies(x in nset(V), nnorm(W, h(x)) <= c * nnorm(V, x)) for x in va)) = L.member_collect
    jj: 0 <= b and all(implies(x in nset(V), nnorm(W, h(x)) <= b * nnorm(V, x)) for x in va) = L.conjI(b0, bd)
    bin: b in S = by(mm, jj)
    for c in real:
        if c in S:
            cs: c in S
            q: 0 <= c and all(implies(x in nset(V), nnorm(W, h(x)) <= c * nnorm(V, x)) for x in va) = by(mm, cs)
            c0: 0 <= c = L.conjD1(q)
    low: all(implies(c in S, 0 <= c) for c in real) = auto(c0)
    rb: b <= b = L.real_le_refl
    up: inf(S) <= b = L.real_inf_le(bin, rb, low)
    return by(ne, up)


@theorem(theory="banach_spaces")
def op_norm_bound(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", h: "'a ⇒ 'b"):
    """A bounded linear map is bounded by its operator norm, which is not negative."""
    sv, sw, bl = given(is_semi_nspace(V), is_semi_nspace(W), bounded_linear(V, W, h))
    show(0 <= op_norm(V, W, h) and all(implies(x in nset(V), nnorm(W, h(x)) <= op_norm(V, W, h) * nnorm(V, x)) for x in va))
    S = {c for c in real if 0 <= c and all(implies(x in nset(V), nnorm(W, h(x)) <= c * nnorm(V, x)) for x in va)}
    ne: op_norm(V, W, h) == inf({c for c in real if 0 <= c and all(implies(x in nset(V), nnorm(W, h(x)) <= c * nnorm(V, x)) for x in va)}) = L.op_norm_def
    for c in real:
        mm: (c in S) == (0 <= c and all(implies(x in nset(V), nnorm(W, h(x)) <= c * nnorm(V, x)) for x in va)) = L.member_collect
    ex: any(0 <= B and all(implies(x in nset(V), nnorm(W, h(x)) <= B * nnorm(V, x)) for x in va) for B in real) = L.bl_bound(bl)
    B, hB = choose(ex)
    bin: B in S = by(mm, hB)
    for c in real:
        if c in S:
            cs: c in S
            q: 0 <= c and all(implies(x in nset(V), nnorm(W, h(x)) <= c * nnorm(V, x)) for x in va) = by(mm, cs)
            c0: 0 <= c = L.conjD1(q)
    low: all(implies(c in S, 0 <= c) for c in real) = auto(c0)
    snem: ~(S == Set[real]()) = banach_nonempty(bin)
    g0: 0 <= inf(S) = L.real_le_inf(snem, low)
    for x in va:
        if x in nset(V):
            xm: x in nset(V)
            hx: h(x) in nset(W) = L.bl_in(bl, xm)
            w0: 0 <= nnorm(W, h(x)) = L.ns_nonneg(sw, hx)
            v0: 0 <= nnorm(V, x) = L.ns_nonneg(sv, xm)
            if nnorm(V, x) == 0:
                z: nnorm(V, x) == 0
                Bq: all(implies(y in nset(V), nnorm(W, h(y)) <= B * nnorm(V, y)) for y in va) = L.conjD2(hB)
                b1: nnorm(W, h(x)) <= B * nnorm(V, x) = by(Bq, xm)
                z1: B * nnorm(V, x) == B * 0 = by(z)
                z2: B * 0 == 0 = ring
                z3: inf(S) * nnorm(V, x) == inf(S) * 0 = by(z)
                z4: inf(S) * 0 == 0 = ring
                c1: nnorm(W, h(x)) <= inf(S) * nnorm(V, x) = by(linarith, b1, z1, z2, z3, z4)
            if ~(nnorm(V, x) == 0):
                nz: ~(nnorm(V, x) == 0)
                vp: 0 < nnorm(V, x) = by(linarith, v0, nz)
                for c in real:
                    if c in S:
                        cs: c in S
                        q: 0 <= c and all(implies(y in nset(V), nnorm(W, h(y)) <= c * nnorm(V, y)) for y in va) = by(mm, cs)
                        qa: all(implies(y in nset(V), nnorm(W, h(y)) <= c * nnorm(V, y)) for y in va) = L.conjD2(q)
                        k1: nnorm(W, h(x)) <= c * nnorm(V, x) = by(qa, xm)
                        e1: (nnorm(W, h(x)) / nnorm(V, x) <= c) == (nnorm(W, h(x)) <= c * nnorm(V, x)) = L.real_le_ldiv_eq(vp)
                        k2: nnorm(W, h(x)) / nnorm(V, x) <= c = by(e1, k1)
                lx: all(implies(c in S, nnorm(W, h(x)) / nnorm(V, x) <= c) for c in real) = auto(k2)
                li: nnorm(W, h(x)) / nnorm(V, x) <= inf(S) = L.real_le_inf(snem, lx)
                e2: (nnorm(W, h(x)) / nnorm(V, x) <= inf(S)) == (nnorm(W, h(x)) <= inf(S) * nnorm(V, x)) = L.real_le_ldiv_eq(vp)
                c2: nnorm(W, h(x)) <= inf(S) * nnorm(V, x) = by(e2, li)
            res: nnorm(W, h(x)) <= inf(S) * nnorm(V, x) = by(taut, c1, c2)
    px: all(implies(x in nset(V), nnorm(W, h(x)) <= inf(S) * nnorm(V, x)) for x in va) = auto(res)
    a1: 0 <= op_norm(V, W, h) = by(ne, g0)
    a2: all(implies(x in nset(V), nnorm(W, h(x)) <= op_norm(V, W, h) * nnorm(V, x)) for x in va) = by(ne, px)
    return L.conjI(a1, a2)


@theorem(theory="banach_spaces")
def banach_univ_vset(S: "'b set"):
    """The vector space laws hold on the whole type."""
    h = given(is_vset(S))
    show(is_vset(Set[b].univ))
    d: is_vset(S) == ((all(x + y == y + x for x in vb for y in vb) and all(x + y + z == x + (y + z) for x in vb for y in vb for z in vb) and all(x + scale(0, y) == x for x in vb for y in vb) and all(x - y == x + scale(-1, y) for x in vb for y in vb) and all(scale(1, x) == x for x in vb) and all(scale(c, scale(e, x)) == scale(c * e, x) for c in real for e in real for x in vb) and all(scale(c + e, x) == scale(c, x) + scale(e, x) for c in real for e in real for x in vb) and all(scale(c, x + y) == scale(c, x) + scale(c, y) for c in real for x in vb for y in vb)) and any(x in S for x in vb) and all(implies(x in S, implies(y in S, x + y in S)) for x in vb for y in vb) and all(implies(x in S, scale(c, x) in S) for c in real for x in vb)) = L.is_vset_def
    q: ((all(x + y == y + x for x in vb for y in vb) and all(x + y + z == x + (y + z) for x in vb for y in vb for z in vb) and all(x + scale(0, y) == x for x in vb for y in vb) and all(x - y == x + scale(-1, y) for x in vb for y in vb) and all(scale(1, x) == x for x in vb) and all(scale(c, scale(e, x)) == scale(c * e, x) for c in real for e in real for x in vb) and all(scale(c + e, x) == scale(c, x) + scale(e, x) for c in real for e in real for x in vb) and all(scale(c, x + y) == scale(c, x) + scale(c, y) for c in real for x in vb for y in vb)) and any(x in S for x in vb) and all(implies(x in S, implies(y in S, x + y in S)) for x in vb for y in vb) and all(implies(x in S, scale(c, x) in S) for c in real for x in vb)) = by(d, h)
    laws: all(x + y == y + x for x in vb for y in vb) and all(x + y + z == x + (y + z) for x in vb for y in vb for z in vb) and all(x + scale(0, y) == x for x in vb for y in vb) and all(x - y == x + scale(-1, y) for x in vb for y in vb) and all(scale(1, x) == x for x in vb) and all(scale(c, scale(e, x)) == scale(c * e, x) for c in real for e in real for x in vb) and all(scale(c + e, x) == scale(c, x) + scale(e, x) for c in real for e in real for x in vb) and all(scale(c, x + y) == scale(c, x) + scale(c, y) for c in real for x in vb for y in vb) = L.conjD1(q)
    l1: all(x + y == y + x for x in vb for y in vb) = L.conjD1(laws)
    r1 = L.conjD2(laws)
    l2: all(x + y + z == x + (y + z) for x in vb for y in vb for z in vb) = L.conjD1(r1)
    r2 = L.conjD2(r1)
    l3: all(x + scale(0, y) == x for x in vb for y in vb) = L.conjD1(r2)
    r3 = L.conjD2(r2)
    l4: all(x - y == x + scale(-1, y) for x in vb for y in vb) = L.conjD1(r3)
    r4 = L.conjD2(r3)
    l5: all(scale(1, x) == x for x in vb) = L.conjD1(r4)
    r5 = L.conjD2(r4)
    l6: all(scale(c, scale(e, x)) == scale(c * e, x) for c in real for e in real for x in vb) = L.conjD1(r5)
    r6 = L.conjD2(r5)
    l7: all(scale(c + e, x) == scale(c, x) + scale(e, x) for c in real for e in real for x in vb) = L.conjD1(r6)
    l8: all(scale(c, x + y) == scale(c, x) + scale(c, y) for c in real for x in vb for y in vb) = L.conjD2(r6)
    for x in vb:
        m: x in Set[b].univ = L.member_univ
    q2: any(x in S for x in vb) and all(implies(x in S, implies(y in S, x + y in S)) for x in vb for y in vb) and all(implies(x in S, scale(c, x) in S) for c in real for x in vb) = L.conjD2(q)
    e1: any(x in S for x in vb) = L.conjD1(q2)
    w, hw = choose(e1)
    mw: w in Set[b].univ = L.member_univ
    ne: any(x in Set[b].univ for x in vb) = by(mw, witness=w)
    ca: all(implies(x in Set[b].univ, implies(y in Set[b].univ, x + y in Set[b].univ)) for x in vb for y in vb) = auto(m)
    cs: all(implies(x in Set[b].univ, scale(c, x) in Set[b].univ) for c in real for x in vb) = auto(m)
    return L.vs_intro(l1, l2, l3, l4, l5, l6, l7, l8, ne, ca, cs)


@theorem(theory="banach_spaces")
def is_semi_nspace_op_space(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod"):
    """The bounded linear maps between normed spaces form a normed space with the operator norm."""
    sv, sw = given(is_semi_nspace(V), is_semi_nspace(W))
    show(is_semi_nspace(op_space(V, W)))
    pp = banach_op_parts(V=V, W=W)
    mm: all((h in nset(op_space(V, W))) == bounded_linear(V, W, h) for h in maps) = L.conjD1(pp)
    en: nnorm(op_space(V, W)) == op_norm(V, W) = L.conjD2(pp)
    vw: is_vset(nset(W)) = L.ns_vset(sw)
    uv: is_vset(Set[b].univ) = banach_univ_vset(vw)
    fv: is_vset(Set[Fn[a, b]].univ) = L.is_vset_fun(uv)
    wx: any(y in nset(W) for y in vb) = L.vs_nonempty(vw)
    w, hw = choose(wx)
    k = Fn[a, b](lambda x: w)
    for x in va:
        if x in nset(V):
            kx: k(x) in nset(W) = by(hw, beta)
    kk: all(implies(x in nset(V), k(x) in nset(W)) for x in va) = auto(kx)
    z0: bounded_linear(V, W, lambda x: scale(0, k(x))) = L.bounded_linear_zero(sw, kk)
    zin: (lambda x: scale(0, k(x))) in nset(op_space(V, W)) = by(mm, z0)
    ne: any(h in nset(op_space(V, W)) for h in maps) = by(zin, witness=lambda x: scale(0, k(x)))
    for h in maps:
        for g in maps:
            if h in nset(op_space(V, W)):
                if g in nset(op_space(V, W)):
                    hm: h in nset(op_space(V, W))
                    gm: g in nset(op_space(V, W))
                    bh: bounded_linear(V, W, h) = by(mm, hm)
                    bg: bounded_linear(V, W, g) = by(mm, gm)
                    bs: bounded_linear(V, W, lambda x: h(x) + g(x)) = L.bounded_linear_add(sw, bh, bg)
                    hp: h + g == (lambda x: h(x) + g(x)) = L.fun_plus_def
                    bs2: bounded_linear(V, W, h + g) = by(hp, bs)
                    sin: h + g in nset(op_space(V, W)) = by(mm, bs2)
                    ph = op_norm_bound(V=V, W=W, h=h)
                    qh: 0 <= op_norm(V, W, h) and all(implies(x in nset(V), nnorm(W, h(x)) <= op_norm(V, W, h) * nnorm(V, x)) for x in va) = by(ph, sv, sw, bh)
                    pg = op_norm_bound(V=V, W=W, h=g)
                    qg: 0 <= op_norm(V, W, g) and all(implies(x in nset(V), nnorm(W, g(x)) <= op_norm(V, W, g) * nnorm(V, x)) for x in va) = by(pg, sv, sw, bg)
                    nh: 0 <= op_norm(V, W, h) = L.conjD1(qh)
                    ng: 0 <= op_norm(V, W, g) = L.conjD1(qg)
                    ah: all(implies(x in nset(V), nnorm(W, h(x)) <= op_norm(V, W, h) * nnorm(V, x)) for x in va) = L.conjD2(qh)
                    ag: all(implies(x in nset(V), nnorm(W, g(x)) <= op_norm(V, W, g) * nnorm(V, x)) for x in va) = L.conjD2(qg)
                    for x in va:
                        if x in nset(V):
                            xm: x in nset(V)
                            i1: h(x) in nset(W) = L.bl_in(bh, xm)
                            i2: g(x) in nset(W) = L.bl_in(bg, xm)
                            tr: nnorm(W, h(x) + g(x)) <= nnorm(W, h(x)) + nnorm(W, g(x)) = L.ns_triangle(sw, i1, i2)
                            c1: nnorm(W, h(x)) <= op_norm(V, W, h) * nnorm(V, x) = by(ah, xm)
                            c2: nnorm(W, g(x)) <= op_norm(V, W, g) * nnorm(V, x) = by(ag, xm)
                            pv: (h + g)(x) == h(x) + g(x) = by(hp)
                            pn: nnorm(W, (h + g)(x)) == nnorm(W, h(x) + g(x)) = by(pv)
                            d: (op_norm(V, W, h) + op_norm(V, W, g)) * nnorm(V, x) == op_norm(V, W, h) * nnorm(V, x) + op_norm(V, W, g) * nnorm(V, x) = ring
                            le: nnorm(W, (h + g)(x)) <= (op_norm(V, W, h) + op_norm(V, W, g)) * nnorm(V, x) = by(linarith, pn, tr, c1, c2, d)
                    bd: all(implies(x in nset(V), nnorm(W, (h + g)(x)) <= (op_norm(V, W, h) + op_norm(V, W, g)) * nnorm(V, x)) for x in va) = auto(le)
                    s0: 0 <= op_norm(V, W, h) + op_norm(V, W, g) = by(linarith, nh, ng)
                    tri0: op_norm(V, W, h + g) <= op_norm(V, W, h) + op_norm(V, W, g) = op_norm_least(V=V, W=W, h=h + g, b=op_norm(V, W, h) + op_norm(V, W, g))
                    tri: nnorm(op_space(V, W), h + g) <= nnorm(op_space(V, W), h) + nnorm(op_space(V, W), g) = by(en, tri0)
    ca: all(implies(h in nset(op_space(V, W)), implies(g in nset(op_space(V, W)), h + g in nset(op_space(V, W)))) for h in maps for g in maps) = auto(sin)
    ct: all(implies(h in nset(op_space(V, W)), implies(g in nset(op_space(V, W)), nnorm(op_space(V, W), h + g) <= nnorm(op_space(V, W), h) + nnorm(op_space(V, W), g))) for h in maps for g in maps) = auto(tri)
    for s in real:
        for h in maps:
            if h in nset(op_space(V, W)):
                hm: h in nset(op_space(V, W))
                bh: bounded_linear(V, W, h) = by(mm, hm)
                bs: bounded_linear(V, W, lambda x: scale(s, h(x))) = L.bounded_linear_scale(sw, bh)
                hp: scale(s, h) == (lambda x: scale(s, h(x))) = L.fun_scale_def
                bs2: bounded_linear(V, W, scale(s, h)) = by(hp, bs)
                sin: scale(s, h) in nset(op_space(V, W)) = by(mm, bs2)
                ph = op_norm_bound(V=V, W=W, h=h)
                qh: 0 <= op_norm(V, W, h) and all(implies(x in nset(V), nnorm(W, h(x)) <= op_norm(V, W, h) * nnorm(V, x)) for x in va) = by(ph, sv, sw, bh)
                nh: 0 <= op_norm(V, W, h) = L.conjD1(qh)
                ah: all(implies(x in nset(V), nnorm(W, h(x)) <= op_norm(V, W, h) * nnorm(V, x)) for x in va) = L.conjD2(qh)
                sa: 0 <= abs(s) = L.real_abs_pos
                p0: 0 <= abs(s) * op_norm(V, W, h) = L.real_le_mul(sa, nh)
                for x in va:
                    if x in nset(V):
                        xm: x in nset(V)
                        i1: h(x) in nset(W) = L.bl_in(bh, xm)
                        sc: nnorm(W, scale(s, h(x))) == abs(s) * nnorm(W, h(x)) = L.ns_scale_norm(sw, i1)
                        c1: nnorm(W, h(x)) <= op_norm(V, W, h) * nnorm(V, x) = by(ah, xm)
                        pv: scale(s, h)(x) == scale(s, h(x)) = by(hp)
                        pn: nnorm(W, scale(s, h)(x)) == nnorm(W, scale(s, h(x))) = by(pv)
                        m1: abs(s) * nnorm(W, h(x)) <= abs(s) * (op_norm(V, W, h) * nnorm(V, x)) = L.real_le_lmul(sa, c1)
                        d: abs(s) * (op_norm(V, W, h) * nnorm(V, x)) == (abs(s) * op_norm(V, W, h)) * nnorm(V, x) = ring
                        le: nnorm(W, scale(s, h)(x)) <= (abs(s) * op_norm(V, W, h)) * nnorm(V, x) = by(linarith, pn, sc, m1, d)
                bd: all(implies(x in nset(V), nnorm(W, scale(s, h)(x)) <= (abs(s) * op_norm(V, W, h)) * nnorm(V, x)) for x in va) = auto(le)
                up: op_norm(V, W, scale(s, h)) <= abs(s) * op_norm(V, W, h) = op_norm_least(V=V, W=W, h=scale(s, h), b=abs(s) * op_norm(V, W, h))
                pk = op_norm_bound(V=V, W=W, h=scale(s, h))
                qk: 0 <= op_norm(V, W, scale(s, h)) and all(implies(x in nset(V), nnorm(W, scale(s, h)(x)) <= op_norm(V, W, scale(s, h)) * nnorm(V, x)) for x in va) = by(pk, sv, sw, bs2)
                g0: 0 <= op_norm(V, W, scale(s, h)) = L.conjD1(qk)
                gb: all(implies(x in nset(V), nnorm(W, scale(s, h)(x)) <= op_norm(V, W, scale(s, h)) * nnorm(V, x)) for x in va) = L.conjD2(qk)
                if s == 0:
                    s0: s == 0
                    az0: abs(s) == abs(real(0)) = by(s0)
                    z00: abs(real(0)) == 0 = L.real_abs_0
                    az: abs(s) == 0 = by(linarith, az0, z00)
                    mz0: abs(s) * op_norm(V, W, h) == 0 * op_norm(V, W, h) = by(az)
                    mz1: 0 * op_norm(V, W, h) == 0 = ring
                    eqa: op_norm(V, W, scale(s, h)) == abs(s) * op_norm(V, W, h) = by(linarith, up, g0, mz0, mz1)
                if ~(s == 0):
                    sn: ~(s == 0)
                    ap: 0 < abs(s) = L.real_abs_nz(sn)
                    qz: 0 * abs(s) == 0 = ring
                    qz2: 0 * abs(s) <= op_norm(V, W, scale(s, h)) = by(linarith, qz, g0)
                    qe: (0 <= op_norm(V, W, scale(s, h)) / abs(s)) == (0 * abs(s) <= op_norm(V, W, scale(s, h))) = L.real_le_rdiv_eq(ap)
                    q0: 0 <= op_norm(V, W, scale(s, h)) / abs(s) = by(qe, qz2)
                    for x in va:
                        if x in nset(V):
                            xm: x in nset(V)
                            i1: h(x) in nset(W) = L.bl_in(bh, xm)
                            h2: nnorm(W, scale(s, h)(x)) <= op_norm(V, W, scale(s, h)) * nnorm(V, x) = by(gb, xm)
                            pv: scale(s, h)(x) == scale(s, h(x)) = by(hp)
                            pn: nnorm(W, scale(s, h)(x)) == nnorm(W, scale(s, h(x))) = by(pv)
                            sc: nnorm(W, scale(s, h(x))) == abs(s) * nnorm(W, h(x)) = L.ns_scale_norm(sw, i1)
                            an: ~(abs(s) == 0) = by(linarith, ap)
                            dv: abs(s) * (op_norm(V, W, scale(s, h)) / abs(s)) == op_norm(V, W, scale(s, h)) = L.real_div_lmul(an)
                            cm: nnorm(W, h(x)) * abs(s) == abs(s) * nnorm(W, h(x)) = ring
                            cm2: (op_norm(V, W, scale(s, h)) / abs(s) * nnorm(V, x)) * abs(s) == (abs(s) * (op_norm(V, W, scale(s, h)) / abs(s))) * nnorm(V, x) = ring
                            cm3: (abs(s) * (op_norm(V, W, scale(s, h)) / abs(s))) * nnorm(V, x) == op_norm(V, W, scale(s, h)) * nnorm(V, x) = by(dv)
                            k: nnorm(W, h(x)) * abs(s) <= (op_norm(V, W, scale(s, h)) / abs(s) * nnorm(V, x)) * abs(s) = by(linarith, h2, pn, sc, cm, cm2, cm3)
                            le2: nnorm(W, h(x)) <= op_norm(V, W, scale(s, h)) / abs(s) * nnorm(V, x) = L.real_le_rcancel_imp(ap, k)
                    bd2: all(implies(x in nset(V), nnorm(W, h(x)) <= op_norm(V, W, scale(s, h)) / abs(s) * nnorm(V, x)) for x in va) = auto(le2)
                    fu: op_norm(V, W, h) <= op_norm(V, W, scale(s, h)) / abs(s) = op_norm_least(V=V, W=W, h=h, b=op_norm(V, W, scale(s, h)) / abs(s))
                    qe2: (op_norm(V, W, h) <= op_norm(V, W, scale(s, h)) / abs(s)) == (op_norm(V, W, h) * abs(s) <= op_norm(V, W, scale(s, h))) = L.real_le_rdiv_eq(ap)
                    m2: op_norm(V, W, h) * abs(s) <= op_norm(V, W, scale(s, h)) = by(qe2, fu)
                    cm4: op_norm(V, W, h) * abs(s) == abs(s) * op_norm(V, W, h) = ring
                    eqb: op_norm(V, W, scale(s, h)) == abs(s) * op_norm(V, W, h) = by(linarith, up, m2, cm4)
                eqq: op_norm(V, W, scale(s, h)) == abs(s) * op_norm(V, W, h) = by(taut, eqa, eqb)
                eqn: nnorm(op_space(V, W), scale(s, h)) == abs(s) * nnorm(op_space(V, W), h) = by(en, eqq)
    cc: all(implies(h in nset(op_space(V, W)), scale(s, h) in nset(op_space(V, W))) for s in real for h in maps) = auto(sin)
    cn: all(implies(h in nset(op_space(V, W)), nnorm(op_space(V, W), scale(s, h)) == abs(s) * nnorm(op_space(V, W), h)) for s in real for h in maps) = auto(eqn)
    for h in maps:
        if h in nset(op_space(V, W)):
            hm: h in nset(op_space(V, W))
            bh: bounded_linear(V, W, h) = by(mm, hm)
            ph = op_norm_bound(V=V, W=W, h=h)
            qh: 0 <= op_norm(V, W, h) and all(implies(x in nset(V), nnorm(W, h(x)) <= op_norm(V, W, h) * nnorm(V, x)) for x in va) = by(ph, sv, sw, bh)
            nh0: 0 <= op_norm(V, W, h) = L.conjD1(qh)
            nh: 0 <= nnorm(op_space(V, W), h) = by(en, nh0)
    cz: all(implies(h in nset(op_space(V, W)), 0 <= nnorm(op_space(V, W), h)) for h in maps) = auto(nh)
    vs: is_vset(nset(op_space(V, W))) = L.vs_subset(fv, ne, ca, cc)
    nm: is_seminorm(nset(op_space(V, W)), nnorm(op_space(V, W))) = L.nm_intro(cz, ct, cn)
    return L.ns_intro(vs, nm)


@theorem(theory="banach_spaces")
def op_norm_compose(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", U: "('c set, 'c ⇒ real) prod", h: "'a ⇒ 'b", k: "'b ⇒ 'c"):
    """The norm of a composition is at most the product of the norms."""
    sv, sw, su, bh, bk = given(is_semi_nspace(V), is_semi_nspace(W), is_semi_nspace(U), bounded_linear(V, W, h), bounded_linear(W, U, k))
    show(op_norm(V, U, lambda x: k(h(x))) <= op_norm(W, U, k) * op_norm(V, W, h))
    ph = op_norm_bound(V=V, W=W, h=h)
    qh: 0 <= op_norm(V, W, h) and all(implies(x in nset(V), nnorm(W, h(x)) <= op_norm(V, W, h) * nnorm(V, x)) for x in va) = by(ph, sv, sw, bh)
    pk = op_norm_bound(V=W, W=U, h=k)
    qk: 0 <= op_norm(W, U, k) and all(implies(y in nset(W), nnorm(U, k(y)) <= op_norm(W, U, k) * nnorm(W, y)) for y in vb) = by(pk, sw, su, bk)
    nh: 0 <= op_norm(V, W, h) = L.conjD1(qh)
    nk: 0 <= op_norm(W, U, k) = L.conjD1(qk)
    ah: all(implies(x in nset(V), nnorm(W, h(x)) <= op_norm(V, W, h) * nnorm(V, x)) for x in va) = L.conjD2(qh)
    ak: all(implies(y in nset(W), nnorm(U, k(y)) <= op_norm(W, U, k) * nnorm(W, y)) for y in vb) = L.conjD2(qk)
    for x in va:
        if x in nset(V):
            xm: x in nset(V)
            i1: h(x) in nset(W) = L.bl_in(bh, xm)
            c1: nnorm(W, h(x)) <= op_norm(V, W, h) * nnorm(V, x) = by(ah, xm)
            c2: nnorm(U, k(h(x))) <= op_norm(W, U, k) * nnorm(W, h(x)) = by(ak, i1)
            m1: op_norm(W, U, k) * nnorm(W, h(x)) <= op_norm(W, U, k) * (op_norm(V, W, h) * nnorm(V, x)) = L.real_le_lmul(nk, c1)
            d: op_norm(W, U, k) * (op_norm(V, W, h) * nnorm(V, x)) == (op_norm(W, U, k) * op_norm(V, W, h)) * nnorm(V, x) = ring
            le: nnorm(U, k(h(x))) <= (op_norm(W, U, k) * op_norm(V, W, h)) * nnorm(V, x) = by(linarith, c2, m1, d)
    bd: all(implies(x in nset(V), nnorm(U, k(h(x))) <= (op_norm(W, U, k) * op_norm(V, W, h)) * nnorm(V, x)) for x in va) = auto(le)
    p0: 0 <= op_norm(W, U, k) * op_norm(V, W, h) = L.real_le_mul(nk, nh)
    return op_norm_least(V=V, W=U, h=lambda x: k(h(x)), b=op_norm(W, U, k) * op_norm(V, W, h))


@theorem(theory="banach_spaces")
def banach_op_sub(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", h: "'a ⇒ 'b", g: "'a ⇒ 'b"):
    """Differences in the operator space are bounded pointwise."""
    sv, sw, hm, gm = given(is_semi_nspace(V), is_semi_nspace(W), h in nset(op_space(V, W)), g in nset(op_space(V, W)))
    show(bounded_linear(V, W, h - g) and all(implies(x in nset(V), nnorm(W, h(x) - g(x)) <= nnorm(op_space(V, W), h - g) * nnorm(V, x)) for x in va))
    so: is_semi_nspace(op_space(V, W)) = is_semi_nspace_op_space(V=V, W=W)
    dm: h - g in nset(op_space(V, W)) = L.ns_sub(so, hm, gm)
    pp = banach_op_parts(V=V, W=W)
    mm: all((k in nset(op_space(V, W))) == bounded_linear(V, W, k) for k in maps) = L.conjD1(pp)
    en: nnorm(op_space(V, W)) == op_norm(V, W) = L.conjD2(pp)
    bd: bounded_linear(V, W, h - g) = by(mm, dm)
    pn = op_norm_bound(V=V, W=W, h=h - g)
    q: 0 <= op_norm(V, W, h - g) and all(implies(x in nset(V), nnorm(W, (h - g)(x)) <= op_norm(V, W, h - g) * nnorm(V, x)) for x in va) = by(pn, sv, sw, bd)
    a: all(implies(x in nset(V), nnorm(W, (h - g)(x)) <= op_norm(V, W, h - g) * nnorm(V, x)) for x in va) = L.conjD2(q)
    hp: h - g == (lambda x: h(x) - g(x)) = L.fun_minus_def
    for x in va:
        if x in nset(V):
            xm: x in nset(V)
            c: nnorm(W, (h - g)(x)) <= op_norm(V, W, h - g) * nnorm(V, x) = by(a, xm)
            pv: (h - g)(x) == h(x) - g(x) = by(hp)
            p1: nnorm(W, (h - g)(x)) == nnorm(W, h(x) - g(x)) = by(pv)
            e1: nnorm(op_space(V, W), h - g) == op_norm(V, W, h - g) = by(en)
            e2: nnorm(op_space(V, W), h - g) * nnorm(V, x) == op_norm(V, W, h - g) * nnorm(V, x) = by(e1)
            le: nnorm(W, h(x) - g(x)) <= nnorm(op_space(V, W), h - g) * nnorm(V, x) = by(linarith, c, p1, e2)
    al: all(implies(x in nset(V), nnorm(W, h(x) - g(x)) <= nnorm(op_space(V, W), h - g) * nnorm(V, x)) for x in va) = auto(le)
    return L.conjI(bd, al)


@theorem(theory="banach_spaces")
def banach_op_complete(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", u: "nat ⇒ 'a ⇒ 'b"):
    """A Cauchy sequence of bounded linear maps into a definite Banach space converges."""
    sv, bw, dw, cu = given(is_semi_nspace(V), is_semi_banach(W), is_definite(W), ncauchy(op_space(V, W), u))
    show(any(H in nset(op_space(V, W)) and nlimit(op_space(V, W), u, H, sequentially) for H in maps))
    pw: is_semi_nspace(W) and all(implies(ncauchy(W, w0), any(l in nset(W) and nlimit(W, w0, l, sequentially) for l in vb)) for w0 in Fn[nat, b]) = by(L.is_semi_banach_def, bw)
    sw: is_semi_nspace(W) = L.conjD1(pw)
    cw: all(implies(ncauchy(W, w0), any(l in nset(W) and nlimit(W, w0, l, sequentially) for l in vb)) for w0 in Fn[nat, b]) = L.conjD2(pw)
    so: is_semi_nspace(op_space(V, W)) = is_semi_nspace_op_space(V=V, W=W)
    pp = banach_op_parts(V=V, W=W)
    mm: all((k in nset(op_space(V, W))) == bounded_linear(V, W, k) for k in maps) = L.conjD1(pp)
    pq = banach_ncauchy_parts(cu)
    um: all(u(n) in nset(op_space(V, W)) for n in nat) = L.conjD1(pq)
    cc: all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(op_space(V, W), u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = L.conjD2(pq)
    for i in nat:
        for j in nat:
            mi: u(i) in nset(op_space(V, W)) = um
            mj: u(j) in nset(op_space(V, W)) = um
            sb = banach_op_sub(V=V, W=W, h=u(i), g=u(j))
            sq: bounded_linear(V, W, u(i) - u(j)) and all(implies(x in nset(V), nnorm(W, u(i)(x) - u(j)(x)) <= nnorm(op_space(V, W), u(i) - u(j)) * nnorm(V, x)) for x in va) = by(sb, sv, sw, mi, mj)
            dd: all(implies(x in nset(V), nnorm(W, u(i)(x) - u(j)(x)) <= nnorm(op_space(V, W), u(i) - u(j)) * nnorm(V, x)) for x in va) = L.conjD2(sq)
    dif: all(all(all(implies(x in nset(V), nnorm(W, u(i)(x) - u(j)(x)) <= nnorm(op_space(V, W), u(i) - u(j)) * nnorm(V, x)) for x in va) for j in nat) for i in nat) = auto(dd)
    for n in nat:
        mn: u(n) in nset(op_space(V, W)) = um
        bn: bounded_linear(V, W, u(n)) = by(mm, mn)
    bl: all(bounded_linear(V, W, u(n)) for n in nat) = auto(bn)
    for x in va:
        if x in nset(V):
            xm: x in nset(V)
            n0: 0 <= nnorm(V, x) = L.ns_nonneg(sv, xm)
            d0: 0 < nnorm(V, x) + 1 = by(linarith, n0)
            for n in nat:
                b1: bounded_linear(V, W, u(n)) = bl
                m: u(n)(x) in nset(W) = L.bl_in(b1, xm)
            wm: all(u(n)(x) in nset(W) for n in nat) = auto(m)
            for e in real:
                if 0 < e:
                    e0: 0 < e
                    ed: 0 < e / (nnorm(V, x) + 1) = L.real_lt_div(e0, d0)
                    ex: any(all(all(implies(N <= i, implies(N <= j, nnorm(op_space(V, W), u(i) - u(j)) < e / (nnorm(V, x) + 1))) for j in nat) for i in nat) for N in nat) = by(cc, ed)
                    N, hN = choose(ex)
                    for i in nat:
                        for j in nat:
                            if N <= i:
                                iN: N <= i
                                if N <= j:
                                    jN: N <= j
                                    s: nnorm(op_space(V, W), u(i) - u(j)) < e / (nnorm(V, x) + 1) = by(hN, iN, jN)
                                    c: nnorm(W, u(i)(x) - u(j)(x)) <= nnorm(op_space(V, W), u(i) - u(j)) * nnorm(V, x) = by(dif, xm)
                                    mi: u(i) in nset(op_space(V, W)) = um
                                    mj: u(j) in nset(op_space(V, W)) = um
                                    dm: u(i) - u(j) in nset(op_space(V, W)) = L.ns_sub(so, mi, mj)
                                    z0: 0 <= nnorm(op_space(V, W), u(i) - u(j)) = L.ns_nonneg(so, dm)
                                    le: nnorm(op_space(V, W), u(i) - u(j)) <= e / (nnorm(V, x) + 1) = by(linarith, s)
                                    m1: nnorm(V, x) * nnorm(op_space(V, W), u(i) - u(j)) <= nnorm(V, x) * (e / (nnorm(V, x) + 1)) = L.real_le_lmul(n0, le)
                                    nz: ~(nnorm(V, x) + 1 == 0) = by(linarith, d0)
                                    dv: (nnorm(V, x) + 1) * (e / (nnorm(V, x) + 1)) == e = L.real_div_lmul(nz)
                                    sp: (nnorm(V, x) + 1) * (e / (nnorm(V, x) + 1)) == nnorm(V, x) * (e / (nnorm(V, x) + 1)) + e / (nnorm(V, x) + 1) = ring
                                    cm: nnorm(op_space(V, W), u(i) - u(j)) * nnorm(V, x) == nnorm(V, x) * nnorm(op_space(V, W), u(i) - u(j)) = ring
                                    fin: nnorm(W, u(i)(x) - u(j)(x)) < e = by(linarith, c, cm, m1, dv, sp, ed)
                    w: any(all(all(implies(N <= i, implies(N <= j, nnorm(W, u(i)(x) - u(j)(x)) < e)) for j in nat) for i in nat) for N in nat) = by(witness=N)
            rc: all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(W, u(i)(x) - u(j)(x)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = auto(w)
            both: all(u(n)(x) in nset(W) for n in nat) and all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(W, u(i)(x) - u(j)(x)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = L.conjI(wm, rc)
            cux: ncauchy(W, lambda n: u(n)(x)) = by(L.ncauchy_def, both)
            lim: any(l in nset(W) and nlimit(W, lambda n: u(n)(x), l, sequentially) for l in vb) = by(cw, cux)
            l, hl = choose(lim)
            w1: any(implies(x in nset(V), m0 in nset(W) and nlimit(W, lambda n: u(n)(x), m0, sequentially)) for m0 in vb) = by(auto(hl), witness=l)
        if ~(x in nset(V)):
            nx: ~(x in nset(V))
            im0: implies(x in nset(V), u(0)(x) in nset(W) and nlimit(W, lambda n: u(n)(x), u(0)(x), sequentially)) = auto(nx)
            w2: any(implies(x in nset(V), m0 in nset(W) and nlimit(W, lambda n: u(n)(x), m0, sequentially)) for m0 in vb) = by(im0, witness=u(0)(x))
        w3: any(implies(x in nset(V), m0 in nset(W) and nlimit(W, lambda n: u(n)(x), m0, sequentially)) for m0 in vb) = by(taut, w1, w2)
    ex1: all(any(implies(x in nset(V), m0 in nset(W) and nlimit(W, lambda n: u(n)(x), m0, sequentially)) for m0 in vb) for x in va) = auto(w3)
    sk: any(all(implies(x in nset(V), H(x) in nset(W) and nlimit(W, lambda n: u(n)(x), H(x), sequentially)) for x in va) for H in maps) = by(L.skolem_thm, ex1)
    H, hH = choose(sk)
    for x in va:
        if x in nset(V):
            xm: x in nset(V)
            q: H(x) in nset(W) and nlimit(W, lambda n: u(n)(x), H(x), sequentially) = by(hH, xm)
            hin: H(x) in nset(W) = L.conjD1(q)
            hlim: nlimit(W, lambda n: u(n)(x), H(x), sequentially) = L.conjD2(q)
    hm: all(implies(x in nset(V), H(x) in nset(W)) for x in va) = auto(hin)
    hl_: all(implies(x in nset(V), nlimit(W, lambda n: u(n)(x), H(x), sequentially)) for x in va) = auto(hlim)
    nt: ~trivial_limit(sequentially) = L.trivial_limit_sequentially
    for x in va:
        for y in va:
            if x in nset(V):
                if y in nset(V):
                    xm: x in nset(V)
                    ym: y in nset(V)
                    am: x + y in nset(V) = L.ns_add(sv, xm, ym)
                    for n in nat:
                        b1: bounded_linear(V, W, u(n)) = bl
                        mx: u(n)(x) in nset(W) = L.bl_in(b1, xm)
                        my: u(n)(y) in nset(W) = L.bl_in(b1, ym)
                        ms: u(n)(x) + u(n)(y) in nset(W) = L.ns_add(sw, mx, my)
                        ad: u(n)(x + y) == u(n)(x) + u(n)(y) = L.bl_map_add(b1, xm, ym)
                    fx: all(u(n)(x) in nset(W) for n in nat) = auto(mx)
                    fy: all(u(n)(y) in nset(W) for n in nat) = auto(my)
                    fs_: all(u(n)(x) + u(n)(y) in nset(W) for n in nat) = auto(ms)
                    hx: H(x) in nset(W) = by(hm, xm)
                    hy: H(y) in nset(W) = by(hm, ym)
                    ha: H(x + y) in nset(W) = by(hm, am)
                    lx: nlimit(W, lambda n: u(n)(x), H(x), sequentially) = by(hl_, xm)
                    ly: nlimit(W, lambda n: u(n)(y), H(y), sequentially) = by(hl_, ym)
                    la: nlimit(W, lambda n: u(n)(x + y), H(x + y), sequentially) = by(hl_, am)
                    s1: nlimit(W, lambda n: u(n)(x) + u(n)(y), H(x) + H(y), sequentially) = banach_nlimit_add(sw, fx, fy, hx, hy, lx, ly)
                    ef: (lambda n: u(n)(x + y)) == (lambda n: u(n)(x) + u(n)(y)) = L.extension(ad)
                    s2: nlimit(W, lambda n: u(n)(x) + u(n)(y), H(x + y), sequentially) = by(ef, la)
                    hs: H(x) + H(y) in nset(W) = L.ns_add(sw, hx, hy)
                    res: H(x + y) == H(x) + H(y) = banach_nlimit_unique_definite(sw, dw, nt, fs_, ha, hs, s2, s1)
    add: all(implies(x in nset(V), implies(y in nset(V), H(x + y) == H(x) + H(y))) for x in va for y in va) = auto(res)
    for c in real:
        for x in va:
            if x in nset(V):
                xm: x in nset(V)
                am: scale(c, x) in nset(V) = L.ns_scale(sv, xm)
                for n in nat:
                    b1: bounded_linear(V, W, u(n)) = bl
                    mx: u(n)(x) in nset(W) = L.bl_in(b1, xm)
                    ms: scale(c, u(n)(x)) in nset(W) = L.ns_scale(sw, mx)
                    ad: u(n)(scale(c, x)) == scale(c, u(n)(x)) = L.bl_map_scale(b1, xm)
                fx: all(u(n)(x) in nset(W) for n in nat) = auto(mx)
                fs_: all(scale(c, u(n)(x)) in nset(W) for n in nat) = auto(ms)
                hx: H(x) in nset(W) = by(hm, xm)
                ha: H(scale(c, x)) in nset(W) = by(hm, am)
                lx: nlimit(W, lambda n: u(n)(x), H(x), sequentially) = by(hl_, xm)
                la: nlimit(W, lambda n: u(n)(scale(c, x)), H(scale(c, x)), sequentially) = by(hl_, am)
                s1: nlimit(W, lambda n: scale(c, u(n)(x)), scale(c, H(x)), sequentially) = banach_nlimit_scale(sw, fx, hx, lx)
                ef: (lambda n: u(n)(scale(c, x))) == (lambda n: scale(c, u(n)(x))) = L.extension(ad)
                s2: nlimit(W, lambda n: scale(c, u(n)(x)), H(scale(c, x)), sequentially) = by(ef, la)
                hs: scale(c, H(x)) in nset(W) = L.ns_scale(sw, hx)
                res: H(scale(c, x)) == scale(c, H(x)) = banach_nlimit_unique_definite(sw, dw, nt, fs_, ha, hs, s2, s1)
    sca: all(implies(x in nset(V), H(scale(c, x)) == scale(c, H(x))) for c in real for x in va) = auto(res)
    ub = banach_ncauchy_bounded(so, cu)
    B, hB = choose(ub)
    for n in nat:
        mn: u(n) in nset(op_space(V, W)) = um
        z0: 0 <= nnorm(op_space(V, W), u(n)) = L.ns_nonneg(so, mn)
        le: nnorm(op_space(V, W), u(n)) <= B = hB
    m0: u(0) in nset(op_space(V, W)) = um
    z00: 0 <= nnorm(op_space(V, W), u(0)) = L.ns_nonneg(so, m0)
    le0: nnorm(op_space(V, W), u(0)) <= B = hB
    B0: 0 <= B = by(linarith, z00, le0)
    en: nnorm(op_space(V, W)) == op_norm(V, W) = L.conjD2(pp)
    for x in va:
        if x in nset(V):
            xm: x in nset(V)
            n0: 0 <= nnorm(V, x) = L.ns_nonneg(sv, xm)
            hx: H(x) in nset(W) = by(hm, xm)
            lx: nlimit(W, lambda n: u(n)(x), H(x), sequentially) = by(hl_, xm)
            for n in nat:
                b1: bounded_linear(V, W, u(n)) = bl
                m: u(n)(x) in nset(W) = L.bl_in(b1, xm)
                ob = op_norm_bound(V=V, W=W, h=u(n))
                oq: 0 <= op_norm(V, W, u(n)) and all(implies(y in nset(V), nnorm(W, u(n)(y)) <= op_norm(V, W, u(n)) * nnorm(V, y)) for y in va) = by(ob, sv, sw, b1)
                oa: all(implies(y in nset(V), nnorm(W, u(n)(y)) <= op_norm(V, W, u(n)) * nnorm(V, y)) for y in va) = L.conjD2(oq)
                c1: nnorm(W, u(n)(x)) <= op_norm(V, W, u(n)) * nnorm(V, x) = by(oa, xm)
                le: nnorm(op_space(V, W), u(n)) <= B = hB
                le1: op_norm(V, W, u(n)) <= B = by(en, le)
                m1: nnorm(V, x) * op_norm(V, W, u(n)) <= nnorm(V, x) * B = L.real_le_lmul(n0, le1)
                cm: op_norm(V, W, u(n)) * nnorm(V, x) == nnorm(V, x) * op_norm(V, W, u(n)) = ring
                cm2: B * nnorm(V, x) == nnorm(V, x) * B = ring
                c2: nnorm(W, u(n)(x)) <= B * nnorm(V, x) = by(linarith, c1, cm, m1, cm2)
            wm: all(u(n)(x) in nset(W) for n in nat) = auto(m)
            al: all(implies(0 <= n, nnorm(W, u(n)(x)) <= B * nnorm(V, x)) for n in nat) = auto(c2)
            evx: any(all(implies(M <= n, nnorm(W, u(n)(x)) <= B * nnorm(V, x)) for n in nat) for M in nat) = by(al, witness=0)
            ev: eventually(lambda n: nnorm(W, u(n)(x)) <= B * nnorm(V, x), sequentially) = by(L.eventually_sequentially, evx)
            t: tendsto_real(lambda n: nnorm(W, u(n)(x)), nnorm(W, H(x)), sequentially) = banach_nlimit_norm(sw, wm, hx, lx)
            r: nnorm(W, H(x)) <= B * nnorm(V, x) = L.reallim_ubound(t, nt, ev)
    hb: all(implies(x in nset(V), nnorm(W, H(x)) <= B * nnorm(V, x)) for x in va) = auto(r)
    bH: bounded_linear(V, W, H) = L.bl_intro(hm, add, sca, B0, hb)
    Hin: H in nset(op_space(V, W)) = by(mm, bH)
    for e in real:
        if 0 < e:
            e0: 0 < e
            e2: 0 < e / 2 = by(linarith, e0)
            ex2: any(all(all(implies(N <= i, implies(N <= j, nnorm(op_space(V, W), u(i) - u(j)) < e / 2)) for j in nat) for i in nat) for N in nat) = by(cc, e2)
            N, hN = choose(ex2)
            for i in nat:
                if N <= i:
                    iN: N <= i
                    mi: u(i) in nset(op_space(V, W)) = um
                    sb = banach_op_sub(V=V, W=W, h=u(i), g=H)
                    sq: bounded_linear(V, W, u(i) - H) and all(implies(x in nset(V), nnorm(W, u(i)(x) - H(x)) <= nnorm(op_space(V, W), u(i) - H) * nnorm(V, x)) for x in va) = by(sb, sv, sw, mi, Hin)
                    bd: bounded_linear(V, W, u(i) - H) = L.conjD1(sq)
                    hp: u(i) - H == (lambda x: u(i)(x) - H(x)) = L.fun_minus_def
                    for x in va:
                        if x in nset(V):
                            xm: x in nset(V)
                            n0: 0 <= nnorm(V, x) = L.ns_nonneg(sv, xm)
                            hx: H(x) in nset(W) = by(hm, xm)
                            lx: nlimit(W, lambda n: u(n)(x), H(x), sequentially) = by(hl_, xm)
                            b1: bounded_linear(V, W, u(i)) = bl
                            ix: u(i)(x) in nset(W) = L.bl_in(b1, xm)
                            for n in nat:
                                bn1: bounded_linear(V, W, u(n)) = bl
                                m: u(n)(x) in nset(W) = L.bl_in(bn1, xm)
                                md: u(i)(x) - u(n)(x) in nset(W) = L.ns_sub(sw, ix, m)
                            wm: all(u(n)(x) in nset(W) for n in nat) = auto(m)
                            wd: all(u(i)(x) - u(n)(x) in nset(W) for n in nat) = auto(md)
                            cm_: all(u(i)(x) in nset(W) for n in nat) = auto(ix)
                            cl: nlimit(W, lambda n: u(i)(x), u(i)(x), sequentially) = banach_nlimit_const(V=W, l=u(i)(x), net=sequentially)
                            sl: nlimit(W, lambda n: u(i)(x) - u(n)(x), u(i)(x) - H(x), sequentially) = banach_nlimit_sub(sw, cm_, wm, ix, hx, cl, lx)
                            dh: u(i)(x) - H(x) in nset(W) = L.ns_sub(sw, ix, hx)
                            t: tendsto_real(lambda n: nnorm(W, u(i)(x) - u(n)(x)), nnorm(W, u(i)(x) - H(x)), sequentially) = banach_nlimit_norm(sw, wd, dh, sl)
                            for n in nat:
                                if N <= n:
                                    nN: N <= n
                                    s: nnorm(op_space(V, W), u(i) - u(n)) < e / 2 = by(hN, iN, nN)
                                    c: nnorm(W, u(i)(x) - u(n)(x)) <= nnorm(op_space(V, W), u(i) - u(n)) * nnorm(V, x) = by(dif, xm)
                                    le: nnorm(op_space(V, W), u(i) - u(n)) <= e / 2 = by(linarith, s)
                                    m1: nnorm(V, x) * nnorm(op_space(V, W), u(i) - u(n)) <= nnorm(V, x) * (e / 2) = L.real_le_lmul(n0, le)
                                    cm: nnorm(op_space(V, W), u(i) - u(n)) * nnorm(V, x) == nnorm(V, x) * nnorm(op_space(V, W), u(i) - u(n)) = ring
                                    cm2: e / 2 * nnorm(V, x) == nnorm(V, x) * (e / 2) = ring
                                    k: nnorm(W, u(i)(x) - u(n)(x)) <= e / 2 * nnorm(V, x) = by(linarith, c, cm, m1, cm2)
                            al: all(implies(N <= n, nnorm(W, u(i)(x) - u(n)(x)) <= e / 2 * nnorm(V, x)) for n in nat) = auto(k)
                            evx: any(all(implies(M <= n, nnorm(W, u(i)(x) - u(n)(x)) <= e / 2 * nnorm(V, x)) for n in nat) for M in nat) = by(al, witness=N)
                            ev: eventually(lambda n: nnorm(W, u(i)(x) - u(n)(x)) <= e / 2 * nnorm(V, x), sequentially) = by(L.eventually_sequentially, evx)
                            r: nnorm(W, u(i)(x) - H(x)) <= e / 2 * nnorm(V, x) = L.reallim_ubound(t, nt, ev)
                            pv: (u(i) - H)(x) == u(i)(x) - H(x) = by(hp)
                            pn: nnorm(W, (u(i) - H)(x)) == nnorm(W, u(i)(x) - H(x)) = by(pv)
                            r2: nnorm(W, (u(i) - H)(x)) <= e / 2 * nnorm(V, x) = by(linarith, r, pn)
                    bd2: all(implies(x in nset(V), nnorm(W, (u(i) - H)(x)) <= e / 2 * nnorm(V, x)) for x in va) = auto(r2)
                    h0: 0 <= e / 2 = by(linarith, e0)
                    up: op_norm(V, W, u(i) - H) <= e / 2 = op_norm_least(V=V, W=W, h=u(i) - H, b=e / 2)
                    up2: nnorm(op_space(V, W), u(i) - H) <= e / 2 = by(en, up)
                    lt: nnorm(op_space(V, W), u(i) - H) < e = by(linarith, up2, e0)
            al2: all(implies(N <= i, nnorm(op_space(V, W), u(i) - H) < e) for i in nat) = auto(lt)
            exn: any(all(implies(K <= i, nnorm(op_space(V, W), u(i) - H) < e) for i in nat) for K in nat) = by(al2, witness=N)
    lm: all(implies(0 < e, any(all(implies(K <= n, nnorm(op_space(V, W), u(n) - H) < e) for n in nat) for K in nat)) for e in real) = auto(exn)
    d = banach_nlimit_sequentially(so, um, Hin)
    nl: nlimit(op_space(V, W), u, H, sequentially) = by(d, lm)
    j: H in nset(op_space(V, W)) and nlimit(op_space(V, W), u, H, sequentially) = L.conjI(Hin, nl)
    return by(j, witness=H)


@theorem(theory="banach_spaces")
def is_semi_banach_op_space(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod"):
    """The bounded linear maps into a Banach space are complete in the operator norm. That is a seminorm: it does not see the values off the space."""
    sv, nw = given(is_semi_nspace(V), is_banach(W))
    show(is_semi_banach(op_space(V, W)))
    bw: is_semi_banach(W) = banach_semi(nw)
    dw: is_definite(W) = banach_definite(nw)
    pw: is_semi_nspace(W) and all(implies(ncauchy(W, w0), any(l in nset(W) and nlimit(W, w0, l, sequentially) for l in vb)) for w0 in Fn[nat, b]) = by(L.is_semi_banach_def, bw)
    sw: is_semi_nspace(W) = L.conjD1(pw)
    so: is_semi_nspace(op_space(V, W)) = is_semi_nspace_op_space(V=V, W=W)
    for u in opseqs:
        if ncauchy(op_space(V, W), u):
            cu: ncauchy(op_space(V, W), u)
            r: any(H in nset(op_space(V, W)) and nlimit(op_space(V, W), u, H, sequentially) for H in maps) = banach_op_complete(V=V, W=W, u=u)
    cp: all(implies(ncauchy(op_space(V, W), u), any(H in nset(op_space(V, W)) and nlimit(op_space(V, W), u, H, sequentially) for H in maps)) for u in opseqs) = auto(r)
    both: is_semi_nspace(op_space(V, W)) and all(implies(ncauchy(op_space(V, W), u), any(H in nset(op_space(V, W)) and nlimit(op_space(V, W), u, H, sequentially) for H in maps)) for u in opseqs) = L.conjI(so, cp)
    return by(L.is_semi_banach_def, both)


@theorem(theory="banach_spaces")
def banach_sub_zero(V: "('a set, 'a ⇒ real) prod", y: a, x: a):
    """Subtracting the zero vector changes nothing."""
    sv = given(is_semi_nspace(V))
    show(y - scale(0, x) == y)
    vv: is_vset(nset(V)) = L.ns_vset(sv)
    s1: y - scale(0, x) == y + scale(-1, scale(0, x)) = L.vs_minus(vv)
    s2: scale(-1, scale(0, x)) == scale(0, x) = L.vs_scale_zero(vv)
    s3: y + scale(0, x) == y = L.vs_add_zero(vv)
    return by(s1, s2, s3)


@theorem(theory="banach_spaces")
def bounded_linear_iff_continuous(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", h: "'a ⇒ 'b"):
    """A linear map between normed spaces is continuous exactly when it is bounded."""
    sv, sw, hm, ha, hs = given(is_semi_nspace(V), is_semi_nspace(W), all(implies(x in nset(V), h(x) in nset(W)) for x in va),
                               all(implies(x in nset(V), implies(y in nset(V), h(x + y) == h(x) + h(y))) for x in va for y in va),
                               all(implies(x in nset(V), h(scale(c, x)) == scale(c, h(x))) for c in real for x in va))
    show(continuous_map(ntopology(V), ntopology(W), h) == bounded_linear(V, W, h))
    vv: is_vset(nset(V)) = L.ns_vset(sv)
    vw: is_vset(nset(W)) = L.ns_vset(sw)
    tv: topspace(ntopology(V)) == nset(V) = topspace_ntopology(V)
    tw: topspace(ntopology(W)) == nset(W) = topspace_ntopology(W)
    cm: continuous_map(ntopology(V), ntopology(W), h) == (all(implies(x in topspace(ntopology(V)), h(x) in topspace(ntopology(W))) for x in va) and all(implies(open_in(ntopology(W), u), open_in(ntopology(V), {x for x in va if x in topspace(ntopology(V)) and h(x) in u})) for u in vbsets)) = L.continuous_map_def
    if bounded_linear(V, W, h):
        bl: bounded_linear(V, W, h)
        for x in va:
            if x in topspace(ntopology(V)):
                xt: x in topspace(ntopology(V))
                xm: x in nset(V) = by(tv, xt)
                hx: h(x) in nset(W) = by(hm, xm)
                ht: h(x) in topspace(ntopology(W)) = by(tw, hx)
        c1: all(implies(x in topspace(ntopology(V)), h(x) in topspace(ntopology(W))) for x in va) = auto(ht)
        ex: any(0 <= B and all(implies(x in nset(V), nnorm(W, h(x)) <= B * nnorm(V, x)) for x in va) for B in real) = L.bl_bound(bl)
        B, hB = choose(ex)
        B0: 0 <= B = L.conjD1(hB)
        Bb: all(implies(x in nset(V), nnorm(W, h(x)) <= B * nnorm(V, x)) for x in va) = L.conjD2(hB)
        for u in vbsets:
            if open_in(ntopology(W), u):
                ou: open_in(ntopology(W), u)
                ow = open_in_ntopology(W, u)
                oq: u <= nset(W) and all(implies(z in u, any(0 < r and all(implies(y in nset(W), implies(nnorm(W, y - z) < r, y in u)) for y in vb) for r in real)) for z in vb) = by(ow, ou)
                ob: all(implies(z in u, any(0 < r and all(implies(y in nset(W), implies(nnorm(W, y - z) < r, y in u)) for y in vb) for r in real)) for z in vb) = L.conjD2(oq)
                P = {x for x in va if x in topspace(ntopology(V)) and h(x) in u}
                for x in va:
                    pm: (x in P) == (x in topspace(ntopology(V)) and h(x) in u) = L.member_collect
                for x in va:
                    if x in P:
                        xp: x in P
                        q: x in topspace(ntopology(V)) and h(x) in u = by(pm, xp)
                        xt: x in topspace(ntopology(V)) = L.conjD1(q)
                        xm: x in nset(V) = by(tv, xt)
                        hu: h(x) in u = L.conjD2(q)
                        ex2: any(0 < r and all(implies(y in nset(W), implies(nnorm(W, y - h(x)) < r, y in u)) for y in vb) for r in real) = by(ob, hu)
                        r, hr = choose(ex2)
                        r0: 0 < r = L.conjD1(hr)
                        rb: all(implies(y in nset(W), implies(nnorm(W, y - h(x)) < r, y in u)) for y in vb) = L.conjD2(hr)
                        bp: 0 < B + 1 = by(linarith, B0)
                        d0: 0 < r / (B + 1) = L.real_lt_div(r0, bp)
                        for y in va:
                            if y in nset(V):
                                ym: y in nset(V)
                                if nnorm(V, y - x) < r / (B + 1):
                                    lt: nnorm(V, y - x) < r / (B + 1)
                                    dm: y - x in nset(V) = L.ns_sub(sv, ym, xm)
                                    n0: 0 <= nnorm(V, y - x) = L.ns_nonneg(sv, dm)
                                    hy: h(y) in nset(W) = by(hm, ym)
                                    hx: h(x) in nset(W) = by(hm, xm)
                                    bs: h(y - x) == h(y) - h(x) = L.bl_sub(sv, sw, bl, ym, xm)
                                    c: nnorm(W, h(y - x)) <= B * nnorm(V, y - x) = by(Bb, dm)
                                    cn: nnorm(W, h(y - x)) == nnorm(W, h(y) - h(x)) = by(bs)
                                    le: nnorm(V, y - x) <= r / (B + 1) = by(linarith, lt)
                                    m1: B * nnorm(V, y - x) <= B * (r / (B + 1)) = L.real_le_lmul(B0, le)
                                    nz: ~(B + 1 == 0) = by(linarith, bp)
                                    dv: (B + 1) * (r / (B + 1)) == r = L.real_div_lmul(nz)
                                    sp: (B + 1) * (r / (B + 1)) == B * (r / (B + 1)) + r / (B + 1) = ring
                                    small: nnorm(W, h(y) - h(x)) < r = by(linarith, c, cn, m1, dv, sp, d0)
                                    yu: h(y) in u = by(rb, hy, small)
                                    yt: y in topspace(ntopology(V)) = by(tv, ym)
                                    jj: y in topspace(ntopology(V)) and h(y) in u = L.conjI(yt, yu)
                                    yp: y in P = by(pm, jj)
                        al: all(implies(y in nset(V), implies(nnorm(V, y - x) < r / (B + 1), y in P)) for y in va) = auto(yp)
                        bb: 0 < r / (B + 1) and all(implies(y in nset(V), implies(nnorm(V, y - x) < r / (B + 1), y in P)) for y in va) = L.conjI(d0, al)
                        g: any(0 < d and all(implies(y in nset(V), implies(nnorm(V, y - x) < d, y in P)) for y in va) for d in real) = by(bb, witness=r / (B + 1))
                pt: all(implies(x in P, any(0 < d and all(implies(y in nset(V), implies(nnorm(V, y - x) < d, y in P)) for y in va) for d in real)) for x in va) = auto(g)
                for x in va:
                    if x in P:
                        xp: x in P
                        q: x in topspace(ntopology(V)) and h(x) in u = by(pm, xp)
                        xt: x in topspace(ntopology(V)) = L.conjD1(q)
                        xm: x in nset(V) = by(tv, xt)
                sb: P <= nset(V) = by(blast, xm)
                jj2: P <= nset(V) and all(implies(x in P, any(0 < d and all(implies(y in nset(V), implies(nnorm(V, y - x) < d, y in P)) for y in va) for d in real)) for x in va) = L.conjI(sb, pt)
                ov = open_in_ntopology(V, P)
                op: open_in(ntopology(V), P) = by(ov, jj2)
        c2: all(implies(open_in(ntopology(W), u), open_in(ntopology(V), {x for x in va if x in topspace(ntopology(V)) and h(x) in u})) for u in vbsets) = auto(op)
        fwd: continuous_map(ntopology(V), ntopology(W), h) = by(cm, L.conjI(c1, c2))
    if continuous_map(ntopology(V), ntopology(W), h):
        hc: continuous_map(ntopology(V), ntopology(W), h)
        dd: all(implies(x in topspace(ntopology(V)), h(x) in topspace(ntopology(W))) for x in va) and all(implies(open_in(ntopology(W), u), open_in(ntopology(V), {x for x in va if x in topspace(ntopology(V)) and h(x) in u})) for u in vbsets) = by(cm, hc)
        op: all(implies(open_in(ntopology(W), u), open_in(ntopology(V), {x for x in va if x in topspace(ntopology(V)) and h(x) in u})) for u in vbsets) = L.conjD2(dd)
        nem: any(x in nset(V) for x in va) = L.vs_nonempty(vv)
        e, he = choose(nem)
        z = scale(0, e)
        zm: scale(0, e) in nset(V) = L.ns_zero_in(sv)
        hz: h(scale(0, e)) == scale(0, h(e)) = by(hs, he)
        he_: h(e) in nset(W) = by(hm, he)
        zw: scale(0, h(e)) in nset(W) = L.ns_zero_in(sw)
        J = {y for y in vb if y in nset(W) and nnorm(W, y - scale(0, h(e))) < 1}
        for y in vb:
            jm: (y in J) == (y in nset(W) and nnorm(W, y - scale(0, h(e))) < 1) = L.member_collect
        oj: open_in(ntopology(W), {y for y in vb if y in nset(W) and nnorm(W, y - scale(0, h(e))) < 1}) = ntopology_ball_open(sw, zw)
        oj2: open_in(ntopology(W), J) = oj
        P = {x for x in va if x in topspace(ntopology(V)) and h(x) in J}
        for x in va:
            pm: (x in P) == (x in topspace(ntopology(V)) and h(x) in J) = L.member_collect
        ov_: open_in(ntopology(V), {x for x in va if x in topspace(ntopology(V)) and h(x) in J}) = by(op, oj2)
        ov = open_in_ntopology(V, P)
        oq: P <= nset(V) and all(implies(x in P, any(0 < d and all(implies(y in nset(V), implies(nnorm(V, y - x) < d, y in P)) for y in va) for d in real)) for x in va) = by(ov, ov_)
        ob: all(implies(x in P, any(0 < d and all(implies(y in nset(V), implies(nnorm(V, y - x) < d, y in P)) for y in va) for d in real)) for x in va) = L.conjD2(oq)
        s0: h(scale(0, e)) - scale(0, h(e)) == h(scale(0, e)) = banach_sub_zero(sw)
        zs: h(scale(0, e)) - scale(0, h(e)) == scale(0, h(e)) = by(hz, s0)
        zn: nnorm(W, scale(0, h(e))) == 0 = L.ns_zero_norm(sw)
        zn3: nnorm(W, h(scale(0, e)) - scale(0, h(e))) == nnorm(W, scale(0, h(e))) = by(zs)
        zn2: nnorm(W, h(scale(0, e)) - scale(0, h(e))) < 1 = by(linarith, zn, zn3)
        hzm: h(scale(0, e)) in nset(W) = by(hm, zm)
        zk: h(scale(0, e)) in nset(W) and nnorm(W, h(scale(0, e)) - scale(0, h(e))) < 1 = L.conjI(hzm, zn2)
        zj: h(scale(0, e)) in J = by(jm, zk)
        ztop: scale(0, e) in topspace(ntopology(V)) = by(tv, zm)
        zq: scale(0, e) in topspace(ntopology(V)) and h(scale(0, e)) in J = L.conjI(ztop, zj)
        zp: scale(0, e) in P = by(pm, zq)
        ex2: any(0 < d and all(implies(y in nset(V), implies(nnorm(V, y - scale(0, e)) < d, y in P)) for y in va) for d in real) = by(ob, zp)
        d, hd = choose(ex2)
        d0: 0 < d = L.conjD1(hd)
        db: all(implies(y in nset(V), implies(nnorm(V, y - scale(0, e)) < d, y in P)) for y in va) = L.conjD2(hd)
        for y in va:
            if y in nset(V):
                ym: y in nset(V)
                if nnorm(V, y) < d:
                    lt: nnorm(V, y) < d
                    sz: y - scale(0, e) == y = banach_sub_zero(sv)
                    n1: nnorm(V, y - scale(0, e)) == nnorm(V, y) = by(sz)
                    n2: nnorm(V, y - scale(0, e)) < d = by(linarith, n1, lt)
                    yp: y in P = by(db, ym, n2)
                    q: y in topspace(ntopology(V)) and h(y) in J = by(pm, yp)
                    qj: h(y) in J = L.conjD2(q)
                    qk: h(y) in nset(W) and nnorm(W, h(y) - scale(0, h(e))) < 1 = by(jm, qj)
                    qk2: nnorm(W, h(y) - scale(0, h(e))) < 1 = L.conjD2(qk)
                    sw0: h(y) - scale(0, h(e)) == h(y) = banach_sub_zero(sw)
                    n3: nnorm(W, h(y) - scale(0, h(e))) == nnorm(W, h(y)) = by(sw0)
                    r: nnorm(W, h(y)) < 1 = by(linarith, n3, qk2)
        near: all(implies(y in nset(V), implies(nnorm(V, y) < d, nnorm(W, h(y)) < 1)) for y in va) = auto(r)
        dz: ~(d == 0) = by(linarith, d0)
        t2p: real(0) < 2 = auto
        two: 0 < 2 / d = L.real_lt_div(t2p, d0)
        for x in va:
            if x in nset(V):
                xm: x in nset(V)
                hx: h(x) in nset(W) = by(hm, xm)
                n0: 0 <= nnorm(V, x) = L.ns_nonneg(sv, xm)
                w0: 0 <= nnorm(W, h(x)) = L.ns_nonneg(sw, hx)
                for t in real:
                    if 0 <= t:
                        t0: 0 <= t
                        if t * nnorm(V, x) < d:
                            tl: t * nnorm(V, x) < d
                            tm: scale(t, x) in nset(V) = L.ns_scale(sv, xm)
                            sn: nnorm(V, scale(t, x)) == abs(t) * nnorm(V, x) = L.ns_scale_norm(sv, xm)
                            ta: abs(t) == t = L.real_abs_pos_eq(t0)
                            tn: nnorm(V, scale(t, x)) == t * nnorm(V, x) = by(sn, ta)
                            lt: nnorm(V, scale(t, x)) < d = by(linarith, tn, tl)
                            r: nnorm(W, h(scale(t, x))) < 1 = by(near, tm, lt)
                            hh: h(scale(t, x)) == scale(t, h(x)) = by(hs, xm)
                            sm: nnorm(W, scale(t, h(x))) == abs(t) * nnorm(W, h(x)) = L.ns_scale_norm(sw, hx)
                            rw: nnorm(W, h(scale(t, x))) == t * nnorm(W, h(x)) = by(hh, sm, ta)
                            res: t * nnorm(W, h(x)) < 1 = by(linarith, r, rw)
                key: all(implies(0 <= t, implies(t * nnorm(V, x) < d, t * nnorm(W, h(x)) < 1)) for t in real) = auto(res)
                if nnorm(V, x) == 0:
                    z0: nnorm(V, x) == 0
                    if ~(nnorm(W, h(x)) == 0):
                        nzw: ~(nnorm(W, h(x)) == 0)
                        wp: 0 < nnorm(W, h(x)) = by(linarith, w0, nzw)
                        one: real(0) < 1 = auto
                        tp: 0 < 1 / nnorm(W, h(x)) = L.real_lt_div(one, wp)
                        tge: 0 <= 1 / nnorm(W, h(x)) = by(linarith, tp)
                        e1: 1 / nnorm(W, h(x)) * nnorm(V, x) == 1 / nnorm(W, h(x)) * 0 = by(z0)
                        e2: 1 / nnorm(W, h(x)) * 0 == 0 = ring
                        sm0: 1 / nnorm(W, h(x)) * nnorm(V, x) < d = by(linarith, e1, e2, d0)
                        k = key(1 / nnorm(W, h(x)))
                        k1: 1 / nnorm(W, h(x)) * nnorm(W, h(x)) < 1 = by(k, tge, sm0)
                        dv: nnorm(W, h(x)) * (1 / nnorm(W, h(x))) == 1 = L.real_div_lmul(nzw)
                        cm2: 1 / nnorm(W, h(x)) * nnorm(W, h(x)) == nnorm(W, h(x)) * (1 / nnorm(W, h(x))) = ring
                        bad: False = by(linarith, k1, dv, cm2)
                    wz: nnorm(W, h(x)) == 0 = auto(bad)
                    z1: 2 / d * nnorm(V, x) == 2 / d * 0 = by(z0)
                    z2: 2 / d * 0 == 0 = ring
                    c1_: nnorm(W, h(x)) <= 2 / d * nnorm(V, x) = by(linarith, wz, z1, z2)
                if ~(nnorm(V, x) == 0):
                    nzv: ~(nnorm(V, x) == 0)
                    vp: 0 < nnorm(V, x) = by(linarith, n0, nzv)
                    tp2: 0 < 2 * nnorm(V, x) = by(linarith, vp)
                    tp: 0 < d / (2 * nnorm(V, x)) = L.real_lt_div(d0, tp2)
                    tge: 0 <= d / (2 * nnorm(V, x)) = by(linarith, tp)
                    nz2: ~(2 * nnorm(V, x) == 0) = by(linarith, tp2)
                    dv: (2 * nnorm(V, x)) * (d / (2 * nnorm(V, x))) == d = L.real_div_lmul(nz2)
                    cm3: d / (2 * nnorm(V, x)) * nnorm(V, x) * 2 == (2 * nnorm(V, x)) * (d / (2 * nnorm(V, x))) = ring
                    sm0: d / (2 * nnorm(V, x)) * nnorm(V, x) < d = by(linarith, dv, cm3, d0)
                    k = key(d / (2 * nnorm(V, x)))
                    k1: d / (2 * nnorm(V, x)) * nnorm(W, h(x)) < 1 = by(k, tge, sm0)
                    d1: 0 < 1 - d / (2 * nnorm(V, x)) * nnorm(W, h(x)) = by(linarith, k1)
                    m0: 0 < (2 * nnorm(V, x)) * (1 - d / (2 * nnorm(V, x)) * nnorm(W, h(x))) = L.real_lt_mul(tp2, d1)
                    m0r: (2 * nnorm(V, x)) * (1 - d / (2 * nnorm(V, x)) * nnorm(W, h(x))) == (2 * nnorm(V, x)) * 1 - (2 * nnorm(V, x)) * (d / (2 * nnorm(V, x)) * nnorm(W, h(x))) = ring
                    m1: (2 * nnorm(V, x)) * (d / (2 * nnorm(V, x)) * nnorm(W, h(x))) < (2 * nnorm(V, x)) * 1 = by(linarith, m0, m0r)
                    s1: (2 * nnorm(V, x)) * (d / (2 * nnorm(V, x)) * nnorm(W, h(x))) == ((2 * nnorm(V, x)) * (d / (2 * nnorm(V, x)))) * nnorm(W, h(x)) = ring
                    s2: ((2 * nnorm(V, x)) * (d / (2 * nnorm(V, x)))) * nnorm(W, h(x)) == d * nnorm(W, h(x)) = by(dv)
                    k2: d * nnorm(W, h(x)) <= 2 * nnorm(V, x) = by(linarith, m1, s1, s2)
                    dd2: d * (2 / d) == 2 = L.real_div_lmul(dz)
                    sd0: (2 / d * nnorm(V, x)) * d == nnorm(V, x) * (d * (2 / d)) = ring
                    sd1: nnorm(V, x) * (d * (2 / d)) == nnorm(V, x) * 2 = by(dd2)
                    sd: (2 / d * nnorm(V, x)) * d == 2 * nnorm(V, x) = by(linarith, sd0, sd1)
                    k3a: nnorm(W, h(x)) * d <= (2 / d * nnorm(V, x)) * d = by(linarith, k2, sd)
                    c2_: nnorm(W, h(x)) <= 2 / d * nnorm(V, x) = L.real_le_rcancel_imp(d0, k3a)
                res2: nnorm(W, h(x)) <= 2 / d * nnorm(V, x) = by(taut, c1_, c2_)
        bd: all(implies(x in nset(V), nnorm(W, h(x)) <= 2 / d * nnorm(V, x)) for x in va) = auto(res2)
        tz: 0 <= 2 / d = by(linarith, two)
        bwd: bounded_linear(V, W, h) = L.bl_intro(hm, ha, hs, tz, bd)
    return by(taut, fwd, bwd)


@theorem(theory="banach_spaces")
def banach_inv_null():
    """The reciprocals of the successors are positive and tend to 0."""
    show(all(0 < 1 / (real(n) + 1) for n in nat) and tendsto_real(Fn[nat, real](lambda n: 1 / (real(n) + 1)), 0, sequentially))
    for n in nat:
        n0: 0 <= real(n) = arith
        pos: 0 < real(n) + 1 = by(linarith, n0)
        one: real(0) < 1 = auto
        p: 0 < 1 / (real(n) + 1) = L.real_lt_div(one, pos)
        d: 1 / (real(n) + 1) == 1 * real_inverse(real(n) + 1) = L.real_divide_def
        e1: 1 * real_inverse(real(n) + 1) == real_inverse(real(n) + 1) = ring
        e: 1 / (real(n) + 1) == real_inverse(real(n) + 1) = by(linarith, d, e1)
    al: all(0 < 1 / (real(n) + 1) for n in nat) = auto(p)
    ef: Fn[nat, real](lambda n: 1 / (real(n) + 1)) == (lambda n: real_inverse(real(n) + 1)) = L.extension(e)
    t: tendsto_real(lambda n: real_inverse(real(n) + 1), 0, sequentially) = L.reallim_inverse_suc
    t2: tendsto_real(Fn[nat, real](lambda n: 1 / (real(n) + 1)), 0, sequentially) = by(ef, t)
    return L.conjI(al, t2)


@theorem(theory="banach_spaces")
def banach_dist_tri(V: "('a set, 'a ⇒ real) prod", x: a, y: a, z: a):
    """The triangle inequality for distances."""
    sv, hx, hy, hz = given(is_semi_nspace(V), x in nset(V), y in nset(V), z in nset(V))
    show(nnorm(V, x - z) <= nnorm(V, x - y) + nnorm(V, y - z))
    vv: is_vset(nset(V)) = L.ns_vset(sv)
    e: x - z == x - y + (y - z) = L.vs_regroup(vv)
    a1: x - y in nset(V) = L.ns_sub(sv, hx, hy)
    a2: y - z in nset(V) = L.ns_sub(sv, hy, hz)
    t: nnorm(V, x - y + (y - z)) <= nnorm(V, x - y) + nnorm(V, y - z) = L.ns_triangle(sv, a1, a2)
    n: nnorm(V, x - z) == nnorm(V, x - y + (y - z)) = by(e)
    return by(linarith, t, n)


@theorem(theory="banach_spaces")
def bounded_linear_extension(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", D: "'a set", h: "'a ⇒ 'b"):
    """A bounded linear map from a dense subspace into a definite Banach space extends to the whole space without growing."""
    sv, nw, sub, ne, ca, cs, dense, blD = given(is_semi_nspace(V), is_banach(W), D <= nset(V), any(x in D for x in va),
                                                    all(implies(x in D, implies(y in D, x + y in D)) for x in va for y in va),
                                                    all(implies(x in D, scale(s, x) in D) for s in real for x in va),
                                                    all(implies(x in nset(V), implies(0 < e, any(y in D and nnorm(V, x - y) < e for y in va))) for x in va for e in real),
                                                    bounded_linear(Pair(D, nnorm(V)), W, h))
    show(any(bounded_linear(V, W, H) and all(implies(x in D, H(x) == h(x)) for x in va) and op_norm(V, W, H) <= op_norm(Pair(D, nnorm(V)), W, h) for H in maps))
    bw: is_semi_banach(W) = banach_semi(nw)
    dw: is_definite(W) = banach_definite(nw)
    pw: is_semi_nspace(W) and all(implies(ncauchy(W, w0), any(l in nset(W) and nlimit(W, w0, l, sequentially) for l in vb)) for w0 in Fn[nat, b]) = by(L.is_semi_banach_def, bw)
    sw: is_semi_nspace(W) = L.conjD1(pw)
    cw: all(implies(ncauchy(W, w0), any(l in nset(W) and nlimit(W, w0, l, sequentially) for l in vb)) for w0 in Fn[nat, b]) = L.conjD2(pw)
    sd: is_semi_nspace(Pair(D, nnorm(V))) = banach_subspace_nspace(sv, sub, ne, ca, cs)
    es: nset(Pair(D, nnorm(V))) == D = by((L.nset_def, L.pair_fst_def_1))
    en: nnorm(Pair(D, nnorm(V))) == nnorm(V) = by((L.nnorm_def, L.pair_snd_def_1))
    pm = op_norm_bound(V=Pair(D, nnorm(V)), W=W, h=h)
    qm: 0 <= op_norm(Pair(D, nnorm(V)), W, h) and all(implies(x in nset(Pair(D, nnorm(V))), nnorm(W, h(x)) <= op_norm(Pair(D, nnorm(V)), W, h) * nnorm(Pair(D, nnorm(V)), x)) for x in va) = by(pm, sd, sw, blD)
    M0: 0 <= op_norm(Pair(D, nnorm(V)), W, h) = L.conjD1(qm)
    mq: all(implies(x in nset(Pair(D, nnorm(V))), nnorm(W, h(x)) <= op_norm(Pair(D, nnorm(V)), W, h) * nnorm(Pair(D, nnorm(V)), x)) for x in va) = L.conjD2(qm)
    for x in va:
        if x in D:
            xd: x in D
            xe: x in nset(Pair(D, nnorm(V))) = by(es, xd)
            hw: h(x) in nset(W) = L.bl_in(blD, xe)
            c: nnorm(W, h(x)) <= op_norm(Pair(D, nnorm(V)), W, h) * nnorm(Pair(D, nnorm(V)), x) = by(mq, xe)
            en1: nnorm(Pair(D, nnorm(V)), x) == nnorm(V, x) = by(en)
            en2: op_norm(Pair(D, nnorm(V)), W, h) * nnorm(Pair(D, nnorm(V)), x) == op_norm(Pair(D, nnorm(V)), W, h) * nnorm(V, x) = by(en1)
            bd: nnorm(W, h(x)) <= op_norm(Pair(D, nnorm(V)), W, h) * nnorm(V, x) = by(linarith, c, en2)
            xv: x in nset(V) = by(blast, sub, xd)
    hin: all(implies(x in D, h(x) in nset(W)) for x in va) = auto(hw)
    hbd: all(implies(x in D, nnorm(W, h(x)) <= op_norm(Pair(D, nnorm(V)), W, h) * nnorm(V, x)) for x in va) = auto(bd)
    inV: all(implies(x in D, x in nset(V)) for x in va) = auto(xv)
    for x in va:
        for y in va:
            if x in D:
                if y in D:
                    xd: x in D
                    yd: y in D
                    xe: x in nset(Pair(D, nnorm(V))) = by(es, xd)
                    ye: y in nset(Pair(D, nnorm(V))) = by(es, yd)
                    ad: h(x + y) == h(x) + h(y) = L.bl_map_add(blD, xe, ye)
        for s in real:
            if x in D:
                xd: x in D
                xe: x in nset(Pair(D, nnorm(V))) = by(es, xd)
                sc: h(scale(s, x)) == scale(s, h(x)) = L.bl_map_scale(blD, xe)
    hadd: all(implies(x in D, implies(y in D, h(x + y) == h(x) + h(y))) for x in va for y in va) = auto(ad)
    hsc: all(implies(x in D, h(scale(s, x)) == scale(s, h(x))) for s in real for x in va) = auto(sc)
    nt: ~trivial_limit(sequentially) = L.trivial_limit_sequentially
    iv = banach_inv_null()
    ip: all(0 < 1 / (real(n) + 1) for n in nat) = L.conjD1(iv)
    it: tendsto_real(Fn[nat, real](lambda n: 1 / (real(n) + 1)), 0, sequentially) = L.conjD2(iv)
    for x in va:
        if x in nset(V):
            xm: x in nset(V)
            for n in nat:
                p: 0 < 1 / (real(n) + 1) = ip
                ex: any(y in D and nnorm(V, x - y) < 1 / (real(n) + 1) for y in va) = by(dense, xm, p)
            exa: all(any(y in D and nnorm(V, x - y) < 1 / (real(n) + 1) for y in va) for n in nat) = auto(ex)
            sk: any(all(y(n) in D and nnorm(V, x - y(n)) < 1 / (real(n) + 1) for n in nat) for y in seqs) = by(L.skolem_thm, exa)
            y, hy = choose(sk)
            for n in nat:
                q: y(n) in D and nnorm(V, x - y(n)) < 1 / (real(n) + 1) = hy
                yd: y(n) in D = L.conjD1(q)
                yc: nnorm(V, x - y(n)) < 1 / (real(n) + 1) = L.conjD2(q)
                yv: y(n) in nset(V) = by(inV, yd)
                sw_: nnorm(V, y(n) - x) == nnorm(V, x - y(n)) = L.vs_norm_swap(sv, yv, xm)
                le: nnorm(V, y(n) - x) <= 1 / (real(n) + 1) = by(linarith, sw_, yc)
                hh: h(y(n)) in nset(W) = by(hin, yd)
            yv_: all(y(n) in nset(V) for n in nat) = auto(yv)
            yd_: all(y(n) in D for n in nat) = auto(yd)
            yle: all(nnorm(V, y(n) - x) <= 1 / (real(n) + 1) for n in nat) = auto(le)
            hy_: all(h(y(n)) in nset(W) for n in nat) = auto(hh)
            yl: nlimit(V, y, x, sequentially) = banach_nlimit_squeeze(sv, yv_, xm, yle, it)
            yc_: ncauchy(V, y) = banach_nlimit_ncauchy(sv, yv_, xm, yl)
            pc = banach_ncauchy_parts(yc_)
            ycc: all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(V, y(i) - y(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = L.conjD2(pc)
            for e in real:
                if 0 < e:
                    e0: 0 < e
                    mp: 0 < op_norm(Pair(D, nnorm(V)), W, h) + 1 = by(linarith, M0)
                    ed: 0 < e / (op_norm(Pair(D, nnorm(V)), W, h) + 1) = L.real_lt_div(e0, mp)
                    ex2: any(all(all(implies(N <= i, implies(N <= j, nnorm(V, y(i) - y(j)) < e / (op_norm(Pair(D, nnorm(V)), W, h) + 1))) for j in nat) for i in nat) for N in nat) = by(ycc, ed)
                    N, hN = choose(ex2)
                    for i in nat:
                        for j in nat:
                            if N <= i:
                                iN: N <= i
                                if N <= j:
                                    jN: N <= j
                                    s: nnorm(V, y(i) - y(j)) < e / (op_norm(Pair(D, nnorm(V)), W, h) + 1) = by(hN, iN, jN)
                                    di: y(i) in D = yd_
                                    dj: y(j) in D = yd_
                                    iv1: y(i) in nset(Pair(D, nnorm(V))) = by(es, di)
                                    jv1: y(j) in nset(Pair(D, nnorm(V))) = by(es, dj)
                                    dm: y(i) - y(j) in nset(Pair(D, nnorm(V))) = L.ns_sub(sd, iv1, jv1)
                                    dmD: y(i) - y(j) in D = by(es, dm)
                                    bs: h(y(i) - y(j)) == h(y(i)) - h(y(j)) = L.bl_sub(sd, sw, blD, iv1, jv1)
                                    c: nnorm(W, h(y(i) - y(j))) <= op_norm(Pair(D, nnorm(V)), W, h) * nnorm(V, y(i) - y(j)) = by(hbd, dmD)
                                    cn: nnorm(W, h(y(i) - y(j))) == nnorm(W, h(y(i)) - h(y(j))) = by(bs)
                                    dv1: y(i) - y(j) in nset(V) = by(inV, dmD)
                                    z0: 0 <= nnorm(V, y(i) - y(j)) = L.ns_nonneg(sv, dv1)
                                    le0: nnorm(V, y(i) - y(j)) <= e / (op_norm(Pair(D, nnorm(V)), W, h) + 1) = by(linarith, s)
                                    m1: op_norm(Pair(D, nnorm(V)), W, h) * nnorm(V, y(i) - y(j)) <= op_norm(Pair(D, nnorm(V)), W, h) * (e / (op_norm(Pair(D, nnorm(V)), W, h) + 1)) = L.real_le_lmul(M0, le0)
                                    nz: ~(op_norm(Pair(D, nnorm(V)), W, h) + 1 == 0) = by(linarith, mp)
                                    dv: (op_norm(Pair(D, nnorm(V)), W, h) + 1) * (e / (op_norm(Pair(D, nnorm(V)), W, h) + 1)) == e = L.real_div_lmul(nz)
                                    sp: (op_norm(Pair(D, nnorm(V)), W, h) + 1) * (e / (op_norm(Pair(D, nnorm(V)), W, h) + 1)) == op_norm(Pair(D, nnorm(V)), W, h) * (e / (op_norm(Pair(D, nnorm(V)), W, h) + 1)) + e / (op_norm(Pair(D, nnorm(V)), W, h) + 1) = ring
                                    fin: nnorm(W, h(y(i)) - h(y(j))) < e = by(linarith, c, cn, m1, dv, sp, ed)
                    w: any(all(all(implies(N <= i, implies(N <= j, nnorm(W, h(y(i)) - h(y(j))) < e)) for j in nat) for i in nat) for N in nat) = by(witness=N)
            rc: all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(W, h(y(i)) - h(y(j))) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = auto(w)
            both: all(h(y(n)) in nset(W) for n in nat) and all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(W, h(y(i)) - h(y(j))) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = L.conjI(hy_, rc)
            cux: ncauchy(W, lambda n: h(y(n))) = by(L.ncauchy_def, both)
            lim: any(l in nset(W) and nlimit(W, lambda n: h(y(n)), l, sequentially) for l in vb) = by(cw, cux)
            l, hl = choose(lim)
            lw: l in nset(W) = L.conjD1(hl)
            ll: nlimit(W, lambda n: h(y(n)), l, sequentially) = L.conjD2(hl)
            for z in seqs:
                if all(z(n) in D for n in nat):
                    zd: all(z(n) in D for n in nat)
                    if nlimit(V, z, x, sequentially):
                        zl: nlimit(V, z, x, sequentially)
                        for n in nat:
                            a1: z(n) in D = zd
                            zv: z(n) in nset(V) = by(inV, a1)
                            zw: h(z(n)) in nset(W) = by(hin, a1)
                            b1: y(n) in D = yd_
                            yv1: y(n) in nset(V) = by(inV, b1)
                            yw: h(y(n)) in nset(W) = by(hin, b1)
                            za: z(n) - x in nset(V) = L.ns_sub(sv, zv, xm)
                            ya: y(n) - x in nset(V) = L.ns_sub(sv, yv1, xm)
                        zv_: all(z(n) in nset(V) for n in nat) = auto(zv)
                        zw_: all(h(z(n)) in nset(W) for n in nat) = auto(zw)
                        tz: tendsto_real(lambda n: nnorm(V, z(n) - x), 0, sequentially) = banach_nlimit_norm_null(zl)
                        ty: tendsto_real(lambda n: nnorm(V, y(n) - x), 0, sequentially) = banach_nlimit_norm_null(yl)
                        tl: tendsto_real(lambda n: nnorm(W, h(y(n)) - l), 0, sequentially) = banach_nlimit_norm_null(ll)
                        t1: tendsto_real(lambda n: nnorm(V, z(n) - x) + nnorm(V, y(n) - x), 0 + 0, sequentially) = L.reallim_add(tz, ty)
                        t2: tendsto_real(lambda n: op_norm(Pair(D, nnorm(V)), W, h) * (nnorm(V, z(n) - x) + nnorm(V, y(n) - x)), op_norm(Pair(D, nnorm(V)), W, h) * (0 + 0), sequentially) = L.reallim_lmul(t1)
                        t3: tendsto_real(lambda n: op_norm(Pair(D, nnorm(V)), W, h) * (nnorm(V, z(n) - x) + nnorm(V, y(n) - x)) + nnorm(W, h(y(n)) - l), op_norm(Pair(D, nnorm(V)), W, h) * (0 + 0) + 0, sequentially) = L.reallim_add(t2, tl)
                        k0: op_norm(Pair(D, nnorm(V)), W, h) * (0 + 0) + 0 == 0 = ring
                        t4: tendsto_real(lambda n: op_norm(Pair(D, nnorm(V)), W, h) * (nnorm(V, z(n) - x) + nnorm(V, y(n) - x)) + nnorm(W, h(y(n)) - l), 0, sequentially) = by(k0, t3)
                        for n in nat:
                            a1: z(n) in D = zd
                            b1: y(n) in D = yd_
                            ze: z(n) in nset(Pair(D, nnorm(V))) = by(es, a1)
                            ye: y(n) in nset(Pair(D, nnorm(V))) = by(es, b1)
                            dm: z(n) - y(n) in nset(Pair(D, nnorm(V))) = L.ns_sub(sd, ze, ye)
                            dmD: z(n) - y(n) in D = by(es, dm)
                            bs: h(z(n) - y(n)) == h(z(n)) - h(y(n)) = L.bl_sub(sd, sw, blD, ze, ye)
                            c: nnorm(W, h(z(n) - y(n))) <= op_norm(Pair(D, nnorm(V)), W, h) * nnorm(V, z(n) - y(n)) = by(hbd, dmD)
                            cn: nnorm(W, h(z(n) - y(n))) == nnorm(W, h(z(n)) - h(y(n))) = by(bs)
                            zv: z(n) in nset(V) = by(inV, a1)
                            yv1: y(n) in nset(V) = by(inV, b1)
                            zy: z(n) - y(n) in nset(V) = by(inV, dmD)
                            za: z(n) - x in nset(V) = L.ns_sub(sv, zv, xm)
                            xy: x - y(n) in nset(V) = L.ns_sub(sv, xm, yv1)
                            tr0: nnorm(V, z(n) - y(n)) <= nnorm(V, z(n) - x) + nnorm(V, x - y(n)) = banach_dist_tri(sv, zv, xm, yv1)
                            swp: nnorm(V, y(n) - x) == nnorm(V, x - y(n)) = L.vs_norm_swap(sv, yv1, xm)
                            tr1: nnorm(V, z(n) - y(n)) <= nnorm(V, z(n) - x) + nnorm(V, y(n) - x) = by(linarith, tr0, swp)
                            m1: op_norm(Pair(D, nnorm(V)), W, h) * nnorm(V, z(n) - y(n)) <= op_norm(Pair(D, nnorm(V)), W, h) * (nnorm(V, z(n) - x) + nnorm(V, y(n) - x)) = L.real_le_lmul(M0, tr1)
                            zw: h(z(n)) in nset(W) = by(hin, a1)
                            yw: h(y(n)) in nset(W) = by(hin, b1)
                            tr2: nnorm(W, h(z(n)) - l) <= nnorm(W, h(z(n)) - h(y(n))) + nnorm(W, h(y(n)) - l) = banach_dist_tri(sw, zw, yw, lw)
                            res: nnorm(W, h(z(n)) - l) <= op_norm(Pair(D, nnorm(V)), W, h) * (nnorm(V, z(n) - x) + nnorm(V, y(n) - x)) + nnorm(W, h(y(n)) - l) = by(linarith, tr2, cn, c, m1)
                        bb: all(nnorm(W, h(z(n)) - l) <= op_norm(Pair(D, nnorm(V)), W, h) * (nnorm(V, z(n) - x) + nnorm(V, y(n) - x)) + nnorm(W, h(y(n)) - l) for n in nat) = auto(res)
                        zz: nlimit(W, lambda n: h(z(n)), l, sequentially) = banach_nlimit_squeeze(sw, zw_, lw, bb, t4)
            al: all(implies(all(z(n) in D for n in nat), implies(nlimit(V, z, x, sequentially), nlimit(W, lambda n: h(z(n)), l, sequentially))) for z in seqs) = auto(zz)
            bth: l in nset(W) and all(implies(all(z(n) in D for n in nat), implies(nlimit(V, z, x, sequentially), nlimit(W, lambda n: h(z(n)), l, sequentially))) for z in seqs) = L.conjI(lw, al)
            yex: all(y(n) in D for n in nat) and nlimit(V, y, x, sequentially) = L.conjI(yd_, yl)
            aex: any(all(z(n) in D for n in nat) and nlimit(V, z, x, sequentially) for z in seqs) = by(yex, witness=y)
            w1: any(implies(x in nset(V), m0 in nset(W) and any(all(z(n) in D for n in nat) and nlimit(V, z, x, sequentially) for z in seqs) and all(implies(all(z(n) in D for n in nat), implies(nlimit(V, z, x, sequentially), nlimit(W, lambda n: h(z(n)), m0, sequentially))) for z in seqs)) for m0 in vb) = by(auto(bth, aex), witness=l)
        if ~(x in nset(V)):
            nx: ~(x in nset(V))
            im0: implies(x in nset(V), h(x) in nset(W) and any(all(z(n) in D for n in nat) and nlimit(V, z, x, sequentially) for z in seqs) and all(implies(all(z(n) in D for n in nat), implies(nlimit(V, z, x, sequentially), nlimit(W, lambda n: h(z(n)), h(x), sequentially))) for z in seqs)) = auto(nx)
            w2: any(implies(x in nset(V), m0 in nset(W) and any(all(z(n) in D for n in nat) and nlimit(V, z, x, sequentially) for z in seqs) and all(implies(all(z(n) in D for n in nat), implies(nlimit(V, z, x, sequentially), nlimit(W, lambda n: h(z(n)), m0, sequentially))) for z in seqs)) for m0 in vb) = by(im0, witness=h(x))
        w3: any(implies(x in nset(V), m0 in nset(W) and any(all(z(n) in D for n in nat) and nlimit(V, z, x, sequentially) for z in seqs) and all(implies(all(z(n) in D for n in nat), implies(nlimit(V, z, x, sequentially), nlimit(W, lambda n: h(z(n)), m0, sequentially))) for z in seqs)) for m0 in vb) = by(taut, w1, w2)
    ex1: all(any(implies(x in nset(V), m0 in nset(W) and any(all(z(n) in D for n in nat) and nlimit(V, z, x, sequentially) for z in seqs) and all(implies(all(z(n) in D for n in nat), implies(nlimit(V, z, x, sequentially), nlimit(W, lambda n: h(z(n)), m0, sequentially))) for z in seqs)) for m0 in vb) for x in va) = auto(w3)
    skH: any(all(implies(x in nset(V), H(x) in nset(W) and any(all(z(n) in D for n in nat) and nlimit(V, z, x, sequentially) for z in seqs) and all(implies(all(z(n) in D for n in nat), implies(nlimit(V, z, x, sequentially), nlimit(W, lambda n: h(z(n)), H(x), sequentially))) for z in seqs)) for x in va) for H in maps) = by(L.skolem_thm, ex1)
    H, hH = choose(skH)
    for x in va:
        if x in nset(V):
            xm: x in nset(V)
            q: H(x) in nset(W) and any(all(z(n) in D for n in nat) and nlimit(V, z, x, sequentially) for z in seqs) and all(implies(all(z(n) in D for n in nat), implies(nlimit(V, z, x, sequentially), nlimit(W, lambda n: h(z(n)), H(x), sequentially))) for z in seqs) = by(hH, xm)
            Hw: H(x) in nset(W) = L.conjD1(q)
            r = L.conjD2(q)
            Hex: any(all(z(n) in D for n in nat) and nlimit(V, z, x, sequentially) for z in seqs) = L.conjD1(r)
            Hf: all(implies(all(z(n) in D for n in nat), implies(nlimit(V, z, x, sequentially), nlimit(W, lambda n: h(z(n)), H(x), sequentially))) for z in seqs) = L.conjD2(r)
    Hm: all(implies(x in nset(V), H(x) in nset(W)) for x in va) = auto(Hw)
    Hx: all(implies(x in nset(V), any(all(z(n) in D for n in nat) and nlimit(V, z, x, sequentially) for z in seqs)) for x in va) = auto(Hex)
    Hl: all(implies(x in nset(V), all(implies(all(z(n) in D for n in nat), implies(nlimit(V, z, x, sequentially), nlimit(W, lambda n: h(z(n)), H(x), sequentially))) for z in seqs)) for x in va) = auto(Hf)
    for x in va:
        for y in va:
            if x in nset(V):
                if y in nset(V):
                    xm: x in nset(V)
                    ym: y in nset(V)
                    am: x + y in nset(V) = L.ns_add(sv, xm, ym)
                    ex_x: any(all(z(n) in D for n in nat) and nlimit(V, z, x, sequentially) for z in seqs) = by(Hx, xm)
                    ex_y: any(all(z(n) in D for n in nat) and nlimit(V, z, y, sequentially) for z in seqs) = by(Hx, ym)
                    z1, h1 = choose(ex_x)
                    z2, h2 = choose(ex_y)
                    d1: all(z1(n) in D for n in nat) = L.conjD1(h1)
                    l1: nlimit(V, z1, x, sequentially) = L.conjD2(h1)
                    d2: all(z2(n) in D for n in nat) = L.conjD1(h2)
                    l2: nlimit(V, z2, y, sequentially) = L.conjD2(h2)
                    for n in nat:
                        a1: z1(n) in D = d1
                        a2: z2(n) in D = d2
                        v1: z1(n) in nset(V) = by(inV, a1)
                        v2: z2(n) in nset(V) = by(inV, a2)
                        dd: z1(n) + z2(n) in D = by(ca, a1, a2)
                        w1_: h(z1(n)) in nset(W) = by(hin, a1)
                        w2_: h(z2(n)) in nset(W) = by(hin, a2)
                        ws: h(z1(n)) + h(z2(n)) in nset(W) = L.ns_add(sw, w1_, w2_)
                        ad: h(z1(n) + z2(n)) == h(z1(n)) + h(z2(n)) = by(hadd, a1, a2)
                    v1s: all(z1(n) in nset(V) for n in nat) = auto(v1)
                    v2s: all(z2(n) in nset(V) for n in nat) = auto(v2)
                    dds: all(z1(n) + z2(n) in D for n in nat) = auto(dd)
                    w1s: all(h(z1(n)) in nset(W) for n in nat) = auto(w1_)
                    w2s: all(h(z2(n)) in nset(W) for n in nat) = auto(w2_)
                    wss: all(h(z1(n)) + h(z2(n)) in nset(W) for n in nat) = auto(ws)
                    ls: nlimit(V, lambda n: z1(n) + z2(n), x + y, sequentially) = banach_nlimit_add(sv, v1s, v2s, xm, ym, l1, l2)
                    fa: all(implies(all(z(n) in D for n in nat), implies(nlimit(V, z, x + y, sequentially), nlimit(W, lambda n: h(z(n)), H(x + y), sequentially))) for z in seqs) = by(Hl, am)
                    Ha: nlimit(W, lambda n: h(z1(n) + z2(n)), H(x + y), sequentially) = by(fa, dds, ls)
                    fx: all(implies(all(z(n) in D for n in nat), implies(nlimit(V, z, x, sequentially), nlimit(W, lambda n: h(z(n)), H(x), sequentially))) for z in seqs) = by(Hl, xm)
                    fy: all(implies(all(z(n) in D for n in nat), implies(nlimit(V, z, y, sequentially), nlimit(W, lambda n: h(z(n)), H(y), sequentially))) for z in seqs) = by(Hl, ym)
                    Hx1: nlimit(W, lambda n: h(z1(n)), H(x), sequentially) = by(fx, d1, l1)
                    Hy1: nlimit(W, lambda n: h(z2(n)), H(y), sequentially) = by(fy, d2, l2)
                    Hwx: H(x) in nset(W) = by(Hm, xm)
                    Hwy: H(y) in nset(W) = by(Hm, ym)
                    Hwa: H(x + y) in nset(W) = by(Hm, am)
                    s1: nlimit(W, lambda n: h(z1(n)) + h(z2(n)), H(x) + H(y), sequentially) = banach_nlimit_add(sw, w1s, w2s, Hwx, Hwy, Hx1, Hy1)
                    ef: (lambda n: h(z1(n) + z2(n))) == (lambda n: h(z1(n)) + h(z2(n))) = L.extension(ad)
                    s2: nlimit(W, lambda n: h(z1(n)) + h(z2(n)), H(x + y), sequentially) = by(ef, Ha)
                    Hss: H(x) + H(y) in nset(W) = L.ns_add(sw, Hwx, Hwy)
                    res: H(x + y) == H(x) + H(y) = banach_nlimit_unique_definite(sw, dw, nt, wss, Hwa, Hss, s2, s1)
    Hadd: all(implies(x in nset(V), implies(y in nset(V), H(x + y) == H(x) + H(y))) for x in va for y in va) = auto(res)
    for c in real:
        for x in va:
            if x in nset(V):
                xm: x in nset(V)
                cm: scale(c, x) in nset(V) = L.ns_scale(sv, xm)
                ex_x: any(all(z(n) in D for n in nat) and nlimit(V, z, x, sequentially) for z in seqs) = by(Hx, xm)
                z1, h1 = choose(ex_x)
                d1: all(z1(n) in D for n in nat) = L.conjD1(h1)
                l1: nlimit(V, z1, x, sequentially) = L.conjD2(h1)
                for n in nat:
                    a1: z1(n) in D = d1
                    v1: z1(n) in nset(V) = by(inV, a1)
                    dd: scale(c, z1(n)) in D = by(cs, a1)
                    w1_: h(z1(n)) in nset(W) = by(hin, a1)
                    ws: scale(c, h(z1(n))) in nset(W) = L.ns_scale(sw, w1_)
                    sc: h(scale(c, z1(n))) == scale(c, h(z1(n))) = by(hsc, a1)
                v1s: all(z1(n) in nset(V) for n in nat) = auto(v1)
                dds: all(scale(c, z1(n)) in D for n in nat) = auto(dd)
                w1s: all(h(z1(n)) in nset(W) for n in nat) = auto(w1_)
                wss: all(scale(c, h(z1(n))) in nset(W) for n in nat) = auto(ws)
                ls: nlimit(V, lambda n: scale(c, z1(n)), scale(c, x), sequentially) = banach_nlimit_scale(sv, v1s, xm, l1)
                fc: all(implies(all(z(n) in D for n in nat), implies(nlimit(V, z, scale(c, x), sequentially), nlimit(W, lambda n: h(z(n)), H(scale(c, x)), sequentially))) for z in seqs) = by(Hl, cm)
                Ha: nlimit(W, lambda n: h(scale(c, z1(n))), H(scale(c, x)), sequentially) = by(fc, dds, ls)
                fx: all(implies(all(z(n) in D for n in nat), implies(nlimit(V, z, x, sequentially), nlimit(W, lambda n: h(z(n)), H(x), sequentially))) for z in seqs) = by(Hl, xm)
                Hx1: nlimit(W, lambda n: h(z1(n)), H(x), sequentially) = by(fx, d1, l1)
                Hwx: H(x) in nset(W) = by(Hm, xm)
                Hwc: H(scale(c, x)) in nset(W) = by(Hm, cm)
                s1: nlimit(W, lambda n: scale(c, h(z1(n))), scale(c, H(x)), sequentially) = banach_nlimit_scale(sw, w1s, Hwx, Hx1)
                ef: (lambda n: h(scale(c, z1(n)))) == (lambda n: scale(c, h(z1(n)))) = L.extension(sc)
                s2: nlimit(W, lambda n: scale(c, h(z1(n))), H(scale(c, x)), sequentially) = by(ef, Ha)
                Hsc_: scale(c, H(x)) in nset(W) = L.ns_scale(sw, Hwx)
                res: H(scale(c, x)) == scale(c, H(x)) = banach_nlimit_unique_definite(sw, dw, nt, wss, Hwc, Hsc_, s2, s1)
    Hsca: all(implies(x in nset(V), H(scale(c, x)) == scale(c, H(x))) for c in real for x in va) = auto(res)
    for x in va:
        if x in D:
            xd: x in D
            xm: x in nset(V) = by(inV, xd)
            for n in nat:
                a1: x in D = xd
                w1_: h(x) in nset(W) = by(hin, xd)
            dds: all(x in D for n in nat) = auto(a1)
            ws: all(h(x) in nset(W) for n in nat) = auto(w1_)
            lx: nlimit(V, Fn[nat, a](lambda n: x), x, sequentially) = banach_nlimit_const(V=V, l=x, net=sequentially)
            fx: all(implies(all(z(n) in D for n in nat), implies(nlimit(V, z, x, sequentially), nlimit(W, lambda n: h(z(n)), H(x), sequentially))) for z in seqs) = by(Hl, xm)
            Hx1: nlimit(W, Fn[nat, b](lambda n: h(x)), H(x), sequentially) = by(fx, dds, lx)
            hw: h(x) in nset(W) = by(hin, xd)
            cl: nlimit(W, Fn[nat, b](lambda n: h(x)), h(x), sequentially) = banach_nlimit_const(V=W, l=h(x), net=sequentially)
            Hwx: H(x) in nset(W) = by(Hm, xm)
            res: H(x) == h(x) = banach_nlimit_unique_definite(sw, dw, nt, ws, Hwx, hw, Hx1, cl)
    Hext: all(implies(x in D, H(x) == h(x)) for x in va) = auto(res)
    for x in va:
        if x in nset(V):
            xm: x in nset(V)
            ex_x: any(all(z(n) in D for n in nat) and nlimit(V, z, x, sequentially) for z in seqs) = by(Hx, xm)
            z1, h1 = choose(ex_x)
            d1: all(z1(n) in D for n in nat) = L.conjD1(h1)
            l1: nlimit(V, z1, x, sequentially) = L.conjD2(h1)
            fx: all(implies(all(z(n) in D for n in nat), implies(nlimit(V, z, x, sequentially), nlimit(W, lambda n: h(z(n)), H(x), sequentially))) for z in seqs) = by(Hl, xm)
            Hx1: nlimit(W, lambda n: h(z1(n)), H(x), sequentially) = by(fx, d1, l1)
            for n in nat:
                a1: z1(n) in D = d1
                v1: z1(n) in nset(V) = by(inV, a1)
                w1_: h(z1(n)) in nset(W) = by(hin, a1)
                c: nnorm(W, h(z1(n))) <= op_norm(Pair(D, nnorm(V)), W, h) * nnorm(V, z1(n)) = by(hbd, a1)
            v1s: all(z1(n) in nset(V) for n in nat) = auto(v1)
            w1s: all(h(z1(n)) in nset(W) for n in nat) = auto(w1_)
            Hwx: H(x) in nset(W) = by(Hm, xm)
            t1: tendsto_real(lambda n: nnorm(W, h(z1(n))), nnorm(W, H(x)), sequentially) = banach_nlimit_norm(sw, w1s, Hwx, Hx1)
            t2: tendsto_real(lambda n: nnorm(V, z1(n)), nnorm(V, x), sequentially) = banach_nlimit_norm(sv, v1s, xm, l1)
            t3: tendsto_real(lambda n: op_norm(Pair(D, nnorm(V)), W, h) * nnorm(V, z1(n)), op_norm(Pair(D, nnorm(V)), W, h) * nnorm(V, x), sequentially) = L.reallim_lmul(t2)
            al: all(implies(0 <= n, nnorm(W, h(z1(n))) <= op_norm(Pair(D, nnorm(V)), W, h) * nnorm(V, z1(n))) for n in nat) = auto(c)
            evx: any(all(implies(K <= n, nnorm(W, h(z1(n))) <= op_norm(Pair(D, nnorm(V)), W, h) * nnorm(V, z1(n))) for n in nat) for K in nat) = by(al, witness=0)
            ev: eventually(lambda n: nnorm(W, h(z1(n))) <= op_norm(Pair(D, nnorm(V)), W, h) * nnorm(V, z1(n)), sequentially) = by(L.eventually_sequentially, evx)
            res: nnorm(W, H(x)) <= op_norm(Pair(D, nnorm(V)), W, h) * nnorm(V, x) = L.reallim_le(t1, t3, nt, ev)
    Hb: all(implies(x in nset(V), nnorm(W, H(x)) <= op_norm(Pair(D, nnorm(V)), W, h) * nnorm(V, x)) for x in va) = auto(res)
    bH: bounded_linear(V, W, H) = L.bl_intro(Hm, Hadd, Hsca, M0, Hb)
    nm: op_norm(V, W, H) <= op_norm(Pair(D, nnorm(V)), W, h) = op_norm_least(V=V, W=W, h=H, b=op_norm(Pair(D, nnorm(V)), W, h))
    j: bounded_linear(V, W, H) and all(implies(x in D, H(x) == h(x)) for x in va) and op_norm(V, W, H) <= op_norm(Pair(D, nnorm(V)), W, h) = L.conjI(bH, L.conjI(Hext, nm))
    return by(j, witness=H)


@theorem(theory="banach_spaces")
def banach_rec_upto(s: "nat ⇒ 'a ⇒ 'a", x0: a, n: nat):
    """A recursion can be solved up to any number."""
    show(any(f(0) == x0 and all(implies(m < n, f(m + 1) == s(m, f(m))) for m in nat) for f in seqs))
    match n:
        case 0:
            c = Fn[nat, a](lambda m: x0)
            c0: c(0) == x0 = auto
            for m in nat:
                z: ~(m < 0) = arith
                st: implies(m < 0, c(m + 1) == s(m, c(m))) = auto(z)
            al: all(implies(m < 0, c(m + 1) == s(m, c(m))) for m in nat) = auto(st)
            j: c(0) == x0 and all(implies(m < 0, c(m + 1) == s(m, c(m))) for m in nat) = L.conjI(c0, al)
            return by(j, witness=c)
        case Suc(k):
            ih = banach_rec_upto(s=s, x0=x0, n=k)
            f, hf = choose(ih)
            f0: f(0) == x0 = L.conjD1(hf)
            fs_: all(implies(m < k, f(m + 1) == s(m, f(m))) for m in nat) = L.conjD2(hf)
            for m in nat:
                if m == k + 1:
                    mm: m == k + 1
                    w1: any((m == k + 1 and y == s(k, f(k))) or (~(m == k + 1) and y == f(m)) for y in va) = by(auto(mm), witness=s(k, f(k)))
                if ~(m == k + 1):
                    nm: ~(m == k + 1)
                    w2: any((m == k + 1 and y == s(k, f(k))) or (~(m == k + 1) and y == f(m)) for y in va) = by(auto(nm), witness=f(m))
                w: any((m == k + 1 and y == s(k, f(k))) or (~(m == k + 1) and y == f(m)) for y in va) = by(taut, w1, w2)
            wa: all(any((m == k + 1 and y == s(k, f(k))) or (~(m == k + 1) and y == f(m)) for y in va) for m in nat) = auto(w)
            sk: any(all((m == k + 1 and g(m) == s(k, f(k))) or (~(m == k + 1) and g(m) == f(m)) for m in nat) for g in seqs) = by(L.skolem_thm, wa)
            g, hg = choose(sk)
            for m in nat:
                if ~(m == k + 1):
                    ne: ~(m == k + 1)
                    q: (m == k + 1 and g(m) == s(k, f(k))) or (~(m == k + 1) and g(m) == f(m)) = hg
                    ev: g(m) == f(m) = by(taut, q, ne)
            keep: all(implies(~(m == k + 1), g(m) == f(m)) for m in nat) = auto(ev)
            rs: k + 1 == k + 1 = auto
            qt: (k + 1 == k + 1 and g(k + 1) == s(k, f(k))) or (~(k + 1 == k + 1) and g(k + 1) == f(k + 1)) = hg
            top_: g(k + 1) == s(k, f(k)) = by(taut, qt, rs)
            z: ~(0 == k + 1) = arith
            g0a: g(0) == f(0) = by(keep, z)
            g0: g(0) == x0 = by(g0a, f0)
            for m in nat:
                if m < k + 1:
                    ml: m < k + 1
                    nm: ~(m == k + 1) = arith(ml)
                    gm: g(m) == f(m) = by(keep, nm)
                    if m == k:
                        mk: m == k
                        e1: g(m + 1) == g(k + 1) = by(mk)
                        e2: s(m, g(m)) == s(k, f(k)) = by(gm, mk)
                        r1: g(m + 1) == s(m, g(m)) = by(e1, top_, e2)
                    if ~(m == k):
                        nk: ~(m == k)
                        lt: m < k = arith(ml, nk)
                        ns: ~(m + 1 == k + 1) = arith(nk)
                        gs: g(m + 1) == f(m + 1) = by(keep, ns)
                        fm: f(m + 1) == s(m, f(m)) = by(fs_, lt)
                        e3: s(m, g(m)) == s(m, f(m)) = by(gm)
                        r2: g(m + 1) == s(m, g(m)) = by(gs, fm, e3)
                    res: g(m + 1) == s(m, g(m)) = by(taut, r1, r2)
            al: all(implies(m < k + 1, g(m + 1) == s(m, g(m))) for m in nat) = auto(res)
            for m in nat:
                if m < k + 1:
                    ml1: m < k + 1
                    ml2: m < k + 1 = arith(ml1)
                    r3: g(m + 1) == s(m, g(m)) = by(al, ml2)
                    sm1: m + 1 == m + 1 = arith
                    st2: g(m + 1) == s(m, g(m)) = by(sm1, r3)
            sk1: k + 1 == k + 1 = arith
            al2: all(implies(m < k + 1, g(m + 1) == s(m, g(m))) for m in nat) = auto(st2)
            j: g(0) == x0 and all(implies(m < k + 1, g(m + 1) == s(m, g(m))) for m in nat) = L.conjI(g0, al2)
            return by(j, witness=g)


@theorem(theory="banach_spaces")
def banach_rec_agree(s: "nat ⇒ 'a ⇒ 'a", f: "nat ⇒ 'a", g: "nat ⇒ 'a", n: nat, p: nat, k: nat):
    """Two solutions of a recursion agree as far as both solve it."""
    f0, fs_, gs = given(f(0) == g(0), all(implies(m < n, f(m + 1) == s(m, f(m))) for m in nat),
                        all(implies(m < p, g(m + 1) == s(m, g(m))) for m in nat))
    show(implies(k <= n, implies(k <= p, f(k) == g(k))))
    match k:
        case 0:
            z: implies(0 <= n, implies(0 <= p, f(0) == g(0))) = auto(f0)
            return z
        case Suc(j):
            ih: implies(j <= n, implies(j <= p, f(j) == g(j))) = banach_rec_agree(s=s, f=f, g=g, n=n, p=p, k=j)
            if j + 1 <= n:
                kn: j + 1 <= n
                if j + 1 <= p:
                    kp: j + 1 <= p
                    jn: j < n = arith(kn)
                    jp: j < p = arith(kp)
                    jn2: j <= n = arith(kn)
                    jp2: j <= p = arith(kp)
                    e: f(j) == g(j) = by(ih, jn2, jp2)
                    a: f(j + 1) == s(j, f(j)) = by(fs_, jn)
                    b: g(j + 1) == s(j, g(j)) = by(gs, jp)
                    c: s(j, f(j)) == s(j, g(j)) = by(e)
                    r: f(j + 1) == g(j + 1) = by(a, b, c)
            z: implies(j + 1 <= n, implies(j + 1 <= p, f(j + 1) == g(j + 1))) = auto(r)
            return z


@theorem(theory="banach_spaces")
def banach_recursion(s: "nat ⇒ 'a ⇒ 'a", x0: a):
    """Recursion on the natural numbers."""
    show(any(x(0) == x0 and all(x(n + 1) == s(n, x(n)) for n in nat) for x in seqs))
    for n in nat:
        ex: any(f(0) == x0 and all(implies(m < n, f(m + 1) == s(m, f(m))) for m in nat) for f in seqs) = banach_rec_upto(s=s, x0=x0, n=n)
    exa: all(any(f(0) == x0 and all(implies(m < n, f(m + 1) == s(m, f(m))) for m in nat) for f in seqs) for n in nat) = auto(ex)
    sk: any(all(F(n)(0) == x0 and all(implies(m < n, F(n)(m + 1) == s(m, F(n)(m))) for m in nat) for n in nat) for F in Fn[nat, Fn[nat, a]]) = by(L.skolem_thm, exa)
    F, hF = choose(sk)
    for n in nat:
        r0: F(n)(n) == F(n)(n) = auto
        ey: any(y == F(n)(n) for y in va) = by(r0, witness=F(n)(n))
    eya: all(any(y == F(n)(n) for y in va) for n in nat) = auto(ey)
    skx: any(all(x(n) == F(n)(n) for n in nat) for x in seqs) = by(L.skolem_thm, eya)
    x, hx = choose(skx)
    for n in nat:
        q: F(n)(0) == x0 and all(implies(m < n, F(n)(m + 1) == s(m, F(n)(m))) for m in nat) = hF
        z: F(n)(0) == x0 = L.conjD1(q)
        st: all(implies(m < n, F(n)(m + 1) == s(m, F(n)(m))) for m in nat) = L.conjD2(q)
    q0: F(0)(0) == x0 and all(implies(m < 0, F(0)(m + 1) == s(m, F(0)(m))) for m in nat) = hF
    z0: F(0)(0) == x0 = L.conjD1(q0)
    x0e: x(0) == F(0)(0) = hx
    x00: x(0) == x0 = by(x0e, z0)
    for n in nat:
        qa: F(n)(0) == x0 and all(implies(m < n, F(n)(m + 1) == s(m, F(n)(m))) for m in nat) = hF
        qb: F(n + 1)(0) == x0 and all(implies(m < n + 1, F(n + 1)(m + 1) == s(m, F(n + 1)(m))) for m in nat) = hF
        za: F(n)(0) == x0 = L.conjD1(qa)
        zb: F(n + 1)(0) == x0 = L.conjD1(qb)
        sa: all(implies(m < n, F(n)(m + 1) == s(m, F(n)(m))) for m in nat) = L.conjD2(qa)
        sb: all(implies(m < n + 1, F(n + 1)(m + 1) == s(m, F(n + 1)(m))) for m in nat) = L.conjD2(qb)
        e0: F(n)(0) == F(n + 1)(0) = by(za, zb)
        le1: n <= n = arith
        le2: n <= n + 1 = arith
        ag: F(n)(n) == F(n + 1)(n) = banach_rec_agree(s=s, f=F(n), g=F(n + 1), n=n, p=n + 1, k=n)
        lt: n < n + 1 = arith
        step: F(n + 1)(n + 1) == s(n, F(n + 1)(n)) = by(sb, lt)
        c: s(n, F(n + 1)(n)) == s(n, F(n)(n)) = by(ag)
        xa: x(n) == F(n)(n) = hx
        xb: x(n + 1) == F(n + 1)(n + 1) = hx
        d: s(n, x(n)) == s(n, F(n)(n)) = by(xa)
        r: x(n + 1) == s(n, x(n)) = by(xb, step, c, d)
    al: all(x(n + 1) == s(n, x(n)) for n in nat) = auto(r)
    j: x(0) == x0 and all(x(n + 1) == s(n, x(n)) for n in nat) = L.conjI(x00, al)
    return by(j, witness=x)


@theorem(theory="banach_spaces")
def banach_add_sub_left(S: Set[a], x: a, z: a):
    """Adding and then subtracting the same vector changes nothing."""
    h = given(is_vset(S))
    show(x + z - x == z)
    return L.vs_cancel(h)


@theorem(theory="banach_spaces")
def banach_double(S: "'b set", p: b, q: b):
    """The difference of a sum and a difference is twice the second vector."""
    h = given(is_vset(S))
    show(p + q - (p + scale(-1, q)) == scale(2, q))
    e1: p + q - (p + scale(-1, q)) == p - p + (q - scale(-1, q)) = L.vs_sub_add4(h)
    e2: p - p == scale(0, p) = L.vs_sub_self(h)
    e3: q - scale(-1, q) == q + scale(-1, scale(-1, q)) = L.vs_minus(h)
    e4: scale(-1, scale(-1, q)) == scale(-1 * -1, q) = L.vs_scale_scale(h)
    n: real(-1) * -1 == 1 = ring
    e5: scale(-1 * -1, q) == scale(1, q) = by(n)
    o: scale(1, q) == q = L.vs_one(h)
    e6: q - scale(-1, q) == q + q = by(e3, e4, e5, o)
    e7: scale(0, p) + (q + q) == q + q = L.vs_zero_add(h)
    e8: scale(1 + 1, q) == scale(1, q) + scale(1, q) = L.vs_scale_add_left(h)
    n2: real(1) + 1 == 2 = ring
    e9: scale(1 + 1, q) == scale(2, q) = by(n2)
    f: scale(2, q) == q + q = by(e8, e9, o)
    g: p + q - (p + scale(-1, q)) == scale(0, p) + (q + q) = by(e1, e2, e6)
    return by(g, e7, f)


@theorem(theory="banach_spaces")
def banach_gliding_step(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", T: "'a ⇒ 'b", x: a, r: real):
    """Near each point a bounded linear map is large somewhere."""
    sv, sw, bl, xm, r0, tp = given(is_semi_nspace(V), is_semi_nspace(W), bounded_linear(V, W, T), x in nset(V), 0 < r, 0 < op_norm(V, W, T))
    show(any(y in nset(V) and nnorm(V, y - x) <= r and 2 / 3 * r * op_norm(V, W, T) <= nnorm(W, T(y)) for y in va))
    vv: is_vset(nset(V)) = L.ns_vset(sv)
    vw: is_vset(nset(W)) = L.ns_vset(sw)
    pm = op_norm_bound(V=V, W=W, h=T)
    qm: 0 <= op_norm(V, W, T) and all(implies(y in nset(V), nnorm(W, T(y)) <= op_norm(V, W, T) * nnorm(V, y)) for y in va) = by(pm, sv, sw, bl)
    mq: all(implies(y in nset(V), nnorm(W, T(y)) <= op_norm(V, W, T) * nnorm(V, y)) for y in va) = L.conjD2(qm)
    c0: 0 <= 2 / 3 * op_norm(V, W, T) = by(linarith, tp)
    if ~any(y in nset(V) and 2 / 3 * op_norm(V, W, T) * nnorm(V, y) < nnorm(W, T(y)) for y in va):
        ne: ~any(y in nset(V) and 2 / 3 * op_norm(V, W, T) * nnorm(V, y) < nnorm(W, T(y)) for y in va)
        for y in va:
            if y in nset(V):
                ym: y in nset(V)
                if 2 / 3 * op_norm(V, W, T) * nnorm(V, y) < nnorm(W, T(y)):
                    lt: 2 / 3 * op_norm(V, W, T) * nnorm(V, y) < nnorm(W, T(y))
                    q: y in nset(V) and 2 / 3 * op_norm(V, W, T) * nnorm(V, y) < nnorm(W, T(y)) = L.conjI(ym, lt)
                    ex1: any(y in nset(V) and 2 / 3 * op_norm(V, W, T) * nnorm(V, y) < nnorm(W, T(y)) for y in va) = by(q, witness=y)
                    bad1: False = by(taut, ne, ex1)
                    c1a: nnorm(W, T(y)) <= 2 / 3 * op_norm(V, W, T) * nnorm(V, y) = auto(bad1)
                if ~(2 / 3 * op_norm(V, W, T) * nnorm(V, y) < nnorm(W, T(y))):
                    nl: ~(2 / 3 * op_norm(V, W, T) * nnorm(V, y) < nnorm(W, T(y)))
                    c1b: nnorm(W, T(y)) <= 2 / 3 * op_norm(V, W, T) * nnorm(V, y) = by(linarith, nl)
                c1: nnorm(W, T(y)) <= 2 / 3 * op_norm(V, W, T) * nnorm(V, y) = by(taut, c1a, c1b)
        al: all(implies(y in nset(V), nnorm(W, T(y)) <= 2 / 3 * op_norm(V, W, T) * nnorm(V, y)) for y in va) = auto(c1)
        le: op_norm(V, W, T) <= 2 / 3 * op_norm(V, W, T) = op_norm_least(V=V, W=W, h=T, b=2 / 3 * op_norm(V, W, T))
        m3: 3 * (2 / 3 * op_norm(V, W, T)) == 2 * op_norm(V, W, T) = ring
        bad: False = by(linarith, le, m3, tp)
    ex: any(y in nset(V) and 2 / 3 * op_norm(V, W, T) * nnorm(V, y) < nnorm(W, T(y)) for y in va) = auto(bad)
    y, hy = choose(ex)
    ym: y in nset(V) = L.conjD1(hy)
    big: 2 / 3 * op_norm(V, W, T) * nnorm(V, y) < nnorm(W, T(y)) = L.conjD2(hy)
    n0: 0 <= nnorm(V, y) = L.ns_nonneg(sv, ym)
    if nnorm(V, y) == 0:
        z: nnorm(V, y) == 0
        c1: nnorm(W, T(y)) <= op_norm(V, W, T) * nnorm(V, y) = by(mq, ym)
        z1: op_norm(V, W, T) * nnorm(V, y) == op_norm(V, W, T) * 0 = by(z)
        z2: op_norm(V, W, T) * 0 == 0 = ring
        z3: 2 / 3 * op_norm(V, W, T) * nnorm(V, y) == 2 / 3 * op_norm(V, W, T) * 0 = by(z)
        z4: 2 / 3 * op_norm(V, W, T) * 0 == 0 = ring
        bad2: False = by(linarith, big, c1, z1, z2, z3, z4)
    nz: ~(nnorm(V, y) == 0) = auto(bad2)
    yp: 0 < nnorm(V, y) = by(linarith, n0, nz)
    kp: 0 < r / nnorm(V, y) = L.real_lt_div(r0, yp)
    ky: nnorm(V, y) * (r / nnorm(V, y)) == r = L.real_div_lmul(nz)
    k0: 0 <= r / nnorm(V, y) = by(linarith, kp)
    ka: abs(r / nnorm(V, y)) == r / nnorm(V, y) = L.real_abs_pos_eq(k0)
    zm: scale(r / nnorm(V, y), y) in nset(V) = L.ns_scale(sv, ym)
    zn: nnorm(V, scale(r / nnorm(V, y), y)) == abs(r / nnorm(V, y)) * nnorm(V, y) = L.ns_scale_norm(sv, ym)
    cm: r / nnorm(V, y) * nnorm(V, y) == nnorm(V, y) * (r / nnorm(V, y)) = ring
    zr: nnorm(V, scale(r / nnorm(V, y), y)) == r = by(zn, ka, cm, ky)
    ty: T(y) in nset(W) = L.bl_in(bl, ym)
    tz: T(scale(r / nnorm(V, y), y)) == scale(r / nnorm(V, y), T(y)) = L.bl_map_scale(bl, ym)
    tzm: T(scale(r / nnorm(V, y), y)) in nset(W) = L.bl_in(bl, zm)
    tzn: nnorm(W, scale(r / nnorm(V, y), T(y))) == abs(r / nnorm(V, y)) * nnorm(W, T(y)) = L.ns_scale_norm(sw, ty)
    tzn2: nnorm(W, T(scale(r / nnorm(V, y), y))) == r / nnorm(V, y) * nnorm(W, T(y)) = by(tz, tzn, ka)
    d0: 0 < nnorm(W, T(y)) - 2 / 3 * op_norm(V, W, T) * nnorm(V, y) = by(linarith, big)
    dm: 0 < r / nnorm(V, y) * (nnorm(W, T(y)) - 2 / 3 * op_norm(V, W, T) * nnorm(V, y)) = L.real_lt_mul(kp, d0)
    dr: r / nnorm(V, y) * (nnorm(W, T(y)) - 2 / 3 * op_norm(V, W, T) * nnorm(V, y)) == r / nnorm(V, y) * nnorm(W, T(y)) - r / nnorm(V, y) * (2 / 3 * op_norm(V, W, T) * nnorm(V, y)) = ring
    bg2: r / nnorm(V, y) * (2 / 3 * op_norm(V, W, T) * nnorm(V, y)) < r / nnorm(V, y) * nnorm(W, T(y)) = by(linarith, dm, dr)
    rw: r / nnorm(V, y) * (2 / 3 * op_norm(V, W, T) * nnorm(V, y)) == 2 / 3 * op_norm(V, W, T) * (nnorm(V, y) * (r / nnorm(V, y))) = ring
    rw2: 2 / 3 * op_norm(V, W, T) * (nnorm(V, y) * (r / nnorm(V, y))) == 2 / 3 * op_norm(V, W, T) * r = by(ky)
    rw3: 2 / 3 * r * op_norm(V, W, T) == 2 / 3 * op_norm(V, W, T) * r = ring
    low: 2 / 3 * r * op_norm(V, W, T) <= nnorm(W, T(scale(r / nnorm(V, y), y))) = by(linarith, bg2, rw, rw2, rw3, tzn2)
    mz: scale(real(-1), scale(r / nnorm(V, y), y)) in nset(V) = L.ns_scale(sv, zm)
    m1: x + scale(r / nnorm(V, y), y) in nset(V) = L.ns_add(sv, xm, zm)
    m2: x + scale(real(-1), scale(r / nnorm(V, y), y)) in nset(V) = L.ns_add(sv, xm, mz)
    d1: x + scale(r / nnorm(V, y), y) - x == scale(r / nnorm(V, y), y) = banach_add_sub_left(S=nset(V), x=x, z=scale(r / nnorm(V, y), y))
    d2: x + scale(real(-1), scale(r / nnorm(V, y), y)) - x == scale(real(-1), scale(r / nnorm(V, y), y)) = banach_add_sub_left(S=nset(V), x=x, z=scale(real(-1), scale(r / nnorm(V, y), y)))
    n1: nnorm(V, x + scale(r / nnorm(V, y), y) - x) == r = by(d1, zr)
    am: abs(real(-1)) == 1 = auto
    n2a: nnorm(V, scale(real(-1), scale(r / nnorm(V, y), y))) == abs(real(-1)) * nnorm(V, scale(r / nnorm(V, y), y)) = L.ns_scale_norm(sv, zm)
    n2b: nnorm(V, scale(real(-1), scale(r / nnorm(V, y), y))) == r = by(auto, n2a, zr, am)
    n2: nnorm(V, x + scale(real(-1), scale(r / nnorm(V, y), y)) - x) == r = by(d2, n2b)
    tx: T(x) in nset(W) = L.bl_in(bl, xm)
    a1: T(x + scale(r / nnorm(V, y), y)) == T(x) + T(scale(r / nnorm(V, y), y)) = L.bl_map_add(bl, xm, zm)
    a2: T(x + scale(real(-1), scale(r / nnorm(V, y), y))) == T(x) + T(scale(real(-1), scale(r / nnorm(V, y), y))) = L.bl_map_add(bl, xm, mz)
    a3: T(scale(real(-1), scale(r / nnorm(V, y), y))) == scale(real(-1), T(scale(r / nnorm(V, y), y))) = L.bl_map_scale(bl, zm)
    mu: scale(real(-1), T(scale(r / nnorm(V, y), y))) in nset(W) = L.ns_scale(sw, tzm)
    dif: T(x) + T(scale(r / nnorm(V, y), y)) - (T(x) + scale(real(-1), T(scale(r / nnorm(V, y), y)))) == scale(2, T(scale(r / nnorm(V, y), y))) = banach_double(S=nset(W), p=T(x), q=T(scale(r / nnorm(V, y), y)))
    s2: abs(real(2)) == 2 = auto
    n2u: nnorm(W, scale(2, T(scale(r / nnorm(V, y), y)))) == abs(real(2)) * nnorm(W, T(scale(r / nnorm(V, y), y))) = L.ns_scale_norm(sw, tzm)
    t1m: T(x + scale(r / nnorm(V, y), y)) in nset(W) = L.bl_in(bl, m1)
    t2m: T(x + scale(real(-1), scale(r / nnorm(V, y), y))) in nset(W) = L.bl_in(bl, m2)
    z0m: scale(0, T(x)) in nset(W) = L.ns_zero_in(sw)
    tri: nnorm(W, T(x + scale(r / nnorm(V, y), y)) - T(x + scale(real(-1), scale(r / nnorm(V, y), y)))) <= nnorm(W, T(x + scale(r / nnorm(V, y), y)) - scale(0, T(x))) + nnorm(W, scale(0, T(x)) - T(x + scale(real(-1), scale(r / nnorm(V, y), y)))) = banach_dist_tri(sw, t1m, z0m, t2m)
    s1: T(x + scale(r / nnorm(V, y), y)) - scale(0, T(x)) == T(x + scale(r / nnorm(V, y), y)) = banach_sub_zero(sw)
    sw3: nnorm(W, scale(0, T(x)) - T(x + scale(real(-1), scale(r / nnorm(V, y), y)))) == nnorm(W, T(x + scale(real(-1), scale(r / nnorm(V, y), y))) - scale(0, T(x))) = L.vs_norm_swap(sw, z0m, t2m)
    s4: T(x + scale(real(-1), scale(r / nnorm(V, y), y))) - scale(0, T(x)) == T(x + scale(real(-1), scale(r / nnorm(V, y), y))) = banach_sub_zero(sw)
    p1: nnorm(W, T(x + scale(r / nnorm(V, y), y)) - scale(0, T(x))) == nnorm(W, T(x + scale(r / nnorm(V, y), y))) = by(s1)
    p2: nnorm(W, T(x + scale(real(-1), scale(r / nnorm(V, y), y))) - scale(0, T(x))) == nnorm(W, T(x + scale(real(-1), scale(r / nnorm(V, y), y)))) = by(s4)
    lhs: T(x + scale(r / nnorm(V, y), y)) - T(x + scale(real(-1), scale(r / nnorm(V, y), y))) == scale(2, T(scale(r / nnorm(V, y), y))) = by(a1, a2, a3, dif)
    p3: nnorm(W, T(x + scale(r / nnorm(V, y), y)) - T(x + scale(real(-1), scale(r / nnorm(V, y), y)))) == 2 * nnorm(W, T(scale(r / nnorm(V, y), y))) = by(lhs, n2u, s2)
    sum2: 2 * nnorm(W, T(scale(r / nnorm(V, y), y))) <= nnorm(W, T(x + scale(r / nnorm(V, y), y))) + nnorm(W, T(x + scale(real(-1), scale(r / nnorm(V, y), y)))) = by(linarith, tri, p3, sw3, p1, p2)
    if 2 / 3 * r * op_norm(V, W, T) <= nnorm(W, T(x + scale(r / nnorm(V, y), y))):
        h1: 2 / 3 * r * op_norm(V, W, T) <= nnorm(W, T(x + scale(r / nnorm(V, y), y)))
        le1: nnorm(V, x + scale(r / nnorm(V, y), y) - x) <= r = by(linarith, n1)
        j1: x + scale(r / nnorm(V, y), y) in nset(V) and nnorm(V, x + scale(r / nnorm(V, y), y) - x) <= r and 2 / 3 * r * op_norm(V, W, T) <= nnorm(W, T(x + scale(r / nnorm(V, y), y))) = L.conjI(m1, L.conjI(le1, h1))
        g1: any(v in nset(V) and nnorm(V, v - x) <= r and 2 / 3 * r * op_norm(V, W, T) <= nnorm(W, T(v)) for v in va) = by(j1, witness=x + scale(r / nnorm(V, y), y))
    if ~(2 / 3 * r * op_norm(V, W, T) <= nnorm(W, T(x + scale(r / nnorm(V, y), y)))):
        h0: ~(2 / 3 * r * op_norm(V, W, T) <= nnorm(W, T(x + scale(r / nnorm(V, y), y))))
        h2: 2 / 3 * r * op_norm(V, W, T) <= nnorm(W, T(x + scale(real(-1), scale(r / nnorm(V, y), y)))) = by(linarith, h0, sum2, low)
        le2: nnorm(V, x + scale(real(-1), scale(r / nnorm(V, y), y)) - x) <= r = by(linarith, n2)
        j2: x + scale(real(-1), scale(r / nnorm(V, y), y)) in nset(V) and nnorm(V, x + scale(real(-1), scale(r / nnorm(V, y), y)) - x) <= r and 2 / 3 * r * op_norm(V, W, T) <= nnorm(W, T(x + scale(real(-1), scale(r / nnorm(V, y), y)))) = L.conjI(m2, L.conjI(le2, h2))
        g2: any(v in nset(V) and nnorm(V, v - x) <= r and 2 / 3 * r * op_norm(V, W, T) <= nnorm(W, T(v)) for v in va) = by(j2, witness=x + scale(real(-1), scale(r / nnorm(V, y), y)))
    return by(taut, g1, g2)


@theorem(theory="banach_spaces")
def banach_seq_in(S: "'a set", s: "nat ⇒ 'a ⇒ 'a", x: "nat ⇒ 'a", n: nat):
    """A recursion that preserves a set stays in it."""
    h0, rec, cl = given(x(0) in S, all(x(m + 1) == s(m, x(m)) for m in nat),
                        all(implies(y in S, s(m, y) in S) for m in nat for y in va))
    show(x(n) in S)
    match n:
        case 0:
            return h0
        case Suc(k):
            ih: x(k) in S = banach_seq_in(S=S, s=s, x=x, n=k)
            a: s(k, x(k)) in S = by(cl, ih)
            b: x(k + 1) == s(k, x(k)) = rec
            return by(b, a)


@theorem(theory="banach_spaces")
def banach_third_powers(n: nat):
    """The powers of a third are positive and divide by 3."""
    show(0 < power(real(1) / 3, n) and power(real(1) / 3, n + 1) == power(real(1) / 3, n) / 3)
    third: 0 < real(1) / 3 = linarith
    p: 0 < power(real(1) / 3, n) = L.real_pow_lt(third)
    sm: n + 1 == Suc(n) = arith
    q: power(real(1) / 3, Suc(n)) == real(1) / 3 * power(real(1) / 3, n) = L.real_nat_power_def_2
    q2: power(real(1) / 3, n + 1) == power(real(1) / 3, Suc(n)) = by(sm)
    r: power(real(1) / 3, n + 1) == power(real(1) / 3, n) / 3 = by(linarith, q, q2)
    return L.conjI(p, r)


@theorem(theory="banach_spaces")
def banach_geom_steps(V: "('a set, 'a ⇒ real) prod", x: "nat ⇒ 'a", n: nat, k: nat):
    """A sequence with geometric steps stays close to each of its terms."""
    sv, xm, st = given(is_semi_nspace(V), all(x(m) in nset(V) for m in nat), all(nnorm(V, x(m + 1) - x(m)) <= power(real(1) / 3, m) for m in nat))
    show(nnorm(V, x(n + k) - x(n)) <= 3 / 2 * (power(real(1) / 3, n) - power(real(1) / 3, n + k)))
    match k:
        case 0:
            e: n + 0 == n = arith
            rf: x(n) == x(n) = auto
            z: nnorm(V, x(n) - x(n)) == 0 = L.ns_norm_diff_zero(sv, rf)
            e1: nnorm(V, x(n + 0) - x(n)) == 0 = by(z, e)
            e2: power(real(1) / 3, n + 0) == power(real(1) / 3, n) = by(e)
            return by(linarith, e1, e2)
        case Suc(j):
            ih: nnorm(V, x(n + j) - x(n)) <= 3 / 2 * (power(real(1) / 3, n) - power(real(1) / 3, n + j)) = banach_geom_steps(V=V, x=x, n=n, k=j)
            a: x(n + (j + 1)) in nset(V) = xm
            b: x(n + j) in nset(V) = xm
            c: x(n) in nset(V) = xm
            t: nnorm(V, x(n + (j + 1)) - x(n)) <= nnorm(V, x(n + (j + 1)) - x(n + j)) + nnorm(V, x(n + j) - x(n)) = banach_dist_tri(sv, a, b, c)
            sm: n + (j + 1) == n + j + 1 = arith
            s1: nnorm(V, x(n + j + 1) - x(n + j)) <= power(real(1) / 3, n + j) = st
            s2: nnorm(V, x(n + (j + 1)) - x(n + j)) == nnorm(V, x(n + j + 1) - x(n + j)) = by(sm)
            tp = banach_third_powers(n=n + j)
            p: power(real(1) / 3, n + j + 1) == power(real(1) / 3, n + j) / 3 = L.conjD2(tp)
            p2: power(real(1) / 3, n + (j + 1)) == power(real(1) / 3, n + j + 1) = by(sm)
            return by(linarith, t, s1, s2, ih, p, p2)


@theorem(theory="banach_spaces")
def banach_le_epsilon(a: real, b: real):
    """A number at most another plus every positive number is at most the other."""
    h = given(all(implies(0 < e, a <= b + e) for e in real))
    show(a <= b)
    if ~(a <= b):
        nl: ~(a <= b)
        gap: 0 < (a - b) / 2 = by(linarith, nl)
        c: a <= b + (a - b) / 2 = by(h, gap)
        bad: False = by(linarith, c, nl)
    return auto(bad)


@theorem(theory="banach_spaces")
def uniform_boundedness(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", F: "('a ⇒ 'b) set"):
    """The uniform boundedness principle (Banach and Steinhaus): pointwise bounded operators on a Banach space have bounded norms."""
    bv, sw, bl, pb = given(is_semi_banach(V), is_semi_nspace(W), all(implies(h in F, bounded_linear(V, W, h)) for h in maps),
                           all(implies(x in nset(V), any(all(implies(h in F, nnorm(W, h(x)) <= C) for h in maps) for C in real)) for x in va))
    show(any(all(implies(h in F, op_norm(V, W, h) <= M) for h in maps) for M in real))
    pv: is_semi_nspace(V) and all(implies(ncauchy(V, w0), any(l in nset(V) and nlimit(V, w0, l, sequentially) for l in va)) for w0 in seqs) = by(L.is_semi_banach_def, bv)
    sv: is_semi_nspace(V) = L.conjD1(pv)
    cv: all(implies(ncauchy(V, w0), any(l in nset(V) and nlimit(V, w0, l, sequentially) for l in va)) for w0 in seqs) = L.conjD2(pv)
    vv: is_vset(nset(V)) = L.ns_vset(sv)
    if ~any(all(implies(h in F, op_norm(V, W, h) <= M) for h in maps) for M in real):
        no: ~any(all(implies(h in F, op_norm(V, W, h) <= M) for h in maps) for M in real)
        for n in nat:
            if ~any(h in F and power(real(4), n) < op_norm(V, W, h) for h in maps):
                nh: ~any(h in F and power(real(4), n) < op_norm(V, W, h) for h in maps)
                for h in maps:
                    if h in F:
                        hf: h in F
                        if power(real(4), n) < op_norm(V, W, h):
                            lt: power(real(4), n) < op_norm(V, W, h)
                            q: h in F and power(real(4), n) < op_norm(V, W, h) = L.conjI(hf, lt)
                            ex1: any(g in F and power(real(4), n) < op_norm(V, W, g) for g in maps) = by(q, witness=h)
                            bad1: False = by(taut, nh, ex1)
                            c1a: op_norm(V, W, h) <= power(real(4), n) = auto(bad1)
                        if ~(power(real(4), n) < op_norm(V, W, h)):
                            nl: ~(power(real(4), n) < op_norm(V, W, h))
                            c1b: op_norm(V, W, h) <= power(real(4), n) = by(linarith, nl)
                        c1: op_norm(V, W, h) <= power(real(4), n) = by(taut, c1a, c1b)
                al: all(implies(h in F, op_norm(V, W, h) <= power(real(4), n)) for h in maps) = auto(c1)
                ex2: any(all(implies(h in F, op_norm(V, W, h) <= M) for h in maps) for M in real) = by(al, witness=power(real(4), n))
                bad2: False = by(taut, no, ex2)
            exn: any(h in F and power(real(4), n) < op_norm(V, W, h) for h in maps) = auto(bad2)
        exa: all(any(h in F and power(real(4), n) < op_norm(V, W, h) for h in maps) for n in nat) = auto(exn)
        skT: any(all(T(n) in F and power(real(4), n) < op_norm(V, W, T(n)) for n in nat) for T in opseqs) = by(L.skolem_thm, exa)
        T, hT = choose(skT)
        for n in nat:
            q: T(n) in F and power(real(4), n) < op_norm(V, W, T(n)) = hT
            tf: T(n) in F = L.conjD1(q)
            tl: power(real(4), n) < op_norm(V, W, T(n)) = L.conjD2(q)
            tb: bounded_linear(V, W, T(n)) = by(bl, tf)
            four: 0 < real(4) = linarith
            p4: 0 < power(real(4), n) = L.real_pow_lt(four)
            tpos: 0 < op_norm(V, W, T(n)) = by(linarith, p4, tl)
        Tf: all(T(n) in F for n in nat) = auto(tf)
        Tl: all(power(real(4), n) < op_norm(V, W, T(n)) for n in nat) = auto(tl)
        Tb: all(bounded_linear(V, W, T(n)) for n in nat) = auto(tb)
        Tp: all(0 < op_norm(V, W, T(n)) for n in nat) = auto(tpos)
        for n in nat:
            tp3 = banach_third_powers(n=n)
            rp: 0 < power(real(1) / 3, n) = L.conjD1(tp3)
            b1: bounded_linear(V, W, T(n)) = Tb
            p1: 0 < op_norm(V, W, T(n)) = Tp
            for x in va:
                if x in nset(V):
                    xm: x in nset(V)
                    gs: any(y in nset(V) and nnorm(V, y - x) <= power(real(1) / 3, n) and 2 / 3 * power(real(1) / 3, n) * op_norm(V, W, T(n)) <= nnorm(W, T(n)(y)) for y in va) = banach_gliding_step(V=V, W=W, T=T(n), x=x, r=power(real(1) / 3, n))
                    y, hy = choose(gs)
                    w1: any(implies(x in nset(V), z in nset(V) and nnorm(V, z - x) <= power(real(1) / 3, n) and 2 / 3 * power(real(1) / 3, n) * op_norm(V, W, T(n)) <= nnorm(W, T(n)(z))) for z in va) = by(auto(hy), witness=y)
                if ~(x in nset(V)):
                    nx: ~(x in nset(V))
                    im0: implies(x in nset(V), x in nset(V) and nnorm(V, x - x) <= power(real(1) / 3, n) and 2 / 3 * power(real(1) / 3, n) * op_norm(V, W, T(n)) <= nnorm(W, T(n)(x))) = auto(nx)
                    w2: any(implies(x in nset(V), z in nset(V) and nnorm(V, z - x) <= power(real(1) / 3, n) and 2 / 3 * power(real(1) / 3, n) * op_norm(V, W, T(n)) <= nnorm(W, T(n)(z))) for z in va) = by(im0, witness=x)
                w3: any(implies(x in nset(V), z in nset(V) and nnorm(V, z - x) <= power(real(1) / 3, n) and 2 / 3 * power(real(1) / 3, n) * op_norm(V, W, T(n)) <= nnorm(W, T(n)(z))) for z in va) = by(taut, w1, w2)
            exx: all(any(implies(x in nset(V), z in nset(V) and nnorm(V, z - x) <= power(real(1) / 3, n) and 2 / 3 * power(real(1) / 3, n) * op_norm(V, W, T(n)) <= nnorm(W, T(n)(z))) for z in va) for x in va) = auto(w3)
            sg: any(all(implies(x in nset(V), g(x) in nset(V) and nnorm(V, g(x) - x) <= power(real(1) / 3, n) and 2 / 3 * power(real(1) / 3, n) * op_norm(V, W, T(n)) <= nnorm(W, T(n)(g(x)))) for x in va) for g in Fn[a, a]) = by(L.skolem_thm, exx)
        sga: all(any(all(implies(x in nset(V), g(x) in nset(V) and nnorm(V, g(x) - x) <= power(real(1) / 3, n) and 2 / 3 * power(real(1) / 3, n) * op_norm(V, W, T(n)) <= nnorm(W, T(n)(g(x)))) for x in va) for g in Fn[a, a]) for n in nat) = auto(sg)
        ss: any(all(all(implies(x in nset(V), s(n)(x) in nset(V) and nnorm(V, s(n)(x) - x) <= power(real(1) / 3, n) and 2 / 3 * power(real(1) / 3, n) * op_norm(V, W, T(n)) <= nnorm(W, T(n)(s(n)(x)))) for x in va) for n in nat) for s in Fn[nat, Fn[a, a]]) = by(L.skolem_thm, sga)
        s, hs = choose(ss)
        ne: any(e0 in nset(V) for e0 in va) = L.vs_nonempty(vv)
        e0, he0 = choose(ne)
        z0m: scale(0, e0) in nset(V) = L.ns_zero_in(sv)
        rc: any(x(0) == scale(0, e0) and all(x(n + 1) == s(n, x(n)) for n in nat) for x in seqs) = banach_recursion(s=s, x0=scale(0, e0))
        x, hx = choose(rc)
        x0: x(0) == scale(0, e0) = L.conjD1(hx)
        xr: all(x(n + 1) == s(n, x(n)) for n in nat) = L.conjD2(hx)
        x0m: x(0) in nset(V) = by(x0, z0m)
        for m in nat:
            for y in va:
                if y in nset(V):
                    ym: y in nset(V)
                    qs: s(m)(y) in nset(V) and nnorm(V, s(m)(y) - y) <= power(real(1) / 3, m) and 2 / 3 * power(real(1) / 3, m) * op_norm(V, W, T(m)) <= nnorm(W, T(m)(s(m)(y))) = by(hs, ym)
                    cl1: s(m, y) in nset(V) = L.conjD1(qs)
        clo: all(implies(y in nset(V), s(m, y) in nset(V)) for m in nat for y in va) = auto(cl1)
        for n in nat:
            mx0: x(n) in nset(V) = banach_seq_in(S=nset(V), s=s, x=x, n=n)
        xm_: all(x(n) in nset(V) for n in nat) = auto(mx0)
        for n in nat:
            xn: x(n) in nset(V) = xm_
            qs: s(n)(x(n)) in nset(V) and nnorm(V, s(n)(x(n)) - x(n)) <= power(real(1) / 3, n) and 2 / 3 * power(real(1) / 3, n) * op_norm(V, W, T(n)) <= nnorm(W, T(n)(s(n)(x(n)))) = by(hs, xn)
            qr: x(n + 1) == s(n, x(n)) = xr
            st1: nnorm(V, s(n)(x(n)) - x(n)) <= power(real(1) / 3, n) = L.conjD1(L.conjD2(qs))
            lg1: 2 / 3 * power(real(1) / 3, n) * op_norm(V, W, T(n)) <= nnorm(W, T(n)(s(n)(x(n)))) = L.conjD2(L.conjD2(qs))
            st: nnorm(V, x(n + 1) - x(n)) <= power(real(1) / 3, n) = by(qr, st1)
            lg: 2 / 3 * power(real(1) / 3, n) * op_norm(V, W, T(n)) <= nnorm(W, T(n)(x(n + 1))) = by(qr, lg1)
        steps: all(nnorm(V, x(n + 1) - x(n)) <= power(real(1) / 3, n) for n in nat) = auto(st)
        large: all(2 / 3 * power(real(1) / 3, n) * op_norm(V, W, T(n)) <= nnorm(W, T(n)(x(n + 1))) for n in nat) = auto(lg)
        for n in nat:
            for i in nat:
                if n <= i:
                    ni: n <= i
                    e: n + (i - n) == i = arith(ni)
                    g: nnorm(V, x(n + (i - n)) - x(n)) <= 3 / 2 * (power(real(1) / 3, n) - power(real(1) / 3, n + (i - n))) = banach_geom_steps(V=V, x=x, n=n, k=i - n)
                    tpi = banach_third_powers(n=i)
                    ip: 0 < power(real(1) / 3, i) = L.conjD1(tpi)
                    e1: nnorm(V, x(n + (i - n)) - x(n)) == nnorm(V, x(i) - x(n)) = by(e)
                    e2: power(real(1) / 3, n + (i - n)) == power(real(1) / 3, i) = by(e)
                    close: nnorm(V, x(i) - x(n)) <= 3 / 2 * power(real(1) / 3, n) = by(linarith, g, e1, e2, ip)
        near: all(all(implies(n <= i, nnorm(V, x(i) - x(n)) <= 3 / 2 * power(real(1) / 3, n)) for i in nat) for n in nat) = auto(close)
        for e in real:
            if 0 < e:
                ep: 0 < e
                e3: 0 < e / 3 = by(linarith, ep)
                lt1: real(1) / 3 < 1 = linarith
                ar: any(power(real(1) / 3, N) < e / 3 for N in nat) = L.real_arch_pow_inv(e3, lt1)
                N, hN = choose(ar)
                for i in nat:
                    for j in nat:
                        if N <= i:
                            iN: N <= i
                            if N <= j:
                                jN: N <= j
                                a: x(i) in nset(V) = xm_
                                b: x(j) in nset(V) = xm_
                                c: x(N) in nset(V) = xm_
                                t: nnorm(V, x(i) - x(j)) <= nnorm(V, x(i) - x(N)) + nnorm(V, x(N) - x(j)) = banach_dist_tri(sv, a, c, b)
                                sw1: nnorm(V, x(N) - x(j)) == nnorm(V, x(j) - x(N)) = L.vs_norm_swap(sv, c, b)
                                c1: nnorm(V, x(i) - x(N)) <= 3 / 2 * power(real(1) / 3, N) = by(near, iN)
                                c2: nnorm(V, x(j) - x(N)) <= 3 / 2 * power(real(1) / 3, N) = by(near, jN)
                                fin: nnorm(V, x(i) - x(j)) < e = by(linarith, t, sw1, c1, c2, hN)
                w: any(all(all(implies(N <= i, implies(N <= j, nnorm(V, x(i) - x(j)) < e)) for j in nat) for i in nat) for N in nat) = by(witness=N)
        cc: all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(V, x(i) - x(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = auto(w)
        both: all(x(n) in nset(V) for n in nat) and all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(V, x(i) - x(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = L.conjI(xm_, cc)
        cux: ncauchy(V, x) = by(L.ncauchy_def, both)
        lim: any(l in nset(V) and nlimit(V, x, l, sequentially) for l in va) = by(cv, cux)
        l, hl = choose(lim)
        lv: l in nset(V) = L.conjD1(hl)
        ll: nlimit(V, x, l, sequentially) = L.conjD2(hl)
        nls = banach_nlimit_sequentially(sv, xm_, lv)
        lq: all(implies(0 < e, any(all(implies(N <= n, nnorm(V, x(n) - l) < e) for n in nat) for N in nat)) for e in real) = by(nls, ll)
        for n in nat:
            tp3 = banach_third_powers(n=n)
            rp: 0 < power(real(1) / 3, n) = L.conjD1(tp3)
            nxt: power(real(1) / 3, n + 1) == power(real(1) / 3, n) / 3 = L.conjD2(tp3)
            x1: x(n + 1) in nset(V) = xm_
            d1: x(n + 1) - l in nset(V) = L.ns_sub(sv, x1, lv)
            for e in real:
                if 0 < e:
                    ep: 0 < e
                    ex3: any(all(implies(N <= m, nnorm(V, x(m) - l) < e) for m in nat) for N in nat) = by(lq, ep)
                    N, hN = choose(ex3)
                    m1: N <= N + (n + 1) = arith
                    m2: n + 1 <= N + (n + 1) = arith
                    xm1: x(N + (n + 1)) in nset(V) = xm_
                    a: nnorm(V, x(N + (n + 1)) - l) < e = by(hN, m1)
                    b: nnorm(V, x(N + (n + 1)) - x(n + 1)) <= 3 / 2 * power(real(1) / 3, n + 1) = by(near, m2)
                    t: nnorm(V, x(n + 1) - l) <= nnorm(V, x(n + 1) - x(N + (n + 1))) + nnorm(V, x(N + (n + 1)) - l) = banach_dist_tri(sv, x1, xm1, lv)
                    sw1: nnorm(V, x(n + 1) - x(N + (n + 1))) == nnorm(V, x(N + (n + 1)) - x(n + 1)) = L.vs_norm_swap(sv, x1, xm1)
                    le: nnorm(V, x(n + 1) - l) <= 3 / 2 * power(real(1) / 3, n + 1) + e = by(linarith, t, sw1, a, b)
            all_e: all(implies(0 < e, nnorm(V, x(n + 1) - l) <= 3 / 2 * power(real(1) / 3, n + 1) + e) for e in real) = auto(le)
            tail: nnorm(V, x(n + 1) - l) <= 3 / 2 * power(real(1) / 3, n + 1) = banach_le_epsilon(a=nnorm(V, x(n + 1) - l), b=3 / 2 * power(real(1) / 3, n + 1))
            b1: bounded_linear(V, W, T(n)) = Tb
            tp1: 0 < op_norm(V, W, T(n)) = Tp
            o0: 0 <= op_norm(V, W, T(n)) = by(linarith, tp1)
            obn = op_norm_bound(V=V, W=W, h=T(n))
            oq: 0 <= op_norm(V, W, T(n)) and all(implies(y in nset(V), nnorm(W, T(n)(y)) <= op_norm(V, W, T(n)) * nnorm(V, y)) for y in va) = by(obn, sv, sw, b1)
            oa: all(implies(y in nset(V), nnorm(W, T(n)(y)) <= op_norm(V, W, T(n)) * nnorm(V, y)) for y in va) = L.conjD2(oq)
            small: nnorm(W, T(n)(x(n + 1) - l)) <= op_norm(V, W, T(n)) * nnorm(V, x(n + 1) - l) = by(oa, d1)
            bs: T(n)(x(n + 1) - l) == T(n)(x(n + 1)) - T(n)(l) = L.bl_sub(sv, sw, b1, x1, lv)
            sm: nnorm(W, T(n)(x(n + 1) - l)) == nnorm(W, T(n)(x(n + 1)) - T(n)(l)) = by(bs)
            w1: T(n)(x(n + 1)) in nset(W) = L.bl_in(b1, x1)
            w2: T(n)(l) in nset(W) = L.bl_in(b1, lv)
            w3: scale(0, T(n)(l)) in nset(W) = L.ns_zero_in(sw)
            tr: nnorm(W, T(n)(x(n + 1)) - scale(0, T(n)(l))) <= nnorm(W, T(n)(x(n + 1)) - T(n)(l)) + nnorm(W, T(n)(l) - scale(0, T(n)(l))) = banach_dist_tri(sw, w1, w2, w3)
            sz1: T(n)(x(n + 1)) - scale(0, T(n)(l)) == T(n)(x(n + 1)) = banach_sub_zero(sw)
            sz2: T(n)(l) - scale(0, T(n)(l)) == T(n)(l) = banach_sub_zero(sw)
            n1: nnorm(W, T(n)(x(n + 1)) - scale(0, T(n)(l))) == nnorm(W, T(n)(x(n + 1))) = by(sz1)
            n2: nnorm(W, T(n)(l) - scale(0, T(n)(l))) == nnorm(W, T(n)(l)) = by(sz2)
            m3: op_norm(V, W, T(n)) * nnorm(V, x(n + 1) - l) <= op_norm(V, W, T(n)) * (3 / 2 * power(real(1) / 3, n + 1)) = L.real_le_lmul(o0, tail)
            r3: op_norm(V, W, T(n)) * (3 / 2 * power(real(1) / 3, n + 1)) == op_norm(V, W, T(n)) * (3 / 2 * (power(real(1) / 3, n) / 3)) = by(nxt)
            r4: op_norm(V, W, T(n)) * (3 / 2 * (power(real(1) / 3, n) / 3)) == power(real(1) / 3, n) * op_norm(V, W, T(n)) / 2 = ring
            r5: 2 / 3 * power(real(1) / 3, n) * op_norm(V, W, T(n)) == 2 / 3 * (power(real(1) / 3, n) * op_norm(V, W, T(n))) = ring
            lg2: 2 / 3 * power(real(1) / 3, n) * op_norm(V, W, T(n)) <= nnorm(W, T(n)(x(n + 1))) = large
            low: power(real(1) / 3, n) * op_norm(V, W, T(n)) <= 6 * nnorm(W, T(n)(l)) = by(linarith, lg2, r5, tr, n1, n2, small, sm, m3, r3, r4)
            tl4: power(real(4), n) < op_norm(V, W, T(n)) = Tl
            le4: power(real(4), n) <= op_norm(V, W, T(n)) = by(linarith, tl4)
            rn: 0 <= power(real(1) / 3, n) = by(linarith, rp)
            m4: power(real(1) / 3, n) * power(real(4), n) <= power(real(1) / 3, n) * op_norm(V, W, T(n)) = L.real_le_lmul(rn, le4)
            pm: power(real(1) / 3 * 4, n) == power(real(1) / 3, n) * power(real(4), n) = L.real_pow_mul
            thr: real(1) / 3 * 4 == 4 / 3 = ring
            pm2: power(real(4) / 3, n) == power(real(1) / 3, n) * power(real(4), n) = by(thr, pm)
            res: power(real(4) / 3, n) <= 6 * nnorm(W, T(n)(l)) = by(linarith, pm2, m4, low)
        grow: all(power(real(4) / 3, n) <= 6 * nnorm(W, T(n)(l)) for n in nat) = auto(res)
        cex: any(all(implies(h in F, nnorm(W, h(l)) <= C) for h in maps) for C in real) = by(pb, lv)
        C, hC = choose(cex)
        big1: 1 < real(4) / 3 = linarith
        ar2: any(6 * C < power(real(4) / 3, n) for n in nat) = L.real_arch_pow(big1)
        n, hn = choose(ar2)
        tfn: T(n) in F = Tf
        cn: nnorm(W, T(n)(l)) <= C = by(hC, tfn)
        gn: power(real(4) / 3, n) <= 6 * nnorm(W, T(n)(l)) = grow
        bad3: False = by(linarith, hn, gn, cn)
    return auto(bad3)


@theorem(theory="banach_spaces")
def banach_sub_step(S: Set[a], y: a, p: a, q: a):
    """Adding after subtracting is subtracting the difference."""
    h = given(is_vset(S))
    show(y - p + q == y - (p - q))
    m1: y - p == y + scale(-1, p) = L.vs_minus(h)
    m2: y - (p - q) == y + scale(-1, p - q) = L.vs_minus(h)
    s1: scale(-1, p - q) == scale(-1, p) - scale(-1, q) = L.vs_scale_sub(h)
    m3: scale(-1, p) - scale(-1, q) == scale(-1, p) + scale(-1, scale(-1, q)) = L.vs_minus(h)
    s4: scale(-1, scale(-1, q)) == scale(-1 * -1, q) = L.vs_scale_scale(h)
    n: real(-1) * -1 == 1 = ring
    s5: scale(-1 * -1, q) == scale(1, q) = by(n)
    o: scale(1, q) == q = L.vs_one(h)
    s6: scale(-1, p - q) == scale(-1, p) + q = by(s1, m3, s4, s5, o)
    asc: y + scale(-1, p) + q == y + (scale(-1, p) + q) = L.vs_assoc(h)
    l1: y - p + q == y + scale(-1, p) + q = by(m1)
    r1: y - (p - q) == y + (scale(-1, p) + q) = by(m2, s6)
    return by(l1, asc, r1)


@theorem(theory="banach_spaces")
def banach_two_approx(S: Set[a], c: a, z: a, p: a, q: a):
    """The difference of two approximations."""
    h = given(is_vset(S))
    show(c + z - p - (c - q) == z - (p - q))
    e1: c + z - p - (c - q) == c + z - c + (q - p) = banach_vs_sub_sub(S=S, p=c + z, q=p, l=c, k=q)
    e2: c + z - c == z = L.vs_cancel(h)
    e3: z - p + q == z - (p - q) = banach_sub_step(S=S, y=z, p=p, q=q)
    m1: z - p == z + scale(-1, p) = L.vs_minus(h)
    m2: q - p == q + scale(-1, p) = L.vs_minus(h)
    cm: scale(-1, p) + q == q + scale(-1, p) = L.vs_comm(h)
    asc: z + scale(-1, p) + q == z + (scale(-1, p) + q) = L.vs_assoc(h)
    e4: z - p + q == z + (q - p) = by(m1, m2, cm, asc)
    f: c + z - p - (c - q) == z + (q - p) = by(e1, e2)
    return by(f, e4, e3)


@theorem(theory="banach_spaces")
def banach_baire_norm(V: "('a set, 'a ⇒ real) prod", g: "nat ⇒ 'a set"):
    """Baire's theorem in a definite Banach space: countably many dense open sets have a common point."""
    bv, dv, op, dense = given(is_semi_banach(V), is_definite(V), all(open_in(ntopology(V), g(n)) for n in nat),
                              all(all(all(implies(x in nset(V), implies(0 < r, any(y in nset(V) and nnorm(V, y - x) < r and y in g(n) for y in va))) for r in real) for x in va) for n in nat))
    show(any(y in nset(V) and all(y in g(n) for n in nat) for y in va))
    pv: is_semi_nspace(V) and all(implies(ncauchy(V, w0), any(l in nset(V) and nlimit(V, w0, l, sequentially) for l in va)) for w0 in seqs) = by(L.is_semi_banach_def, bv)
    sv: is_semi_nspace(V) = L.conjD1(pv)
    mt: ntopology(V) == mtopology(nmetric(V)) = ntopology_mtopology(sv, dv)
    ms: mspace(nmetric(V)) == nset(V) = L.nmetric_mspace(sv, dv)
    mc0: is_semi_banach(V) == mcomplete(nmetric(V)) = is_semi_banach_mcomplete(sv, dv)
    mc: mcomplete(nmetric(V)) = by(mc0, bv)
    tn: topspace(ntopology(V)) == nset(V) = topspace_ntopology(V=V)
    ts2: topspace(mtopology(nmetric(V))) == nset(V) = by(mt, tn)
    for n in nat:
        o1: open_in(ntopology(V), g(n)) = op
        o2: open_in(mtopology(nmetric(V)), g(n)) = by(mt, o1)
        o3 = open_in_ntopology(V, g(n))
        oq: g(n) <= nset(V) and all(implies(x in g(n), any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in g(n))) for y in va) for r in real)) for x in va) = by(o3, o1)
        for x in va:
            if x in closure_of(mtopology(nmetric(V)), g(n)):
                xc: x in closure_of(mtopology(nmetric(V)), g(n))
                ic: (x in closure_of(mtopology(nmetric(V)), g(n))) == (x in topspace(mtopology(nmetric(V))) and all(implies(open_in(mtopology(nmetric(V)), t), implies(x in t, any(y in g(n) and y in t for y in va))) for t in subsets)) = L.in_closure_of
                q: x in topspace(mtopology(nmetric(V))) and all(implies(open_in(mtopology(nmetric(V)), t), implies(x in t, any(y in g(n) and y in t for y in va))) for t in subsets) = by(ic, xc)
                xt: x in topspace(mtopology(nmetric(V))) = L.conjD1(q)
                fw: x in mspace(nmetric(V)) = by(ts2, ms, xt)
            if x in mspace(nmetric(V)):
                xm: x in mspace(nmetric(V))
                xv: x in nset(V) = by(ms, xm)
                xt: x in topspace(mtopology(nmetric(V))) = by(ts2, xv)
                for t in subsets:
                    if open_in(mtopology(nmetric(V)), t):
                        ot0: open_in(mtopology(nmetric(V)), t)
                        ot: open_in(ntopology(V), t) = by(mt, ot0)
                        o4 = open_in_ntopology(V, t)
                        tq: t <= nset(V) and all(implies(w in t, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - w) < r, y in t)) for y in va) for r in real)) for w in va) = by(o4, ot)
                        tb: all(implies(w in t, any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - w) < r, y in t)) for y in va) for r in real)) for w in va) = L.conjD2(tq)
                        if x in t:
                            xin: x in t
                            ex: any(0 < r and all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in t)) for y in va) for r in real) = by(tb, xin)
                            r, hr = choose(ex)
                            r0: 0 < r = L.conjD1(hr)
                            rb: all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in t)) for y in va) = L.conjD2(hr)
                            d0: all(implies(x1 in nset(V), implies(0 < r1, any(y in nset(V) and nnorm(V, y - x1) < r1 and y in g(n) for y in va))) for x1 in va for r1 in real) = auto(dense)
                            ex2: any(y in nset(V) and nnorm(V, y - x) < r and y in g(n) for y in va) = by(d0, xv, r0)
                            y, hy = choose(ex2)
                            yv: y in nset(V) = L.conjD1(hy)
                            yr: nnorm(V, y - x) < r = L.conjD1(L.conjD2(hy))
                            yg: y in g(n) = L.conjD2(L.conjD2(hy))
                            yt: y in t = by(rb, yv, yr)
                            yy: y in g(n) and y in t = L.conjI(yg, yt)
                            res: any(y in g(n) and y in t for y in va) = by(yy, witness=y)
                al: all(implies(open_in(mtopology(nmetric(V)), t), implies(x in t, any(y in g(n) and y in t for y in va))) for t in subsets) = auto(res)
                ic2: (x in closure_of(mtopology(nmetric(V)), g(n))) == (x in topspace(mtopology(nmetric(V))) and all(implies(open_in(mtopology(nmetric(V)), t), implies(x in t, any(y in g(n) and y in t for y in va))) for t in subsets)) = L.in_closure_of
                jj: x in topspace(mtopology(nmetric(V))) and all(implies(open_in(mtopology(nmetric(V)), t), implies(x in t, any(y in g(n) and y in t for y in va))) for t in subsets) = L.conjI(xt, al)
                bw: x in closure_of(mtopology(nmetric(V)), g(n)) = by(ic2, jj)
        f1: all(implies(x in closure_of(mtopology(nmetric(V)), g(n)), x in mspace(nmetric(V))) for x in va) = auto(fw)
        f2: all(implies(x in mspace(nmetric(V)), x in closure_of(mtopology(nmetric(V)), g(n))) for x in va) = auto(bw)
        cl: closure_of(mtopology(nmetric(V)), g(n)) == mspace(nmetric(V)) = by(blast, f1, f2)
        both: open_in(mtopology(nmetric(V)), g(n)) and closure_of(mtopology(nmetric(V)), g(n)) == mspace(nmetric(V)) = L.conjI(o2, cl)
    all_: all(open_in(mtopology(nmetric(V)), g(n)) and closure_of(mtopology(nmetric(V)), g(n)) == mspace(nmetric(V)) for n in nat) = auto(both)
    bc: closure_of(mtopology(nmetric(V)), {x for x in va if x in mspace(nmetric(V)) and all(x in g(n) for n in nat)}) == mspace(nmetric(V)) = L.baire_category(mc, all_)
    G = {x for x in va if x in mspace(nmetric(V)) and all(x in g(n) for n in nat)}
    vv: is_vset(nset(V)) = L.ns_vset(sv)
    ne: any(w in nset(V) for w in va) = L.vs_nonempty(vv)
    w, hw = choose(ne)
    wm: w in mspace(nmetric(V)) = by(ms, hw)
    wc: w in closure_of(mtopology(nmetric(V)), G) = by(bc, wm)
    ic3: (w in closure_of(mtopology(nmetric(V)), G)) == (w in topspace(mtopology(nmetric(V))) and all(implies(open_in(mtopology(nmetric(V)), t), implies(w in t, any(y in G and y in t for y in va))) for t in subsets)) = L.in_closure_of
    q3: w in topspace(mtopology(nmetric(V))) and all(implies(open_in(mtopology(nmetric(V)), t), implies(w in t, any(y in G and y in t for y in va))) for t in subsets) = by(ic3, wc)
    a3: all(implies(open_in(mtopology(nmetric(V)), t), implies(w in t, any(y in G and y in t for y in va))) for t in subsets) = L.conjD2(q3)
    wt: w in topspace(mtopology(nmetric(V))) = L.conjD1(q3)
    ot: open_in(mtopology(nmetric(V)), topspace(mtopology(nmetric(V)))) = L.open_in_topspace
    ex4: any(y in G and y in topspace(mtopology(nmetric(V))) for y in va) = by(a3, ot, wt)
    y, hy = choose(ex4)
    yG: y in G = L.conjD1(hy)
    gm: (y in G) == (y in mspace(nmetric(V)) and all(y in g(n) for n in nat)) = L.member_collect
    yq: y in mspace(nmetric(V)) and all(y in g(n) for n in nat) = by(gm, yG)
    ym: y in mspace(nmetric(V)) = L.conjD1(yq)
    yv2: y in nset(V) = by(ms, ym)
    yall: all(y in g(n) for n in nat) = L.conjD2(yq)
    j: y in nset(V) and all(y in g(n) for n in nat) = L.conjI(yv2, yall)
    return by(j, witness=y)


@theorem(theory="banach_spaces")
def banach_surjective_ball(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", T: "'a ⇒ 'b"):
    """A surjective bounded linear map comes close to every point of some ball with arguments of bounded norm."""
    sv, bw, dw, bl, onto = given(is_semi_nspace(V), is_semi_banach(W), is_definite(W), bounded_linear(V, W, T),
                                 all(implies(y in nset(W), any(x in nset(V) and T(x) == y for x in va)) for y in vb))
    show(any(any(any(c in nset(W) and 0 < r and all(implies(z in nset(W), implies(nnorm(W, z - c) < r, all(implies(0 < e, any(x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, z - T(x)) < e for x in va)) for e in real))) for z in vb) for r in real) for c in vb) for n in nat))
    pw: is_semi_nspace(W) and all(implies(ncauchy(W, w0), any(l in nset(W) and nlimit(W, w0, l, sequentially) for l in vb)) for w0 in Fn[nat, b]) = by(L.is_semi_banach_def, bw)
    sw: is_semi_nspace(W) = L.conjD1(pw)
    if ~any(any(any(c in nset(W) and 0 < r and all(implies(z in nset(W), implies(nnorm(W, z - c) < r, all(implies(0 < e, any(x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, z - T(x)) < e for x in va)) for e in real))) for z in vb) for r in real) for c in vb) for n in nat):
        no: ~any(any(any(c in nset(W) and 0 < r and all(implies(z in nset(W), implies(nnorm(W, z - c) < r, all(implies(0 < e, any(x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, z - T(x)) < e for x in va)) for e in real))) for z in vb) for r in real) for c in vb) for n in nat)

        def g(n: nat):
            return {y for y in vb if y in nset(W) and any(0 < e and all(implies(x in nset(V), implies(nnorm(V, x) <= real(n), e <= nnorm(W, y - T(x)))) for x in va) for e in real)}

        for n in nat:
            for y in vb:
                gm: (y in g(n)) == (y in nset(W) and any(0 < e and all(implies(x in nset(V), implies(nnorm(V, x) <= real(n), e <= nnorm(W, y - T(x)))) for x in va) for e in real)) = L.member_collect
        gq: all(all((y in g(n)) == (y in nset(W) and any(0 < e and all(implies(x in nset(V), implies(nnorm(V, x) <= real(n), e <= nnorm(W, y - T(x)))) for x in va) for e in real)) for y in vb) for n in nat) = auto(gm)
        for n in nat:
            for y in vb:
                if y in g(n):
                    yg: y in g(n)
                    q: y in nset(W) and any(0 < e and all(implies(x in nset(V), implies(nnorm(V, x) <= real(n), e <= nnorm(W, y - T(x)))) for x in va) for e in real) = by(gq, yg)
                    yw: y in nset(W) = L.conjD1(q)
                    ex: any(0 < e and all(implies(x in nset(V), implies(nnorm(V, x) <= real(n), e <= nnorm(W, y - T(x)))) for x in va) for e in real) = L.conjD2(q)
                    e, he = choose(ex)
                    e0: 0 < e = L.conjD1(he)
                    eb: all(implies(x in nset(V), implies(nnorm(V, x) <= real(n), e <= nnorm(W, y - T(x)))) for x in va) = L.conjD2(he)
                    r0: 0 < e / 2 = by(linarith, e0)
                    for y2 in vb:
                        if y2 in nset(W):
                            y2w: y2 in nset(W)
                            if nnorm(W, y2 - y) < e / 2:
                                lt: nnorm(W, y2 - y) < e / 2
                                for x in va:
                                    if x in nset(V):
                                        xm: x in nset(V)
                                        if nnorm(V, x) <= real(n):
                                            xn: nnorm(V, x) <= real(n)
                                            tx: T(x) in nset(W) = L.bl_in(bl, xm)
                                            h1: e <= nnorm(W, y - T(x)) = by(eb, xm, xn)
                                            tr: nnorm(W, y - T(x)) <= nnorm(W, y - y2) + nnorm(W, y2 - T(x)) = banach_dist_tri(sw, yw, y2w, tx)
                                            swp: nnorm(W, y - y2) == nnorm(W, y2 - y) = L.vs_norm_swap(sw, yw, y2w)
                                            h2: e / 2 <= nnorm(W, y2 - T(x)) = by(linarith, h1, tr, swp, lt)
                                al: all(implies(x in nset(V), implies(nnorm(V, x) <= real(n), e / 2 <= nnorm(W, y2 - T(x)))) for x in va) = auto(h2)
                                both: 0 < e / 2 and all(implies(x in nset(V), implies(nnorm(V, x) <= real(n), e / 2 <= nnorm(W, y2 - T(x)))) for x in va) = L.conjI(r0, al)
                                ex2: any(0 < d and all(implies(x in nset(V), implies(nnorm(V, x) <= real(n), d <= nnorm(W, y2 - T(x)))) for x in va) for d in real) = by(both, witness=e / 2)
                                jj: y2 in nset(W) and any(0 < d and all(implies(x in nset(V), implies(nnorm(V, x) <= real(n), d <= nnorm(W, y2 - T(x)))) for x in va) for d in real) = L.conjI(y2w, ex2)
                                in2: y2 in g(n) = by(gq, jj)
                    al2: all(implies(y2 in nset(W), implies(nnorm(W, y2 - y) < e / 2, y2 in g(n))) for y2 in vb) = auto(in2)
                    bb: 0 < e / 2 and all(implies(y2 in nset(W), implies(nnorm(W, y2 - y) < e / 2, y2 in g(n))) for y2 in vb) = L.conjI(r0, al2)
                    res: any(0 < r and all(implies(y2 in nset(W), implies(nnorm(W, y2 - y) < r, y2 in g(n))) for y2 in vb) for r in real) = by(bb, witness=e / 2)
            pt: all(implies(y in g(n), any(0 < r and all(implies(y2 in nset(W), implies(nnorm(W, y2 - y) < r, y2 in g(n))) for y2 in vb) for r in real)) for y in vb) = auto(res)
            for y in vb:
                if y in g(n):
                    yg: y in g(n)
                    q: y in nset(W) and any(0 < e and all(implies(x in nset(V), implies(nnorm(V, x) <= real(n), e <= nnorm(W, y - T(x)))) for x in va) for e in real) = by(gq, yg)
                    yw: y in nset(W) = L.conjD1(q)
            al3: all(implies(y in g(n), y in nset(W)) for y in vb) = auto(yw)
            sb: g(n) <= nset(W) = by(blast, al3)
            jj2: g(n) <= nset(W) and all(implies(y in g(n), any(0 < r and all(implies(y2 in nset(W), implies(nnorm(W, y2 - y) < r, y2 in g(n))) for y2 in vb) for r in real)) for y in vb) = L.conjI(sb, pt)
            oi = open_in_ntopology(W, g(n))
            opn: open_in(ntopology(W), g(n)) = by(oi, jj2)
        ops: all(open_in(ntopology(W), g(n)) for n in nat) = auto(opn)
        for n in nat:
            for c in vb:
                for r in real:
                    if c in nset(W):
                        if 0 < r:
                            cw: c in nset(W)
                            r0: 0 < r
                            if ~any(y in nset(W) and nnorm(W, y - c) < r and y in g(n) for y in vb):
                                nd: ~any(y in nset(W) and nnorm(W, y - c) < r and y in g(n) for y in vb)
                                for z in vb:
                                    if z in nset(W):
                                        zw: z in nset(W)
                                        if nnorm(W, z - c) < r:
                                            zr: nnorm(W, z - c) < r
                                            for e in real:
                                                if 0 < e:
                                                    ep: 0 < e
                                                    if ~any(x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, z - T(x)) < e for x in va):
                                                        nx: ~any(x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, z - T(x)) < e for x in va)
                                                        for x in va:
                                                            if x in nset(V):
                                                                xm: x in nset(V)
                                                                if nnorm(V, x) <= real(n):
                                                                    xn: nnorm(V, x) <= real(n)
                                                                    if nnorm(W, z - T(x)) < e:
                                                                        xl: nnorm(W, z - T(x)) < e
                                                                        q3: x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, z - T(x)) < e = L.conjI(xm, L.conjI(xn, xl))
                                                                        ex3: any(x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, z - T(x)) < e for x in va) = by(q3, witness=x)
                                                                        b0: False = by(taut, nx, ex3)
                                                                        k1: e <= nnorm(W, z - T(x)) = auto(b0)
                                                                    if ~(nnorm(W, z - T(x)) < e):
                                                                        nl: ~(nnorm(W, z - T(x)) < e)
                                                                        k2: e <= nnorm(W, z - T(x)) = by(linarith, nl)
                                                                    k3: e <= nnorm(W, z - T(x)) = by(taut, k1, k2)
                                                        al4: all(implies(x in nset(V), implies(nnorm(V, x) <= real(n), e <= nnorm(W, z - T(x)))) for x in va) = auto(k3)
                                                        b4: 0 < e and all(implies(x in nset(V), implies(nnorm(V, x) <= real(n), e <= nnorm(W, z - T(x)))) for x in va) = L.conjI(ep, al4)
                                                        ex4: any(0 < d and all(implies(x in nset(V), implies(nnorm(V, x) <= real(n), d <= nnorm(W, z - T(x)))) for x in va) for d in real) = by(b4, witness=e)
                                                        j4: z in nset(W) and any(0 < d and all(implies(x in nset(V), implies(nnorm(V, x) <= real(n), d <= nnorm(W, z - T(x)))) for x in va) for d in real) = L.conjI(zw, ex4)
                                                        zg: z in g(n) = by(gq, j4)
                                                        j5: z in nset(W) and nnorm(W, z - c) < r and z in g(n) = L.conjI(zw, L.conjI(zr, zg))
                                                        ex5: any(y in nset(W) and nnorm(W, y - c) < r and y in g(n) for y in vb) = by(j5, witness=z)
                                                        b5: False = by(taut, nd, ex5)
                                                    got: any(x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, z - T(x)) < e for x in va) = auto(b5)
                                            all_e: all(implies(0 < e, any(x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, z - T(x)) < e for x in va)) for e in real) = auto(got)
                                allz: all(implies(z in nset(W), implies(nnorm(W, z - c) < r, all(implies(0 < e, any(x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, z - T(x)) < e for x in va)) for e in real))) for z in vb) = auto(all_e)
                                j6: c in nset(W) and 0 < r and all(implies(z in nset(W), implies(nnorm(W, z - c) < r, all(implies(0 < e, any(x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, z - T(x)) < e for x in va)) for e in real))) for z in vb) = L.conjI(cw, L.conjI(r0, allz))
                                w5: any(c in nset(W) and 0 < r2 and all(implies(z in nset(W), implies(nnorm(W, z - c) < r2, all(implies(0 < e, any(x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, z - T(x)) < e for x in va)) for e in real))) for z in vb) for r2 in real) = by(j6, witness=r)
                                w6: any(any(c2 in nset(W) and 0 < r2 and all(implies(z in nset(W), implies(nnorm(W, z - c2) < r2, all(implies(0 < e, any(x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, z - T(x)) < e for x in va)) for e in real))) for z in vb) for r2 in real) for c2 in vb) = by(w5, witness=c)
                                ex6: any(any(any(c in nset(W) and 0 < r and all(implies(z in nset(W), implies(nnorm(W, z - c) < r, all(implies(0 < e, any(x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, z - T(x)) < e for x in va)) for e in real))) for z in vb) for r in real) for c in vb) for n in nat) = by(w6, witness=n)
                                b6: False = by(taut, no, ex6)
                            hit: any(y in nset(W) and nnorm(W, y - c) < r and y in g(n) for y in vb) = auto(b6)
        dense: all(all(all(implies(c in nset(W), implies(0 < r, any(y in nset(W) and nnorm(W, y - c) < r and y in g(n) for y in vb))) for r in real) for c in vb) for n in nat) = auto(hit)
        com: any(y in nset(W) and all(y in g(n) for n in nat) for y in vb) = banach_baire_norm(bw, dw, ops, dense)
        y, hy = choose(com)
        yw: y in nset(W) = L.conjD1(hy)
        yg: all(y in g(n) for n in nat) = L.conjD2(hy)
        pre: any(x in nset(V) and T(x) == y for x in va) = by(onto, yw)
        x, hx = choose(pre)
        xm: x in nset(V) = L.conjD1(hx)
        xy: T(x) == y = L.conjD2(hx)
        ar: any(nnorm(V, x) <= real(n) for n in nat) = L.real_arch_simple
        n, hn = choose(ar)
        ng: y in g(n) = yg
        q7: y in nset(W) and any(0 < e and all(implies(x1 in nset(V), implies(nnorm(V, x1) <= real(n), e <= nnorm(W, y - T(x1)))) for x1 in va) for e in real) = by(gq, ng)
        ex7: any(0 < e and all(implies(x1 in nset(V), implies(nnorm(V, x1) <= real(n), e <= nnorm(W, y - T(x1)))) for x1 in va) for e in real) = L.conjD2(q7)
        e, he = choose(ex7)
        e0: 0 < e = L.conjD1(he)
        eb: all(implies(x1 in nset(V), implies(nnorm(V, x1) <= real(n), e <= nnorm(W, y - T(x1)))) for x1 in va) = L.conjD2(he)
        le: e <= nnorm(W, y - T(x)) = by(eb, xm, hn)
        yx: y == T(x) = by(xy)
        zero: nnorm(W, y - T(x)) == 0 = L.ns_norm_diff_zero(sw, yx)
        bad: False = by(linarith, le, zero, e0)
    return auto(bad)


@theorem(theory="banach_spaces")
def banach_approx_solve(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", T: "'a ⇒ 'b"):
    """A surjective bounded linear map solves T x = y up to any error with x bounded in terms of y."""
    sv, bw, dw, bl, onto = given(is_semi_nspace(V), is_semi_banach(W), is_definite(W), bounded_linear(V, W, T),
                                 all(implies(y in nset(W), any(x in nset(V) and T(x) == y for x in va)) for y in vb))
    show(any(0 <= M and all(implies(y in nset(W), all(implies(0 < e, any(x in nset(V) and nnorm(V, x) <= M * nnorm(W, y) and nnorm(W, y - T(x)) < e for x in va)) for e in real)) for y in vb) for M in real))
    pw: is_semi_nspace(W) and all(implies(ncauchy(W, w0), any(l in nset(W) and nlimit(W, w0, l, sequentially) for l in vb)) for w0 in Fn[nat, b]) = by(L.is_semi_banach_def, bw)
    sw: is_semi_nspace(W) = L.conjD1(pw)
    vv: is_vset(nset(V)) = L.ns_vset(sv)
    vw: is_vset(nset(W)) = L.ns_vset(sw)
    bb = banach_surjective_ball(V=V, W=W, T=T)
    ex: any(any(any(c in nset(W) and 0 < r and all(implies(z in nset(W), implies(nnorm(W, z - c) < r, all(implies(0 < e, any(x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, z - T(x)) < e for x in va)) for e in real))) for z in vb) for r in real) for c in vb) for n in nat) = by(bb, sv, bw, dw, bl, onto)
    n, hn = choose(ex)
    c, hc = choose(hn)
    r, hr = choose(hc)
    cw: c in nset(W) = L.conjD1(hr)
    r0: 0 < r = L.conjD1(L.conjD2(hr))
    ap: all(implies(z in nset(W), implies(nnorm(W, z - c) < r, all(implies(0 < e, any(x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, z - T(x)) < e for x in va)) for e in real))) for z in vb) = L.conjD2(L.conjD2(hr))
    n0: 0 <= real(n) = arith
    fn0: 0 <= 4 * real(n) = by(linarith, n0)
    fr: (0 <= 4 * real(n) / r) == (0 * r <= 4 * real(n)) = L.real_le_rdiv_eq(r0)
    zr0: 0 * r == 0 = ring
    zr1: 0 * r <= 4 * real(n) = by(linarith, zr0, fn0)
    M0: 0 <= 4 * real(n) / r = by(fr, zr1)
    for y in vb:
        if y in nset(W):
            yw: y in nset(W)
            y0: 0 <= nnorm(W, y) = L.ns_nonneg(sw, yw)
            for e in real:
                if 0 < e:
                    ep: 0 < e
                    if nnorm(W, y) == 0:
                        z: nnorm(W, y) == 0
                        ne: any(w in nset(V) for w in va) = L.vs_nonempty(vv)
                        e1, he1 = choose(ne)
                        zm: scale(0, e1) in nset(V) = L.ns_zero_in(sv)
                        nz: nnorm(V, scale(0, e1)) == 0 = L.ns_zero_norm(sv)
                        tz: T(scale(0, e1)) == scale(0, T(e1)) = L.bl_map_scale(bl, he1)
                        sz: y - scale(0, T(e1)) == y = banach_sub_zero(sw)
                        sz2: y - T(scale(0, e1)) == y = by(tz, sz)
                        n2: nnorm(W, y - T(scale(0, e1))) == nnorm(W, y) = by(sz2)
                        lt: nnorm(W, y - T(scale(0, e1))) < e = by(linarith, n2, z, ep)
                        m1: 4 * real(n) / r * nnorm(W, y) == 4 * real(n) / r * 0 = by(z)
                        m2: 4 * real(n) / r * 0 == 0 = ring
                        le: nnorm(V, scale(0, e1)) <= 4 * real(n) / r * nnorm(W, y) = by(linarith, nz, m1, m2)
                        j: scale(0, e1) in nset(V) and nnorm(V, scale(0, e1)) <= 4 * real(n) / r * nnorm(W, y) and nnorm(W, y - T(scale(0, e1))) < e = L.conjI(zm, L.conjI(le, lt))
                        g1: any(x in nset(V) and nnorm(V, x) <= 4 * real(n) / r * nnorm(W, y) and nnorm(W, y - T(x)) < e for x in va) = by(j, witness=scale(0, e1))
                    if ~(nnorm(W, y) == 0):
                        nz: ~(nnorm(W, y) == 0)
                        yp: 0 < nnorm(W, y) = by(linarith, y0, nz)
                        r2: 0 < r / 2 = by(linarith, r0)
                        tp: 0 < r / 2 / nnorm(W, y) = L.real_lt_div(r2, yp)
                        t0: 0 <= r / 2 / nnorm(W, y) = by(linarith, tp)
                        ta: abs(r / 2 / nnorm(W, y)) == r / 2 / nnorm(W, y) = L.real_abs_pos_eq(t0)
                        zm: scale(r / 2 / nnorm(W, y), y) in nset(W) = L.ns_scale(sw, yw)
                        zn0: nnorm(W, scale(r / 2 / nnorm(W, y), y)) == abs(r / 2 / nnorm(W, y)) * nnorm(W, y) = L.ns_scale_norm(sw, yw)
                        ty: nnorm(W, y) * (r / 2 / nnorm(W, y)) == r / 2 = L.real_div_lmul(nz)
                        cm: r / 2 / nnorm(W, y) * nnorm(W, y) == nnorm(W, y) * (r / 2 / nnorm(W, y)) = ring
                        zn: nnorm(W, scale(r / 2 / nnorm(W, y), y)) == r / 2 = by(zn0, ta, cm, ty)
                        cz: c + scale(r / 2 / nnorm(W, y), y) in nset(W) = L.ns_add(sw, cw, zm)
                        d1: c + scale(r / 2 / nnorm(W, y), y) - c == scale(r / 2 / nnorm(W, y), y) = L.vs_cancel(vw)
                        nd1: nnorm(W, c + scale(r / 2 / nnorm(W, y), y) - c) == r / 2 = by(d1, zn)
                        near1b: nnorm(W, c + scale(r / 2 / nnorm(W, y), y) - c) < r = by(linarith, nd1, r0)
                        rf: c == c = auto
                        nd2: nnorm(W, c - c) == 0 = L.ns_norm_diff_zero(sw, rf)
                        near2: nnorm(W, c - c) < r = by(linarith, nd2, r0)
                        te: 0 < r / 2 / nnorm(W, y) * e = L.real_lt_mul(tp, ep)
                        dp: 0 < r / 2 / nnorm(W, y) * e / 2 = by(linarith, te)
                        a1: all(implies(0 < e1, any(x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, c + scale(r / 2 / nnorm(W, y), y) - T(x)) < e1 for x in va)) for e1 in real) = by(ap, cz, near1b)
                        a2: all(implies(0 < e1, any(x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, c - T(x)) < e1 for x in va)) for e1 in real) = by(ap, cw, near2)
                        ex1: any(x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, c + scale(r / 2 / nnorm(W, y), y) - T(x)) < r / 2 / nnorm(W, y) * e / 2 for x in va) = by(a1, dp)
                        ex2: any(x in nset(V) and nnorm(V, x) <= real(n) and nnorm(W, c - T(x)) < r / 2 / nnorm(W, y) * e / 2 for x in va) = by(a2, dp)
                        x1, h1 = choose(ex1)
                        x2, h2 = choose(ex2)
                        m1: x1 in nset(V) = L.conjD1(h1)
                        b1: nnorm(V, x1) <= real(n) = L.conjD1(L.conjD2(h1))
                        e1b: nnorm(W, c + scale(r / 2 / nnorm(W, y), y) - T(x1)) < r / 2 / nnorm(W, y) * e / 2 = L.conjD2(L.conjD2(h1))
                        m2: x2 in nset(V) = L.conjD1(h2)
                        b2: nnorm(V, x2) <= real(n) = L.conjD1(L.conjD2(h2))
                        e2b: nnorm(W, c - T(x2)) < r / 2 / nnorm(W, y) * e / 2 = L.conjD2(L.conjD2(h2))
                        dm: x1 - x2 in nset(V) = L.ns_sub(sv, m1, m2)
                        t1: T(x1) in nset(W) = L.bl_in(bl, m1)
                        t2: T(x2) in nset(W) = L.bl_in(bl, m2)
                        o1: scale(0, c) in nset(W) = L.ns_zero_in(sw)
                        ov: scale(0, x1) in nset(V) = L.ns_zero_in(sv)
                        tb: nnorm(V, x1 - x2) <= nnorm(V, x1 - scale(0, x1)) + nnorm(V, scale(0, x1) - x2) = banach_dist_tri(sv, m1, ov, m2)
                        za: x1 - scale(0, x1) == x1 = banach_sub_zero(sv)
                        zb: x2 - scale(0, x1) == x2 = banach_sub_zero(sv)
                        sw9: nnorm(V, scale(0, x1) - x2) == nnorm(V, x2 - scale(0, x1)) = L.vs_norm_swap(sv, ov, m2)
                        q1: nnorm(V, x1 - scale(0, x1)) == nnorm(V, x1) = by(za)
                        q2: nnorm(V, x2 - scale(0, x1)) == nnorm(V, x2) = by(zb)
                        xbar: nnorm(V, x1 - x2) <= 2 * real(n) = by(linarith, tb, sw9, q1, q2, b1, b2)
                        bs: T(x1 - x2) == T(x1) - T(x2) = L.bl_sub(sv, sw, bl, m1, m2)
                        id_: c + scale(r / 2 / nnorm(W, y), y) - T(x1) - (c - T(x2)) == scale(r / 2 / nnorm(W, y), y) - (T(x1) - T(x2)) = banach_two_approx(S=nset(W), c=c, z=scale(r / 2 / nnorm(W, y), y), p=T(x1), q=T(x2))
                        u1: c + scale(r / 2 / nnorm(W, y), y) - T(x1) in nset(W) = L.ns_sub(sw, cz, t1)
                        u2: c - T(x2) in nset(W) = L.ns_sub(sw, cw, t2)
                        z0w: scale(0, c) in nset(W) = L.ns_zero_in(sw)
                        tri: nnorm(W, c + scale(r / 2 / nnorm(W, y), y) - T(x1) - (c - T(x2))) <= nnorm(W, c + scale(r / 2 / nnorm(W, y), y) - T(x1) - scale(0, c)) + nnorm(W, scale(0, c) - (c - T(x2))) = banach_dist_tri(sw, u1, z0w, u2)
                        sz1: c + scale(r / 2 / nnorm(W, y), y) - T(x1) - scale(0, c) == c + scale(r / 2 / nnorm(W, y), y) - T(x1) = banach_sub_zero(sw)
                        sz2: c - T(x2) - scale(0, c) == c - T(x2) = banach_sub_zero(sw)
                        sw5: nnorm(W, scale(0, c) - (c - T(x2))) == nnorm(W, c - T(x2) - scale(0, c)) = L.vs_norm_swap(sw, z0w, u2)
                        p1: nnorm(W, c + scale(r / 2 / nnorm(W, y), y) - T(x1) - scale(0, c)) == nnorm(W, c + scale(r / 2 / nnorm(W, y), y) - T(x1)) = by(sz1)
                        p2: nnorm(W, c - T(x2) - scale(0, c)) == nnorm(W, c - T(x2)) = by(sz2)
                        lhs: scale(r / 2 / nnorm(W, y), y) - T(x1 - x2) == c + scale(r / 2 / nnorm(W, y), y) - T(x1) - (c - T(x2)) = by(bs, id_)
                        p3: nnorm(W, scale(r / 2 / nnorm(W, y), y) - T(x1 - x2)) == nnorm(W, c + scale(r / 2 / nnorm(W, y), y) - T(x1) - (c - T(x2))) = by(lhs)
                        close: nnorm(W, scale(r / 2 / nnorm(W, y), y) - T(x1 - x2)) < r / 2 / nnorm(W, y) * e = by(linarith, p3, tri, p1, sw5, p2, e1b, e2b)
                        one: real(0) < 1 = auto
                        up: 0 < 1 / (r / 2 / nnorm(W, y)) = L.real_lt_div(one, tp)
                        u0: 0 <= 1 / (r / 2 / nnorm(W, y)) = by(linarith, up)
                        ua: abs(1 / (r / 2 / nnorm(W, y))) == 1 / (r / 2 / nnorm(W, y)) = L.real_abs_pos_eq(u0)
                        tn: ~(r / 2 / nnorm(W, y) == 0) = by(linarith, tp)
                        ut: r / 2 / nnorm(W, y) * (1 / (r / 2 / nnorm(W, y))) == 1 = L.real_div_lmul(tn)
                        xm: scale(1 / (r / 2 / nnorm(W, y)), x1 - x2) in nset(V) = L.ns_scale(sv, dm)
                        xn: nnorm(V, scale(1 / (r / 2 / nnorm(W, y)), x1 - x2)) == abs(1 / (r / 2 / nnorm(W, y))) * nnorm(V, x1 - x2) = L.ns_scale_norm(sv, dm)
                        xn2: nnorm(V, scale(1 / (r / 2 / nnorm(W, y)), x1 - x2)) == 1 / (r / 2 / nnorm(W, y)) * nnorm(V, x1 - x2) = by(xn, ua)
                        mb: 1 / (r / 2 / nnorm(W, y)) * nnorm(V, x1 - x2) <= 1 / (r / 2 / nnorm(W, y)) * (2 * real(n)) = L.real_le_lmul(u0, xbar)
                        txq: T(scale(1 / (r / 2 / nnorm(W, y)), x1 - x2)) == scale(1 / (r / 2 / nnorm(W, y)), T(x1 - x2)) = L.bl_map_scale(bl, dm)
                        tx12: T(x1 - x2) in nset(W) = L.bl_in(bl, dm)
                        vz1: scale(1 / (r / 2 / nnorm(W, y)), scale(r / 2 / nnorm(W, y), y)) == scale(1 / (r / 2 / nnorm(W, y)) * (r / 2 / nnorm(W, y)), y) = L.vs_scale_scale(vw)
                        cm7: 1 / (r / 2 / nnorm(W, y)) * (r / 2 / nnorm(W, y)) == r / 2 / nnorm(W, y) * (1 / (r / 2 / nnorm(W, y))) = ring
                        one1: 1 / (r / 2 / nnorm(W, y)) * (r / 2 / nnorm(W, y)) == 1 = by(cm7, ut)
                        vz2: scale(1 / (r / 2 / nnorm(W, y)) * (r / 2 / nnorm(W, y)), y) == scale(1, y) = by(one1)
                        vz3: scale(1, y) == y = L.vs_one(vw)
                        vz: scale(1 / (r / 2 / nnorm(W, y)), scale(r / 2 / nnorm(W, y), y)) == y = by(vz1, vz2, vz3)
                        vs: scale(1 / (r / 2 / nnorm(W, y)), scale(r / 2 / nnorm(W, y), y) - T(x1 - x2)) == scale(1 / (r / 2 / nnorm(W, y)), scale(r / 2 / nnorm(W, y), y)) - scale(1 / (r / 2 / nnorm(W, y)), T(x1 - x2)) = L.vs_scale_sub(vw)
                        yd: y - T(scale(1 / (r / 2 / nnorm(W, y)), x1 - x2)) == scale(1 / (r / 2 / nnorm(W, y)), scale(r / 2 / nnorm(W, y), y) - T(x1 - x2)) = by(txq, vz, vs)
                        dm2: scale(r / 2 / nnorm(W, y), y) - T(x1 - x2) in nset(W) = L.ns_sub(sw, zm, tx12)
                        yn: nnorm(W, scale(1 / (r / 2 / nnorm(W, y)), scale(r / 2 / nnorm(W, y), y) - T(x1 - x2))) == abs(1 / (r / 2 / nnorm(W, y))) * nnorm(W, scale(r / 2 / nnorm(W, y), y) - T(x1 - x2)) = L.ns_scale_norm(sw, dm2)
                        yn2: nnorm(W, y - T(scale(1 / (r / 2 / nnorm(W, y)), x1 - x2))) == 1 / (r / 2 / nnorm(W, y)) * nnorm(W, scale(r / 2 / nnorm(W, y), y) - T(x1 - x2)) = by(yd, yn, ua)
                        k0: 0 < r / 2 / nnorm(W, y) * e - nnorm(W, scale(r / 2 / nnorm(W, y), y) - T(x1 - x2)) = by(linarith, close)
                        k1: 0 < 1 / (r / 2 / nnorm(W, y)) * (r / 2 / nnorm(W, y) * e - nnorm(W, scale(r / 2 / nnorm(W, y), y) - T(x1 - x2))) = L.real_lt_mul(up, k0)
                        k2: 1 / (r / 2 / nnorm(W, y)) * (r / 2 / nnorm(W, y) * e - nnorm(W, scale(r / 2 / nnorm(W, y), y) - T(x1 - x2))) == (r / 2 / nnorm(W, y) * (1 / (r / 2 / nnorm(W, y)))) * e - 1 / (r / 2 / nnorm(W, y)) * nnorm(W, scale(r / 2 / nnorm(W, y), y) - T(x1 - x2)) = ring
                        k3: (r / 2 / nnorm(W, y) * (1 / (r / 2 / nnorm(W, y)))) * e == 1 * e = by(ut)
                        k4: 1 * e == e = ring
                        lt: nnorm(W, y - T(scale(1 / (r / 2 / nnorm(W, y)), x1 - x2))) < e = by(linarith, yn2, k1, k2, k3, k4)
                        rn: ~(r == 0) = by(linarith, r0)
                        w1: r / 2 / nnorm(W, y) * (4 * real(n) / r * nnorm(W, y)) == (nnorm(W, y) * (r / 2 / nnorm(W, y))) * (4 * real(n) / r) = ring
                        w2: (nnorm(W, y) * (r / 2 / nnorm(W, y))) * (4 * real(n) / r) == r / 2 * (4 * real(n) / r) = by(ty)
                        w3: r / 2 * (4 * real(n) / r) == 1 / 2 * (r * (4 * real(n) / r)) = ring
                        w4: r * (4 * real(n) / r) == 4 * real(n) = L.real_div_lmul(rn)
                        w5: 1 / 2 * (r * (4 * real(n) / r)) == 1 / 2 * (4 * real(n)) = by(w4)
                        w6: 1 / 2 * (4 * real(n)) == 2 * real(n) = ring
                        w7: r / 2 / nnorm(W, y) * (4 * real(n) / r * nnorm(W, y)) == 2 * real(n) = by(w1, w2, w3, w5, w6)
                        y1_: 1 / (r / 2 / nnorm(W, y)) * (2 * real(n)) == 1 / (r / 2 / nnorm(W, y)) * (r / 2 / nnorm(W, y) * (4 * real(n) / r * nnorm(W, y))) = by(w7)
                        y2_: 1 / (r / 2 / nnorm(W, y)) * (r / 2 / nnorm(W, y) * (4 * real(n) / r * nnorm(W, y))) == (r / 2 / nnorm(W, y) * (1 / (r / 2 / nnorm(W, y)))) * (4 * real(n) / r * nnorm(W, y)) = ring
                        y3_: (r / 2 / nnorm(W, y) * (1 / (r / 2 / nnorm(W, y)))) * (4 * real(n) / r * nnorm(W, y)) == 1 * (4 * real(n) / r * nnorm(W, y)) = by(ut)
                        y4_: 1 * (4 * real(n) / r * nnorm(W, y)) == 4 * real(n) / r * nnorm(W, y) = ring
                        um: 1 / (r / 2 / nnorm(W, y)) * (2 * real(n)) == 4 * real(n) / r * nnorm(W, y) = by(y1_, y2_, y3_, y4_)
                        le: nnorm(V, scale(1 / (r / 2 / nnorm(W, y)), x1 - x2)) <= 4 * real(n) / r * nnorm(W, y) = by(linarith, xn2, mb, um)
                        j: scale(1 / (r / 2 / nnorm(W, y)), x1 - x2) in nset(V) and nnorm(V, scale(1 / (r / 2 / nnorm(W, y)), x1 - x2)) <= 4 * real(n) / r * nnorm(W, y) and nnorm(W, y - T(scale(1 / (r / 2 / nnorm(W, y)), x1 - x2))) < e = L.conjI(xm, L.conjI(le, lt))
                        g2: any(x in nset(V) and nnorm(V, x) <= 4 * real(n) / r * nnorm(W, y) and nnorm(W, y - T(x)) < e for x in va) = by(j, witness=scale(1 / (r / 2 / nnorm(W, y)), x1 - x2))
                    got: any(x in nset(V) and nnorm(V, x) <= 4 * real(n) / r * nnorm(W, y) and nnorm(W, y - T(x)) < e for x in va) = by(taut, g1, g2)
            ae: all(implies(0 < e, any(x in nset(V) and nnorm(V, x) <= 4 * real(n) / r * nnorm(W, y) and nnorm(W, y - T(x)) < e for x in va)) for e in real) = auto(got)
    ay: all(implies(y in nset(W), all(implies(0 < e, any(x in nset(V) and nnorm(V, x) <= 4 * real(n) / r * nnorm(W, y) and nnorm(W, y - T(x)) < e for x in va)) for e in real)) for y in vb) = auto(ae)
    jj: 0 <= 4 * real(n) / r and all(implies(y in nset(W), all(implies(0 < e, any(x in nset(V) and nnorm(V, x) <= 4 * real(n) / r * nnorm(W, y) and nnorm(W, y - T(x)) < e for x in va)) for e in real)) for y in vb) = L.conjI(M0, ay)
    return by(jj, witness=4 * real(n) / r)


@theorem(theory="banach_spaces")
def banach_geom_sum(a: "nat ⇒ real", c: real, n: nat):
    """Partial sums of terms below a geometric sequence."""
    hs = given(all(a(j) <= c * power(real(1) / 2, j) for j in nat))
    show(vec_psum(a, n) <= 2 * c - 2 * c * power(real(1) / 2, n))
    match n:
        case 0:
            e1: vec_psum(a, 0) == scale(0, a(0)) = L.vec_psum_def_1
            e2: scale(0, a(0)) == 0 * a(0) = L.real_scale_def
            e3: 0 * a(0) == 0 = ring
            p: power(real(1) / 2, 0) == 1 = L.real_nat_power_def_1
            e4a: 2 * c * power(real(1) / 2, 0) == 2 * c * 1 = by(p)
            e4b: 2 * c * 1 == 2 * c = ring
            return by(linarith, e1, e2, e3, e4a, e4b)
        case Suc(k):
            ih: vec_psum(a, k) <= 2 * c - 2 * c * power(real(1) / 2, k) = banach_geom_sum(a=a, c=c, n=k)
            s1: vec_psum(a, Suc(k)) == vec_psum(a, k) + a(k) = L.vec_psum_def_2
            sk: k + 1 == Suc(k) = arith
            st: vec_psum(a, k + 1) == vec_psum(a, k) + a(k) = by(sk, s1)
            t: a(k) <= c * power(real(1) / 2, k) = hs
            sm: k + 1 == Suc(k) = arith
            h: power(real(1) / 2, Suc(k)) == power(real(1) / 2, k) / 2 = L.conjD2(banach_half_powers(n=k))
            h2: power(real(1) / 2, k + 1) == power(real(1) / 2, k) / 2 = by(sm, h)
            e5: 2 * c * power(real(1) / 2, k + 1) == 2 * c * (power(real(1) / 2, k) / 2) = by(h2)
            e6: 2 * c * (power(real(1) / 2, k) / 2) == c * power(real(1) / 2, k) = ring
            return by(linarith, ih, st, t, e5, e6)


@theorem(theory="banach_spaces")
def banach_norm_psum(V: "('a set, 'a ⇒ real) prod", u: "nat ⇒ 'a", n: nat):
    """The norm of a partial sum is at most the sum of the norms."""
    sv, um = given(is_semi_nspace(V), all(u(i) in nset(V) for i in nat))
    show(nnorm(V, vec_psum(u, n)) <= vec_psum(lambda j: nnorm(V, u(j)), n))
    match n:
        case 0:
            a1: vec_psum(u, 0) == scale(0, u(0)) = L.vec_psum_def_1
            a2: nnorm(V, scale(0, u(0))) == 0 = L.ns_zero_norm(sv)
            a3: nnorm(V, vec_psum(u, 0)) == 0 = by(a1, a2)
            b1: vec_psum(lambda j: nnorm(V, u(j)), 0) == scale(0, nnorm(V, u(0))) = L.vec_psum_def_1
            b2: scale(0, nnorm(V, u(0))) == 0 * nnorm(V, u(0)) = L.real_scale_def
            b3: 0 * nnorm(V, u(0)) == 0 = ring
            return by(linarith, a3, b1, b2, b3)
        case Suc(k):
            ih: nnorm(V, vec_psum(u, k)) <= vec_psum(lambda j: nnorm(V, u(j)), k) = banach_norm_psum(V=V, u=u, n=k)
            s1: vec_psum(u, Suc(k)) == vec_psum(u, k) + u(k) = L.vec_psum_def_2
            sk: k + 1 == Suc(k) = arith
            st: vec_psum(u, k + 1) == vec_psum(u, k) + u(k) = by(sk, s1)
            s2: vec_psum(lambda j: nnorm(V, u(j)), Suc(k)) == vec_psum(lambda j: nnorm(V, u(j)), k) + nnorm(V, u(k)) = L.vec_psum_def_2
            st2: vec_psum(lambda j: nnorm(V, u(j)), k + 1) == vec_psum(lambda j: nnorm(V, u(j)), k) + nnorm(V, u(k)) = by(sk, s2)
            m1: vec_psum(u, k) in nset(V) = banach_vec_psum_in(sv, um)
            m2: u(k) in nset(V) = um
            tr: nnorm(V, vec_psum(u, k) + u(k)) <= nnorm(V, vec_psum(u, k)) + nnorm(V, u(k)) = L.ns_triangle(sv, m1, m2)
            e: nnorm(V, vec_psum(u, k + 1)) == nnorm(V, vec_psum(u, k) + u(k)) = by(st)
            return by(linarith, e, tr, ih, st2)


@theorem(theory="banach_spaces")
def banach_halves(a: "nat ⇒ real", c: real, n: nat):
    """Terms bounded one step at a time by the powers of a half."""
    h0, hs = given(a(0) <= c * power(real(1) / 2, 0), all(a(m + 1) <= c * power(real(1) / 2, m + 1) for m in nat))
    show(a(n) <= c * power(real(1) / 2, n))
    match n:
        case 0:
            return h0
        case Suc(k):
            r: a(k + 1) <= c * power(real(1) / 2, k + 1) = hs
            return r


@theorem(theory="banach_spaces")
def banach_half_le(N: nat, k: nat):
    show(power(real(1) / 2, N + k) <= power(real(1) / 2, N))
    match k:
        case 0:
            e: N + 0 == N = arith
            p: power(real(1) / 2, N + 0) == power(real(1) / 2, N) = by(e)
            return by(linarith, p)
        case Suc(j):
            ih: power(real(1) / 2, N + j) <= power(real(1) / 2, N) = banach_half_le(N=N, k=j)
            sm: N + (j + 1) == Suc(N + j) = arith
            h = banach_half_powers(n=N + j)
            hp: 0 < power(real(1) / 2, N + j) = L.conjD1(h)
            hh: power(real(1) / 2, Suc(N + j)) == power(real(1) / 2, N + j) / 2 = L.conjD2(h)
            e2: power(real(1) / 2, N + (j + 1)) == power(real(1) / 2, N + j) / 2 = by(sm, hh)
            return by(linarith, ih, hp, e2)


@theorem(theory="banach_spaces")
def banach_half_small(e: real):
    """The powers of a half are eventually below every positive number."""
    ep = given(0 < e)
    show(any(all(implies(N <= n, power(real(1) / 2, n) < e) for n in nat) for N in nat))
    lt: real(1) / 2 < 1 = linarith
    ex: any(power(real(1) / 2, N) < e for N in nat) = L.real_arch_pow_inv(ep, lt)
    N, hN = choose(ex)
    for n in nat:
        if N <= n:
            le: N <= n
            d: N + (n - N) == n = arith(le)
            h: power(real(1) / 2, N + (n - N)) <= power(real(1) / 2, N) = banach_half_le(N=N, k=n - N)
            p: power(real(1) / 2, N + (n - N)) == power(real(1) / 2, n) = by(d)
            r: power(real(1) / 2, n) < e = by(linarith, h, p, hN)
    al: all(implies(N <= n, power(real(1) / 2, n) < e) for n in nat) = auto(r)
    return by(al, witness=N)


@theorem(theory="banach_spaces")
def banach_sub_back(S: Set[a], y: a, p: a):
    h = given(is_vset(S))
    show(y - (y - p) == p)
    e1: y - y + p == y - (y - p) = banach_sub_step(S=S, y=y, p=y, q=p)
    e2: y - y == scale(0, y) = L.vs_sub_self(h)
    e3: scale(0, y) + p == p = L.vs_zero_add(h)
    return by(e1, e2, e3)


@theorem(theory="banach_spaces")
def banach_telescope(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", T: "'a ⇒ 'b", x: "nat ⇒ 'a", r: "nat ⇒ 'b", y: b, n: nat):
    """The image of a partial sum of corrections is what has been removed from the residual."""
    sv, sw, bl, xm, r0, rs = given(is_semi_nspace(V), is_semi_nspace(W), bounded_linear(V, W, T), all(x(i) in nset(V) for i in nat),
                                   r(0) == y, all(r(m + 1) == r(m) - T(x(m)) for m in nat))
    show(T(vec_psum(x, n)) == y - r(n))
    match n:
        case 0:
            vw: is_vset(nset(W)) = L.ns_vset(sw)
            a1: vec_psum(x, 0) == scale(0, x(0)) = L.vec_psum_def_1
            x0: x(0) in nset(V) = xm
            a2: T(scale(0, x(0))) == scale(0, T(x(0))) = L.bl_map_scale(bl, x0)
            a3: y - y == scale(0, y) = L.vs_sub_self(vw)
            a4: scale(0, T(x(0))) == scale(0, y) = L.vs_zero_unique(vw)
            a5: y - r(0) == y - y = by(r0)
            a6: T(vec_psum(x, 0)) == scale(0, T(x(0))) = by(a1, a2)
            return by(a6, a4, a3, a5)
        case Suc(k):
            ih: T(vec_psum(x, k)) == y - r(k) = banach_telescope(V=V, W=W, T=T, x=x, r=r, y=y, n=k)
            s1: vec_psum(x, Suc(k)) == vec_psum(x, k) + x(k) = L.vec_psum_def_2
            sk: k + 1 == Suc(k) = arith
            st: vec_psum(x, k + 1) == vec_psum(x, k) + x(k) = by(sk, s1)
            m1: vec_psum(x, k) in nset(V) = banach_vec_psum_in(sv, xm)
            m2: x(k) in nset(V) = xm
            ad: T(vec_psum(x, k) + x(k)) == T(vec_psum(x, k)) + T(x(k)) = L.bl_map_add(bl, m1, m2)
            vw: is_vset(nset(W)) = L.ns_vset(sw)
            e1: y - r(k) + T(x(k)) == y - (r(k) - T(x(k))) = banach_sub_step(S=nset(W), y=y, p=r(k), q=T(x(k)))
            e2: r(k + 1) == r(k) - T(x(k)) = rs
            e3: y - r(k + 1) == y - (r(k) - T(x(k))) = by(e2)
            a7: T(vec_psum(x, k + 1)) == T(vec_psum(x, k)) + T(x(k)) = by(st, ad)
            a8: T(vec_psum(x, k + 1)) == y - r(k) + T(x(k)) = by(a7, ih)
            return by(a8, e1, e3)


@theorem(theory="banach_spaces")
def open_mapping(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", T: "'a ⇒ 'b"):
    """The open mapping theorem: a bounded linear map of a Banach space onto a definite Banach space solves T x = y with x bounded by a multiple of the norm of y."""
    bv, nw, bl, onto = given(is_semi_banach(V), is_banach(W), bounded_linear(V, W, T),
                                 all(implies(y in nset(W), any(x in nset(V) and T(x) == y for x in va)) for y in vb))
    show(any(0 <= K and all(implies(y in nset(W), any(x in nset(V) and T(x) == y and nnorm(V, x) <= K * nnorm(W, y) for x in va)) for y in vb) for K in real))
    bw: is_semi_banach(W) = banach_semi(nw)
    dw: is_definite(W) = banach_definite(nw)
    pv: is_semi_nspace(V) and all(implies(ncauchy(V, w0), any(l in nset(V) and nlimit(V, w0, l, sequentially) for l in va)) for w0 in seqs) = by(L.is_semi_banach_def, bv)
    sv: is_semi_nspace(V) = L.conjD1(pv)
    pw: is_semi_nspace(W) and all(implies(ncauchy(W, w0), any(l in nset(W) and nlimit(W, w0, l, sequentially) for l in vb)) for w0 in Fn[nat, b]) = by(L.is_semi_banach_def, bw)
    sw: is_semi_nspace(W) = L.conjD1(pw)
    vv: is_vset(nset(V)) = L.ns_vset(sv)
    vw: is_vset(nset(W)) = L.ns_vset(sw)
    ap0 = banach_approx_solve(V=V, W=W, T=T)
    ex: any(0 <= M and all(implies(y in nset(W), all(implies(0 < e, any(x in nset(V) and nnorm(V, x) <= M * nnorm(W, y) and nnorm(W, y - T(x)) < e for x in va)) for e in real)) for y in vb) for M in real) = by(ap0, sv, bw, dw, bl, onto)
    M, hM = choose(ex)
    M0: 0 <= M = L.conjD1(hM)
    ap: all(implies(y in nset(W), all(implies(0 < e, any(x in nset(V) and nnorm(V, x) <= M * nnorm(W, y) and nnorm(W, y - T(x)) < e for x in va)) for e in real)) for y in vb) = L.conjD2(hM)
    ne: any(w in nset(V) for w in va) = L.vs_nonempty(vv)
    e1, he1 = choose(ne)
    zv: scale(0, e1) in nset(V) = L.ns_zero_in(sv)
    for y in vb:
        if y in nset(W):
            yw: y in nset(W)
            y0: 0 <= nnorm(W, y) = L.ns_nonneg(sw, yw)
            K0: 0 <= 2 * M = by(linarith, M0)
            if nnorm(W, y) == 0:
                z: nnorm(W, y) == 0
                o1: scale(0, y) in nset(W) = L.ns_zero_in(sw)
                sz: y - scale(0, y) == y = banach_sub_zero(sw)
                nz: nnorm(W, y - scale(0, y)) == 0 = by(sz, z)
                yz: y == scale(0, y) = L.vs_definite_eq(sw, dw, yw, o1, nz)
                tz: T(scale(0, e1)) == scale(0, T(e1)) = L.bl_map_scale(bl, he1)
                uz: scale(0, T(e1)) == scale(0, y) = L.vs_zero_unique(vw)
                te: T(scale(0, e1)) == y = by(tz, uz, yz)
                zn: nnorm(V, scale(0, e1)) == 0 = L.ns_zero_norm(sv)
                m1: 2 * M * nnorm(W, y) == 2 * M * 0 = by(z)
                m2: 2 * M * 0 == 0 = ring
                le: nnorm(V, scale(0, e1)) <= 2 * M * nnorm(W, y) = by(linarith, zn, m1, m2)
                j: scale(0, e1) in nset(V) and T(scale(0, e1)) == y and nnorm(V, scale(0, e1)) <= 2 * M * nnorm(W, y) = L.conjI(zv, L.conjI(te, le))
                g1: any(x in nset(V) and T(x) == y and nnorm(V, x) <= 2 * M * nnorm(W, y) for x in va) = by(j, witness=scale(0, e1))
            if ~(nnorm(W, y) == 0):
                nz: ~(nnorm(W, y) == 0)
                yp: 0 < nnorm(W, y) = by(linarith, y0, nz)
                for k in nat:
                    half = banach_half_powers(n=k)
                    hp: 0 < power(real(1) / 2, k + 1) = L.conjD1(banach_half_powers(n=k + 1))
                    ek: 0 < nnorm(W, y) * power(real(1) / 2, k + 1) = L.real_lt_mul(yp, hp)
                    for w in vb:
                        if w in nset(W):
                            ww: w in nset(W)
                            a1: all(implies(0 < e, any(x in nset(V) and nnorm(V, x) <= M * nnorm(W, w) and nnorm(W, w - T(x)) < e for x in va)) for e in real) = by(ap, ww)
                            a2: any(x in nset(V) and nnorm(V, x) <= M * nnorm(W, w) and nnorm(W, w - T(x)) < nnorm(W, y) * power(real(1) / 2, k + 1) for x in va) = by(a1, ek)
                            x, hx = choose(a2)
                            w1: any(implies(w in nset(W), x1 in nset(V) and nnorm(V, x1) <= M * nnorm(W, w) and nnorm(W, w - T(x1)) < nnorm(W, y) * power(real(1) / 2, k + 1)) for x1 in va) = by(auto(hx), witness=x)
                        if ~(w in nset(W)):
                            nw: ~(w in nset(W))
                            im0: implies(w in nset(W), e1 in nset(V) and nnorm(V, e1) <= M * nnorm(W, w) and nnorm(W, w - T(e1)) < nnorm(W, y) * power(real(1) / 2, k + 1)) = auto(nw)
                            w2: any(implies(w in nset(W), x1 in nset(V) and nnorm(V, x1) <= M * nnorm(W, w) and nnorm(W, w - T(x1)) < nnorm(W, y) * power(real(1) / 2, k + 1)) for x1 in va) = by(im0, witness=e1)
                        w3: any(implies(w in nset(W), x1 in nset(V) and nnorm(V, x1) <= M * nnorm(W, w) and nnorm(W, w - T(x1)) < nnorm(W, y) * power(real(1) / 2, k + 1)) for x1 in va) = by(taut, w1, w2)
                    exx: all(any(implies(w in nset(W), x1 in nset(V) and nnorm(V, x1) <= M * nnorm(W, w) and nnorm(W, w - T(x1)) < nnorm(W, y) * power(real(1) / 2, k + 1)) for x1 in va) for w in vb) = auto(w3)
                    sg: any(all(implies(w in nset(W), g(w) in nset(V) and nnorm(V, g(w)) <= M * nnorm(W, w) and nnorm(W, w - T(g(w))) < nnorm(W, y) * power(real(1) / 2, k + 1)) for w in vb) for g in Fn[b, a]) = by(L.skolem_thm, exx)
                sga: all(any(all(implies(w in nset(W), g(w) in nset(V) and nnorm(V, g(w)) <= M * nnorm(W, w) and nnorm(W, w - T(g(w))) < nnorm(W, y) * power(real(1) / 2, k + 1)) for w in vb) for g in Fn[b, a]) for k in nat) = auto(sg)
                sgg: any(all(all(implies(w in nset(W), G(k)(w) in nset(V) and nnorm(V, G(k)(w)) <= M * nnorm(W, w) and nnorm(W, w - T(G(k)(w))) < nnorm(W, y) * power(real(1) / 2, k + 1)) for w in vb) for k in nat) for G in Fn[nat, Fn[b, a]]) = by(L.skolem_thm, sga)
                G, hG = choose(sgg)
                s = Fn[nat, Fn[b, b]](lambda k: lambda w: w - T(G(k)(w)))
                rc: any(r(0) == y and all(r(n + 1) == s(n, r(n)) for n in nat) for r in Fn[nat, b]) = banach_recursion(s=s, x0=y)
                r, hr = choose(rc)
                r0: r(0) == y = L.conjD1(hr)
                rs: all(r(n + 1) == s(n, r(n)) for n in nat) = L.conjD2(hr)
                r0w: r(0) in nset(W) = by(r0, yw)
                for m in nat:
                    for w in vb:
                        if w in nset(W):
                            ww: w in nset(W)
                            g2_: G(m)(w) in nset(V) and nnorm(V, G(m)(w)) <= M * nnorm(W, w) and nnorm(W, w - T(G(m)(w))) < nnorm(W, y) * power(real(1) / 2, m + 1) = by(hG, ww)
                            gv: G(m)(w) in nset(V) = L.conjD1(g2_)
                            tg: T(G(m)(w)) in nset(W) = L.bl_in(bl, gv)
                            sb: w - T(G(m)(w)) in nset(W) = L.ns_sub(sw, ww, tg)
                            se: s(m, w) == w - T(G(m)(w)) = auto
                            sc: s(m, w) in nset(W) = by(se, sb)
                clo: all(implies(w in nset(W), s(m, w) in nset(W)) for m in nat for w in vb) = auto(sc)
                for n in nat:
                    m: r(n) in nset(W) = banach_seq_in(S=nset(W), s=s, x=r, n=n)
                rin: all(r(n) in nset(W) for n in nat) = auto(m)
                for n in nat:
                    q: r(n + 1) == s(n, r(n)) = rs
                    q2: s(n, r(n)) == r(n) - T(G(n)(r(n))) = auto
                    rr: r(n + 1) == r(n) - T(G(n)(r(n))) = by(q, q2)
                rrs: all(r(n + 1) == r(n) - T(G(n)(r(n))) for n in nat) = auto(rr)
                for n in nat:
                    rn: r(n) in nset(W) = rin
                    g1_: G(n)(r(n)) in nset(V) and nnorm(V, G(n)(r(n))) <= M * nnorm(W, r(n)) and nnorm(W, r(n) - T(G(n)(r(n)))) < nnorm(W, y) * power(real(1) / 2, n + 1) = by(hG, rn)
                    xi: G(n)(r(n)) in nset(V) = L.conjD1(g1_)
                    xe: nnorm(W, r(n) - T(G(n)(r(n)))) < nnorm(W, y) * power(real(1) / 2, n + 1) = L.conjD2(L.conjD2(g1_))
                    rq: r(n + 1) == r(n) - T(G(n)(r(n))) = rrs
                    ne_: nnorm(W, r(n + 1)) == nnorm(W, r(n) - T(G(n)(r(n)))) = by(rq)
                    nx: nnorm(W, r(n + 1)) <= nnorm(W, y) * power(real(1) / 2, n + 1) = by(linarith, ne_, xe)
                xin: all(G(n)(r(n)) in nset(V) for n in nat) = auto(xi)
                nxs: all(nnorm(W, r(n + 1)) <= nnorm(W, y) * power(real(1) / 2, n + 1) for n in nat) = auto(nx)
                rf0: r(0) == r(0) = auto
                n0e: nnorm(W, r(0)) == nnorm(W, y) = by(r0)
                p0: power(real(1) / 2, 0) == 1 = L.real_nat_power_def_1
                p0m: nnorm(W, y) * power(real(1) / 2, 0) == nnorm(W, y) * 1 = by(p0)
                m1y: nnorm(W, y) * 1 == nnorm(W, y) = ring
                base_: nnorm(W, r(0)) <= nnorm(W, y) * power(real(1) / 2, 0) = by(linarith, n0e, p0m, m1y)
                for n in nat:
                    rb: nnorm(W, r(n)) <= nnorm(W, y) * power(real(1) / 2, n) = banach_halves(a=Fn[nat, real](lambda j: nnorm(W, r(j))), c=nnorm(W, y), n=n)
                rbs: all(nnorm(W, r(n)) <= nnorm(W, y) * power(real(1) / 2, n) for n in nat) = auto(rb)
                c = M * nnorm(W, y)
                c0: 0 <= M * nnorm(W, y) = L.real_le_mul(M0, y0)
                for n in nat:
                    rn: r(n) in nset(W) = rin
                    g1_: G(n)(r(n)) in nset(V) and nnorm(V, G(n)(r(n))) <= M * nnorm(W, r(n)) and nnorm(W, r(n) - T(G(n)(r(n)))) < nnorm(W, y) * power(real(1) / 2, n + 1) = by(hG, rn)
                    xb: nnorm(V, G(n)(r(n))) <= M * nnorm(W, r(n)) = L.conjD1(L.conjD2(g1_))
                    rb1: nnorm(W, r(n)) <= nnorm(W, y) * power(real(1) / 2, n) = rbs
                    m2: M * nnorm(W, r(n)) <= M * (nnorm(W, y) * power(real(1) / 2, n)) = L.real_le_lmul(M0, rb1)
                    as_: M * (nnorm(W, y) * power(real(1) / 2, n)) == M * nnorm(W, y) * power(real(1) / 2, n) = ring
                    xc: nnorm(V, G(n)(r(n))) <= M * nnorm(W, y) * power(real(1) / 2, n) = by(linarith, xb, m2, as_)
                xcs: all(nnorm(V, G(n)(r(n))) <= M * nnorm(W, y) * power(real(1) / 2, n) for n in nat) = auto(xc)
                for n in nat:
                    gs: vec_psum(lambda j: nnorm(V, G(j)(r(j))), n) <= 2 * (M * nnorm(W, y)) - 2 * (M * nnorm(W, y)) * power(real(1) / 2, n) = banach_geom_sum(a=Fn[nat, real](lambda j: nnorm(V, G(j)(r(j)))), c=M * nnorm(W, y), n=n)
                    half: real(0) < 1 / 2 = linarith
                    pp: 0 < power(real(1) / 2, n) = L.real_pow_lt(half)
                    pp0: 0 <= power(real(1) / 2, n) = by(linarith, pp)
                    c2: 0 <= 2 * (M * nnorm(W, y)) = by(linarith, c0)
                    pr: 0 <= 2 * (M * nnorm(W, y)) * power(real(1) / 2, n) = L.real_le_mul(c2, pp0)
                    ub: vec_psum(lambda j: nnorm(V, G(j)(r(j))), n) <= 2 * (M * nnorm(W, y)) = by(linarith, gs, pr)
                ubs: all(vec_psum(lambda j: nnorm(V, G(j)(r(j))), n) <= 2 * (M * nnorm(W, y)) for n in nat) = auto(ub)
                lim: any(l in nset(V) and nlimit(V, vec_psum(lambda j: G(j)(r(j))), l, sequentially) for l in va) = banach_series_converges(V=V, u=Fn[nat, a](lambda j: G(j)(r(j))), B=2 * (M * nnorm(W, y)))
                l, hl = choose(lim)
                lv: l in nset(V) = L.conjD1(hl)
                ll: nlimit(V, vec_psum(lambda j: G(j)(r(j))), l, sequentially) = L.conjD2(hl)
                for n in nat:
                    sm: vec_psum(lambda j: G(j)(r(j)), n) in nset(V) = banach_vec_psum_in(sv, xin)
                    tsm: T(vec_psum(lambda j: G(j)(r(j)), n)) in nset(W) = L.bl_in(bl, sm)
                    tel: T(vec_psum(lambda j: G(j)(r(j)), n)) == y - r(n) = banach_telescope(V=V, W=W, T=T, x=Fn[nat, a](lambda j: G(j)(r(j))), r=r, y=y, n=n)
                sms: all(vec_psum(lambda j: G(j)(r(j)), n) in nset(V) for n in nat) = auto(sm)
                tsms: all(T(vec_psum(lambda j: G(j)(r(j)), n)) in nset(W) for n in nat) = auto(tsm)
                tels: all(T(vec_psum(lambda j: G(j)(r(j)), n)) == y - r(n) for n in nat) = auto(tel)
                tlv: T(l) in nset(W) = L.bl_in(bl, lv)
                tlim: nlimit(W, lambda n: T(vec_psum(lambda j: G(j)(r(j)), n)), T(l), sequentially) = banach_nlimit_bounded_linear(sv, sw, bl, sms, lv, ll)
                nls = banach_nlimit_sequentially(sw, tsms, tlv)
                tq: all(implies(0 < e, any(all(implies(N <= n, nnorm(W, T(vec_psum(lambda j: G(j)(r(j)), n)) - T(l)) < e) for n in nat) for N in nat)) for e in real) = by(nls, tlim)
                for e in real:
                    if 0 < e:
                        ep: 0 < e
                        e2: 0 < e / 2 = by(linarith, ep)
                        ex1: any(all(implies(N <= n, nnorm(W, T(vec_psum(lambda j: G(j)(r(j)), n)) - T(l)) < e / 2) for n in nat) for N in nat) = by(tq, e2)
                        N1, hN1 = choose(ex1)
                        ed: 0 < e / 2 / nnorm(W, y) = L.real_lt_div(e2, yp)
                        ex2: any(all(implies(N <= n, power(real(1) / 2, n) < e / 2 / nnorm(W, y)) for n in nat) for N in nat) = banach_half_small(e=e / 2 / nnorm(W, y))
                        N2, hN2 = choose(ex2)
                        n = N1 + N2
                        le1: N1 <= N1 + N2 = arith
                        le2: N2 <= N1 + N2 = arith
                        a1: nnorm(W, T(vec_psum(lambda j: G(j)(r(j)), N1 + N2)) - T(l)) < e / 2 = by(hN1, le1)
                        a2: power(real(1) / 2, N1 + N2) < e / 2 / nnorm(W, y) = by(hN2, le2)
                        a3: power(real(1) / 2, N1 + N2) <= e / 2 / nnorm(W, y) = by(linarith, a2)
                        a4: nnorm(W, y) * power(real(1) / 2, N1 + N2) <= nnorm(W, y) * (e / 2 / nnorm(W, y)) = L.real_le_lmul(y0, a3)
                        dv: nnorm(W, y) * (e / 2 / nnorm(W, y)) == e / 2 = L.real_div_lmul(nz)
                        a5: nnorm(W, r(N1 + N2)) <= nnorm(W, y) * power(real(1) / 2, N1 + N2) = rbs
                        rn: r(N1 + N2) in nset(W) = rin
                        sn: T(vec_psum(lambda j: G(j)(r(j)), N1 + N2)) in nset(W) = tsms
                        tel: T(vec_psum(lambda j: G(j)(r(j)), N1 + N2)) == y - r(N1 + N2) = tels
                        tr: nnorm(W, T(l) - y) <= nnorm(W, T(l) - T(vec_psum(lambda j: G(j)(r(j)), N1 + N2))) + nnorm(W, T(vec_psum(lambda j: G(j)(r(j)), N1 + N2)) - y) = banach_dist_tri(sw, tlv, sn, yw)
                        sw1: nnorm(W, T(l) - T(vec_psum(lambda j: G(j)(r(j)), N1 + N2))) == nnorm(W, T(vec_psum(lambda j: G(j)(r(j)), N1 + N2)) - T(l)) = L.vs_norm_swap(sw, tlv, sn)
                        sw2: nnorm(W, T(vec_psum(lambda j: G(j)(r(j)), N1 + N2)) - y) == nnorm(W, y - T(vec_psum(lambda j: G(j)(r(j)), N1 + N2))) = L.vs_norm_swap(sw, sn, yw)
                        back: y - (y - r(N1 + N2)) == r(N1 + N2) = banach_sub_back(S=nset(W), y=y, p=r(N1 + N2))
                        bk2: y - T(vec_psum(lambda j: G(j)(r(j)), N1 + N2)) == r(N1 + N2) = by(tel, back)
                        bk3: nnorm(W, y - T(vec_psum(lambda j: G(j)(r(j)), N1 + N2))) == nnorm(W, r(N1 + N2)) = by(bk2)
                        fin: nnorm(W, T(l) - y) <= 0 + e = by(linarith, tr, sw1, sw2, bk3, a1, a5, a4, dv)
                alle: all(implies(0 < e, nnorm(W, T(l) - y) <= 0 + e) for e in real) = auto(fin)
                le0: nnorm(W, T(l) - y) <= 0 = banach_le_epsilon(a=nnorm(W, T(l) - y), b=real(0))
                dm: T(l) - y in nset(W) = L.ns_sub(sw, tlv, yw)
                g0: 0 <= nnorm(W, T(l) - y) = L.ns_nonneg(sw, dm)
                zz: nnorm(W, T(l) - y) == 0 = by(linarith, le0, g0)
                te: T(l) == y = L.vs_definite_eq(sw, dw, tlv, yw, zz)
                for n in nat:
                    sm: vec_psum(lambda j: G(j)(r(j)), n) in nset(V) = sms
                    np: nnorm(V, vec_psum(lambda j: G(j)(r(j)), n)) <= vec_psum(lambda j: nnorm(V, G(j)(r(j))), n) = banach_norm_psum(V=V, u=Fn[nat, a](lambda j: G(j)(r(j))), n=n)
                    u1: vec_psum(lambda j: nnorm(V, G(j)(r(j))), n) <= 2 * (M * nnorm(W, y)) = ubs
                    nb: nnorm(V, vec_psum(lambda j: G(j)(r(j)), n)) <= 2 * (M * nnorm(W, y)) = by(linarith, np, u1)
                al: all(implies(0 <= n, nnorm(V, vec_psum(lambda j: G(j)(r(j)), n)) <= 2 * (M * nnorm(W, y))) for n in nat) = auto(nb)
                evx: any(all(implies(K <= n, nnorm(V, vec_psum(lambda j: G(j)(r(j)), n)) <= 2 * (M * nnorm(W, y))) for n in nat) for K in nat) = by(al, witness=0)
                ev: eventually(lambda n: nnorm(V, vec_psum(lambda j: G(j)(r(j)), n)) <= 2 * (M * nnorm(W, y)), sequentially) = by(L.eventually_sequentially, evx)
                t1: tendsto_real(lambda n: nnorm(V, vec_psum(lambda j: G(j)(r(j)), n)), nnorm(V, l), sequentially) = banach_nlimit_norm(sv, sms, lv, ll)
                nt: ~trivial_limit(sequentially) = L.trivial_limit_sequentially
                lb: nnorm(V, l) <= 2 * (M * nnorm(W, y)) = L.reallim_ubound(t1, nt, ev)
                as2: 2 * (M * nnorm(W, y)) == 2 * M * nnorm(W, y) = ring
                lb2: nnorm(V, l) <= 2 * M * nnorm(W, y) = by(linarith, lb, as2)
                j: l in nset(V) and T(l) == y and nnorm(V, l) <= 2 * M * nnorm(W, y) = L.conjI(lv, L.conjI(te, lb2))
                g2: any(x in nset(V) and T(x) == y and nnorm(V, x) <= 2 * M * nnorm(W, y) for x in va) = by(j, witness=l)
            got: any(x in nset(V) and T(x) == y and nnorm(V, x) <= 2 * M * nnorm(W, y) for x in va) = by(taut, g1, g2)
    ay: all(implies(y in nset(W), any(x in nset(V) and T(x) == y and nnorm(V, x) <= 2 * M * nnorm(W, y) for x in va)) for y in vb) = auto(got)
    K0b: 0 <= 2 * M = by(linarith, M0)
    jj: 0 <= 2 * M and all(implies(y in nset(W), any(x in nset(V) and T(x) == y and nnorm(V, x) <= 2 * M * nnorm(W, y) for x in va)) for y in vb) = L.conjI(K0b, ay)
    return by(jj, witness=2 * M)


@theorem(theory="banach_spaces")
def closed_graph(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", T: "'a ⇒ 'b"):
    """The closed graph theorem: a linear map between definite Banach spaces whose graph is closed is bounded."""
    nv, nw, tm, ta, ts, cl = given(
        is_banach(V), is_banach(W),
        all(implies(x in nset(V), T(x) in nset(W)) for x in va),
        all(implies(x in nset(V), implies(y in nset(V), T(x + y) == T(x) + T(y))) for x in va for y in va),
        all(implies(x in nset(V), T(scale(s, x)) == scale(s, T(x))) for s in real for x in va),
        all(implies(all(u(n) in nset(V) for n in nat), implies(x in nset(V), implies(y in nset(W),
            implies(nlimit(V, u, x, sequentially), implies(nlimit(W, lambda n: T(u(n)), y, sequentially), T(x) == y)))))
            for u in seqs for x in va for y in vb))
    show(bounded_linear(V, W, T))
    bv: is_semi_banach(V) = banach_semi(nv)
    dv: is_definite(V) = banach_definite(nv)
    bw: is_semi_banach(W) = banach_semi(nw)
    dw: is_definite(W) = banach_definite(nw)
    pv: is_semi_nspace(V) and all(implies(ncauchy(V, w0), any(l in nset(V) and nlimit(V, w0, l, sequentially) for l in va)) for w0 in seqs) = by(L.is_semi_banach_def, bv)
    sv: is_semi_nspace(V) = L.conjD1(pv)
    pw: is_semi_nspace(W) and all(implies(ncauchy(W, w0), any(l in nset(W) and nlimit(W, w0, l, sequentially) for l in vb)) for w0 in Fn[nat, b]) = by(L.is_semi_banach_def, bw)
    sw: is_semi_nspace(W) = L.conjD1(pw)
    cv: all(implies(ncauchy(V, w0), any(l in nset(V) and nlimit(V, w0, l, sequentially) for l in va)) for w0 in seqs) = L.conjD2(pv)
    cw: all(implies(ncauchy(W, w0), any(l in nset(W) and nlimit(W, w0, l, sequentially) for l in vb)) for w0 in Fn[nat, b]) = L.conjD2(pw)
    vv: is_vset(nset(V)) = L.ns_vset(sv)
    vw: is_vset(nset(W)) = L.ns_vset(sw)
    N = Fn[a, real](lambda x: nnorm(V, x) + nnorm(W, T(x)))
    es: nset(Pair(nset(V), N)) == nset(V) = by((L.nset_def, L.pair_fst_def_1))
    en: nnorm(Pair(nset(V), N)) == N = by((L.nnorm_def, L.pair_snd_def_1))
    for x in va:
        nx: N(x) == nnorm(V, x) + nnorm(W, T(x)) = auto
        ux: nnorm(Pair(nset(V), N), x) == nnorm(V, x) + nnorm(W, T(x)) = by(en, nx)
    for x in va:
        if x in nset(V):
            xm: x in nset(V)
            tx: T(x) in nset(W) = by(tm, xm)
            a0: 0 <= nnorm(V, x) = L.ns_nonneg(sv, xm)
            b0: 0 <= nnorm(W, T(x)) = L.ns_nonneg(sw, tx)
            n1: N(x) == nnorm(V, x) + nnorm(W, T(x)) = auto
            p0: 0 <= N(x) = by(linarith, a0, b0, n1)
            for y in va:
                if y in nset(V):
                    ym: y in nset(V)
                    ty: T(y) in nset(W) = by(tm, ym)
                    xym: x + y in nset(V) = L.ns_add(sv, xm, ym)
                    ad: T(x + y) == T(x) + T(y) = by(ta, xm, ym)
                    t1: nnorm(V, x + y) <= nnorm(V, x) + nnorm(V, y) = L.ns_triangle(sv, xm, ym)
                    t2: nnorm(W, T(x) + T(y)) <= nnorm(W, T(x)) + nnorm(W, T(y)) = L.ns_triangle(sw, tx, ty)
                    e2: nnorm(W, T(x + y)) == nnorm(W, T(x) + T(y)) = by(ad)
                    n2: N(y) == nnorm(V, y) + nnorm(W, T(y)) = auto
                    n3: N(x + y) == nnorm(V, x + y) + nnorm(W, T(x + y)) = auto
                    tr: N(x + y) <= N(x) + N(y) = by(linarith, t1, t2, e2, n1, n2, n3)
            for s in real:
                sxm: scale(s, x) in nset(V) = L.ns_scale(sv, xm)
                sc1: nnorm(V, scale(s, x)) == abs(s) * nnorm(V, x) = L.ns_scale_norm(sv, xm)
                sc2: nnorm(W, scale(s, T(x))) == abs(s) * nnorm(W, T(x)) = L.ns_scale_norm(sw, tx)
                te: T(scale(s, x)) == scale(s, T(x)) = by(ts, xm)
                e3: nnorm(W, T(scale(s, x))) == nnorm(W, scale(s, T(x))) = by(te)
                n4: N(scale(s, x)) == nnorm(V, scale(s, x)) + nnorm(W, T(scale(s, x))) = auto
                d1: abs(s) * N(x) == abs(s) * (nnorm(V, x) + nnorm(W, T(x))) = by(n1)
                d2: abs(s) * (nnorm(V, x) + nnorm(W, T(x))) == abs(s) * nnorm(V, x) + abs(s) * nnorm(W, T(x)) = ring
                sn: N(scale(s, x)) == abs(s) * N(x) = by(linarith, n4, sc1, e3, sc2, d1, d2)
    c1: all(implies(x in nset(V), 0 <= N(x)) for x in va) = auto(p0)
    c2: all(implies(x in nset(V), implies(y in nset(V), N(x + y) <= N(x) + N(y))) for x in va for y in va) = auto(tr)
    c3: all(implies(x in nset(V), N(scale(s, x)) == abs(s) * N(x)) for s in real for x in va) = auto(sn)
    nm: is_seminorm(nset(V), N) = L.nm_intro(c1, c2, c3)
    vs2: is_vset(nset(Pair(nset(V), N))) = by(es, vv)
    nm2: is_seminorm(nset(Pair(nset(V), N)), nnorm(Pair(nset(V), N))) = by(es, en, nm)
    su: is_semi_nspace(Pair(nset(V), N)) = L.ns_intro(vs2, nm2)
    for x in va:
        if x in nset(V):
            for y in va:
                if y in nset(V):
                    xm: x in nset(V)
                    ym: y in nset(V)
                    tx: T(x) in nset(W) = by(tm, xm)
                    ty: T(y) in nset(W) = by(tm, ym)
                    my: scale(-1, y) in nset(V) = L.ns_scale(sv, ym)
                    d0: x - y == x + scale(-1, y) = L.vs_minus(vv)
                    a1: T(x + scale(-1, y)) == T(x) + T(scale(-1, y)) = by(ta, xm, my)
                    a2: T(scale(-1, y)) == scale(-1, T(y)) = by(ts, ym)
                    d3: T(x) - T(y) == T(x) + scale(-1, T(y)) = L.vs_minus(vw)
                    a3: T(x - y) == T(x + scale(-1, y)) = by(d0)
                    a4: T(x - y) == T(x) + scale(-1, T(y)) = by(a3, a1, a2)
                    td: T(x - y) == T(x) - T(y) = by(a4, d3)
    tdiff: all(implies(x in nset(V), implies(y in nset(V), T(x - y) == T(x) - T(y))) for x in va for y in va) = auto(td)
    for u in seqs:
        if ncauchy(Pair(nset(V), N), u):
            cu: ncauchy(Pair(nset(V), N), u)
            q = banach_ncauchy_parts(cu)
            um0: all(u(n) in nset(Pair(nset(V), N)) for n in nat) = L.conjD1(q)
            for n in nat:
                a: u(n) in nset(Pair(nset(V), N)) = um0
                uv: u(n) in nset(V) = by(es, a)
                tu: T(u(n)) in nset(W) = by(tm, uv)
            um: all(u(n) in nset(V) for n in nat) = auto(uv)
            tum: all(T(u(n)) in nset(W) for n in nat) = auto(tu)
            cc: all(implies(0 < e, any(all(all(implies(M <= i, implies(M <= j, nnorm(Pair(nset(V), N), u(i) - u(j)) < e)) for j in nat) for i in nat) for M in nat)) for e in real) = L.conjD2(q)
            for e in real:
                if 0 < e:
                    ex: any(all(all(implies(M <= i, implies(M <= j, nnorm(Pair(nset(V), N), u(i) - u(j)) < e)) for j in nat) for i in nat) for M in nat) = by(cc)
                    M, hM = choose(ex)
                    for i in nat:
                        for j in nat:
                            if M <= i:
                                if M <= j:
                                    li: M <= i
                                    lj: M <= j
                                    h1: nnorm(Pair(nset(V), N), u(i) - u(j)) < e = by(hM, li, lj)
                                    ui: u(i) in nset(V) = um
                                    uj: u(j) in nset(V) = um
                                    dm: u(i) - u(j) in nset(V) = L.ns_sub(sv, ui, uj)
                                    tdm: T(u(i) - u(j)) in nset(W) = by(tm, dm)
                                    spl: nnorm(Pair(nset(V), N), u(i) - u(j)) == nnorm(V, u(i) - u(j)) + nnorm(W, T(u(i) - u(j))) = by(ux)
                                    g1: 0 <= nnorm(V, u(i) - u(j)) = L.ns_nonneg(sv, dm)
                                    g2: 0 <= nnorm(W, T(u(i) - u(j))) = L.ns_nonneg(sw, tdm)
                                    te: T(u(i) - u(j)) == T(u(i)) - T(u(j)) = by(tdiff, ui, uj)
                                    e4: nnorm(W, T(u(i)) - T(u(j))) == nnorm(W, T(u(i) - u(j))) = by(te)
                                    r1: nnorm(V, u(i) - u(j)) < e = by(linarith, h1, spl, g2)
                                    r2: nnorm(W, T(u(i)) - T(u(j))) < e = by(linarith, h1, spl, g1, e4)
                    k1: all(all(implies(M <= i, implies(M <= j, nnorm(V, u(i) - u(j)) < e)) for j in nat) for i in nat) = auto(r1)
                    k2: all(all(implies(M <= i, implies(M <= j, nnorm(W, T(u(i)) - T(u(j))) < e)) for j in nat) for i in nat) = auto(r2)
                    m1: any(all(all(implies(M <= i, implies(M <= j, nnorm(V, u(i) - u(j)) < e)) for j in nat) for i in nat) for M in nat) = by(k1, witness=M)
                    m2: any(all(all(implies(M <= i, implies(M <= j, nnorm(W, T(u(i)) - T(u(j))) < e)) for j in nat) for i in nat) for M in nat) = by(k2, witness=M)
            v2: all(implies(0 < e, any(all(all(implies(M <= i, implies(M <= j, nnorm(V, u(i) - u(j)) < e)) for j in nat) for i in nat) for M in nat)) for e in real) = auto(m1)
            w2: all(implies(0 < e, any(all(all(implies(M <= i, implies(M <= j, nnorm(W, T(u(i)) - T(u(j))) < e)) for j in nat) for i in nat) for M in nat)) for e in real) = auto(m2)
            jv: all(u(n) in nset(V) for n in nat) and all(implies(0 < e, any(all(all(implies(M <= i, implies(M <= j, nnorm(V, u(i) - u(j)) < e)) for j in nat) for i in nat) for M in nat)) for e in real) = L.conjI(um, v2)
            jw: all(T(u(n)) in nset(W) for n in nat) and all(implies(0 < e, any(all(all(implies(M <= i, implies(M <= j, nnorm(W, T(u(i)) - T(u(j))) < e)) for j in nat) for i in nat) for M in nat)) for e in real) = L.conjI(tum, w2)
            cuv: ncauchy(V, u) = by(L.ncauchy_def, jv)
            cuw: ncauchy(W, lambda n: T(u(n))) = by(L.ncauchy_def, jw)
            ev: any(l in nset(V) and nlimit(V, u, l, sequentially) for l in va) = by(cv, cuv)
            ew: any(m in nset(W) and nlimit(W, lambda n: T(u(n)), m, sequentially) for m in vb) = by(cw, cuw)
            l, hl = choose(ev)
            m, hm = choose(ew)
            lm: l in nset(V) = L.conjD1(hl)
            nl: nlimit(V, u, l, sequentially) = L.conjD2(hl)
            mm: m in nset(W) = L.conjD1(hm)
            nm_: nlimit(W, lambda n: T(u(n)), m, sequentially) = L.conjD2(hm)
            tl: T(l) == m = by(cl, um, lm, mm, nl, nm_)
            a0: tendsto_real(lambda n: nnorm(V, u(n) - l), 0, sequentially) = banach_nlimit_norm_null(nl)
            b0: tendsto_real(lambda n: nnorm(W, T(u(n)) - m), 0, sequentially) = banach_nlimit_norm_null(nm_)
            s0: tendsto_real(lambda n: nnorm(V, u(n) - l) + nnorm(W, T(u(n)) - m), 0 + 0, sequentially) = L.reallim_add(a0, b0)
            z: real(0) + 0 == 0 = ring
            s1: tendsto_real(lambda n: nnorm(V, u(n) - l) + nnorm(W, T(u(n)) - m), 0, sequentially) = by(z, s0)
            lu: l in nset(Pair(nset(V), N)) = by(es, lm)
            for n in nat:
                p: u(n) in nset(V) = um
                pu: u(n) in nset(Pair(nset(V), N)) = um0
                dm: u(n) - l in nset(V) = L.ns_sub(sv, p, lm)
                spl: nnorm(Pair(nset(V), N), u(n) - l) == nnorm(V, u(n) - l) + nnorm(W, T(u(n) - l)) = by(ux)
                te: T(u(n) - l) == T(u(n)) - T(l) = by(tdiff, p, lm)
                te2: T(u(n) - l) == T(u(n)) - m = by(te, tl)
                e5: nnorm(W, T(u(n) - l)) == nnorm(W, T(u(n)) - m) = by(te2)
                le: nnorm(Pair(nset(V), N), u(n) - l) <= nnorm(V, u(n) - l) + nnorm(W, T(u(n)) - m) = by(linarith, spl, e5)
            sm: all(u(n) in nset(Pair(nset(V), N)) for n in nat) = auto(pu)
            le_: all(nnorm(Pair(nset(V), N), u(n) - l) <= nnorm(V, u(n) - l) + nnorm(W, T(u(n)) - m) for n in nat) = auto(le)
            nu: nlimit(Pair(nset(V), N), u, l, sequentially) = banach_nlimit_squeeze(su, sm, lu, le_, s1)
            j: l in nset(Pair(nset(V), N)) and nlimit(Pair(nset(V), N), u, l, sequentially) = L.conjI(lu, nu)
            r: any(k in nset(Pair(nset(V), N)) and nlimit(Pair(nset(V), N), u, k, sequentially) for k in va) = by(j, witness=l)
    cpw: all(implies(ncauchy(Pair(nset(V), N), u), any(k in nset(Pair(nset(V), N)) and nlimit(Pair(nset(V), N), u, k, sequentially) for k in va)) for u in seqs) = auto(r)
    fin: is_semi_nspace(Pair(nset(V), N)) and all(implies(ncauchy(Pair(nset(V), N), u), any(k in nset(Pair(nset(V), N)) and nlimit(Pair(nset(V), N), u, k, sequentially) for k in va)) for u in seqs) = L.conjI(su, cpw)
    bu: is_semi_banach(Pair(nset(V), N)) = by(L.is_semi_banach_def, fin)
    I = Fn[a, a](lambda x: x)
    for x in va:
        ix: I(x) == x = auto
    for x in va:
        if x in nset(Pair(nset(V), N)):
            xu: x in nset(Pair(nset(V), N))
            xm: x in nset(V) = by(es, xu)
            ie: I(x) == x = auto
            im: I(x) in nset(V) = by(ie, xm)
            tx: T(x) in nset(W) = by(tm, xm)
            b0: 0 <= nnorm(W, T(x)) = L.ns_nonneg(sw, tx)
            sp: nnorm(Pair(nset(V), N), x) == nnorm(V, x) + nnorm(W, T(x)) = by(ux)
            i2: nnorm(V, I(x)) == nnorm(V, x) = by(ie)
            bd: nnorm(V, I(x)) <= 1 * nnorm(Pair(nset(V), N), x) = by(linarith, i2, sp, b0)
            for y in va:
                if y in nset(Pair(nset(V), N)):
                    ad: I(x + y) == I(x) + I(y) = auto
            for s in real:
                sc: I(scale(s, x)) == scale(s, I(x)) = auto
    h1: all(implies(x in nset(Pair(nset(V), N)), I(x) in nset(V)) for x in va) = auto(im)
    h2: all(implies(x in nset(Pair(nset(V), N)), implies(y in nset(Pair(nset(V), N)), I(x + y) == I(x) + I(y))) for x in va for y in va) = auto(ad)
    h3: all(implies(x in nset(Pair(nset(V), N)), I(scale(s, x)) == scale(s, I(x))) for s in real for x in va) = auto(sc)
    h4: all(implies(x in nset(Pair(nset(V), N)), nnorm(V, I(x)) <= 1 * nnorm(Pair(nset(V), N), x)) for x in va) = auto(bd)
    one: real(0) <= 1 = linarith
    bi: bounded_linear(Pair(nset(V), N), V, I) = L.bl_intro(h1, h2, h3, one, h4)
    for y in va:
        if y in nset(V):
            ym: y in nset(V)
            yu: y in nset(Pair(nset(V), N)) = by(es, ym)
            iy: I(y) == y = auto
            jj: y in nset(Pair(nset(V), N)) and I(y) == y = L.conjI(yu, iy)
            g: any(x in nset(Pair(nset(V), N)) and I(x) == y for x in va) = by(jj, witness=y)
    onto: all(implies(y in nset(V), any(x in nset(Pair(nset(V), N)) and I(x) == y for x in va)) for y in va) = auto(g)
    om0 = open_mapping(V=Pair(nset(V), N), W=V, T=I)
    om: any(0 <= K and all(implies(y in nset(V), any(x in nset(Pair(nset(V), N)) and I(x) == y and nnorm(Pair(nset(V), N), x) <= K * nnorm(V, y) for x in va)) for y in va) for K in real) = by(om0, bu, nv, bi, onto)
    K, hK = choose(om)
    K0: 0 <= K = L.conjD1(hK)
    Ks: all(implies(y in nset(V), any(x in nset(Pair(nset(V), N)) and I(x) == y and nnorm(Pair(nset(V), N), x) <= K * nnorm(V, y) for x in va)) for y in va) = L.conjD2(hK)
    for y in va:
        if y in nset(V):
            ym: y in nset(V)
            ex2: any(x in nset(Pair(nset(V), N)) and I(x) == y and nnorm(Pair(nset(V), N), x) <= K * nnorm(V, y) for x in va) = by(Ks, ym)
            x, hx = choose(ex2)
            e1: I(x) == y = L.conjD1(L.conjD2(hx))
            e2: nnorm(Pair(nset(V), N), x) <= K * nnorm(V, y) = L.conjD2(L.conjD2(hx))
            ixx: I(x) == x = auto
            xy: x == y = by(e1, ixx)
            e3: nnorm(Pair(nset(V), N), y) <= K * nnorm(V, y) = by(e2, xy)
            sp: nnorm(Pair(nset(V), N), y) == nnorm(V, y) + nnorm(W, T(y)) = ux
            n0: 0 <= nnorm(V, y) = L.ns_nonneg(sv, ym)
            fb: nnorm(W, T(y)) <= K * nnorm(V, y) = by(linarith, e3, sp, n0)
    tb: all(implies(y in nset(V), nnorm(W, T(y)) <= K * nnorm(V, y)) for y in va) = auto(fb)
    return L.bl_intro(tm, ta, ts, K0, tb)


@theorem(theory="banach_spaces")
def banach_ratio_le(a: "nat ⇒ real", c: real, q: real, n: nat):
    """Terms that shrink by a fixed factor lie below a geometric sequence."""
    q0, h0, hs = given(0 <= q, a(0) <= c, all(a(m + 1) <= q * a(m) for m in nat))
    show(a(n) <= c * power(q, n))
    match n:
        case 0:
            p: power(q, 0) == 1 = L.real_nat_power_def_1
            e: c * power(q, 0) == c * 1 = by(p)
            e2: c * 1 == c = ring
            return by(linarith, h0, e, e2)
        case Suc(k):
            ih: a(k) <= c * power(q, k) = banach_ratio_le(a=a, c=c, q=q, n=k)
            st: a(k + 1) <= q * a(k) = hs
            m: q * a(k) <= q * (c * power(q, k)) = L.real_le_lmul(q0, ih)
            sk: k + 1 == Suc(k) = arith
            pw: power(q, Suc(k)) == q * power(q, k) = L.real_nat_power_def_2
            pw2: power(q, k + 1) == q * power(q, k) = by(sk, pw)
            e3: c * power(q, k + 1) == c * (q * power(q, k)) = by(pw2)
            e4: c * (q * power(q, k)) == q * (c * power(q, k)) = ring
            return by(linarith, st, m, e3, e4)


@theorem(theory="banach_spaces")
def banach_ratio_sum(a: "nat ⇒ real", c: real, q: real, n: nat):
    """Partial sums of terms below a geometric sequence with ratio at most 1."""
    q1, hs = given(q <= 1, all(a(j) <= c * power(q, j) for j in nat))
    show((1 - q) * vec_psum(a, n) <= c - c * power(q, n))
    match n:
        case 0:
            e1: vec_psum(a, 0) == scale(0, a(0)) = L.vec_psum_def_1
            e2: scale(0, a(0)) == 0 * a(0) = L.real_scale_def
            e3: vec_psum(a, 0) == 0 * a(0) = by(e1, e2)
            e4: (1 - q) * vec_psum(a, 0) == (1 - q) * (0 * a(0)) = by(e3)
            e5: (1 - q) * (0 * a(0)) == 0 = ring
            p: power(q, 0) == 1 = L.real_nat_power_def_1
            e6: c * power(q, 0) == c * 1 = by(p)
            e7: c * 1 == c = ring
            return by(linarith, e4, e5, e6, e7)
        case Suc(k):
            ih: (1 - q) * vec_psum(a, k) <= c - c * power(q, k) = banach_ratio_sum(a=a, c=c, q=q, n=k)
            sk: k + 1 == Suc(k) = arith
            s1: vec_psum(a, Suc(k)) == vec_psum(a, k) + a(k) = L.vec_psum_def_2
            st: vec_psum(a, k + 1) == vec_psum(a, k) + a(k) = by(sk, s1)
            t: a(k) <= c * power(q, k) = hs
            q0: 0 <= 1 - q = by(linarith, q1)
            m: (1 - q) * a(k) <= (1 - q) * (c * power(q, k)) = L.real_le_lmul(q0, t)
            d1: (1 - q) * vec_psum(a, k + 1) == (1 - q) * (vec_psum(a, k) + a(k)) = by(st)
            d2: (1 - q) * (vec_psum(a, k) + a(k)) == (1 - q) * vec_psum(a, k) + (1 - q) * a(k) = ring
            pw: power(q, Suc(k)) == q * power(q, k) = L.real_nat_power_def_2
            pw2: power(q, k + 1) == q * power(q, k) = by(sk, pw)
            d3: c * power(q, k + 1) == c * (q * power(q, k)) = by(pw2)
            d4: (1 - q) * (c * power(q, k)) == c * power(q, k) - c * (q * power(q, k)) = ring
            return by(linarith, ih, m, d1, d2, d3, d4)


@theorem(theory="banach_spaces")
def banach_neumann_shift(V: "('a set, 'a ⇒ real) prod", T: "'a ⇒ 'a", x: "nat ⇒ 'a", n: nat):
    """The partial sums of the iterates of T solve their own recursion."""
    sv, bl, xm, rec = given(is_semi_nspace(V), bounded_linear(V, V, T), all(x(i) in nset(V) for i in nat),
                            all(x(m + 1) == T(x(m)) for m in nat))
    show(x(0) + T(vec_psum(x, n)) == vec_psum(x, n + 1))
    match n:
        case 0:
            vv: is_vset(nset(V)) = L.ns_vset(sv)
            x0: x(0) in nset(V) = xm
            a1: vec_psum(x, 0) == scale(0, x(0)) = L.vec_psum_def_1
            a2: T(scale(0, x(0))) == scale(0, T(x(0))) = L.bl_map_scale(bl, x0)
            a3: x(0) + scale(0, T(x(0))) == x(0) = L.vs_add_zero(vv)
            a4: x(0) + T(vec_psum(x, 0)) == x(0) = by(a1, a2, a3)
            s1: vec_psum(x, Suc(0)) == vec_psum(x, 0) + x(0) = L.vec_psum_def_2
            sk: 0 + 1 == Suc(0) = arith
            a5: scale(0, x(0)) + x(0) == x(0) = L.vs_zero_add(vv)
            a6: vec_psum(x, Suc(0)) == x(0) = by(s1, a1, a5)
            a7: vec_psum(x, 0 + 1) == x(0) = by(sk, a6)
            return by(a4, a7)
        case Suc(k):
            vv: is_vset(nset(V)) = L.ns_vset(sv)
            ih: x(0) + T(vec_psum(x, k)) == vec_psum(x, k + 1) = banach_neumann_shift(V=V, T=T, x=x, n=k)
            sk: k + 1 == Suc(k) = arith
            s1: vec_psum(x, Suc(k)) == vec_psum(x, k) + x(k) = L.vec_psum_def_2
            st: vec_psum(x, k + 1) == vec_psum(x, k) + x(k) = by(sk, s1)
            m1: vec_psum(x, k) in nset(V) = banach_vec_psum_in(sv, xm)
            m2: x(k) in nset(V) = xm
            ad: T(vec_psum(x, k) + x(k)) == T(vec_psum(x, k)) + T(x(k)) = L.bl_map_add(bl, m1, m2)
            rk: x(k + 1) == T(x(k)) = rec
            b1: T(vec_psum(x, k + 1)) == T(vec_psum(x, k)) + x(k + 1) = by(st, ad, rk)
            as_: x(0) + T(vec_psum(x, k)) + x(k + 1) == x(0) + (T(vec_psum(x, k)) + x(k + 1)) = L.vs_assoc(vv)
            b2: x(0) + T(vec_psum(x, k + 1)) == x(0) + (T(vec_psum(x, k)) + x(k + 1)) = by(b1)
            b3: x(0) + T(vec_psum(x, k + 1)) == vec_psum(x, k + 1) + x(k + 1) = by(b2, as_, ih)
            sk2: k + 1 + 1 == Suc(k + 1) = arith
            s2: vec_psum(x, Suc(k + 1)) == vec_psum(x, k + 1) + x(k + 1) = L.vec_psum_def_2
            st2: vec_psum(x, k + 1 + 1) == vec_psum(x, k + 1) + x(k + 1) = by(sk2, s2)
            return by(b3, st2)


@theorem(theory="banach_spaces")
def banach_neumann_solve(V: "('a set, 'a ⇒ real) prod", T: "'a ⇒ 'a", x: "nat ⇒ 'a"):
    """The sum of the iterates of a map of norm below 1 solves l - T l = x(0)."""
    bv, dv, bl, q1, x0, rec = given(is_semi_banach(V), is_definite(V), bounded_linear(V, V, T), op_norm(V, V, T) < 1,
                                    x(0) in nset(V), all(x(m + 1) == T(x(m)) for m in nat))
    show(any(l in nset(V) and nlimit(V, vec_psum(x), l, sequentially) and l - T(l) == x(0) for l in va))
    pv: is_semi_nspace(V) and all(implies(ncauchy(V, w0), any(l in nset(V) and nlimit(V, w0, l, sequentially) for l in va)) for w0 in seqs) = by(L.is_semi_banach_def, bv)
    sv: is_semi_nspace(V) = L.conjD1(pv)
    vv: is_vset(nset(V)) = L.ns_vset(sv)
    ob = op_norm_bound(sv, sv, bl)
    q = op_norm(V, V, T)
    q0: 0 <= op_norm(V, V, T) = L.conjD1(ob)
    tb: all(implies(y in nset(V), nnorm(V, T(y)) <= op_norm(V, V, T) * nnorm(V, y)) for y in va) = L.conjD2(ob)
    s = Fn[nat, Fn[a, a]](lambda m: T)
    for m in nat:
        for y in va:
            if y in nset(V):
                yv: y in nset(V)
                ty: T(y) in nset(V) = L.bl_in(bl, yv)
                se: s(m)(y) == T(y) = auto
                sc: s(m)(y) in nset(V) = by(se, ty)
    clo: all(implies(y in nset(V), s(m)(y) in nset(V)) for m in nat for y in va) = auto(sc)
    for m in nat:
        r1: x(m + 1) == T(x(m)) = rec
        r2: x(m + 1) == s(m)(x(m)) = by(r1)
    recs: all(x(m + 1) == s(m)(x(m)) for m in nat) = auto(r2)
    for n in nat:
        xn: x(n) in nset(V) = banach_seq_in(S=nset(V), s=s, x=x, n=n)
    xm: all(x(n) in nset(V) for n in nat) = auto(xn)
    for m in nat:
        p: x(m) in nset(V) = xm
        r1: x(m + 1) == T(x(m)) = rec
        b1: nnorm(V, T(x(m))) <= op_norm(V, V, T) * nnorm(V, x(m)) = by(tb, p)
        b2: nnorm(V, x(m + 1)) <= op_norm(V, V, T) * nnorm(V, x(m)) = by(r1, b1)
    steps: all(nnorm(V, x(m + 1)) <= op_norm(V, V, T) * nnorm(V, x(m)) for m in nat) = auto(b2)
    a0: nnorm(V, x(0)) <= nnorm(V, x(0)) = by(linarith)
    for n in nat:
        g: nnorm(V, x(n)) <= nnorm(V, x(0)) * power(op_norm(V, V, T), n) = banach_ratio_le(a=Fn[nat, real](lambda j: nnorm(V, x(j))), c=nnorm(V, x(0)), q=op_norm(V, V, T), n=n)
    geo: all(nnorm(V, x(j)) <= nnorm(V, x(0)) * power(op_norm(V, V, T), j) for j in nat) = auto(g)
    q1le: op_norm(V, V, T) <= 1 = by(linarith, q1)
    d0: 0 < 1 - op_norm(V, V, T) = by(linarith, q1)
    c0: 0 <= nnorm(V, x(0)) = L.ns_nonneg(sv, x0)
    for n in nat:
        h: (1 - op_norm(V, V, T)) * vec_psum(lambda j: nnorm(V, x(j)), n) <= nnorm(V, x(0)) - nnorm(V, x(0)) * power(op_norm(V, V, T), n) = banach_ratio_sum(a=Fn[nat, real](lambda j: nnorm(V, x(j))), c=nnorm(V, x(0)), q=op_norm(V, V, T), n=n)
        pp: 0 <= power(op_norm(V, V, T), n) = L.real_pow_le(q0)
        pr: 0 <= nnorm(V, x(0)) * power(op_norm(V, V, T), n) = L.real_le_mul(c0, pp)
        cm: vec_psum(lambda j: nnorm(V, x(j)), n) * (1 - op_norm(V, V, T)) == (1 - op_norm(V, V, T)) * vec_psum(lambda j: nnorm(V, x(j)), n) = ring
        k: vec_psum(lambda j: nnorm(V, x(j)), n) * (1 - op_norm(V, V, T)) <= nnorm(V, x(0)) = by(linarith, h, pr, cm)
        qe: (vec_psum(lambda j: nnorm(V, x(j)), n) <= nnorm(V, x(0)) / (1 - op_norm(V, V, T))) == (vec_psum(lambda j: nnorm(V, x(j)), n) * (1 - op_norm(V, V, T)) <= nnorm(V, x(0))) = L.real_le_rdiv_eq(d0)
        ub: vec_psum(lambda j: nnorm(V, x(j)), n) <= nnorm(V, x(0)) / (1 - op_norm(V, V, T)) = by(qe, k)
    ubs: all(vec_psum(lambda j: nnorm(V, x(j)), n) <= nnorm(V, x(0)) / (1 - op_norm(V, V, T)) for n in nat) = auto(ub)
    lim: any(l in nset(V) and nlimit(V, vec_psum(x), l, sequentially) for l in va) = banach_series_converges(V=V, u=x, B=nnorm(V, x(0)) / (1 - op_norm(V, V, T)))
    l, hl = choose(lim)
    lm: l in nset(V) = L.conjD1(hl)
    ll: nlimit(V, vec_psum(x), l, sequentially) = L.conjD2(hl)
    for n in nat:
        sm1: vec_psum(x, n) in nset(V) = banach_vec_psum_in(sv, xm)
        sm2: vec_psum(x, n + 1) in nset(V) = banach_vec_psum_in(sv, xm)
    s0m: all(vec_psum(x, n) in nset(V) for n in nat) = auto(sm1)
    s1m: all(vec_psum(x, n + 1) in nset(V) for n in nat) = auto(sm2)
    n0 = banach_nlimit_sequentially(sv, s0m, lm)
    n1 = banach_nlimit_sequentially(sv, s1m, lm)
    tq: all(implies(0 < e, any(all(implies(N <= n, nnorm(V, vec_psum(x, n) - l) < e) for n in nat) for N in nat)) for e in real) = by(n0, ll)
    for e in real:
        if 0 < e:
            ep: 0 < e
            ex1: any(all(implies(N <= n, nnorm(V, vec_psum(x, n) - l) < e) for n in nat) for N in nat) = by(tq, ep)
            N, hN = choose(ex1)
            for n in nat:
                if N <= n:
                    le0: N <= n
                    le1: N <= n + 1 = arith(le0)
                    r1: nnorm(V, vec_psum(x, n + 1) - l) < e = by(hN, le1)
            al: all(implies(N <= n, nnorm(V, vec_psum(x, n + 1) - l) < e) for n in nat) = auto(r1)
            g: any(all(implies(M <= n, nnorm(V, vec_psum(x, n + 1) - l) < e) for n in nat) for M in nat) = by(al, witness=N)
    tq1: all(implies(0 < e, any(all(implies(M <= n, nnorm(V, vec_psum(x, n + 1) - l) < e) for n in nat) for M in nat)) for e in real) = auto(g)
    shifted: nlimit(V, lambda n: vec_psum(x, n + 1), l, sequentially) = by(n1, tq1)
    tl: T(l) in nset(V) = L.bl_in(bl, lm)
    for n in nat:
        sm: vec_psum(x, n) in nset(V) = banach_vec_psum_in(sv, xm)
        sn: vec_psum(x, n + 1) in nset(V) = banach_vec_psum_in(sv, xm)
        tsm: T(vec_psum(x, n)) in nset(V) = L.bl_in(bl, sm)
        x0n: x(0) in nset(V) = x0
        eq: x(0) + T(vec_psum(x, n)) == vec_psum(x, n + 1) = banach_neumann_shift(V=V, T=T, x=x, n=n)
    sms: all(vec_psum(x, n) in nset(V) for n in nat) = auto(sm)
    sns: all(vec_psum(x, n + 1) in nset(V) for n in nat) = auto(sn)
    tsms: all(T(vec_psum(x, n)) in nset(V) for n in nat) = auto(tsm)
    cms: all(x(0) in nset(V) for n in nat) = auto(x0n)
    tlim: nlimit(V, lambda n: T(vec_psum(x, n)), T(l), sequentially) = banach_nlimit_bounded_linear(sv, sv, bl, sms, lm, ll)
    cst: nlimit(V, lambda n: x(0), x(0), sequentially) = banach_nlimit_const(V=V, l=x(0), net=sequentially)
    sum_: nlimit(V, lambda n: x(0) + T(vec_psum(x, n)), x(0) + T(l), sequentially) = banach_nlimit_add(sv, cms, tsms, x0, tl, cst, tlim)
    eqs: all(x(0) + T(vec_psum(x, n)) == vec_psum(x, n + 1) for n in nat) = auto(eq)
    fe: (lambda n: x(0) + T(vec_psum(x, n))) == (lambda n: vec_psum(x, n + 1)) = L.extension(eqs)
    sum2: nlimit(V, lambda n: vec_psum(x, n + 1), x(0) + T(l), sequentially) = by(fe, sum_)
    nt: ~trivial_limit(sequentially) = L.trivial_limit_sequentially
    xl: x(0) + T(l) in nset(V) = L.ns_add(sv, x0, tl)
    same: l == x(0) + T(l) = banach_nlimit_unique_definite(sv, dv, nt, sns, lm, xl, shifted, sum2)
    cm2: T(l) + x(0) == x(0) + T(l) = L.vs_comm(vv)
    e1: T(l) + x(0) == l = by(cm2, same)
    res: l - T(l) == x(0) = L.vs_sub_eq(vv, e1)
    j: l in nset(V) and nlimit(V, vec_psum(x), l, sequentially) and l - T(l) == x(0) = L.conjI(lm, L.conjI(ll, res))
    return by(j, witness=l)


@theorem(theory="banach_spaces")
def banach_one_sub_inj(V: "('a set, 'a ⇒ real) prod", T: "'a ⇒ 'a", a0: a, b0: a):
    """x - T x determines x when T has norm below 1."""
    sv, dv, bl, q1, am, bm, h = given(is_semi_nspace(V), is_definite(V), bounded_linear(V, V, T), op_norm(V, V, T) < 1,
                                      a0 in nset(V), b0 in nset(V), a0 - T(a0) == b0 - T(b0))
    show(a0 == b0)
    vv: is_vset(nset(V)) = L.ns_vset(sv)
    ta: T(a0) in nset(V) = L.bl_in(bl, am)
    tb: T(b0) in nset(V) = L.bl_in(bl, bm)
    e1: T(a0) + (a0 - T(a0)) == a0 = L.vs_add_sub(vv)
    e1b: T(b0) + (b0 - T(b0)) == b0 = L.vs_add_sub(vv)
    e2: T(b0) + (a0 - T(a0)) == b0 = by(h, e1b)
    e3: T(a0) + (a0 - T(a0)) - (T(b0) + (a0 - T(a0))) == T(a0) - T(b0) + (a0 - T(a0) - (a0 - T(a0))) = L.vs_sub_add4(vv)
    e4: a0 - T(a0) - (a0 - T(a0)) == scale(0, a0) = L.vs_sub_self(vv)
    e5: T(a0) - T(b0) + scale(0, a0) == T(a0) - T(b0) = L.vs_add_zero(vv)
    l1: a0 - b0 == T(a0) + (a0 - T(a0)) - (T(b0) + (a0 - T(a0))) = by(e1, e2)
    dd: a0 - b0 == T(a0) - T(b0) = by(l1, e3, e4, e5)
    dm: a0 - b0 in nset(V) = L.ns_sub(sv, am, bm)
    ls: T(a0 - b0) == T(a0) - T(b0) = L.bl_sub(sv, sv, bl, am, bm)
    ob = op_norm_bound(sv, sv, bl)
    tbd: all(implies(y in nset(V), nnorm(V, T(y)) <= op_norm(V, V, T) * nnorm(V, y)) for y in va) = L.conjD2(ob)
    k1: nnorm(V, T(a0 - b0)) <= op_norm(V, V, T) * nnorm(V, a0 - b0) = by(tbd, dm)
    k2: a0 - b0 == T(a0 - b0) = by(dd, ls)
    k3: nnorm(V, a0 - b0) == nnorm(V, T(a0 - b0)) = by(k2)
    n0: 0 <= nnorm(V, a0 - b0) = L.ns_nonneg(sv, dm)
    d0: 0 < 1 - op_norm(V, V, T) = by(linarith, q1)
    if 0 < nnorm(V, a0 - b0):
        np: 0 < nnorm(V, a0 - b0)
        pr: 0 < (1 - op_norm(V, V, T)) * nnorm(V, a0 - b0) = L.real_lt_mul(d0, np)
        ex: (1 - op_norm(V, V, T)) * nnorm(V, a0 - b0) == nnorm(V, a0 - b0) - op_norm(V, V, T) * nnorm(V, a0 - b0) = ring
        g1: nnorm(V, a0 - b0) == 0 = by(linarith, pr, ex, k1, k3)
    if ~(0 < nnorm(V, a0 - b0)):
        nn: ~(0 < nnorm(V, a0 - b0))
        g2: nnorm(V, a0 - b0) == 0 = by(linarith, nn, n0)
    z: nnorm(V, a0 - b0) == 0 = by(taut, g1, g2)
    return L.vs_definite_eq(sv, dv, am, bm, z)


@theorem(theory="banach_spaces")
def neumann_series(V: "('a set, 'a ⇒ real) prod", T: "'a ⇒ 'a"):
    """The Neumann series: if T has norm below 1 on a definite Banach space, then x - T x = y has the sum of the iterates T^n y as its solution, and the solution map is a bounded linear inverse of 1 - T with norm at most 1 / (1 - norm T)."""
    nv, bl, q1 = given(is_banach(V), bounded_linear(V, V, T), op_norm(V, V, T) < 1)
    show(any(bounded_linear(V, V, S)
             and all(implies(y in nset(V), S(y) - T(S(y)) == y and S(y - T(y)) == y) for y in va)
             and op_norm(V, V, S) <= 1 / (1 - op_norm(V, V, T))
             and all(implies(x(0) in nset(V), implies(all(x(m + 1) == T(x(m)) for m in nat),
                             nlimit(V, vec_psum(x), S(x(0)), sequentially))) for x in seqs)
             for S in Fn[a, a]))
    bv: is_semi_banach(V) = banach_semi(nv)
    dv: is_definite(V) = banach_definite(nv)
    pv: is_semi_nspace(V) and all(implies(ncauchy(V, w0), any(l in nset(V) and nlimit(V, w0, l, sequentially) for l in va)) for w0 in seqs) = by(L.is_semi_banach_def, bv)
    sv: is_semi_nspace(V) = L.conjD1(pv)
    vv: is_vset(nset(V)) = L.ns_vset(sv)
    ob = op_norm_bound(sv, sv, bl)
    q0: 0 <= op_norm(V, V, T) = L.conjD1(ob)
    tbd: all(implies(y in nset(V), nnorm(V, T(y)) <= op_norm(V, V, T) * nnorm(V, y)) for y in va) = L.conjD2(ob)
    d0: 0 < 1 - op_norm(V, V, T) = by(linarith, q1)
    st = Fn[nat, Fn[a, a]](lambda m: T)
    for y in va:
        if y in nset(V):
            ym: y in nset(V)
            exr: any(x(0) == y and all(x(n + 1) == st(n)(x(n)) for n in nat) for x in seqs) = banach_recursion(s=st, x0=y)
            x, hx = choose(exr)
            x0e: x(0) == y = L.conjD1(hx)
            rs: all(x(n + 1) == st(n)(x(n)) for n in nat) = L.conjD2(hx)
            for m in nat:
                r1: x(m + 1) == st(m)(x(m)) = rs
                se: st(m)(x(m)) == T(x(m)) = auto
                r2: x(m + 1) == T(x(m)) = by(r1, se)
            rec: all(x(m + 1) == T(x(m)) for m in nat) = auto(r2)
            x0m: x(0) in nset(V) = by(x0e, ym)
            so: any(l in nset(V) and nlimit(V, vec_psum(x), l, sequentially) and l - T(l) == x(0) for l in va) = banach_neumann_solve(V=V, T=T, x=x)
            l, hl = choose(so)
            lm: l in nset(V) = L.conjD1(hl)
            le: l - T(l) == x(0) = L.conjD2(L.conjD2(hl))
            le2: l - T(l) == y = by(le, x0e)
            j: l in nset(V) and l - T(l) == y = L.conjI(lm, le2)
            im1: implies(y in nset(V), l in nset(V) and l - T(l) == y) = auto(j)
            c1: any(implies(y in nset(V), z in nset(V) and z - T(z) == y) for z in va) = by(im1, witness=l)
        if ~(y in nset(V)):
            nn: ~(y in nset(V))
            im2: implies(y in nset(V), y in nset(V) and y - T(y) == y) = auto(nn)
            c2: any(implies(y in nset(V), z in nset(V) and z - T(z) == y) for z in va) = by(im2, witness=y)
        ex1: any(implies(y in nset(V), z in nset(V) and z - T(z) == y) for z in va) = by(taut, c1, c2)
    exa: all(any(implies(y in nset(V), z in nset(V) and z - T(z) == y) for z in va) for y in va) = auto(ex1)
    sk: any(all(implies(y in nset(V), S(y) in nset(V) and S(y) - T(S(y)) == y) for y in va) for S in Fn[a, a]) = by(L.skolem_thm, exa)
    S, hS = choose(sk)
    for y in va:
        if y in nset(V):
            ym: y in nset(V)
            p: S(y) in nset(V) and S(y) - T(S(y)) == y = by(hS, ym)
            sm: S(y) in nset(V) = L.conjD1(p)
            se: S(y) - T(S(y)) == y = L.conjD2(p)
    Sm: all(implies(y in nset(V), S(y) in nset(V)) for y in va) = auto(sm)
    Se: all(implies(y in nset(V), S(y) - T(S(y)) == y) for y in va) = auto(se)
    for z in va:
        if z in nset(V):
            zm: z in nset(V)
            tz: T(z) in nset(V) = L.bl_in(bl, zm)
            w: z - T(z) in nset(V) = L.ns_sub(sv, zm, tz)
            s1: S(z - T(z)) in nset(V) = by(Sm, w)
            s2: S(z - T(z)) - T(S(z - T(z))) == z - T(z) = by(Se, w)
            inv: S(z - T(z)) == z = banach_one_sub_inj(V=V, T=T, a0=S(z - T(z)), b0=z)
    Si: all(implies(z in nset(V), S(z - T(z)) == z) for z in va) = auto(inv)
    for y in va:
        if y in nset(V):
            for y2 in va:
                if y2 in nset(V):
                    ym: y in nset(V)
                    zm: y2 in nset(V)
                    a1: S(y) in nset(V) = by(Sm, ym)
                    b1: S(y2) in nset(V) = by(Sm, zm)
                    ab: S(y) + S(y2) in nset(V) = L.ns_add(sv, a1, b1)
                    t1: T(S(y) + S(y2)) == T(S(y)) + T(S(y2)) = L.bl_map_add(bl, a1, b1)
                    alg: S(y) + S(y2) - (T(S(y)) + T(S(y2))) == S(y) - T(S(y)) + (S(y2) - T(S(y2))) = L.vs_sub_add4(vv)
                    ey: S(y) - T(S(y)) == y = by(Se, ym)
                    ez: S(y2) - T(S(y2)) == y2 = by(Se, zm)
                    c1: S(y) + S(y2) - T(S(y) + S(y2)) == y + y2 = by(t1, alg, ey, ez)
                    yz: y + y2 in nset(V) = L.ns_add(sv, ym, zm)
                    sa: S(y + y2) in nset(V) = by(Sm, yz)
                    c2: S(y + y2) - T(S(y + y2)) == y + y2 = by(Se, yz)
                    c3: S(y + y2) - T(S(y + y2)) == S(y) + S(y2) - T(S(y) + S(y2)) = by(c1, c2)
                    ad: S(y + y2) == S(y) + S(y2) = banach_one_sub_inj(V=V, T=T, a0=S(y + y2), b0=S(y) + S(y2))
            for c in real:
                ym: y in nset(V)
                a1: S(y) in nset(V) = by(Sm, ym)
                ca: scale(c, S(y)) in nset(V) = L.ns_scale(sv, a1)
                t1: T(scale(c, S(y))) == scale(c, T(S(y))) = L.bl_map_scale(bl, a1)
                alg: scale(c, S(y) - T(S(y))) == scale(c, S(y)) - scale(c, T(S(y))) = L.vs_scale_sub(vv)
                ey: S(y) - T(S(y)) == y = by(Se, ym)
                al2: scale(c, S(y)) - scale(c, T(S(y))) == scale(c, y) = by(alg, ey)
                c1: scale(c, S(y)) - T(scale(c, S(y))) == scale(c, y) = by(t1, al2)
                cy: scale(c, y) in nset(V) = L.ns_scale(sv, ym)
                sa: S(scale(c, y)) in nset(V) = by(Sm, cy)
                c2: S(scale(c, y)) - T(S(scale(c, y))) == scale(c, y) = by(Se, cy)
                c3: S(scale(c, y)) - T(S(scale(c, y))) == scale(c, S(y)) - T(scale(c, S(y))) = by(c1, c2)
                sc: S(scale(c, y)) == scale(c, S(y)) = banach_one_sub_inj(V=V, T=T, a0=S(scale(c, y)), b0=scale(c, S(y)))
    Sadd: all(implies(y in nset(V), implies(y2 in nset(V), S(y + y2) == S(y) + S(y2))) for y in va for y2 in va) = auto(ad)
    Ssc: all(implies(y in nset(V), S(scale(c, y)) == scale(c, S(y))) for c in real for y in va) = auto(sc)
    B = 1 / (1 - op_norm(V, V, T))
    z1: real(0) < 1 = linarith
    Bp: 0 < 1 / (1 - op_norm(V, V, T)) = L.real_lt_div(z1, d0)
    Bpos: 0 <= 1 / (1 - op_norm(V, V, T)) = by(linarith, Bp)
    for y in va:
        if y in nset(V):
            ym: y in nset(V)
            a1: S(y) in nset(V) = by(Sm, ym)
            tsy: T(S(y)) in nset(V) = L.bl_in(bl, a1)
            ey: S(y) - T(S(y)) == y = by(Se, ym)
            back: T(S(y)) + (S(y) - T(S(y))) == S(y) = L.vs_add_sub(vv)
            sp: T(S(y)) + y == S(y) = by(back, ey)
            tr: nnorm(V, T(S(y)) + y) <= nnorm(V, T(S(y))) + nnorm(V, y) = L.ns_triangle(sv, tsy, ym)
            e: nnorm(V, S(y)) == nnorm(V, T(S(y)) + y) = by(sp)
            k1: nnorm(V, T(S(y))) <= op_norm(V, V, T) * nnorm(V, S(y)) = by(tbd, a1)
            ex: nnorm(V, S(y)) * (1 - op_norm(V, V, T)) == nnorm(V, S(y)) - op_norm(V, V, T) * nnorm(V, S(y)) = ring
            k2: nnorm(V, S(y)) * (1 - op_norm(V, V, T)) <= nnorm(V, y) = by(linarith, ex, e, tr, k1)
            dz: ~(1 - op_norm(V, V, T) == 0) = by(linarith, d0)
            inv1: (1 - op_norm(V, V, T)) * (1 / (1 - op_norm(V, V, T))) == 1 = L.real_div_lmul(dz)
            m1: 1 / (1 - op_norm(V, V, T)) * (nnorm(V, S(y)) * (1 - op_norm(V, V, T))) <= 1 / (1 - op_norm(V, V, T)) * nnorm(V, y) = L.real_le_lmul(Bpos, k2)
            as1: 1 / (1 - op_norm(V, V, T)) * (nnorm(V, S(y)) * (1 - op_norm(V, V, T))) == nnorm(V, S(y)) * ((1 - op_norm(V, V, T)) * (1 / (1 - op_norm(V, V, T)))) = ring
            as2: nnorm(V, S(y)) * ((1 - op_norm(V, V, T)) * (1 / (1 - op_norm(V, V, T)))) == nnorm(V, S(y)) * 1 = by(inv1)
            as3: nnorm(V, S(y)) * 1 == nnorm(V, S(y)) = ring
            bd: nnorm(V, S(y)) <= 1 / (1 - op_norm(V, V, T)) * nnorm(V, y) = by(linarith, m1, as1, as2, as3)
    Sb: all(implies(y in nset(V), nnorm(V, S(y)) <= 1 / (1 - op_norm(V, V, T)) * nnorm(V, y)) for y in va) = auto(bd)
    bS: bounded_linear(V, V, S) = L.bl_intro(Sm, Sadd, Ssc, Bpos, Sb)
    nS: op_norm(V, V, S) <= 1 / (1 - op_norm(V, V, T)) = op_norm_least(V=V, W=V, h=S, b=1 / (1 - op_norm(V, V, T)))
    for y in va:
        if y in nset(V):
            ym: y in nset(V)
            f1: S(y) - T(S(y)) == y = by(Se, ym)
            f2: S(y - T(y)) == y = by(Si, ym)
            f: S(y) - T(S(y)) == y and S(y - T(y)) == y = L.conjI(f1, f2)
    P2: all(implies(y in nset(V), S(y) - T(S(y)) == y and S(y - T(y)) == y) for y in va) = auto(f)
    for x in seqs:
        if x(0) in nset(V):
            if all(x(m + 1) == T(x(m)) for m in nat):
                x0m: x(0) in nset(V)
                rec: all(x(m + 1) == T(x(m)) for m in nat)
                so: any(l in nset(V) and nlimit(V, vec_psum(x), l, sequentially) and l - T(l) == x(0) for l in va) = banach_neumann_solve(V=V, T=T, x=x)
                l, hl = choose(so)
                lm: l in nset(V) = L.conjD1(hl)
                ll: nlimit(V, vec_psum(x), l, sequentially) = L.conjD1(L.conjD2(hl))
                le: l - T(l) == x(0) = L.conjD2(L.conjD2(hl))
                sx: S(x(0)) in nset(V) = by(Sm, x0m)
                se: S(x(0)) - T(S(x(0))) == x(0) = by(Se, x0m)
                same0: l - T(l) == S(x(0)) - T(S(x(0))) = by(le, se)
                same: l == S(x(0)) = banach_one_sub_inj(V=V, T=T, a0=l, b0=S(x(0)))
                res: nlimit(V, vec_psum(x), S(x(0)), sequentially) = by(same, ll)
    P4: all(implies(x(0) in nset(V), implies(all(x(m + 1) == T(x(m)) for m in nat), nlimit(V, vec_psum(x), S(x(0)), sequentially))) for x in seqs) = auto(res)
    J: bounded_linear(V, V, S) and all(implies(y in nset(V), S(y) - T(S(y)) == y and S(y - T(y)) == y) for y in va) and op_norm(V, V, S) <= 1 / (1 - op_norm(V, V, T)) and all(implies(x(0) in nset(V), implies(all(x(m + 1) == T(x(m)) for m in nat), nlimit(V, vec_psum(x), S(x(0)), sequentially))) for x in seqs) = L.conjI(bS, L.conjI(P2, L.conjI(nS, P4)))
    return by(J, witness=S)


@theorem(theory="banach_spaces")
def open_mapping_open(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", T: "'a ⇒ 'b", U: "'a set"):
    """The open mapping theorem for open sets: the image of an open set under a bounded linear map of a Banach space onto a definite Banach space is open."""
    bv, nw, bl, onto, op = given(is_semi_banach(V), is_banach(W), bounded_linear(V, W, T),
                                     all(implies(y in nset(W), any(x in nset(V) and T(x) == y for x in va)) for y in vb),
                                     open_in(ntopology(V), U))
    show(open_in(ntopology(W), {y for y in vb if any(x in U and T(x) == y for x in va)}))
    bw: is_semi_banach(W) = banach_semi(nw)
    dw: is_definite(W) = banach_definite(nw)
    pv: is_semi_nspace(V) and all(implies(ncauchy(V, w0), any(l in nset(V) and nlimit(V, w0, l, sequentially) for l in va)) for w0 in seqs) = by(L.is_semi_banach_def, bv)
    sv: is_semi_nspace(V) = L.conjD1(pv)
    pw: is_semi_nspace(W) and all(implies(ncauchy(W, w0), any(l in nset(W) and nlimit(W, w0, l, sequentially) for l in vb)) for w0 in Fn[nat, b]) = by(L.is_semi_banach_def, bw)
    sw: is_semi_nspace(W) = L.conjD1(pw)
    vv: is_vset(nset(V)) = L.ns_vset(sv)
    vw: is_vset(nset(W)) = L.ns_vset(sw)
    ou: U <= nset(V) and all(implies(x in U, any(0 < r and all(implies(z in nset(V), implies(nnorm(V, z - x) < r, z in U)) for z in va) for r in real)) for x in va) = by(L.open_in_ntopology, op)
    sub: U <= nset(V) = L.conjD1(ou)
    balls: all(implies(x in U, any(0 < r and all(implies(z in nset(V), implies(nnorm(V, z - x) < r, z in U)) for z in va) for r in real)) for x in va) = L.conjD2(ou)
    om0 = open_mapping(V=V, W=W, T=T)
    om: any(0 <= K and all(implies(y in nset(W), any(x in nset(V) and T(x) == y and nnorm(V, x) <= K * nnorm(W, y) for x in va)) for y in vb) for K in real) = by(om0, bv, nw, bl, onto)
    K, hK = choose(om)
    K0: 0 <= K = L.conjD1(hK)
    Ks: all(implies(y in nset(W), any(x in nset(V) and T(x) == y and nnorm(V, x) <= K * nnorm(W, y) for x in va)) for y in vb) = L.conjD2(hK)
    I = {y for y in vb if any(x in U and T(x) == y for x in va)}
    for y in vb:
        if y in I:
            yin: y in I
            ey: any(x in U and T(x) == y for x in va) = by(blast, yin)
            x, hx = choose(ey)
            xu: x in U = L.conjD1(hx)
            tx: T(x) == y = L.conjD2(hx)
            xm: x in nset(V) = by(blast, sub, xu)
            txm: T(x) in nset(W) = L.bl_in(bl, xm)
            ym: y in nset(W) = by(tx, txm)
            er: any(0 < r and all(implies(z in nset(V), implies(nnorm(V, z - x) < r, z in U)) for z in va) for r in real) = by(balls, xu)
            r, hr = choose(er)
            r0: 0 < r = L.conjD1(hr)
            rb: all(implies(z in nset(V), implies(nnorm(V, z - x) < r, z in U)) for z in va) = L.conjD2(hr)
            k1: 0 < K + 1 = by(linarith, K0)
            rho: 0 < r / (K + 1) = L.real_lt_div(r0, k1)
            for y2 in vb:
                if y2 in nset(W):
                    if nnorm(W, y2 - y) < r / (K + 1):
                        y2m: y2 in nset(W)
                        near: nnorm(W, y2 - y) < r / (K + 1)
                        dm: y2 - y in nset(W) = L.ns_sub(sw, y2m, ym)
                        eh: any(h in nset(V) and T(h) == y2 - y and nnorm(V, h) <= K * nnorm(W, y2 - y) for h in va) = by(Ks, dm)
                        h, hh = choose(eh)
                        hm: h in nset(V) = L.conjD1(hh)
                        th: T(h) == y2 - y = L.conjD1(L.conjD2(hh))
                        nh: nnorm(V, h) <= K * nnorm(W, y2 - y) = L.conjD2(L.conjD2(hh))
                        n0: 0 <= nnorm(W, y2 - y) = L.ns_nonneg(sw, dm)
                        le: nnorm(W, y2 - y) <= r / (K + 1) = by(linarith, near)
                        m1: K * nnorm(W, y2 - y) <= K * (r / (K + 1)) = L.real_le_lmul(K0, le)
                        nz: ~(K + 1 == 0) = by(linarith, k1)
                        dv: (K + 1) * (r / (K + 1)) == r = L.real_div_lmul(nz)
                        ex: (K + 1) * (r / (K + 1)) == K * (r / (K + 1)) + r / (K + 1) = ring
                        small: nnorm(V, h) < r = by(linarith, nh, m1, dv, ex, rho)
                        zm: x + h in nset(V) = L.ns_add(sv, xm, hm)
                        back: x + h - x == h = L.vs_cancel(vv)
                        nb: nnorm(V, x + h - x) < r = by(back, small)
                        zu: x + h in U = by(rb, zm, nb)
                        ad: T(x + h) == T(x) + T(h) = L.bl_map_add(bl, xm, hm)
                        s1: y + (y2 - y) == y2 = L.vs_add_sub(vw)
                        tz: T(x + h) == y2 = by(ad, tx, th, s1)
                        jz: x + h in U and T(x + h) == y2 = L.conjI(zu, tz)
                        in_: any(z in U and T(z) == y2 for z in va) = by(jz, witness=x + h)
                        mem: y2 in I = by(blast, in_)
            al: all(implies(y2 in nset(W), implies(nnorm(W, y2 - y) < r / (K + 1), y2 in I)) for y2 in vb) = auto(mem)
            j: 0 < r / (K + 1) and all(implies(y2 in nset(W), implies(nnorm(W, y2 - y) < r / (K + 1), y2 in I)) for y2 in vb) = L.conjI(rho, al)
            ball: any(0 < s and all(implies(y2 in nset(W), implies(nnorm(W, y2 - y) < s, y2 in I)) for y2 in vb) for s in real) = by(j, witness=r / (K + 1))
    sw_: all(implies(y in I, y in nset(W)) for y in vb) = auto(ym)
    ss: I <= nset(W) = by(blast, sw_)
    bs: all(implies(y in I, any(0 < s and all(implies(y2 in nset(W), implies(nnorm(W, y2 - y) < s, y2 in I)) for y2 in vb) for s in real)) for y in vb) = auto(ball)
    fin: I <= nset(W) and all(implies(y in I, any(0 < s and all(implies(y2 in nset(W), implies(nnorm(W, y2 - y) < s, y2 in I)) for y2 in vb) for s in real)) for y in vb) = L.conjI(ss, bs)
    return by(L.open_in_ntopology, fin)


NEW = [
    ('ntopology', {'name': 'banach_norm_diff', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': ['is_semi_nspace V ', '⟶ x ∈ nset V ⟶ y ∈ nset V ⟶ abs (nnorm V x - nnorm V y) ≤ nnorm V (x - y)']}),
    ('banach_norm_diff', {'name': 'banach_nlimit_squeeze', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'l': "'a", 'g': "'t ⇒ real", 'net': "'t net"}, 'prop': ['is_semi_nspace V ', '⟶ (∀x. f x ∈ nset V) ', '   ⟶ l ∈ nset V ', '      ⟶ (∀x. nnorm V (f x - l) ≤ g x) ⟶ tendsto_real g 0 net ⟶ nlimit V f l net']}),
    ('banach_nlimit_squeeze', {'name': 'banach_nlimit_norm_null', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'l': "'a", 'net': "'t net"}, 'prop': 'nlimit V f l net ⟶ tendsto_real (λx. nnorm V (f x - l)) 0 net'}),
    ('banach_nlimit_norm_null', {'name': 'banach_nlimit_const', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'l': "'a", 'net': "'t net"}, 'prop': 'is_semi_nspace V ⟶ l ∈ nset V ⟶ nlimit V (λx. l) l net'}),
    ('banach_nlimit_const', {'name': 'banach_nlimit_add', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'g': "'t ⇒ 'a", 'l': "'a", 'k': "'a", 'net': "'t net"}, 'prop': ['is_semi_nspace V ', '⟶ (∀x. f x ∈ nset V) ', '   ⟶ (∀x. g x ∈ nset V) ', '      ⟶ l ∈ nset V ', '         ⟶ k ∈ nset V ', '            ⟶ nlimit V f l net ⟶ nlimit V g k net ⟶ nlimit V (λx. f x + g x) (l + k) net']}),
    ('banach_nlimit_add', {'name': 'banach_nlimit_scale', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'c0': 'real', 'l': "'a", 'net': "'t net"}, 'prop': ['is_semi_nspace V ', '⟶ (∀x. f x ∈ nset V) ', '   ⟶ l ∈ nset V ⟶ nlimit V f l net ⟶ nlimit V (λx. scale c0 (f x)) (scale c0 l) net']}),
    ('banach_nlimit_scale', {'name': 'banach_vs_sub_sub', 'ty': 'thm', 'vars': {'S': "'a set", 'p': "'a", 'q': "'a", 'l': "'a", 'k': "'a"}, 'prop': 'is_vset S ⟶ p - q - (l - k) = p - l + (k - q)'}),
    ('banach_vs_sub_sub', {'name': 'banach_nlimit_sub', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'g': "'t ⇒ 'a", 'l': "'a", 'k': "'a", 'net': "'t net"}, 'prop': ['is_semi_nspace V ', '⟶ (∀x. f x ∈ nset V) ', '   ⟶ (∀x. g x ∈ nset V) ', '      ⟶ l ∈ nset V ', '         ⟶ k ∈ nset V ', '            ⟶ nlimit V f l net ⟶ nlimit V g k net ⟶ nlimit V (λx. f x - g x) (l - k) net']}),
    ('banach_nlimit_sub', {'name': 'banach_nlimit_bounded_linear', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'h': "'a ⇒ 'b", 'f': "'t ⇒ 'a", 'l': "'a", 'net': "'t net"}, 'prop': ['is_semi_nspace V ', '⟶ is_semi_nspace W ', '   ⟶ bounded_linear V W h ', '      ⟶ (∀x. f x ∈ nset V) ', '         ⟶ l ∈ nset V ⟶ nlimit V f l net ⟶ nlimit W (λx. h (f x)) (h l) net']}),
    ('banach_nlimit_bounded_linear', {'name': 'banach_nlimit_unique', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'l': "'a", 'k': "'a", 'net': "'t net"}, 'prop': ['is_semi_nspace V ', '⟶ ¬(trivial_limit net) ', '   ⟶ (∀x. f x ∈ nset V) ', '      ⟶ l ∈ nset V ', '         ⟶ k ∈ nset V ⟶ nlimit V f l net ⟶ nlimit V f k net ⟶ nnorm V (l - k) = 0']}),
    ('banach_nlimit_unique', {'name': 'banach_nlimit_unique_definite', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'l': "'a", 'k': "'a", 'net': "'t net"}, 'prop': ['is_semi_nspace V ', '⟶ is_definite V ', '   ⟶ ¬(trivial_limit net) ', '      ⟶ (∀x. f x ∈ nset V) ', '         ⟶ l ∈ nset V ⟶ k ∈ nset V ⟶ nlimit V f l net ⟶ nlimit V f k net ⟶ l = k']}),
    ('banach_nlimit_unique_definite', {'name': 'banach_nlimit_norm', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'l': "'a", 'net': "'t net"}, 'prop': ['is_semi_nspace V ', '⟶ (∀x. f x ∈ nset V) ', '   ⟶ l ∈ nset V ⟶ nlimit V f l net ⟶ tendsto_real (λx. nnorm V (f x)) (nnorm V l) net']}),
    ('banach_nlimit_norm', {'name': 'banach_nlimit_sequentially', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'u': "nat ⇒ 'a", 'l': "'a"}, 'prop': ['is_semi_nspace V ', '⟶ (∀n. u n ∈ nset V) ', '   ⟶ l ∈ nset V ', '      ⟶ nlimit V u l sequentially ⟷ ', '         (∀e. 0 < e ⟶ (∃N. ∀n. N ≤ n ⟶ nnorm V (u n - l) < e))']}),
    ('banach_nlimit_sequentially', {'name': 'banach_ncauchy_parts', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'u': "nat ⇒ 'a"}, 'prop': ['ncauchy V u ', '⟶ (∀n. u n ∈ nset V) ∧ ', '   (∀e. 0 < e ⟶ (∃N. ∀i. ∀j. N ≤ i ⟶ N ≤ j ⟶ nnorm V (u i - u j) < e))']}),
    ('banach_ncauchy_parts', {'name': 'banach_nlimit_ncauchy', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'u': "nat ⇒ 'a", 'l': "'a"}, 'prop': ['is_semi_nspace V ', '⟶ (∀n. u n ∈ nset V) ⟶ l ∈ nset V ⟶ nlimit V u l sequentially ⟶ ncauchy V u']}),
    ('banach_nlimit_ncauchy', {'name': 'banach_finite_bound', 'ty': 'thm', 'vars': {'f': 'nat ⇒ real', 'N': 'nat'}, 'prop': '∃B. ∀n. n < N ⟶ f n ≤ B'}),
    ('banach_finite_bound', {'name': 'banach_ncauchy_bounded', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'u': "nat ⇒ 'a"}, 'prop': 'is_semi_nspace V ⟶ ncauchy V u ⟶ (∃B. ∀n. nnorm V (u n) ≤ B)'}),
    ('banach_ncauchy_bounded', {'name': 'banach_cauchy_subsequence', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'u': "nat ⇒ 'a", 'r': 'nat ⇒ nat', 'l': "'a"}, 'prop': ['is_semi_nspace V ', '⟶ ncauchy V u ', '   ⟶ (∀i. ∀j. i < j ⟶ r i < r j) ', '      ⟶ l ∈ nset V ⟶ nlimit V (λn. u (r n)) l sequentially ⟶ nlimit V u l sequentially']}),
    ('banach_cauchy_subsequence', {'name': 'banach_vec_psum_in', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'u': "nat ⇒ 'a", 'n': 'nat'}, 'prop': 'is_semi_nspace V ⟶ (∀i. u i ∈ nset V) ⟶ vec_psum u n ∈ nset V'}),
    ('banach_vec_psum_in', {'name': 'banach_vs_add_sub_swap', 'ty': 'thm', 'vars': {'S': "'a set", 'p': "'a", 'q': "'a", 'l': "'a"}, 'prop': 'is_vset S ⟶ p + q - l = p - l + q'}),
    ('banach_vs_add_sub_swap', {'name': 'banach_psum_increment', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'u': "nat ⇒ 'a", 'i': 'nat', 'k': 'nat'}, 'prop': ['is_semi_nspace V ', '⟶ (∀j. u j ∈ nset V) ', '   ⟶ nnorm V (vec_psum u (i + k) - vec_psum u i) ≤ ', '      vec_psum (λj. nnorm V (u j)) (i + k) - vec_psum (λj. nnorm V (u j)) i']}),
    ('banach_psum_increment', {'name': 'banach_increasing_from', 'ty': 'thm', 'vars': {'u': 'nat ⇒ real', 'n': 'nat'}, 'prop': '(∀k. u k ≤ u (Suc k)) ⟶ u 0 ≤ u n'}),
    ('banach_increasing_from', {'name': 'banach_abs_between', 'ty': 'thm', 'vars': {'l': 'real', 'y': 'real', 'B': 'real'}, 'prop': 'l ≤ y ⟶ y ≤ B ⟶ abs y ≤ max (abs B) (abs l)'}),
    ('banach_abs_between', {'name': 'banach_increasing_bounded', 'ty': 'thm', 'vars': {'u': 'nat ⇒ real', 'B': 'real'}, 'prop': '(∀n. u n ≤ u (Suc n)) ⟶ (∀n. u n ≤ B) ⟶ (∃s. tendsto_real u s sequentially)'}),
    ('banach_increasing_bounded', {'name': 'banach_series_converges', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'u': "nat ⇒ 'a", 'B': 'real'}, 'prop': ['is_semi_banach V ', '⟶ (∀i. u i ∈ nset V) ', '   ⟶ (∀n. vec_psum (λj. nnorm V (u j)) n ≤ B) ', '      ⟶ (∃l. l ∈ nset V ∧ nlimit V (vec_psum u) l sequentially)']}),
    ('banach_series_converges', {'name': 'banach_psum_telescope', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'v': "nat ⇒ 'a", 'w': "nat ⇒ 'a", 'k': 'nat'}, 'prop': ['is_semi_nspace V ', '⟶ (∀i. w i ∈ nset V) ', '   ⟶ v 0 = w 0 ', '      ⟶ (∀i. v (Suc i) = w (Suc i) - w i) ', '         ⟶ (∀i. v i ∈ nset V) ⟶ vec_psum v (Suc k) = w k']}),
    ('banach_psum_telescope', {'name': 'banach_half_powers', 'ty': 'thm', 'vars': {'n': 'nat'}, 'prop': '0 < (1 / 2) ^ n ∧ (1 / 2) ^ Suc n = (1 / 2) ^ n / 2'}),
    ('banach_half_powers', {'name': 'banach_fast_norm_sums', 'ty': 'thm', 'vars': {'a': 'nat ⇒ real', 'k': 'nat'}, 'prop': ['0 ≤ a 0 ', '⟶ (∀i. a (Suc i) ≤ (1 / 2) ^ i) ⟶ vec_psum a (Suc k) ≤ a 0 + 2 - 2 * (1 / 2) ^ k']}),
    ('banach_fast_norm_sums', {'name': 'banach_nat_step', 'ty': 'thm', 'vars': {'r': 'nat ⇒ nat', 'i': 'nat', 'd': 'nat'}, 'prop': '(∀k. r k < r (Suc k)) ⟶ r i < r (i + Suc d)'}),
    ('banach_nat_step', {'name': 'banach_nat_strict', 'ty': 'thm', 'vars': {'r': 'nat ⇒ nat'}, 'prop': '(∀k. r k < r (Suc k)) ⟶ (∀i. ∀j. i < j ⟶ r i < r j)'}),
    ('banach_nat_strict', {'name': 'banach_nat_at', 'ty': 'thm', 'vars': {'P': 'nat ⇒ bool', 'k': 'nat'}, 'prop': 'P 0 ⟶ (∀m. P (Suc m)) ⟶ P k'}),
    ('banach_nat_at', {'name': 'banach_nat_all', 'ty': 'thm', 'vars': {'P': 'nat ⇒ bool'}, 'prop': 'P 0 ⟶ (∀m. P (Suc m)) ⟶ (∀k. P k)'}),
    ('banach_nat_all', {'name': 'banach_complete_of_series', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod"}, 'prop': ['is_semi_nspace V ', '⟶ (∀u. (∀i. u i ∈ nset V) ', '      ⟶ (∃B. ∀n. vec_psum (λj. nnorm V (u j)) n ≤ B) ', '         ⟶ (∃l. l ∈ nset V ∧ nlimit V (vec_psum u) l sequentially)) ', '   ⟶ is_semi_banach V']}),
    ('banach_complete_of_series', {'name': 'banach_of_series', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod"}, 'prop': ['is_semi_nspace V ', '⟶ is_semi_banach V ⟷ ', '   (∀u. (∀i. u i ∈ nset V) ', '      ⟶ (∃B. ∀n. vec_psum (λj. nnorm V (u j)) n ≤ B) ', '         ⟶ (∃l. l ∈ nset V ∧ nlimit V (vec_psum u) l sequentially))']}),
    ('banach_of_series', {'name': 'banach_mcauchy', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'u': "nat ⇒ 'a"}, 'prop': 'is_semi_nspace V ⟶ is_definite V ⟶ mcauchy (nmetric V) u ⟷ ncauchy V u'}),
    ('banach_mcauchy', {'name': 'is_semi_banach_mcomplete', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod"}, 'prop': 'is_semi_nspace V ⟶ is_definite V ⟶ is_semi_banach V ⟷ mcomplete (nmetric V)'}),
    ('is_semi_banach_mcomplete', {'name': 'banach_semi', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod"}, 'prop': 'is_banach V ⟶ is_semi_banach V'}),
    ('banach_semi', {'name': 'banach_definite', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod"}, 'prop': 'is_banach V ⟶ is_definite V'}),
    ('banach_definite', {'name': 'banach_intro', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod"}, 'prop': 'is_semi_banach V ⟶ is_definite V ⟶ is_banach V'}),
    ('banach_intro', {'name': 'is_banach_mcomplete', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod"}, 'prop': 'is_nspace V ⟶ is_banach V ⟷ mcomplete (nmetric V)'}),
    ('is_banach_mcomplete', {'name': 'banach_ntopology_laws', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod"}, 'prop': ['istopology ', '  ({u. u ⊆ nset V ∧ ', '   (∀x. x ∈ u ⟶ (∃r. 0 < r ∧ (∀y. y ∈ nset V ⟶ nnorm V (y - x) < r ⟶ y ∈ u)))})']}),
    ('banach_ntopology_laws', {'name': 'open_in_ntopology', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'u': "'a set"}, 'prop': ['open_in (ntopology V) u ⟷ ', 'u ⊆ nset V ∧ ', '(∀x. x ∈ u ⟶ (∃r. 0 < r ∧ (∀y. y ∈ nset V ⟶ nnorm V (y - x) < r ⟶ y ∈ u)))']}),
    ('open_in_ntopology', {'name': 'topspace_ntopology', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod"}, 'prop': 'topspace (ntopology V) = nset V'}),
    ('topspace_ntopology', {'name': 'ntopology_ball_open', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'x': "'a", 'r': 'real'}, 'prop': ['is_semi_nspace V ', '⟶ x ∈ nset V ⟶ open_in (ntopology V) ({y. y ∈ nset V ∧ nnorm V (y - x) < r})']}),
    ('ntopology_ball_open', {'name': 'limitin_ntopology', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'l': "'a", 'net': "'t net"}, 'prop': ['is_semi_nspace V ', '⟶ limitin (ntopology V) f l net ⟷ ', '   l ∈ nset V ∧ eventually (λx. f x ∈ nset V) net ∧ nlimit V f l net']}),
    ('limitin_ntopology', {'name': 'ntopology_mtopology', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod"}, 'prop': 'is_semi_nspace V ⟶ is_definite V ⟶ ntopology V = mtopology (nmetric V)'}),
    ('ntopology_mtopology', {'name': 'banach_real_cauchy', 'ty': 'thm', 'vars': {'u': 'nat ⇒ real'}, 'prop': 'ncauchy real_line u ⟶ (∃l. tendsto_real u l sequentially)'}),
    ('banach_real_cauchy', {'name': 'is_semi_banach_real_line', 'ty': 'thm', 'vars': {}, 'prop': 'is_semi_banach real_line'}),
    ('is_semi_banach_real_line', {'name': 'banach_vec_limit', 'ty': 'thm', 'vars': {'J': "'a set", 'u': "nat ⇒ 'a ⇒ real"}, 'prop': ['finite J ', '⟶ (∀e. 0 < e ⟶ (∃N. ∀i. ∀j. N ≤ i ⟶ N ≤ j ⟶ vec_norm J (u i - u j) < e)) ', '   ⟶ (∃l. l ∈ vecs J ∧ nlimit (vec_space J) u l sequentially)']}),
    ('banach_vec_limit', {'name': 'is_semi_banach_vec_space', 'ty': 'thm', 'vars': {'J': "'a set"}, 'prop': 'finite J ⟶ is_semi_banach (vec_space J)'}),
    ('is_semi_banach_vec_space', {'name': 'is_semi_banach_coord_space', 'ty': 'thm', 'vars': {'J': "'a set"}, 'prop': 'finite J ⟶ is_semi_banach (coord_space J)'}),
    ('is_semi_banach_coord_space', {'name': 'is_banach_real_line', 'ty': 'thm', 'vars': {}, 'prop': 'is_banach real_line'}),
    ('is_banach_real_line', {'name': 'is_banach_vec_space', 'ty': 'thm', 'vars': {'J': "'a set"}, 'prop': 'finite J ⟶ is_banach (vec_space J)'}),
    ('is_banach_vec_space', {'name': 'banach_subspace_nspace', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'S': "'a set"}, 'prop': ['is_semi_nspace V ', '⟶ S ⊆ nset V ', '   ⟶ (∃x. x ∈ S) ', '      ⟶ (∀x. ∀y. x ∈ S ⟶ y ∈ S ⟶ x + y ∈ S) ', '         ⟶ (∀s. ∀x. x ∈ S ⟶ scale s x ∈ S) ⟶ is_semi_nspace (Pair S (nnorm V))']}),
    ('banach_subspace_nspace', {'name': 'banach_subspace_banach', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'S': "'a set"}, 'prop': ['is_semi_banach V ', '⟶ S ⊆ nset V ', '   ⟶ (∃x. x ∈ S) ', '      ⟶ (∀x. ∀y. x ∈ S ⟶ y ∈ S ⟶ x + y ∈ S) ', '         ⟶ (∀s. ∀x. x ∈ S ⟶ scale s x ∈ S) ', '            ⟶ (∀u. ∀l. (∀n. u n ∈ S) ⟶ l ∈ nset V ⟶ nlimit V u l sequentially ⟶ l ∈ S) ', '               ⟶ is_semi_banach (Pair S (nnorm V))']}),
    ('banach_subspace_banach', {'name': 'banach_abs_tri', 'ty': 'thm', 'vars': {'a0': 'real', 'b0': 'real', 'c0': 'real'}, 'prop': 'abs (a0 - c0) ≤ abs (a0 - b0) + abs (b0 - c0)'}),
    ('banach_abs_tri', {'name': 'banach_continuous_real', 'ty': 'thm', 'vars': {'top': "'a topology", 'f': "'a ⇒ real"}, 'prop': ['continuous_map top euclideanreal f ⟷ ', '(∀x. x ∈ topspace top ', '   ⟶ (∀e. 0 < e ⟶ (∃U. open_in top U ∧ x ∈ U ∧ (∀y. y ∈ U ⟶ abs (f y - f x) < e))))']}),
    ('banach_continuous_real', {'name': 'banach_nonempty', 'ty': 'thm', 'vars': {'S': 'real set', 'x': 'real'}, 'prop': 'x ∈ S ⟶ ¬(S = ∅)'}),
    ('banach_nonempty', {'name': 'banach_cont_parts', 'ty': 'thm', 'vars': {'top': "'a topology"}, 'prop': ['(∀f. f ∈ nset (cont_space top) ⟷ ', '   continuous_map top euclideanreal f ∧ (∃b. ∀x. x ∈ topspace top ⟶ abs (f x) ≤ b)) ∧ ', '(∀f. nnorm (cont_space top) f = ', '   inf ({b. 0 ≤ b ∧ (∀x. x ∈ topspace top ⟶ abs (f x) ≤ b)}))']}),
    ('banach_cont_parts', {'name': 'banach_cont_bounds', 'ty': 'thm', 'vars': {'top': "'a topology", 'f': "'a ⇒ real", 'b': 'real'}, 'prop': ['0 ≤ b ', '⟶ (∀x. x ∈ topspace top ⟶ abs (f x) ≤ b) ', '   ⟶ 0 ≤ nnorm (cont_space top) f ∧ ', '      nnorm (cont_space top) f ≤ b ∧ ', '      (∀x. x ∈ topspace top ⟶ abs (f x) ≤ nnorm (cont_space top) f)']}),
    ('banach_cont_bounds', {'name': 'banach_cont_in', 'ty': 'thm', 'vars': {'top': "'a topology", 'f': "'a ⇒ real", 'b': 'real'}, 'prop': ['continuous_map top euclideanreal f ', '⟶ (∀x. x ∈ topspace top ⟶ abs (f x) ≤ b) ⟶ f ∈ nset (cont_space top)']}),
    ('banach_cont_in', {'name': 'banach_cont_mem', 'ty': 'thm', 'vars': {'top': "'a topology", 'f': "'a ⇒ real"}, 'prop': ['f ∈ nset (cont_space top) ', '⟶ continuous_map top euclideanreal f ∧ ', '   0 ≤ nnorm (cont_space top) f ∧ ', '   (∀x. x ∈ topspace top ⟶ abs (f x) ≤ nnorm (cont_space top) f)']}),
    ('banach_cont_mem', {'name': 'banach_abs_add', 'ty': 'thm', 'vars': {'x': 'real', 'y': 'real'}, 'prop': 'abs (x + y) ≤ abs x + abs y'}),
    ('banach_abs_add', {'name': 'banach_cont_add', 'ty': 'thm', 'vars': {'top': "'a topology", 'f': "'a ⇒ real", 'g': "'a ⇒ real"}, 'prop': ['continuous_map top euclideanreal f ', '⟶ continuous_map top euclideanreal g ⟶ continuous_map top euclideanreal (f + g)']}),
    ('banach_cont_add', {'name': 'banach_cont_scale', 'ty': 'thm', 'vars': {'top': "'a topology", 'f': "'a ⇒ real", 's': 'real'}, 'prop': ['continuous_map top euclideanreal f ', '⟶ continuous_map top euclideanreal (scale s f)']}),
    ('banach_cont_scale', {'name': 'banach_cont_zero', 'ty': 'thm', 'vars': {'top': "'a topology"}, 'prop': ['(∀x. x ∈ topspace top ⟶ abs (0::real) ≤ 0) ∧ ', 'continuous_map top euclideanreal (λx. 0)']}),
    ('banach_cont_zero', {'name': 'is_semi_nspace_cont_space', 'ty': 'thm', 'vars': {'top': "'a topology"}, 'prop': 'is_semi_nspace (cont_space top)'}),
    ('is_semi_nspace_cont_space', {'name': 'banach_abs_sym', 'ty': 'thm', 'vars': {'x': 'real', 'y': 'real'}, 'prop': 'abs (x - y) = abs (y - x)'}),
    ('banach_abs_sym', {'name': 'banach_cont_diff', 'ty': 'thm', 'vars': {'top': "'a topology", 'f': "'a ⇒ real", 'g': "'a ⇒ real", 'x': "'a"}, 'prop': ['f ∈ nset (cont_space top) ', '⟶ g ∈ nset (cont_space top) ', '   ⟶ x ∈ topspace top ⟶ abs (f x - g x) ≤ nnorm (cont_space top) (f - g)']}),
    ('banach_cont_diff', {'name': 'banach_cont_complete', 'ty': 'thm', 'vars': {'top': "'a topology", 'u': "nat ⇒ 'a ⇒ real"}, 'prop': ['ncauchy (cont_space top) u ', '⟶ (∃g. g ∈ nset (cont_space top) ∧ nlimit (cont_space top) u g sequentially)']}),
    ('banach_cont_complete', {'name': 'is_semi_banach_cont_space', 'ty': 'thm', 'vars': {'top': "'a topology"}, 'prop': 'is_semi_banach (cont_space top)'}),
    ('is_semi_banach_cont_space', {'name': 'banach_op_parts', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod"}, 'prop': ['(∀h. h ∈ nset (op_space V W) ⟷ bounded_linear V W h) ∧ ', 'nnorm (op_space V W) = op_norm V W']}),
    ('banach_op_parts', {'name': 'op_norm_least', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'h': "'a ⇒ 'b", 'b': 'real'}, 'prop': '0 ≤ b ⟶ (∀x. x ∈ nset V ⟶ nnorm W (h x) ≤ b * nnorm V x) ⟶ op_norm V W h ≤ b'}),
    ('op_norm_least', {'name': 'op_norm_bound', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'h': "'a ⇒ 'b"}, 'prop': ['is_semi_nspace V ', '⟶ is_semi_nspace W ', '   ⟶ bounded_linear V W h ', '      ⟶ 0 ≤ op_norm V W h ∧ (∀x. x ∈ nset V ⟶ nnorm W (h x) ≤ op_norm V W h * nnorm V x)']}),
    ('op_norm_bound', {'name': 'banach_univ_vset', 'ty': 'thm', 'vars': {'S': "'b set"}, 'prop': "is_vset S ⟶ is_vset (univ::'b set)"}),
    ('banach_univ_vset', {'name': 'is_semi_nspace_op_space', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod"}, 'prop': 'is_semi_nspace V ⟶ is_semi_nspace W ⟶ is_semi_nspace (op_space V W)'}),
    ('is_semi_nspace_op_space', {'name': 'op_norm_compose', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'U': "('c set, 'c ⇒ real) prod", 'h': "'a ⇒ 'b", 'k': "'b ⇒ 'c"}, 'prop': ['is_semi_nspace V ', '⟶ is_semi_nspace W ', '   ⟶ is_semi_nspace U ', '      ⟶ bounded_linear V W h ', '         ⟶ bounded_linear W U k ⟶ op_norm V U (λx. k (h x)) ≤ op_norm W U k * op_norm V W h']}),
    ('op_norm_compose', {'name': 'banach_op_sub', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'h': "'a ⇒ 'b", 'g': "'a ⇒ 'b"}, 'prop': ['is_semi_nspace V ', '⟶ is_semi_nspace W ', '   ⟶ h ∈ nset (op_space V W) ', '      ⟶ g ∈ nset (op_space V W) ', '         ⟶ bounded_linear V W (h - g) ∧ ', '            (∀x. x ∈ nset V ⟶ nnorm W (h x - g x) ≤ nnorm (op_space V W) (h - g) * nnorm V x)']}),
    ('banach_op_sub', {'name': 'banach_op_complete', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'u': "nat ⇒ 'a ⇒ 'b"}, 'prop': ['is_semi_nspace V ', '⟶ is_semi_banach W ', '   ⟶ is_definite W ', '      ⟶ ncauchy (op_space V W) u ', '         ⟶ (∃H. H ∈ nset (op_space V W) ∧ nlimit (op_space V W) u H sequentially)']}),
    ('banach_op_complete', {'name': 'is_semi_banach_op_space', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod"}, 'prop': 'is_semi_nspace V ⟶ is_banach W ⟶ is_semi_banach (op_space V W)'}),
    ('is_semi_banach_op_space', {'name': 'banach_sub_zero', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'y': "'a", 'x': "'a"}, 'prop': 'is_semi_nspace V ⟶ y - scale 0 x = y'}),
    ('banach_sub_zero', {'name': 'bounded_linear_iff_continuous', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'h': "'a ⇒ 'b"}, 'prop': ['is_semi_nspace V ', '⟶ is_semi_nspace W ', '   ⟶ (∀x. x ∈ nset V ⟶ h x ∈ nset W) ', '      ⟶ (∀x. ∀y. x ∈ nset V ⟶ y ∈ nset V ⟶ h (x + y) = h x + h y) ', '         ⟶ (∀c. ∀x. x ∈ nset V ⟶ h (scale c x) = scale c (h x)) ', '            ⟶ continuous_map (ntopology V) (ntopology W) h ⟷ bounded_linear V W h']}),
    ('bounded_linear_iff_continuous', {'name': 'banach_inv_null', 'ty': 'thm', 'vars': {}, 'prop': ['(∀n. 0 < 1 / (of_nat n + 1)) ∧ ', 'tendsto_real (λn. 1 / (of_nat n + 1)) 0 sequentially']}),
    ('banach_inv_null', {'name': 'banach_dist_tri', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'x': "'a", 'y': "'a", 'z': "'a"}, 'prop': ['is_semi_nspace V ', '⟶ x ∈ nset V ', '   ⟶ y ∈ nset V ⟶ z ∈ nset V ⟶ nnorm V (x - z) ≤ nnorm V (x - y) + nnorm V (y - z)']}),
    ('banach_dist_tri', {'name': 'bounded_linear_extension', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'D': "'a set", 'h': "'a ⇒ 'b"}, 'prop': ['is_semi_nspace V ', '⟶ is_banach W ', '      ⟶ D ⊆ nset V ', '         ⟶ (∃x. x ∈ D) ', '            ⟶ (∀x. ∀y. x ∈ D ⟶ y ∈ D ⟶ x + y ∈ D) ', '               ⟶ (∀s. ∀x. x ∈ D ⟶ scale s x ∈ D) ', '                  ⟶ (∀x. ∀e. x ∈ nset V ⟶ 0 < e ⟶ (∃y. y ∈ D ∧ nnorm V (x - y) < e)) ', '                     ⟶ bounded_linear (Pair D (nnorm V)) W h ', '                        ⟶ (∃H. bounded_linear V W H ∧ ', '                              (∀x. x ∈ D ⟶ H x = h x) ∧ op_norm V W H ≤ op_norm (Pair D (nnorm V)) W h)']}),
    ('bounded_linear_extension', {'name': 'banach_rec_upto', 'ty': 'thm', 'vars': {'s': "nat ⇒ 'a ⇒ 'a", 'x0': "'a", 'n': 'nat'}, 'prop': '∃f. f 0 = x0 ∧ (∀m. m < n ⟶ f (m + 1) = s m (f m))'}),
    ('banach_rec_upto', {'name': 'banach_rec_agree', 'ty': 'thm', 'vars': {'s': "nat ⇒ 'a ⇒ 'a", 'f': "nat ⇒ 'a", 'g': "nat ⇒ 'a", 'n': 'nat', 'p': 'nat', 'k': 'nat'}, 'prop': ['f 0 = g 0 ', '⟶ (∀m. m < n ⟶ f (m + 1) = s m (f m)) ', '   ⟶ (∀m. m < p ⟶ g (m + 1) = s m (g m)) ⟶ k ≤ n ⟶ k ≤ p ⟶ f k = g k']}),
    ('banach_rec_agree', {'name': 'banach_recursion', 'ty': 'thm', 'vars': {'s': "nat ⇒ 'a ⇒ 'a", 'x0': "'a"}, 'prop': '∃x. x 0 = x0 ∧ (∀n. x (n + 1) = s n (x n))'}),
    ('banach_recursion', {'name': 'banach_add_sub_left', 'ty': 'thm', 'vars': {'S': "'a set", 'x': "'a", 'z': "'a"}, 'prop': 'is_vset S ⟶ x + z - x = z'}),
    ('banach_add_sub_left', {'name': 'banach_double', 'ty': 'thm', 'vars': {'S': "'b set", 'p': "'b", 'q': "'b"}, 'prop': 'is_vset S ⟶ p + q - (p + scale (-1) q) = scale 2 q'}),
    ('banach_double', {'name': 'banach_gliding_step', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'T': "'a ⇒ 'b", 'x': "'a", 'r': 'real'}, 'prop': ['is_semi_nspace V ', '⟶ is_semi_nspace W ', '   ⟶ bounded_linear V W T ', '      ⟶ x ∈ nset V ', '         ⟶ 0 < r ', '            ⟶ 0 < op_norm V W T ', '               ⟶ (∃y. y ∈ nset V ∧ nnorm V (y - x) ≤ r ∧ 2 / 3 * r * op_norm V W T ≤ nnorm W (T y))']}),
    ('banach_gliding_step', {'name': 'banach_seq_in', 'ty': 'thm', 'vars': {'S': "'a set", 's': "nat ⇒ 'a ⇒ 'a", 'x': "nat ⇒ 'a", 'n': 'nat'}, 'prop': 'x 0 ∈ S ⟶ (∀m. x (m + 1) = s m (x m)) ⟶ (∀m. ∀y. y ∈ S ⟶ s m y ∈ S) ⟶ x n ∈ S'}),
    ('banach_seq_in', {'name': 'banach_third_powers', 'ty': 'thm', 'vars': {'n': 'nat'}, 'prop': '0 < (1 / 3) ^ n ∧ (1 / 3) ^ (n + 1) = (1 / 3) ^ n / 3'}),
    ('banach_third_powers', {'name': 'banach_geom_steps', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'x': "nat ⇒ 'a", 'n': 'nat', 'k': 'nat'}, 'prop': ['is_semi_nspace V ', '⟶ (∀m. x m ∈ nset V) ', '   ⟶ (∀m. nnorm V (x (m + 1) - x m) ≤ (1 / 3) ^ m) ', '      ⟶ nnorm V (x (n + k) - x n) ≤ 3 / 2 * ((1 / 3) ^ n - (1 / 3) ^ (n + k))']}),
    ('banach_geom_steps', {'name': 'banach_le_epsilon', 'ty': 'thm', 'vars': {'a': 'real', 'b': 'real'}, 'prop': '(∀e. 0 < e ⟶ a ≤ b + e) ⟶ a ≤ b'}),
    ('banach_le_epsilon', {'name': 'uniform_boundedness', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'F': "('a ⇒ 'b) set"}, 'prop': ['is_semi_banach V ', '⟶ is_semi_nspace W ', '   ⟶ (∀h. h ∈ F ⟶ bounded_linear V W h) ', '      ⟶ (∀x. x ∈ nset V ⟶ (∃C. ∀h. h ∈ F ⟶ nnorm W (h x) ≤ C)) ', '         ⟶ (∃M. ∀h. h ∈ F ⟶ op_norm V W h ≤ M)']}),
    ('uniform_boundedness', {'name': 'banach_sub_step', 'ty': 'thm', 'vars': {'S': "'a set", 'y': "'a", 'p': "'a", 'q': "'a"}, 'prop': 'is_vset S ⟶ y - p + q = y - (p - q)'}),
    ('banach_sub_step', {'name': 'banach_two_approx', 'ty': 'thm', 'vars': {'S': "'a set", 'c': "'a", 'z': "'a", 'p': "'a", 'q': "'a"}, 'prop': 'is_vset S ⟶ c + z - p - (c - q) = z - (p - q)'}),
    ('banach_two_approx', {'name': 'banach_baire_norm', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'g': "nat ⇒ 'a set"}, 'prop': ['is_semi_banach V ', '⟶ is_definite V ', '   ⟶ (∀n. open_in (ntopology V) (g n)) ', '      ⟶ (∀n. ∀x. ∀r. x ∈ nset V ⟶ 0 < r ⟶ (∃y. y ∈ nset V ∧ nnorm V (y - x) < r ∧ y ∈ g n)) ', '         ⟶ (∃y. y ∈ nset V ∧ (∀n. y ∈ g n))']}),
    ('banach_baire_norm', {'name': 'banach_surjective_ball', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'T': "'a ⇒ 'b"}, 'prop': ['is_semi_nspace V ', '⟶ is_semi_banach W ', '   ⟶ is_definite W ', '      ⟶ bounded_linear V W T ', '         ⟶ (∀y. y ∈ nset W ⟶ (∃x. x ∈ nset V ∧ T x = y)) ', '            ⟶ (∃n. ∃c. ∃r. c ∈ nset W ∧ ', '                      0 < r ∧ ', '                      (∀z. z ∈ nset W ', '                         ⟶ nnorm W (z - c) < r ', '                            ⟶ (∀e. 0 < e ⟶ (∃x. x ∈ nset V ∧ nnorm V x ≤ of_nat n ∧ nnorm W (z - T x) < e))))']}),
    ('banach_surjective_ball', {'name': 'banach_approx_solve', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'T': "'a ⇒ 'b"}, 'prop': ['is_semi_nspace V ', '⟶ is_semi_banach W ', '   ⟶ is_definite W ', '      ⟶ bounded_linear V W T ', '         ⟶ (∀y. y ∈ nset W ⟶ (∃x. x ∈ nset V ∧ T x = y)) ', '            ⟶ (∃M. 0 ≤ M ∧ ', '                  (∀y. y ∈ nset W ', '                     ⟶ (∀e. 0 < e ⟶ (∃x. x ∈ nset V ∧ nnorm V x ≤ M * nnorm W y ∧ nnorm W (y - T x) < e))))']}),
    ('banach_approx_solve', {'name': 'banach_geom_sum', 'ty': 'thm', 'vars': {'a': 'nat ⇒ real', 'c': 'real', 'n': 'nat'}, 'prop': '(∀j. a j ≤ c * (1 / 2) ^ j) ⟶ vec_psum a n ≤ 2 * c - 2 * c * (1 / 2) ^ n'}),
    ('banach_geom_sum', {'name': 'banach_norm_psum', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'u': "nat ⇒ 'a", 'n': 'nat'}, 'prop': ['is_semi_nspace V ', '⟶ (∀i. u i ∈ nset V) ⟶ nnorm V (vec_psum u n) ≤ vec_psum (λj. nnorm V (u j)) n']}),
    ('banach_norm_psum', {'name': 'banach_halves', 'ty': 'thm', 'vars': {'a': 'nat ⇒ real', 'c': 'real', 'n': 'nat'}, 'prop': ['a 0 ≤ c * (1 / 2) ^ (0::nat) ', '⟶ (∀m. a (m + 1) ≤ c * (1 / 2) ^ (m + 1)) ⟶ a n ≤ c * (1 / 2) ^ n']}),
    ('banach_halves', {'name': 'banach_half_le', 'ty': 'thm', 'vars': {'N': 'nat', 'k': 'nat'}, 'prop': '(1 / 2) ^ (N + k) ≤ (1 / 2) ^ N'}),
    ('banach_half_le', {'name': 'banach_half_small', 'ty': 'thm', 'vars': {'e': 'real'}, 'prop': '0 < e ⟶ (∃N::nat. ∀n. N ≤ n ⟶ (1 / 2) ^ n < e)'}),
    ('banach_half_small', {'name': 'banach_sub_back', 'ty': 'thm', 'vars': {'S': "'a set", 'y': "'a", 'p': "'a"}, 'prop': 'is_vset S ⟶ y - (y - p) = p'}),
    ('banach_sub_back', {'name': 'banach_telescope', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'T': "'a ⇒ 'b", 'x': "nat ⇒ 'a", 'r': "nat ⇒ 'b", 'y': "'b", 'n': 'nat'}, 'prop': ['is_semi_nspace V ', '⟶ is_semi_nspace W ', '   ⟶ bounded_linear V W T ', '      ⟶ (∀i. x i ∈ nset V) ', '         ⟶ r 0 = y ⟶ (∀m. r (m + 1) = r m - T (x m)) ⟶ T (vec_psum x n) = y - r n']}),
    ('banach_telescope', {'name': 'open_mapping', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'T': "'a ⇒ 'b"}, 'prop': ['is_semi_banach V ', '⟶ is_banach W ', '      ⟶ bounded_linear V W T ', '         ⟶ (∀y. y ∈ nset W ⟶ (∃x. x ∈ nset V ∧ T x = y)) ', '            ⟶ (∃K. 0 ≤ K ∧ ', '                  (∀y. y ∈ nset W ⟶ (∃x. x ∈ nset V ∧ T x = y ∧ nnorm V x ≤ K * nnorm W y)))']}),
    ('open_mapping', {'name': 'closed_graph', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'T': "'a ⇒ 'b"}, 'prop': ['is_banach V ⟶ is_banach W ', '         ⟶ (∀x. x ∈ nset V ⟶ T x ∈ nset W) ', '            ⟶ (∀x. ∀y. x ∈ nset V ⟶ y ∈ nset V ⟶ T (x + y) = T x + T y) ', '               ⟶ (∀s. ∀x. x ∈ nset V ⟶ T (scale s x) = scale s (T x)) ', '                  ⟶ (∀u. ∀x. ∀y. (∀n. u n ∈ nset V) ', '                            ⟶ x ∈ nset V ', '                               ⟶ y ∈ nset W ', '                                  ⟶ nlimit V u x sequentially ⟶ nlimit W (λn. T (u n)) y sequentially ⟶ T x = y) ', '                     ⟶ bounded_linear V W T']}),
    ('closed_graph', {'name': 'banach_ratio_le', 'ty': 'thm', 'vars': {'a': 'nat ⇒ real', 'c': 'real', 'q': 'real', 'n': 'nat'}, 'prop': '0 ≤ q ⟶ a 0 ≤ c ⟶ (∀m. a (m + 1) ≤ q * a m) ⟶ a n ≤ c * q ^ n'}),
    ('banach_ratio_le', {'name': 'banach_ratio_sum', 'ty': 'thm', 'vars': {'a': 'nat ⇒ real', 'c': 'real', 'q': 'real', 'n': 'nat'}, 'prop': 'q ≤ 1 ⟶ (∀j. a j ≤ c * q ^ j) ⟶ (1 - q) * vec_psum a n ≤ c - c * q ^ n'}),
    ('banach_ratio_sum', {'name': 'banach_neumann_shift', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'T': "'a ⇒ 'a", 'x': "nat ⇒ 'a", 'n': 'nat'}, 'prop': ['is_semi_nspace V ', '⟶ bounded_linear V V T ', '   ⟶ (∀i. x i ∈ nset V) ', '      ⟶ (∀m. x (m + 1) = T (x m)) ⟶ x 0 + T (vec_psum x n) = vec_psum x (n + 1)']}),
    ('banach_neumann_shift', {'name': 'banach_neumann_solve', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'T': "'a ⇒ 'a", 'x': "nat ⇒ 'a"}, 'prop': ['is_semi_banach V ', '⟶ is_definite V ', '   ⟶ bounded_linear V V T ', '      ⟶ op_norm V V T < 1 ', '         ⟶ x 0 ∈ nset V ', '            ⟶ (∀m. x (m + 1) = T (x m)) ', '               ⟶ (∃l. l ∈ nset V ∧ nlimit V (vec_psum x) l sequentially ∧ l - T l = x 0)']}),
    ('banach_neumann_solve', {'name': 'banach_one_sub_inj', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'T': "'a ⇒ 'a", 'a0': "'a", 'b0': "'a"}, 'prop': ['is_semi_nspace V ', '⟶ is_definite V ', '   ⟶ bounded_linear V V T ', '      ⟶ op_norm V V T < 1 ⟶ a0 ∈ nset V ⟶ b0 ∈ nset V ⟶ a0 - T a0 = b0 - T b0 ⟶ a0 = b0']}),
    ('banach_one_sub_inj', {'name': 'neumann_series', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'T': "'a ⇒ 'a"}, 'prop': ['is_banach V ', '   ⟶ bounded_linear V V T ', '      ⟶ op_norm V V T < 1 ', '         ⟶ (∃S. bounded_linear V V S ∧ ', '               (∀y. y ∈ nset V ⟶ S y - T (S y) = y ∧ S (y - T y) = y) ∧ ', '               op_norm V V S ≤ 1 / (1 - op_norm V V T) ∧ ', '               (∀x. x 0 ∈ nset V ', '                  ⟶ (∀m. x (m + 1) = T (x m)) ⟶ nlimit V (vec_psum x) (S (x 0)) sequentially))']}),
    ('neumann_series', {'name': 'open_mapping_open', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'T': "'a ⇒ 'b", 'U': "'a set"}, 'prop': ['is_semi_banach V ', '⟶ is_banach W ', '      ⟶ bounded_linear V W T ', '         ⟶ (∀y. y ∈ nset W ⟶ (∃x. x ∈ nset V ∧ T x = y)) ', '            ⟶ open_in (ntopology V) U ⟶ open_in (ntopology W) ({y. ∃x. x ∈ U ∧ T x = y})']}),
]
