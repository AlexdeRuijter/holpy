"""Proofs of the ``banach_spaces`` theorems: limits and Cauchy sequences in a normed space,
the series test for completeness, examples of Banach spaces and bounded linear maps.

A norm may be 0 on a nonzero vector, so a limit is unique only up to norm 0."""
# ruff: noqa

from __future__ import annotations
from typing import TypeVar
from holpy.kernel.type import RealType, NatType, TFun, TVar
from holpy.pyproof import *
from holpy.pyproof import Domain, register_domain

a = TypeVar("a"); b = TypeVar("b"); t = TypeVar("t")
register_domain("va")(lambda _c, _e: Domain(TVar("a")))
register_domain("vb")(lambda _c, _e: Domain(TVar("b")))
register_domain("times")(lambda _c, _e: Domain(TVar("t")))
register_domain("seqs")(lambda _c, _e: Domain(TFun(NatType, TVar("a"))))


@theorem(theory="banach_spaces")
def banach_eventually_all(P: "'t ⇒ bool", net: "'t net"):
    h = given(all(P(x) for x in times))
    show(eventually(P, net))
    t0: eventually(lambda x: true, net) = by(auto, L.eventually_true)
    im: all(implies(true, P(x)) for x in times) = auto(h)
    return L.eventually_mono(im, t0)


@theorem(theory="banach_spaces")
def banach_norm_diff(V: "('a set, 'a ⇒ real) prod", x: a, y: a):
    """The norm is 1-Lipschitz."""
    sv, hx, hy = given(is_nspace(V), x in nset(V), y in nset(V))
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
    sv, fm, lm, le, g0 = given(is_nspace(V), all(f(x) in nset(V) for x in times), l in nset(V),
                               all(nnorm(V, f(x) - l) <= g(x) for x in times), tendsto_real(g, 0, net))
    show(nlimit(V, f, l, net))
    for x in times:
        m: f(x) in nset(V) = fm
        d: f(x) - l in nset(V) = L.ns_sub(sv, m, lm)
        n0: 0 <= nnorm(V, f(x) - l) = L.ns_nonneg(sv, d)
        le1: nnorm(V, f(x) - l) <= g(x) = le
        r: abs(nnorm(V, f(x) - l)) <= g(x) = by(L.real_abs_bounds, n0, le1)
    all_: all(abs(nnorm(V, f(x) - l)) <= g(x) for x in times) = auto(r)
    ev: eventually(lambda x: abs(nnorm(V, f(x) - l)) <= g(x), net) = banach_eventually_all(all_)
    z: tendsto_real(lambda x: nnorm(V, f(x) - l), 0, net) = L.reallim_null_comparison(ev, g0)
    return by(L.nlimit_def, z)


@theorem(theory="banach_spaces")
def banach_nlimit_norm_null(V: "('a set, 'a ⇒ real) prod", f: "'t ⇒ 'a", l: a, net: "'t net"):
    h = given(nlimit(V, f, l, net))
    show(tendsto_real(lambda x: nnorm(V, f(x) - l), 0, net))
    return by(L.nlimit_def, h)


@theorem(theory="banach_spaces")
def banach_nlimit_const(V: "('a set, 'a ⇒ real) prod", l: a, net: "'t net"):
    sv, lm = given(is_nspace(V), l in nset(V))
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
    sv, fm, gm, lm, km, lf, lg = given(is_nspace(V), all(f(x) in nset(V) for x in times), all(g(x) in nset(V) for x in times),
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
    sv, fm, lm, lf = given(is_nspace(V), all(f(x) in nset(V) for x in times), l in nset(V), nlimit(V, f, l, net))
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
    sv, fm, gm, lm, km, lf, lg = given(is_nspace(V), all(f(x) in nset(V) for x in times), all(g(x) in nset(V) for x in times),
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
    sv, sw, bh, fm, lm, lf = given(is_nspace(V), is_nspace(W), bounded_linear(V, W, h),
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
    sv, tl, fm, lm, km, lf, kf = given(is_nspace(V), ~trivial_limit(net), all(f(x) in nset(V) for x in times),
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
    ev: eventually(lambda x: nnorm(V, l - k) <= nnorm(V, f(x) - l) + nnorm(V, f(x) - k), net) = banach_eventually_all(le_)
    cn: tendsto_real(lambda x: nnorm(V, l - k), nnorm(V, l - k), net) = L.reallim_const
    up: nnorm(V, l - k) <= 0 = L.reallim_le(cn, s1, tl, ev)
    return by(linarith, up, n0)


@theorem(theory="banach_spaces")
def banach_nlimit_unique_definite(V: "('a set, 'a ⇒ real) prod", f: "'t ⇒ 'a", l: a, k: a, net: "'t net"):
    """In a definite space limits are unique."""
    sv, dv, tl, fm, lm, km, lf, kf = given(is_nspace(V), is_definite(V), ~trivial_limit(net), all(f(x) in nset(V) for x in times),
                                           l in nset(V), k in nset(V), nlimit(V, f, l, net), nlimit(V, f, k, net))
    show(l == k)
    z: nnorm(V, l - k) == 0 = banach_nlimit_unique(sv, tl, fm, lm, km, lf, kf)
    return L.vs_definite_eq(sv, dv, lm, km, z)


@theorem(theory="banach_spaces")
def banach_nlimit_norm(V: "('a set, 'a ⇒ real) prod", f: "'t ⇒ 'a", l: a, net: "'t net"):
    """The norm of a limit is the limit of the norms."""
    sv, fm, lm, lf = given(is_nspace(V), all(f(x) in nset(V) for x in times), l in nset(V), nlimit(V, f, l, net))
    show(tendsto_real(lambda x: nnorm(V, f(x)), nnorm(V, l), net))
    a0: tendsto_real(lambda x: nnorm(V, f(x) - l), 0, net) = banach_nlimit_norm_null(lf)
    for x in times:
        p: f(x) in nset(V) = fm
        le: abs(nnorm(V, f(x)) - nnorm(V, l)) <= nnorm(V, f(x) - l) = banach_norm_diff(sv, p, lm)
    le_: all(abs(nnorm(V, f(x)) - nnorm(V, l)) <= nnorm(V, f(x) - l) for x in times) = auto(le)
    ev: eventually(lambda x: abs(nnorm(V, f(x)) - nnorm(V, l)) <= nnorm(V, f(x) - l), net) = banach_eventually_all(le_)
    z: tendsto_real(lambda x: nnorm(V, f(x)) - nnorm(V, l), 0, net) = L.reallim_null_comparison(ev, a0)
    return by(L.reallim_shift, z)


# --- sequences -----------------------------------------------------------------------------------


@theorem(theory="banach_spaces")
def banach_nlimit_sequentially(V: "('a set, 'a ⇒ real) prod", u: "nat ⇒ 'a", l: a):
    """The limit of a sequence with epsilon and N."""
    sv, um, lm = given(is_nspace(V), all(u(n) in nset(V) for n in nat), l in nset(V))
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
    h = given(ncauchy(V, u))
    show(all(u(n) in nset(V) for n in nat) and all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(V, u(i) - u(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real))
    return by(L.ncauchy_def, h)


@theorem(theory="banach_spaces")
def banach_nlimit_ncauchy(V: "('a set, 'a ⇒ real) prod", u: "nat ⇒ 'a", l: a):
    """A convergent sequence is a Cauchy sequence."""
    sv, um, lm, lu = given(is_nspace(V), all(u(n) in nset(V) for n in nat), l in nset(V), nlimit(V, u, l, sequentially))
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
    sv, cu = given(is_nspace(V), ncauchy(V, u))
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
    sv, cu, sm, lm, lr = given(is_nspace(V), ncauchy(V, u), all(implies(i < j, r(i) < r(j)) for i in nat for j in nat),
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
    sv, um = given(is_nspace(V), all(u(i) in nset(V) for i in nat))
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
    sv, um = given(is_nspace(V), all(u(j) in nset(V) for j in nat))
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
    inc = given(all(u(k) <= u(Suc(k)) for k in nat))
    show(u(0) <= u(n))
    a0: u(0) <= u(0 + n) = L.real_step_mono(inc)
    e: 0 + n == n = by(arith)
    return by(e, a0)


@theorem(theory="banach_spaces")
def banach_abs_between(l: real, y: real, B: real):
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
    bv, um, bd = given(is_banach(V), all(u(i) in nset(V) for i in nat), all(vec_psum(lambda j: nnorm(V, u(j)), n) <= B for n in nat))
    show(any(l in nset(V) and nlimit(V, vec_psum(u), l, sequentially) for l in va))
    pp: is_nspace(V) and all(implies(ncauchy(V, w), any(l in nset(V) and nlimit(V, w, l, sequentially) for l in va)) for w in seqs) = by(L.is_banach_def, bv)
    sv: is_nspace(V) = L.conjD1(pp)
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
    sv, wm, z, st, vm = given(is_nspace(V), all(w(i) in nset(V) for i in nat), v(0) == w(0),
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
    h0, hs = given(P(0), all(P(Suc(m)) for m in nat))
    show(all(P(k) for k in nat))
    for k in nat:
        r: P(k) = banach_nat_at(h0, hs)
    return auto(r)


@theorem(theory="banach_spaces")
def banach_complete_of_series(V: "('a set, 'a ⇒ real) prod"):
    """A normed space in which every absolutely summable series converges is complete."""
    sv, ser = given(is_nspace(V), all(implies(all(u(i) in nset(V) for i in nat),
                                             implies(any(all(vec_psum(lambda j: nnorm(V, u(j)), n) <= B for n in nat) for B in real),
                                                     any(l in nset(V) and nlimit(V, vec_psum(u), l, sequentially) for l in va))) for u in seqs))
    show(is_banach(V))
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
    both: is_nspace(V) and all(implies(ncauchy(V, u), any(l in nset(V) and nlimit(V, u, l, sequentially) for l in va)) for u in seqs) = L.conjI(sv, cp)
    return by(L.is_banach_def, both)


@theorem(theory="banach_spaces")
def banach_of_series(V: "('a set, 'a ⇒ real) prod"):
    """A normed space is complete exactly when each absolutely summable series converges."""
    sv = given(is_nspace(V))
    show(is_banach(V) == all(implies(all(u(i) in nset(V) for i in nat),
                                     implies(any(all(vec_psum(lambda j: nnorm(V, u(j)), n) <= B for n in nat) for B in real),
                                             any(l in nset(V) and nlimit(V, vec_psum(u), l, sequentially) for l in va))) for u in seqs))
    if is_banach(V):
        bv: is_banach(V)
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
        bwd: is_banach(V) = banach_complete_of_series(sv, ser)
    return auto(fwd, bwd)


NEW = [
    ('ntopology', {'name': 'banach_eventually_all', 'ty': 'thm', 'vars': {'P': "'t ⇒ bool", 'net': "'t net"}, 'prop': '(∀x. P x) ⟶ eventually P net'}),
    ('banach_eventually_all', {'name': 'banach_norm_diff', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': ['is_nspace V ', '⟶ x ∈ nset V ⟶ y ∈ nset V ⟶ abs (nnorm V x - nnorm V y) ≤ nnorm V (x - y)']}),
    ('banach_norm_diff', {'name': 'banach_nlimit_squeeze', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'l': "'a", 'g': "'t ⇒ real", 'net': "'t net"}, 'prop': ['is_nspace V ', '⟶ (∀x. f x ∈ nset V) ', '   ⟶ l ∈ nset V ', '      ⟶ (∀x. nnorm V (f x - l) ≤ g x) ⟶ tendsto_real g 0 net ⟶ nlimit V f l net']}),
    ('banach_nlimit_squeeze', {'name': 'banach_nlimit_norm_null', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'l': "'a", 'net': "'t net"}, 'prop': 'nlimit V f l net ⟶ tendsto_real (λx. nnorm V (f x - l)) 0 net'}),
    ('banach_nlimit_norm_null', {'name': 'banach_nlimit_const', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'l': "'a", 'net': "'t net"}, 'prop': 'is_nspace V ⟶ l ∈ nset V ⟶ nlimit V (λx. l) l net'}),
    ('banach_nlimit_const', {'name': 'banach_nlimit_add', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'g': "'t ⇒ 'a", 'l': "'a", 'k': "'a", 'net': "'t net"}, 'prop': ['is_nspace V ', '⟶ (∀x. f x ∈ nset V) ', '   ⟶ (∀x. g x ∈ nset V) ', '      ⟶ l ∈ nset V ', '         ⟶ k ∈ nset V ', '            ⟶ nlimit V f l net ⟶ nlimit V g k net ⟶ nlimit V (λx. f x + g x) (l + k) net']}),
    ('banach_nlimit_add', {'name': 'banach_nlimit_scale', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'c0': 'real', 'l': "'a", 'net': "'t net"}, 'prop': ['is_nspace V ', '⟶ (∀x. f x ∈ nset V) ', '   ⟶ l ∈ nset V ⟶ nlimit V f l net ⟶ nlimit V (λx. scale c0 (f x)) (scale c0 l) net']}),
    ('banach_nlimit_scale', {'name': 'banach_vs_sub_sub', 'ty': 'thm', 'vars': {'S': "'a set", 'p': "'a", 'q': "'a", 'l': "'a", 'k': "'a"}, 'prop': 'is_vset S ⟶ p - q - (l - k) = p - l + (k - q)'}),
    ('banach_vs_sub_sub', {'name': 'banach_nlimit_sub', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'g': "'t ⇒ 'a", 'l': "'a", 'k': "'a", 'net': "'t net"}, 'prop': ['is_nspace V ', '⟶ (∀x. f x ∈ nset V) ', '   ⟶ (∀x. g x ∈ nset V) ', '      ⟶ l ∈ nset V ', '         ⟶ k ∈ nset V ', '            ⟶ nlimit V f l net ⟶ nlimit V g k net ⟶ nlimit V (λx. f x - g x) (l - k) net']}),
    ('banach_nlimit_sub', {'name': 'banach_nlimit_bounded_linear', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'h': "'a ⇒ 'b", 'f': "'t ⇒ 'a", 'l': "'a", 'net': "'t net"}, 'prop': ['is_nspace V ', '⟶ is_nspace W ', '   ⟶ bounded_linear V W h ', '      ⟶ (∀x. f x ∈ nset V) ', '         ⟶ l ∈ nset V ⟶ nlimit V f l net ⟶ nlimit W (λx. h (f x)) (h l) net']}),
    ('banach_nlimit_bounded_linear', {'name': 'banach_nlimit_unique', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'l': "'a", 'k': "'a", 'net': "'t net"}, 'prop': ['is_nspace V ', '⟶ ¬(trivial_limit net) ', '   ⟶ (∀x. f x ∈ nset V) ', '      ⟶ l ∈ nset V ', '         ⟶ k ∈ nset V ⟶ nlimit V f l net ⟶ nlimit V f k net ⟶ nnorm V (l - k) = 0']}),
    ('banach_nlimit_unique', {'name': 'banach_nlimit_unique_definite', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'l': "'a", 'k': "'a", 'net': "'t net"}, 'prop': ['is_nspace V ', '⟶ is_definite V ', '   ⟶ ¬(trivial_limit net) ', '      ⟶ (∀x. f x ∈ nset V) ', '         ⟶ l ∈ nset V ⟶ k ∈ nset V ⟶ nlimit V f l net ⟶ nlimit V f k net ⟶ l = k']}),
    ('banach_nlimit_unique_definite', {'name': 'banach_nlimit_norm', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'l': "'a", 'net': "'t net"}, 'prop': ['is_nspace V ', '⟶ (∀x. f x ∈ nset V) ', '   ⟶ l ∈ nset V ⟶ nlimit V f l net ⟶ tendsto_real (λx. nnorm V (f x)) (nnorm V l) net']}),
    ('banach_nlimit_norm', {'name': 'banach_nlimit_sequentially', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'u': "nat ⇒ 'a", 'l': "'a"}, 'prop': ['is_nspace V ', '⟶ (∀n. u n ∈ nset V) ', '   ⟶ l ∈ nset V ', '      ⟶ nlimit V u l sequentially ⟷ ', '         (∀e. 0 < e ⟶ (∃N. ∀n. N ≤ n ⟶ nnorm V (u n - l) < e))']}),
    ('banach_nlimit_sequentially', {'name': 'banach_ncauchy_parts', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'u': "nat ⇒ 'a"}, 'prop': ['ncauchy V u ', '⟶ (∀n. u n ∈ nset V) ∧ ', '   (∀e. 0 < e ⟶ (∃N. ∀i. ∀j. N ≤ i ⟶ N ≤ j ⟶ nnorm V (u i - u j) < e))']}),
    ('banach_ncauchy_parts', {'name': 'banach_nlimit_ncauchy', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'u': "nat ⇒ 'a", 'l': "'a"}, 'prop': ['is_nspace V ', '⟶ (∀n. u n ∈ nset V) ⟶ l ∈ nset V ⟶ nlimit V u l sequentially ⟶ ncauchy V u']}),
    ('banach_nlimit_ncauchy', {'name': 'banach_finite_bound', 'ty': 'thm', 'vars': {'f': 'nat ⇒ real', 'N': 'nat'}, 'prop': '∃B. ∀n. n < N ⟶ f n ≤ B'}),
    ('banach_finite_bound', {'name': 'banach_ncauchy_bounded', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'u': "nat ⇒ 'a"}, 'prop': 'is_nspace V ⟶ ncauchy V u ⟶ (∃B. ∀n. nnorm V (u n) ≤ B)'}),
    ('banach_ncauchy_bounded', {'name': 'banach_cauchy_subsequence', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'u': "nat ⇒ 'a", 'r': 'nat ⇒ nat', 'l': "'a"}, 'prop': ['is_nspace V ', '⟶ ncauchy V u ', '   ⟶ (∀i. ∀j. i < j ⟶ r i < r j) ', '      ⟶ l ∈ nset V ⟶ nlimit V (λn. u (r n)) l sequentially ⟶ nlimit V u l sequentially']}),
    ('banach_cauchy_subsequence', {'name': 'banach_vec_psum_in', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'u': "nat ⇒ 'a", 'n': 'nat'}, 'prop': 'is_nspace V ⟶ (∀i. u i ∈ nset V) ⟶ vec_psum u n ∈ nset V'}),
    ('banach_vec_psum_in', {'name': 'banach_vs_add_sub_swap', 'ty': 'thm', 'vars': {'S': "'a set", 'p': "'a", 'q': "'a", 'l': "'a"}, 'prop': 'is_vset S ⟶ p + q - l = p - l + q'}),
    ('banach_vs_add_sub_swap', {'name': 'banach_psum_increment', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'u': "nat ⇒ 'a", 'i': 'nat', 'k': 'nat'}, 'prop': ['is_nspace V ', '⟶ (∀j. u j ∈ nset V) ', '   ⟶ nnorm V (vec_psum u (i + k) - vec_psum u i) ≤ ', '      vec_psum (λj. nnorm V (u j)) (i + k) - vec_psum (λj. nnorm V (u j)) i']}),
    ('banach_psum_increment', {'name': 'banach_increasing_from', 'ty': 'thm', 'vars': {'u': 'nat ⇒ real', 'n': 'nat'}, 'prop': '(∀k. u k ≤ u (Suc k)) ⟶ u 0 ≤ u n'}),
    ('banach_increasing_from', {'name': 'banach_abs_between', 'ty': 'thm', 'vars': {'l': 'real', 'y': 'real', 'B': 'real'}, 'prop': 'l ≤ y ⟶ y ≤ B ⟶ abs y ≤ max (abs B) (abs l)'}),
    ('banach_abs_between', {'name': 'banach_increasing_bounded', 'ty': 'thm', 'vars': {'u': 'nat ⇒ real', 'B': 'real'}, 'prop': '(∀n. u n ≤ u (Suc n)) ⟶ (∀n. u n ≤ B) ⟶ (∃s. tendsto_real u s sequentially)'}),
    ('banach_increasing_bounded', {'name': 'banach_series_converges', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'u': "nat ⇒ 'a", 'B': 'real'}, 'prop': ['is_banach V ', '⟶ (∀i. u i ∈ nset V) ', '   ⟶ (∀n. vec_psum (λj. nnorm V (u j)) n ≤ B) ', '      ⟶ (∃l. l ∈ nset V ∧ nlimit V (vec_psum u) l sequentially)']}),
    ('banach_series_converges', {'name': 'banach_psum_telescope', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'v': "nat ⇒ 'a", 'w': "nat ⇒ 'a", 'k': 'nat'}, 'prop': ['is_nspace V ', '⟶ (∀i. w i ∈ nset V) ', '   ⟶ v 0 = w 0 ', '      ⟶ (∀i. v (Suc i) = w (Suc i) - w i) ', '         ⟶ (∀i. v i ∈ nset V) ⟶ vec_psum v (Suc k) = w k']}),
    ('banach_psum_telescope', {'name': 'banach_half_powers', 'ty': 'thm', 'vars': {'n': 'nat'}, 'prop': '0 < (1 / 2) ^ n ∧ (1 / 2) ^ Suc n = (1 / 2) ^ n / 2'}),
    ('banach_half_powers', {'name': 'banach_fast_norm_sums', 'ty': 'thm', 'vars': {'a': 'nat ⇒ real', 'k': 'nat'}, 'prop': ['0 ≤ a 0 ', '⟶ (∀i. a (Suc i) ≤ (1 / 2) ^ i) ⟶ vec_psum a (Suc k) ≤ a 0 + 2 - 2 * (1 / 2) ^ k']}),
    ('banach_fast_norm_sums', {'name': 'banach_nat_step', 'ty': 'thm', 'vars': {'r': 'nat ⇒ nat', 'i': 'nat', 'd': 'nat'}, 'prop': '(∀k. r k < r (Suc k)) ⟶ r i < r (i + Suc d)'}),
    ('banach_nat_step', {'name': 'banach_nat_strict', 'ty': 'thm', 'vars': {'r': 'nat ⇒ nat'}, 'prop': '(∀k. r k < r (Suc k)) ⟶ (∀i. ∀j. i < j ⟶ r i < r j)'}),
    ('banach_nat_strict', {'name': 'banach_nat_at', 'ty': 'thm', 'vars': {'P': 'nat ⇒ bool', 'k': 'nat'}, 'prop': 'P 0 ⟶ (∀m. P (Suc m)) ⟶ P k'}),
    ('banach_nat_at', {'name': 'banach_nat_all', 'ty': 'thm', 'vars': {'P': 'nat ⇒ bool'}, 'prop': 'P 0 ⟶ (∀m. P (Suc m)) ⟶ (∀k. P k)'}),
    ('banach_nat_all', {'name': 'banach_complete_of_series', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod"}, 'prop': ['is_nspace V ', '⟶ (∀u. (∀i. u i ∈ nset V) ', '      ⟶ (∃B. ∀n. vec_psum (λj. nnorm V (u j)) n ≤ B) ', '         ⟶ (∃l. l ∈ nset V ∧ nlimit V (vec_psum u) l sequentially)) ', '   ⟶ is_banach V']}),
    ('banach_complete_of_series', {'name': 'banach_of_series', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod"}, 'prop': ['is_nspace V ', '⟶ is_banach V ⟷ ', '   (∀u. (∀i. u i ∈ nset V) ', '      ⟶ (∃B. ∀n. vec_psum (λj. nnorm V (u j)) n ≤ B) ', '         ⟶ (∃l. l ∈ nset V ∧ nlimit V (vec_psum u) l sequentially))']}),
]
