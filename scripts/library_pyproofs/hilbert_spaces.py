"""Proofs of the ``hilbert_spaces`` theorems: inner products, projection onto a complete convex
set, the Riesz representation and weak limits.

A space is a pair (set, inner product). The inner product may be 0 on a nonzero vector, so that
a limit, a projection and a representing vector are unique only up to norm 0."""
# ruff: noqa

from __future__ import annotations
from typing import TypeVar
from holpy.kernel.type import RealType, NatType, TFun, TVar
from holpy.pyproof import *
from holpy.pyproof import Domain, register_domain

a = TypeVar("a"); t = TypeVar("t")
register_domain("ha")(lambda _c, _e: Domain(TVar("a")))
register_domain("htimes")(lambda _c, _e: Domain(TVar("t")))
register_domain("hseqs")(lambda _c, _e: Domain(TFun(NatType, TVar("a"))))



@theorem(theory="hilbert_spaces")
def hilbert_le_abs(x: real):
    show(x <= abs(x) and -abs(x) <= x)
    r: abs(x) <= abs(x) = linarith
    b: -abs(x) <= x and x <= abs(x) = by(L.real_abs_bounds, r)
    return by(blast, b)


@theorem(theory="hilbert_spaces")
def hilbert_abs_sq(x: real):
    show(abs(x) * abs(x) == x * x)
    m: abs(x * x) == abs(x) * abs(x) = L.real_abs_mul
    n: x * x >= 0 = L.real_le_square
    p: abs(x * x) == x * x = L.real_abs_pos_eq(n)
    return by(linarith, m, p)


# --- rules of the inner product ------------------------------------------------------------------


@theorem(theory="hilbert_spaces")
def hilbert_vset(H: "('a set, 'a ⇒ 'a ⇒ real) prod"):
    h = given(is_ispace(H))
    show(is_vset(iset(H)))
    d = L.is_ispace_def(h)
    return L.conjD1(d)


@theorem(theory="hilbert_spaces")
def inner_comm(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_ispace(H), x in iset(H), y in iset(H))
    show(inner(H, x, y) == inner(H, y, x))
    c = L.conjD1(L.conjD2(L.is_ispace_def(h)))
    return by(c(x, y), hx, hy)


@theorem(theory="hilbert_spaces")
def inner_add_left(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a, z: a):
    h, hx, hy, hz = given(is_ispace(H), x in iset(H), y in iset(H), z in iset(H))
    show(inner(H, x + y, z) == inner(H, x, z) + inner(H, y, z))
    c = L.conjD1(L.conjD2(L.conjD2(L.is_ispace_def(h))))
    return by(c(x, y, z), hx, hy, hz)


@theorem(theory="hilbert_spaces")
def inner_scale_left(H: "('a set, 'a ⇒ 'a ⇒ real) prod", c0: real, x: a, y: a):
    h, hx, hy = given(is_ispace(H), x in iset(H), y in iset(H))
    show(inner(H, scale(c0, x), y) == c0 * inner(H, x, y))
    c = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.is_ispace_def(h)))))
    return by(c(c0, x, y), hx, hy)


@theorem(theory="hilbert_spaces")
def inner_self_nonneg(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a):
    h, hx = given(is_ispace(H), x in iset(H))
    show(0 <= inner(H, x, x))
    c = L.conjD2(L.conjD2(L.conjD2(L.conjD2(L.is_ispace_def(h)))))
    return by(c(x), hx)


@theorem(theory="hilbert_spaces")
def hilbert_add_in(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_ispace(H), x in iset(H), y in iset(H))
    show(x + y in iset(H))
    return L.vs_add(hilbert_vset(h), hx, hy)


@theorem(theory="hilbert_spaces")
def hilbert_scale_in(H: "('a set, 'a ⇒ 'a ⇒ real) prod", c0: real, x: a):
    h, hx = given(is_ispace(H), x in iset(H))
    show(scale(c0, x) in iset(H))
    return L.vs_scale(hilbert_vset(h), hx)


@theorem(theory="hilbert_spaces")
def hilbert_sub_in(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_ispace(H), x in iset(H), y in iset(H))
    show(x - y in iset(H))
    return L.vs_sub_in(hilbert_vset(h), hx, hy)


@theorem(theory="hilbert_spaces")
def inner_add_right(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a, z: a):
    h, hx, hy, hz = given(is_ispace(H), x in iset(H), y in iset(H), z in iset(H))
    show(inner(H, z, x + y) == inner(H, z, x) + inner(H, z, y))
    s = hilbert_add_in(h, hx, hy)
    e1 = inner_comm(h, hz, s)
    e2 = inner_add_left(h, hx, hy, hz)
    e3 = inner_comm(h, hx, hz)
    e4 = inner_comm(h, hy, hz)
    return by(linarith, e1, e2, e3, e4)


@theorem(theory="hilbert_spaces")
def inner_scale_right(H: "('a set, 'a ⇒ 'a ⇒ real) prod", c0: real, x: a, y: a):
    h, hx, hy = given(is_ispace(H), x in iset(H), y in iset(H))
    show(inner(H, x, scale(c0, y)) == c0 * inner(H, x, y))
    s = hilbert_scale_in(h, hy, c0=c0)
    e1 = inner_comm(h, hx, s)
    e2: inner(H, scale(c0, y), x) == c0 * inner(H, y, x) = inner_scale_left(h, hy, hx)
    e3 = inner_comm(h, hy, hx)
    return by(e1, e2, e3)


@theorem(theory="hilbert_spaces")
def inner_zero_left(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_ispace(H), x in iset(H), y in iset(H))
    show(inner(H, scale(0, x), y) == 0)
    e: inner(H, scale(0, x), y) == 0 * inner(H, x, y) = inner_scale_left(h, hx, hy)
    z: 0 * inner(H, x, y) == 0 = ring
    return by(e, z)


@theorem(theory="hilbert_spaces")
def inner_sub_left(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a, z: a):
    h, hx, hy, hz = given(is_ispace(H), x in iset(H), y in iset(H), z in iset(H))
    show(inner(H, x - y, z) == inner(H, x, z) - inner(H, y, z))
    my: scale(-1, y) in iset(H) = hilbert_scale_in(h, hy)
    e0: x - y == x + scale(-1, y) = L.vs_minus(hilbert_vset(h))
    e1: inner(H, x + scale(-1, y), z) == inner(H, x, z) + inner(H, scale(-1, y), z) = inner_add_left(h, hx, my, hz)
    e2: inner(H, scale(-1, y), z) == -1 * inner(H, y, z) = inner_scale_left(h, hy, hz)
    e3: inner(H, x - y, z) == inner(H, x + scale(-1, y), z) = by(e0)
    return by(linarith, e1, e2, e3)


@theorem(theory="hilbert_spaces")
def inner_sub_right(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a, z: a):
    h, hx, hy, hz = given(is_ispace(H), x in iset(H), y in iset(H), z in iset(H))
    show(inner(H, z, x - y) == inner(H, z, x) - inner(H, z, y))
    s = hilbert_sub_in(h, hx, hy)
    e1 = inner_comm(h, hz, s)
    e2 = inner_sub_left(h, hx, hy, hz)
    e3 = inner_comm(h, hx, hz)
    e4 = inner_comm(h, hy, hz)
    return by(linarith, e1, e2, e3, e4)


@theorem(theory="hilbert_spaces")
def inner_square(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a, c0: real, d0: real):
    h, hx, hy = given(is_ispace(H), x in iset(H), y in iset(H))
    show(inner(H, scale(c0, x) + scale(d0, y), scale(c0, x) + scale(d0, y)) == c0 * c0 * inner(H, x, x) + 2 * c0 * d0 * inner(H, x, y) + d0 * d0 * inner(H, y, y))
    u: scale(c0, x) in iset(H) = hilbert_scale_in(h, hx)
    v: scale(d0, y) in iset(H) = hilbert_scale_in(h, hy)
    w: scale(c0, x) + scale(d0, y) in iset(H) = hilbert_add_in(h, u, v)
    e1: inner(H, scale(c0, x) + scale(d0, y), scale(c0, x) + scale(d0, y)) == inner(H, scale(c0, x), scale(c0, x) + scale(d0, y)) + inner(H, scale(d0, y), scale(c0, x) + scale(d0, y)) = inner_add_left(h, u, v, w)
    e2: inner(H, scale(c0, x), scale(c0, x) + scale(d0, y)) == c0 * inner(H, x, scale(c0, x) + scale(d0, y)) = inner_scale_left(h, hx, w)
    e3: inner(H, scale(d0, y), scale(c0, x) + scale(d0, y)) == d0 * inner(H, y, scale(c0, x) + scale(d0, y)) = inner_scale_left(h, hy, w)
    e4: inner(H, x, scale(c0, x) + scale(d0, y)) == inner(H, x, scale(c0, x)) + inner(H, x, scale(d0, y)) = inner_add_right(h, u, v, hx)
    e5: inner(H, y, scale(c0, x) + scale(d0, y)) == inner(H, y, scale(c0, x)) + inner(H, y, scale(d0, y)) = inner_add_right(h, u, v, hy)
    e6: inner(H, x, scale(c0, x)) == c0 * inner(H, x, x) = inner_scale_right(h, hx, hx)
    e7: inner(H, x, scale(d0, y)) == d0 * inner(H, x, y) = inner_scale_right(h, hx, hy)
    e8: inner(H, y, scale(c0, x)) == c0 * inner(H, y, x) = inner_scale_right(h, hy, hx)
    e9: inner(H, y, scale(d0, y)) == d0 * inner(H, y, y) = inner_scale_right(h, hy, hy)
    e10: inner(H, y, x) == inner(H, x, y) = inner_comm(h, hy, hx)
    p1: inner(H, x, scale(c0, x) + scale(d0, y)) == c0 * inner(H, x, x) + d0 * inner(H, x, y) = by(linarith, e4, e6, e7)
    p2: inner(H, y, scale(c0, x) + scale(d0, y)) == c0 * inner(H, x, y) + d0 * inner(H, y, y) = by(e10, e5, e8, e9)
    q: c0 * (c0 * inner(H, x, x) + d0 * inner(H, x, y)) + d0 * (c0 * inner(H, x, y) + d0 * inner(H, y, y)) == c0 * c0 * inner(H, x, x) + 2 * c0 * d0 * inner(H, x, y) + d0 * d0 * inner(H, y, y) = ring
    e11: inner(H, scale(c0, x), scale(c0, x) + scale(d0, y)) == c0 * (c0 * inner(H, x, x) + d0 * inner(H, x, y)) = by(e2, p1)
    e12: inner(H, scale(d0, y), scale(c0, x) + scale(d0, y)) == d0 * (c0 * inner(H, x, y) + d0 * inner(H, y, y)) = by(e3, p2)
    return by(linarith, e1, e11, e12, q)


@theorem(theory="hilbert_spaces")
def hilbert_quadratic(p: real, q: real, r: real):
    """A quadratic form that is nowhere negative has a nonpositive discriminant."""
    all_, r0, p0 = given(all(0 <= p - 2 * s * q + s * s * r for s in real), 0 <= r, 0 <= p)
    show(q * q <= p * r)
    if 0 < r:
        rp: 0 < r
        rne: ~(r == 0) = linarith(rp)
        i = real_inverse(r)
        ip: 0 < i = L.real_lt_inv(rp)
        one: i * r == 1 = L.real_mul_linv(rne)
        h: 0 <= p - 2 * (q * i) * q + (q * i) * (q * i) * r = all_(q * i)
        e1: (q * i) * (q * i) * r == q * q * i * (i * r) = ring
        e2: q * q * i * (i * r) == q * q * i * 1 = by(one)
        e3: q * q * i * 1 == q * q * i = ring
        e4: 2 * (q * i) * q == 2 * (q * q * i) = ring
        h2: 0 <= p - q * q * i = by(linarith, h, e1, e2, e3, e4)
        h3: 0 <= r * (p - q * q * i) = L.real_le_mul(r0, h2)
        e5: r * (p - q * q * i) == p * r - q * q * (i * r) = ring
        e6: q * q * (i * r) == q * q * 1 = by(one)
        e7: q * q * 1 == q * q = ring
        res: q * q <= p * r = by(linarith, h3, e5, e6, e7)
    else:
        nr: ~(0 < r)
        rz: r == 0 = linarith(r0, nr)
        if q == 0:
            qz: q == 0
            e: q * q == 0 * 0 = by(qz)
            e2: real(0) * 0 == 0 = ring
            pr: 0 <= p * r = L.real_le_mul(p0, r0)
            res: q * q <= p * r = by(linarith, e, e2, pr)
        else:
            qne: ~(q == 0)
            i = real_inverse(q)
            one: i * q == 1 = L.real_mul_linv(qne)
            s = (p + 1) * i / 2
            h: 0 <= p - 2 * s * q + s * s * r = all_(s)
            e1: 2 * s * q == (p + 1) * (i * q) = ring
            e2: (p + 1) * (i * q) == (p + 1) * 1 = by(one)
            e3: (p + 1) * 1 == p + 1 = ring
            e4: s * s * r == s * s * 0 = by(rz)
            e5: s * s * 0 == 0 = ring
            no: False = by(linarith, h, e1, e2, e3, e4, e5)
            res: q * q <= p * r = auto(no)
    return res


@theorem(theory="hilbert_spaces")
def hilbert_cs_square(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    """Cauchy-Schwarz, squared."""
    h, hx, hy = given(is_ispace(H), x in iset(H), y in iset(H))
    show(inner(H, x, y) * inner(H, x, y) <= inner(H, x, x) * inner(H, y, y))
    for s in real:
        sq = inner_square(h, hx, hy, c0=real(1), d0=-s)
        v: scale(real(1), x) + scale(-s, y) in iset(H) = hilbert_add_in(h, hilbert_scale_in(h, hx, c0=real(1)), hilbert_scale_in(h, hy, c0=-s))
        nn: 0 <= inner(H, scale(real(1), x) + scale(-s, y), scale(real(1), x) + scale(-s, y)) = inner_self_nonneg(h, v)
        e: real(1) * real(1) * inner(H, x, x) + 2 * real(1) * (-s) * inner(H, x, y) + (-s) * (-s) * inner(H, y, y) == inner(H, x, x) - 2 * s * inner(H, x, y) + s * s * inner(H, y, y) = ring
        le: 0 <= inner(H, x, x) - 2 * s * inner(H, x, y) + s * s * inner(H, y, y) = by(linarith, nn, sq, e)
    all_: all(0 <= inner(H, x, x) - 2 * s * inner(H, x, y) + s * s * inner(H, y, y) for s in real) = auto(le)
    n1: 0 <= inner(H, x, x) = inner_self_nonneg(h, hx)
    n2: 0 <= inner(H, y, y) = inner_self_nonneg(h, hy)
    return hilbert_quadratic(all_, n2, n1)


@theorem(theory="hilbert_spaces")
def inner_zero_norm(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    """A vector of norm 0 is orthogonal to everything."""
    h, hx, hy, z = given(is_ispace(H), x in iset(H), y in iset(H), inner(H, x, x) == 0)
    show(inner(H, x, y) == 0)
    cs = hilbert_cs_square(h, hx, hy)
    e: inner(H, x, x) * inner(H, y, y) == 0 * inner(H, y, y) = by(z)
    e2: 0 * inner(H, y, y) == 0 = ring
    le: inner(H, x, y) * inner(H, x, y) <= 0 = by(linarith, cs, e, e2)
    ge: 0 <= inner(H, x, y) * inner(H, x, y) = L.real_le_square
    sq: inner(H, x, y) * inner(H, x, y) == 0 = by(linarith, le, ge)
    d: (inner(H, x, y) == 0) | (inner(H, x, y) == 0) = by(L.real_entire, sq)
    return by(blast, d)


# --- the norm ------------------------------------------------------------------------------------


@theorem(theory="hilbert_spaces")
def hilbert_nset(H: "('a set, 'a ⇒ 'a ⇒ real) prod"):
    show(nset(inner_nspace(H)) == iset(H))
    return by((L.inner_nspace_def, L.nset_def, L.pair_fst_def_1))


@theorem(theory="hilbert_spaces")
def hilbert_nnorm(H: "('a set, 'a ⇒ 'a ⇒ real) prod"):
    show(nnorm(inner_nspace(H)) == Fn[a, real](lambda x: sqrt(inner(H, x, x))))
    return by((L.inner_nspace_def, L.nnorm_def, L.pair_snd_def_1))


@theorem(theory="hilbert_spaces")
def hilbert_norm(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a):
    show(nnorm(inner_nspace(H), x) == sqrt(inner(H, x, x)))
    return by(hilbert_nnorm(H))


@theorem(theory="hilbert_spaces")
def hilbert_norm_nonneg(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a):
    h, hx = given(is_ispace(H), x in iset(H))
    show(0 <= nnorm(inner_nspace(H), x))
    n: 0 <= inner(H, x, x) = inner_self_nonneg(h, hx)
    s: 0 <= sqrt(inner(H, x, x)) = by(L.sqrt_le_0, n)
    return by(hilbert_norm(H, x), s)


@theorem(theory="hilbert_spaces")
def hilbert_norm_sq(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a):
    h, hx = given(is_ispace(H), x in iset(H))
    show(nnorm(inner_nspace(H), x) * nnorm(inner_nspace(H), x) == inner(H, x, x))
    n: 0 <= inner(H, x, x) = inner_self_nonneg(h, hx)
    p: power(sqrt(inner(H, x, x)), 2) == inner(H, x, x) = by(L.sqrt_pow_2, n)
    q: sqrt(inner(H, x, x)) * sqrt(inner(H, x, x)) == power(sqrt(inner(H, x, x)), 2) = ring
    e = hilbert_norm(H, x)
    return by(e, p, q)


@theorem(theory="hilbert_spaces")
def inner_cauchy_schwarz(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_ispace(H), x in iset(H), y in iset(H))
    show(abs(inner(H, x, y)) <= nnorm(inner_nspace(H), x) * nnorm(inner_nspace(H), y))
    cs = hilbert_cs_square(h, hx, hy)
    nx = hilbert_norm_nonneg(h, hx)
    ny = hilbert_norm_nonneg(h, hy)
    sx = hilbert_norm_sq(h, hx)
    sy = hilbert_norm_sq(h, hy)
    p: 0 <= nnorm(inner_nspace(H), x) * nnorm(inner_nspace(H), y) = L.real_le_mul(nx, ny)
    u = nnorm(inner_nspace(H), x)
    v = nnorm(inner_nspace(H), y)
    e: (u * v) * (u * v) == (u * u) * (v * v) = ring
    e2: (u * u) * (v * v) == inner(H, x, x) * inner(H, y, y) = by(sx, sy)
    le: inner(H, x, y) * inner(H, x, y) <= (u * v) * (u * v) = by(linarith, cs, e, e2)
    return hilbert_abs_root(p, le)


@theorem(theory="hilbert_spaces")
def hilbert_abs_root(r: real, q: real):
    rp, le = given(0 <= r, q * q <= r * r)
    show(abs(q) <= r)
    aq: 0 <= abs(q) = L.real_abs_pos
    e: abs(q) * abs(q) == q * q = hilbert_abs_sq
    if r < abs(q):
        lt: r < abs(q)
        g: 0 < abs(q) - r = linarith
        s: 0 < abs(q) + r = linarith
        m: 0 < (abs(q) - r) * (abs(q) + r) = L.real_lt_mul(g, s)
        f: (abs(q) - r) * (abs(q) + r) == abs(q) * abs(q) - r * r = ring
        no: False = by(linarith, m, f, e, le)
    return by(linarith, L.negI(no))


@theorem(theory="hilbert_spaces")
def is_nspace_inner_nspace(H: "('a set, 'a ⇒ 'a ⇒ real) prod"):
    h = given(is_ispace(H))
    show(is_nspace(inner_nspace(H)))
    vs: is_vset(iset(H)) = hilbert_vset(h)
    ns = hilbert_nset(H)
    for x in ha:
        if x in iset(H):
            hx: x in iset(H)
            p1: 0 <= nnorm(inner_nspace(H), x) = hilbert_norm_nonneg(h, hx)
            for y in ha:
                if y in iset(H):
                    hy: y in iset(H)
                    le: nnorm(inner_nspace(H), x + y) <= nnorm(inner_nspace(H), x) + nnorm(inner_nspace(H), y) = hilbert_triangle(h, hx, hy)
            for s in real:
                e: nnorm(inner_nspace(H), scale(s, x)) == abs(s) * nnorm(inner_nspace(H), x) = hilbert_norm_scale(h, hx)
    a1: all(implies(x in iset(H), 0 <= nnorm(inner_nspace(H), x)) for x in ha) = auto(p1)
    a2: all(implies(x in iset(H), implies(y in iset(H), nnorm(inner_nspace(H), x + y) <= nnorm(inner_nspace(H), x) + nnorm(inner_nspace(H), y))) for x in ha for y in ha) = auto(le)
    a3: all(implies(x in iset(H), nnorm(inner_nspace(H), scale(s, x)) == abs(s) * nnorm(inner_nspace(H), x)) for s in real for x in ha) = auto(e)
    nm: is_norm(iset(H), nnorm(inner_nspace(H))) = L.nm_intro(a1, a2, a3)
    vs2: is_vset(nset(inner_nspace(H))) = by(ns, vs)
    nm2: is_norm(nset(inner_nspace(H)), nnorm(inner_nspace(H))) = by(ns, nm)
    return L.ns_intro(vs2, nm2)


@theorem(theory="hilbert_spaces")
def hilbert_triangle(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_ispace(H), x in iset(H), y in iset(H))
    show(nnorm(inner_nspace(H), x + y) <= nnorm(inner_nspace(H), x) + nnorm(inner_nspace(H), y))
    s: x + y in iset(H) = hilbert_add_in(h, hx, hy)
    u = nnorm(inner_nspace(H), x)
    v = nnorm(inner_nspace(H), y)
    w = nnorm(inner_nspace(H), x + y)
    nu: 0 <= u = hilbert_norm_nonneg(h, hx)
    nv: 0 <= v = hilbert_norm_nonneg(h, hy)
    su: u * u == inner(H, x, x) = hilbert_norm_sq(h, hx)
    sv: v * v == inner(H, y, y) = hilbert_norm_sq(h, hy)
    sw: w * w == inner(H, x + y, x + y) = hilbert_norm_sq(h, s)
    ex = hilbert_sum_square(h, hx, hy)
    cs: abs(inner(H, x, y)) <= u * v = inner_cauchy_schwarz(h, hx, hy)
    le1: inner(H, x, y) <= abs(inner(H, x, y)) = by(blast, hilbert_le_abs(inner(H, x, y)))
    f: (u + v) * (u + v) == u * u + 2 * (u * v) + v * v = ring
    le: w * w <= (u + v) * (u + v) = by(linarith, sw, ex, su, sv, cs, le1, f)
    p: 0 <= u + v = linarith(nu, nv)
    a: abs(w) <= u + v = hilbert_abs_root(p, le)
    a2: w <= abs(w) = by(blast, hilbert_le_abs(w))
    return by(linarith, a, a2)


@theorem(theory="hilbert_spaces")
def hilbert_sum_square(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_ispace(H), x in iset(H), y in iset(H))
    show(inner(H, x + y, x + y) == inner(H, x, x) + 2 * inner(H, x, y) + inner(H, y, y))
    s: x + y in iset(H) = hilbert_add_in(h, hx, hy)
    e1: inner(H, x + y, x + y) == inner(H, x, x + y) + inner(H, y, x + y) = inner_add_left(h, hx, hy, s)
    e2: inner(H, x, x + y) == inner(H, x, x) + inner(H, x, y) = inner_add_right(h, hx, hy, hx)
    e3: inner(H, y, x + y) == inner(H, y, x) + inner(H, y, y) = inner_add_right(h, hx, hy, hy)
    e4: inner(H, y, x) == inner(H, x, y) = inner_comm(h, hy, hx)
    return by(linarith, e1, e2, e3, e4)


@theorem(theory="hilbert_spaces")
def hilbert_diff_square(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_ispace(H), x in iset(H), y in iset(H))
    show(inner(H, x - y, x - y) == inner(H, x, x) - 2 * inner(H, x, y) + inner(H, y, y))
    s: x - y in iset(H) = hilbert_sub_in(h, hx, hy)
    e1: inner(H, x - y, x - y) == inner(H, x, x - y) - inner(H, y, x - y) = inner_sub_left(h, hx, hy, s)
    e2: inner(H, x, x - y) == inner(H, x, x) - inner(H, x, y) = inner_sub_right(h, hx, hy, hx)
    e3: inner(H, y, x - y) == inner(H, y, x) - inner(H, y, y) = inner_sub_right(h, hx, hy, hy)
    e4: inner(H, y, x) == inner(H, x, y) = inner_comm(h, hy, hx)
    return by(linarith, e1, e2, e3, e4)


@theorem(theory="hilbert_spaces")
def hilbert_norm_scale(H: "('a set, 'a ⇒ 'a ⇒ real) prod", c0: real, x: a):
    h, hx = given(is_ispace(H), x in iset(H))
    show(nnorm(inner_nspace(H), scale(c0, x)) == abs(c0) * nnorm(inner_nspace(H), x))
    s: scale(c0, x) in iset(H) = hilbert_scale_in(h, hx)
    u = nnorm(inner_nspace(H), x)
    w = nnorm(inner_nspace(H), scale(c0, x))
    su: u * u == inner(H, x, x) = hilbert_norm_sq(h, hx)
    sw: w * w == inner(H, scale(c0, x), scale(c0, x)) = hilbert_norm_sq(h, s)
    e1: inner(H, scale(c0, x), scale(c0, x)) == c0 * inner(H, x, scale(c0, x)) = inner_scale_left(h, hx, s)
    e2: inner(H, x, scale(c0, x)) == c0 * inner(H, x, x) = inner_scale_right(h, hx, hx)
    e3: inner(H, scale(c0, x), scale(c0, x)) == c0 * (c0 * inner(H, x, x)) = by(e1, e2)
    ac: abs(c0) * abs(c0) == c0 * c0 = hilbert_abs_sq
    f: (abs(c0) * u) * (abs(c0) * u) == (abs(c0) * abs(c0)) * (u * u) = ring
    f2: (abs(c0) * abs(c0)) * (u * u) == (c0 * c0) * inner(H, x, x) = by(ac, su)
    f3: (c0 * c0) * inner(H, x, x) == c0 * (c0 * inner(H, x, x)) = ring
    eq: w * w == (abs(c0) * u) * (abs(c0) * u) = by(linarith, sw, e3, f, f2, f3)
    nu: 0 <= u = hilbert_norm_nonneg(h, hx)
    nw: 0 <= w = hilbert_norm_nonneg(h, s)
    ap: 0 <= abs(c0) = L.real_abs_pos
    np: 0 <= abs(c0) * u = L.real_le_mul(ap, nu)
    le1: w * w <= (abs(c0) * u) * (abs(c0) * u) = linarith(eq)
    le2: (abs(c0) * u) * (abs(c0) * u) <= w * w = linarith(eq)
    a1: abs(w) <= abs(c0) * u = hilbert_abs_root(np, le1)
    a2: abs(abs(c0) * u) <= w = hilbert_abs_root(nw, le2)
    b1: w <= abs(w) = by(blast, hilbert_le_abs(w))
    b2: abs(c0) * u <= abs(abs(c0) * u) = by(blast, hilbert_le_abs(abs(c0) * u))
    return by(linarith, a1, a2, b1, b2)


@theorem(theory="hilbert_spaces")
def inner_parallelogram(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_ispace(H), x in iset(H), y in iset(H))
    show(inner(H, x + y, x + y) + inner(H, x - y, x - y) == 2 * inner(H, x, x) + 2 * inner(H, y, y))
    e1 = hilbert_sum_square(h, hx, hy)
    e2 = hilbert_diff_square(h, hx, hy)
    return by(linarith, e1, e2)


@theorem(theory="hilbert_spaces")
def inner_polarization(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_ispace(H), x in iset(H), y in iset(H))
    show(4 * inner(H, x, y) == inner(H, x + y, x + y) - inner(H, x - y, x - y))
    e1 = hilbert_sum_square(h, hx, hy)
    e2 = hilbert_diff_square(h, hx, hy)
    return by(linarith, e1, e2)


@theorem(theory="hilbert_spaces")
def inner_pythagoras(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy, o = given(is_ispace(H), x in iset(H), y in iset(H), inner(H, x, y) == 0)
    show(inner(H, x + y, x + y) == inner(H, x, x) + inner(H, y, y))
    e1 = hilbert_sum_square(h, hx, hy)
    return by(linarith, e1, o)


# --- continuity and completeness -----------------------------------------------------------------


@theorem(theory="hilbert_spaces")
def inner_nlimit(H: "('a set, 'a ⇒ 'a ⇒ real) prod", f: "'t ⇒ 'a", g: "'t ⇒ 'a", l: a, k: a, net: "'t net"):
    """The inner product is continuous."""
    h, fm, gm, lm, km, lf, lg = given(is_ispace(H), all(f(x) in iset(H) for x in htimes), all(g(x) in iset(H) for x in htimes),
                                      l in iset(H), k in iset(H), nlimit(inner_nspace(H), f, l, net), nlimit(inner_nspace(H), g, k, net))
    show(tendsto_real(lambda x: inner(H, f(x), g(x)), inner(H, l, k), net))
    V = inner_nspace(H)
    sv: is_nspace(V) = is_nspace_inner_nspace(h)
    ns = hilbert_nset(H)
    fv: all(f(x) in nset(V) for x in htimes) = by(ns, fm)
    gv: all(g(x) in nset(V) for x in htimes) = by(ns, gm)
    lv: l in nset(V) = by(ns, lm)
    kv: k in nset(V) = by(ns, km)
    a0: tendsto_real(lambda x: nnorm(V, f(x) - l), 0, net) = L.banach_nlimit_norm_null(lf)
    b0: tendsto_real(lambda x: nnorm(V, g(x) - k), 0, net) = L.banach_nlimit_norm_null(lg)
    gn: tendsto_real(lambda x: nnorm(V, g(x)), nnorm(V, k), net) = L.banach_nlimit_norm(sv, gv, kv, lg)
    p1: tendsto_real(lambda x: nnorm(V, f(x) - l) * nnorm(V, g(x)), 0 * nnorm(V, k), net) = L.reallim_mul(a0, gn)
    p2: tendsto_real(lambda x: nnorm(V, l) * nnorm(V, g(x) - k), nnorm(V, l) * 0, net) = L.reallim_lmul(b0)
    p3: tendsto_real(lambda x: nnorm(V, f(x) - l) * nnorm(V, g(x)) + nnorm(V, l) * nnorm(V, g(x) - k), 0 * nnorm(V, k) + nnorm(V, l) * 0, net) = L.reallim_add(p1, p2)
    z: 0 * nnorm(V, k) + nnorm(V, l) * 0 == 0 = ring
    p4: tendsto_real(lambda x: nnorm(V, f(x) - l) * nnorm(V, g(x)) + nnorm(V, l) * nnorm(V, g(x) - k), 0, net) = by(z, p3)
    for x in htimes:
        p: f(x) in iset(H) = fm
        q: g(x) in iset(H) = gm
        d1: f(x) - l in iset(H) = hilbert_sub_in(h, p, lm)
        d2: g(x) - k in iset(H) = hilbert_sub_in(h, q, km)
        e1: inner(H, f(x) - l, g(x)) == inner(H, f(x), g(x)) - inner(H, l, g(x)) = inner_sub_left(h, p, lm, q)
        e2: inner(H, l, g(x) - k) == inner(H, l, g(x)) - inner(H, l, k) = inner_sub_right(h, q, km, lm)
        c1: abs(inner(H, f(x) - l, g(x))) <= nnorm(V, f(x) - l) * nnorm(V, g(x)) = inner_cauchy_schwarz(h, d1, q)
        c2: abs(inner(H, l, g(x) - k)) <= nnorm(V, l) * nnorm(V, g(x) - k) = inner_cauchy_schwarz(h, lm, d2)
        t1 = L.real_abs_bounds(inner(H, f(x) - l, g(x)), nnorm(V, f(x) - l) * nnorm(V, g(x)))
        t2 = L.real_abs_bounds(inner(H, l, g(x) - k), nnorm(V, l) * nnorm(V, g(x) - k))
        b1: -(nnorm(V, f(x) - l) * nnorm(V, g(x))) <= inner(H, f(x) - l, g(x)) and inner(H, f(x) - l, g(x)) <= nnorm(V, f(x) - l) * nnorm(V, g(x)) = by(t1, c1)
        b2: -(nnorm(V, l) * nnorm(V, g(x) - k)) <= inner(H, l, g(x) - k) and inner(H, l, g(x) - k) <= nnorm(V, l) * nnorm(V, g(x) - k) = by(t2, c2)
        lo: -(nnorm(V, f(x) - l) * nnorm(V, g(x)) + nnorm(V, l) * nnorm(V, g(x) - k)) <= inner(H, f(x), g(x)) - inner(H, l, k) = by(linarith, b1, b2, e1, e2)
        hi: inner(H, f(x), g(x)) - inner(H, l, k) <= nnorm(V, f(x) - l) * nnorm(V, g(x)) + nnorm(V, l) * nnorm(V, g(x) - k) = by(linarith, b1, b2, e1, e2)
        le: abs(inner(H, f(x), g(x)) - inner(H, l, k)) <= nnorm(V, f(x) - l) * nnorm(V, g(x)) + nnorm(V, l) * nnorm(V, g(x) - k) = by(L.real_abs_bounds, lo, hi)
    all_: all(abs(inner(H, f(x), g(x)) - inner(H, l, k)) <= nnorm(V, f(x) - l) * nnorm(V, g(x)) + nnorm(V, l) * nnorm(V, g(x) - k) for x in htimes) = auto(le)
    ev: eventually(lambda x: abs(inner(H, f(x), g(x)) - inner(H, l, k)) <= nnorm(V, f(x) - l) * nnorm(V, g(x)) + nnorm(V, l) * nnorm(V, g(x) - k), net) = L.banach_eventually_all(all_)
    nul: tendsto_real(lambda x: inner(H, f(x), g(x)) - inner(H, l, k), 0, net) = L.reallim_null_comparison(ev, p4)
    return hilbert_tendsto_of_null(nul)


@theorem(theory="hilbert_spaces")
def hilbert_tendsto_of_null(f: "'t ⇒ real", l: real, net: "'t net"):
    h = given(tendsto_real(lambda x: f(x) - l, 0, net))
    show(tendsto_real(f, l, net))
    c: tendsto_real(lambda x: l, l, net) = L.reallim_const
    s: tendsto_real(lambda x: f(x) - l + l, 0 + l, net) = L.reallim_add(h, c)
    z: 0 + l == l = ring
    for x in htimes:
        e: f(x) - l + l == f(x) = ring
    fe: Fn[t, real](lambda x: f(x) - l + l) == f = L.extension(e)
    return by(z, fe, s)


@theorem(theory="hilbert_spaces")
def ncomplete_of_nclosed(V: "('a set, 'a ⇒ real) prod", C: Set[a]):
    """In a Banach space a closed set is complete."""
    hb, hc = given(is_banach(V), nclosed(V, C))
    show(ncomplete_in(V, C))
    d = L.nclosed_def(hc)
    c1 = L.conjD1(d)
    c2 = L.conjD2(d)
    b2 = L.conjD2(L.is_banach_def(hb))
    for u in hseqs:
        if ncauchy(V, u):
            hu: ncauchy(V, u)
            if all(u(n) in C for n in nat):
                hin: all(u(n) in C for n in nat)
                l, hl = choose(b2(u, hu))
                r: l in C = by(blast, c2(u, l), hin, hl)
                q: any((l in C) and nlimit(V, u, l, sequentially) for l in ha) = by(L.conjI(r, L.conjD2(hl)), witness=l)
    k: all(implies(ncauchy(V, u), implies(all(u(n) in C for n in nat), any((l in C) and nlimit(V, u, l, sequentially) for l in ha))) for u in hseqs) = auto(q)
    return by(L.ncomplete_in_def, L.conjI(c1, k))


@theorem(theory="hilbert_spaces")
def ncomplete_in_parts(V: "('a set, 'a ⇒ real) prod", C: Set[a], u: "nat ⇒ 'a"):
    hc, hu, hin = given(ncomplete_in(V, C), ncauchy(V, u), all(u(n) in C for n in nat))
    show(any((l in C) and nlimit(V, u, l, sequentially) for l in ha))
    d = L.ncomplete_in_def(hc)
    k = L.conjD2(d)
    return by(k(u), hu, hin)


@theorem(theory="hilbert_spaces")
def ncomplete_in_subset(V: "('a set, 'a ⇒ real) prod", C: Set[a], x: a):
    hc, hx = given(ncomplete_in(V, C), x in C)
    show(x in nset(V))
    d = L.ncomplete_in_def(hc)
    s = L.conjD1(d)
    all_: all(implies(y in C, y in nset(V)) for y in ha) = by(L.subset_def, s)
    return by(all_(x), hx)


# --- projection onto a complete convex set -------------------------------------------------------


@theorem(theory="hilbert_spaces")
def hilbert_steps_small(e: real):
    pos = given(0 < e)
    show(any(all(implies(N <= n, real_inverse(real(n) + 1) < e) for n in nat) for N in nat))
    some: any((N != 0) and ((0 < real_inverse(real(N))) and (real_inverse(real(N)) < e)) for N in nat) = by(L.real_arch_inv, pos)
    N, three = choose(some)
    two = L.conjD2(three)
    small = L.conjD2(two)
    n_pos: 0 < real(N) = by(L.real_lt_inv_eq, L.conjD1(two))
    for n in nat:
        if N <= n:
            le: real(N) <= real(n) = by(L.real_of_nat_le, N <= n)
            lt: real(N) < real(n) + 1 = by(linarith, le)
            inv: real_inverse(real(n) + 1) < real_inverse(real(N)) = L.real_lt_inv2(n_pos, lt)
            at: real_inverse(real(n) + 1) < e = by(linarith, inv, small)
    return by(at, witness=N)


@theorem(theory="hilbert_spaces")
def hilbert_step_pos(n: nat):
    show(0 < real_inverse(real(n) + 1))
    z: 0 <= real(n) = L.real_pos
    p: 0 < real(n) + 1 = by(linarith, z)
    return L.real_lt_inv(p)


@theorem(theory="hilbert_spaces")
def hilbert_dist_inf(H: "('a set, 'a ⇒ 'a ⇒ real) prod", C: Set[a], x: a):
    """The squared distances from x to a nonempty set have a greatest lower bound."""
    h, sub, ne, hx = given(is_ispace(H), all(implies(z in C, z in iset(H)) for z in ha), any(z in C for z in ha), x in iset(H))
    show(any((0 <= d) and (all(implies(z in C, d <= inner(H, x - z, x - z)) for z in ha)
         and all(implies(0 < e, any((z in C) and (inner(H, x - z, x - z) < d + e) for z in ha)) for e in real)) for d in real))
    S = {r for r in real if any((z in C) and (r == inner(H, x - z, x - z)) for z in ha)}
    z0, hz0 = choose(ne)
    rf: inner(H, x - z0, x - z0) == inner(H, x - z0, x - z0) = auto
    w0: any((z in C) and (inner(H, x - z0, x - z0) == inner(H, x - z, x - z)) for z in ha) = by(L.conjI(hz0, rf), witness=z0)
    m0: (inner(H, x - z0, x - z0) in S) == any((z in C) and (inner(H, x - z0, x - z0) == inner(H, x - z, x - z)) for z in ha) = L.member_collect
    in0: inner(H, x - z0, x - z0) in S = by(auto, m0, w0)
    for y in real:
        my: (y in S) == any((z in C) and (y == inner(H, x - z, x - z)) for z in ha) = L.member_collect
        if y in S:
            ys: y in S
            ex: any((z in C) and (y == inner(H, x - z, x - z)) for z in ha) = by(auto, my, ys)
            z1, hz1 = choose(ex)
            zc: z1 in C = L.conjD1(hz1)
            zi: z1 in iset(H) = by(sub, zc)
            dd: x - z1 in iset(H) = hilbert_sub_in(h, hx, zi)
            nn: 0 <= inner(H, x - z1, x - z1) = inner_self_nonneg(h, dd)
            ye: y == inner(H, x - z1, x - z1) = L.conjD2(hz1)
            low: 0 <= y = by(linarith, nn, ye)
    low_all: all(implies(y in S, 0 <= y) for y in real) = auto(low)
    bnd: any(all(implies(y in S, b <= y) for y in real) for b in real) = by(low_all, witness=0)
    nem: ~(S == Set[real]()) = hilbert_member_nonempty(in0)
    bot = L.inf(nem, bnd)
    lb = L.conjD1(bot)
    gl = L.conjD2(bot)
    d0: 0 <= inf(S) = by(gl(real(0)), low_all)
    for z in ha:
        if z in C:
            zc: z in C
            rf2: inner(H, x - z, x - z) == inner(H, x - z, x - z) = auto
            w: any((w in C) and (inner(H, x - z, x - z) == inner(H, x - w, x - w)) for w in ha) = by(L.conjI(zc, rf2), witness=z)
            m: (inner(H, x - z, x - z) in S) == any((w in C) and (inner(H, x - z, x - z) == inner(H, x - w, x - w)) for w in ha) = L.member_collect
            ins: inner(H, x - z, x - z) in S = by(auto, m, w)
            le: inf(S) <= inner(H, x - z, x - z) = by(lb, ins)
    le_all: all(implies(z in C, inf(S) <= inner(H, x - z, x - z)) for z in ha) = auto(le)
    for e in real:
        if 0 < e:
            lt: inf(S) < inf(S) + e = linarith(0 < e)
            ap: any((y in S) and (y < inf(S) + e) for y in real) = L.inf_approach(nem, bnd, lt)
            y, hy = choose(ap)
            ys: y in S = L.conjD1(hy)
            my: (y in S) == any((z in C) and (y == inner(H, x - z, x - z)) for z in ha) = L.member_collect
            ex: any((z in C) and (y == inner(H, x - z, x - z)) for z in ha) = by(auto, my, ys)
            z1, hz1 = choose(ex)
            ye: y == inner(H, x - z1, x - z1) = L.conjD2(hz1)
            yl: y < inf(S) + e = L.conjD2(hy)
            near: inner(H, x - z1, x - z1) < inf(S) + e = by(linarith, ye, yl)
            res: any((z in C) and (inner(H, x - z, x - z) < inf(S) + e) for z in ha) = by(L.conjI(L.conjD1(hz1), near), witness=z1)
    ap_all: all(implies(0 < e, any((z in C) and (inner(H, x - z, x - z) < inf(S) + e) for z in ha)) for e in real) = auto(res)
    return by(L.conjI(d0, L.conjI(le_all, ap_all)), witness=inf(S))


@theorem(theory="hilbert_spaces")
def hilbert_member_nonempty(x: a, S: Set[a]):
    h = given(x in S)
    show(~(S == Set[a]()))
    if S == Set[a]():
        e: S == Set[a]()
        n: ~(x in Set[a]()) = L.member_empty
        f: False = by(auto, e, h, n)
    return L.negI(f)


@theorem(theory="hilbert_spaces")
def hilbert_mid_vec(S: Set[a], x: a, p: a, q: a):
    """x minus the midpoint of p and q is the midpoint of x - p and x - q."""
    h = given(is_vset(S))
    show(x - (scale(real(1) / 2, p) + scale(1 - real(1) / 2, q)) == scale(real(1) / 2, x - p) + scale(real(1) / 2, x - q))
    c: 1 - real(1) / 2 == real(1) / 2 = ring
    a1: scale(real(1) / 2, x - p) == scale(real(1) / 2, x) - scale(real(1) / 2, p) = L.vs_scale_sub(h)
    a2: scale(real(1) / 2, x - q) == scale(real(1) / 2, x) - scale(real(1) / 2, q) = L.vs_scale_sub(h)
    a3: scale(real(1) / 2, x) + scale(real(1) / 2, x) - (scale(real(1) / 2, p) + scale(real(1) / 2, q)) == scale(real(1) / 2, x) - scale(real(1) / 2, p) + (scale(real(1) / 2, x) - scale(real(1) / 2, q)) = L.vs_sub_add4(h)
    a4: scale(real(1) / 2 + real(1) / 2, x) == scale(real(1) / 2, x) + scale(real(1) / 2, x) = L.vs_scale_add_left(h)
    one: real(1) / 2 + real(1) / 2 == 1 = ring
    a5: scale(real(1), x) == x = L.vs_one(h)
    sum_: scale(real(1) / 2, x) + scale(real(1) / 2, x) == x = by(a4, one, a5)
    lhs: x - (scale(real(1) / 2, p) + scale(1 - real(1) / 2, q)) == x - (scale(real(1) / 2, p) + scale(real(1) / 2, q)) = by(c)
    mid: x - (scale(real(1) / 2, p) + scale(real(1) / 2, q)) == scale(real(1) / 2, x - p) + scale(real(1) / 2, x - q) = by(a1, a2, a3, sum_)
    return by(lhs, mid)


@theorem(theory="hilbert_spaces")
def hilbert_diff_diff(S: Set[a], x: a, p: a, q: a):
    h = given(is_vset(S))
    show(x - q - (x - p) == p - q)
    b: x - q - (x - p) == x - x + (p - q) = L.banach_vs_sub_sub(h)
    z: x - x == scale(0, p - q) = L.vs_sub_self(h)
    za: scale(0, p - q) + (p - q) == p - q = L.vs_zero_add(h)
    return by(b, z, za)


@theorem(theory="hilbert_spaces")
def hilbert_midpoint_gap(H: "('a set, 'a ⇒ 'a ⇒ real) prod", C: Set[a], x: a, p: a, q: a, d: real):
    h, sub, cv, hx, hp, hq, low = given(is_ispace(H), all(implies(z in C, z in iset(H)) for z in ha), vec_convex(C),
                                        x in iset(H), p in C, q in C, all(implies(z in C, d <= inner(H, x - z, x - z)) for z in ha))
    show(inner(H, p - q, p - q) <= 2 * inner(H, x - p, x - p) + 2 * inner(H, x - q, x - q) - 4 * d)
    vs: is_vset(iset(H)) = hilbert_vset(h)
    pi: p in iset(H) = by(sub, hp)
    qi: q in iset(H) = by(sub, hq)
    u = x - p
    v = x - q
    ui: x - p in iset(H) = hilbert_sub_in(h, hx, pi)
    vi: x - q in iset(H) = hilbert_sub_in(h, hx, qi)
    conv = L.vec_convex_def(cv)
    h0: 0 <= real(1) / 2 = linarith
    h1: real(1) / 2 <= 1 = linarith
    mc: scale(real(1) / 2, p) + scale(1 - real(1) / 2, q) in C = by(conv(p, q, real(1) / 2), hp, hq, h0, h1)
    le: d <= inner(H, x - (scale(real(1) / 2, p) + scale(1 - real(1) / 2, q)), x - (scale(real(1) / 2, p) + scale(1 - real(1) / 2, q))) = by(low, mc)
    mv: x - (scale(real(1) / 2, p) + scale(1 - real(1) / 2, q)) == scale(real(1) / 2, x - p) + scale(real(1) / 2, x - q) = hilbert_mid_vec(vs)
    le2: d <= inner(H, scale(real(1) / 2, x - p) + scale(real(1) / 2, x - q), scale(real(1) / 2, x - p) + scale(real(1) / 2, x - q)) = by(mv, le)
    sq = inner_square(h, ui, vi, c0=real(1) / 2, d0=real(1) / 2)
    ss = hilbert_sum_square(h, ui, vi)
    ds = hilbert_diff_square(h, vi, ui)
    cm: inner(H, x - q, x - p) == inner(H, x - p, x - q) = inner_comm(h, vi, ui)
    dd: x - q - (x - p) == p - q = hilbert_diff_diff(vs)
    ds2: inner(H, p - q, p - q) == inner(H, x - q, x - q) - 2 * inner(H, x - q, x - p) + inner(H, x - p, x - p) = by(dd, ds)
    a1 = inner(H, x - p, x - p)
    a2 = inner(H, x - p, x - q)
    a3 = inner(H, x - q, x - q)
    r: real(1) / 2 * (real(1) / 2) * a1 + 2 * (real(1) / 2) * (real(1) / 2) * a2 + real(1) / 2 * (real(1) / 2) * a3 == (a1 + 2 * a2 + a3) / 4 = ring
    le3: d <= (a1 + 2 * a2 + a3) / 4 = by(linarith, le2, sq, r)
    return by(linarith, le3, ds2, cm)


NEW = [
    ('vec_ispace',
     {'name': 'hilbert_le_abs', 'ty': 'thm', 'vars': {'x': 'real'}, 'prop': 'x ≤ abs x ∧ -(abs x) ≤ x'}),
    ('hilbert_le_abs',
     {'name': 'hilbert_abs_sq', 'ty': 'thm', 'vars': {'x': 'real'}, 'prop': 'abs x * abs x = x * x'}),
    ('hilbert_abs_sq',
     {'name': 'hilbert_vset', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod"}, 'prop': 'is_ispace H ⟶ is_vset (iset H)'}),
    ('hilbert_vset',
     {'name': 'inner_comm', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H x y = inner H y x'}),
    ('inner_comm',
     {'name': 'inner_add_left', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a", 'z': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ z ∈ iset H ⟶ inner H (x + y) z = inner H x z + inner H y z'}),
    ('inner_add_left',
     {'name': 'inner_scale_left', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'c0': 'real', 'x': "'a", 'y': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H (scale c0 x) y = c0 * inner H x y'}),
    ('inner_scale_left',
     {'name': 'inner_self_nonneg', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ 0 ≤ inner H x x'}),
    ('inner_self_nonneg',
     {'name': 'hilbert_add_in', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ x + y ∈ iset H'}),
    ('hilbert_add_in',
     {'name': 'hilbert_scale_in', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'c0': 'real', 'x': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ scale c0 x ∈ iset H'}),
    ('hilbert_scale_in',
     {'name': 'hilbert_sub_in', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ x - y ∈ iset H'}),
    ('hilbert_sub_in',
     {'name': 'inner_add_right', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a", 'z': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ z ∈ iset H ⟶ inner H z (x + y) = inner H z x + inner H z y'}),
    ('inner_add_right',
     {'name': 'inner_scale_right', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'c0': 'real', 'x': "'a", 'y': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H x (scale c0 y) = c0 * inner H x y'}),
    ('inner_scale_right',
     {'name': 'inner_zero_left', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H (scale 0 x) y = 0'}),
    ('inner_zero_left',
     {'name': 'inner_sub_left', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a", 'z': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ z ∈ iset H ⟶ inner H (x - y) z = inner H x z - inner H y z'}),
    ('inner_sub_left',
     {'name': 'inner_sub_right', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a", 'z': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ z ∈ iset H ⟶ inner H z (x - y) = inner H z x - inner H z y'}),
    ('inner_sub_right',
     {'name': 'inner_square', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a", 'c0': 'real', 'd0': 'real'}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H (scale c0 x + scale d0 y) (scale c0 x + scale d0 y) = c0 * c0 * inner H x x + 2 * c0 * d0 * inner H x y + d0 * d0 * inner H y y'}),
    ('inner_square',
     {'name': 'hilbert_quadratic', 'ty': 'thm', 'vars': {'p': 'real', 'q': 'real', 'r': 'real'}, 'prop': '(∀s. 0 ≤ p - 2 * s * q + s * s * r) ⟶ 0 ≤ r ⟶ 0 ≤ p ⟶ q * q ≤ p * r'}),
    ('hilbert_quadratic',
     {'name': 'hilbert_cs_square', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H x y * inner H x y ≤ inner H x x * inner H y y'}),
    ('hilbert_cs_square',
     {'name': 'inner_zero_norm', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H x x = 0 ⟶ inner H x y = 0'}),
    ('inner_zero_norm',
     {'name': 'hilbert_nset', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod"}, 'prop': 'nset (inner_nspace H) = iset H'}),
    ('hilbert_nset',
     {'name': 'hilbert_nnorm', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod"}, 'prop': 'nnorm (inner_nspace H) = (λx. sqrt (inner H x x))'}),
    ('hilbert_nnorm',
     {'name': 'hilbert_norm', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a"}, 'prop': 'nnorm (inner_nspace H) x = sqrt (inner H x x)'}),
    ('hilbert_norm',
     {'name': 'hilbert_norm_nonneg', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ 0 ≤ nnorm (inner_nspace H) x'}),
    ('hilbert_norm_nonneg',
     {'name': 'hilbert_norm_sq', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ nnorm (inner_nspace H) x * nnorm (inner_nspace H) x = inner H x x'}),
    ('hilbert_norm_sq',
     {'name': 'hilbert_abs_root', 'ty': 'thm', 'vars': {'r': 'real', 'q': 'real'}, 'prop': '0 ≤ r ⟶ q * q ≤ r * r ⟶ abs q ≤ r'}),
    ('hilbert_abs_root',
     {'name': 'inner_cauchy_schwarz', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ abs (inner H x y) ≤ nnorm (inner_nspace H) x * nnorm (inner_nspace H) y'}),
    ('inner_cauchy_schwarz',
     {'name': 'hilbert_norm_scale', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'c0': 'real', 'x': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ nnorm (inner_nspace H) (scale c0 x) = abs c0 * nnorm (inner_nspace H) x'}),
    ('hilbert_norm_scale',
     {'name': 'hilbert_sum_square', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H (x + y) (x + y) = inner H x x + 2 * inner H x y + inner H y y'}),
    ('hilbert_sum_square',
     {'name': 'hilbert_triangle', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ nnorm (inner_nspace H) (x + y) ≤ nnorm (inner_nspace H) x + nnorm (inner_nspace H) y'}),
    ('hilbert_triangle',
     {'name': 'is_nspace_inner_nspace', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod"}, 'prop': 'is_ispace H ⟶ is_nspace (inner_nspace H)'}),
    ('is_nspace_inner_nspace',
     {'name': 'hilbert_diff_square', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H (x - y) (x - y) = inner H x x - 2 * inner H x y + inner H y y'}),
    ('hilbert_diff_square',
     {'name': 'inner_parallelogram', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H (x + y) (x + y) + inner H (x - y) (x - y) = 2 * inner H x x + 2 * inner H y y'}),
    ('inner_parallelogram',
     {'name': 'inner_polarization', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ 4 * inner H x y = inner H (x + y) (x + y) - inner H (x - y) (x - y)'}),
    ('inner_polarization',
     {'name': 'inner_pythagoras', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H x y = 0 ⟶ inner H (x + y) (x + y) = inner H x x + inner H y y'}),
    ('inner_pythagoras',
     {'name': 'hilbert_tendsto_of_null', 'ty': 'thm', 'vars': {'f': "'t ⇒ real", 'l': 'real', 'net': "'t net"}, 'prop': 'tendsto_real (λx. f x - l) 0 net ⟶ tendsto_real f l net'}),
    ('hilbert_tendsto_of_null',
     {'name': 'inner_nlimit', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'g': "'t ⇒ 'a", 'l': "'a", 'k': "'a", 'net': "'t net"}, 'prop': 'is_ispace H ⟶ (∀x. f x ∈ iset H) ⟶ (∀x. g x ∈ iset H) ⟶ l ∈ iset H ⟶ k ∈ iset H ⟶ nlimit (inner_nspace H) f l net ⟶ nlimit (inner_nspace H) g k net ⟶ tendsto_real (λx. inner H (f x) (g x)) (inner H l k) net'}),
    ('inner_nlimit',
     {'name': 'ncomplete_of_nclosed', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'C': "'a set"}, 'prop': 'is_banach V ⟶ nclosed V C ⟶ ncomplete_in V C'}),
    ('ncomplete_of_nclosed',
     {'name': 'ncomplete_in_parts', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'C': "'a set", 'u': "nat ⇒ 'a"}, 'prop': 'ncomplete_in V C ⟶ ncauchy V u ⟶ (∀n. u n ∈ C) ⟶ (∃l. l ∈ C ∧ nlimit V u l sequentially)'}),
    ('ncomplete_in_parts',
     {'name': 'ncomplete_in_subset', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'C': "'a set", 'x': "'a"}, 'prop': 'ncomplete_in V C ⟶ x ∈ C ⟶ x ∈ nset V'}),
    ('ncomplete_in_subset',
     {'name': 'hilbert_steps_small', 'ty': 'thm', 'vars': {'e': 'real'}, 'prop': '0 < e ⟶ (∃N. ∀n. N ≤ n ⟶ real_inverse (of_nat n + 1) < e)'}),
    ('hilbert_steps_small',
     {'name': 'hilbert_step_pos', 'ty': 'thm', 'vars': {'n': 'nat'}, 'prop': '0 < real_inverse (of_nat n + 1)'}),
    ('hilbert_step_pos',
     {'name': 'hilbert_member_nonempty', 'ty': 'thm', 'vars': {'x': "'a", 'S': "'a set"}, 'prop': 'x ∈ S ⟶ ¬(S = ∅)'}),
    ('hilbert_member_nonempty',
     {'name': 'hilbert_dist_inf', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'C': "'a set", 'x': "'a"}, 'prop': 'is_ispace H ⟶ (∀z. z ∈ C ⟶ z ∈ iset H) ⟶ (∃z. z ∈ C) ⟶ x ∈ iset H ⟶ (∃d. 0 ≤ d ∧ (∀z. z ∈ C ⟶ d ≤ inner H (x - z) (x - z)) ∧ (∀e. 0 < e ⟶ (∃z. z ∈ C ∧ inner H (x - z) (x - z) < d + e)))'}),
    ('hilbert_dist_inf',
     {'name': 'hilbert_mid_vec', 'ty': 'thm', 'vars': {'S': "'a set", 'x': "'a", 'p': "'a", 'q': "'a"}, 'prop': 'is_vset S ⟶ x - (scale (1 / 2) p + scale (1 - 1 / 2) q) = scale (1 / 2) (x - p) + scale (1 / 2) (x - q)'}),
    ('hilbert_mid_vec',
     {'name': 'hilbert_diff_diff', 'ty': 'thm', 'vars': {'S': "'a set", 'x': "'a", 'p': "'a", 'q': "'a"}, 'prop': 'is_vset S ⟶ x - q - (x - p) = p - q'}),
    ('hilbert_diff_diff',
     {'name': 'hilbert_midpoint_gap', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'C': "'a set", 'x': "'a", 'p': "'a", 'q': "'a", 'd': 'real'}, 'prop': 'is_ispace H ⟶ (∀z. z ∈ C ⟶ z ∈ iset H) ⟶ vec_convex C ⟶ x ∈ iset H ⟶ p ∈ C ⟶ q ∈ C ⟶ (∀z. z ∈ C ⟶ d ≤ inner H (x - z) (x - z)) ⟶ inner H (p - q) (p - q) ≤ 2 * inner H (x - p) (x - p) + 2 * inner H (x - q) (x - q) - 4 * d'}),
]
