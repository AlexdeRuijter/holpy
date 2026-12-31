"""Proofs of the ``hilbert_spaces`` theorems: inner products, projection onto a complete convex
set, the Riesz representation and weak limits.

A space is a pair (set, inner product). In ``is_semi_ispace`` and ``is_semi_hilbert`` the inner
product of a nonzero vector with itself may be 0, so that a limit, a projection and a representing
vector are unique only up to norm 0; in ``is_ispace`` and ``is_hilbert`` they are unique."""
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
    h = given(is_semi_ispace(H))
    show(is_vset(iset(H)))
    d = L.is_semi_ispace_def(h)
    return L.conjD1(d)


@theorem(theory="hilbert_spaces")
def inner_comm(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    """The inner product is symmetric."""
    h, hx, hy = given(is_semi_ispace(H), x in iset(H), y in iset(H))
    show(inner(H, x, y) == inner(H, y, x))
    c = L.conjD1(L.conjD2(L.is_semi_ispace_def(h)))
    return by(c(x, y), hx, hy)


@theorem(theory="hilbert_spaces")
def inner_add_left(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a, z: a):
    """The inner product is additive in the first argument."""
    h, hx, hy, hz = given(is_semi_ispace(H), x in iset(H), y in iset(H), z in iset(H))
    show(inner(H, x + y, z) == inner(H, x, z) + inner(H, y, z))
    c = L.conjD1(L.conjD2(L.conjD2(L.is_semi_ispace_def(h))))
    return by(c(x, y, z), hx, hy, hz)


@theorem(theory="hilbert_spaces")
def inner_scale_left(H: "('a set, 'a ⇒ 'a ⇒ real) prod", c0: real, x: a, y: a):
    """A scalar comes out of the first argument of the inner product."""
    h, hx, hy = given(is_semi_ispace(H), x in iset(H), y in iset(H))
    show(inner(H, scale(c0, x), y) == c0 * inner(H, x, y))
    c = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.is_semi_ispace_def(h)))))
    return by(c(c0, x, y), hx, hy)


@theorem(theory="hilbert_spaces")
def inner_self_nonneg(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a):
    """The inner product of a vector with itself is nonnegative."""
    h, hx = given(is_semi_ispace(H), x in iset(H))
    show(0 <= inner(H, x, x))
    c = L.conjD2(L.conjD2(L.conjD2(L.conjD2(L.is_semi_ispace_def(h)))))
    return by(c(x), hx)


@theorem(theory="hilbert_spaces")
def hilbert_add_in(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_semi_ispace(H), x in iset(H), y in iset(H))
    show(x + y in iset(H))
    return L.vs_add(hilbert_vset(h), hx, hy)


@theorem(theory="hilbert_spaces")
def hilbert_scale_in(H: "('a set, 'a ⇒ 'a ⇒ real) prod", c0: real, x: a):
    h, hx = given(is_semi_ispace(H), x in iset(H))
    show(scale(c0, x) in iset(H))
    return L.vs_scale(hilbert_vset(h), hx)


@theorem(theory="hilbert_spaces")
def hilbert_sub_in(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_semi_ispace(H), x in iset(H), y in iset(H))
    show(x - y in iset(H))
    return L.vs_sub_in(hilbert_vset(h), hx, hy)


@theorem(theory="hilbert_spaces")
def inner_add_right(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a, z: a):
    """The inner product is additive in the second argument."""
    h, hx, hy, hz = given(is_semi_ispace(H), x in iset(H), y in iset(H), z in iset(H))
    show(inner(H, z, x + y) == inner(H, z, x) + inner(H, z, y))
    s = hilbert_add_in(h, hx, hy)
    e1 = inner_comm(h, hz, s)
    e2 = inner_add_left(h, hx, hy, hz)
    e3 = inner_comm(h, hx, hz)
    e4 = inner_comm(h, hy, hz)
    return by(linarith, e1, e2, e3, e4)


@theorem(theory="hilbert_spaces")
def inner_scale_right(H: "('a set, 'a ⇒ 'a ⇒ real) prod", c0: real, x: a, y: a):
    """A scalar comes out of the second argument of the inner product."""
    h, hx, hy = given(is_semi_ispace(H), x in iset(H), y in iset(H))
    show(inner(H, x, scale(c0, y)) == c0 * inner(H, x, y))
    s = hilbert_scale_in(h, hy, c0=c0)
    e1 = inner_comm(h, hx, s)
    e2: inner(H, scale(c0, y), x) == c0 * inner(H, y, x) = inner_scale_left(h, hy, hx)
    e3 = inner_comm(h, hy, hx)
    return by(e1, e2, e3)


@theorem(theory="hilbert_spaces")
def inner_zero_left(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    """The inner product with the zero vector vanishes."""
    h, hx, hy = given(is_semi_ispace(H), x in iset(H), y in iset(H))
    show(inner(H, scale(0, x), y) == 0)
    e: inner(H, scale(0, x), y) == 0 * inner(H, x, y) = inner_scale_left(h, hx, hy)
    z: 0 * inner(H, x, y) == 0 = ring
    return by(e, z)


@theorem(theory="hilbert_spaces")
def inner_sub_left(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a, z: a):
    """The inner product of a difference in the first argument."""
    h, hx, hy, hz = given(is_semi_ispace(H), x in iset(H), y in iset(H), z in iset(H))
    show(inner(H, x - y, z) == inner(H, x, z) - inner(H, y, z))
    my: scale(-1, y) in iset(H) = hilbert_scale_in(h, hy)
    e0: x - y == x + scale(-1, y) = L.vs_minus(hilbert_vset(h))
    e1: inner(H, x + scale(-1, y), z) == inner(H, x, z) + inner(H, scale(-1, y), z) = inner_add_left(h, hx, my, hz)
    e2: inner(H, scale(-1, y), z) == -1 * inner(H, y, z) = inner_scale_left(h, hy, hz)
    e3: inner(H, x - y, z) == inner(H, x + scale(-1, y), z) = by(e0)
    return by(linarith, e1, e2, e3)


@theorem(theory="hilbert_spaces")
def inner_sub_right(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a, z: a):
    """The inner product of a difference in the second argument."""
    h, hx, hy, hz = given(is_semi_ispace(H), x in iset(H), y in iset(H), z in iset(H))
    show(inner(H, z, x - y) == inner(H, z, x) - inner(H, z, y))
    s = hilbert_sub_in(h, hx, hy)
    e1 = inner_comm(h, hz, s)
    e2 = inner_sub_left(h, hx, hy, hz)
    e3 = inner_comm(h, hx, hz)
    e4 = inner_comm(h, hy, hz)
    return by(linarith, e1, e2, e3, e4)


@theorem(theory="hilbert_spaces")
def inner_square(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a, c0: real, d0: real):
    """The square of a linear combination of two vectors."""
    h, hx, hy = given(is_semi_ispace(H), x in iset(H), y in iset(H))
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
    h, hx, hy = given(is_semi_ispace(H), x in iset(H), y in iset(H))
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
    h, hx, hy, z = given(is_semi_ispace(H), x in iset(H), y in iset(H), inner(H, x, x) == 0)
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
    h, hx = given(is_semi_ispace(H), x in iset(H))
    show(0 <= nnorm(inner_nspace(H), x))
    n: 0 <= inner(H, x, x) = inner_self_nonneg(h, hx)
    s: 0 <= sqrt(inner(H, x, x)) = by(L.sqrt_le_0, n)
    return by(hilbert_norm(H, x), s)


@theorem(theory="hilbert_spaces")
def hilbert_norm_sq(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a):
    h, hx = given(is_semi_ispace(H), x in iset(H))
    show(nnorm(inner_nspace(H), x) * nnorm(inner_nspace(H), x) == inner(H, x, x))
    n: 0 <= inner(H, x, x) = inner_self_nonneg(h, hx)
    p: power(sqrt(inner(H, x, x)), 2) == inner(H, x, x) = by(L.sqrt_pow_2, n)
    q: sqrt(inner(H, x, x)) * sqrt(inner(H, x, x)) == power(sqrt(inner(H, x, x)), 2) = ring
    e = hilbert_norm(H, x)
    return by(e, p, q)


@theorem(theory="hilbert_spaces")
def inner_cauchy_schwarz(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    """The Cauchy-Schwarz inequality."""
    h, hx, hy = given(is_semi_ispace(H), x in iset(H), y in iset(H))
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
def is_semi_nspace_inner_nspace(H: "('a set, 'a ⇒ 'a ⇒ real) prod"):
    """An inner product space is a normed space for the square root of the inner product."""
    h = given(is_semi_ispace(H))
    show(is_semi_nspace(inner_nspace(H)))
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
    nm: is_seminorm(iset(H), nnorm(inner_nspace(H))) = L.nm_intro(a1, a2, a3)
    vs2: is_vset(nset(inner_nspace(H))) = by(ns, vs)
    nm2: is_seminorm(nset(inner_nspace(H)), nnorm(inner_nspace(H))) = by(ns, nm)
    return L.ns_intro(vs2, nm2)


@theorem(theory="hilbert_spaces")
def hilbert_triangle(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_semi_ispace(H), x in iset(H), y in iset(H))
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
    h, hx, hy = given(is_semi_ispace(H), x in iset(H), y in iset(H))
    show(inner(H, x + y, x + y) == inner(H, x, x) + 2 * inner(H, x, y) + inner(H, y, y))
    s: x + y in iset(H) = hilbert_add_in(h, hx, hy)
    e1: inner(H, x + y, x + y) == inner(H, x, x + y) + inner(H, y, x + y) = inner_add_left(h, hx, hy, s)
    e2: inner(H, x, x + y) == inner(H, x, x) + inner(H, x, y) = inner_add_right(h, hx, hy, hx)
    e3: inner(H, y, x + y) == inner(H, y, x) + inner(H, y, y) = inner_add_right(h, hx, hy, hy)
    e4: inner(H, y, x) == inner(H, x, y) = inner_comm(h, hy, hx)
    return by(linarith, e1, e2, e3, e4)


@theorem(theory="hilbert_spaces")
def hilbert_diff_square(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_semi_ispace(H), x in iset(H), y in iset(H))
    show(inner(H, x - y, x - y) == inner(H, x, x) - 2 * inner(H, x, y) + inner(H, y, y))
    s: x - y in iset(H) = hilbert_sub_in(h, hx, hy)
    e1: inner(H, x - y, x - y) == inner(H, x, x - y) - inner(H, y, x - y) = inner_sub_left(h, hx, hy, s)
    e2: inner(H, x, x - y) == inner(H, x, x) - inner(H, x, y) = inner_sub_right(h, hx, hy, hx)
    e3: inner(H, y, x - y) == inner(H, y, x) - inner(H, y, y) = inner_sub_right(h, hx, hy, hy)
    e4: inner(H, y, x) == inner(H, x, y) = inner_comm(h, hy, hx)
    return by(linarith, e1, e2, e3, e4)


@theorem(theory="hilbert_spaces")
def hilbert_norm_scale(H: "('a set, 'a ⇒ 'a ⇒ real) prod", c0: real, x: a):
    h, hx = given(is_semi_ispace(H), x in iset(H))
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
    """The parallelogram law."""
    h, hx, hy = given(is_semi_ispace(H), x in iset(H), y in iset(H))
    show(inner(H, x + y, x + y) + inner(H, x - y, x - y) == 2 * inner(H, x, x) + 2 * inner(H, y, y))
    e1 = hilbert_sum_square(h, hx, hy)
    e2 = hilbert_diff_square(h, hx, hy)
    return by(linarith, e1, e2)


@theorem(theory="hilbert_spaces")
def inner_polarization(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    """Polarization: the inner product is determined by the norm."""
    h, hx, hy = given(is_semi_ispace(H), x in iset(H), y in iset(H))
    show(4 * inner(H, x, y) == inner(H, x + y, x + y) - inner(H, x - y, x - y))
    e1 = hilbert_sum_square(h, hx, hy)
    e2 = hilbert_diff_square(h, hx, hy)
    return by(linarith, e1, e2)


@theorem(theory="hilbert_spaces")
def inner_pythagoras(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    """The Pythagorean theorem."""
    h, hx, hy, o = given(is_semi_ispace(H), x in iset(H), y in iset(H), inner(H, x, y) == 0)
    show(inner(H, x + y, x + y) == inner(H, x, x) + inner(H, y, y))
    e1 = hilbert_sum_square(h, hx, hy)
    return by(linarith, e1, o)


# --- continuity and completeness -----------------------------------------------------------------


@theorem(theory="hilbert_spaces")
def inner_nlimit(H: "('a set, 'a ⇒ 'a ⇒ real) prod", f: "'t ⇒ 'a", g: "'t ⇒ 'a", l: a, k: a, net: "'t net"):
    """The inner product is continuous."""
    h, fm, gm, lm, km, lf, lg = given(is_semi_ispace(H), all(f(x) in iset(H) for x in htimes), all(g(x) in iset(H) for x in htimes),
                                      l in iset(H), k in iset(H), nlimit(inner_nspace(H), f, l, net), nlimit(inner_nspace(H), g, k, net))
    show(tendsto_real(lambda x: inner(H, f(x), g(x)), inner(H, l, k), net))
    V = inner_nspace(H)
    sv: is_semi_nspace(V) = is_semi_nspace_inner_nspace(h)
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
    ev: eventually(lambda x: abs(inner(H, f(x), g(x)) - inner(H, l, k)) <= nnorm(V, f(x) - l) * nnorm(V, g(x)) + nnorm(V, l) * nnorm(V, g(x) - k), net) = L.always_eventually(all_)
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
    hb, hc = given(is_semi_banach(V), nclosed(V, C))
    show(ncomplete_in(V, C))
    d = L.nclosed_def(hc)
    c1 = L.conjD1(d)
    c2 = L.conjD2(d)
    b2 = L.conjD2(L.is_semi_banach_def(hb))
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
    """A Cauchy sequence in a complete set has a limit in the set."""
    hc, hu, hin = given(ncomplete_in(V, C), ncauchy(V, u), all(u(n) in C for n in nat))
    show(any((l in C) and nlimit(V, u, l, sequentially) for l in ha))
    d = L.ncomplete_in_def(hc)
    k = L.conjD2(d)
    return by(k(u), hu, hin)


@theorem(theory="hilbert_spaces")
def ncomplete_in_subset(V: "('a set, 'a ⇒ real) prod", C: Set[a], x: a):
    """A complete set lies in the space."""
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
    h, sub, ne, hx = given(is_semi_ispace(H), all(implies(z in C, z in iset(H)) for z in ha), any(z in C for z in ha), x in iset(H))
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
    h, sub, cv, hx, hp, hq, low = given(is_semi_ispace(H), all(implies(z in C, z in iset(H)) for z in ha), vec_convex(C),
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


@theorem(theory="hilbert_spaces")
def hilbert_lt_root(r: real, q: real):
    rp, lt = given(0 < r, q * q < r * r)
    show(q < r)
    if r <= q:
        le: r <= q
        z: 0 <= r = linarith(rp)
        m: r * r <= q * q = L.real_le_mul2(z, le, z, le)
        no: False = by(linarith, m, lt)
    return by(linarith, L.negI(no))


@theorem(theory="hilbert_spaces")
def hilbert_nearest_exists(H: "('a set, 'a ⇒ 'a ⇒ real) prod", C: Set[a], x: a):
    h, sub, cv, hc, ne, hx = given(is_semi_ispace(H), all(implies(z in C, z in iset(H)) for z in ha), vec_convex(C),
                                   ncomplete_in(inner_nspace(H), C), any(z in C for z in ha), x in iset(H))
    show(any((p in C) and (all(implies(z in C, inner(H, x - p, x - p) <= inner(H, x - z, x - z)) for z in ha)) for p in ha))
    V = inner_nspace(H)
    sv: is_semi_nspace(V) = is_semi_nspace_inner_nspace(h)
    ns = hilbert_nset(H)
    d, hd = choose(hilbert_dist_inf(h, sub, ne, hx))
    d0: 0 <= d = L.conjD1(hd)
    low: all(implies(z in C, d <= inner(H, x - z, x - z)) for z in ha) = L.conjD1(L.conjD2(hd))
    app: all(implies(0 < e, any((z in C) and (inner(H, x - z, x - z) < d + e) for z in ha)) for e in real) = L.conjD2(L.conjD2(hd))
    for n in nat:
        sp: 0 < real_inverse(real(n) + 1) = hilbert_step_pos(n)
        one: any((z in C) and (inner(H, x - z, x - z) < d + real_inverse(real(n) + 1)) for z in ha) = by(app, sp)
    exs: all(any((z in C) and (inner(H, x - z, x - z) < d + real_inverse(real(n) + 1)) for z in ha) for n in nat) = auto(one)
    sk: any(all((Z(n) in C) and (inner(H, x - Z(n), x - Z(n)) < d + real_inverse(real(n) + 1)) for n in nat) for Z in Fn[nat, a]) = by(L.skolem_thm, exs)
    Z, hZ = choose(sk)
    for n in nat:
        zc: Z(n) in C = L.conjD1(hZ(n))
        near: inner(H, x - Z(n), x - Z(n)) < d + real_inverse(real(n) + 1) = L.conjD2(hZ(n))
        zi: Z(n) in iset(H) = by(sub, zc)
        zv: Z(n) in nset(V) = by(ns, zi)
    for e in real:
        if 0 < e:
            ep: 0 < e
            ee: 0 < e * e / 4 = by(linarith, L.real_lt_mul(ep, ep))
            N, hN = choose(hilbert_steps_small(ee))
            for i in nat:
                for j in nat:
                    if N <= i:
                        ni: N <= i
                        if N <= j:
                            nj: N <= j
                            gap = hilbert_midpoint_gap(h, sub, cv, hx, zc(i), zc(j), low)
                            a1 = near(i)
                            a2 = near(j)
                            s1: real_inverse(real(i) + 1) < e * e / 4 = by(hN(i), ni)
                            s2: real_inverse(real(j) + 1) < e * e / 4 = by(hN(j), nj)
                            small: inner(H, Z(i) - Z(j), Z(i) - Z(j)) < e * e = by(linarith, gap, a1, a2, s1, s2)
                            dd: Z(i) - Z(j) in iset(H) = hilbert_sub_in(h, zi(i), zi(j))
                            sq = hilbert_norm_sq(h, dd)
                            lt: nnorm(V, Z(i) - Z(j)) * nnorm(V, Z(i) - Z(j)) < e * e = by(linarith, sq, small)
                            res: nnorm(V, Z(i) - Z(j)) < e = hilbert_lt_root(ep, lt)
            ex: any(all(all(implies(N <= i, implies(N <= j, nnorm(V, Z(i) - Z(j)) < e)) for j in nat) for i in nat) for N in nat) = by(res, witness=N)
    cau2: all(implies(0 < e, any(all(all(implies(N <= i, implies(N <= j, nnorm(V, Z(i) - Z(j)) < e)) for j in nat) for i in nat) for N in nat)) for e in real) = auto(ex)
    zall: all(Z(n) in nset(V) for n in nat) = auto(zv)
    cau: ncauchy(V, Z) = by(L.ncauchy_def, L.conjI(zall, cau2))
    zcall: all(Z(n) in C for n in nat) = auto(zc)
    lim = ncomplete_in_parts(hc, cau, zcall)
    l, hl = choose(lim)
    lc: l in C = L.conjD1(hl)
    nl: nlimit(V, Z, l, sequentially) = L.conjD2(hl)
    li: l in iset(H) = by(sub, lc)
    lv: l in nset(V) = by(ns, li)
    xv: x in nset(V) = by(ns, hx)
    cx: nlimit(V, lambda n: x, x, sequentially) = L.banach_nlimit_const(sv, xv)
    xall: all(x in nset(V) for n in nat) = auto(xv)
    zfm: all(Z(n) in nset(V) for n in nat) = auto(zv)
    sl: nlimit(V, lambda n: x - Z(n), x - l, sequentially) = L.banach_nlimit_sub(sv, xall, zfm, xv, lv, cx, nl)
    for n in nat:
        dn: x - Z(n) in nset(V) = L.ns_sub(sv, xv, zv)
    dall: all(x - Z(n) in nset(V) for n in nat) = auto(dn)
    xl: x - l in nset(V) = L.ns_sub(sv, xv, lv)
    tn: tendsto_real(lambda n: nnorm(V, x - Z(n)), nnorm(V, x - l), sequentially) = L.banach_nlimit_norm(sv, dall, xl, sl)
    t2: tendsto_real(lambda n: nnorm(V, x - Z(n)) * nnorm(V, x - Z(n)), nnorm(V, x - l) * nnorm(V, x - l), sequentially) = L.reallim_mul(tn, tn)
    xli: x - l in iset(H) = hilbert_sub_in(h, hx, li)
    lsq = hilbert_norm_sq(h, xli)
    for z in ha:
        if z in C:
            zz: z in C
            for e in real:
                if 0 < e:
                    ep: 0 < e
                    N, hN = choose(hilbert_steps_small(ep))
                    for n in nat:
                        if N <= n:
                            nn: N <= n
                            zi2: Z(n) in iset(H) = zi
                            dd: x - Z(n) in iset(H) = hilbert_sub_in(h, hx, zi2)
                            sq = hilbert_norm_sq(h, dd)
                            s1: real_inverse(real(n) + 1) < e = by(hN(n), nn)
                            a1 = near(n)
                            bound: nnorm(V, x - Z(n)) * nnorm(V, x - Z(n)) <= d + e = by(linarith, sq, s1, a1)
                    ex: any(all(implies(N <= n, nnorm(V, x - Z(n)) * nnorm(V, x - Z(n)) <= d + e) for n in nat) for N in nat) = by(bound, witness=N)
                    ev: eventually(lambda n: nnorm(V, x - Z(n)) * nnorm(V, x - Z(n)) <= d + e, sequentially) = by(L.eventually_sequentially, ex)
                    tl: ~(trivial_limit(sequentially)) = L.trivial_limit_sequentially
                    up: nnorm(V, x - l) * nnorm(V, x - l) <= d + e = L.reallim_ubound(t2, tl, ev)
            up_all: all(implies(0 < e, nnorm(V, x - l) * nnorm(V, x - l) <= d + e) for e in real) = auto(up)
            top: nnorm(V, x - l) * nnorm(V, x - l) <= d = hilbert_le_eps(up_all)
            lz2: d <= inner(H, x - z, x - z) = by(low, zz)
            res: inner(H, x - l, x - l) <= inner(H, x - z, x - z) = by(linarith, top, lsq, lz2)
    res_all: all(implies(z in C, inner(H, x - l, x - l) <= inner(H, x - z, x - z)) for z in ha) = auto(res)
    return by(L.conjI(lc, res_all), witness=l)


@theorem(theory="hilbert_spaces")
def hilbert_le_eps(p: real, d: real):
    h = given(all(implies(0 < e, p <= d + e) for e in real))
    show(p <= d)
    if d < p:
        g: 0 < (p - d) / 2 = linarith
        r: p <= d + (p - d) / 2 = by(h, g)
        no: False = by(linarith, r, g)
    return by(linarith, L.negI(no))


@theorem(theory="hilbert_spaces")
def hilbert_small_slope(k: real, q: real):
    h, q0 = given(all(implies(0 < s, implies(s <= 1, 2 * k <= s * q)) for s in real), 0 <= q)
    show(k <= 0)
    if 0 < k:
        kp: 0 < k
        if q <= k:
            qk: q <= k
            o1: 0 < real(1) = linarith
            o2: real(1) <= 1 = linarith
            r: 2 * k <= 1 * q = by(h(1), o1, o2)
            no: False = by(linarith, r, qk, kp)
        else:
            nq: ~(q <= k)
            qg: k < q = linarith(nq)
            qp: 0 < q = linarith(qg, kp)
            qne: ~(q == 0) = linarith(qp)
            i = real_inverse(q)
            ip: 0 < i = L.real_lt_inv(qp)
            one: i * q == 1 = L.real_mul_linv(qne)
            s = k * i
            sp: 0 < k * i = L.real_lt_mul(kp, ip)
            gap: 0 <= i * (q - k) = L.real_le_mul(L.real_lt_imp_le(ip), hilbert_nq_le(k, q, qg))
            f: i * (q - k) == i * q - k * i = ring
            sle: k * i <= 1 = by(linarith, gap, f, one)
            r: 2 * k <= k * i * q = by(h(k * i), sp, sle)
            e1: k * i * q == k * (i * q) = ring
            e2: k * (i * q) == k * 1 = by(one)
            e3: k * 1 == k = ring
            no: False = by(linarith, r, e1, e2, e3, kp)
        no2: False = auto(no)
    return by(linarith, L.negI(no2))


@theorem(theory="hilbert_spaces")
def hilbert_nq_le(k: real, q: real):
    h = given(k < q)
    show(0 <= q - k)
    return linarith(h)


@theorem(theory="hilbert_spaces")
def hilbert_seg_vec(S: Set[a], x: a, z: a, p: a, s: real):
    h = given(is_vset(S))
    show(x - (scale(s, z) + scale(1 - s, p)) == scale(s, x - z) + scale(1 - s, x - p))
    a1: scale(s, x - z) == scale(s, x) - scale(s, z) = L.vs_scale_sub(h)
    a2: scale(1 - s, x - p) == scale(1 - s, x) - scale(1 - s, p) = L.vs_scale_sub(h)
    a3: scale(s, x) + scale(1 - s, x) - (scale(s, z) + scale(1 - s, p)) == scale(s, x) - scale(s, z) + (scale(1 - s, x) - scale(1 - s, p)) = L.vs_sub_add4(h)
    a4: scale(s + (1 - s), x) == scale(s, x) + scale(1 - s, x) = L.vs_scale_add_left(h)
    one: s + (1 - s) == 1 = ring
    a5: scale(real(1), x) == x = L.vs_one(h)
    sum_: scale(s, x) + scale(1 - s, x) == x = by(a4, one, a5)
    return by(a1, a2, a3, sum_)


@theorem(theory="hilbert_spaces")
def hilbert_nearest_ineq(H: "('a set, 'a ⇒ 'a ⇒ real) prod", C: Set[a], x: a, p: a, z: a):
    h, sub, cv, hx, hp, hz, near = given(is_semi_ispace(H), all(implies(w in C, w in iset(H)) for w in ha), vec_convex(C),
                                         x in iset(H), p in C, z in C, all(implies(w in C, inner(H, x - p, x - p) <= inner(H, x - w, x - w)) for w in ha))
    show(inner(H, x - p, z - p) <= 0)
    vs: is_vset(iset(H)) = hilbert_vset(h)
    pi: p in iset(H) = by(sub, hp)
    zi: z in iset(H) = by(sub, hz)
    ui: x - p in iset(H) = hilbert_sub_in(h, hx, pi)
    vi: x - z in iset(H) = hilbert_sub_in(h, hx, zi)
    conv = L.vec_convex_def(cv)
    uu = inner(H, x - p, x - p)
    uv = inner(H, x - p, x - z)
    vv = inner(H, x - z, x - z)
    q = uu - 2 * uv + vv
    k = uu - uv
    ds = hilbert_diff_square(h, ui, vi)
    dv: x - z - (x - p) == p - z = hilbert_diff_diff(vs)
    qi: x - p - (x - z) in iset(H) = hilbert_sub_in(h, ui, vi)
    q0: 0 <= inner(H, x - p - (x - z), x - p - (x - z)) = inner_self_nonneg(h, qi)
    q1: 0 <= q = by(linarith, q0, ds)
    for s in real:
        if 0 < s:
            sp: 0 < s
            if s <= 1:
                s1: s <= 1
                s0: 0 <= s = linarith(sp)
                cc: scale(s, z) + scale(1 - s, p) in C = by(conv(z, p, s), hz, hp, s0, s1)
                le: uu <= inner(H, x - (scale(s, z) + scale(1 - s, p)), x - (scale(s, z) + scale(1 - s, p))) = by(near, cc)
                mv: x - (scale(s, z) + scale(1 - s, p)) == scale(s, x - z) + scale(1 - s, x - p) = hilbert_seg_vec(vs)
                le2: uu <= inner(H, scale(s, x - z) + scale(1 - s, x - p), scale(s, x - z) + scale(1 - s, x - p)) = by(mv, le)
                sq = inner_square(h, vi, ui, c0=s, d0=1 - s)
                cm: inner(H, x - z, x - p) == uv = inner_comm(h, vi, ui)
                sq2: inner(H, scale(s, x - z) + scale(1 - s, x - p), scale(s, x - z) + scale(1 - s, x - p)) == s * s * vv + 2 * s * (1 - s) * uv + (1 - s) * (1 - s) * uu = by(cm, sq)
                f: s * s * vv + 2 * s * (1 - s) * uv + (1 - s) * (1 - s) * uu - uu == s * (s * q - 2 * k) = ring
                pos: 0 <= s * (s * q - 2 * k) = by(linarith, le2, sq2, f)
                fin: 2 * k <= s * q = hilbert_factor(sp, pos)
    all_: all(implies(0 < s, implies(s <= 1, 2 * k <= s * q)) for s in real) = auto(fin)
    k0: k <= 0 = hilbert_small_slope(all_, q1)
    wi: z - p in iset(H) = hilbert_sub_in(h, zi, pi)
    zp: x - p - (x - z) == z - p = hilbert_diff_diff(vs)
    r1: inner(H, x - p, x - p - (x - z)) == uu - uv = inner_sub_right(h, ui, vi, ui)
    r2: inner(H, x - p, z - p) == uu - uv = by(zp, r1)
    return by(linarith, r2, k0)


@theorem(theory="hilbert_spaces")
def hilbert_factor(s: real, k: real, q: real):
    sp, pos = given(0 < s, 0 <= s * (s * q - 2 * k))
    show(2 * k <= s * q)
    if s * q < 2 * k:
        lt: s * q < 2 * k
        g: 0 < 2 * k - s * q = linarith(lt)
        m: 0 < s * (2 * k - s * q) = L.real_lt_mul(sp, g)
        f: s * (2 * k - s * q) == -(s * (s * q - 2 * k)) = ring
        no: False = by(linarith, m, f, pos)
    return by(linarith, L.negI(no))


@theorem(theory="hilbert_spaces")
def hilbert_ineq_nearest(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, p: a, z: a):
    h, hx, hp, hz, obt = given(is_semi_ispace(H), x in iset(H), p in iset(H), z in iset(H), inner(H, x - p, z - p) <= 0)
    show(inner(H, x - p, x - p) <= inner(H, x - z, x - z))
    vs: is_vset(iset(H)) = hilbert_vset(h)
    ui: x - p in iset(H) = hilbert_sub_in(h, hx, hp)
    wi: z - p in iset(H) = hilbert_sub_in(h, hz, hp)
    ds = hilbert_diff_square(h, ui, wi)
    e: x - p - (z - p) == x - z = hilbert_sub_cancel(vs)
    ds2: inner(H, x - z, x - z) == inner(H, x - p, x - p) - 2 * inner(H, x - p, z - p) + inner(H, z - p, z - p) = by(e, ds)
    n: 0 <= inner(H, z - p, z - p) = inner_self_nonneg(h, wi)
    return by(linarith, ds2, n, obt)


@theorem(theory="hilbert_spaces")
def hilbert_sub_cancel(S: Set[a], x: a, p: a, z: a):
    h = given(is_vset(S))
    show(x - p - (z - p) == x - z)
    b: x - p - (z - p) == x - z + (p - p) = L.banach_vs_sub_sub(h)
    y: p - p == scale(0, x - z) = L.vs_sub_self(h)
    za: x - z + scale(0, x - z) == x - z = L.vs_add_zero(h)
    return by(b, y, za)


@theorem(theory="hilbert_spaces")
def hilbert_projection(H: "('a set, 'a ⇒ 'a ⇒ real) prod", C: Set[a], x: a):
    """A nonempty complete convex set has a point nearest to x, and it is characterised by the
    obtuse angle with every point of the set."""
    h, sub, cv, hc, ne, hx = given(is_semi_ispace(H), all(implies(z in C, z in iset(H)) for z in ha), vec_convex(C),
                                   ncomplete_in(inner_nspace(H), C), any(z in C for z in ha), x in iset(H))
    show(any((p in C) and (all(implies(z in C, nnorm(inner_nspace(H), x - p) <= nnorm(inner_nspace(H), x - z)) for z in ha)
         and all(implies(z in C, inner(H, x - p, z - p) <= 0) for z in ha)) for p in ha))
    p, hp = choose(hilbert_nearest_exists(h, sub, cv, hc, ne, hx))
    pc: p in C = L.conjD1(hp)
    near: all(implies(z in C, inner(H, x - p, x - p) <= inner(H, x - z, x - z)) for z in ha) = L.conjD2(hp)
    pi: p in iset(H) = by(sub, pc)
    xp: x - p in iset(H) = hilbert_sub_in(h, hx, pi)
    for z in ha:
        if z in C:
            zc: z in C
            zi: z in iset(H) = by(sub, zc)
            xz: x - z in iset(H) = hilbert_sub_in(h, hx, zi)
            le: inner(H, x - p, x - p) <= inner(H, x - z, x - z) = by(near, zc)
            u = nnorm(inner_nspace(H), x - p)
            v = nnorm(inner_nspace(H), x - z)
            su = hilbert_norm_sq(h, xp)
            sv = hilbert_norm_sq(h, xz)
            sq: u * u <= v * v = by(linarith, su, sv, le)
            v0: 0 <= v = hilbert_norm_nonneg(h, xz)
            a1: abs(u) <= v = hilbert_abs_root(v0, sq)
            a2: u <= abs(u) = by(blast, hilbert_le_abs(u))
            n1: u <= v = by(linarith, a1, a2)
            n2: inner(H, x - p, z - p) <= 0 = hilbert_nearest_ineq(h, sub, cv, hx, pc, zc, near)
    r1: all(implies(z in C, nnorm(inner_nspace(H), x - p) <= nnorm(inner_nspace(H), x - z)) for z in ha) = auto(n1)
    r2: all(implies(z in C, inner(H, x - p, z - p) <= 0) for z in ha) = auto(n2)
    return by(L.conjI(pc, L.conjI(r1, r2)), witness=p)


@theorem(theory="hilbert_spaces")
def hilbert_projection_unique(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, p: a, q: a):
    """Two points with the obtuse angle condition differ by a vector of norm 0."""
    h, hx, hp, hq, a1, a2 = given(is_semi_ispace(H), x in iset(H), p in iset(H), q in iset(H),
                                  inner(H, x - p, q - p) <= 0, inner(H, x - q, p - q) <= 0)
    show(inner(H, p - q, p - q) == 0)
    vs: is_vset(iset(H)) = hilbert_vset(h)
    up: x - p in iset(H) = hilbert_sub_in(h, hx, hp)
    uq: x - q in iset(H) = hilbert_sub_in(h, hx, hq)
    pq: p - q in iset(H) = hilbert_sub_in(h, hp, hq)
    qp: q - p in iset(H) = hilbert_sub_in(h, hq, hp)
    d1: x - q - (x - p) == p - q = hilbert_diff_diff(vs)
    e1: inner(H, x - q - (x - p), p - q) == inner(H, x - q, p - q) - inner(H, x - p, p - q) = inner_sub_left(h, uq, up, pq)
    e2: inner(H, p - q, p - q) == inner(H, x - q, p - q) - inner(H, x - p, p - q) = by(d1, e1)
    d2: scale(-1, p - q) == q - p = hilbert_neg_diff(vs)
    e3: inner(H, x - p, scale(-1, p - q)) == -1 * inner(H, x - p, p - q) = inner_scale_right(h, up, pq)
    e4: inner(H, x - p, q - p) == -1 * inner(H, x - p, p - q) = by(d2, e3)
    n: 0 <= inner(H, p - q, p - q) = inner_self_nonneg(h, pq)
    return by(linarith, e2, e4, a1, a2, n)


@theorem(theory="hilbert_spaces")
def hilbert_neg_diff(S: Set[a], p: a, q: a):
    h = given(is_vset(S))
    show(scale(-1, p - q) == q - p)
    a1: scale(-1, p - q) == scale(-1, p) - scale(-1, q) = L.vs_scale_sub(h)
    a2: scale(-1, p) - scale(-1, q) == scale(-1, p) + scale(-1, scale(-1, q)) = L.vs_minus(h)
    a3: scale(-1, scale(-1, q)) == scale((-1) * (-1), q) = L.vs_scale_scale(h)
    m: real(-1) * (-1) == 1 = ring
    a4: scale(real(1), q) == q = L.vs_one(h)
    a5: scale(-1, p) + q == q + scale(-1, p) = L.vs_comm(h)
    a6: q - p == q + scale(-1, p) = L.vs_minus(h)
    b: scale(-1, scale(-1, q)) == q = by(a3, m, a4)
    return by(a1, a2, b, a5, a6)


# --- projection onto a subspace -------------------------------------------------------------------


@theorem(theory="hilbert_spaces")
def hilbert_proj_orthogonal(H: "('a set, 'a ⇒ 'a ⇒ real) prod", C: Set[a], x: a, p: a, y: a):
    """For a subspace the obtuse angle condition is orthogonality."""
    h, sub, add, sc, hx, hp, hy, obt = given(is_semi_ispace(H), all(implies(z in C, z in iset(H)) for z in ha),
                                             all(implies(z in C, implies(w in C, z + w in C)) for z in ha for w in ha),
                                             all(implies(z in C, scale(c0, z) in C) for c0 in real for z in ha),
                                             x in iset(H), p in C, y in C, all(implies(z in C, inner(H, x - p, z - p) <= 0) for z in ha))
    show(inner(H, x - p, y) == 0)
    vs: is_vset(iset(H)) = hilbert_vset(h)
    pi: p in iset(H) = by(sub, hp)
    yi: y in iset(H) = by(sub, hy)
    xp: x - p in iset(H) = hilbert_sub_in(h, hx, pi)
    z1: p + y in C = by(add, hp, hy)
    my: scale(-1, y) in C = by(sc, hy)
    myi: scale(-1, y) in iset(H) = hilbert_scale_in(h, yi)
    z2: p + scale(-1, y) in C = by(add, hp, my)
    a1: inner(H, x - p, p + y - p) <= 0 = by(obt, z1)
    a2: inner(H, x - p, p + scale(-1, y) - p) <= 0 = by(obt, z2)
    c1: p + y - p == y = L.vs_cancel(vs)
    c2: p + scale(-1, y) - p == scale(-1, y) = L.vs_cancel(vs)
    b1: inner(H, x - p, y) <= 0 = by(c1, a1)
    b2: inner(H, x - p, scale(-1, y)) <= 0 = by(c2, a2)
    e: inner(H, x - p, scale(-1, y)) == -1 * inner(H, x - p, y) = inner_scale_right(h, xp, yi)
    return by(linarith, b1, b2, e)


@theorem(theory="hilbert_spaces")
def hilbert_proj_add(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a, p: a, q: a, z: a):
    """Orthogonality to a vector z passes to sums."""
    h, hx, hy, hp, hq, hz, a1, a2 = given(is_semi_ispace(H), x in iset(H), y in iset(H), p in iset(H), q in iset(H), z in iset(H),
                                          inner(H, x - p, z) == 0, inner(H, y - q, z) == 0)
    show(inner(H, x + y - (p + q), z) == 0)
    vs: is_vset(iset(H)) = hilbert_vset(h)
    xp: x - p in iset(H) = hilbert_sub_in(h, hx, hp)
    yq: y - q in iset(H) = hilbert_sub_in(h, hy, hq)
    e: x + y - (p + q) == x - p + (y - q) = L.vs_sub_add4(vs)
    f: inner(H, x - p + (y - q), z) == inner(H, x - p, z) + inner(H, y - q, z) = inner_add_left(h, xp, yq, hz)
    g: inner(H, x + y - (p + q), z) == inner(H, x - p, z) + inner(H, y - q, z) = by(e, f)
    return by(linarith, g, a1, a2)


@theorem(theory="hilbert_spaces")
def hilbert_proj_scale(H: "('a set, 'a ⇒ 'a ⇒ real) prod", c0: real, x: a, p: a, z: a):
    h, hx, hp, hz, a1 = given(is_semi_ispace(H), x in iset(H), p in iset(H), z in iset(H), inner(H, x - p, z) == 0)
    show(inner(H, scale(c0, x) - scale(c0, p), z) == 0)
    vs: is_vset(iset(H)) = hilbert_vset(h)
    xp: x - p in iset(H) = hilbert_sub_in(h, hx, hp)
    e: scale(c0, x - p) == scale(c0, x) - scale(c0, p) = L.vs_scale_sub(vs)
    f: inner(H, scale(c0, x - p), z) == c0 * inner(H, x - p, z) = inner_scale_left(h, xp, hz)
    g: c0 * inner(H, x - p, z) == c0 * 0 = by(a1)
    k: c0 * 0 == 0 = ring
    m: inner(H, scale(c0, x - p), z) == 0 = by(f, g, k)
    return by(e, m)


@theorem(theory="hilbert_spaces")
def hilbert_proj_norm(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, p: a):
    """The projection is no longer than the vector."""
    h, hx, hp, o = given(is_semi_ispace(H), x in iset(H), p in iset(H), inner(H, x - p, p) == 0)
    show(nnorm(inner_nspace(H), p) <= nnorm(inner_nspace(H), x))
    vs: is_vset(iset(H)) = hilbert_vset(h)
    xp: x - p in iset(H) = hilbert_sub_in(h, hx, hp)
    py = inner_pythagoras(h, xp, hp, o)
    e1: x - p + p == p + (x - p) = L.vs_comm(vs)
    e2: p + (x - p) == x = L.vs_add_sub(vs)
    e: x - p + p == x = by(e1, e2)
    py2: inner(H, x, x) == inner(H, x - p, x - p) + inner(H, p, p) = by(e, py)
    n: 0 <= inner(H, x - p, x - p) = inner_self_nonneg(h, xp)
    u = nnorm(inner_nspace(H), p)
    v = nnorm(inner_nspace(H), x)
    su = hilbert_norm_sq(h, hp)
    sv = hilbert_norm_sq(h, hx)
    sq: u * u <= v * v = by(linarith, su, sv, py2, n)
    v0: 0 <= v = hilbert_norm_nonneg(h, hx)
    a1: abs(u) <= v = hilbert_abs_root(v0, sq)
    a2: u <= abs(u) = by(blast, hilbert_le_abs(u))
    return by(linarith, a1, a2)


# --- the Riesz representation ---------------------------------------------------------------------


@theorem(theory="hilbert_spaces")
def hilbert_kernel_complete(H: "('a set, 'a ⇒ 'a ⇒ real) prod", f: "'a ⇒ real"):
    """The kernel of a bounded linear functional on a Hilbert space is complete."""
    hh, bl = given(is_semi_hilbert(H), bounded_linear(inner_nspace(H), real_line, f))
    show(ncomplete_in(inner_nspace(H), {x for x in ha if x in iset(H) and f(x) == 0}))
    d = L.is_semi_hilbert_def(hh)
    h: is_semi_ispace(H) = L.conjD1(d)
    bn: is_semi_banach(inner_nspace(H)) = L.conjD2(d)
    V = inner_nspace(H)
    sv: is_semi_nspace(V) = is_semi_nspace_inner_nspace(h)
    ns = hilbert_nset(H)
    C = {x for x in ha if x in iset(H) and f(x) == 0}
    for y in ha:
        m: (y in C) == ((y in iset(H)) and (f(y) == 0)) = L.member_collect
        if y in C:
            yc: y in C
            yv: y in nset(V) = by(auto, m, yc, ns)
    sub: all(implies(y in C, y in nset(V)) for y in ha) = auto(yv)
    csub: C <= nset(V) = by(L.subset_def, sub)
    for u in hseqs:
        for l in ha:
            if all(u(n) in C for n in nat):
                uc: all(u(n) in C for n in nat)
                if l in nset(V):
                    lv: l in nset(V)
                    if nlimit(V, u, l, sequentially):
                        nl: nlimit(V, u, l, sequentially)
                        for n in nat:
                            mm: (u(n) in C) == ((u(n) in iset(H)) and (f(u(n)) == 0)) = L.member_collect
                            both: (u(n) in iset(H)) and (f(u(n)) == 0) = by(auto, mm, uc)
                            um: u(n) in nset(V) = by(auto, both, ns)
                            fz: f(u(n)) == 0 = L.conjD2(both)
                        uall: all(u(n) in nset(V) for n in nat) = auto(um)
                        rl: is_semi_nspace(real_line) = L.is_semi_nspace_real_line
                        lim: nlimit(real_line, lambda n: f(u(n)), f(l), sequentially) = L.banach_nlimit_bounded_linear(sv, rl, bl, uall, lv, nl)
                        lim2: tendsto_real(lambda n: f(u(n)), f(l), sequentially) = by(L.nlimit_real_line, lim)
                        for n in nat:
                            z2: f(u(n)) == 0 = fz
                        fe: Fn[nat, real](lambda n: f(u(n))) == Fn[nat, real](lambda n: real(0)) = L.extension(z2)
                        lim3: tendsto_real(lambda n: real(0), f(l), sequentially) = by(fe, lim2)
                        c0: tendsto_real(lambda n: real(0), 0, sequentially) = L.reallim_const
                        tl: ~(trivial_limit(sequentially)) = L.trivial_limit_sequentially
                        fl: f(l) == 0 = L.reallim_unique(tl, lim3, c0)
                        li: l in iset(H) = by(ns, lv)
                        mm2: (l in C) == ((l in iset(H)) and (f(l) == 0)) = L.member_collect
                        res: l in C = by(auto, mm2, li, fl)
    cl: all(implies(all(u(n) in C for n in nat), implies(l in nset(V), implies(nlimit(V, u, l, sequentially), l in C))) for u in hseqs for l in ha) = auto(res)
    closed: nclosed(V, C) = by(L.nclosed_def, L.conjI(csub, cl))
    return ncomplete_of_nclosed(bn, closed)


@theorem(theory="hilbert_spaces")
def hilbert_riesz(H: "('a set, 'a ⇒ 'a ⇒ real) prod", f: "'a ⇒ real"):
    """Each bounded linear functional on a Hilbert space is the inner product with a vector."""
    hh, bl = given(is_semi_hilbert(H), bounded_linear(inner_nspace(H), real_line, f))
    show(any((z in iset(H)) and (all(implies(x in iset(H), f(x) == inner(H, z, x)) for x in ha)) for z in ha))
    d = L.is_semi_hilbert_def(hh)
    h: is_semi_ispace(H) = L.conjD1(d)
    V = inner_nspace(H)
    sv: is_semi_nspace(V) = is_semi_nspace_inner_nspace(h)
    ns = hilbert_nset(H)
    vs: is_vset(iset(H)) = hilbert_vset(h)
    for x in ha:
        for y in ha:
            if x in iset(H):
                xi: x in iset(H)
                if y in iset(H):
                    yi: y in iset(H)
                    xv: x in nset(V) = by(ns, xi)
                    yv: y in nset(V) = by(ns, yi)
                    fa: f(x + y) == f(x) + f(y) = L.bl_map_add(bl, xv, yv)
    fadd: all(implies(x in iset(H), implies(y in iset(H), f(x + y) == f(x) + f(y))) for x in ha for y in ha) = auto(fa)
    for x in ha:
        for c0 in real:
            if x in iset(H):
                xi: x in iset(H)
                xv: x in nset(V) = by(ns, xi)
                fs: f(scale(c0, x)) == scale(c0, f(x)) = L.bl_map_scale(bl, xv)
                sr: scale(c0, f(x)) == c0 * f(x) = L.real_scale_def
                fs2: f(scale(c0, x)) == c0 * f(x) = by(sr, fs)
    fsc: all(implies(x in iset(H), f(scale(c0, x)) == c0 * f(x)) for x in ha for c0 in real) = auto(fs2)
    ne0: any(x in iset(H) for x in ha) = L.vs_nonempty(vs)
    if all(implies(x in iset(H), f(x) == 0) for x in ha):
        zall: all(implies(x in iset(H), f(x) == 0) for x in ha)
        x0, hx0 = choose(ne0)
        z0i: scale(0, x0) in iset(H) = hilbert_scale_in(h, hx0)
        for x in ha:
            if x in iset(H):
                xi: x in iset(H)
                e1: inner(H, scale(0, x0), x) == 0 = inner_zero_left(h, hx0, xi)
                e2: f(x) == 0 = by(zall, xi)
                e: f(x) == inner(H, scale(0, x0), x) = by(e1, e2)
        r: all(implies(x in iset(H), f(x) == inner(H, scale(0, x0), x)) for x in ha) = auto(e)
        res: any((z in iset(H)) and (all(implies(x in iset(H), f(x) == inner(H, z, x)) for x in ha)) for z in ha) = by(L.conjI(z0i, r), witness=scale(0, x0))
    else:
        nz: ~all(implies(x in iset(H), f(x) == 0) for x in ha)
        ex: any(~implies(x in iset(H), f(x) == 0) for x in ha) = by(L.not_all, nz)
        x1, hx1 = choose(ex)
        x1i: x1 in iset(H) = by(blast, hx1)
        fx1: ~(f(x1) == 0) = by(blast, hx1)
        C = {x for x in ha if x in iset(H) and f(x) == 0}
        for y in ha:
            m: (y in C) == ((y in iset(H)) and (f(y) == 0)) = L.member_collect
            if y in C:
                yc: y in C
                yi: y in iset(H) = by(auto, m, yc)
        sub: all(implies(y in C, y in iset(H)) for y in ha) = auto(yi)
        for a1 in ha:
            for b1 in ha:
                for s in real:
                    ma: (a1 in C) == ((a1 in iset(H)) and (f(a1) == 0)) = L.member_collect
                    mb: (b1 in C) == ((b1 in iset(H)) and (f(b1) == 0)) = L.member_collect
                    if a1 in C:
                        ac: a1 in C
                        if b1 in C:
                            bc: b1 in C
                            ap: (a1 in iset(H)) and (f(a1) == 0) = by(auto, ma, ac)
                            bp: (b1 in iset(H)) and (f(b1) == 0) = by(auto, mb, bc)
                            ai: a1 in iset(H) = L.conjD1(ap)
                            bi: b1 in iset(H) = L.conjD1(bp)
                            sa: scale(s, a1) in iset(H) = hilbert_scale_in(h, ai)
                            sb: scale(1 - s, b1) in iset(H) = hilbert_scale_in(h, bi)
                            ci: scale(s, a1) + scale(1 - s, b1) in iset(H) = hilbert_add_in(h, sa, sb)
                            f1: f(scale(s, a1) + scale(1 - s, b1)) == f(scale(s, a1)) + f(scale(1 - s, b1)) = by(fadd, sa, sb)
                            f2: f(scale(s, a1)) == s * f(a1) = by(fsc, ai)
                            f3: f(scale(1 - s, b1)) == (1 - s) * f(b1) = by(fsc, bi)
                            f4: f(a1) == 0 = L.conjD2(ap)
                            f5: f(b1) == 0 = L.conjD2(bp)
                            f6: s * f(a1) == s * 0 = by(f4)
                            f7: (1 - s) * f(b1) == (1 - s) * 0 = by(f5)
                            z1: s * 0 == 0 = ring
                            z2: (1 - s) * 0 == 0 = ring
                            fz: f(scale(s, a1) + scale(1 - s, b1)) == 0 = by(linarith, f1, f2, f3, f6, f7, z1, z2)
                            mc: (scale(s, a1) + scale(1 - s, b1) in C) == ((scale(s, a1) + scale(1 - s, b1) in iset(H)) and (f(scale(s, a1) + scale(1 - s, b1)) == 0)) = L.member_collect
                            cc: scale(s, a1) + scale(1 - s, b1) in C = by(auto, mc, ci, fz)
        cvx: all(implies(a1 in C, implies(b1 in C, implies(0 <= s, implies(s <= 1, scale(s, a1) + scale(1 - s, b1) in C)))) for a1 in ha for b1 in ha for s in real) = auto(cc)
        cv: vec_convex(C) = by(L.vec_convex_def, cvx)
        x0i: scale(0, x1) in iset(H) = hilbert_scale_in(h, x1i)
        f0: f(scale(0, x1)) == 0 * f(x1) = by(fsc, x1i)
        z0: 0 * f(x1) == 0 = ring
        f00: f(scale(0, x1)) == 0 = by(f0, z0)
        m0: (scale(0, x1) in C) == ((scale(0, x1) in iset(H)) and (f(scale(0, x1)) == 0)) = L.member_collect
        in0: scale(0, x1) in C = by(auto, m0, x0i, f00)
        cne: any(z in C for z in ha) = by(in0, witness=scale(0, x1))
        comp: ncomplete_in(V, C) = hilbert_kernel_complete(hh, bl)
        p, hp = choose(hilbert_projection(h, sub, cv, comp, cne, x1i))
        pc: p in C = L.conjD1(hp)
        obt: all(implies(z in C, inner(H, x1 - p, z - p) <= 0) for z in ha) = L.conjD2(L.conjD2(hp))
        mp: (p in C) == ((p in iset(H)) and (f(p) == 0)) = L.member_collect
        pp: (p in iset(H)) and (f(p) == 0) = by(auto, mp, pc)
        pi: p in iset(H) = L.conjD1(pp)
        fp: f(p) == 0 = L.conjD2(pp)
        w = x1 - p
        wi: x1 - p in iset(H) = hilbert_sub_in(h, x1i, pi)
        mpi: scale(-1, p) in iset(H) = hilbert_scale_in(h, pi)
        e0: x1 - p == x1 + scale(-1, p) = L.vs_minus(vs)
        f1: f(x1 + scale(-1, p)) == f(x1) + f(scale(-1, p)) = by(fadd, x1i, mpi)
        f2: f(scale(-1, p)) == -1 * f(p) = by(fsc, pi)
        f3: f(x1 - p) == f(x1 + scale(-1, p)) = by(e0)
        fw: f(x1 - p) == f(x1) = by(linarith, f1, f2, f3, fp)
        fwn: ~(f(x1 - p) == 0) = by(fw, fx1)
        for z in ha:
            for c0 in real:
                mz: (z in C) == ((z in iset(H)) and (f(z) == 0)) = L.member_collect
                mw: (scale(c0, z) in C) == ((scale(c0, z) in iset(H)) and (f(scale(c0, z)) == 0)) = L.member_collect
                if z in C:
                    zc: z in C
                    zp: (z in iset(H)) and (f(z) == 0) = by(auto, mz, zc)
                    zi: z in iset(H) = L.conjD1(zp)
                    zf: f(z) == 0 = L.conjD2(zp)
                    ci: scale(c0, z) in iset(H) = hilbert_scale_in(h, zi)
                    g1: f(scale(c0, z)) == c0 * f(z) = by(fsc, zi)
                    g2: c0 * f(z) == c0 * 0 = by(zf)
                    g3: c0 * 0 == 0 = ring
                    gz: f(scale(c0, z)) == 0 = by(g1, g2, g3)
                    scm: scale(c0, z) in C = by(auto, mw, ci, gz)
        scl: all(implies(z in C, scale(c0, z) in C) for c0 in real for z in ha) = auto(scm)
        for z in ha:
            for z2 in ha:
                mz: (z in C) == ((z in iset(H)) and (f(z) == 0)) = L.member_collect
                mz2: (z2 in C) == ((z2 in iset(H)) and (f(z2) == 0)) = L.member_collect
                ms: (z + z2 in C) == ((z + z2 in iset(H)) and (f(z + z2) == 0)) = L.member_collect
                if z in C:
                    zc: z in C
                    if z2 in C:
                        zc2: z2 in C
                        zp: (z in iset(H)) and (f(z) == 0) = by(auto, mz, zc)
                        zp2: (z2 in iset(H)) and (f(z2) == 0) = by(auto, mz2, zc2)
                        zi: z in iset(H) = L.conjD1(zp)
                        zi2: z2 in iset(H) = L.conjD1(zp2)
                        si: z + z2 in iset(H) = hilbert_add_in(h, zi, zi2)
                        k1: f(z + z2) == f(z) + f(z2) = by(fadd, zi, zi2)
                        k2: f(z) == 0 = L.conjD2(zp)
                        k3: f(z2) == 0 = L.conjD2(zp2)
                        kz: f(z + z2) == 0 = by(linarith, k1, k2, k3)
                        adm: z + z2 in C = by(auto, ms, si, kz)
        addc: all(implies(z in C, implies(z2 in C, z + z2 in C)) for z in ha for z2 in ha) = auto(adm)
        for y in ha:
            if y in C:
                yc: y in C
                o: inner(H, x1 - p, y) == 0 = hilbert_proj_orthogonal(h, sub, addc, scl, x1i, pc, yc, obt)
        orth: all(implies(y in C, inner(H, x1 - p, y) == 0) for y in ha) = auto(o)
        ww = inner(H, x1 - p, x1 - p)
        w0: 0 <= inner(H, x1 - p, x1 - p) = inner_self_nonneg(h, wi)
        if inner(H, x1 - p, x1 - p) == 0:
            wz: inner(H, x1 - p, x1 - p) == 0
            B, hB = choose(L.bl_bound(bl))
            B0: 0 <= B = L.conjD1(hB)
            bb: all(implies(x in nset(V), nnorm(real_line, f(x)) <= B * nnorm(V, x)) for x in ha) = L.conjD2(hB)
            wv: x1 - p in nset(V) = by(ns, wi)
            b1: nnorm(real_line, f(x1 - p)) <= B * nnorm(V, x1 - p) = by(bb, wv)
            b2: nnorm(real_line, f(x1 - p)) == abs(f(x1 - p)) = L.rl_norm
            n1: 0 <= nnorm(V, x1 - p) = hilbert_norm_nonneg(h, wi)
            n2: nnorm(V, x1 - p) * nnorm(V, x1 - p) == inner(H, x1 - p, x1 - p) = hilbert_norm_sq(h, wi)
            n3: nnorm(V, x1 - p) * nnorm(V, x1 - p) == 0 = by(n2, wz)
            n4: (nnorm(V, x1 - p) == 0) or (nnorm(V, x1 - p) == 0) = by(L.real_entire, n3)
            n5: nnorm(V, x1 - p) == 0 = by(blast, n4)
            b3: B * nnorm(V, x1 - p) == B * 0 = by(n5)
            b4: B * 0 == 0 = ring
            le: abs(f(x1 - p)) <= 0 = by(linarith, b1, b2, b3, b4)
            pos: 0 < abs(f(x1 - p)) = L.real_abs_nz(fwn)
            no: False = by(linarith, le, pos)
        wwne: ~(inner(H, x1 - p, x1 - p) == 0) = L.negI(no)
        wwp: 0 < inner(H, x1 - p, x1 - p) = linarith(w0, wwne)
        i = real_inverse(inner(H, x1 - p, x1 - p))
        one: i * inner(H, x1 - p, x1 - p) == 1 = L.real_mul_linv(wwne)
        k = f(x1 - p) * i
        zi: scale(f(x1 - p) * i, x1 - p) in iset(H) = hilbert_scale_in(h, wi)
        for x in ha:
            if x in iset(H):
                xi: x in iset(H)
                a1: scale(f(x1 - p), x) in iset(H) = hilbert_scale_in(h, xi)
                a2: scale(f(x), x1 - p) in iset(H) = hilbert_scale_in(h, wi)
                y = scale(f(x1 - p), x) - scale(f(x), x1 - p)
                yi: scale(f(x1 - p), x) - scale(f(x), x1 - p) in iset(H) = hilbert_sub_in(h, a1, a2)
                neg: scale(-1, scale(f(x), x1 - p)) in iset(H) = hilbert_scale_in(h, a2)
                y1: scale(f(x1 - p), x) - scale(f(x), x1 - p) == scale(f(x1 - p), x) + scale(-1, scale(f(x), x1 - p)) = L.vs_minus(vs)
                g1: f(scale(f(x1 - p), x) + scale(-1, scale(f(x), x1 - p))) == f(scale(f(x1 - p), x)) + f(scale(-1, scale(f(x), x1 - p))) = by(fadd, a1, neg)
                g2: f(scale(-1, scale(f(x), x1 - p))) == -1 * f(scale(f(x), x1 - p)) = by(fsc, a2)
                g3: f(scale(f(x1 - p), x)) == f(x1 - p) * f(x) = by(fsc, xi)
                g4: f(scale(f(x), x1 - p)) == f(x) * f(x1 - p) = by(fsc, wi)
                g5: f(scale(f(x1 - p), x) - scale(f(x), x1 - p)) == f(scale(f(x1 - p), x) + scale(-1, scale(f(x), x1 - p))) = by(y1)
                g6: f(x) * f(x1 - p) == f(x1 - p) * f(x) = ring
                gz: f(scale(f(x1 - p), x) - scale(f(x), x1 - p)) == 0 = by(linarith, g1, g2, g3, g4, g5, g6)
                my: (y in C) == ((y in iset(H)) and (f(y) == 0)) = L.member_collect
                yc: y in C = by(auto, my, yi, gz)
                o: inner(H, x1 - p, scale(f(x1 - p), x) - scale(f(x), x1 - p)) == 0 = by(orth, yc)
                s1: inner(H, x1 - p, scale(f(x1 - p), x) - scale(f(x), x1 - p)) == inner(H, x1 - p, scale(f(x1 - p), x)) - inner(H, x1 - p, scale(f(x), x1 - p)) = inner_sub_right(h, a1, a2, wi)
                s2: inner(H, x1 - p, scale(f(x1 - p), x)) == f(x1 - p) * inner(H, x1 - p, x) = inner_scale_right(h, wi, xi)
                s3: inner(H, x1 - p, scale(f(x), x1 - p)) == f(x) * inner(H, x1 - p, x1 - p) = inner_scale_right(h, wi, wi)
                rel: f(x1 - p) * inner(H, x1 - p, x) == f(x) * inner(H, x1 - p, x1 - p) = by(linarith, o, s1, s2, s3)
                t1: inner(H, scale(f(x1 - p) * i, x1 - p), x) == (f(x1 - p) * i) * inner(H, x1 - p, x) = inner_scale_left(h, wi, xi)
                t2: (f(x1 - p) * i) * inner(H, x1 - p, x) == i * (f(x1 - p) * inner(H, x1 - p, x)) = ring
                t3: i * (f(x1 - p) * inner(H, x1 - p, x)) == i * (f(x) * inner(H, x1 - p, x1 - p)) = by(rel)
                t4: i * (f(x) * inner(H, x1 - p, x1 - p)) == f(x) * (i * inner(H, x1 - p, x1 - p)) = ring
                t5: f(x) * (i * inner(H, x1 - p, x1 - p)) == f(x) * 1 = by(one)
                t6: f(x) * 1 == f(x) = ring
                e: f(x) == inner(H, scale(f(x1 - p) * i, x1 - p), x) = by(linarith, t1, t2, t3, t4, t5, t6)
        r: all(implies(x in iset(H), f(x) == inner(H, scale(f(x1 - p) * i, x1 - p), x)) for x in ha) = auto(e)
        res: any((z in iset(H)) and (all(implies(x in iset(H), f(x) == inner(H, z, x)) for x in ha)) for z in ha) = by(L.conjI(zi, r), witness=scale(f(x1 - p) * i, x1 - p))
    return res


@theorem(theory="hilbert_spaces")
def hilbert_riesz_unique(H: "('a set, 'a ⇒ 'a ⇒ real) prod", z: a, w: a):
    """Two vectors with the same inner products differ by a vector of norm 0."""
    h, hz, hw, same = given(is_semi_ispace(H), z in iset(H), w in iset(H), all(implies(x in iset(H), inner(H, z, x) == inner(H, w, x)) for x in ha))
    show(inner(H, z - w, z - w) == 0)
    d: z - w in iset(H) = hilbert_sub_in(h, hz, hw)
    e1: inner(H, z - w, z - w) == inner(H, z, z - w) - inner(H, w, z - w) = inner_sub_left(h, hz, hw, d)
    e2: inner(H, z, z - w) == inner(H, w, z - w) = by(same, d)
    return by(linarith, e1, e2)


# --- weak limits ----------------------------------------------------------------------------------


@theorem(theory="hilbert_spaces")
def weak_limit_parts(H: "('a set, 'a ⇒ 'a ⇒ real) prod", u: "'t ⇒ 'a", l: a, net: "'t net"):
    """What a weak limit gives: the vectors and the convergence of the inner products."""
    w = given(weak_limit(H, u, l, net))
    show((l in iset(H)) and (eventually(lambda s: u(s) in iset(H), net)
         and all(implies(y in iset(H), tendsto_real(lambda s: inner(H, u(s), y), inner(H, l, y), net)) for y in ha)))
    return by(L.weak_limit_def, w)


@theorem(theory="hilbert_spaces")
def weak_limit_intro(H: "('a set, 'a ⇒ 'a ⇒ real) prod", u: "'t ⇒ 'a", l: a, net: "'t net"):
    """Convergence of all inner products gives a weak limit."""
    a1, a2, a3 = given(l in iset(H), all(u(s) in iset(H) for s in htimes),
                       all(implies(y in iset(H), tendsto_real(lambda s: inner(H, u(s), y), inner(H, l, y), net)) for y in ha))
    show(weak_limit(H, u, l, net))
    ev: eventually(lambda s: u(s) in iset(H), net) = L.always_eventually(a2)
    return by(L.weak_limit_def, L.conjI(a1, L.conjI(ev, a3)))


@theorem(theory="hilbert_spaces")
def weak_limit_unique(H: "('a set, 'a ⇒ 'a ⇒ real) prod", u: "'t ⇒ 'a", l: a, k: a, net: "'t net"):
    """Weak limits are unique up to norm 0."""
    h, tl, w1, w2 = given(is_semi_ispace(H), ~(trivial_limit(net)), weak_limit(H, u, l, net), weak_limit(H, u, k, net))
    show(inner(H, l - k, l - k) == 0)
    p1 = weak_limit_parts(w1)
    p2 = weak_limit_parts(w2)
    li: l in iset(H) = L.conjD1(p1)
    ki: k in iset(H) = L.conjD1(p2)
    t1: all(implies(y in iset(H), tendsto_real(lambda s: inner(H, u(s), y), inner(H, l, y), net)) for y in ha) = L.conjD2(L.conjD2(p1))
    t2: all(implies(y in iset(H), tendsto_real(lambda s: inner(H, u(s), y), inner(H, k, y), net)) for y in ha) = L.conjD2(L.conjD2(p2))
    d: l - k in iset(H) = hilbert_sub_in(h, li, ki)
    a1: tendsto_real(lambda s: inner(H, u(s), l - k), inner(H, l, l - k), net) = by(t1, d)
    a2: tendsto_real(lambda s: inner(H, u(s), l - k), inner(H, k, l - k), net) = by(t2, d)
    eq: inner(H, l, l - k) == inner(H, k, l - k) = L.reallim_unique(tl, a1, a2)
    e: inner(H, l - k, l - k) == inner(H, l, l - k) - inner(H, k, l - k) = inner_sub_left(h, li, ki, d)
    return by(linarith, e, eq)


@theorem(theory="hilbert_spaces")
def weak_limit_strong(H: "('a set, 'a ⇒ 'a ⇒ real) prod", u: "'t ⇒ 'a", l: a, net: "'t net"):
    """Strong convergence implies weak convergence."""
    h, um, lm, lf = given(is_semi_ispace(H), all(u(s) in iset(H) for s in htimes), l in iset(H), nlimit(inner_nspace(H), u, l, net))
    show(weak_limit(H, u, l, net))
    V = inner_nspace(H)
    sv: is_semi_nspace(V) = is_semi_nspace_inner_nspace(h)
    ns = hilbert_nset(H)
    for y in ha:
        if y in iset(H):
            yi: y in iset(H)
            yv: y in nset(V) = by(ns, yi)
            cy: nlimit(V, lambda s: y, y, net) = L.banach_nlimit_const(sv, yv)
            for s in htimes:
                ym: y in iset(H) = auto(yi)
            yall: all(y in iset(H) for s in htimes) = auto(ym)
            t: tendsto_real(lambda s: inner(H, u(s), y), inner(H, l, y), net) = inner_nlimit(h, um, yall, lm, yi, lf, cy)
    tall: all(implies(y in iset(H), tendsto_real(lambda s: inner(H, u(s), y), inner(H, l, y), net)) for y in ha) = auto(t)
    return weak_limit_intro(lm, um, tall)


@theorem(theory="hilbert_spaces")
def hilbert_sqrt_null(q: "'t ⇒ real", net: "'t net"):
    """A nonnegative quantity whose square tends to 0 tends to 0."""
    nn, sq = given(all(0 <= q(s) for s in htimes), tendsto_real(lambda s: q(s) * q(s), 0, net))
    show(tendsto_real(q, 0, net))
    d: all(implies(0 < e, eventually(lambda s: abs(q(s) * q(s) - 0) < e, net)) for e in real) = by(L.tendsto_real_def, sq)
    for e in real:
        if 0 < e:
            ep: 0 < e
            ee: 0 < e * e = L.real_lt_mul(ep, ep)
            ev: eventually(lambda s: abs(q(s) * q(s) - 0) < e * e, net) = by(d, ee)
            for s in htimes:
                if abs(q(s) * q(s) - 0) < e * e:
                    w: abs(q(s) * q(s) - 0) < e * e
                    n0: 0 <= q(s) = nn
                    z: q(s) * q(s) - 0 == q(s) * q(s) = ring
                    w2: abs(q(s) * q(s)) < e * e = by(z, w)
                    w3: q(s) * q(s) <= abs(q(s) * q(s)) = by(blast, hilbert_le_abs(q(s) * q(s)))
                    lt: q(s) * q(s) < e * e = by(linarith, w2, w3)
                    r: q(s) < e = hilbert_lt_root(ep, lt)
                    z2: q(s) - 0 == q(s) = ring
                    a: abs(q(s)) == q(s) = L.real_abs_pos_eq(n0)
                    res: abs(q(s) - 0) < e = by(z2, a, r)
            im: all(implies(abs(q(s) * q(s) - 0) < e * e, abs(q(s) - 0) < e) for s in htimes) = auto(res)
            ev2: eventually(lambda s: abs(q(s) - 0) < e, net) = L.eventually_mono(im, ev)
    all_: all(implies(0 < e, eventually(lambda s: abs(q(s) - 0) < e, net)) for e in real) = auto(ev2)
    return by(L.tendsto_real_def, all_)


@theorem(theory="hilbert_spaces")
def weak_limit_norm_strong(H: "('a set, 'a ⇒ 'a ⇒ real) prod", u: "'t ⇒ 'a", l: a, net: "'t net"):
    """Weak convergence together with convergence of the norms is strong convergence."""
    h, um, w, nl = given(is_semi_ispace(H), all(u(s) in iset(H) for s in htimes), weak_limit(H, u, l, net),
                         tendsto_real(lambda s: nnorm(inner_nspace(H), u(s)), nnorm(inner_nspace(H), l), net))
    show(nlimit(inner_nspace(H), u, l, net))
    V = inner_nspace(H)
    p = weak_limit_parts(w)
    li: l in iset(H) = L.conjD1(p)
    t: all(implies(y in iset(H), tendsto_real(lambda s: inner(H, u(s), y), inner(H, l, y), net)) for y in ha) = L.conjD2(L.conjD2(p))
    ul: tendsto_real(lambda s: inner(H, u(s), l), inner(H, l, l), net) = by(t, li)
    two: tendsto_real(lambda s: 2 * inner(H, u(s), l), 2 * inner(H, l, l), net) = L.reallim_lmul(ul)
    sq: tendsto_real(lambda s: nnorm(V, u(s)) * nnorm(V, u(s)), nnorm(V, l) * nnorm(V, l), net) = L.reallim_mul(nl, nl)
    d: tendsto_real(lambda s: nnorm(V, u(s)) * nnorm(V, u(s)) - 2 * inner(H, u(s), l), nnorm(V, l) * nnorm(V, l) - 2 * inner(H, l, l), net) = L.reallim_sub(sq, two)
    c: tendsto_real(lambda s: inner(H, l, l), inner(H, l, l), net) = L.reallim_const
    tot: tendsto_real(lambda s: nnorm(V, u(s)) * nnorm(V, u(s)) - 2 * inner(H, u(s), l) + inner(H, l, l), nnorm(V, l) * nnorm(V, l) - 2 * inner(H, l, l) + inner(H, l, l), net) = L.reallim_add(d, c)
    lsq = hilbert_norm_sq(h, li)
    z: nnorm(V, l) * nnorm(V, l) - 2 * inner(H, l, l) + inner(H, l, l) == 0 = by(linarith, lsq)
    tot0: tendsto_real(lambda s: nnorm(V, u(s)) * nnorm(V, u(s)) - 2 * inner(H, u(s), l) + inner(H, l, l), 0, net) = by(z, tot)
    for s in htimes:
        ui: u(s) in iset(H) = um
        dd: u(s) - l in iset(H) = hilbert_sub_in(h, ui, li)
        s1 = hilbert_norm_sq(h, dd)
        s2 = hilbert_norm_sq(h, ui)
        ex = hilbert_diff_square(h, ui, li)
        e: nnorm(V, u(s) - l) * nnorm(V, u(s) - l) == nnorm(V, u(s)) * nnorm(V, u(s)) - 2 * inner(H, u(s), l) + inner(H, l, l) = by(linarith, s1, s2, ex)
        n0: 0 <= nnorm(V, u(s) - l) = hilbert_norm_nonneg(h, dd)
    fe: Fn[t, real](lambda s: nnorm(V, u(s) - l) * nnorm(V, u(s) - l)) == Fn[t, real](lambda s: nnorm(V, u(s)) * nnorm(V, u(s)) - 2 * inner(H, u(s), l) + inner(H, l, l)) = L.extension(e)
    sq0: tendsto_real(lambda s: nnorm(V, u(s) - l) * nnorm(V, u(s) - l), 0, net) = by(fe, tot0)
    nall: all(0 <= nnorm(V, u(s) - l) for s in htimes) = auto(n0)
    r: tendsto_real(lambda s: nnorm(V, u(s) - l), 0, net) = hilbert_sqrt_null(nall, sq0)
    return by(L.nlimit_def, r)


@theorem(theory="hilbert_spaces")
def weak_limit_norm_le(H: "('a set, 'a ⇒ 'a ⇒ real) prod", u: "'t ⇒ 'a", l: a, c: real, net: "'t net"):
    """The norm is weakly lower semicontinuous."""
    h, tl, w, c0, up = given(is_semi_ispace(H), ~(trivial_limit(net)), weak_limit(H, u, l, net), 0 <= c,
                             eventually(lambda s: nnorm(inner_nspace(H), u(s)) <= c, net))
    show(nnorm(inner_nspace(H), l) <= c)
    V = inner_nspace(H)
    p = weak_limit_parts(w)
    li: l in iset(H) = L.conjD1(p)
    mem: eventually(lambda s: u(s) in iset(H), net) = L.conjD1(L.conjD2(p))
    t: all(implies(y in iset(H), tendsto_real(lambda s: inner(H, u(s), y), inner(H, l, y), net)) for y in ha) = L.conjD2(L.conjD2(p))
    ul: tendsto_real(lambda s: inner(H, u(s), l), inner(H, l, l), net) = by(t, li)
    nl0: 0 <= nnorm(V, l) = hilbert_norm_nonneg(h, li)
    for s in htimes:
        if u(s) in iset(H):
            ui: u(s) in iset(H)
            if nnorm(V, u(s)) <= c:
                le: nnorm(V, u(s)) <= c
                cs = inner_cauchy_schwarz(h, ui, li)
                a: inner(H, u(s), l) <= abs(inner(H, u(s), l)) = by(blast, hilbert_le_abs(inner(H, u(s), l)))
                g: 0 <= (c - nnorm(V, u(s))) = linarith(le)
                m: 0 <= (c - nnorm(V, u(s))) * nnorm(V, l) = L.real_le_mul(g, nl0)
                f: (c - nnorm(V, u(s))) * nnorm(V, l) == c * nnorm(V, l) - nnorm(V, u(s)) * nnorm(V, l) = ring
                res: inner(H, u(s), l) <= c * nnorm(V, l) = by(linarith, cs, a, m, f)
    im: all(implies(u(s) in iset(H), implies(nnorm(V, u(s)) <= c, inner(H, u(s), l) <= c * nnorm(V, l))) for s in htimes) = auto(res)
    e1: eventually(lambda s: implies(nnorm(V, u(s)) <= c, inner(H, u(s), l) <= c * nnorm(V, l)), net) = L.eventually_mono(im, mem)
    e2: eventually(lambda s: inner(H, u(s), l) <= c * nnorm(V, l), net) = L.eventually_mp(e1, up)
    lim: inner(H, l, l) <= c * nnorm(V, l) = L.reallim_ubound(ul, tl, e2)
    sq = hilbert_norm_sq(h, li)
    le: nnorm(V, l) * nnorm(V, l) <= c * nnorm(V, l) = by(linarith, lim, sq)
    return hilbert_cancel_le(c0, nl0, le)


@theorem(theory="hilbert_spaces")
def hilbert_cancel_le(c: real, n: real):
    c0, n0, le = given(0 <= c, 0 <= n, n * n <= c * n)
    show(n <= c)
    if c < n:
        lt: c < n
        np: 0 < n = linarith(c0, lt)
        g: 0 < n - c = linarith(lt)
        m: 0 < (n - c) * n = L.real_lt_mul(g, np)
        f: (n - c) * n == n * n - c * n = ring
        no: False = by(linarith, m, f, le)
    return by(linarith, L.negI(no))


@theorem(theory="hilbert_spaces")
def weak_closed_point(H: "('a set, 'a ⇒ 'a ⇒ real) prod", C: Set[a], u: "'t ⇒ 'a", l: a, net: "'t net"):
    """Mazur: a weak limit of points of a complete convex set is within norm 0 of the set."""
    h, sub, cv, hc, tl, w, inc = given(is_semi_ispace(H), all(implies(z in C, z in iset(H)) for z in ha), vec_convex(C),
                                       ncomplete_in(inner_nspace(H), C), ~(trivial_limit(net)), weak_limit(H, u, l, net),
                                       eventually(lambda s: u(s) in C, net))
    show(any((p in C) and (inner(H, l - p, l - p) == 0) for p in ha))
    p0 = weak_limit_parts(w)
    li: l in iset(H) = L.conjD1(p0)
    t: all(implies(y in iset(H), tendsto_real(lambda s: inner(H, u(s), y), inner(H, l, y), net)) for y in ha) = L.conjD2(L.conjD2(p0))
    eh = L.eventually_happens(inc)
    some: any(u(s) in C for s in htimes) = by(blast, eh, tl)
    s0, hs0 = choose(some)
    ne: any(z in C for z in ha) = by(hs0, witness=u(s0))
    p, hp = choose(hilbert_projection(h, sub, cv, hc, ne, li))
    pc: p in C = L.conjD1(hp)
    obt: all(implies(z in C, inner(H, l - p, z - p) <= 0) for z in ha) = L.conjD2(L.conjD2(hp))
    pi: p in iset(H) = by(sub, pc)
    d: l - p in iset(H) = hilbert_sub_in(h, li, pi)
    ud: tendsto_real(lambda s: inner(H, u(s), l - p), inner(H, l, l - p), net) = by(t, d)
    c: tendsto_real(lambda s: inner(H, p, l - p), inner(H, p, l - p), net) = L.reallim_const
    dif: tendsto_real(lambda s: inner(H, u(s), l - p) - inner(H, p, l - p), inner(H, l, l - p) - inner(H, p, l - p), net) = L.reallim_sub(ud, c)
    for s in htimes:
        if u(s) in C:
            uc: u(s) in C
            ui: u(s) in iset(H) = by(sub, uc)
            um: u(s) - p in iset(H) = hilbert_sub_in(h, ui, pi)
            o: inner(H, l - p, u(s) - p) <= 0 = by(obt, uc)
            cm: inner(H, l - p, u(s) - p) == inner(H, u(s) - p, l - p) = inner_comm(h, d, um)
            e: inner(H, u(s) - p, l - p) == inner(H, u(s), l - p) - inner(H, p, l - p) = inner_sub_left(h, ui, pi, d)
            res: inner(H, u(s), l - p) - inner(H, p, l - p) <= 0 = by(linarith, o, cm, e)
    im: all(implies(u(s) in C, inner(H, u(s), l - p) - inner(H, p, l - p) <= 0) for s in htimes) = auto(res)
    ev: eventually(lambda s: inner(H, u(s), l - p) - inner(H, p, l - p) <= 0, net) = L.eventually_mono(im, inc)
    lim: inner(H, l, l - p) - inner(H, p, l - p) <= 0 = L.reallim_ubound(dif, tl, ev)
    e2: inner(H, l - p, l - p) == inner(H, l, l - p) - inner(H, p, l - p) = inner_sub_left(h, li, pi, d)
    n: 0 <= inner(H, l - p, l - p) = inner_self_nonneg(h, d)
    z: inner(H, l - p, l - p) == 0 = by(linarith, lim, e2, n)
    return by(L.conjI(pc, z), witness=p)


@theorem(theory="hilbert_spaces")
def weak_closed(H: "('a set, 'a ⇒ 'a ⇒ real) prod", C: Set[a], u: "'t ⇒ 'a", l: a, net: "'t net"):
    """Mazur: a closed convex set is weakly closed."""
    hh, cv, cl, tl, w, inc = given(is_semi_hilbert(H), vec_convex(C), nclosed(inner_nspace(H), C), ~(trivial_limit(net)),
                                   weak_limit(H, u, l, net), eventually(lambda s: u(s) in C, net))
    show(l in C)
    d = L.is_semi_hilbert_def(hh)
    h: is_semi_ispace(H) = L.conjD1(d)
    bn: is_semi_banach(inner_nspace(H)) = L.conjD2(d)
    V = inner_nspace(H)
    sv: is_semi_nspace(V) = is_semi_nspace_inner_nspace(h)
    ns = hilbert_nset(H)
    cd = L.nclosed_def(cl)
    c1: C <= nset(V) = L.conjD1(cd)
    c2 = L.conjD2(cd)
    suba: all(implies(z in C, z in nset(V)) for z in ha) = by(L.subset_def, c1)
    for z in ha:
        if z in C:
            zc: z in C
            zv: z in nset(V) = by(suba, zc)
            zi: z in iset(H) = by(ns, zv)
    sub: all(implies(z in C, z in iset(H)) for z in ha) = auto(zi)
    comp: ncomplete_in(V, C) = ncomplete_of_nclosed(bn, cl)
    p, hp = choose(weak_closed_point(h, sub, cv, comp, tl, w, inc))
    pc: p in C = L.conjD1(hp)
    z0: inner(H, l - p, l - p) == 0 = L.conjD2(hp)
    li: l in iset(H) = L.conjD1(weak_limit_parts(w))
    pi: p in iset(H) = by(sub, pc)
    lv: l in nset(V) = by(ns, li)
    pv: p in nset(V) = by(ns, pi)
    d1: l - p in iset(H) = hilbert_sub_in(h, li, pi)
    sq = hilbert_norm_sq(h, d1)
    n3: nnorm(V, l - p) * nnorm(V, l - p) == 0 = by(sq, z0)
    n4: (nnorm(V, l - p) == 0) or (nnorm(V, l - p) == 0) = by(L.real_entire, n3)
    n5: nnorm(V, l - p) == 0 = by(blast, n4)
    sw: nnorm(V, p - l) == nnorm(V, l - p) = L.vs_norm_swap(sv, pv, lv)
    n6: nnorm(V, p - l) == 0 = by(sw, n5)
    for n in nat:
        pin: p in C = auto(pc)
        le: nnorm(V, p - l) <= 0 = linarith(n6)
    pall: all(p in C for n in nat) = auto(pin)
    pva: all(p in nset(V) for n in nat) = auto(pv)
    leall: all(nnorm(V, p - l) <= 0 for n in nat) = auto(le)
    c0: tendsto_real(lambda n: real(0), 0, sequentially) = L.reallim_const
    lim: nlimit(V, lambda n: p, l, sequentially) = L.banach_nlimit_squeeze(sv, pva, lv, leall, c0)
    res: implies(all(p in C for n in nat), implies(l in nset(V), implies(nlimit(V, lambda n: p, l, sequentially), l in C))) = by(c2(lambda n: p, l))
    return by(res, pall, lv, lim)


# --- weakly convergent sequences are bounded -----------------------------------------------------


@theorem(theory="hilbert_spaces")
def hilbert_third_powers(k: nat):
    show((0 < power(real(1) / 3, k)) and (power(real(1) / 3, Suc(k)) == power(real(1) / 3, k) / 3))
    p: 0 < real(1) / 3 = linarith
    a: 0 < power(real(1) / 3, k) = L.real_pow_lt(p)
    b: power(real(1) / 3, Suc(k)) == real(1) / 3 * power(real(1) / 3, k) = auto
    c: real(1) / 3 * power(real(1) / 3, k) == power(real(1) / 3, k) / 3 = ring
    d: power(real(1) / 3, Suc(k)) == power(real(1) / 3, k) / 3 = by(b, c)
    return by(L.conjI(a, d))


@theorem(theory="hilbert_spaces")
def hilbert_fast_dist(V: "('a set, 'a ⇒ real) prod", x: "nat ⇒ 'a", c: "nat ⇒ real", k: nat, m: nat):
    """Steps that shrink by a third add up to at most one and a half times the first."""
    sv, xm, c0, c3, st = given(is_semi_nspace(V), all(x(n) in nset(V) for n in nat), all(0 <= c(n) for n in nat),
                               all(c(n + 1) <= c(n) / 3 for n in nat), all(nnorm(V, x(n + 1) - x(n)) <= c(n) for n in nat))
    show(nnorm(V, x(k + m) - x(k)) <= 3 / 2 * (c(k) - c(k + m)))
    match m:
        case 0:
            e: k + 0 == k = by(arith)
            rf: x(k) == x(k) = auto
            z: nnorm(V, x(k) - x(k)) == 0 = L.ns_norm_diff_zero(sv, rf)
            a: nnorm(V, x(k + 0) - x(k)) == 0 = by(e, z)
            f: c(k + 0) == c(k) = by(e)
            b: 3 / 2 * (c(k) - c(k + 0)) == 0 = by(linarith, f)
            return by(linarith, a, b)
        case Suc(j):
            ih: nnorm(V, x(k + j) - x(k)) <= 3 / 2 * (c(k) - c(k + j)) = hilbert_fast_dist(V, x, c, k, j)
            e: k + (j + 1) == k + j + 1 = by(arith)
            a: x(k) in nset(V) = xm
            b: x(k + j) in nset(V) = xm
            d: x(k + j + 1) in nset(V) = xm
            u: x(k + j + 1) - x(k + j) in nset(V) = L.ns_sub(sv, d, b)
            v: x(k + j) - x(k) in nset(V) = L.ns_sub(sv, b, a)
            split: x(k + j + 1) - x(k) == x(k + j + 1) - x(k + j) + (x(k + j) - x(k)) = L.vs_regroup(L.ns_vset(sv))
            tri: nnorm(V, x(k + j + 1) - x(k + j) + (x(k + j) - x(k))) <= nnorm(V, x(k + j + 1) - x(k + j)) + nnorm(V, x(k + j) - x(k)) = L.ns_triangle(sv, u, v)
            tri2: nnorm(V, x(k + j + 1) - x(k)) <= nnorm(V, x(k + j + 1) - x(k + j)) + nnorm(V, x(k + j) - x(k)) = by(split, tri)
            s1: nnorm(V, x(k + j + 1) - x(k + j)) <= c(k + j) = st
            s2: c(k + j + 1) <= c(k + j) / 3 = by(c3(k + j))
            le: nnorm(V, x(k + j + 1) - x(k)) <= 3 / 2 * (c(k) - c(k + j + 1)) = by(linarith, tri2, s1, s2, ih)
            return by(e, le)


@theorem(theory="hilbert_spaces")
def hilbert_signed_step(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, v: a, c: real):
    """One of x + c v/|v| and x - c v/|v| pairs with v at least c |v|."""
    h, hx, hv, c0, vp = given(is_semi_ispace(H), x in iset(H), v in iset(H), 0 <= c, 0 < nnorm(inner_nspace(H), v))
    show(any((y in iset(H)) and (nnorm(inner_nspace(H), y - x) <= c) and (c * nnorm(inner_nspace(H), v) <= abs(inner(H, v, y))) for y in ha))
    V = inner_nspace(H)
    n = nnorm(V, v)
    ne: ~(nnorm(V, v) == 0) = linarith(vp)
    i = real_inverse(nnorm(V, v))
    ip: 0 < i = L.real_lt_inv(vp)
    one: i * nnorm(V, v) == 1 = L.real_mul_linv(ne)
    sq = hilbert_norm_sq(h, hv)
    ci: 0 <= c * i = L.real_le_mul(c0, L.real_lt_imp_le(ip))
    vs: is_vset(iset(H)) = hilbert_vset(h)
    for t in real:
        if abs(t) == c * i:
            at: abs(t) == c * i
            tv: scale(t, v) in iset(H) = hilbert_scale_in(h, hv)
            y = x + scale(t, v)
            yi: x + scale(t, v) in iset(H) = hilbert_add_in(h, hx, tv)
            d: x + scale(t, v) - x == scale(t, v) = L.vs_cancel(vs)
            ns1: nnorm(V, scale(t, v)) == abs(t) * nnorm(V, v) = hilbert_norm_scale(h, hv)
            f: (c * i) * nnorm(V, v) == c * (i * nnorm(V, v)) = ring
            f2: c * (i * nnorm(V, v)) == c * 1 = by(one)
            f3: c * 1 == c = ring
            f4: abs(t) * nnorm(V, v) == (c * i) * nnorm(V, v) = by(at)
            f5: abs(t) * nnorm(V, v) == c = by(linarith, f, f2, f3, f4)
            e0: nnorm(V, x + scale(t, v) - x) == nnorm(V, scale(t, v)) = by(d)
            len_: nnorm(V, x + scale(t, v) - x) <= c = by(linarith, e0, ns1, f5)
            p1: inner(H, v, x + scale(t, v)) == inner(H, v, x) + inner(H, v, scale(t, v)) = inner_add_right(h, hx, tv, hv)
            p2: inner(H, v, scale(t, v)) == t * inner(H, v, v) = inner_scale_right(h, hv, hv)
            p3: t * inner(H, v, v) == t * (nnorm(V, v) * nnorm(V, v)) = by(sq)
            val: inner(H, v, x + scale(t, v)) == inner(H, v, x) + t * (nnorm(V, v) * nnorm(V, v)) = by(linarith, p1, p2, p3)
    ac: abs(c * i) == c * i = L.real_abs_pos_eq(ci)
    mc: abs(-(c * i)) == c * i = by(L.real_abs_neg, ac)
    g1: c * i * (nnorm(V, v) * nnorm(V, v)) == c * (i * nnorm(V, v)) * nnorm(V, v) = ring
    g2: c * (i * nnorm(V, v)) * nnorm(V, v) == c * 1 * nnorm(V, v) = by(one)
    g3: c * 1 * nnorm(V, v) == c * nnorm(V, v) = ring
    g4: c * i * (nnorm(V, v) * nnorm(V, v)) == c * nnorm(V, v) = by(g1, g2, g3)
    g5: -(c * i) * (nnorm(V, v) * nnorm(V, v)) == -(c * i * (nnorm(V, v) * nnorm(V, v))) = ring
    cn: 0 <= c * nnorm(V, v) = L.real_le_mul(c0, L.real_lt_imp_le(vp))
    if 0 <= inner(H, v, x):
        s0: 0 <= inner(H, v, x)
        t = c * i
        a0 = val(t, ac)
        big: c * nnorm(V, v) <= inner(H, v, x + scale(c * i, v)) = by(linarith, a0, s0, g4)
        a1: inner(H, v, x + scale(c * i, v)) <= abs(inner(H, v, x + scale(c * i, v))) = by(blast, hilbert_le_abs(inner(H, v, x + scale(c * i, v))))
        fin: c * nnorm(V, v) <= abs(inner(H, v, x + scale(c * i, v))) = by(linarith, big, a1)
        r: any((y in iset(H)) and (nnorm(V, y - x) <= c) and (c * nnorm(V, v) <= abs(inner(H, v, y))) for y in ha) = by(L.conjI(yi(c * i, ac), L.conjI(len_(c * i, ac), fin)), witness=x + scale(c * i, v))
    else:
        s1: ~(0 <= inner(H, v, x))
        a0 = val(-(c * i), mc)
        small: inner(H, v, x + scale(-(c * i), v)) <= -(c * nnorm(V, v)) = by(linarith, a0, s1, g4, g5)
        a1: -(abs(inner(H, v, x + scale(-(c * i), v)))) <= inner(H, v, x + scale(-(c * i), v)) = by(blast, hilbert_le_abs(inner(H, v, x + scale(-(c * i), v))))
        fin: c * nnorm(V, v) <= abs(inner(H, v, x + scale(-(c * i), v))) = by(linarith, small, a1)
        r: any((y in iset(H)) and (nnorm(V, y - x) <= c) and (c * nnorm(V, v) <= abs(inner(H, v, y))) for y in ha) = by(L.conjI(yi(-(c * i), mc), L.conjI(len_(-(c * i), mc), fin)), witness=x + scale(-(c * i), v))
    return r


@theorem(theory="hilbert_spaces")
def hilbert_iter_in(g: "nat ⇒ 'a ⇒ 'a", x: a, S: Set[a], k: nat):
    h0, step = given(x in S, all(implies(y in S, g(n, y) in S) for n in nat for y in ha))
    show(hilbert_iter(g, x, k) in S)
    match k:
        case 0:
            e: hilbert_iter(g, x, 0) == x = L.hilbert_iter_def_1
            return by(e, h0)
        case Suc(j):
            ih: hilbert_iter(g, x, j) in S = hilbert_iter_in(g, x, S, j)
            st: g(j, hilbert_iter(g, x, j)) in S = by(step, ih)
            e: hilbert_iter(g, x, Suc(j)) == g(j, hilbert_iter(g, x, j)) = L.hilbert_iter_def_2
            sj: Suc(j) == j + 1 = by(arith)
            e2: hilbert_iter(g, x, j + 1) == g(j, hilbert_iter(g, x, j)) = by(sj, e)
            return by(e2, st)


@theorem(theory="hilbert_spaces")
def hilbert_uniform_bounded(H: "('a set, 'a ⇒ 'a ⇒ real) prod", u: "nat ⇒ 'a"):
    """A sequence whose inner products with each vector are bounded has bounded norms."""
    hh, um, pw = given(is_semi_hilbert(H), all(u(n) in iset(H) for n in nat),
                       all(implies(y in iset(H), any(all(abs(inner(H, u(n), y)) <= B for n in nat) for B in real)) for y in ha))
    show(any(all(nnorm(inner_nspace(H), u(n)) <= B for n in nat) for B in real))
    d = L.is_semi_hilbert_def(hh)
    h: is_semi_ispace(H) = L.conjD1(d)
    bn: is_semi_banach(inner_nspace(H)) = L.conjD2(d)
    V = inner_nspace(H)
    sv: is_semi_nspace(V) = is_semi_nspace_inner_nspace(h)
    ns = hilbert_nset(H)
    vs: is_vset(iset(H)) = hilbert_vset(h)
    if ~any(all(nnorm(inner_nspace(H), u(n)) <= B for n in nat) for B in real):
        nb: ~any(all(nnorm(inner_nspace(H), u(n)) <= B for n in nat) for B in real)
        c = Fn[nat, real](lambda k: power(real(1) / 3, k))
        for k in nat:
            tp = hilbert_third_powers(k)
            cp: 0 < c(k) = L.conjD1(tp)
            cs1: power(real(1) / 3, Suc(k)) == power(real(1) / 3, k) / 3 = L.conjD2(tp)
            sk: Suc(k) == k + 1 = by(arith)
            cs: c(k + 1) == c(k) / 3 = by(cs1, sk)
            cp0: 0 <= c(k) = linarith(cp)
        for B in real:
            if all(implies(nnorm(V, u(n)) <= B, nnorm(V, u(n)) <= B) for n in nat):
                if ~any(B < nnorm(V, u(n)) for n in nat):
                    no: ~any(B < nnorm(V, u(n)) for n in nat)
                    for n in nat:
                        if B < nnorm(V, u(n)):
                            gt: B < nnorm(V, u(n))
                            some: any(B < nnorm(V, u(m)) for m in nat) = by(gt, witness=n)
                            f0: False = by(auto, some, no)
                        le: nnorm(V, u(n)) <= B = by(linarith, L.negI(f0))
                    al: all(nnorm(V, u(n)) <= B for n in nat) = auto(le)
                    ex: any(all(nnorm(V, u(n)) <= B2 for n in nat) for B2 in real) = by(al, witness=B)
                    f: False = by(auto, ex, nb)
                big: any(B < nnorm(V, u(n)) for n in nat) = auto(f)
        bigs: all(any(B < nnorm(V, u(n)) for n in nat) for B in real) = auto(big)
        for k in nat:
            one: any((real(k) + 1) * real_inverse(c(k)) < nnorm(V, u(n)) for n in nat) = bigs((real(k) + 1) * real_inverse(c(k)))
        exs: all(any((real(k) + 1) * real_inverse(c(k)) < nnorm(V, u(n)) for n in nat) for k in nat) = auto(one)
        skn: any(all((real(k) + 1) * real_inverse(c(k)) < nnorm(V, u(N(k))) for k in nat) for N in Fn[nat, nat]) = by(L.skolem_thm, exs)
        N, hN = choose(skn)
        for k in nat:
            cp1: 0 < c(k) = cp
            cne: ~(c(k) == 0) = linarith(cp1)
            i = real_inverse(c(k))
            ip: 0 < i = L.real_lt_inv(cp1)
            onei: i * c(k) == 1 = L.real_mul_linv(cne)
            big1: (real(k) + 1) * i < nnorm(V, u(N(k))) = hN(k)
            k0: 0 <= real(k) = L.real_pos
            k1: 0 < real(k) + 1 = linarith(k0)
            pr: 0 < (real(k) + 1) * i = L.real_lt_mul(k1, ip)
            upos: 0 < nnorm(V, u(N(k))) = by(linarith, pr, big1)
            g: 0 < nnorm(V, u(N(k))) - (real(k) + 1) * i = linarith(big1)
            m: 0 < c(k) * (nnorm(V, u(N(k))) - (real(k) + 1) * i) = L.real_lt_mul(cp1, g)
            f1: c(k) * (nnorm(V, u(N(k))) - (real(k) + 1) * i) == c(k) * nnorm(V, u(N(k))) - (real(k) + 1) * (i * c(k)) = ring
            f2: (real(k) + 1) * (i * c(k)) == (real(k) + 1) * 1 = by(onei)
            f3: (real(k) + 1) * 1 == real(k) + 1 = ring
            prod: real(k) + 1 < c(k) * nnorm(V, u(N(k))) = by(linarith, m, f1, f2, f3)
        for k in nat:
            for y in ha:
                uin: u(N(k)) in iset(H) = um
                if y in iset(H):
                    yi: y in iset(H)
                    st = hilbert_signed_step(h, yi, uin, cp0(k), upos(k))
                    res: any(implies(y in iset(H), (z in iset(H)) and (nnorm(V, z - y) <= c(k)) and (c(k) * nnorm(V, u(N(k))) <= abs(inner(H, u(N(k)), z)))) for z in ha) = by(blast, st)
                else:
                    ny: ~(y in iset(H))
                    imp: implies(y in iset(H), (y in iset(H)) and (nnorm(V, y - y) <= c(k)) and (c(k) * nnorm(V, u(N(k))) <= abs(inner(H, u(N(k)), y)))) = by(blast, ny)
                    res: any(implies(y in iset(H), (z in iset(H)) and (nnorm(V, z - y) <= c(k)) and (c(k) * nnorm(V, u(N(k))) <= abs(inner(H, u(N(k)), z)))) for z in ha) = by(imp, witness=y)
        ex1: all(any(implies(y in iset(H), (z in iset(H)) and (nnorm(V, z - y) <= c(k)) and (c(k) * nnorm(V, u(N(k))) <= abs(inner(H, u(N(k)), z)))) for z in ha) for k in nat for y in ha) = auto(res)
        for k in nat:
            row: all(any(implies(y in iset(H), (z in iset(H)) and (nnorm(V, z - y) <= c(k)) and (c(k) * nnorm(V, u(N(k))) <= abs(inner(H, u(N(k)), z)))) for z in ha) for y in ha) = auto(ex1)
            rsk: any(all(implies(y in iset(H), (q(y) in iset(H)) and (nnorm(V, q(y) - y) <= c(k)) and (c(k) * nnorm(V, u(N(k))) <= abs(inner(H, u(N(k)), q(y))))) for y in ha) for q in Fn[a, a]) = by(L.skolem_thm, row)
        rows: all(any(all(implies(y in iset(H), (q(y) in iset(H)) and (nnorm(V, q(y) - y) <= c(k)) and (c(k) * nnorm(V, u(N(k))) <= abs(inner(H, u(N(k)), q(y))))) for y in ha) for q in Fn[a, a]) for k in nat) = auto(rsk)
        gsk: any(all(all(implies(y in iset(H), (g(k, y) in iset(H)) and (nnorm(V, g(k, y) - y) <= c(k)) and (c(k) * nnorm(V, u(N(k))) <= abs(inner(H, u(N(k)), g(k, y))))) for y in ha) for k in nat) for g in Fn[nat, a, a]) = by(L.skolem_thm, rows)
        g, hg = choose(gsk)
        for k in nat:
            for y in ha:
                if y in iset(H):
                    yi: y in iset(H)
                    p: (g(k, y) in iset(H)) and (nnorm(V, g(k, y) - y) <= c(k)) and (c(k) * nnorm(V, u(N(k))) <= abs(inner(H, u(N(k)), g(k, y)))) = by(hg, yi)
                    gin: g(k, y) in iset(H) = L.conjD1(p)
        stp: all(implies(y in iset(H), g(k, y) in iset(H)) for k in nat for y in ha) = auto(gin)
        x0i: scale(0, u(0)) in iset(H) = hilbert_scale_in(h, um(0))
        xs = Fn[nat, a](lambda k: hilbert_iter(g, scale(0, u(0)), k))
        for k in nat:
            xi: xs(k) in iset(H) = hilbert_iter_in(x0i, stp, g=g, x=scale(0, u(0)), S=iset(H), k=k)
            xv: xs(k) in nset(V) = by(ns, xi)
        for k in nat:
            e: hilbert_iter(g, scale(0, u(0)), Suc(k)) == g(k, hilbert_iter(g, scale(0, u(0)), k)) = L.hilbert_iter_def_2
            sj: Suc(k) == k + 1 = by(arith)
            st: xs(k + 1) == g(k, xs(k)) = by(sj, e)
            xin: xs(k) in iset(H) = xi
            pp: (g(k, xs(k)) in iset(H)) and (nnorm(V, g(k, xs(k)) - xs(k)) <= c(k)) and (c(k) * nnorm(V, u(N(k))) <= abs(inner(H, u(N(k)), g(k, xs(k))))) = by(hg(k, xs(k)), xin)
            r1: nnorm(V, g(k, xs(k)) - xs(k)) <= c(k) = L.conjD1(L.conjD2(pp))
            r2: c(k) * nnorm(V, u(N(k))) <= abs(inner(H, u(N(k)), g(k, xs(k)))) = L.conjD2(L.conjD2(pp))
            size: nnorm(V, xs(k + 1) - xs(k)) <= c(k) = by(st, r1)
            val: c(k) * nnorm(V, u(N(k))) <= abs(inner(H, u(N(k)), xs(k + 1))) = by(st, r2)
        xva: all(xs(k) in nset(V) for k in nat) = auto(xv)
        cp0a: all(0 <= c(k) for k in nat) = auto(cp0)
        csa: all(c(k + 1) == c(k) / 3 for k in nat) = auto(cs)
        cs3: all(c(k + 1) <= c(k) / 3 for k in nat) = hilbert_le_of_eq(csa)
        sizea: all(nnorm(V, xs(k + 1) - xs(k)) <= c(k) for k in nat) = auto(size)
        for k in nat:
            for m in nat:
                fd: nnorm(V, xs(k + m) - xs(k)) <= 3 / 2 * (c(k) - c(k + m)) = hilbert_fast_dist(sv, xva, cp0a, cs3, sizea, k=k, m=m)
                pos: 0 <= c(k + m) = cp0
                fb: nnorm(V, xs(k + m) - xs(k)) <= 3 / 2 * c(k) = by(linarith, fd, pos)
        for k in nat:
            for i in nat:
                if k <= i:
                    ki: k <= i
                    e: k + (i - k) == i = by(arith, ki)
                    a = fb(k, i - k)
                    far: nnorm(V, xs(i) - xs(k)) <= 3 / 2 * c(k) = by(e, a)
        for e in real:
            if 0 < e:
                ep: 0 < e
                e3: 0 < e / 3 = linarith(ep)
                lt1: real(1) / 3 < 1 = linarith
                M, hM = choose(L.real_arch_pow_inv(e3, lt1))
                small: c(M) < e / 3 = auto(hM)
                for i in nat:
                    for j in nat:
                        if M <= i:
                            mi: M <= i
                            if M <= j:
                                mj: M <= j
                                d1: nnorm(V, xs(i) - xs(M)) <= 3 / 2 * c(M) = by(far(M, i), mi)
                                d2: nnorm(V, xs(j) - xs(M)) <= 3 / 2 * c(M) = by(far(M, j), mj)
                                sw: nnorm(V, xs(M) - xs(j)) == nnorm(V, xs(j) - xs(M)) = L.vs_norm_swap(sv, xv(M), xv(j))
                                u1: xs(i) - xs(M) in nset(V) = L.ns_sub(sv, xv(i), xv(M))
                                u2: xs(M) - xs(j) in nset(V) = L.ns_sub(sv, xv(M), xv(j))
                                split: xs(i) - xs(j) == xs(i) - xs(M) + (xs(M) - xs(j)) = L.vs_regroup(L.ns_vset(sv))
                                tri: nnorm(V, xs(i) - xs(M) + (xs(M) - xs(j))) <= nnorm(V, xs(i) - xs(M)) + nnorm(V, xs(M) - xs(j)) = L.ns_triangle(sv, u1, u2)
                                tri2: nnorm(V, xs(i) - xs(j)) <= nnorm(V, xs(i) - xs(M)) + nnorm(V, xs(M) - xs(j)) = by(split, tri)
                                cres: nnorm(V, xs(i) - xs(j)) < e = by(linarith, tri2, sw, d1, d2, small)
                ex: any(all(all(implies(M <= i, implies(M <= j, nnorm(V, xs(i) - xs(j)) < e)) for j in nat) for i in nat) for M in nat) = by(cres, witness=M)
        cau2: all(implies(0 < e, any(all(all(implies(M <= i, implies(M <= j, nnorm(V, xs(i) - xs(j)) < e)) for j in nat) for i in nat) for M in nat)) for e in real) = auto(ex)
        cau: ncauchy(V, xs) = by(L.ncauchy_def, L.conjI(xva, cau2))
        b2 = L.conjD2(L.is_semi_banach_def(bn))
        l, hl = choose(b2(xs, cau))
        lv: l in nset(V) = L.conjD1(hl)
        nl: nlimit(V, xs, l, sequentially) = L.conjD2(hl)
        li: l in iset(H) = by(ns, lv)
        B, hB = choose(pw(l, li))
        k, hk = choose(L.real_arch_lt(x=2 * B))
        m1: xs(k + 1) in nset(V) = xv
        cx: nlimit(V, lambda m: xs(k + 1), xs(k + 1), sequentially) = L.banach_nlimit_const(sv, m1)
        for m in nat:
            ca: xs(k + 1) in nset(V) = auto(m1)
        caa: all(xs(k + 1) in nset(V) for m in nat) = auto(ca)
        sl: nlimit(V, lambda m: xs(m) - xs(k + 1), l - xs(k + 1), sequentially) = L.banach_nlimit_sub(sv, xva, caa, lv, m1, nl, cx, f=xs, g=Fn[nat, a](lambda m: xs(k + 1)))
        for m in nat:
            dm: xs(m) - xs(k + 1) in nset(V) = L.ns_sub(sv, xv, m1)
        dma: all(xs(m) - xs(k + 1) in nset(V) for m in nat) = auto(dm)
        dl: l - xs(k + 1) in nset(V) = L.ns_sub(sv, lv, m1)
        tn: tendsto_real(lambda m: nnorm(V, xs(m) - xs(k + 1)), nnorm(V, l - xs(k + 1)), sequentially) = L.banach_nlimit_norm(sv, dma, dl, sl)
        for m in nat:
            if k + 1 <= m:
                km: k + 1 <= m
                bb: nnorm(V, xs(m) - xs(k + 1)) <= 3 / 2 * c(k + 1) = by(far(k + 1, m), km)
        exm: any(all(implies(M <= m, nnorm(V, xs(m) - xs(k + 1)) <= 3 / 2 * c(k + 1)) for m in nat) for M in nat) = by(bb, witness=k + 1)
        ev: eventually(lambda m: nnorm(V, xs(m) - xs(k + 1)) <= 3 / 2 * c(k + 1), sequentially) = by(L.eventually_sequentially, exm)
        tl: ~(trivial_limit(sequentially)) = L.trivial_limit_sequentially
        dist: nnorm(V, l - xs(k + 1)) <= 3 / 2 * c(k + 1) = L.reallim_ubound(tn, tl, ev)
        uin: u(N(k)) in iset(H) = um
        xk: xs(k + 1) in iset(H) = xi
        dli: l - xs(k + 1) in iset(H) = hilbert_sub_in(h, li, xk)
        cs_ = inner_cauchy_schwarz(h, uin, dli)
        w = nnorm(V, u(N(k)))
        w0: 0 <= nnorm(V, u(N(k))) = hilbert_norm_nonneg(h, uin)
        g0: 0 <= 3 / 2 * c(k + 1) - nnorm(V, l - xs(k + 1)) = linarith(dist)
        mm: 0 <= nnorm(V, u(N(k))) * (3 / 2 * c(k + 1) - nnorm(V, l - xs(k + 1))) = L.real_le_mul(w0, g0)
        ff: nnorm(V, u(N(k))) * (3 / 2 * c(k + 1) - nnorm(V, l - xs(k + 1))) == 3 / 2 * (nnorm(V, u(N(k))) * c(k + 1)) - nnorm(V, u(N(k))) * nnorm(V, l - xs(k + 1)) = ring
        ck: c(k + 1) == c(k) / 3 = cs
        ff2: nnorm(V, u(N(k))) * c(k + 1) == nnorm(V, u(N(k))) * (c(k) / 3) = by(ck)
        ff3: nnorm(V, u(N(k))) * (c(k) / 3) == c(k) * nnorm(V, u(N(k))) / 3 = ring
        err: abs(inner(H, u(N(k)), l - xs(k + 1))) <= c(k) * nnorm(V, u(N(k))) / 2 = by(linarith, cs_, mm, ff, ff2, ff3)
        sr: inner(H, u(N(k)), l - xs(k + 1)) == inner(H, u(N(k)), l) - inner(H, u(N(k)), xs(k + 1)) = inner_sub_right(h, li, xk, uin)
        tri3: abs(inner(H, u(N(k)), xs(k + 1))) <= abs(inner(H, u(N(k)), l)) + abs(inner(H, u(N(k)), l - xs(k + 1))) = hilbert_abs_diff(sr)
        v1 = val(k)
        p1 = prod(k)
        bnd: abs(inner(H, u(N(k)), l)) <= B = hB(N(k))
        kb: 2 * B < real(k) = auto(hk)
        f: False = by(linarith, v1, tri3, err, p1, bnd, kb)
    return auto(f)


@theorem(theory="hilbert_spaces")
def hilbert_le_of_eq(c: "nat ⇒ real"):
    h = given(all(c(k + 1) == c(k) / 3 for k in nat))
    show(all(c(k + 1) <= c(k) / 3 for k in nat))
    for k in nat:
        e: c(k + 1) == c(k) / 3 = h
        le: c(k + 1) <= c(k) / 3 = linarith(e)
    return auto(le)


@theorem(theory="hilbert_spaces")
def hilbert_abs_diff(z: real, x: real, y: real):
    e = given(z == x - y)
    show(abs(y) <= abs(x) + abs(z))
    a = hilbert_le_abs(x)
    b = hilbert_le_abs(z)
    ax: x <= abs(x) and -abs(x) <= x = a
    bz: z <= abs(z) and -abs(z) <= z = b
    u: y <= abs(x) + abs(z) = by(linarith, ax, bz, e)
    l: -(abs(x) + abs(z)) <= y = by(linarith, ax, bz, e)
    return by(L.real_abs_bounds, l, u)


@theorem(theory="hilbert_spaces")
def hilbert_real_complete(v: "nat ⇒ real"):
    """A Cauchy sequence of reals converges."""
    cau = given(ncauchy(real_line, v))
    show(any(tendsto_real(v, l, sequentially) for l in real))
    rl: is_semi_nspace(real_line) = L.is_semi_nspace_real_line
    B, hB = choose(L.banach_ncauchy_bounded(rl, cau))
    for n in nat:
        a: nnorm(real_line, v(n)) <= B = hB(n)
        r: nnorm(real_line, v(n)) == abs(v(n)) = L.rl_norm
        ab: abs(v(n)) <= B = by(linarith, a, r)
        bb: -B <= v(n) and v(n) <= B = by(L.real_abs_bounds, ab)
        m: (v(n) in real_closed_interval(-B, B)) == (-B <= v(n) and v(n) <= B) = L.in_real_closed_interval
        inn: v(n) in real_closed_interval(-B, B) = by(auto, m, bb)
    comp: real_compact(real_closed_interval(-B, B)) = L.real_compact_interval
    all_: all(v(n) in real_closed_interval(-B, B) for n in nat) = auto(inn)
    sub = L.real_compact_subsequence(comp, all_)
    l, hl = choose(sub)
    ex: any((all(implies(m < n, r(m) < r(n)) for m in nat for n in nat)) and tendsto_real(lambda n: v(r(n)), l, sequentially) for r in Fn[nat, nat]) = L.conjD2(hl)
    r, hr = choose(ex)
    inc: all(implies(m < n, r(m) < r(n)) for m in nat for n in nat) = L.conjD1(hr)
    lim: tendsto_real(lambda n: v(r(n)), l, sequentially) = L.conjD2(hr)
    nl: nlimit(real_line, lambda n: v(r(n)), l, sequentially) = by(L.nlimit_real_line, lim)
    lin: l in nset(real_line) = hilbert_real_line_all(l)
    res: nlimit(real_line, v, l, sequentially) = L.banach_cauchy_subsequence(rl, cau, inc, lin, nl)
    t: tendsto_real(v, l, sequentially) = by(L.nlimit_real_line, res)
    return by(t, witness=l)


@theorem(theory="hilbert_spaces")
def hilbert_real_line_all(x: real):
    show(x in nset(real_line))
    u: x in Set[real].univ = L.member_univ
    return by(L.rl_nset, u)


@theorem(theory="hilbert_spaces")
def weak_limit_bounded(H: "('a set, 'a ⇒ 'a ⇒ real) prod", u: "nat ⇒ 'a", l: a):
    """A weakly convergent sequence is bounded."""
    hh, um, w = given(is_semi_hilbert(H), all(u(n) in iset(H) for n in nat), weak_limit(H, u, l, sequentially))
    show(any(all(nnorm(inner_nspace(H), u(n)) <= B for n in nat) for B in real))
    p = weak_limit_parts(w)
    t: all(implies(y in iset(H), tendsto_real(lambda s: inner(H, u(s), y), inner(H, l, y), sequentially)) for y in ha) = L.conjD2(L.conjD2(p))
    rl: is_semi_nspace(real_line) = L.is_semi_nspace_real_line
    for y in ha:
        if y in iset(H):
            yi: y in iset(H)
            tl: tendsto_real(lambda s: inner(H, u(s), y), inner(H, l, y), sequentially) = by(t, yi)
            nl: nlimit(real_line, lambda s: inner(H, u(s), y), inner(H, l, y), sequentially) = by(L.nlimit_real_line, tl)
            for n in nat:
                m: inner(H, u(n), y) in nset(real_line) = hilbert_real_line_all(inner(H, u(n), y))
            ma: all(inner(H, u(n), y) in nset(real_line) for n in nat) = auto(m)
            ln: inner(H, l, y) in nset(real_line) = hilbert_real_line_all(inner(H, l, y))
            cau: ncauchy(real_line, lambda s: inner(H, u(s), y)) = L.banach_nlimit_ncauchy(rl, ma, ln, nl)
            bd = L.banach_ncauchy_bounded(rl, cau)
            B, hB = choose(bd)
            for n in nat:
                a1: nnorm(real_line, inner(H, u(n), y)) <= B = hB(n)
                r: nnorm(real_line, inner(H, u(n), y)) == abs(inner(H, u(n), y)) = L.rl_norm
                ab: abs(inner(H, u(n), y)) <= B = by(linarith, a1, r)
            aa: all(abs(inner(H, u(n), y)) <= B for n in nat) = auto(ab)
            ex: any(all(abs(inner(H, u(n), y)) <= B2 for n in nat) for B2 in real) = by(aa, witness=B)
    pw: all(implies(y in iset(H), any(all(abs(inner(H, u(n), y)) <= B for n in nat) for B in real)) for y in ha) = auto(ex)
    return hilbert_uniform_bounded(hh, um, pw)


# --- a subsequence along which countably many bounded sequences converge --------------------------


@theorem(theory="hilbert_spaces")
def hilbert_bounded_subseq(v: "nat ⇒ real", b: real):
    bd = given(all(abs(v(n)) <= b for n in nat))
    show(any(any(all(implies(m < n, s(m) < s(n)) for m in nat for n in nat) and tendsto_real(lambda n: v(s(n)), l, sequentially) for l in real) for s in Fn[nat, nat]))
    for n in nat:
        ab: abs(v(n)) <= b = bd
        bb: -b <= v(n) and v(n) <= b = by(L.real_abs_bounds, ab)
        m: (v(n) in real_closed_interval(-b, b)) == (-b <= v(n) and v(n) <= b) = L.in_real_closed_interval
        inn: v(n) in real_closed_interval(-b, b) = by(auto, m, bb)
    comp: real_compact(real_closed_interval(-b, b)) = L.real_compact_interval
    all_: all(v(n) in real_closed_interval(-b, b) for n in nat) = auto(inn)
    sub = L.real_compact_subsequence(comp, all_)
    l, hl = choose(sub)
    ex: any((all(implies(m < n, s(m) < s(n)) for m in nat for n in nat)) and tendsto_real(lambda n: v(s(n)), l, sequentially) for s in Fn[nat, nat]) = L.conjD2(hl)
    s, hs = choose(ex)
    q: any(all(implies(m < n, s(m) < s(n)) for m in nat for n in nat) and tendsto_real(lambda n: v(s(n)), l2, sequentially) for l2 in real) = by(hs, witness=l)
    return by(q, witness=s)


@theorem(theory="hilbert_spaces")
def hilbert_strict_ge(s: "nat ⇒ nat", n: nat):
    inc = given(all(implies(i < j, s(i) < s(j)) for i in nat for j in nat))
    show(n <= s(n))
    match n:
        case 0:
            return by(arith)
        case Suc(k):
            ih: k <= s(k) = hilbert_strict_ge(s, k)
            lt: k < k + 1 = by(arith)
            st: s(k) < s(k + 1) = by(inc, lt)
            return by(arith, ih, st)


@theorem(theory="hilbert_spaces")
def hilbert_diagonal(A: "nat ⇒ nat ⇒ real", M: "nat ⇒ real"):
    """Countably many bounded sequences converge along one subsequence."""
    bd = given(all(abs(A(k, n)) <= M(k) for k in nat for n in nat))
    show(any(all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and all(any(tendsto_real(lambda n: A(k, r(n)), l, sequentially) for l in real) for k in nat) for r in Fn[nat, nat]))
    for k in nat:
        for t in Fn[nat, nat]:
            v = Fn[nat, real](lambda n: A(k, t(n)))
            for n in nat:
                e: v(n) == A(k, t(n)) = auto
                b1: abs(A(k, t(n))) <= M(k) = bd
                b2: abs(v(n)) <= M(k) = by(e, b1)
            ba: all(abs(v(n)) <= M(k) for n in nat) = auto(b2)
            ex: any(any(all(implies(m < n, s(m) < s(n)) for m in nat for n in nat) and tendsto_real(lambda n: v(s(n)), l, sequentially) for l in real) for s in Fn[nat, nat]) = hilbert_bounded_subseq(v, M(k), ba)
            ex2: any(any(all(implies(m < n, s(m) < s(n)) for m in nat for n in nat) and tendsto_real(lambda n: A(k, t(s(n))), l, sequentially) for l in real) for s in Fn[nat, nat]) = by(auto, ex)
    a1: all(any(any(all(implies(m < n, s(m) < s(n)) for m in nat for n in nat) and tendsto_real(lambda n: A(k, t(s(n))), l, sequentially) for l in real) for s in Fn[nat, nat]) for k in nat for t in Fn[nat, nat]) = auto(ex2)
    for k in nat:
        row: all(any(any(all(implies(m < n, s(m) < s(n)) for m in nat for n in nat) and tendsto_real(lambda n: A(k, t(s(n))), l, sequentially) for l in real) for s in Fn[nat, nat]) for t in Fn[nat, nat]) = auto(a1)
        sk1: any(all(any(all(implies(m < n, S1(t)(m) < S1(t)(n)) for m in nat for n in nat) and tendsto_real(lambda n: A(k, t(S1(t)(n))), l, sequentially) for l in real) for t in Fn[nat, nat]) for S1 in Fn[Fn[nat, nat], Fn[nat, nat]]) = by(L.skolem_thm, row)
    rows: all(any(all(any(all(implies(m < n, S1(t)(m) < S1(t)(n)) for m in nat for n in nat) and tendsto_real(lambda n: A(k, t(S1(t)(n))), l, sequentially) for l in real) for t in Fn[nat, nat]) for S1 in Fn[Fn[nat, nat], Fn[nat, nat]]) for k in nat) = auto(sk1)
    sk2: any(all(all(any(all(implies(m < n, S(k, t)(m) < S(k, t)(n)) for m in nat for n in nat) and tendsto_real(lambda n: A(k, t(S(k, t)(n))), l, sequentially) for l in real) for t in Fn[nat, nat]) for k in nat) for S in Fn[nat, Fn[nat, nat], Fn[nat, nat]]) = by(L.skolem_thm, rows)
    S, hS = choose(sk2)
    idf = Fn[nat, nat](lambda n: n)
    g = Fn[nat, Fn[nat, nat], nat, nat](lambda k, t, n: t(S(k + 1, t)(n)))
    T = Fn[nat, nat, nat](lambda k: hilbert_iter(g, S(0, idf), k))
    d = Fn[nat, nat, nat](lambda k: S(k + 1, T(k)))
    for k in nat:
        e1: hilbert_iter(g, S(0, idf), Suc(k)) == g(k, hilbert_iter(g, S(0, idf), k)) = L.hilbert_iter_def_2
        sj: Suc(k) == k + 1 = by(arith)
        e2: T(k + 1) == g(k, T(k)) = by(sj, e1)
        for n in nat:
            h1: T(k + 1)(n) == g(k, T(k))(n) = by(e2)
            h2: g(k, T(k))(n) == T(k)(d(k)(n)) = auto
            st: T(k + 1)(n) == T(k)(d(k)(n)) = by(h1, h2)
        row = hS(k + 1, T(k))
        l, hl = choose(row)
        inc_d: all(implies(m < n, d(k)(m) < d(k)(n)) for m in nat for n in nat) = auto(hl)
    sts: all(T(k + 1)(n) == T(k)(d(k)(n)) for k in nat for n in nat) = auto(st)
    incs: all(implies(m < n, d(k)(m) < d(k)(n)) for k in nat for m in nat for n in nat) = auto(inc_d)
    e0: hilbert_iter(g, S(0, idf), 0) == S(0, idf) = L.hilbert_iter_def_1
    t0: T(0) == S(0, idf) = by(e0)
    l0, hl0 = choose(hS(0, idf))
    ic: all(implies(m < n, S(0, idf)(m) < S(0, idf)(n)) for m in nat for n in nat) = auto(hl0)
    inc0: all(implies(m < n, T(0)(m) < T(0)(n)) for m in nat for n in nat) = by(t0, ic)
    for k in nat:
        incT: all(implies(m < n, T(k)(m) < T(k)(n)) for m in nat for n in nat) = hilbert_tower_inc(T, d, k, inc0, sts, incs)
    r = Fn[nat, nat](lambda n: T(n)(n))
    for n in nat:
        a1: T(n + 1)(n + 1) == T(n)(d(n)(n + 1)) = sts
        dn: all(implies(i < j, d(n)(i) < d(n)(j)) for i in nat for j in nat) = by(incs(n))
        ge: n + 1 <= d(n)(n + 1) = hilbert_strict_ge(d(n), n + 1, dn)
        lt: n < d(n)(n + 1) = by(arith, ge)
        mono: T(n)(n) < T(n)(d(n)(n + 1)) = by(incT(n), lt)
        up: r(n) < r(n + 1) = by(mono, a1)
    ups: all(r(n) < r(n + 1) for n in nat) = auto(up)
    incr: all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) = hilbert_strict_of_steps(r, ups)
    for k in nat:
        has: any(tendsto_real(lambda n: A(k, T(k)(n)), l, sequentially) for l in real) = hilbert_tower_row(hS, t0, sts, A=A, T=T, S=S, k=k)
        l, hl = choose(has)
        later: all(implies(k <= n, any(n <= w and T(n)(n) == T(k)(w) for w in nat)) for n in nat) = hilbert_tower_diag(T, d, k, sts, incs)
        cv: tendsto_real(lambda n: A(k, r(n)), l, sequentially) = hilbert_tower_limit(hl, later, A=A, T=T, k=k, l=l)
        res: any(tendsto_real(lambda n: A(k, r(n)), l, sequentially) for l in real) = by(cv, witness=l)
    lims: all(any(tendsto_real(lambda n: A(k, r(n)), l, sequentially) for l in real) for k in nat) = auto(res)
    return by(L.conjI(incr, lims), witness=r)


@theorem(theory="hilbert_spaces")
def hilbert_strict_of_steps(r: "nat ⇒ nat"):
    up = given(all(r(n) < r(n + 1) for n in nat))
    show(all(implies(i < j, r(i) < r(j)) for i in nat for j in nat))
    for k in nat:
        a: r(k) < r(k + 1) = up
        sk: k + 1 == Suc(k) = by(arith)
        b: r(k) < r(Suc(k)) = by(sk, a)
    all_: all(r(k) < r(Suc(k)) for k in nat) = auto(b)
    return hilbert_nat_strict_copy(r, all_)


@theorem(theory="hilbert_spaces")
def hilbert_nat_strict_copy(r: "nat ⇒ nat"):
    up = given(all(r(k) < r(Suc(k)) for k in nat))
    show(all(implies(i < j, r(i) < r(j)) for i in nat for j in nat))
    return L.banach_nat_strict(up)


@theorem(theory="hilbert_spaces")
def hilbert_tower_inc(T: "nat ⇒ nat ⇒ nat", d: "nat ⇒ nat ⇒ nat", k: nat):
    """Along a tower of subsequences each level is increasing."""
    inc0, st, incs = given(all(implies(m < n, T(0)(m) < T(0)(n)) for m in nat for n in nat),
                           all(T(j + 1)(n) == T(j)(d(j)(n)) for j in nat for n in nat),
                           all(implies(m < n, d(j)(m) < d(j)(n)) for j in nat for m in nat for n in nat))
    show(all(implies(m < n, T(k)(m) < T(k)(n)) for m in nat for n in nat))
    match k:
        case 0:
            return auto(inc0)
        case Suc(j):
            ih: all(implies(m < n, T(j)(m) < T(j)(n)) for m in nat for n in nat) = hilbert_tower_inc(T, d, j)
            sj: Suc(j) == j + 1 = by(arith)
            for m in nat:
                for n in nat:
                    if m < n:
                        mn: m < n
                        a: d(j)(m) < d(j)(n) = by(incs, mn)
                        b: T(j)(d(j)(m)) < T(j)(d(j)(n)) = by(ih, a)
                        e1: T(j + 1)(m) == T(j)(d(j)(m)) = st
                        e2: T(j + 1)(n) == T(j)(d(j)(n)) = st
                        c: T(j + 1)(m) < T(j + 1)(n) = by(b, e1, e2)
            return auto(c)


@theorem(theory="hilbert_spaces")
def hilbert_tower_later(T: "nat ⇒ nat ⇒ nat", d: "nat ⇒ nat ⇒ nat", k: nat, j: nat, n: nat):
    """A later level picks its terms further on in an earlier level."""
    st, incs = given(all(T(i + 1)(m) == T(i)(d(i)(m)) for i in nat for m in nat),
                     all(implies(a1 < b1, d(i)(a1) < d(i)(b1)) for i in nat for a1 in nat for b1 in nat))
    show(any(n <= w and T(k + j)(n) == T(k)(w) for w in nat))
    match j:
        case 0:
            e: k + 0 == k = by(arith)
            a: n <= n = by(arith)
            b: T(k + 0)(n) == T(k)(n) = by(e)
            return by(L.conjI(a, b), witness=n)
        case Suc(i):
            sj: k + (i + 1) == k + i + 1 = by(arith)
            e1: T(k + i + 1)(n) == T(k + i)(d(k + i)(n)) = st
            dn: all(implies(a1 < b1, d(k + i)(a1) < d(k + i)(b1)) for a1 in nat for b1 in nat) = by(incs(k + i))
            ge: n <= d(k + i)(n) = hilbert_strict_ge(d(k + i), n, dn)
            ih: any(d(k + i)(n) <= w and T(k + i)(d(k + i)(n)) == T(k)(w) for w in nat) = hilbert_tower_later(T, d, k, i, d(k + i)(n))
            w, hw = choose(ih)
            a: n <= w = by(arith, ge, L.conjD1(hw))
            e2: T(k + i)(d(k + i)(n)) == T(k)(w) = L.conjD2(hw)
            b: T(k + (i + 1))(n) == T(k)(w) = by(sj, e1, e2)
            return by(L.conjI(a, b), witness=w)


@theorem(theory="hilbert_spaces")
def hilbert_tower_diag(T: "nat ⇒ nat ⇒ nat", d: "nat ⇒ nat ⇒ nat", k: nat):
    st, incs = given(all(T(i + 1)(m) == T(i)(d(i)(m)) for i in nat for m in nat),
                     all(implies(a1 < b1, d(i)(a1) < d(i)(b1)) for i in nat for a1 in nat for b1 in nat))
    show(all(implies(k <= n, any(n <= w and T(n)(n) == T(k)(w) for w in nat)) for n in nat))
    for n in nat:
        if k <= n:
            kn: k <= n
            e: k + (n - k) == n = by(arith, kn)
            a: any(n <= w and T(k + (n - k))(n) == T(k)(w) for w in nat) = hilbert_tower_later(st, incs, T=T, d=d, k=k, j=n - k, n=n)
            res: any(n <= w and T(n)(n) == T(k)(w) for w in nat) = by(e, a)
    return auto(res)


@theorem(theory="hilbert_spaces")
def hilbert_tower_row(A: "nat ⇒ nat ⇒ real", T: "nat ⇒ nat ⇒ nat", S: "nat ⇒ (nat ⇒ nat) ⇒ nat ⇒ nat", k: nat):
    hS, t0, st = given(all(any(all(implies(m < n, S(j, t)(m) < S(j, t)(n)) for m in nat for n in nat) and tendsto_real(lambda n: A(j, t(S(j, t)(n))), l, sequentially) for l in real) for j in nat for t in Fn[nat, nat]),
                       T(0) == S(0, lambda n: n),
                       all(T(j + 1)(n) == T(j)(S(j + 1, T(j))(n)) for j in nat for n in nat))
    show(any(tendsto_real(lambda n: A(k, T(k)(n)), l, sequentially) for l in real))
    match k:
        case 0:
            l, hl = choose(hS(0, lambda n: n))
            lim: tendsto_real(lambda n: A(0, S(0, lambda n: n)(n)), l, sequentially) = L.conjD2(hl)
            for n in nat:
                e: A(0, T(0)(n)) == A(0, S(0, lambda n: n)(n)) = by(auto, t0)
            fe: Fn[nat, real](lambda n: A(0, T(0)(n))) == Fn[nat, real](lambda n: A(0, S(0, lambda n: n)(n))) = L.extension(e)
            c: tendsto_real(lambda n: A(0, T(0)(n)), l, sequentially) = by(fe, lim)
            return by(c, witness=l)
        case Suc(j):
            sj: Suc(j) == j + 1 = by(arith)
            l, hl = choose(hS(j + 1, T(j)))
            lim: tendsto_real(lambda n: A(j + 1, T(j)(S(j + 1, T(j))(n))), l, sequentially) = L.conjD2(hl)
            for n in nat:
                q: T(j + 1)(n) == T(j)(S(j + 1, T(j))(n)) = st
                e: A(j + 1, T(j + 1)(n)) == A(j + 1, T(j)(S(j + 1, T(j))(n))) = by(q)
            fe: Fn[nat, real](lambda n: A(j + 1, T(j + 1)(n))) == Fn[nat, real](lambda n: A(j + 1, T(j)(S(j + 1, T(j))(n)))) = L.extension(e)
            c: tendsto_real(lambda n: A(j + 1, T(j + 1)(n)), l, sequentially) = by(fe, lim)
            res: any(tendsto_real(lambda n: A(j + 1, T(j + 1)(n)), l2, sequentially) for l2 in real) = by(c, witness=l)
            return by(sj, res)


@theorem(theory="hilbert_spaces")
def hilbert_tower_limit(A: "nat ⇒ nat ⇒ real", T: "nat ⇒ nat ⇒ nat", k: nat, l: real):
    lim, later = given(tendsto_real(lambda n: A(k, T(k)(n)), l, sequentially),
                       all(implies(k <= n, any(n <= w and T(n)(n) == T(k)(w) for w in nat)) for n in nat))
    show(tendsto_real(lambda n: A(k, T(n)(n)), l, sequentially))
    q: all(implies(0 < e, any(all(implies(N <= n, abs(A(k, T(k)(n)) - l) < e) for n in nat) for N in nat)) for e in real) = by(L.reallim_sequentially, lim)
    for e in real:
        if 0 < e:
            ep: 0 < e
            N, hN = choose(q(e, ep))
            for n in nat:
                if N + k <= n:
                    big: N + k <= n
                    kn: k <= n = by(arith, big)
                    w, hw = choose(later(n, kn))
                    nw: N <= w = by(arith, big, L.conjD1(hw))
                    a: abs(A(k, T(k)(w)) - l) < e = by(hN(w), nw)
                    eq: T(n)(n) == T(k)(w) = L.conjD2(hw)
                    b: abs(A(k, T(n)(n)) - l) < e = by(eq, a)
            ex: any(all(implies(M <= n, abs(A(k, T(n)(n)) - l) < e) for n in nat) for M in nat) = by(b, witness=N + k)
    all_: all(implies(0 < e, any(all(implies(M <= n, abs(A(k, T(n)(n)) - l) < e) for n in nat) for M in nat)) for e in real) = auto(ex)
    return by(L.reallim_sequentially, all_)


# --- weak compactness -----------------------------------------------------------------------------


@theorem(theory="hilbert_spaces")
def hilbert_pair_bound(H: "('a set, 'a ⇒ 'a ⇒ real) prod", v: a, y: a, B: real):
    h, hv, hy, le = given(is_semi_ispace(H), v in iset(H), y in iset(H), nnorm(inner_nspace(H), v) <= B)
    show(abs(inner(H, v, y)) <= B * nnorm(inner_nspace(H), y))
    cs = inner_cauchy_schwarz(h, hv, hy)
    ny = hilbert_norm_nonneg(h, hy)
    g: 0 <= B - nnorm(inner_nspace(H), v) = linarith(le)
    m: 0 <= (B - nnorm(inner_nspace(H), v)) * nnorm(inner_nspace(H), y) = L.real_le_mul(g, ny)
    f: (B - nnorm(inner_nspace(H), v)) * nnorm(inner_nspace(H), y) == B * nnorm(inner_nspace(H), y) - nnorm(inner_nspace(H), v) * nnorm(inner_nspace(H), y) = ring
    return by(linarith, cs, m, f)


@theorem(theory="hilbert_spaces")
def hilbert_conv_closed(H: "('a set, 'a ⇒ 'a ⇒ real) prod", v: "nat ⇒ 'a", B: real):
    """The vectors whose inner products with a bounded sequence converge form a closed set."""
    hh, vm, bd = given(is_semi_hilbert(H), all(v(n) in iset(H) for n in nat), all(nnorm(inner_nspace(H), v(n)) <= B for n in nat))
    show(nclosed(inner_nspace(H), {y for y in ha if y in iset(H) and any(tendsto_real(lambda n: inner(H, v(n), y), c, sequentially) for c in real)}))
    d = L.is_semi_hilbert_def(hh)
    h: is_semi_ispace(H) = L.conjD1(d)
    V = inner_nspace(H)
    sv: is_semi_nspace(V) = is_semi_nspace_inner_nspace(h)
    ns = hilbert_nset(H)
    S = {y for y in ha if y in iset(H) and any(tendsto_real(lambda n: inner(H, v(n), y), c, sequentially) for c in real)}
    for y in ha:
        m: (y in S) == ((y in iset(H)) and any(tendsto_real(lambda n: inner(H, v(n), y), c, sequentially) for c in real)) = L.member_collect
        if y in S:
            yc: y in S
            yv: y in nset(V) = by(auto, m, yc, ns)
    sub: all(implies(y in S, y in nset(V)) for y in ha) = auto(yv)
    csub: S <= nset(V) = by(L.subset_def, sub)
    B0: 0 <= B = hilbert_bound_nonneg(h, vm, bd)
    for u in hseqs:
        for l in ha:
            if all(u(n) in S for n in nat):
                us: all(u(n) in S for n in nat)
                if l in nset(V):
                    lv: l in nset(V)
                    if nlimit(V, u, l, sequentially):
                        nl: nlimit(V, u, l, sequentially)
                        li: l in iset(H) = by(ns, lv)
                        for n in nat:
                            m: (u(n) in S) == ((u(n) in iset(H)) and any(tendsto_real(lambda k: inner(H, v(k), u(n)), c, sequentially) for c in real)) = L.member_collect
                            both: (u(n) in iset(H)) and any(tendsto_real(lambda k: inner(H, v(k), u(n)), c, sequentially) for c in real) = by(auto, m, us)
                            ui: u(n) in iset(H) = L.conjD1(both)
                            uc: any(tendsto_real(lambda k: inner(H, v(k), u(n)), c, sequentially) for c in real) = L.conjD2(both)
                            uv: u(n) in nset(V) = by(ns, ui)
                        ua: all(u(n) in nset(V) for n in nat) = auto(uv)
                        near = L.banach_nlimit_sequentially(sv, ua, lv)
                        nb: all(implies(0 < e, any(all(implies(N <= n, nnorm(V, u(n) - l) < e) for n in nat) for N in nat)) for e in real) = by(near, nl)
                        w = Fn[nat, real](lambda k: inner(H, v(k), l))
                        for e in real:
                            if 0 < e:
                                ep: 0 < e
                                Bp: 0 < B + 1 = linarith(B0)
                                Bne: ~(B + 1 == 0) = linarith(Bp)
                                i = real_inverse(B + 1)
                                ip: 0 < i = L.real_lt_inv(Bp)
                                one: i * (B + 1) == 1 = L.real_mul_linv(Bne)
                                dp: 0 < e * i / 4 = by(linarith, L.real_lt_mul(ep, ip))
                                N0, hN0 = choose(nb(e * i / 4, dp))
                                rf: N0 <= N0 = by(arith)
                                close: nnorm(V, u(N0) - l) < e * i / 4 = by(hN0(N0), rf)
                                c, hc = choose(uc(N0))
                                q: all(implies(0 < e2, any(all(implies(M <= k, abs(inner(H, v(k), u(N0)) - c) < e2) for k in nat) for M in nat)) for e2 in real) = by(L.reallim_sequentially, hc)
                                e4: 0 < e / 8 = linarith(ep)
                                M, hM = choose(q(e / 8, e4))
                                dl: l - u(N0) in iset(H) = hilbert_sub_in(h, li, ui)
                                lv2: nnorm(V, l - u(N0)) == nnorm(V, u(N0) - l) = L.vs_norm_swap(sv, lv, uv)
                                small: B * nnorm(V, l - u(N0)) <= e / 4 = hilbert_small_product(h, B0, hilbert_norm_nonneg(h, dl), ep, ip, one, lv2, close)
                                for k in nat:
                                    if M <= k:
                                        mk: M <= k
                                        vk: v(k) in iset(H) = vm
                                        pb: abs(inner(H, v(k), l - u(N0))) <= B * nnorm(V, l - u(N0)) = hilbert_pair_bound(h, vk, dl, bd(k))
                                        sr: inner(H, v(k), l - u(N0)) == inner(H, v(k), l) - inner(H, v(k), u(N0)) = inner_sub_right(h, li, ui, vk)
                                        at: abs(inner(H, v(k), u(N0)) - c) < e / 8 = by(hM(k), mk)
                                        near_c: abs(inner(H, v(k), l) - c) <= e / 4 + e / 8 = hilbert_three(pb, sr, at, small)
                                for k in nat:
                                    for j in nat:
                                        if M <= k:
                                            mk: M <= k
                                            if M <= j:
                                                mj: M <= j
                                                a1: abs(inner(H, v(k), l) - c) <= e / 4 + e / 8 = by(near_c(k), mk)
                                                a2: abs(inner(H, v(j), l) - c) <= e / 4 + e / 8 = by(near_c(j), mj)
                                                diff_: nnorm(real_line, w(k) - w(j)) < e = hilbert_real_close(ep, a1, a2, x=w(k), y=w(j), c=c, e=e)
                                ex: any(all(all(implies(M <= k, implies(M <= j, nnorm(real_line, w(k) - w(j)) < e)) for j in nat) for k in nat) for M in nat) = by(diff_, witness=M)
                        cau2: all(implies(0 < e, any(all(all(implies(M <= k, implies(M <= j, nnorm(real_line, w(k) - w(j)) < e)) for j in nat) for k in nat) for M in nat)) for e in real) = auto(ex)
                        for k in nat:
                            m1: w(k) in nset(real_line) = hilbert_real_line_all(w(k))
                        ma: all(w(k) in nset(real_line) for k in nat) = auto(m1)
                        cau: ncauchy(real_line, w) = by(L.ncauchy_def, L.conjI(ma, cau2))
                        lim: any(tendsto_real(w, c, sequentially) for c in real) = hilbert_real_complete(cau)
                        mm: (l in S) == ((l in iset(H)) and any(tendsto_real(lambda n: inner(H, v(n), l), c, sequentially) for c in real)) = L.member_collect
                        res: l in S = by(auto, mm, li, lim)
    cl: all(implies(all(u(n) in S for n in nat), implies(l in nset(V), implies(nlimit(V, u, l, sequentially), l in S))) for u in hseqs for l in ha) = auto(res)
    return by(L.nclosed_def, L.conjI(csub, cl))


@theorem(theory="hilbert_spaces")
def hilbert_bound_nonneg(H: "('a set, 'a ⇒ 'a ⇒ real) prod", v: "nat ⇒ 'a", B: real):
    h, vm, bd = given(is_semi_ispace(H), all(v(n) in iset(H) for n in nat), all(nnorm(inner_nspace(H), v(n)) <= B for n in nat))
    show(0 <= B)
    a: v(0) in iset(H) = vm
    b: nnorm(inner_nspace(H), v(0)) <= B = bd
    c = hilbert_norm_nonneg(h, a)
    return by(linarith, b, c)


@theorem(theory="hilbert_spaces")
def hilbert_small_product(H: "('a set, 'a ⇒ 'a ⇒ real) prod", B: real, n: real, e: real, i: real, m: real):
    h, B0, n0, ep, ip, one, eq, close = given(is_semi_ispace(H), 0 <= B, 0 <= n, 0 < e, 0 < i, i * (B + 1) == 1, n == m, m < e * i / 4)
    show(B * n <= e / 4)
    lt: n <= e * i / 4 = linarith(eq, close)
    g: 0 <= e * i / 4 - n = linarith(lt)
    a: 0 <= B * (e * i / 4 - n) = L.real_le_mul(B0, g)
    f: B * (e * i / 4 - n) == B * (e * i / 4) - B * n = ring
    ei: 0 <= e * i = L.real_le_mul(L.real_lt_imp_le(ep), L.real_lt_imp_le(ip))
    k: B * (e * i / 4) == e * (i * (B + 1)) / 4 - e * i / 4 = ring
    k2: e * (i * (B + 1)) / 4 == e * 1 / 4 = by(one)
    k3: e * 1 / 4 == e / 4 = ring
    return by(linarith, a, f, k, k2, k3, ei)


@theorem(theory="hilbert_spaces")
def hilbert_three(p: real, q: real, c: real, x: real, y: real, z: real, b: real, d: real):
    pb, sr, at, small = given(abs(p) <= x, p == y - q, abs(q - c) < d, x <= b)
    show(abs(y - c) <= b + d)
    a1: -x <= p and p <= x = by(L.real_abs_bounds, pb)
    a2: -d < q - c and q - c < d = by(L.real_abs_lt, at)
    u: y - c <= b + d = by(linarith, a1, a2, sr, small)
    l: -(b + d) <= y - c = by(linarith, a1, a2, sr, small)
    return by(L.real_abs_bounds, l, u)


@theorem(theory="hilbert_spaces")
def hilbert_real_close(x: real, y: real, c: real, e: real):
    ep, a1, a2 = given(0 < e, abs(x - c) <= e / 4 + e / 8, abs(y - c) <= e / 4 + e / 8)
    show(nnorm(real_line, x - y) < e)
    b1: -(e / 4 + e / 8) <= x - c and x - c <= e / 4 + e / 8 = by(L.real_abs_bounds, a1)
    b2: -(e / 4 + e / 8) <= y - c and y - c <= e / 4 + e / 8 = by(L.real_abs_bounds, a2)
    u: x - y < e = by(linarith, b1, b2, ep)
    l: -e < x - y = by(linarith, b1, b2, ep)
    ab: abs(x - y) < e = by(L.real_abs_lt, l, u)
    r: nnorm(real_line, x - y) == abs(x - y) = L.rl_norm
    return by(r, ab)


@theorem(theory="hilbert_spaces")
def hilbert_conv_everywhere(H: "('a set, 'a ⇒ 'a ⇒ real) prod", v: "nat ⇒ 'a", B: real, y: a):
    """If the inner products of a bounded sequence with each of its own terms converge, then those
    with every vector converge."""
    hh, vm, bd, own, hy = given(is_semi_hilbert(H), all(v(n) in iset(H) for n in nat), all(nnorm(inner_nspace(H), v(n)) <= B for n in nat),
                                all(any(tendsto_real(lambda n: inner(H, v(n), v(m)), c, sequentially) for c in real) for m in nat), y in iset(H))
    show(any(tendsto_real(lambda n: inner(H, v(n), y), c, sequentially) for c in real))
    d = L.is_semi_hilbert_def(hh)
    h: is_semi_ispace(H) = L.conjD1(d)
    bn: is_semi_banach(inner_nspace(H)) = L.conjD2(d)
    V = inner_nspace(H)
    ns = hilbert_nset(H)
    S = {y for y in ha if y in iset(H) and any(tendsto_real(lambda n: inner(H, v(n), y), c, sequentially) for c in real)}
    closed: nclosed(V, S) = hilbert_conv_closed(hh, vm, bd)
    comp: ncomplete_in(V, S) = ncomplete_of_nclosed(bn, closed)
    for z in ha:
        m: (z in S) == ((z in iset(H)) and any(tendsto_real(lambda n: inner(H, v(n), z), c, sequentially) for c in real)) = L.member_collect
        if z in S:
            zc: z in S
            zi: z in iset(H) = by(auto, m, zc)
    sub: all(implies(z in S, z in iset(H)) for z in ha) = auto(zi)
    for k in nat:
        a1: v(k) in iset(H) = vm
        a2: any(tendsto_real(lambda n: inner(H, v(n), v(k)), c, sequentially) for c in real) = own
        m1: (v(k) in S) == ((v(k) in iset(H)) and any(tendsto_real(lambda n: inner(H, v(n), v(k)), c, sequentially) for c in real)) = L.member_collect
        ins: v(k) in S = by(auto, m1, a1, a2)
    ne: any(z in S for z in ha) = by(ins(0), witness=v(0))
    for z in ha:
        for w in ha:
            mz: (z in S) == ((z in iset(H)) and any(tendsto_real(lambda n: inner(H, v(n), z), c, sequentially) for c in real)) = L.member_collect
            mw: (w in S) == ((w in iset(H)) and any(tendsto_real(lambda n: inner(H, v(n), w), c, sequentially) for c in real)) = L.member_collect
            if z in S:
                zs: z in S
                if w in S:
                    ws: w in S
                    zp: (z in iset(H)) and any(tendsto_real(lambda n: inner(H, v(n), z), c, sequentially) for c in real) = by(auto, mz, zs)
                    wp: (w in iset(H)) and any(tendsto_real(lambda n: inner(H, v(n), w), c, sequentially) for c in real) = by(auto, mw, ws)
                    zi2: z in iset(H) = L.conjD1(zp)
                    wi2: w in iset(H) = L.conjD1(wp)
                    sm: z + w in iset(H) = hilbert_add_in(h, zi2, wi2)
                    c1, h1 = choose(L.conjD2(zp))
                    c2, h2 = choose(L.conjD2(wp))
                    t: tendsto_real(lambda n: inner(H, v(n), z) + inner(H, v(n), w), c1 + c2, sequentially) = L.reallim_add(h1, h2)
                    for n in nat:
                        e: inner(H, v(n), z + w) == inner(H, v(n), z) + inner(H, v(n), w) = inner_add_right(h, zi2, wi2, vm(n))
                    fe: Fn[nat, real](lambda n: inner(H, v(n), z + w)) == Fn[nat, real](lambda n: inner(H, v(n), z) + inner(H, v(n), w)) = L.extension(e)
                    t2: tendsto_real(lambda n: inner(H, v(n), z + w), c1 + c2, sequentially) = by(fe, t)
                    ex: any(tendsto_real(lambda n: inner(H, v(n), z + w), c, sequentially) for c in real) = by(t2, witness=c1 + c2)
                    mm: (z + w in S) == ((z + w in iset(H)) and any(tendsto_real(lambda n: inner(H, v(n), z + w), c, sequentially) for c in real)) = L.member_collect
                    adm: z + w in S = by(auto, mm, sm, ex)
        for s in real:
            mz: (z in S) == ((z in iset(H)) and any(tendsto_real(lambda n: inner(H, v(n), z), c, sequentially) for c in real)) = L.member_collect
            if z in S:
                zs: z in S
                zp: (z in iset(H)) and any(tendsto_real(lambda n: inner(H, v(n), z), c, sequentially) for c in real) = by(auto, mz, zs)
                zi2: z in iset(H) = L.conjD1(zp)
                si: scale(s, z) in iset(H) = hilbert_scale_in(h, zi2)
                c1, h1 = choose(L.conjD2(zp))
                t: tendsto_real(lambda n: s * inner(H, v(n), z), s * c1, sequentially) = L.reallim_lmul(h1)
                for n in nat:
                    e: inner(H, v(n), scale(s, z)) == s * inner(H, v(n), z) = inner_scale_right(h, vm(n), zi2)
                fe: Fn[nat, real](lambda n: inner(H, v(n), scale(s, z))) == Fn[nat, real](lambda n: s * inner(H, v(n), z)) = L.extension(e)
                t2: tendsto_real(lambda n: inner(H, v(n), scale(s, z)), s * c1, sequentially) = by(fe, t)
                ex: any(tendsto_real(lambda n: inner(H, v(n), scale(s, z)), c, sequentially) for c in real) = by(t2, witness=s * c1)
                mm: (scale(s, z) in S) == ((scale(s, z) in iset(H)) and any(tendsto_real(lambda n: inner(H, v(n), scale(s, z)), c, sequentially) for c in real)) = L.member_collect
                scm: scale(s, z) in S = by(auto, mm, si, ex)
    addc: all(implies(z in S, implies(w in S, z + w in S)) for z in ha for w in ha) = auto(adm)
    scl: all(implies(z in S, scale(s, z) in S) for s in real for z in ha) = auto(scm)
    cv: vec_convex(S) = hilbert_subspace_convex(addc, scl)
    p, hp = choose(hilbert_projection(h, sub, cv, comp, ne, hy))
    pc: p in S = L.conjD1(hp)
    obt: all(implies(z in S, inner(H, y - p, z - p) <= 0) for z in ha) = L.conjD2(L.conjD2(hp))
    mp: (p in S) == ((p in iset(H)) and any(tendsto_real(lambda n: inner(H, v(n), p), c, sequentially) for c in real)) = L.member_collect
    pp: (p in iset(H)) and any(tendsto_real(lambda n: inner(H, v(n), p), c, sequentially) for c in real) = by(auto, mp, pc)
    pi: p in iset(H) = L.conjD1(pp)
    c0, h0 = choose(L.conjD2(pp))
    dp: y - p in iset(H) = hilbert_sub_in(h, hy, pi)
    for n in nat:
        vn: v(n) in iset(H) = vm
        ins2: v(n) in S = ins
        o: inner(H, y - p, v(n)) == 0 = hilbert_proj_orthogonal(h, sub, addc, scl, hy, pc, ins2, obt)
        cm: inner(H, v(n), y - p) == inner(H, y - p, v(n)) = inner_comm(h, vn, dp)
        sr: inner(H, v(n), y - p) == inner(H, v(n), y) - inner(H, v(n), p) = inner_sub_right(h, hy, pi, vn)
        e: inner(H, v(n), y) == inner(H, v(n), p) = by(linarith, o, cm, sr)
    fe: Fn[nat, real](lambda n: inner(H, v(n), y)) == Fn[nat, real](lambda n: inner(H, v(n), p)) = L.extension(e)
    t2: tendsto_real(lambda n: inner(H, v(n), y), c0, sequentially) = by(fe, h0)
    return by(t2, witness=c0)


@theorem(theory="hilbert_spaces")
def hilbert_subspace_convex(S: Set[a]):
    """A set closed under sums and scalar multiples is convex."""
    addc, scl = given(all(implies(z in S, implies(w in S, z + w in S)) for z in ha for w in ha),
                      all(implies(z in S, scale(s, z) in S) for s in real for z in ha))
    show(vec_convex(S))
    for x in ha:
        for y in ha:
            for s in real:
                if x in S:
                    xs: x in S
                    if y in S:
                        ys: y in S
                        a1: scale(s, x) in S = by(scl, xs)
                        a2: scale(1 - s, y) in S = by(scl, ys)
                        c: scale(s, x) + scale(1 - s, y) in S = by(addc, a1, a2)
    all_: all(implies(x in S, implies(y in S, implies(0 <= s, implies(s <= 1, scale(s, x) + scale(1 - s, y) in S)))) for x in ha for y in ha for s in real) = auto(c)
    return by(L.vec_convex_def, all_)


@theorem(theory="hilbert_spaces")
def weak_compact(H: "('a set, 'a ⇒ 'a ⇒ real) prod", u: "nat ⇒ 'a", B: real):
    """A bounded sequence in a Hilbert space has a weakly convergent subsequence."""
    hh, um, bd = given(is_semi_hilbert(H), all(u(n) in iset(H) for n in nat), all(nnorm(inner_nspace(H), u(n)) <= B for n in nat))
    show(any(any(all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and weak_limit(H, lambda n: u(r(n)), l, sequentially) for l in ha) for r in Fn[nat, nat]))
    d = L.is_semi_hilbert_def(hh)
    h: is_semi_ispace(H) = L.conjD1(d)
    V = inner_nspace(H)
    sv: is_semi_nspace(V) = is_semi_nspace_inner_nspace(h)
    ns = hilbert_nset(H)
    B0: 0 <= B = hilbert_bound_nonneg(h, um, bd)
    A = Fn[nat, nat, real](lambda k, n: inner(H, u(n), u(k)))
    for k in nat:
        for n in nat:
            un: u(n) in iset(H) = um
            uk: u(k) in iset(H) = um
            pb = hilbert_pair_bound(h, un, uk, bd(n))
            g: 0 <= B - nnorm(V, u(k)) = linarith(bd(k))
            m: 0 <= B * (B - nnorm(V, u(k))) = L.real_le_mul(B0, g)
            f: B * (B - nnorm(V, u(k))) == B * B - B * nnorm(V, u(k)) = ring
            le: abs(inner(H, u(n), u(k))) <= B * B = by(linarith, pb, m, f)
    abd: all(abs(A(k, n)) <= B * B for k in nat for n in nat) = auto(le)
    Mf = Fn[nat, real](lambda k: B * B)
    abd2: all(abs(A(k, n)) <= Mf(k) for k in nat for n in nat) = auto(abd)
    r, hr = choose(hilbert_diagonal(A, Mf, abd2))
    inc: all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) = L.conjD1(hr)
    cvg: all(any(tendsto_real(lambda n: A(k, r(n)), l, sequentially) for l in real) for k in nat) = L.conjD2(hr)
    v = Fn[nat, a](lambda n: u(r(n)))
    for n in nat:
        a1: v(n) in iset(H) = um
        a2: nnorm(V, v(n)) <= B = bd
    vm: all(v(n) in iset(H) for n in nat) = auto(a1)
    vb: all(nnorm(V, v(n)) <= B for n in nat) = auto(a2)
    for m in nat:
        own1: any(tendsto_real(lambda n: inner(H, v(n), v(m)), c, sequentially) for c in real) = cvg(r(m))
    own: all(any(tendsto_real(lambda n: inner(H, v(n), v(m)), c, sequentially) for c in real) for m in nat) = auto(own1)
    for y in ha:
        if y in iset(H):
            yi: y in iset(H)
            cv1: any(tendsto_real(lambda n: inner(H, v(n), y), c, sequentially) for c in real) = hilbert_conv_everywhere(hh, vm, vb, own, yi)
            cv2: any(implies(y in iset(H), tendsto_real(lambda n: inner(H, v(n), y), c, sequentially)) for c in real) = by(blast, cv1)
        else:
            ny: ~(y in iset(H))
            imp: implies(y in iset(H), tendsto_real(lambda n: inner(H, v(n), y), 0, sequentially)) = by(blast, ny)
            cv2: any(implies(y in iset(H), tendsto_real(lambda n: inner(H, v(n), y), c, sequentially)) for c in real) = by(imp, witness=0)
    ex: all(any(implies(y in iset(H), tendsto_real(lambda n: inner(H, v(n), y), c, sequentially)) for c in real) for y in ha) = auto(cv2)
    fsk: any(all(implies(y in iset(H), tendsto_real(lambda n: inner(H, v(n), y), F(y), sequentially)) for y in ha) for F in Fn[a, real]) = by(L.skolem_thm, ex)
    F, hF = choose(fsk)
    tl: ~(trivial_limit(sequentially)) = L.trivial_limit_sequentially
    for x in ha:
        xm: (x in nset(V)) == (x in iset(H)) = by(ns)
        if x in nset(V):
            xv: x in nset(V)
            xi: x in iset(H) = by(xm, xv)
            tx: tendsto_real(lambda n: inner(H, v(n), x), F(x), sequentially) = by(hF, xi)
            mem: F(x) in nset(real_line) = hilbert_real_line_all(F(x))
            for y in ha:
                if y in nset(V):
                    yv: y in nset(V)
                    yi: y in iset(H) = by(ns, yv)
                    ty: tendsto_real(lambda n: inner(H, v(n), y), F(y), sequentially) = by(hF, yi)
                    sm: x + y in iset(H) = hilbert_add_in(h, xi, yi)
                    ts: tendsto_real(lambda n: inner(H, v(n), x + y), F(x + y), sequentially) = by(hF, sm)
                    for n in nat:
                        e: inner(H, v(n), x + y) == inner(H, v(n), x) + inner(H, v(n), y) = inner_add_right(h, xi, yi, vm(n))
                    fe: Fn[nat, real](lambda n: inner(H, v(n), x + y)) == Fn[nat, real](lambda n: inner(H, v(n), x) + inner(H, v(n), y)) = L.extension(e)
                    t2: tendsto_real(lambda n: inner(H, v(n), x) + inner(H, v(n), y), F(x + y), sequentially) = by(fe, ts)
                    t3: tendsto_real(lambda n: inner(H, v(n), x) + inner(H, v(n), y), F(x) + F(y), sequentially) = L.reallim_add(tx, ty)
                    add_: F(x + y) == F(x) + F(y) = L.reallim_unique(tl, t2, t3)
            for s in real:
                si: scale(s, x) in iset(H) = hilbert_scale_in(h, xi)
                ts: tendsto_real(lambda n: inner(H, v(n), scale(s, x)), F(scale(s, x)), sequentially) = by(hF, si)
                for n in nat:
                    e: inner(H, v(n), scale(s, x)) == s * inner(H, v(n), x) = inner_scale_right(h, vm(n), xi)
                fe: Fn[nat, real](lambda n: inner(H, v(n), scale(s, x))) == Fn[nat, real](lambda n: s * inner(H, v(n), x)) = L.extension(e)
                t2: tendsto_real(lambda n: s * inner(H, v(n), x), F(scale(s, x)), sequentially) = by(fe, ts)
                t3: tendsto_real(lambda n: s * inner(H, v(n), x), s * F(x), sequentially) = L.reallim_lmul(tx)
                sr: scale(s, F(x)) == s * F(x) = L.real_scale_def
                m1: F(scale(s, x)) == s * F(x) = L.reallim_unique(tl, t2, t3)
                sc_: F(scale(s, x)) == scale(s, F(x)) = by(sr, m1)
            ab: tendsto_real(lambda n: abs(inner(H, v(n), x)), abs(F(x)), sequentially) = L.reallim_abs(tx)
            for n in nat:
                pb: abs(inner(H, v(n), x)) <= B * nnorm(V, x) = hilbert_pair_bound(h, vm(n), xi, vb(n))
            pba: all(abs(inner(H, v(n), x)) <= B * nnorm(V, x) for n in nat) = auto(pb)
            ev: eventually(lambda n: abs(inner(H, v(n), x)) <= B * nnorm(V, x), sequentially) = L.always_eventually(pba)
            up: abs(F(x)) <= B * nnorm(V, x) = L.reallim_ubound(ab, tl, ev)
            rl: nnorm(real_line, F(x)) == abs(F(x)) = L.rl_norm
            bound_: nnorm(real_line, F(x)) <= B * nnorm(V, x) = by(rl, up)
    m1: all(implies(x in nset(V), F(x) in nset(real_line)) for x in ha) = auto(mem)
    m2: all(implies(x in nset(V), implies(y in nset(V), F(x + y) == F(x) + F(y))) for x in ha for y in ha) = auto(add_)
    m3: all(implies(x in nset(V), F(scale(s, x)) == scale(s, F(x))) for s in real for x in ha) = auto(sc_)
    m4: all(implies(x in nset(V), nnorm(real_line, F(x)) <= B * nnorm(V, x)) for x in ha) = auto(bound_)
    bl: bounded_linear(V, real_line, F) = L.bl_intro(m1, m2, m3, B0, m4)
    z, hz = choose(hilbert_riesz(hh, bl))
    zi: z in iset(H) = L.conjD1(hz)
    zr: all(implies(x in iset(H), F(x) == inner(H, z, x)) for x in ha) = L.conjD2(hz)
    for y in ha:
        if y in iset(H):
            yi: y in iset(H)
            t: tendsto_real(lambda n: inner(H, v(n), y), F(y), sequentially) = by(hF, yi)
            eq: F(y) == inner(H, z, y) = by(zr, yi)
            res: tendsto_real(lambda n: inner(H, v(n), y), inner(H, z, y), sequentially) = by(eq, t)
    tall: all(implies(y in iset(H), tendsto_real(lambda n: inner(H, v(n), y), inner(H, z, y), sequentially)) for y in ha) = auto(res)
    wk: weak_limit(H, v, z, sequentially) = weak_limit_intro(zi, vm, tall)
    wk2: weak_limit(H, lambda n: u(r(n)), z, sequentially) = auto(wk)
    q: any(all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and weak_limit(H, lambda n: u(r(n)), l, sequentially) for l in ha) = by(L.conjI(inc, wk2), witness=z)
    return by(q, witness=r)


# --- examples -------------------------------------------------------------------------------------

b = TypeVar("b")


@theorem(theory="hilbert_spaces")
def is_semi_ispace_vec_ispace(J: Set[b]):
    """For a finite index set the dot product is an inner product on the vectors over it."""
    fin = given(finite(J))
    show(is_semi_ispace(vec_ispace(J)))
    H = vec_ispace(J)
    hs = hilbert_vec_iset(J)
    hi = hilbert_vec_inner(J)
    V = vec_space(J)
    nv: is_semi_nspace(V) = L.is_semi_nspace_vec_space(fin)
    vd = L.is_semi_nspace_def(nv)
    vs: is_vset(nset(V)) = L.conjD1(vd)
    ns: nset(V) == vecs(J) = L.vec_space_nset
    a: is_vset(iset(H)) = by(vs, ns, hs)
    for x in Fn[b, real]:
        for y in Fn[b, real]:
            c0: vec_dot(J, x, y) == vec_dot(J, y, x) = L.vec_dot_comm
            c: inner(H, x, y) == inner(H, y, x) = by(hi, c0)
            comm: implies(x in iset(H), implies(y in iset(H), inner(H, x, y) == inner(H, y, x))) = by(blast, c)
            for z in Fn[b, real]:
                d: vec_dot(J, x + y, z) == vec_dot(J, x, z) + vec_dot(J, y, z) = L.vec_dot_add_left(fin)
                e: inner(H, x + y, z) == inner(H, x, z) + inner(H, y, z) = by(hi, d)
                add_: implies(x in iset(H), implies(y in iset(H), implies(z in iset(H), inner(H, x + y, z) == inner(H, x, z) + inner(H, y, z)))) = by(blast, e)
            for k in real:
                d2: vec_dot(J, scale(k, x), y) == k * vec_dot(J, x, y) = L.vec_dot_scale_left
                e2: inner(H, scale(k, x), y) == k * inner(H, x, y) = by(hi, d2)
                sc_: implies(x in iset(H), implies(y in iset(H), inner(H, scale(k, x), y) == k * inner(H, x, y))) = by(blast, e2)
        p: 0 <= vec_dot(J, x, x) = L.vec_dot_nonneg
        p2: 0 <= inner(H, x, x) = by(hi, p)
        pos: implies(x in iset(H), 0 <= inner(H, x, x)) = by(blast, p2)
    c_: all(implies(x in iset(H), implies(y in iset(H), inner(H, x, y) == inner(H, y, x))) for x in Fn[b, real] for y in Fn[b, real]) = auto(comm)
    a_: all(implies(x in iset(H), implies(y in iset(H), implies(z in iset(H), inner(H, x + y, z) == inner(H, x, z) + inner(H, y, z)))) for x in Fn[b, real] for y in Fn[b, real] for z in Fn[b, real]) = auto(add_)
    s_: all(implies(x in iset(H), implies(y in iset(H), inner(H, scale(k, x), y) == k * inner(H, x, y))) for k in real for x in Fn[b, real] for y in Fn[b, real]) = auto(sc_)
    p_: all(implies(x in iset(H), 0 <= inner(H, x, x)) for x in Fn[b, real]) = auto(pos)
    return by(L.is_semi_ispace_def, L.conjI(a, L.conjI(c_, L.conjI(a_, L.conjI(s_, p_)))))


@theorem(theory="hilbert_spaces")
def hilbert_vec_iset(J: Set[b]):
    show(iset(vec_ispace(J)) == vecs(J))
    return by((L.vec_ispace_def, L.iset_def, L.pair_fst_def_1))


@theorem(theory="hilbert_spaces")
def hilbert_vec_inner(J: Set[b]):
    show(inner(vec_ispace(J)) == vec_dot(J))
    return by((L.vec_ispace_def, L.inner_def, L.pair_snd_def_1))


@theorem(theory="hilbert_spaces")
def inner_nspace_vec_ispace(J: Set[b]):
    """The norm of the dot product is the Euclidean norm."""
    show(inner_nspace(vec_ispace(J)) == vec_space(J))
    hs = hilbert_vec_iset(J)
    hi = hilbert_vec_inner(J)
    for x in Fn[b, real]:
        e: vec_norm(J, x) == sqrt(vec_dot(J, x, x)) = by(L.vec_norm_def)
        f: sqrt(inner(vec_ispace(J), x, x)) == vec_norm(J, x) = by(hi, e)
    fe: Fn[Fn[b, real], real](lambda x: sqrt(inner(vec_ispace(J), x, x))) == vec_norm(J) = L.extension(f)
    d: inner_nspace(vec_ispace(J)) == Pair(iset(vec_ispace(J)), lambda x: sqrt(inner(vec_ispace(J), x, x))) = by(L.inner_nspace_def)
    v: vec_space(J) == Pair(vecs(J), vec_norm(J)) = by(L.vec_space_def)
    return by(d, v, hs, fe)


@theorem(theory="hilbert_spaces")
def is_semi_hilbert_vec_ispace(J: Set[b]):
    """Euclidean space of finite dimension is a Hilbert space."""
    fin = given(finite(J))
    show(is_semi_hilbert(vec_ispace(J)))
    a: is_semi_ispace(vec_ispace(J)) = is_semi_ispace_vec_ispace(fin)
    b: is_semi_banach(vec_space(J)) = L.is_semi_banach_vec_space(fin)
    e: inner_nspace(vec_ispace(J)) == vec_space(J) = inner_nspace_vec_ispace(J)
    c: is_semi_banach(inner_nspace(vec_ispace(J))) = by(e, b)
    return by(L.is_semi_hilbert_def, L.conjI(a, c))


@theorem(theory="hilbert_spaces")
def is_semi_hilbert_subspace(H: "('a set, 'a ⇒ 'a ⇒ real) prod", S: Set[a]):
    """A complete subspace of an inner product space, with the same inner product, is a Hilbert
    space; in a Hilbert space the closed subspaces are complete."""
    h, sub, ne, addc, scl, comp = given(is_semi_ispace(H), S <= iset(H), any(z in S for z in ha),
                                        all(implies(z in S, implies(w in S, z + w in S)) for z in ha for w in ha),
                                        all(implies(z in S, scale(s, z) in S) for s in real for z in ha),
                                        ncomplete_in(inner_nspace(H), S))
    show(is_semi_hilbert(Pair(S, inner(H))))
    K = Pair(S, inner(H))
    ks: iset(K) == S = by((L.iset_def, L.pair_fst_def_1))
    ki: inner(K) == inner(H) = by((L.inner_def, L.pair_snd_def_1))
    sb: all(implies(z in S, z in iset(H)) for z in ha) = by(L.subset_def, sub)
    vh: is_vset(iset(H)) = hilbert_vset(h)
    vd = L.is_vset_def(vh)
    ax = L.conjD1(vd)
    vsS: is_vset(S) = by(L.is_vset_def, L.conjI(ax, L.conjI(ne, L.conjI(addc, scl))))
    a: is_vset(iset(K)) = by(ks, vsS)
    for x in ha:
        for y in ha:
            if x in iset(K):
                xk: x in iset(K)
                if y in iset(K):
                    yk: y in iset(K)
                    xs: x in S = by(ks, xk)
                    ys: y in S = by(ks, yk)
                    xi: x in iset(H) = by(sb, xs)
                    yi: y in iset(H) = by(sb, ys)
                    c: inner(H, x, y) == inner(H, y, x) = inner_comm(h, xi, yi)
                    comm: inner(K, x, y) == inner(K, y, x) = by(ki, c)
                    for z in ha:
                        if z in iset(K):
                            zk: z in iset(K)
                            zs: z in S = by(ks, zk)
                            zi: z in iset(H) = by(sb, zs)
                            d: inner(H, x + y, z) == inner(H, x, z) + inner(H, y, z) = inner_add_left(h, xi, yi, zi)
                            add_: inner(K, x + y, z) == inner(K, x, z) + inner(K, y, z) = by(ki, d)
                    for k in real:
                        d2: inner(H, scale(k, x), y) == k * inner(H, x, y) = inner_scale_left(h, xi, yi)
                        sc_: inner(K, scale(k, x), y) == k * inner(K, x, y) = by(ki, d2)
        if x in iset(K):
            xk2: x in iset(K)
            xs2: x in S = by(ks, xk2)
            xi2: x in iset(H) = by(sb, xs2)
            p: 0 <= inner(H, x, x) = inner_self_nonneg(h, xi2)
            pos: 0 <= inner(K, x, x) = by(ki, p)
    c_: all(implies(x in iset(K), implies(y in iset(K), inner(K, x, y) == inner(K, y, x))) for x in ha for y in ha) = auto(comm)
    a_: all(implies(x in iset(K), implies(y in iset(K), implies(z in iset(K), inner(K, x + y, z) == inner(K, x, z) + inner(K, y, z)))) for x in ha for y in ha for z in ha) = auto(add_)
    s_: all(implies(x in iset(K), implies(y in iset(K), inner(K, scale(k, x), y) == k * inner(K, x, y))) for k in real for x in ha for y in ha) = auto(sc_)
    p_: all(implies(x in iset(K), 0 <= inner(K, x, x)) for x in ha) = auto(pos)
    isp: is_semi_ispace(K) = by(L.is_semi_ispace_def, L.conjI(a, L.conjI(c_, L.conjI(a_, L.conjI(s_, p_)))))
    V = inner_nspace(H)
    W = inner_nspace(K)
    sv: is_semi_nspace(V) = is_semi_nspace_inner_nspace(h)
    sw: is_semi_nspace(W) = is_semi_nspace_inner_nspace(isp)
    nv = hilbert_nset(H)
    nw = hilbert_nset(K)
    cd = L.ncomplete_in_def(comp)
    cc: all(implies(ncauchy(V, u), implies(all(u(n) in S for n in nat), any(l in S and nlimit(V, u, l, sequentially) for l in ha))) for u in hseqs) = L.conjD2(cd)
    for x in ha:
        e1: nnorm(W, x) == sqrt(inner(K, x, x)) = hilbert_norm(K, x)
        e2: nnorm(V, x) == sqrt(inner(H, x, x)) = hilbert_norm(H, x)
        same: nnorm(W, x) == nnorm(V, x) = by(e1, e2, ki)
    fe: nnorm(W) == nnorm(V) = L.extension(same)
    for u in hseqs:
        if ncauchy(W, u):
            cau: ncauchy(W, u)
            d3 = L.ncauchy_def(cau)
            um: all(u(n) in nset(W) for n in nat) = L.conjD1(d3)
            c2: all(implies(0 < e, any(all(implies(N <= m, implies(N <= n, nnorm(W, u(m) - u(n)) < e)) for m in nat for n in nat) for N in nat)) for e in real) = L.conjD2(d3)
            for n in nat:
                uk: u(n) in nset(W) = um
                us: u(n) in S = by(uk, nw, ks)
                ui: u(n) in iset(H) = by(sb, us)
                uv: u(n) in nset(V) = by(nv, ui)
            ua: all(u(n) in S for n in nat) = auto(us)
            uva: all(u(n) in nset(V) for n in nat) = auto(uv)
            c3: all(implies(0 < e, any(all(implies(N <= m, implies(N <= n, nnorm(V, u(m) - u(n)) < e)) for m in nat for n in nat) for N in nat)) for e in real) = by(fe, c2)
            cav: ncauchy(V, u) = by(L.ncauchy_def, L.conjI(uva, c3))
            got: any(l in S and nlimit(V, u, l, sequentially) for l in ha) = by(cc(u), cav, ua)
            l, hl = choose(got)
            ls: l in S = L.conjD1(hl)
            nl: nlimit(V, u, l, sequentially) = L.conjD2(hl)
            li: l in iset(H) = by(sb, ls)
            lv: l in nset(V) = by(nv, li)
            lw: l in nset(W) = by(nw, ks, ls)
            uwa: all(u(n) in nset(W) for n in nat) = auto(uk)
            nv_ = L.banach_nlimit_sequentially(sv, uva, lv)
            nw_ = L.banach_nlimit_sequentially(sw, uwa, lw)
            q: all(implies(0 < e, any(all(implies(N <= n, nnorm(V, u(n) - l) < e) for n in nat) for N in nat)) for e in real) = by(nv_, nl)
            q2: all(implies(0 < e, any(all(implies(N <= n, nnorm(W, u(n) - l) < e) for n in nat) for N in nat)) for e in real) = by(fe, q)
            nlw: nlimit(W, u, l, sequentially) = by(nw_, q2)
            res: any(l in nset(W) and nlimit(W, u, l, sequentially) for l in ha) = by(L.conjI(lw, nlw), witness=l)
    comp_: all(implies(ncauchy(W, u), any(l in nset(W) and nlimit(W, u, l, sequentially) for l in ha)) for u in hseqs) = auto(res)
    bn: is_semi_banach(W) = by(L.is_semi_banach_def, L.conjI(sw, comp_))
    return by(L.is_semi_hilbert_def, L.conjI(isp, bn))


# --- orthonormal sequences ------------------------------------------------------------------------


@theorem(theory="hilbert_spaces")
def hilbert_psum_in(H: "('a set, 'a ⇒ 'a ⇒ real) prod", u: "nat ⇒ 'a", n: nat):
    h, um = given(is_semi_ispace(H), all(u(i) in iset(H) for i in nat))
    show(vec_psum(u, n) in iset(H))
    V = inner_nspace(H)
    sv: is_semi_nspace(V) = is_semi_nspace_inner_nspace(h)
    ns = hilbert_nset(H)
    uv: all(u(i) in nset(V) for i in nat) = by(ns, um)
    a: vec_psum(u, n) in nset(V) = L.banach_vec_psum_in(sv, uv)
    return by(ns, a)


@theorem(theory="hilbert_spaces")
def inner_vec_psum(H: "('a set, 'a ⇒ 'a ⇒ real) prod", u: "nat ⇒ 'a", y: a, n: nat):
    """The inner product commutes with finite sums."""
    h, um, hy = given(is_semi_ispace(H), all(u(i) in iset(H) for i in nat), y in iset(H))
    show(inner(H, vec_psum(u, n), y) == vec_psum(lambda i: inner(H, u(i), y), n))
    match n:
        case 0:
            v = Fn[nat, real](lambda i: inner(H, u(i), y))
            u0: u(0) in iset(H) = um
            a: vec_psum(u, 0) == scale(0, u(0)) = L.vec_psum_def_1
            b: vec_psum(v, 0) == scale(0, v(0)) = L.vec_psum_def_1
            c: inner(H, scale(0, u(0)), y) == 0 = inner_zero_left(h, u0, hy)
            d: scale(0, v(0)) == 0 * v(0) = L.real_scale_def
            e: 0 * v(0) == 0 = ring
            return by(a, b, c, d, e)
        case Suc(k):
            v = Fn[nat, real](lambda i: inner(H, u(i), y))
            ih: inner(H, vec_psum(u, k), y) == vec_psum(v, k) = inner_vec_psum(H, u, y, k)
            a_s: Suc(k) == k + 1 = by(arith)
            a_0: vec_psum(u, Suc(k)) == vec_psum(u, k) + u(k) = L.vec_psum_def_2
            a: vec_psum(u, k + 1) == vec_psum(u, k) + u(k) = by(a_0, a_s)
            b_s: Suc(k) == k + 1 = by(arith)
            b_0: vec_psum(v, Suc(k)) == vec_psum(v, k) + v(k) = L.vec_psum_def_2
            b: vec_psum(v, k + 1) == vec_psum(v, k) + v(k) = by(b_0, b_s)
            p: vec_psum(u, k) in iset(H) = hilbert_psum_in(h, um)
            uk: u(k) in iset(H) = um
            c: inner(H, vec_psum(u, k) + u(k), y) == inner(H, vec_psum(u, k), y) + inner(H, u(k), y) = inner_add_left(h, p, uk, hy)
            return by(a, b, c, ih)


@theorem(theory="hilbert_spaces")
def hilbert_ortho_later(H: "('a set, 'a ⇒ 'a ⇒ real) prod", e: "nat ⇒ 'a", c: "nat ⇒ real", j: nat, n: nat):
    """A combination of the first n of orthonormal vectors is orthogonal to the later ones."""
    h, em, orth = given(is_semi_ispace(H), all(e(i) in iset(H) for i in nat),
                            all(implies(~(i == k), inner(H, e(i), e(k)) == 0) for i in nat for k in nat))
    show(implies(n <= j, inner(H, vec_psum(lambda i: scale(c(i), e(i)), n), e(j)) == 0))
    match n:
        case 0:
            if 0 <= j:
                le: 0 <= j
                u = Fn[nat, a](lambda i: scale(c(i), e(i)))
                for i in nat:
                    ei: e(i) in iset(H) = em
                    ui: u(i) in iset(H) = hilbert_scale_in(h, ei)
                um: all(u(i) in iset(H) for i in nat) = auto(ui)
                ej: e(j) in iset(H) = em
                u0: u(0) in iset(H) = um
                a_: vec_psum(u, 0) == scale(0, u(0)) = L.vec_psum_def_1
                z: inner(H, scale(0, u(0)), e(j)) == 0 = inner_zero_left(h, u0, ej)
                rr: inner(H, vec_psum(lambda i: scale(c(i), e(i)), 0), e(j)) == 0 = by(a_, z)
            return auto(rr)
        case Suc(k):
            if k + 1 <= j:
                le: k + 1 <= j
                u = Fn[nat, a](lambda i: scale(c(i), e(i)))
                for i in nat:
                    ei: e(i) in iset(H) = em
                    ui: u(i) in iset(H) = hilbert_scale_in(h, ei)
                um: all(u(i) in iset(H) for i in nat) = auto(ui)
                ej: e(j) in iset(H) = em
                kj: k <= j = by(arith, le)
                nk: ~(k == j) = by(arith, le)
                ih0: implies(k <= j, inner(H, vec_psum(u, k), e(j)) == 0) = hilbert_ortho_later(H, e, c, j, k)
                ih: inner(H, vec_psum(u, k), e(j)) == 0 = by(ih0, kj)
                a2_s: Suc(k) == k + 1 = by(arith)
                a2_0: vec_psum(u, Suc(k)) == vec_psum(u, k) + u(k) = L.vec_psum_def_2
                a2: vec_psum(u, k + 1) == vec_psum(u, k) + u(k) = by(a2_0, a2_s)
                p: vec_psum(u, k) in iset(H) = hilbert_psum_in(h, um)
                uk: u(k) in iset(H) = um
                ek: e(k) in iset(H) = em
                c2: inner(H, vec_psum(u, k) + u(k), e(j)) == inner(H, vec_psum(u, k), e(j)) + inner(H, u(k), e(j)) = inner_add_left(h, p, uk, ej)
                c3: inner(H, scale(c(k), e(k)), e(j)) == c(k) * inner(H, e(k), e(j)) = inner_scale_left(h, ek, ej)
                o: inner(H, e(k), e(j)) == 0 = by(orth, nk)
                c4a: c(k) * inner(H, e(k), e(j)) == c(k) * 0 = by(o)
                c4b: c(k) * 0 == 0 = ring
                c4: c(k) * inner(H, e(k), e(j)) == 0 = by(c4a, c4b)
                a2i: inner(H, vec_psum(u, k + 1), e(j)) == inner(H, vec_psum(u, k) + u(k), e(j)) = by(a2)
                rr: inner(H, vec_psum(lambda i: scale(c(i), e(i)), k + 1), e(j)) == 0 = by(linarith, a2i, c2, c3, c4, ih)
            return auto(rr)


@theorem(theory="hilbert_spaces")
def hilbert_ortho_coeff(H: "('a set, 'a ⇒ 'a ⇒ real) prod", e: "nat ⇒ 'a", c: "nat ⇒ real", j: nat, n: nat):
    """The coefficients of a combination of orthonormal vectors are its inner products with them."""
    h, em, orth, unit = given(is_semi_ispace(H), all(e(i) in iset(H) for i in nat),
                                  all(implies(~(i == k), inner(H, e(i), e(k)) == 0) for i in nat for k in nat),
                                  all(inner(H, e(i), e(i)) == 1 for i in nat))
    show(implies(j < n, inner(H, vec_psum(lambda i: scale(c(i), e(i)), n), e(j)) == c(j)))
    match n:
        case 0:
            if j < 0:
                lt: j < 0
                u = Fn[nat, a](lambda i: scale(c(i), e(i)))
                for i in nat:
                    ei: e(i) in iset(H) = em
                    ui: u(i) in iset(H) = hilbert_scale_in(h, ei)
                um: all(u(i) in iset(H) for i in nat) = auto(ui)
                ej: e(j) in iset(H) = em
                nl: ~(j < 0) = by(arith)
                rr: inner(H, vec_psum(lambda i: scale(c(i), e(i)), 0), e(j)) == c(j) = by(blast, lt, nl)
            return auto(rr)
        case Suc(k):
            if j < k + 1:
                lt: j < k + 1
                u = Fn[nat, a](lambda i: scale(c(i), e(i)))
                for i in nat:
                    ei: e(i) in iset(H) = em
                    ui: u(i) in iset(H) = hilbert_scale_in(h, ei)
                um: all(u(i) in iset(H) for i in nat) = auto(ui)
                ej: e(j) in iset(H) = em
                a2_s: Suc(k) == k + 1 = by(arith)
                a2_0: vec_psum(u, Suc(k)) == vec_psum(u, k) + u(k) = L.vec_psum_def_2
                a2: vec_psum(u, k + 1) == vec_psum(u, k) + u(k) = by(a2_0, a2_s)
                p: vec_psum(u, k) in iset(H) = hilbert_psum_in(h, um)
                uk: u(k) in iset(H) = um
                ek: e(k) in iset(H) = em
                c2: inner(H, vec_psum(u, k) + u(k), e(j)) == inner(H, vec_psum(u, k), e(j)) + inner(H, u(k), e(j)) = inner_add_left(h, p, uk, ej)
                c3: inner(H, scale(c(k), e(k)), e(j)) == c(k) * inner(H, e(k), e(j)) = inner_scale_left(h, ek, ej)
                if j == k:
                    jk: j == k
                    kj: k <= j = by(arith, jk)
                    z: inner(H, vec_psum(u, k), e(j)) == 0 = hilbert_ortho_later(h, em, orth, kj)
                    ue: inner(H, e(k), e(k)) == 1 = unit
                    o: inner(H, e(k), e(j)) == 1 = by(jk, ue)
                    c4a: c(k) * inner(H, e(k), e(j)) == c(k) * 1 = by(o)
                    c4b: c(k) * 1 == c(k) = ring
                    c4c: c(k) == c(j) = by(jk)
                    c4: c(k) * inner(H, e(k), e(j)) == c(j) = by(c4a, c4b, c4c)
                    a2i: inner(H, vec_psum(u, k + 1), e(j)) == inner(H, vec_psum(u, k) + u(k), e(j)) = by(a2)
                    rr: inner(H, vec_psum(lambda i: scale(c(i), e(i)), k + 1), e(j)) == c(j) = by(linarith, a2i, c2, c3, c4, z)
                else:
                    nj: ~(j == k)
                    jl: j < k = by(arith, lt, nj)
                    ih0: implies(j < k, inner(H, vec_psum(u, k), e(j)) == c(j)) = hilbert_ortho_coeff(H, e, c, j, k)
                    ih: inner(H, vec_psum(u, k), e(j)) == c(j) = by(ih0, jl)
                    nk: ~(k == j) = by(arith, nj)
                    o0: inner(H, e(k), e(j)) == 0 = by(orth, nk)
                    c5a: c(k) * inner(H, e(k), e(j)) == c(k) * 0 = by(o0)
                    c5b: c(k) * 0 == 0 = ring
                    c5: c(k) * inner(H, e(k), e(j)) == 0 = by(c5a, c5b)
                    a2j: inner(H, vec_psum(u, k + 1), e(j)) == inner(H, vec_psum(u, k) + u(k), e(j)) = by(a2)
                    rr: inner(H, vec_psum(lambda i: scale(c(i), e(i)), k + 1), e(j)) == c(j) = by(linarith, a2j, c2, c3, c5, ih)
            return auto(rr)


@theorem(theory="hilbert_spaces")
def hilbert_ortho_identity(H: "('a set, 'a ⇒ 'a ⇒ real) prod", e: "nat ⇒ 'a", c: "nat ⇒ real", x: a, n: nat):
    """The squared distance from x to a combination of orthonormal vectors."""
    h, em, orth, unit, hx = given(is_semi_ispace(H), all(e(i) in iset(H) for i in nat),
                                  all(implies(~(i == k), inner(H, e(i), e(k)) == 0) for i in nat for k in nat),
                                  all(inner(H, e(i), e(i)) == 1 for i in nat), x in iset(H))
    show(inner(H, x - vec_psum(lambda i: scale(c(i), e(i)), n), x - vec_psum(lambda i: scale(c(i), e(i)), n))
         == inner(H, x, x) - vec_psum(lambda i: inner(H, x, e(i)) * inner(H, x, e(i)), n)
            + vec_psum(lambda i: (c(i) - inner(H, x, e(i))) * (c(i) - inner(H, x, e(i))), n))
    match n:
        case 0:
            u = Fn[nat, a](lambda i: scale(c(i), e(i)))
            p = Fn[nat, real](lambda i: inner(H, x, e(i)) * inner(H, x, e(i)))
            q = Fn[nat, real](lambda i: (c(i) - inner(H, x, e(i))) * (c(i) - inner(H, x, e(i))))
            for i in nat:
                ei: e(i) in iset(H) = em
                ui: u(i) in iset(H) = hilbert_scale_in(h, ei)
            um: all(u(i) in iset(H) for i in nat) = auto(ui)
            vs = hilbert_vset(h)
            u0: u(0) in iset(H) = um
            a_: vec_psum(u, 0) == scale(0, u(0)) = L.vec_psum_def_1
            z0: scale(0, u(0)) in iset(H) = hilbert_scale_in(h, u0)
            d = hilbert_diff_square(h, hx, z0)
            z1: inner(H, x, scale(0, u(0))) == inner(H, scale(0, u(0)), x) = inner_comm(h, hx, z0)
            z2: inner(H, scale(0, u(0)), x) == 0 = inner_zero_left(h, u0, hx)
            z3: inner(H, scale(0, u(0)), scale(0, u(0))) == 0 = inner_zero_left(h, u0, z0)
            p0: vec_psum(p, 0) == scale(0, p(0)) = L.vec_psum_def_1
            q0: vec_psum(q, 0) == scale(0, q(0)) = L.vec_psum_def_1
            p1: scale(0, p(0)) == 0 * p(0) = L.real_scale_def
            q1: scale(0, q(0)) == 0 * q(0) = L.real_scale_def
            p2: 0 * p(0) == 0 = ring
            q2: 0 * q(0) == 0 = ring
            d1: inner(H, x - vec_psum(u, 0), x - vec_psum(u, 0)) == inner(H, x - scale(0, u(0)), x - scale(0, u(0))) = by(a_)
            d2: inner(H, x - vec_psum(u, 0), x - vec_psum(u, 0)) == inner(H, x, x) = by(linarith, d1, d, z1, z2, z3)
            return by(linarith, d2, p0, p1, p2, q0, q1, q2)
        case Suc(k):
            u = Fn[nat, a](lambda i: scale(c(i), e(i)))
            p = Fn[nat, real](lambda i: inner(H, x, e(i)) * inner(H, x, e(i)))
            q = Fn[nat, real](lambda i: (c(i) - inner(H, x, e(i))) * (c(i) - inner(H, x, e(i))))
            for i in nat:
                ei: e(i) in iset(H) = em
                ui: u(i) in iset(H) = hilbert_scale_in(h, ei)
            um: all(u(i) in iset(H) for i in nat) = auto(ui)
            vs = hilbert_vset(h)
            ih: inner(H, x - vec_psum(u, k), x - vec_psum(u, k)) == inner(H, x, x) - vec_psum(p, k) + vec_psum(q, k) = hilbert_ortho_identity(H, e, c, x, k)
            a2_s: Suc(k) == k + 1 = by(arith)
            a2_0: vec_psum(u, Suc(k)) == vec_psum(u, k) + u(k) = L.vec_psum_def_2
            a2: vec_psum(u, k + 1) == vec_psum(u, k) + u(k) = by(a2_0, a2_s)
            pk_s: Suc(k) == k + 1 = by(arith)
            pk_0: vec_psum(p, Suc(k)) == vec_psum(p, k) + p(k) = L.vec_psum_def_2
            pk: vec_psum(p, k + 1) == vec_psum(p, k) + p(k) = by(pk_0, pk_s)
            qk_s: Suc(k) == k + 1 = by(arith)
            qk_0: vec_psum(q, Suc(k)) == vec_psum(q, k) + q(k) = L.vec_psum_def_2
            qk: vec_psum(q, k + 1) == vec_psum(q, k) + q(k) = by(qk_0, qk_s)
            s: vec_psum(u, k) in iset(H) = hilbert_psum_in(h, um)
            ek: e(k) in iset(H) = em
            uk: u(k) in iset(H) = um
            w: x - vec_psum(u, k) in iset(H) = hilbert_sub_in(h, hx, s)
            sp0: x - (vec_psum(u, k) + u(k)) == x - vec_psum(u, k) - u(k) = hilbert_sub_sum(vs)
            split: x - vec_psum(u, k + 1) == x - vec_psum(u, k) - u(k) = by(a2, sp0)
            d = hilbert_diff_square(h, w, uk)
            f1: inner(H, x - vec_psum(u, k), scale(c(k), e(k))) == inner(H, scale(c(k), e(k)), x - vec_psum(u, k)) = inner_comm(h, w, uk)
            f2: inner(H, scale(c(k), e(k)), x - vec_psum(u, k)) == c(k) * inner(H, e(k), x - vec_psum(u, k)) = inner_scale_left(h, ek, w)
            f3: inner(H, e(k), x - vec_psum(u, k)) == inner(H, e(k), x) - inner(H, e(k), vec_psum(u, k)) = inner_sub_right(h, hx, s, ek)
            kk: k <= k = by(arith)
            f4: inner(H, vec_psum(u, k), e(k)) == 0 = hilbert_ortho_later(h, em, orth, kk)
            f5: inner(H, e(k), vec_psum(u, k)) == inner(H, vec_psum(u, k), e(k)) = inner_comm(h, ek, s)
            f6: inner(H, e(k), x) == inner(H, x, e(k)) = inner_comm(h, ek, hx)
            f7: inner(H, e(k), x - vec_psum(u, k)) == inner(H, x, e(k)) = by(linarith, f3, f4, f5, f6)
            cross: inner(H, x - vec_psum(u, k), u(k)) == c(k) * inner(H, x, e(k)) = by(f1, f2, f7)
            g1: inner(H, scale(c(k), e(k)), scale(c(k), e(k))) == c(k) * inner(H, e(k), scale(c(k), e(k))) = inner_scale_left(h, ek, uk)
            g2: inner(H, e(k), scale(c(k), e(k))) == c(k) * inner(H, e(k), e(k)) = inner_scale_right(h, ek, ek)
            g3: inner(H, e(k), e(k)) == 1 = unit
            g4a: c(k) * inner(H, e(k), e(k)) == c(k) * 1 = by(g3)
            g4b: c(k) * 1 == c(k) = ring
            g4: c(k) * inner(H, e(k), e(k)) == c(k) = by(g4a, g4b)
            square: inner(H, u(k), u(k)) == c(k) * c(k) = by(g1, g2, g4)
            r: c(k) * c(k) - 2 * (c(k) * inner(H, x, e(k))) == q(k) - p(k) = ring
            step: inner(H, x - vec_psum(u, k) - u(k), x - vec_psum(u, k) - u(k)) == inner(H, x - vec_psum(u, k), x - vec_psum(u, k)) - 2 * inner(H, x - vec_psum(u, k), u(k)) + inner(H, u(k), u(k)) = hilbert_diff_square(h, w, uk)
            m: inner(H, x - vec_psum(u, k) - u(k), x - vec_psum(u, k) - u(k)) == inner(H, x, x) - vec_psum(p, k + 1) + vec_psum(q, k + 1) = by(linarith, step, ih, cross, square, r, pk, qk)
            return by(split, m)


@theorem(theory="hilbert_spaces")
def hilbert_psum_nonneg(q: "nat ⇒ real", n: nat):
    nn = given(all(0 <= q(i) for i in nat))
    show(0 <= vec_psum(q, n))
    match n:
        case 0:
            a: vec_psum(q, 0) == scale(0, q(0)) = L.vec_psum_def_1
            b: scale(0, q(0)) == 0 * q(0) = L.real_scale_def
            c: 0 * q(0) == 0 = ring
            return by(linarith, a, b, c)
        case Suc(k):
            ih: 0 <= vec_psum(q, k) = hilbert_psum_nonneg(q, k)
            sj: Suc(k) == k + 1 = by(arith)
            a0: vec_psum(q, Suc(k)) == vec_psum(q, k) + q(k) = L.vec_psum_def_2
            a2: vec_psum(q, k + 1) == vec_psum(q, k) + q(k) = by(a0, sj)
            p: 0 <= q(k) = nn
            return by(linarith, ih, a2, p)


@theorem(theory="hilbert_spaces")
def hilbert_bessel(H: "('a set, 'a ⇒ 'a ⇒ real) prod", e: "nat ⇒ 'a", x: a, n: nat):
    """Bessel's inequality."""
    h, em, orth, unit, hx = given(is_semi_ispace(H), all(e(i) in iset(H) for i in nat),
                                  all(implies(~(i == k), inner(H, e(i), e(k)) == 0) for i in nat for k in nat),
                                  all(inner(H, e(i), e(i)) == 1 for i in nat), x in iset(H))
    show(vec_psum(lambda i: inner(H, x, e(i)) * inner(H, x, e(i)), n) <= inner(H, x, x))
    cf = Fn[nat, real](lambda i: inner(H, x, e(i)))
    p = Fn[nat, real](lambda i: inner(H, x, e(i)) * inner(H, x, e(i)))
    q = Fn[nat, real](lambda i: (cf(i) - inner(H, x, e(i))) * (cf(i) - inner(H, x, e(i))))
    u = Fn[nat, a](lambda i: scale(cf(i), e(i)))
    idn: inner(H, x - vec_psum(u, n), x - vec_psum(u, n)) == inner(H, x, x) - vec_psum(p, n) + vec_psum(q, n) = hilbert_ortho_identity(h, em, orth, unit, hx)
    for i in nat:
        ei: e(i) in iset(H) = em
        ui: u(i) in iset(H) = hilbert_scale_in(h, ei)
        z: q(i) == 0 = ring
    um: all(u(i) in iset(H) for i in nat) = auto(ui)
    qz: all(q(i) == 0 for i in nat) = auto(z)
    sq: vec_psum(q, n) == 0 = hilbert_psum_zero(qz)
    s: vec_psum(u, n) in iset(H) = hilbert_psum_in(h, um)
    w: x - vec_psum(u, n) in iset(H) = hilbert_sub_in(h, hx, s)
    pos: 0 <= inner(H, x - vec_psum(u, n), x - vec_psum(u, n)) = inner_self_nonneg(h, w)
    return by(linarith, idn, sq, pos)


@theorem(theory="hilbert_spaces")
def hilbert_psum_zero(q: "nat ⇒ real", n: nat):
    z = given(all(q(i) == 0 for i in nat))
    show(vec_psum(q, n) == 0)
    match n:
        case 0:
            a: vec_psum(q, 0) == scale(0, q(0)) = L.vec_psum_def_1
            b: scale(0, q(0)) == 0 * q(0) = L.real_scale_def
            c: 0 * q(0) == 0 = ring
            return by(a, b, c)
        case Suc(k):
            ih: vec_psum(q, k) == 0 = hilbert_psum_zero(q, k)
            sj: Suc(k) == k + 1 = by(arith)
            a0: vec_psum(q, Suc(k)) == vec_psum(q, k) + q(k) = L.vec_psum_def_2
            a2: vec_psum(q, k + 1) == vec_psum(q, k) + q(k) = by(a0, sj)
            p: q(k) == 0 = z
            return by(linarith, ih, a2, p)


@theorem(theory="hilbert_spaces")
def hilbert_best_approx(H: "('a set, 'a ⇒ 'a ⇒ real) prod", e: "nat ⇒ 'a", c: "nat ⇒ real", x: a, n: nat):
    """Among the combinations of the first n orthonormal vectors, the one with the inner products as
    coefficients is nearest."""
    h, em, orth, unit, hx = given(is_semi_ispace(H), all(e(i) in iset(H) for i in nat),
                                  all(implies(~(i == k), inner(H, e(i), e(k)) == 0) for i in nat for k in nat),
                                  all(inner(H, e(i), e(i)) == 1 for i in nat), x in iset(H))
    show(inner(H, x - vec_psum(lambda i: scale(inner(H, x, e(i)), e(i)), n), x - vec_psum(lambda i: scale(inner(H, x, e(i)), e(i)), n))
         <= inner(H, x - vec_psum(lambda i: scale(c(i), e(i)), n), x - vec_psum(lambda i: scale(c(i), e(i)), n)))
    cf = Fn[nat, real](lambda i: inner(H, x, e(i)))
    p = Fn[nat, real](lambda i: inner(H, x, e(i)) * inner(H, x, e(i)))
    q = Fn[nat, real](lambda i: (cf(i) - inner(H, x, e(i))) * (cf(i) - inner(H, x, e(i))))
    r = Fn[nat, real](lambda i: (c(i) - inner(H, x, e(i))) * (c(i) - inner(H, x, e(i))))
    u = Fn[nat, a](lambda i: scale(cf(i), e(i)))
    v = Fn[nat, a](lambda i: scale(c(i), e(i)))
    a1: inner(H, x - vec_psum(u, n), x - vec_psum(u, n)) == inner(H, x, x) - vec_psum(p, n) + vec_psum(q, n) = hilbert_ortho_identity(h, em, orth, unit, hx)
    a2: inner(H, x - vec_psum(v, n), x - vec_psum(v, n)) == inner(H, x, x) - vec_psum(p, n) + vec_psum(r, n) = hilbert_ortho_identity(h, em, orth, unit, hx)
    for i in nat:
        z: q(i) == 0 = ring
        nn: 0 <= r(i) = L.real_le_square
    qz: all(q(i) == 0 for i in nat) = auto(z)
    rn: all(0 <= r(i) for i in nat) = auto(nn)
    sq: vec_psum(q, n) == 0 = hilbert_psum_zero(qz)
    sr: 0 <= vec_psum(r, n) = hilbert_psum_nonneg(rn)
    return by(linarith, a1, a2, sq, sr)


@theorem(theory="hilbert_spaces")
def hilbert_expansion(H: "('a set, 'a ⇒ 'a ⇒ real) prod", e: "nat ⇒ 'a", x: a):
    """In a Hilbert space the expansion of x along a complete orthonormal sequence converges to x."""
    hh, em, orth, unit, tot, hx = given(is_semi_hilbert(H), all(e(i) in iset(H) for i in nat),
                                        all(implies(~(i == k), inner(H, e(i), e(k)) == 0) for i in nat for k in nat),
                                        all(inner(H, e(i), e(i)) == 1 for i in nat),
                                        all(implies(y in iset(H), implies(all(inner(H, y, e(i)) == 0 for i in nat), inner(H, y, y) == 0)) for y in ha),
                                        x in iset(H))
    show(nlimit(inner_nspace(H), vec_psum(lambda i: scale(inner(H, x, e(i)), e(i))), x, sequentially))
    d = L.is_semi_hilbert_def(hh)
    h: is_semi_ispace(H) = L.conjD1(d)
    bn: is_semi_banach(inner_nspace(H)) = L.conjD2(d)
    V = inner_nspace(H)
    sv: is_semi_nspace(V) = is_semi_nspace_inner_nspace(h)
    ns = hilbert_nset(H)
    cf = Fn[nat, real](lambda i: inner(H, x, e(i)))
    p = Fn[nat, real](lambda i: inner(H, x, e(i)) * inner(H, x, e(i)))
    u = Fn[nat, a](lambda i: scale(cf(i), e(i)))
    S = vec_psum(u)
    P = vec_psum(p)
    for i in nat:
        ei: e(i) in iset(H) = em
        ui: u(i) in iset(H) = hilbert_scale_in(h, ei)
        pn: 0 <= p(i) = L.real_le_square
    um: all(u(i) in iset(H) for i in nat) = auto(ui)
    for n in nat:
        si: S(n) in iset(H) = hilbert_psum_in(h, um)
        sm: S(n) in nset(V) = by(ns, si)
        step: P(Suc(n)) == P(n) + p(n) = L.vec_psum_def_2
        pnn: 0 <= p(n) = pn
        up: P(n) <= P(Suc(n)) = by(linarith, step, pnn)
        lo: 0 <= P(n) = hilbert_psum_nonneg(q=p, n=n)
        hi: P(n) <= inner(H, x, x) = hilbert_bessel(h, em, orth, unit, hx)
        lo2: -inner(H, x, x) <= P(n) = by(linarith, lo, hi)
        ab: abs(P(n)) <= inner(H, x, x) = by(L.real_abs_bounds, lo2, hi)
    sia: all(S(n) in iset(H) for n in nat) = auto(si)
    sva: all(S(n) in nset(V) for n in nat) = auto(sm)
    ups: all(P(n) <= P(Suc(n)) for n in nat) = auto(up)
    bd: all(abs(P(n)) <= inner(H, x, x) for n in nat) = auto(ab)
    for m in nat:
        for n in nat:
            if m <= n:
                mle: m <= n
                r0: P(m) <= P(n) = hilbert_mono_of_steps(ups, mle, P=P, n=n, m=m)
            mn: implies(m <= n, P(m) <= P(n)) = auto(r0)
    mono: all(implies(m <= n, P(m) <= P(n)) for m in nat for n in nat) = auto(mn)
    mm: all(implies(m <= n, P(m) <= P(n)) for m in nat for n in nat) or all(implies(m <= n, P(n) <= P(m)) for m in nat for n in nat) = by(blast, mono)
    cv: any(all(implies(0 < ep, any(all(implies(N <= n, abs(P(n) - l) < ep) for n in nat) for N in nat)) for ep in real) for l in real) = L.convergent_bounded_monotone(bd, mm)
    l0, hl0 = choose(cv)
    cau2: all(implies(0 < ep, any(all(all(implies(N <= i, implies(N <= j, nnorm(V, S(i) - S(j)) < ep)) for j in nat) for i in nat) for N in nat)) for ep in real) = hilbert_expansion_cauchy(h, em, orth, unit, hx, hl0)
    cau: ncauchy(V, S) = by(L.ncauchy_def, L.conjI(sva, cau2))
    bd2 = L.is_semi_banach_def(bn)
    cc: all(implies(ncauchy(V, w), any(z in nset(V) and nlimit(V, w, z, sequentially) for z in ha)) for w in hseqs) = L.conjD2(bd2)
    got: any(z in nset(V) and nlimit(V, S, z, sequentially) for z in ha) = by(cc(S), cau)
    l, hl = choose(got)
    lv: l in nset(V) = L.conjD1(hl)
    nl: nlimit(V, S, l, sequentially) = L.conjD2(hl)
    li: l in iset(H) = by(ns, lv)
    tl: ~(trivial_limit(sequentially)) = L.trivial_limit_sequentially
    xl: x - l in iset(H) = hilbert_sub_in(h, hx, li)
    for j in nat:
        ej: e(j) in iset(H) = em
        ejv: e(j) in nset(V) = by(ns, ej)
        W = Fn[nat, a](lambda n: e(j))
        ea: all(W(n) in iset(H) for n in nat) = auto(ej)
        cl: nlimit(V, W, e(j), sequentially) = L.banach_nlimit_const(sv, ejv)
        t1: tendsto_real(lambda n: inner(H, S(n), W(n)), inner(H, l, e(j)), sequentially) = inner_nlimit(h, sia, ea, li, ej, nl, cl)
        for n in nat:
            if j + 1 <= n:
                big: j + 1 <= n
                jl: j < n = by(arith, big)
                co: inner(H, S(n), e(j)) == cf(j) = hilbert_ortho_coeff(h, em, orth, unit, jl)
        ev1: all(implies(j + 1 <= n, inner(H, S(n), W(n)) == cf(j)) for n in nat) = auto(co)
        ex: any(all(implies(N <= n, inner(H, S(n), W(n)) == cf(j)) for n in nat) for N in nat) = by(ev1, witness=j + 1)
        ev: eventually(lambda n: inner(H, S(n), W(n)) == cf(j), sequentially) = by(L.eventually_sequentially, ex)
        t2: tendsto_real(lambda n: inner(H, S(n), W(n)), cf(j), sequentially) = L.reallim_eventually(ev)
        same: inner(H, l, e(j)) == cf(j) = L.reallim_unique(tl, t1, t2)
        sr: inner(H, x - l, e(j)) == inner(H, x, e(j)) - inner(H, l, e(j)) = inner_sub_left(h, hx, li, ej)
        oz: inner(H, x - l, e(j)) == 0 = by(linarith, sr, same)
    oa: all(inner(H, x - l, e(j)) == 0 for j in nat) = auto(oz)
    zz: inner(H, x - l, x - l) == 0 = by(tot, xl, oa)
    n0: nnorm(V, x - l) == 0 = hilbert_norm_zero(h, xl, zz)
    xv: x in nset(V) = by(ns, hx)
    nw = L.banach_nlimit_sequentially(sv, sva, lv)
    q: all(implies(0 < ep, any(all(implies(N <= n, nnorm(V, S(n) - l) < ep) for n in nat) for N in nat)) for ep in real) = by(nw, nl)
    for ep in real:
        if 0 < ep:
            epp: 0 < ep
            N, hN = choose(q(ep, epp))
            for n in nat:
                if N <= n:
                    nn2: N <= n
                    c1: nnorm(V, S(n) - l) < ep = by(hN(n), nn2)
                    sn: S(n) in nset(V) = sva
                    sm2: S(n) - l in nset(V) = L.ns_sub(sv, sn, lv)
                    lx: l - x in nset(V) = L.ns_sub(sv, lv, xv)
                    sum_: S(n) - x == S(n) - l + (l - x) = L.vs_regroup(hilbert_vset(h))
                    tri: nnorm(V, S(n) - l + (l - x)) <= nnorm(V, S(n) - l) + nnorm(V, l - x) = L.ns_triangle(sv, sm2, lx)
                    sw: nnorm(V, l - x) == nnorm(V, x - l) = L.vs_norm_swap(sv, lv, xv)
                    eqn: nnorm(V, S(n) - l + (l - x)) == nnorm(V, S(n) - x) = by(sum_)
                    res: nnorm(V, S(n) - x) < ep = by(linarith, c1, tri, sw, eqn, n0)
            ex2: any(all(implies(N <= n, nnorm(V, S(n) - x) < ep) for n in nat) for N in nat) = by(res, witness=N)
    q2: all(implies(0 < ep, any(all(implies(N <= n, nnorm(V, S(n) - x) < ep) for n in nat) for N in nat)) for ep in real) = auto(ex2)
    nwx = L.banach_nlimit_sequentially(sv, sva, xv)
    res_: nlimit(V, S, x, sequentially) = by(nwx, q2)
    return auto(res_)


@theorem(theory="hilbert_spaces")
def hilbert_norm_zero(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a):
    h, hx, z = given(is_semi_ispace(H), x in iset(H), inner(H, x, x) == 0)
    show(nnorm(inner_nspace(H), x) == 0)
    V = inner_nspace(H)
    a_: nnorm(V, x) == sqrt(inner(H, x, x)) = hilbert_norm(H, x)
    b: sqrt(inner(H, x, x)) == sqrt(0) = by(z)
    c: sqrt(0) == 0 = L.sqrt_0
    return by(a_, b, c)


# --- definite inner products -----------------------------------------------------------------------


@theorem(theory="hilbert_spaces")
def ispace_semi(H: "('a set, 'a ⇒ 'a ⇒ real) prod"):
    h = given(is_ispace(H))
    show(is_semi_ispace(H))
    return L.conjD1(L.is_ispace_def(h))


@theorem(theory="hilbert_spaces")
def ispace_eq(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, y: a):
    """In an inner product space two vectors whose difference has norm 0 are equal."""
    h, hx, hy, z = given(is_ispace(H), x in iset(H), y in iset(H), inner(H, x - y, x - y) == 0)
    show(x == y)
    V = inner_nspace(H)
    s: is_semi_ispace(H) = ispace_semi(h)
    n: is_nspace(V) = is_nspace_inner_nspace(h)
    ns = hilbert_nset(H)
    xv: x in nset(V) = by(ns, hx)
    yv: y in nset(V) = by(ns, hy)
    d: x - y in iset(H) = hilbert_sub_in(s, hx, hy)
    z2: nnorm(V, x - y) == 0 = hilbert_norm_zero(s, d, z)
    return L.vs_definite_eq(L.nspace_semi(n), L.nspace_definite(n), xv, yv, z2)


@theorem(theory="hilbert_spaces")
def is_nspace_inner_nspace(H: "('a set, 'a ⇒ 'a ⇒ real) prod"):
    """An inner product space is a normed space for the square root of the inner product."""
    h = given(is_ispace(H))
    show(is_nspace(inner_nspace(H)))
    V = inner_nspace(H)
    s: is_semi_ispace(H) = ispace_semi(h)
    c = L.conjD2(L.is_ispace_def(h))
    ns = hilbert_nset(H)
    for x in ha:
        if x in nset(V):
            xv: x in nset(V)
            xi: x in iset(H) = by(ns, xv)
            if nnorm(V, x) == 0:
                z: nnorm(V, x) == 0
                q: nnorm(V, x) * nnorm(V, x) == inner(H, x, x) = hilbert_norm_sq(s, xi)
                q0: nnorm(V, x) * nnorm(V, x) == 0 * nnorm(V, x) = by(z)
                q1: 0 * nnorm(V, x) == 0 = ring
                i0: inner(H, x, x) == 0 = linarith(q, q0, q1)
                r: x == scale(0, x) = by(c, xi, i0)
    k: all(implies(x in nset(V), implies(nnorm(V, x) == 0, x == scale(0, x))) for x in ha) = auto(r)
    d: is_definite(V) = by(L.is_definite_def, k)
    return L.nspace_intro(is_semi_nspace_inner_nspace(s), d)


@theorem(theory="hilbert_spaces")
def hilbert_semi(H: "('a set, 'a ⇒ 'a ⇒ real) prod"):
    h = given(is_hilbert(H))
    show(is_semi_hilbert(H))
    d = L.is_hilbert_def(h)
    i: is_ispace(H) = L.conjD1(d)
    b: is_banach(inner_nspace(H)) = L.conjD2(d)
    s: is_semi_ispace(H) = ispace_semi(i)
    c: is_semi_banach(inner_nspace(H)) = L.banach_semi(b)
    return by(L.is_semi_hilbert_def, L.conjI(s, c))


@theorem(theory="hilbert_spaces")
def hilbert_intro(H: "('a set, 'a ⇒ 'a ⇒ real) prod"):
    """An inner product space that is complete is a Hilbert space."""
    h, i = given(is_semi_hilbert(H), is_ispace(H))
    show(is_hilbert(H))
    c: is_semi_banach(inner_nspace(H)) = L.conjD2(L.is_semi_hilbert_def(h))
    d: is_definite(inner_nspace(H)) = L.nspace_definite(is_nspace_inner_nspace(i))
    b: is_banach(inner_nspace(H)) = L.banach_intro(c, d)
    return by(L.is_hilbert_def, L.conjI(i, b))


@theorem(theory="hilbert_spaces")
def is_ispace_vec_ispace(J: Set[b]):
    """The dot product on R^J is an inner product."""
    fin = given(finite(J))
    show(is_ispace(vec_ispace(J)))
    H = vec_ispace(J)
    s: is_semi_ispace(H) = is_semi_ispace_vec_ispace(fin)
    e: inner_nspace(H) == vec_space(J) = inner_nspace_vec_ispace(J)
    d0: is_definite(vec_space(J)) = L.is_definite_vec_space(fin)
    d: is_definite(inner_nspace(H)) = by(e, d0)
    dd = L.is_definite_def(d)
    ns = hilbert_nset(H)
    for x in Fn[b, real]:
        if x in iset(H):
            xi: x in iset(H)
            xv: x in nset(inner_nspace(H)) = by(ns, xi)
            if inner(H, x, x) == 0:
                z: inner(H, x, x) == 0
                z2: nnorm(inner_nspace(H), x) == 0 = hilbert_norm_zero(s, xi, z)
                r: x == scale(0, x) = by(dd, xv, z2)
    k: all(implies(x in iset(H), implies(inner(H, x, x) == 0, x == scale(0, x))) for x in Fn[b, real]) = auto(r)
    return by(L.is_ispace_def, L.conjI(s, k))


@theorem(theory="hilbert_spaces")
def is_hilbert_vec_ispace(J: Set[b]):
    """R^J with the dot product is a Hilbert space."""
    fin = given(finite(J))
    show(is_hilbert(vec_ispace(J)))
    s: is_semi_hilbert(vec_ispace(J)) = is_semi_hilbert_vec_ispace(fin)
    i: is_ispace(vec_ispace(J)) = is_ispace_vec_ispace(fin)
    return hilbert_intro(s, i)


@theorem(theory="hilbert_spaces")
def zero_form_not_inner():
    """The form 0 on the reals satisfies every law of an inner product except definiteness."""
    show(is_semi_ispace(Pair(Set[real].univ, Fn[real, real, real](lambda x, y: real(0)))) and ~is_ispace(Pair(Set[real].univ, Fn[real, real, real](lambda x, y: real(0)))))
    I = Fn[real, real, real](lambda x, y: real(0))
    H = Pair(Set[real].univ, I)
    es: iset(H) == Set[real].univ = by((L.iset_def, L.pair_fst_def_1))
    en: inner(H) == I = by((L.inner_def, L.pair_snd_def_1))
    for x in real:
        for y in real:
            i0: I(x, y) == 0 = auto
            g: inner(H, x, y) == 0 = by(en, i0)
    ga: all(inner(H, x, y) == 0 for x in real for y in real) = auto(g)
    for x in real:
        for y in real:
            z1: inner(H, x, y) == 0 = ga
            z2: inner(H, y, x) == 0 = ga
            sy: inner(H, x, y) == inner(H, y, x) = linarith(z1, z2)
            for z in real:
                a1: inner(H, x + y, z) == 0 = ga
                a2: inner(H, x, z) == 0 = ga
                a3: inner(H, y, z) == 0 = ga
                ad: inner(H, x + y, z) == inner(H, x, z) + inner(H, y, z) = linarith(a1, a2, a3)
            for c in real:
                c1: inner(H, scale(c, x), y) == 0 = ga
                c2: c * inner(H, x, y) == c * 0 = by(z1)
                c3: c * 0 == 0 = ring
                sc: inner(H, scale(c, x), y) == c * inner(H, x, y) = linarith(c1, c2, c3)
        p0: inner(H, x, x) == 0 = ga
        ps: 0 <= inner(H, x, x) = linarith(p0)
    b1: all(implies(x in iset(H), implies(y in iset(H), inner(H, x, y) == inner(H, y, x))) for x in real for y in real) = auto(sy)
    b2: all(implies(x in iset(H), implies(y in iset(H), implies(z in iset(H), inner(H, x + y, z) == inner(H, x, z) + inner(H, y, z)))) for x in real for y in real for z in real) = auto(ad)
    b3: all(implies(x in iset(H), implies(y in iset(H), inner(H, scale(c, x), y) == c * inner(H, x, y))) for c in real for x in real for y in real) = auto(sc)
    b4: all(implies(x in iset(H), 0 <= inner(H, x, x)) for x in real) = auto(ps)
    v0: is_vset(Set[real].univ) = L.is_vset_real
    v: is_vset(iset(H)) = by(es, v0)
    s: is_semi_ispace(H) = by(L.is_semi_ispace_def, L.conjI(v, L.conjI(b1, L.conjI(b2, L.conjI(b3, b4)))))
    if is_ispace(H):
        h: is_ispace(H)
        d = L.conjD2(L.is_ispace_def(h))
        m: real(1) in iset(H) = by(es, L.member_univ)
        o: inner(H, real(1), real(1)) == 0 = ga
        e: real(1) == scale(0, real(1)) = by(d, m, o)
        e2: scale(0, real(1)) == 0 * real(1) = L.real_scale_def
        no: False = linarith(e, e2)
    return L.conjI(s, L.negI(no))


@theorem(theory="hilbert_spaces")
def hilbert_projection_eq(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, p: a, q: a):
    """In an inner product space the projection onto a convex set is unique."""
    h, hx, hp, hq, a1, a2 = given(is_ispace(H), x in iset(H), p in iset(H), q in iset(H),
                                  inner(H, x - p, q - p) <= 0, inner(H, x - q, p - q) <= 0)
    show(p == q)
    z: inner(H, p - q, p - q) == 0 = hilbert_projection_unique(ispace_semi(h), hx, hp, hq, a1, a2)
    return ispace_eq(h, hp, hq, z)


@theorem(theory="hilbert_spaces")
def hilbert_riesz_eq(H: "('a set, 'a ⇒ 'a ⇒ real) prod", z: a, w: a):
    """In an inner product space the vector that represents a functional is unique."""
    h, hz, hw, same = given(is_ispace(H), z in iset(H), w in iset(H), all(implies(x in iset(H), inner(H, z, x) == inner(H, w, x)) for x in ha))
    show(z == w)
    n: inner(H, z - w, z - w) == 0 = hilbert_riesz_unique(ispace_semi(h), hz, hw, same)
    return ispace_eq(h, hz, hw, n)


@theorem(theory="hilbert_spaces")
def weak_limit_eq(H: "('a set, 'a ⇒ 'a ⇒ real) prod", u: "'t ⇒ 'a", l: a, k: a, net: "'t net"):
    """In an inner product space weak limits are unique."""
    h, tl, w1, w2 = given(is_ispace(H), ~(trivial_limit(net)), weak_limit(H, u, l, net), weak_limit(H, u, k, net))
    show(l == k)
    li: l in iset(H) = L.conjD1(weak_limit_parts(w1))
    ki: k in iset(H) = L.conjD1(weak_limit_parts(w2))
    n: inner(H, l - k, l - k) == 0 = weak_limit_unique(ispace_semi(h), tl, w1, w2)
    return ispace_eq(h, li, ki, n)


@theorem(theory="hilbert_spaces")
def hilbert_mono_of_steps(P: "nat ⇒ real", n: nat, m: nat):
    st = given(all(P(k) <= P(Suc(k)) for k in nat))
    show(implies(m <= n, P(m) <= P(n)))
    match n:
        case 0:
            if m <= 0:
                le: m <= 0
                e: m == 0 = by(arith, le)
                e0: P(m) == P(0) = by(e)
                rr: P(m) <= P(0) = by(linarith, e0)
            return auto(rr)
        case Suc(k):
            if m <= k + 1:
                le: m <= k + 1
                a_: P(k) <= P(k + 1) = st
                if m <= k:
                    mk: m <= k
                    b0: implies(m <= k, P(m) <= P(k)) = hilbert_mono_of_steps(P, k, m)
                    b: P(m) <= P(k) = by(b0, mk)
                    r1: P(m) <= P(k + 1) = by(linarith, a_, b)
                    rr: P(m) <= P(k + 1) = auto(r1)
                else:
                    nm: ~(m <= k)
                    e2: m == k + 1 = by(arith, nm, le)
                    e3: P(m) == P(k + 1) = by(e2)
                    rr: P(m) <= P(k + 1) = by(linarith, e3)
            return auto(rr)


@theorem(theory="hilbert_spaces")
def hilbert_expansion_cauchy(H: "('a set, 'a ⇒ 'a ⇒ real) prod", e: "nat ⇒ 'a", x: a, l0: real):
    """The partial sums of the expansion of x form a Cauchy sequence."""
    h, em, orth, unit, hx, conv = given(is_semi_ispace(H), all(e(i) in iset(H) for i in nat),
                                        all(implies(~(i == k), inner(H, e(i), e(k)) == 0) for i in nat for k in nat),
                                        all(inner(H, e(i), e(i)) == 1 for i in nat), x in iset(H),
                                        all(implies(0 < ep, any(all(implies(N <= n, abs(vec_psum(lambda i: inner(H, x, e(i)) * inner(H, x, e(i)), n) - l0) < ep) for n in nat) for N in nat)) for ep in real))
    show(all(implies(0 < ep, any(all(all(implies(N <= i, implies(N <= j, nnorm(inner_nspace(H), vec_psum(lambda k: scale(inner(H, x, e(k)), e(k)), i) - vec_psum(lambda k: scale(inner(H, x, e(k)), e(k)), j)) < ep)) for j in nat) for i in nat) for N in nat)) for ep in real))
    V = inner_nspace(H)
    sv: is_semi_nspace(V) = is_semi_nspace_inner_nspace(h)
    ns = hilbert_nset(H)
    cf = Fn[nat, real](lambda i: inner(H, x, e(i)))
    p = Fn[nat, real](lambda i: inner(H, x, e(i)) * inner(H, x, e(i)))
    u = Fn[nat, a](lambda i: scale(cf(i), e(i)))
    S = vec_psum(u)
    P = vec_psum(p)
    for i in nat:
        ei: e(i) in iset(H) = em
        ui: u(i) in iset(H) = hilbert_scale_in(h, ei)
    um: all(u(i) in iset(H) for i in nat) = auto(ui)
    for n in nat:
        si: S(n) in iset(H) = hilbert_psum_in(h, um)
        sm: S(n) in nset(V) = by(ns, si)
    for ep in real:
        if 0 < ep:
            epp: 0 < ep
            e2: 0 < ep * ep / 8 = by(linarith, L.real_lt_mul(epp, epp))
            N, hN = choose(conv(ep * ep / 8, e2))
            rf: N <= N = by(arith)
            cN: abs(P(N) - l0) < ep * ep / 8 = by(hN(N), rf)
            for i in nat:
                if N <= i:
                    le: N <= i
                    ci: abs(P(i) - l0) < ep * ep / 8 = by(hN(i), le)
                    tail: inner(H, S(i) - S(N), S(i) - S(N)) == P(i) - P(N) = hilbert_tail_square(h, em, orth, unit, hx, le)
                    a1: -(ep * ep / 8) < P(i) - l0 and P(i) - l0 < ep * ep / 8 = by(L.real_abs_lt, ci)
                    a2: -(ep * ep / 8) < P(N) - l0 and P(N) - l0 < ep * ep / 8 = by(L.real_abs_lt, cN)
                    lt: inner(H, S(i) - S(N), S(i) - S(N)) < ep * ep / 4 = by(linarith, tail, a1, a2)
                    si2: S(i) in iset(H) = hilbert_psum_in(h, um)
                    sN: S(N) in iset(H) = hilbert_psum_in(h, um)
                    w: S(i) - S(N) in iset(H) = hilbert_sub_in(h, si2, sN)
                    half: nnorm(V, S(i) - S(N)) < ep / 2 = hilbert_norm_below(h, w, epp, lt)
            for i in nat:
                for j in nat:
                    if N <= i:
                        hi: N <= i
                        if N <= j:
                            hj: N <= j
                            b1: nnorm(V, S(i) - S(N)) < ep / 2 = by(half(i), hi)
                            b2: nnorm(V, S(j) - S(N)) < ep / 2 = by(half(j), hj)
                            si3: S(i) in nset(V) = sm
                            sj3: S(j) in nset(V) = sm
                            sN3: S(N) in nset(V) = sm
                            d1: S(i) - S(N) in nset(V) = L.ns_sub(sv, si3, sN3)
                            d2: S(N) - S(j) in nset(V) = L.ns_sub(sv, sN3, sj3)
                            split: S(i) - S(j) == S(i) - S(N) + (S(N) - S(j)) = L.vs_regroup(hilbert_vset(h))
                            tri: nnorm(V, S(i) - S(N) + (S(N) - S(j))) <= nnorm(V, S(i) - S(N)) + nnorm(V, S(N) - S(j)) = L.ns_triangle(sv, d1, d2)
                            sw: nnorm(V, S(N) - S(j)) == nnorm(V, S(j) - S(N)) = L.vs_norm_swap(sv, sN3, sj3)
                            eqn: nnorm(V, S(i) - S(j)) == nnorm(V, S(i) - S(N) + (S(N) - S(j))) = by(split)
                            res: nnorm(V, S(i) - S(j)) < ep = by(linarith, b1, b2, tri, sw, eqn)
            ex: any(all(all(implies(N <= i, implies(N <= j, nnorm(V, S(i) - S(j)) < ep)) for j in nat) for i in nat) for N in nat) = by(res, witness=N)
    q: all(implies(0 < ep, any(all(all(implies(N <= i, implies(N <= j, nnorm(V, S(i) - S(j)) < ep)) for j in nat) for i in nat) for N in nat)) for ep in real) = auto(ex)
    return auto(q)


@theorem(theory="hilbert_spaces")
def hilbert_norm_below(H: "('a set, 'a ⇒ 'a ⇒ real) prod", x: a, ep: real):
    h, hx, epp, lt = given(is_semi_ispace(H), x in iset(H), 0 < ep, inner(H, x, x) < ep * ep / 4)
    show(nnorm(inner_nspace(H), x) < ep / 2)
    V = inner_nspace(H)
    sq: nnorm(V, x) * nnorm(V, x) == inner(H, x, x) = hilbert_norm_sq(h, hx)
    f: ep / 2 * (ep / 2) == ep * ep / 4 = ring
    l2: nnorm(V, x) * nnorm(V, x) < ep / 2 * (ep / 2) = by(linarith, sq, f, lt)
    hp: 0 < ep / 2 = linarith(epp)
    return hilbert_lt_root(hp, l2)


@theorem(theory="hilbert_spaces")
def hilbert_tail_square(H: "('a set, 'a ⇒ 'a ⇒ real) prod", e: "nat ⇒ 'a", x: a, N: nat, n: nat):
    h, em, orth, unit, hx = given(is_semi_ispace(H), all(e(i) in iset(H) for i in nat),
                                      all(implies(~(i == k), inner(H, e(i), e(k)) == 0) for i in nat for k in nat),
                                      all(inner(H, e(i), e(i)) == 1 for i in nat), x in iset(H))
    show(implies(N <= n, inner(H, vec_psum(lambda k: scale(inner(H, x, e(k)), e(k)), n) - vec_psum(lambda k: scale(inner(H, x, e(k)), e(k)), N),
               vec_psum(lambda k: scale(inner(H, x, e(k)), e(k)), n) - vec_psum(lambda k: scale(inner(H, x, e(k)), e(k)), N))
         == vec_psum(lambda k: inner(H, x, e(k)) * inner(H, x, e(k)), n) - vec_psum(lambda k: inner(H, x, e(k)) * inner(H, x, e(k)), N)))
    match n:
        case 0:
            if N <= 0:
                le: N <= 0
                cf = Fn[nat, real](lambda i: inner(H, x, e(i)))
                p = Fn[nat, real](lambda i: inner(H, x, e(i)) * inner(H, x, e(i)))
                u = Fn[nat, a](lambda i: scale(cf(i), e(i)))
                S = vec_psum(u)
                P = vec_psum(p)
                for i in nat:
                    ei: e(i) in iset(H) = em
                    ui: u(i) in iset(H) = hilbert_scale_in(h, ei)
                um: all(u(i) in iset(H) for i in nat) = auto(ui)
                vs = hilbert_vset(h)
                sN: S(N) in iset(H) = hilbert_psum_in(h, um)
                n0: N == 0 = by(arith, le)
                za: S(0) - S(N) == S(0) - S(0) = by(n0)
                zb: S(0) - S(0) == scale(0, S(0)) = L.vs_sub_self(vs)
                z: S(0) - S(N) == scale(0, S(0)) = by(za, zb)
                s0: S(0) in iset(H) = hilbert_psum_in(h, um)
                zz: scale(0, S(0)) in iset(H) = hilbert_scale_in(h, s0)
                o: inner(H, scale(0, S(0)), scale(0, S(0))) == 0 = inner_zero_left(h, s0, zz)
                pa: P(N) == P(0) = by(n0)
                pe: P(0) - P(N) == 0 = by(linarith, pa)
                l0: inner(H, S(0) - S(N), S(0) - S(N)) == 0 = by(z, o)
                rr: inner(H, vec_psum(lambda k: scale(inner(H, x, e(k)), e(k)), 0) - vec_psum(lambda k: scale(inner(H, x, e(k)), e(k)), N), vec_psum(lambda k: scale(inner(H, x, e(k)), e(k)), 0) - vec_psum(lambda k: scale(inner(H, x, e(k)), e(k)), N)) == vec_psum(lambda k: inner(H, x, e(k)) * inner(H, x, e(k)), 0) - vec_psum(lambda k: inner(H, x, e(k)) * inner(H, x, e(k)), N) = by(linarith, l0, pe)
            return auto(rr)
        case Suc(k):
            if N <= k + 1:
                le: N <= k + 1
                cf = Fn[nat, real](lambda i: inner(H, x, e(i)))
                p = Fn[nat, real](lambda i: inner(H, x, e(i)) * inner(H, x, e(i)))
                u = Fn[nat, a](lambda i: scale(cf(i), e(i)))
                S = vec_psum(u)
                P = vec_psum(p)
                for i in nat:
                    ei: e(i) in iset(H) = em
                    ui: u(i) in iset(H) = hilbert_scale_in(h, ei)
                um: all(u(i) in iset(H) for i in nat) = auto(ui)
                vs = hilbert_vset(h)
                sN: S(N) in iset(H) = hilbert_psum_in(h, um)
                a2_s: Suc(k) == k + 1 = by(arith)
                a2_0: S(Suc(k)) == S(k) + u(k) = L.vec_psum_def_2
                a2: S(k + 1) == S(k) + u(k) = by(a2_0, a2_s)
                pk_s: Suc(k) == k + 1 = by(arith)
                pk_0: P(Suc(k)) == P(k) + p(k) = L.vec_psum_def_2
                pk: P(k + 1) == P(k) + p(k) = by(pk_0, pk_s)
                if N <= k:
                    nk: N <= k
                    ih0: implies(N <= k, inner(H, S(k) - S(N), S(k) - S(N)) == P(k) - P(N)) = hilbert_tail_square(H, e, x, N, k)
                    ih: inner(H, S(k) - S(N), S(k) - S(N)) == P(k) - P(N) = by(ih0, nk)
                    sk: S(k) in iset(H) = hilbert_psum_in(h, um)
                    ek: e(k) in iset(H) = em
                    uk: u(k) in iset(H) = um
                    w: S(k) - S(N) in iset(H) = hilbert_sub_in(h, sk, sN)
                    split: S(k + 1) - S(N) == S(k) - S(N) + u(k) = by(a2, L.banach_vs_add_sub_swap(vs))
                    sq: inner(H, S(k) - S(N) + u(k), S(k) - S(N) + u(k)) == inner(H, S(k) - S(N), S(k) - S(N)) + 2 * inner(H, S(k) - S(N), u(k)) + inner(H, u(k), u(k)) = hilbert_sum_square(h, w, uk)
                    kk: k <= k = by(arith)
                    o1: inner(H, S(k), e(k)) == 0 = hilbert_ortho_later(h, em, orth, kk)
                    o2: inner(H, S(N), e(k)) == 0 = hilbert_ortho_later(h, em, orth, nk)
                    o3: inner(H, S(k) - S(N), e(k)) == inner(H, S(k), e(k)) - inner(H, S(N), e(k)) = inner_sub_left(h, sk, sN, ek)
                    o4: inner(H, S(k) - S(N), e(k)) == 0 = by(linarith, o1, o2, o3)
                    c1: inner(H, S(k) - S(N), u(k)) == cf(k) * inner(H, S(k) - S(N), e(k)) = inner_scale_right(h, w, ek)
                    c2a: cf(k) * inner(H, S(k) - S(N), e(k)) == cf(k) * 0 = by(o4)
                    c2b: cf(k) * 0 == 0 = ring
                    c2: cf(k) * inner(H, S(k) - S(N), e(k)) == 0 = by(c2a, c2b)
                    cross: inner(H, S(k) - S(N), u(k)) == 0 = by(c1, c2)
                    g1: inner(H, u(k), u(k)) == cf(k) * inner(H, e(k), u(k)) = inner_scale_left(h, ek, uk)
                    g2: inner(H, e(k), u(k)) == cf(k) * inner(H, e(k), e(k)) = inner_scale_right(h, ek, ek)
                    g3: inner(H, e(k), e(k)) == 1 = unit
                    g4a: cf(k) * inner(H, e(k), e(k)) == cf(k) * 1 = by(g3)
                    g4b: cf(k) * 1 == cf(k) = ring
                    g4: cf(k) * inner(H, e(k), e(k)) == cf(k) = by(g4a, g4b)
                    square: inner(H, u(k), u(k)) == p(k) = by(g1, g2, g4)
                    m: inner(H, S(k) - S(N) + u(k), S(k) - S(N) + u(k)) == P(k + 1) - P(N) = by(linarith, sq, ih, cross, square, pk)
                    r1: inner(H, S(k + 1) - S(N), S(k + 1) - S(N)) == P(k + 1) - P(N) = by(split, m)
                    rr: inner(H, vec_psum(lambda k: scale(inner(H, x, e(k)), e(k)), k + 1) - vec_psum(lambda k: scale(inner(H, x, e(k)), e(k)), N), vec_psum(lambda k: scale(inner(H, x, e(k)), e(k)), k + 1) - vec_psum(lambda k: scale(inner(H, x, e(k)), e(k)), N)) == vec_psum(lambda k: inner(H, x, e(k)) * inner(H, x, e(k)), k + 1) - vec_psum(lambda k: inner(H, x, e(k)) * inner(H, x, e(k)), N) = auto(r1)
                else:
                    nk2: ~(N <= k)
                    eq: N == k + 1 = by(arith, nk2, le)
                    eq2: k + 1 == N = by(arith, eq)
                    za2: S(k + 1) - S(N) == S(N) - S(N) = by(eq2)
                    zb2: S(N) - S(N) == scale(0, S(N)) = L.vs_sub_self(vs)
                    z2: S(k + 1) - S(N) == scale(0, S(N)) = by(za2, zb2)
                    zz2: scale(0, S(N)) in iset(H) = hilbert_scale_in(h, sN)
                    o5: inner(H, scale(0, S(N)), scale(0, S(N))) == 0 = inner_zero_left(h, sN, zz2)
                    pa2: P(k + 1) == P(N) = by(eq2)
                    pe2: P(k + 1) - P(N) == 0 = by(linarith, pa2)
                    l1: inner(H, S(k + 1) - S(N), S(k + 1) - S(N)) == 0 = by(z2, o5)
                    r2: inner(H, S(k + 1) - S(N), S(k + 1) - S(N)) == P(k + 1) - P(N) = by(linarith, l1, pe2)
                    rr: inner(H, vec_psum(lambda k: scale(inner(H, x, e(k)), e(k)), k + 1) - vec_psum(lambda k: scale(inner(H, x, e(k)), e(k)), N), vec_psum(lambda k: scale(inner(H, x, e(k)), e(k)), k + 1) - vec_psum(lambda k: scale(inner(H, x, e(k)), e(k)), N)) == vec_psum(lambda k: inner(H, x, e(k)) * inner(H, x, e(k)), k + 1) - vec_psum(lambda k: inner(H, x, e(k)) * inner(H, x, e(k)), N) = auto(r2)
            return auto(rr)


@theorem(theory="hilbert_spaces")
def hilbert_parseval(H: "('a set, 'a ⇒ 'a ⇒ real) prod", e: "nat ⇒ 'a", x: a):
    """Parseval's identity for a complete orthonormal sequence."""
    hh, em, orth, unit, tot, hx = given(is_semi_hilbert(H), all(e(i) in iset(H) for i in nat),
                                        all(implies(~(i == k), inner(H, e(i), e(k)) == 0) for i in nat for k in nat),
                                        all(inner(H, e(i), e(i)) == 1 for i in nat),
                                        all(implies(y in iset(H), implies(all(inner(H, y, e(i)) == 0 for i in nat), inner(H, y, y) == 0)) for y in ha),
                                        x in iset(H))
    show(tendsto_real(lambda n: vec_psum(lambda i: inner(H, x, e(i)) * inner(H, x, e(i)), n), inner(H, x, x), sequentially))
    d = L.is_semi_hilbert_def(hh)
    h: is_semi_ispace(H) = L.conjD1(d)
    V = inner_nspace(H)
    cf = Fn[nat, real](lambda i: inner(H, x, e(i)))
    p = Fn[nat, real](lambda i: inner(H, x, e(i)) * inner(H, x, e(i)))
    u = Fn[nat, a](lambda i: scale(cf(i), e(i)))
    S = vec_psum(u)
    P = vec_psum(p)
    lim: nlimit(V, S, x, sequentially) = hilbert_expansion(hh, em, orth, unit, tot, hx)
    for i in nat:
        ei: e(i) in iset(H) = em
        ui: u(i) in iset(H) = hilbert_scale_in(h, ei)
    um: all(u(i) in iset(H) for i in nat) = auto(ui)
    for n in nat:
        si: S(n) in iset(H) = hilbert_psum_in(h, um)
    sia: all(S(n) in iset(H) for n in nat) = auto(si)
    t: tendsto_real(lambda n: inner(H, x - S(n), x - S(n)), inner(H, x - x, x - x), sequentially) = hilbert_residual_limit(h, sia, hx, lim)
    z0: x - x == scale(0, x) = L.vs_sub_self(hilbert_vset(h))
    zx: scale(0, x) in iset(H) = hilbert_scale_in(h, hx)
    z1: inner(H, scale(0, x), scale(0, x)) == 0 = inner_zero_left(h, hx, zx)
    z2: inner(H, x - x, x - x) == 0 = by(z0, z1)
    t0: tendsto_real(lambda n: inner(H, x - S(n), x - S(n)), 0, sequentially) = by(z2, t)
    for n in nat:
        idn: inner(H, x - S(n), x - S(n)) == inner(H, x, x) - P(n) + vec_psum(lambda i: (cf(i) - inner(H, x, e(i))) * (cf(i) - inner(H, x, e(i))), n) = hilbert_ortho_identity(h, em, orth, unit, hx)
        q = Fn[nat, real](lambda i: (cf(i) - inner(H, x, e(i))) * (cf(i) - inner(H, x, e(i))))
        for i in nat:
            zq: q(i) == 0 = ring
        qz: all(q(i) == 0 for i in nat) = auto(zq)
        sq: vec_psum(q, n) == 0 = hilbert_psum_zero(qz)
        eqn: P(n) == inner(H, x, x) - inner(H, x - S(n), x - S(n)) = by(linarith, idn, sq)
    fe: Fn[nat, real](lambda n: P(n)) == Fn[nat, real](lambda n: inner(H, x, x) - inner(H, x - S(n), x - S(n))) = L.extension(eqn)
    c: tendsto_real(lambda n: inner(H, x, x), inner(H, x, x), sequentially) = L.reallim_const
    s: tendsto_real(lambda n: inner(H, x, x) - inner(H, x - S(n), x - S(n)), inner(H, x, x) - 0, sequentially) = L.reallim_sub(c, t0)
    z3: inner(H, x, x) - 0 == inner(H, x, x) = ring
    s2: tendsto_real(lambda n: P(n), inner(H, x, x), sequentially) = by(fe, z3, s)
    return auto(s2)


@theorem(theory="hilbert_spaces")
def hilbert_residual_limit(H: "('a set, 'a ⇒ 'a ⇒ real) prod", f: "'t ⇒ 'a", x: a, net: "'t net"):
    h, fm, hx, lim = given(is_semi_ispace(H), all(f(k) in iset(H) for k in htimes), x in iset(H), nlimit(inner_nspace(H), f, x, net))
    show(tendsto_real(lambda k: inner(H, x - f(k), x - f(k)), inner(H, x - x, x - x), net))
    V = inner_nspace(H)
    sv: is_semi_nspace(V) = is_semi_nspace_inner_nspace(h)
    ns = hilbert_nset(H)
    xv: x in nset(V) = by(ns, hx)
    W = Fn["'t", a](lambda k: x)
    wm: all(W(k) in iset(H) for k in htimes) = auto(hx)
    wv: all(W(k) in nset(V) for k in htimes) = by(ns, wm)
    fv: all(f(k) in nset(V) for k in htimes) = by(ns, fm)
    cl: nlimit(V, W, x, net) = L.banach_nlimit_const(sv, xv)
    sl: nlimit(V, lambda k: W(k) - f(k), x - x, net) = L.banach_nlimit_sub(sv, wv, fv, xv, xv, cl, lim, f=W, g=f)
    for k in htimes:
        fk: f(k) in iset(H) = fm
        m: x - f(k) in iset(H) = hilbert_sub_in(h, hx, fk)
    mm: all(x - f(k) in iset(H) for k in htimes) = auto(m)
    xx: x - x in iset(H) = hilbert_sub_in(h, hx, hx)
    r: tendsto_real(lambda k: inner(H, x - f(k), x - f(k)), inner(H, x - x, x - x), net) = inner_nlimit(h, mm, mm, xx, xx, sl, sl)
    return auto(r)



@theorem(theory="hilbert_spaces")
def hilbert_sub_sum(S: Set[a], x: a, y: a, z: a):
    """Subtracting a sum is subtracting the terms one after the other."""
    h = given(is_vset(S))
    show(x - (y + z) == x - y - z)
    d = L.is_vset_def(h)
    ax = L.conjD1(d)
    r1 = L.conjD2(ax)
    assoc = L.conjD1(r1)
    r2 = L.conjD2(r1)
    r3 = L.conjD2(r2)
    r4 = L.conjD2(r3)
    r5 = L.conjD2(r4)
    r6 = L.conjD2(r5)
    r7 = L.conjD2(r6)
    a1: x - (y + z) == x + scale(-1, y + z) = L.vs_minus(h)
    a2: x - y == x + scale(-1, y) = L.vs_minus(h)
    a3: x - y - z == x - y + scale(-1, z) = L.vs_minus(h)
    a4: scale(-1, y + z) == scale(-1, y) + scale(-1, z) = r7
    a5: x + scale(-1, y) + scale(-1, z) == x + (scale(-1, y) + scale(-1, z)) = assoc
    return by(a1, a2, a3, a4, a5)


NEW = [
    ('hilbert_iter',
     {'name': 'hilbert_le_abs', 'ty': 'thm', 'vars': {'x': 'real'}, 'prop': 'x ≤ abs x ∧ -(abs x) ≤ x'}),
    ('hilbert_le_abs',
     {'name': 'hilbert_abs_sq', 'ty': 'thm', 'vars': {'x': 'real'}, 'prop': 'abs x * abs x = x * x'}),
    ('hilbert_abs_sq',
     {'name': 'hilbert_vset', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod"}, 'prop': 'is_semi_ispace H ⟶ is_vset (iset H)'}),
    ('hilbert_vset',
     {'name': 'inner_comm', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H x y = inner H y x'}),
    ('inner_comm',
     {'name': 'inner_add_left', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a", 'z': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ z ∈ iset H ⟶ inner H (x + y) z = inner H x z + inner H y z'}),
    ('inner_add_left',
     {'name': 'inner_scale_left', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'c0': 'real', 'x': "'a", 'y': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H (scale c0 x) y = c0 * inner H x y'}),
    ('inner_scale_left',
     {'name': 'inner_self_nonneg', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ 0 ≤ inner H x x'}),
    ('inner_self_nonneg',
     {'name': 'hilbert_add_in', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ x + y ∈ iset H'}),
    ('hilbert_add_in',
     {'name': 'hilbert_scale_in', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'c0': 'real', 'x': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ scale c0 x ∈ iset H'}),
    ('hilbert_scale_in',
     {'name': 'hilbert_sub_in', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ x - y ∈ iset H'}),
    ('hilbert_sub_in',
     {'name': 'inner_add_right', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a", 'z': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ z ∈ iset H ⟶ inner H z (x + y) = inner H z x + inner H z y'}),
    ('inner_add_right',
     {'name': 'inner_scale_right', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'c0': 'real', 'x': "'a", 'y': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H x (scale c0 y) = c0 * inner H x y'}),
    ('inner_scale_right',
     {'name': 'inner_zero_left', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H (scale 0 x) y = 0'}),
    ('inner_zero_left',
     {'name': 'inner_sub_left', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a", 'z': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ z ∈ iset H ⟶ inner H (x - y) z = inner H x z - inner H y z'}),
    ('inner_sub_left',
     {'name': 'inner_sub_right', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a", 'z': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ z ∈ iset H ⟶ inner H z (x - y) = inner H z x - inner H z y'}),
    ('inner_sub_right',
     {'name': 'inner_square', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a", 'c0': 'real', 'd0': 'real'}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H (scale c0 x + scale d0 y) (scale c0 x + scale d0 y) = c0 * c0 * inner H x x + 2 * c0 * d0 * inner H x y + d0 * d0 * inner H y y'}),
    ('inner_square',
     {'name': 'hilbert_quadratic', 'ty': 'thm', 'vars': {'p': 'real', 'q': 'real', 'r': 'real'}, 'prop': '(∀s. 0 ≤ p - 2 * s * q + s * s * r) ⟶ 0 ≤ r ⟶ 0 ≤ p ⟶ q * q ≤ p * r'}),
    ('hilbert_quadratic',
     {'name': 'hilbert_cs_square', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H x y * inner H x y ≤ inner H x x * inner H y y'}),
    ('hilbert_cs_square',
     {'name': 'inner_zero_norm', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H x x = 0 ⟶ inner H x y = 0'}),
    ('inner_zero_norm',
     {'name': 'hilbert_nset', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod"}, 'prop': 'nset (inner_nspace H) = iset H'}),
    ('hilbert_nset',
     {'name': 'hilbert_nnorm', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod"}, 'prop': 'nnorm (inner_nspace H) = (λx. sqrt (inner H x x))'}),
    ('hilbert_nnorm',
     {'name': 'hilbert_norm', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a"}, 'prop': 'nnorm (inner_nspace H) x = sqrt (inner H x x)'}),
    ('hilbert_norm',
     {'name': 'hilbert_norm_nonneg', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ 0 ≤ nnorm (inner_nspace H) x'}),
    ('hilbert_norm_nonneg',
     {'name': 'hilbert_norm_sq', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ nnorm (inner_nspace H) x * nnorm (inner_nspace H) x = inner H x x'}),
    ('hilbert_norm_sq',
     {'name': 'hilbert_abs_root', 'ty': 'thm', 'vars': {'r': 'real', 'q': 'real'}, 'prop': '0 ≤ r ⟶ q * q ≤ r * r ⟶ abs q ≤ r'}),
    ('hilbert_abs_root',
     {'name': 'inner_cauchy_schwarz', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ abs (inner H x y) ≤ nnorm (inner_nspace H) x * nnorm (inner_nspace H) y'}),
    ('inner_cauchy_schwarz',
     {'name': 'hilbert_norm_scale', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'c0': 'real', 'x': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ nnorm (inner_nspace H) (scale c0 x) = abs c0 * nnorm (inner_nspace H) x'}),
    ('hilbert_norm_scale',
     {'name': 'hilbert_sum_square', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H (x + y) (x + y) = inner H x x + 2 * inner H x y + inner H y y'}),
    ('hilbert_sum_square',
     {'name': 'hilbert_triangle', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ nnorm (inner_nspace H) (x + y) ≤ nnorm (inner_nspace H) x + nnorm (inner_nspace H) y'}),
    ('hilbert_triangle',
     {'name': 'is_semi_nspace_inner_nspace', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod"}, 'prop': 'is_semi_ispace H ⟶ is_semi_nspace (inner_nspace H)'}),
    ('is_semi_nspace_inner_nspace',
     {'name': 'hilbert_diff_square', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H (x - y) (x - y) = inner H x x - 2 * inner H x y + inner H y y'}),
    ('hilbert_diff_square',
     {'name': 'inner_parallelogram', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H (x + y) (x + y) + inner H (x - y) (x - y) = 2 * inner H x x + 2 * inner H y y'}),
    ('inner_parallelogram',
     {'name': 'inner_polarization', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ 4 * inner H x y = inner H (x + y) (x + y) - inner H (x - y) (x - y)'}),
    ('inner_polarization',
     {'name': 'inner_pythagoras', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H x y = 0 ⟶ inner H (x + y) (x + y) = inner H x x + inner H y y'}),
    ('inner_pythagoras',
     {'name': 'hilbert_tendsto_of_null', 'ty': 'thm', 'vars': {'f': "'t ⇒ real", 'l': 'real', 'net': "'t net"}, 'prop': 'tendsto_real (λx. f x - l) 0 net ⟶ tendsto_real f l net'}),
    ('hilbert_tendsto_of_null',
     {'name': 'inner_nlimit', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'g': "'t ⇒ 'a", 'l': "'a", 'k': "'a", 'net': "'t net"}, 'prop': 'is_semi_ispace H ⟶ (∀x. f x ∈ iset H) ⟶ (∀x. g x ∈ iset H) ⟶ l ∈ iset H ⟶ k ∈ iset H ⟶ nlimit (inner_nspace H) f l net ⟶ nlimit (inner_nspace H) g k net ⟶ tendsto_real (λx. inner H (f x) (g x)) (inner H l k) net'}),
    ('inner_nlimit',
     {'name': 'ncomplete_of_nclosed', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'C': "'a set"}, 'prop': 'is_semi_banach V ⟶ nclosed V C ⟶ ncomplete_in V C'}),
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
     {'name': 'hilbert_dist_inf', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'C': "'a set", 'x': "'a"}, 'prop': 'is_semi_ispace H ⟶ (∀z. z ∈ C ⟶ z ∈ iset H) ⟶ (∃z. z ∈ C) ⟶ x ∈ iset H ⟶ (∃d. 0 ≤ d ∧ (∀z. z ∈ C ⟶ d ≤ inner H (x - z) (x - z)) ∧ (∀e. 0 < e ⟶ (∃z. z ∈ C ∧ inner H (x - z) (x - z) < d + e)))'}),
    ('hilbert_dist_inf',
     {'name': 'hilbert_mid_vec', 'ty': 'thm', 'vars': {'S': "'a set", 'x': "'a", 'p': "'a", 'q': "'a"}, 'prop': 'is_vset S ⟶ x - (scale (1 / 2) p + scale (1 - 1 / 2) q) = scale (1 / 2) (x - p) + scale (1 / 2) (x - q)'}),
    ('hilbert_mid_vec',
     {'name': 'hilbert_diff_diff', 'ty': 'thm', 'vars': {'S': "'a set", 'x': "'a", 'p': "'a", 'q': "'a"}, 'prop': 'is_vset S ⟶ x - q - (x - p) = p - q'}),
    ('hilbert_diff_diff',
     {'name': 'hilbert_midpoint_gap', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'C': "'a set", 'x': "'a", 'p': "'a", 'q': "'a", 'd': 'real'}, 'prop': 'is_semi_ispace H ⟶ (∀z. z ∈ C ⟶ z ∈ iset H) ⟶ vec_convex C ⟶ x ∈ iset H ⟶ p ∈ C ⟶ q ∈ C ⟶ (∀z. z ∈ C ⟶ d ≤ inner H (x - z) (x - z)) ⟶ inner H (p - q) (p - q) ≤ 2 * inner H (x - p) (x - p) + 2 * inner H (x - q) (x - q) - 4 * d'}),
    ('hilbert_midpoint_gap',
     {'name': 'hilbert_lt_root', 'ty': 'thm', 'vars': {'r': 'real', 'q': 'real'}, 'prop': '0 < r ⟶ q * q < r * r ⟶ q < r'}),
    ('hilbert_lt_root',
     {'name': 'hilbert_le_eps', 'ty': 'thm', 'vars': {'p': 'real', 'd': 'real'}, 'prop': '(∀e. 0 < e ⟶ p ≤ d + e) ⟶ p ≤ d'}),
    ('hilbert_le_eps',
     {'name': 'hilbert_nearest_exists', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'C': "'a set", 'x': "'a"}, 'prop': 'is_semi_ispace H ⟶ (∀z. z ∈ C ⟶ z ∈ iset H) ⟶ vec_convex C ⟶ ncomplete_in (inner_nspace H) C ⟶ (∃z. z ∈ C) ⟶ x ∈ iset H ⟶ (∃p. p ∈ C ∧ (∀z. z ∈ C ⟶ inner H (x - p) (x - p) ≤ inner H (x - z) (x - z)))'}),
    ('hilbert_nearest_exists',
     {'name': 'hilbert_nq_le', 'ty': 'thm', 'vars': {'k': 'real', 'q': 'real'}, 'prop': 'k < q ⟶ 0 ≤ q - k'}),
    ('hilbert_nq_le',
     {'name': 'hilbert_small_slope', 'ty': 'thm', 'vars': {'k': 'real', 'q': 'real'}, 'prop': '(∀s. 0 < s ⟶ s ≤ 1 ⟶ 2 * k ≤ s * q) ⟶ 0 ≤ q ⟶ k ≤ 0'}),
    ('hilbert_small_slope',
     {'name': 'hilbert_seg_vec', 'ty': 'thm', 'vars': {'S': "'a set", 'x': "'a", 'z': "'a", 'p': "'a", 's': 'real'}, 'prop': 'is_vset S ⟶ x - (scale s z + scale (1 - s) p) = scale s (x - z) + scale (1 - s) (x - p)'}),
    ('hilbert_seg_vec',
     {'name': 'hilbert_factor', 'ty': 'thm', 'vars': {'s': 'real', 'k': 'real', 'q': 'real'}, 'prop': '0 < s ⟶ 0 ≤ s * (s * q - 2 * k) ⟶ 2 * k ≤ s * q'}),
    ('hilbert_factor',
     {'name': 'hilbert_nearest_ineq', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'C': "'a set", 'x': "'a", 'p': "'a", 'z': "'a"}, 'prop': 'is_semi_ispace H ⟶ (∀w. w ∈ C ⟶ w ∈ iset H) ⟶ vec_convex C ⟶ x ∈ iset H ⟶ p ∈ C ⟶ z ∈ C ⟶ (∀w. w ∈ C ⟶ inner H (x - p) (x - p) ≤ inner H (x - w) (x - w)) ⟶ inner H (x - p) (z - p) ≤ 0'}),
    ('hilbert_nearest_ineq',
     {'name': 'hilbert_sub_cancel', 'ty': 'thm', 'vars': {'S': "'a set", 'x': "'a", 'p': "'a", 'z': "'a"}, 'prop': 'is_vset S ⟶ x - p - (z - p) = x - z'}),
    ('hilbert_sub_cancel',
     {'name': 'hilbert_ineq_nearest', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'p': "'a", 'z': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ p ∈ iset H ⟶ z ∈ iset H ⟶ inner H (x - p) (z - p) ≤ 0 ⟶ inner H (x - p) (x - p) ≤ inner H (x - z) (x - z)'}),
    ('hilbert_ineq_nearest',
     {'name': 'hilbert_projection', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'C': "'a set", 'x': "'a"}, 'prop': 'is_semi_ispace H ⟶ (∀z. z ∈ C ⟶ z ∈ iset H) ⟶ vec_convex C ⟶ ncomplete_in (inner_nspace H) C ⟶ (∃z. z ∈ C) ⟶ x ∈ iset H ⟶ (∃p. p ∈ C ∧ (∀z. z ∈ C ⟶ nnorm (inner_nspace H) (x - p) ≤ nnorm (inner_nspace H) (x - z)) ∧ (∀z. z ∈ C ⟶ inner H (x - p) (z - p) ≤ 0))'}),
    ('hilbert_projection',
     {'name': 'hilbert_neg_diff', 'ty': 'thm', 'vars': {'S': "'a set", 'p': "'a", 'q': "'a"}, 'prop': 'is_vset S ⟶ scale (-1) (p - q) = q - p'}),
    ('hilbert_neg_diff',
     {'name': 'hilbert_projection_unique', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'p': "'a", 'q': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ p ∈ iset H ⟶ q ∈ iset H ⟶ inner H (x - p) (q - p) ≤ 0 ⟶ inner H (x - q) (p - q) ≤ 0 ⟶ inner H (p - q) (p - q) = 0'}),
    ('hilbert_projection_unique',
     {'name': 'hilbert_proj_orthogonal', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'C': "'a set", 'x': "'a", 'p': "'a", 'y': "'a"}, 'prop': 'is_semi_ispace H ⟶ (∀z. z ∈ C ⟶ z ∈ iset H) ⟶ (∀z. ∀w. z ∈ C ⟶ w ∈ C ⟶ z + w ∈ C) ⟶ (∀c0. ∀z. z ∈ C ⟶ scale c0 z ∈ C) ⟶ x ∈ iset H ⟶ p ∈ C ⟶ y ∈ C ⟶ (∀z. z ∈ C ⟶ inner H (x - p) (z - p) ≤ 0) ⟶ inner H (x - p) y = 0'}),
    ('hilbert_proj_orthogonal',
     {'name': 'hilbert_proj_add', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a", 'p': "'a", 'q': "'a", 'z': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ p ∈ iset H ⟶ q ∈ iset H ⟶ z ∈ iset H ⟶ inner H (x - p) z = 0 ⟶ inner H (y - q) z = 0 ⟶ inner H (x + y - (p + q)) z = 0'}),
    ('hilbert_proj_add',
     {'name': 'hilbert_proj_scale', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'c0': 'real', 'x': "'a", 'p': "'a", 'z': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ p ∈ iset H ⟶ z ∈ iset H ⟶ inner H (x - p) z = 0 ⟶ inner H (scale c0 x - scale c0 p) z = 0'}),
    ('hilbert_proj_scale',
     {'name': 'hilbert_proj_norm', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'p': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ p ∈ iset H ⟶ inner H (x - p) p = 0 ⟶ nnorm (inner_nspace H) p ≤ nnorm (inner_nspace H) x'}),
    ('hilbert_proj_norm',
     {'name': 'hilbert_kernel_complete', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'f': "'a ⇒ real"}, 'prop': 'is_semi_hilbert H ⟶ bounded_linear (inner_nspace H) real_line f ⟶ ncomplete_in (inner_nspace H) ({x. x ∈ iset H ∧ f x = 0})'}),
    ('hilbert_kernel_complete',
     {'name': 'hilbert_riesz', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'f': "'a ⇒ real"}, 'prop': 'is_semi_hilbert H ⟶ bounded_linear (inner_nspace H) real_line f ⟶ (∃z. z ∈ iset H ∧ (∀x. x ∈ iset H ⟶ f x = inner H z x))'}),
    ('hilbert_riesz',
     {'name': 'hilbert_riesz_unique', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'z': "'a", 'w': "'a"}, 'prop': 'is_semi_ispace H ⟶ z ∈ iset H ⟶ w ∈ iset H ⟶ (∀x. x ∈ iset H ⟶ inner H z x = inner H w x) ⟶ inner H (z - w) (z - w) = 0'}),
    ('hilbert_riesz_unique',
     {'name': 'weak_limit_parts', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'u': "'t ⇒ 'a", 'l': "'a", 'net': "'t net"}, 'prop': 'weak_limit H u l net ⟶ l ∈ iset H ∧ eventually (λs. u s ∈ iset H) net ∧ (∀y. y ∈ iset H ⟶ tendsto_real (λs. inner H (u s) y) (inner H l y) net)'}),
    ('weak_limit_parts',
     {'name': 'weak_limit_intro', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'u': "'t ⇒ 'a", 'l': "'a", 'net': "'t net"}, 'prop': 'l ∈ iset H ⟶ (∀s. u s ∈ iset H) ⟶ (∀y. y ∈ iset H ⟶ tendsto_real (λs. inner H (u s) y) (inner H l y) net) ⟶ weak_limit H u l net'}),
    ('weak_limit_intro',
     {'name': 'weak_limit_unique', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'u': "'t ⇒ 'a", 'l': "'a", 'k': "'a", 'net': "'t net"}, 'prop': 'is_semi_ispace H ⟶ ¬(trivial_limit net) ⟶ weak_limit H u l net ⟶ weak_limit H u k net ⟶ inner H (l - k) (l - k) = 0'}),
    ('weak_limit_unique',
     {'name': 'weak_limit_strong', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'u': "'t ⇒ 'a", 'l': "'a", 'net': "'t net"}, 'prop': 'is_semi_ispace H ⟶ (∀s. u s ∈ iset H) ⟶ l ∈ iset H ⟶ nlimit (inner_nspace H) u l net ⟶ weak_limit H u l net'}),
    ('weak_limit_strong',
     {'name': 'hilbert_sqrt_null', 'ty': 'thm', 'vars': {'q': "'t ⇒ real", 'net': "'t net"}, 'prop': '(∀s. 0 ≤ q s) ⟶ tendsto_real (λs. q s * q s) 0 net ⟶ tendsto_real q 0 net'}),
    ('hilbert_sqrt_null',
     {'name': 'weak_limit_norm_strong', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'u': "'t ⇒ 'a", 'l': "'a", 'net': "'t net"}, 'prop': 'is_semi_ispace H ⟶ (∀s. u s ∈ iset H) ⟶ weak_limit H u l net ⟶ tendsto_real (λs. nnorm (inner_nspace H) (u s)) (nnorm (inner_nspace H) l) net ⟶ nlimit (inner_nspace H) u l net'}),
    ('weak_limit_norm_strong',
     {'name': 'hilbert_cancel_le', 'ty': 'thm', 'vars': {'c': 'real', 'n': 'real'}, 'prop': '0 ≤ c ⟶ 0 ≤ n ⟶ n * n ≤ c * n ⟶ n ≤ c'}),
    ('hilbert_cancel_le',
     {'name': 'weak_limit_norm_le', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'u': "'t ⇒ 'a", 'l': "'a", 'c': 'real', 'net': "'t net"}, 'prop': 'is_semi_ispace H ⟶ ¬(trivial_limit net) ⟶ weak_limit H u l net ⟶ 0 ≤ c ⟶ eventually (λs. nnorm (inner_nspace H) (u s) ≤ c) net ⟶ nnorm (inner_nspace H) l ≤ c'}),
    ('weak_limit_norm_le',
     {'name': 'weak_closed_point', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'C': "'a set", 'u': "'t ⇒ 'a", 'l': "'a", 'net': "'t net"}, 'prop': 'is_semi_ispace H ⟶ (∀z. z ∈ C ⟶ z ∈ iset H) ⟶ vec_convex C ⟶ ncomplete_in (inner_nspace H) C ⟶ ¬(trivial_limit net) ⟶ weak_limit H u l net ⟶ eventually (λs. u s ∈ C) net ⟶ (∃p. p ∈ C ∧ inner H (l - p) (l - p) = 0)'}),
    ('weak_closed_point',
     {'name': 'weak_closed', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'C': "'a set", 'u': "'t ⇒ 'a", 'l': "'a", 'net': "'t net"}, 'prop': 'is_semi_hilbert H ⟶ vec_convex C ⟶ nclosed (inner_nspace H) C ⟶ ¬(trivial_limit net) ⟶ weak_limit H u l net ⟶ eventually (λs. u s ∈ C) net ⟶ l ∈ C'}),
    ('weak_closed',
     {'name': 'hilbert_third_powers', 'ty': 'thm', 'vars': {'k': 'nat'}, 'prop': '0 < (1 / 3) ^ k ∧ (1 / 3) ^ Suc k = (1 / 3) ^ k / 3'}),
    ('hilbert_third_powers',
     {'name': 'hilbert_fast_dist', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod", 'x': "nat ⇒ 'a", 'c': 'nat ⇒ real', 'k': 'nat', 'm': 'nat'}, 'prop': 'is_semi_nspace V ⟶ (∀n. x n ∈ nset V) ⟶ (∀n. 0 ≤ c n) ⟶ (∀n. c (n + 1) ≤ c n / 3) ⟶ (∀n. nnorm V (x (n + 1) - x n) ≤ c n) ⟶ nnorm V (x (k + m) - x k) ≤ 3 / 2 * (c k - c (k + m))'}),
    ('hilbert_fast_dist',
     {'name': 'hilbert_signed_step', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'v': "'a", 'c': 'real'}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ v ∈ iset H ⟶ 0 ≤ c ⟶ 0 < nnorm (inner_nspace H) v ⟶ (∃y. y ∈ iset H ∧ nnorm (inner_nspace H) (y - x) ≤ c ∧ c * nnorm (inner_nspace H) v ≤ abs (inner H v y))'}),
    ('hilbert_signed_step',
     {'name': 'hilbert_iter_in', 'ty': 'thm', 'vars': {'g': "nat ⇒ 'a ⇒ 'a", 'x': "'a", 'S': "'a set", 'k': 'nat'}, 'prop': 'x ∈ S ⟶ (∀n. ∀y. y ∈ S ⟶ g n y ∈ S) ⟶ hilbert_iter g x k ∈ S'}),
    ('hilbert_iter_in',
     {'name': 'hilbert_le_of_eq', 'ty': 'thm', 'vars': {'c': 'nat ⇒ real'}, 'prop': '(∀k. c (k + 1) = c k / 3) ⟶ (∀k. c (k + 1) ≤ c k / 3)'}),
    ('hilbert_le_of_eq',
     {'name': 'hilbert_abs_diff', 'ty': 'thm', 'vars': {'z': 'real', 'x': 'real', 'y': 'real'}, 'prop': 'z = x - y ⟶ abs y ≤ abs x + abs z'}),
    ('hilbert_abs_diff',
     {'name': 'hilbert_uniform_bounded', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'u': "nat ⇒ 'a"}, 'prop': 'is_semi_hilbert H ⟶ (∀n. u n ∈ iset H) ⟶ (∀y. y ∈ iset H ⟶ (∃B. ∀n. abs (inner H (u n) y) ≤ B)) ⟶ (∃B. ∀n. nnorm (inner_nspace H) (u n) ≤ B)'}),
    ('hilbert_uniform_bounded',
     {'name': 'hilbert_real_line_all', 'ty': 'thm', 'vars': {'x': 'real'}, 'prop': 'x ∈ nset real_line'}),
    ('hilbert_real_line_all',
     {'name': 'hilbert_real_complete', 'ty': 'thm', 'vars': {'v': 'nat ⇒ real'}, 'prop': 'ncauchy real_line v ⟶ (∃l. tendsto_real v l sequentially)'}),
    ('hilbert_real_complete',
     {'name': 'weak_limit_bounded', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'u': "nat ⇒ 'a", 'l': "'a"}, 'prop': 'is_semi_hilbert H ⟶ (∀n. u n ∈ iset H) ⟶ weak_limit H u l sequentially ⟶ (∃B2. ∀n. nnorm (inner_nspace H) (u n) ≤ B2)'}),
    ('weak_limit_bounded',
     {'name': 'hilbert_bounded_subseq', 'ty': 'thm', 'vars': {'v': 'nat ⇒ real', 'b': 'real'}, 'prop': '(∀n. abs (v n) ≤ b) ⟶ (∃s. ∃l. (∀m. ∀n. m < n ⟶ s m < s n) ∧ tendsto_real (λn. v (s n)) l sequentially)'}),
    ('hilbert_bounded_subseq',
     {'name': 'hilbert_strict_ge', 'ty': 'thm', 'vars': {'s': 'nat ⇒ nat', 'n': 'nat'}, 'prop': '(∀i. ∀j. i < j ⟶ s i < s j) ⟶ n ≤ s n'}),
    ('hilbert_strict_ge',
     {'name': 'hilbert_nat_strict_copy', 'ty': 'thm', 'vars': {'r': 'nat ⇒ nat'}, 'prop': '(∀k. r k < r (Suc k)) ⟶ (∀i. ∀j. i < j ⟶ r i < r j)'}),
    ('hilbert_nat_strict_copy',
     {'name': 'hilbert_strict_of_steps', 'ty': 'thm', 'vars': {'r': 'nat ⇒ nat'}, 'prop': '(∀n. r n < r (n + 1)) ⟶ (∀i. ∀j. i < j ⟶ r i < r j)'}),
    ('hilbert_strict_of_steps',
     {'name': 'hilbert_tower_inc', 'ty': 'thm', 'vars': {'T': 'nat ⇒ nat ⇒ nat', 'd': 'nat ⇒ nat ⇒ nat', 'k': 'nat'}, 'prop': '(∀m. ∀n. m < n ⟶ T 0 m < T 0 n) ⟶ (∀j. ∀n. T (j + 1) n = T j (d j n)) ⟶ (∀j. ∀m. ∀n. m < n ⟶ d j m < d j n) ⟶ (∀m. ∀n. m < n ⟶ T k m < T k n)'}),
    ('hilbert_tower_inc',
     {'name': 'hilbert_tower_row', 'ty': 'thm', 'vars': {'A': 'nat ⇒ nat ⇒ real', 'T': 'nat ⇒ nat ⇒ nat', 'S': 'nat ⇒ (nat ⇒ nat) ⇒ nat ⇒ nat', 'k': 'nat'}, 'prop': '(∀j. ∀t. ∃l. (∀m. ∀n. m < n ⟶ S j t m < S j t n) ∧ tendsto_real (λn. A j (t (S j t n))) l sequentially) ⟶ T 0 = S 0 (λn. n) ⟶ (∀j. ∀n. T (j + 1) n = T j (S (j + 1) (T j) n)) ⟶ (∃l. tendsto_real (λn. A k (T k n)) l sequentially)'}),
    ('hilbert_tower_row',
     {'name': 'hilbert_tower_later', 'ty': 'thm', 'vars': {'T': 'nat ⇒ nat ⇒ nat', 'd': 'nat ⇒ nat ⇒ nat', 'k': 'nat', 'j': 'nat', 'n': 'nat'}, 'prop': '(∀i. ∀m. T (i + 1) m = T i (d i m)) ⟶ (∀i. ∀a1. ∀b1. a1 < b1 ⟶ d i a1 < d i b1) ⟶ (∃w. n ≤ w ∧ T (k + j) n = T k w)'}),
    ('hilbert_tower_later',
     {'name': 'hilbert_tower_diag', 'ty': 'thm', 'vars': {'T': 'nat ⇒ nat ⇒ nat', 'd': 'nat ⇒ nat ⇒ nat', 'k': 'nat'}, 'prop': '(∀i. ∀m. T (i + 1) m = T i (d i m)) ⟶ (∀i. ∀a1. ∀b1. a1 < b1 ⟶ d i a1 < d i b1) ⟶ (∀n. k ≤ n ⟶ (∃w. n ≤ w ∧ T n n = T k w))'}),
    ('hilbert_tower_diag',
     {'name': 'hilbert_tower_limit', 'ty': 'thm', 'vars': {'A': 'nat ⇒ nat ⇒ real', 'T': 'nat ⇒ nat ⇒ nat', 'k': 'nat', 'l': 'real'}, 'prop': 'tendsto_real (λn. A k (T k n)) l sequentially ⟶ (∀n. k ≤ n ⟶ (∃w. n ≤ w ∧ T n n = T k w)) ⟶ tendsto_real (λn. A k (T n n)) l sequentially'}),
    ('hilbert_tower_limit',
     {'name': 'hilbert_diagonal', 'ty': 'thm', 'vars': {'A': 'nat ⇒ nat ⇒ real', 'M': 'nat ⇒ real'}, 'prop': '(∀k. ∀n. abs (A k n) ≤ M k) ⟶ (∃r. (∀i. ∀j. i < j ⟶ r i < r j) ∧ (∀k. ∃l. tendsto_real (λn. A k (r n)) l sequentially))'}),
    ('hilbert_diagonal',
     {'name': 'hilbert_pair_bound', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'v': "'a", 'y': "'a", 'B': 'real'}, 'prop': 'is_semi_ispace H ⟶ v ∈ iset H ⟶ y ∈ iset H ⟶ nnorm (inner_nspace H) v ≤ B ⟶ abs (inner H v y) ≤ B * nnorm (inner_nspace H) y'}),
    ('hilbert_pair_bound',
     {'name': 'hilbert_bound_nonneg', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'v': "nat ⇒ 'a", 'B': 'real'}, 'prop': 'is_semi_ispace H ⟶ (∀n. v n ∈ iset H) ⟶ (∀n. nnorm (inner_nspace H) (v n) ≤ B) ⟶ 0 ≤ B'}),
    ('hilbert_bound_nonneg',
     {'name': 'hilbert_small_product', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'B': 'real', 'n': 'real', 'e': 'real', 'i': 'real', 'm': 'real'}, 'prop': 'is_semi_ispace H ⟶ 0 ≤ B ⟶ 0 ≤ n ⟶ 0 < e ⟶ 0 < i ⟶ i * (B + 1) = 1 ⟶ n = m ⟶ m < e * i / 4 ⟶ B * n ≤ e / 4'}),
    ('hilbert_small_product',
     {'name': 'hilbert_three', 'ty': 'thm', 'vars': {'p': 'real', 'q': 'real', 'c': 'real', 'x': 'real', 'y': 'real', 'z': 'real', 'b': 'real', 'd': 'real'}, 'prop': 'abs p ≤ x ⟶ p = y - q ⟶ abs (q - c) < d ⟶ x ≤ b ⟶ abs (y - c) ≤ b + d'}),
    ('hilbert_three',
     {'name': 'hilbert_real_close', 'ty': 'thm', 'vars': {'x': 'real', 'y': 'real', 'c': 'real', 'e': 'real'}, 'prop': '0 < e ⟶ abs (x - c) ≤ e / 4 + e / 8 ⟶ abs (y - c) ≤ e / 4 + e / 8 ⟶ nnorm real_line (x - y) < e'}),
    ('hilbert_real_close',
     {'name': 'hilbert_conv_closed', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'v': "nat ⇒ 'a", 'B': 'real'}, 'prop': 'is_semi_hilbert H ⟶ (∀n. v n ∈ iset H) ⟶ (∀n. nnorm (inner_nspace H) (v n) ≤ B) ⟶ nclosed (inner_nspace H) ({y. y ∈ iset H ∧ (∃c. tendsto_real (λn. inner H (v n) y) c sequentially)})'}),
    ('hilbert_conv_closed',
     {'name': 'hilbert_subspace_convex', 'ty': 'thm', 'vars': {'S': "'a set"}, 'prop': '(∀z. ∀w. z ∈ S ⟶ w ∈ S ⟶ z + w ∈ S) ⟶ (∀s. ∀z. z ∈ S ⟶ scale s z ∈ S) ⟶ vec_convex S'}),
    ('hilbert_subspace_convex',
     {'name': 'hilbert_conv_everywhere', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'v': "nat ⇒ 'a", 'B': 'real', 'y': "'a"}, 'prop': 'is_semi_hilbert H ⟶ (∀n. v n ∈ iset H) ⟶ (∀n. nnorm (inner_nspace H) (v n) ≤ B) ⟶ (∀m. ∃c. tendsto_real (λn. inner H (v n) (v m)) c sequentially) ⟶ y ∈ iset H ⟶ (∃c. tendsto_real (λn. inner H (v n) y) c sequentially)'}),
    ('hilbert_conv_everywhere',
     {'name': 'weak_compact', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'u': "nat ⇒ 'a", 'B': 'real'}, 'prop': 'is_semi_hilbert H ⟶ (∀n. u n ∈ iset H) ⟶ (∀n. nnorm (inner_nspace H) (u n) ≤ B) ⟶ (∃r. ∃l. (∀i. ∀j. i < j ⟶ r i < r j) ∧ weak_limit H (λn. u (r n)) l sequentially)'}),
    ('weak_compact',
     {'name': 'hilbert_vec_iset', 'ty': 'thm', 'vars': {'J': "'b set"}, 'prop': 'iset (vec_ispace J) = vecs J'}),
    ('hilbert_vec_iset',
     {'name': 'hilbert_vec_inner', 'ty': 'thm', 'vars': {'J': "'b set"}, 'prop': 'inner (vec_ispace J) = vec_dot J'}),
    ('hilbert_vec_inner',
     {'name': 'is_semi_ispace_vec_ispace', 'ty': 'thm', 'vars': {'J': "'b set"}, 'prop': 'finite J ⟶ is_semi_ispace (vec_ispace J)'}),
    ('is_semi_ispace_vec_ispace',
     {'name': 'inner_nspace_vec_ispace', 'ty': 'thm', 'vars': {'J': "'b set"}, 'prop': 'inner_nspace (vec_ispace J) = vec_space J'}),
    ('inner_nspace_vec_ispace',
     {'name': 'is_semi_hilbert_vec_ispace', 'ty': 'thm', 'vars': {'J': "'b set"}, 'prop': 'finite J ⟶ is_semi_hilbert (vec_ispace J)'}),
    ('is_semi_hilbert_vec_ispace',
     {'name': 'is_semi_hilbert_subspace', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'S': "'a set"}, 'prop': 'is_semi_ispace H ⟶ S ⊆ iset H ⟶ (∃z. z ∈ S) ⟶ (∀z. ∀w. z ∈ S ⟶ w ∈ S ⟶ z + w ∈ S) ⟶ (∀s. ∀z. z ∈ S ⟶ scale s z ∈ S) ⟶ ncomplete_in (inner_nspace H) S ⟶ is_semi_hilbert (Pair S (inner H))'}),
    ('is_semi_hilbert_subspace',
     {'name': 'hilbert_psum_in', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'u': "nat ⇒ 'a", 'n': 'nat'}, 'prop': 'is_semi_ispace H ⟶ (∀i. u i ∈ iset H) ⟶ vec_psum u n ∈ iset H'}),
    ('hilbert_psum_in',
     {'name': 'inner_vec_psum', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'u': "nat ⇒ 'a", 'y': "'a", 'n': 'nat'}, 'prop': 'is_semi_ispace H ⟶ (∀i. u i ∈ iset H) ⟶ y ∈ iset H ⟶ inner H (vec_psum u n) y = vec_psum (λi. inner H (u i) y) n'}),
    ('inner_vec_psum',
     {'name': 'hilbert_ortho_later', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'e': "nat ⇒ 'a", 'c': 'nat ⇒ real', 'j': 'nat', 'n': 'nat'}, 'prop': 'is_semi_ispace H ⟶ (∀i. e i ∈ iset H) ⟶ (∀i. ∀k. ¬(i = k) ⟶ inner H (e i) (e k) = 0) ⟶ n ≤ j ⟶ inner H (vec_psum (λi. scale (c i) (e i)) n) (e j) = 0'}),
    ('hilbert_ortho_later',
     {'name': 'hilbert_ortho_coeff', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'e': "nat ⇒ 'a", 'c': 'nat ⇒ real', 'j': 'nat', 'n': 'nat'}, 'prop': 'is_semi_ispace H ⟶ (∀i. e i ∈ iset H) ⟶ (∀i. ∀k. ¬(i = k) ⟶ inner H (e i) (e k) = 0) ⟶ (∀i. inner H (e i) (e i) = 1) ⟶ j < n ⟶ inner H (vec_psum (λi. scale (c i) (e i)) n) (e j) = c j'}),
    ('hilbert_ortho_coeff',
     {'name': 'hilbert_sub_sum', 'ty': 'thm', 'vars': {'S': "'a set", 'x': "'a", 'y': "'a", 'z': "'a"}, 'prop': 'is_vset S ⟶ x - (y + z) = x - y - z'}),
    ('hilbert_sub_sum',
     {'name': 'hilbert_ortho_identity', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'e': "nat ⇒ 'a", 'c': 'nat ⇒ real', 'x': "'a", 'n': 'nat'}, 'prop': 'is_semi_ispace H ⟶ (∀i. e i ∈ iset H) ⟶ (∀i. ∀k. ¬(i = k) ⟶ inner H (e i) (e k) = 0) ⟶ (∀i. inner H (e i) (e i) = 1) ⟶ x ∈ iset H ⟶ inner H (x - vec_psum (λi. scale (c i) (e i)) n) (x - vec_psum (λi. scale (c i) (e i)) n) = inner H x x - vec_psum (λi. inner H x (e i) * inner H x (e i)) n + vec_psum (λi. (c i - inner H x (e i)) * (c i - inner H x (e i))) n'}),
    ('hilbert_ortho_identity',
     {'name': 'hilbert_psum_nonneg', 'ty': 'thm', 'vars': {'q': 'nat ⇒ real', 'n': 'nat'}, 'prop': '(∀i. 0 ≤ q i) ⟶ 0 ≤ vec_psum q n'}),
    ('hilbert_psum_nonneg',
     {'name': 'hilbert_psum_zero', 'ty': 'thm', 'vars': {'q': 'nat ⇒ real', 'n': 'nat'}, 'prop': '(∀i. q i = 0) ⟶ vec_psum q n = 0'}),
    ('hilbert_psum_zero',
     {'name': 'hilbert_bessel', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'e': "nat ⇒ 'a", 'x': "'a", 'n': 'nat'}, 'prop': 'is_semi_ispace H ⟶ (∀i. e i ∈ iset H) ⟶ (∀i. ∀k. ¬(i = k) ⟶ inner H (e i) (e k) = 0) ⟶ (∀i. inner H (e i) (e i) = 1) ⟶ x ∈ iset H ⟶ vec_psum (λi. inner H x (e i) * inner H x (e i)) n ≤ inner H x x'}),
    ('hilbert_bessel',
     {'name': 'hilbert_best_approx', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'e': "nat ⇒ 'a", 'c': 'nat ⇒ real', 'x': "'a", 'n': 'nat'}, 'prop': 'is_semi_ispace H ⟶ (∀i. e i ∈ iset H) ⟶ (∀i. ∀k. ¬(i = k) ⟶ inner H (e i) (e k) = 0) ⟶ (∀i. inner H (e i) (e i) = 1) ⟶ x ∈ iset H ⟶ inner H (x - vec_psum (λi. scale (inner H x (e i)) (e i)) n) (x - vec_psum (λi. scale (inner H x (e i)) (e i)) n) ≤ inner H (x - vec_psum (λi. scale (c i) (e i)) n) (x - vec_psum (λi. scale (c i) (e i)) n)'}),
    ('hilbert_best_approx',
     {'name': 'hilbert_tail_square', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'e': "nat ⇒ 'a", 'x': "'a", 'N': 'nat', 'n': 'nat'}, 'prop': 'is_semi_ispace H ⟶ (∀i. e i ∈ iset H) ⟶ (∀i. ∀k. ¬(i = k) ⟶ inner H (e i) (e k) = 0) ⟶ (∀i. inner H (e i) (e i) = 1) ⟶ x ∈ iset H ⟶ N ≤ n ⟶ inner H (vec_psum (λk. scale (inner H x (e k)) (e k)) n - vec_psum (λk. scale (inner H x (e k)) (e k)) N) (vec_psum (λk. scale (inner H x (e k)) (e k)) n - vec_psum (λk. scale (inner H x (e k)) (e k)) N) = vec_psum (λk. inner H x (e k) * inner H x (e k)) n - vec_psum (λk. inner H x (e k) * inner H x (e k)) N'}),
    ('hilbert_tail_square',
     {'name': 'hilbert_norm_below', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'ep': 'real'}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ 0 < ep ⟶ inner H x x < ep * ep / 4 ⟶ nnorm (inner_nspace H) x < ep / 2'}),
    ('hilbert_norm_below',
     {'name': 'hilbert_expansion_cauchy', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'e': "nat ⇒ 'a", 'x': "'a", 'l0': 'real'}, 'prop': 'is_semi_ispace H ⟶ (∀i. e i ∈ iset H) ⟶ (∀i. ∀k. ¬(i = k) ⟶ inner H (e i) (e k) = 0) ⟶ (∀i. inner H (e i) (e i) = 1) ⟶ x ∈ iset H ⟶ (∀ep. 0 < ep ⟶ (∃N. ∀n. N ≤ n ⟶ abs (vec_psum (λi. inner H x (e i) * inner H x (e i)) n - l0) < ep)) ⟶ (∀ep. 0 < ep ⟶ (∃N. ∀i. ∀j. N ≤ i ⟶ N ≤ j ⟶ nnorm (inner_nspace H) (vec_psum (λk. scale (inner H x (e k)) (e k)) i - vec_psum (λk. scale (inner H x (e k)) (e k)) j) < ep))'}),
    ('hilbert_expansion_cauchy',
     {'name': 'hilbert_norm_zero', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a"}, 'prop': 'is_semi_ispace H ⟶ x ∈ iset H ⟶ inner H x x = 0 ⟶ nnorm (inner_nspace H) x = 0'}),
    ('hilbert_norm_zero', {'name': 'ispace_semi', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod"}, 'prop': 'is_ispace H ⟶ is_semi_ispace H'}),
    ('ispace_semi', {'name': 'is_nspace_inner_nspace', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod"}, 'prop': 'is_ispace H ⟶ is_nspace (inner_nspace H)'}),
    ('is_nspace_inner_nspace', {'name': 'ispace_eq', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'x': "'a", 'y': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ y ∈ iset H ⟶ inner H (x - y) (x - y) = 0 ⟶ x = y'}),
    ('ispace_eq', {'name': 'hilbert_semi', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod"}, 'prop': 'is_hilbert H ⟶ is_semi_hilbert H'}),
    ('hilbert_semi', {'name': 'hilbert_intro', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod"}, 'prop': 'is_semi_hilbert H ⟶ is_ispace H ⟶ is_hilbert H'}),
    ('hilbert_intro', {'name': 'is_ispace_vec_ispace', 'ty': 'thm', 'vars': {'J': "'b set"}, 'prop': 'finite J ⟶ is_ispace (vec_ispace J)'}),
    ('is_ispace_vec_ispace', {'name': 'is_hilbert_vec_ispace', 'ty': 'thm', 'vars': {'J': "'b set"}, 'prop': 'finite J ⟶ is_hilbert (vec_ispace J)'}),
    ('is_hilbert_vec_ispace', {'name': 'zero_form_not_inner', 'ty': 'thm', 'vars': {}, 'prop': 'is_semi_ispace (Pair univ (λx::real. λy::real. 0)) ∧ ¬(is_ispace (Pair univ (λx::real. λy::real. 0)))'}),
    ('zero_form_not_inner', {'name': 'hilbert_projection_eq', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'p': "'a", 'q': "'a", 'x': "'a"}, 'prop': 'is_ispace H ⟶ x ∈ iset H ⟶ p ∈ iset H ⟶ q ∈ iset H ⟶ inner H (x - p) (q - p) ≤ 0 ⟶ inner H (x - q) (p - q) ≤ 0 ⟶ p = q'}),
    ('hilbert_projection_eq', {'name': 'hilbert_riesz_eq', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'w': "'a", 'z': "'a"}, 'prop': 'is_ispace H ⟶ z ∈ iset H ⟶ w ∈ iset H ⟶ (∀x. x ∈ iset H ⟶ inner H z x = inner H w x) ⟶ z = w'}),
    ('hilbert_riesz_eq', {'name': 'weak_limit_eq', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'k': "'a", 'l': "'a", 'net': "'t net", 'u': "'t ⇒ 'a"}, 'prop': 'is_ispace H ⟶ ¬(trivial_limit net) ⟶ weak_limit H u l net ⟶ weak_limit H u k net ⟶ l = k'}),
    ('weak_limit_eq',
     {'name': 'hilbert_mono_of_steps', 'ty': 'thm', 'vars': {'P': 'nat ⇒ real', 'n': 'nat', 'm': 'nat'}, 'prop': '(∀k. P k ≤ P (Suc k)) ⟶ m ≤ n ⟶ P m ≤ P n'}),
    ('hilbert_mono_of_steps',
     {'name': 'hilbert_expansion', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'e': "nat ⇒ 'a", 'x': "'a"}, 'prop': 'is_semi_hilbert H ⟶ (∀i. e i ∈ iset H) ⟶ (∀i. ∀k. ¬(i = k) ⟶ inner H (e i) (e k) = 0) ⟶ (∀i. inner H (e i) (e i) = 1) ⟶ (∀y. y ∈ iset H ⟶ (∀i. inner H y (e i) = 0) ⟶ inner H y y = 0) ⟶ x ∈ iset H ⟶ nlimit (inner_nspace H) (vec_psum (λi. scale (inner H x (e i)) (e i))) x sequentially'}),
    ('hilbert_expansion',
     {'name': 'hilbert_residual_limit', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'f': "'t ⇒ 'a", 'x': "'a", 'net': "'t net"}, 'prop': 'is_semi_ispace H ⟶ (∀k. f k ∈ iset H) ⟶ x ∈ iset H ⟶ nlimit (inner_nspace H) f x net ⟶ tendsto_real (λk. inner H (x - f k) (x - f k)) (inner H (x - x) (x - x)) net'}),
    ('hilbert_residual_limit',
     {'name': 'hilbert_parseval', 'ty': 'thm', 'vars': {'H': "('a set, 'a ⇒ 'a ⇒ real) prod", 'e': "nat ⇒ 'a", 'x': "'a"}, 'prop': 'is_semi_hilbert H ⟶ (∀i. e i ∈ iset H) ⟶ (∀i. ∀k. ¬(i = k) ⟶ inner H (e i) (e k) = 0) ⟶ (∀i. inner H (e i) (e i) = 1) ⟶ (∀y. y ∈ iset H ⟶ (∀i. inner H y (e i) = 0) ⟶ inner H y y = 0) ⟶ x ∈ iset H ⟶ tendsto_real (λn. vec_psum (λi. inner H x (e i) * inner H x (e i)) n) (inner H x x) sequentially'}),
]
