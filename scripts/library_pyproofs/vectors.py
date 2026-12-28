"""Proofs of the ``vectors`` theorems: vector spaces, norms, linear maps and the Frechet derivative.

A vector is any function, ``+`` and ``-`` are pointwise and a space ``V`` is a pair of a set and
a norm (``nset V``, ``nnorm V``).  The first part takes the laws of ``is_vset`` and ``is_norm`` apart,
so that later proofs never unfold them again.
"""
# ruff: noqa: F821, F722, F841

from __future__ import annotations

from typing import TypeVar

from holpy.kernel.type import TFun, TVar
from holpy.pyproof import Domain, Fn, L, by, choose, given, register_domain, show, theorem

a = TypeVar("a")
b = TypeVar("b")
c = TypeVar("c")

for _n, _v in (("va", "a"), ("vb", "b"), ("vc", "c")):
    register_domain(_n)(lambda _c, _e, _v=_v: Domain(TVar(_v)))


# --- The laws of a vector space ----------------------------------------------------------------


@theorem(theory="vectors")
def vs_comm(S: Set[a], x: a, y: a):
    h = given(is_vset(S))
    show(x + y == y + x)
    d = L.is_vset_def(h)
    laws = L.conjD1(d)
    k = L.conjD1(laws)
    return k(x, y)


@theorem(theory="vectors")
def vs_assoc(S: Set[a], x: a, y: a, z: a):
    h = given(is_vset(S))
    show(x + y + z == x + (y + z))
    d = L.is_vset_def(h)
    laws = L.conjD1(d)
    r1 = L.conjD2(laws)
    k = L.conjD1(r1)
    return k(x, y, z)


@theorem(theory="vectors")
def vs_add_zero(S: Set[a], x: a, y: a):
    h = given(is_vset(S))
    show(x + scale(0, y) == x)
    d = L.is_vset_def(h)
    laws = L.conjD1(d)
    r1 = L.conjD2(laws)
    r2 = L.conjD2(r1)
    k = L.conjD1(r2)
    return k(x, y)


@theorem(theory="vectors")
def vs_minus(S: Set[a], x: a, y: a):
    h = given(is_vset(S))
    show(x - y == x + scale(-1, y))
    d = L.is_vset_def(h)
    laws = L.conjD1(d)
    r1 = L.conjD2(laws)
    r2 = L.conjD2(r1)
    r3 = L.conjD2(r2)
    k = L.conjD1(r3)
    return k(x, y)


@theorem(theory="vectors")
def vs_one(S: Set[a], x: a):
    h = given(is_vset(S))
    show(scale(1, x) == x)
    d = L.is_vset_def(h)
    laws = L.conjD1(d)
    r1 = L.conjD2(laws)
    r2 = L.conjD2(r1)
    r3 = L.conjD2(r2)
    r4 = L.conjD2(r3)
    k = L.conjD1(r4)
    return k(x)


@theorem(theory="vectors")
def vs_scale_scale(S: Set[a], s: real, t: real, x: a):
    h = given(is_vset(S))
    show(scale(s, scale(t, x)) == scale(s * t, x))
    d = L.is_vset_def(h)
    laws = L.conjD1(d)
    r1 = L.conjD2(laws)
    r2 = L.conjD2(r1)
    r3 = L.conjD2(r2)
    r4 = L.conjD2(r3)
    r5 = L.conjD2(r4)
    k = L.conjD1(r5)
    return k(s, t, x)


@theorem(theory="vectors")
def vs_scale_add_left(S: Set[a], s: real, t: real, x: a):
    h = given(is_vset(S))
    show(scale(s + t, x) == scale(s, x) + scale(t, x))
    d = L.is_vset_def(h)
    laws = L.conjD1(d)
    r1 = L.conjD2(laws)
    r2 = L.conjD2(r1)
    r3 = L.conjD2(r2)
    r4 = L.conjD2(r3)
    r5 = L.conjD2(r4)
    r6 = L.conjD2(r5)
    k = L.conjD1(r6)
    return k(s, t, x)


@theorem(theory="vectors")
def vs_scale_add(S: Set[a], s: real, x: a, y: a):
    h = given(is_vset(S))
    show(scale(s, x + y) == scale(s, x) + scale(s, y))
    d = L.is_vset_def(h)
    laws = L.conjD1(d)
    r1 = L.conjD2(laws)
    r2 = L.conjD2(r1)
    r3 = L.conjD2(r2)
    r4 = L.conjD2(r3)
    r5 = L.conjD2(r4)
    r6 = L.conjD2(r5)
    k = L.conjD2(r6)
    return k(s, x, y)


@theorem(theory="vectors")
def vs_nonempty(S: Set[a]):
    h = given(is_vset(S))
    show(any(x in S for x in va))
    d = L.is_vset_def(h)
    rest = L.conjD2(d)
    return L.conjD1(rest)


@theorem(theory="vectors")
def vs_add(S: Set[a], x: a, y: a):
    h, hx, hy = given(is_vset(S), x in S, y in S)
    show(x + y in S)
    d = L.is_vset_def(h)
    rest = L.conjD2(d)
    cl = L.conjD2(rest)
    k = L.conjD1(cl)
    imp = k(x, y)
    return by(blast, imp, hx, hy)


@theorem(theory="vectors")
def vs_scale(S: Set[a], s: real, x: a):
    h, hx = given(is_vset(S), x in S)
    show(scale(s, x) in S)
    d = L.is_vset_def(h)
    rest = L.conjD2(d)
    cl = L.conjD2(rest)
    k = L.conjD2(cl)
    imp = k(s, x)
    return by(blast, imp, hx)


# --- Identities ----------------------------------------------------------------------------------


@theorem(theory="vectors")
def vs_zero_unique(S: Set[a], x: a, y: a):
    """There is one zero vector."""
    h = given(is_vset(S))
    show(scale(0, x) == scale(0, y))
    p: scale(0, x) + scale(0, y) == scale(0, x) = vs_add_zero(h)
    q: scale(0, y) + scale(0, x) == scale(0, y) = vs_add_zero(h)
    cm: scale(0, x) + scale(0, y) == scale(0, y) + scale(0, x) = vs_comm(h)
    return by(p, q, cm)


@theorem(theory="vectors")
def vs_zero_in(S: Set[a], x: a):
    h = given(is_vset(S))
    show(scale(0, x) in S)
    ex: any(y in S for y in va) = vs_nonempty(h)
    y = choose(ex)
    m: scale(0, y) in S = vs_scale(h)
    e: scale(0, x) == scale(0, y) = vs_zero_unique(h)
    return by(e, m)


@theorem(theory="vectors")
def vs_sub_in(S: Set[a], x: a, y: a):
    h, hx, hy = given(is_vset(S), x in S, y in S)
    show(x - y in S)
    n: scale(-1, y) in S = vs_scale(h, hy)
    m: x + scale(-1, y) in S = vs_add(h, hx, n)
    e: x - y == x + scale(-1, y) = vs_minus(h)
    return by(e, m)


@theorem(theory="vectors")
def vs_sub_self(S: Set[a], x: a, y: a):
    h = given(is_vset(S))
    show(x - x == scale(0, y))
    e1: x - x == x + scale(-1, x) = vs_minus(h)
    o: scale(1, x) == x = vs_one(h)
    e2: scale(1 + -1, x) == scale(1, x) + scale(-1, x) = vs_scale_add_left(h)
    n: real(1) + -1 == 0 = ring
    e3: scale(1 + -1, x) == scale(0, x) = by(n)
    z: scale(0, x) == scale(0, y) = vs_zero_unique(h)
    return by(e1, o, e2, e3, z)


@theorem(theory="vectors")
def vs_zero_add(S: Set[a], x: a, y: a):
    h = given(is_vset(S))
    show(scale(0, y) + x == x)
    cm: scale(0, y) + x == x + scale(0, y) = vs_comm(h)
    z: x + scale(0, y) == x = vs_add_zero(h)
    return by(cm, z)


@theorem(theory="vectors")
def vs_add_sub(S: Set[a], x: a, y: a):
    """``y + (x - y) = x``."""
    h = given(is_vset(S))
    show(y + (x - y) == x)
    m: x - y == x + scale(-1, y) = vs_minus(h)
    c1: x + scale(-1, y) == scale(-1, y) + x = vs_comm(h)
    as_: y + scale(-1, y) + x == y + (scale(-1, y) + x) = vs_assoc(h)
    s: y - y == y + scale(-1, y) = vs_minus(h)
    z: y - y == scale(0, y) = vs_sub_self(h)
    za: scale(0, y) + x == x = vs_zero_add(h)
    e1: y + (x - y) == y + (scale(-1, y) + x) = by(m, c1)
    e2: y + scale(-1, y) == scale(0, y) = by(s, z)
    e3: y + scale(-1, y) + x == x = by(e2, za)
    return by(e1, as_, e3)


@theorem(theory="vectors")
def vs_cancel(S: Set[a], x: a, y: a):
    """``(y + x) - y = x``."""
    h = given(is_vset(S))
    show(y + x - y == x)
    m: y + x - y == y + x + scale(-1, y) = vs_minus(h)
    c1: y + x == x + y = vs_comm(h)
    as_: x + y + scale(-1, y) == x + (y + scale(-1, y)) = vs_assoc(h)
    s: y - y == y + scale(-1, y) = vs_minus(h)
    z: y - y == scale(0, y) = vs_sub_self(h)
    e2: y + scale(-1, y) == scale(0, y) = by(s, z)
    az: x + scale(0, y) == x = vs_add_zero(h)
    e3: y + x + scale(-1, y) == x + y + scale(-1, y) = by(c1)
    e4: x + (y + scale(-1, y)) == x = by(e2, az)
    return by(m, e3, as_, e4)


@theorem(theory="vectors")
def vs_sub_eq(S: Set[a], x: a, y: a, z: a):
    """To show ``x - y = z`` show ``y + z = x``."""
    h, e = given(is_vset(S), y + z == x)
    show(x - y == z)
    k: y + z - y == z = vs_cancel(h)
    return by(e, k)


@theorem(theory="vectors")
def vs_add4(S: Set[a], p: a, q: a, r: a, s: a):
    h = given(is_vset(S))
    show(p + q + (r + s) == p + r + (q + s))
    e1: p + q + (r + s) == p + (q + (r + s)) = vs_assoc(h)
    e2: q + r + s == q + (r + s) = vs_assoc(h)
    e3: q + r == r + q = vs_comm(h)
    e4: r + q + s == r + (q + s) = vs_assoc(h)
    e5: p + r + (q + s) == p + (r + (q + s)) = vs_assoc(h)
    f: q + (r + s) == r + (q + s) = by(e2, e3, e4)
    return by(e1, f, e5)


@theorem(theory="vectors")
def vs_sub_add4(S: Set[a], p: a, q: a, r: a, s: a):
    """``(p + q) - (r + s) = (p - r) + (q - s)``."""
    h = given(is_vset(S))
    show(p + q - (r + s) == p - r + (q - s))
    m0: p + q - (r + s) == p + q + scale(-1, r + s) = vs_minus(h)
    d: scale(-1, r + s) == scale(-1, r) + scale(-1, s) = vs_scale_add(h)
    k: p + q + (scale(-1, r) + scale(-1, s)) == p + scale(-1, r) + (q + scale(-1, s)) = vs_add4(h)
    m1: p - r == p + scale(-1, r) = vs_minus(h)
    m2: q - s == q + scale(-1, s) = vs_minus(h)
    e1: p + q - (r + s) == p + q + (scale(-1, r) + scale(-1, s)) = by(m0, d)
    e2: p + scale(-1, r) + (q + scale(-1, s)) == p - r + (q - s) = by(m1, m2)
    return by(e1, k, e2)


@theorem(theory="vectors")
def vs_scale_sub(S: Set[a], t: real, x: a, y: a):
    h = given(is_vset(S))
    show(scale(t, x - y) == scale(t, x) - scale(t, y))
    m1: x - y == x + scale(-1, y) = vs_minus(h)
    d: scale(t, x + scale(-1, y)) == scale(t, x) + scale(t, scale(-1, y)) = vs_scale_add(h)
    s1: scale(t, scale(-1, y)) == scale(t * -1, y) = vs_scale_scale(h)
    s2: scale(-1, scale(t, y)) == scale(-1 * t, y) = vs_scale_scale(h)
    n: t * -1 == -1 * t = ring
    s3: scale(t, scale(-1, y)) == scale(-1, scale(t, y)) = by(s1, s2, n)
    m2: scale(t, x) - scale(t, y) == scale(t, x) + scale(-1, scale(t, y)) = vs_minus(h)
    e1: scale(t, x - y) == scale(t, x) + scale(t, scale(-1, y)) = by(m1, d)
    return by(e1, s3, m2)


@theorem(theory="vectors")
def vs_scale_zero(S: Set[a], t: real, x: a):
    """A multiple of the zero vector is zero."""
    h = given(is_vset(S))
    show(scale(t, scale(0, x)) == scale(0, x))
    s: scale(t, scale(0, x)) == scale(t * 0, x) = vs_scale_scale(h)
    n: t * 0 == 0 = ring
    return by(s, n)


@theorem(theory="vectors")
def vs_regroup(S: Set[a], u: a, w: a, g: a):
    """``u - g = (u - w) + (w - g)``."""
    h = given(is_vset(S))
    show(u - g == u - w + (w - g))
    k1: g + (w - g) == w = vs_add_sub(h)
    k2: w + (u - w) == u = vs_add_sub(h)
    cm: u - w + (w - g) == w - g + (u - w) = vs_comm(h)
    as_: g + (w - g) + (u - w) == g + (w - g + (u - w)) = vs_assoc(h)
    e: g + (u - w + (w - g)) == u = by(cm, as_, k1, k2)
    return vs_sub_eq(h, e)


# --- Norms and spaces ------------------------------------------------------------------------


@theorem(theory="vectors")
def nm_nonneg(S: Set[a], N: "'a ⇒ real", x: a):
    h, hx = given(is_norm(S, N), x in S)
    show(0 <= N(x))
    d = L.is_norm_def(h)
    k = L.conjD1(d)
    imp = k(x)
    return by(blast, imp, hx)


@theorem(theory="vectors")
def nm_triangle(S: Set[a], N: "'a ⇒ real", x: a, y: a):
    h, hx, hy = given(is_norm(S, N), x in S, y in S)
    show(N(x + y) <= N(x) + N(y))
    d = L.is_norm_def(h)
    r = L.conjD2(d)
    k = L.conjD1(r)
    imp = k(x, y)
    return by(blast, imp, hx, hy)


@theorem(theory="vectors")
def nm_scale(S: Set[a], N: "'a ⇒ real", s: real, x: a):
    h, hx = given(is_norm(S, N), x in S)
    show(N(scale(s, x)) == abs(s) * N(x))
    d = L.is_norm_def(h)
    r = L.conjD2(d)
    k = L.conjD2(r)
    imp = k(s, x)
    return by(blast, imp, hx)


@theorem(theory="vectors")
def ns_vset(V: "('a set, 'a ⇒ real) prod"):
    h = given(is_nspace(V))
    show(is_vset(nset(V)))
    d = L.is_nspace_def(h)
    return L.conjD1(d)


@theorem(theory="vectors")
def ns_norm(V: "('a set, 'a ⇒ real) prod"):
    h = given(is_nspace(V))
    show(is_norm(nset(V), nnorm(V)))
    d = L.is_nspace_def(h)
    return L.conjD2(d)


@theorem(theory="vectors")
def ns_nonneg(V: "('a set, 'a ⇒ real) prod", x: a):
    h, hx = given(is_nspace(V), x in nset(V))
    show(0 <= nnorm(V, x))
    nm = ns_norm(h)
    return nm_nonneg(nm, hx)


@theorem(theory="vectors")
def ns_triangle(V: "('a set, 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_nspace(V), x in nset(V), y in nset(V))
    show(nnorm(V, x + y) <= nnorm(V, x) + nnorm(V, y))
    nm = ns_norm(h)
    return nm_triangle(nm, hx, hy)


@theorem(theory="vectors")
def ns_scale_norm(V: "('a set, 'a ⇒ real) prod", s: real, x: a):
    h, hx = given(is_nspace(V), x in nset(V))
    show(nnorm(V, scale(s, x)) == abs(s) * nnorm(V, x))
    nm = ns_norm(h)
    return nm_scale(nm, hx)


@theorem(theory="vectors")
def ns_add(V: "('a set, 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_nspace(V), x in nset(V), y in nset(V))
    show(x + y in nset(V))
    vs = ns_vset(h)
    return vs_add(vs, hx, hy)


@theorem(theory="vectors")
def ns_sub(V: "('a set, 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_nspace(V), x in nset(V), y in nset(V))
    show(x - y in nset(V))
    vs = ns_vset(h)
    return vs_sub_in(vs, hx, hy)


@theorem(theory="vectors")
def ns_scale(V: "('a set, 'a ⇒ real) prod", s: real, x: a):
    h, hx = given(is_nspace(V), x in nset(V))
    show(scale(s, x) in nset(V))
    vs = ns_vset(h)
    return vs_scale(vs, hx)


@theorem(theory="vectors")
def ns_zero_in(V: "('a set, 'a ⇒ real) prod", x: a):
    h = given(is_nspace(V))
    show(scale(0, x) in nset(V))
    vs = ns_vset(h)
    return vs_zero_in(vs)


@theorem(theory="vectors")
def ns_zero_norm(V: "('a set, 'a ⇒ real) prod", x: a):
    """The norm of the zero vector is zero."""
    h = given(is_nspace(V))
    show(nnorm(V, scale(0, x)) == 0)
    vs = ns_vset(h)
    z: scale(0, x) in nset(V) = ns_zero_in(h)
    s: nnorm(V, scale(0, scale(0, x))) == abs(real(0)) * nnorm(V, scale(0, x)) = ns_scale_norm(h, z)
    u: scale(0, scale(0, x)) == scale(0, x) = vs_zero_unique(vs)
    n: abs(real(0)) == 0 = L.real_abs_0
    m: abs(real(0)) * nnorm(V, scale(0, x)) == 0 = by(n, auto)
    return by(s, u, m)


@theorem(theory="vectors")
def ns_norm_sub_self(V: "('a set, 'a ⇒ real) prod", x: a, y: a):
    h = given(is_nspace(V))
    show(nnorm(V, x - x - scale(0, y)) == 0)
    vs = ns_vset(h)
    e: x - x == scale(0, y) = vs_sub_self(vs)
    z: scale(0, y) - scale(0, y) == scale(0, y) = vs_sub_self(vs)
    w: x - x - scale(0, y) == scale(0, y) = by(e, z)
    n: nnorm(V, scale(0, y)) == 0 = ns_zero_norm(h)
    return by(w, n)


@theorem(theory="vectors")
def ns_norm_diff_zero(V: "('a set, 'a ⇒ real) prod", p: a, q: a):
    """If ``p = q`` then the norm of ``p - q`` is zero."""
    h, e = given(is_nspace(V), p == q)
    show(nnorm(V, p - q) == 0)
    vs = ns_vset(h)
    s: q - q == scale(0, q) = vs_sub_self(vs)
    n: nnorm(V, scale(0, q)) == 0 = ns_zero_norm(h)
    return by(e, s, n)


# --- Bounded linear maps ---------------------------------------------------------------------


@theorem(theory="vectors")
def bl_in(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", h: "'a ⇒ 'b", x: a):
    bl, hx = given(bounded_linear(V, W, h), x in nset(V))
    show(h(x) in nset(W))
    d = L.bounded_linear_def(bl)
    k = L.conjD1(d)
    imp = k(x)
    return by(blast, imp, hx)


@theorem(theory="vectors")
def bl_map_add(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", h: "'a ⇒ 'b", x: a, y: a):
    bl, hx, hy = given(bounded_linear(V, W, h), x in nset(V), y in nset(V))
    show(h(x + y) == h(x) + h(y))
    d = L.bounded_linear_def(bl)
    r = L.conjD2(d)
    k = L.conjD1(r)
    imp = k(x, y)
    return by(blast, imp, hx, hy)


@theorem(theory="vectors")
def bl_map_scale(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", h: "'a ⇒ 'b", s: real, x: a):
    bl, hx = given(bounded_linear(V, W, h), x in nset(V))
    show(h(scale(s, x)) == scale(s, h(x)))
    d = L.bounded_linear_def(bl)
    r = L.conjD2(d)
    r2 = L.conjD2(r)
    k = L.conjD1(r2)
    imp = k(s, x)
    return by(blast, imp, hx)


@theorem(theory="vectors")
def bl_bound(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", h: "'a ⇒ 'b"):
    bl = given(bounded_linear(V, W, h))
    show(any(0 <= B and all(implies(x in nset(V), nnorm(W, h(x)) <= B * nnorm(V, x)) for x in va) for B in real))
    d = L.bounded_linear_def(bl)
    r = L.conjD2(d)
    r2 = L.conjD2(r)
    return L.conjD2(r2)


@theorem(theory="vectors")
def bl_intro(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", h: "'a ⇒ 'b", B: real):
    in_, add, scl, B0, bnd = given(
        all(implies(x in nset(V), h(x) in nset(W)) for x in va),
        all(implies(x in nset(V), implies(y in nset(V), h(x + y) == h(x) + h(y))) for x in va for y in va),
        all(implies(x in nset(V), h(scale(s, x)) == scale(s, h(x))) for s in real for x in va),
        0 <= B,
        all(implies(x in nset(V), nnorm(W, h(x)) <= B * nnorm(V, x)) for x in va))
    show(bounded_linear(V, W, h))
    c1 = L.conjI(B0, bnd)
    ex: any(0 <= K and all(implies(x in nset(V), nnorm(W, h(x)) <= K * nnorm(V, x)) for x in va) for K in real) = by(c1, witness=B)
    c2 = L.conjI(scl, ex)
    c3 = L.conjI(add, c2)
    c4 = L.conjI(in_, c3)
    return by(L.bounded_linear_def, c4)


@theorem(theory="vectors")
def bl_sub(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", h: "'a ⇒ 'b", x: a, y: a):
    sv, sw, bl, hx, hy = given(is_nspace(V), is_nspace(W), bounded_linear(V, W, h), x in nset(V), y in nset(V))
    show(h(x - y) == h(x) - h(y))
    vv = ns_vset(sv)
    vw = ns_vset(sw)
    d: x - y in nset(V) = ns_sub(sv, hx, hy)
    s: y + (x - y) == x = vs_add_sub(vv)
    m: h(y + (x - y)) == h(y) + h(x - y) = bl_map_add(bl, hy, d)
    e: h(y) + h(x - y) == h(x) = by(s, m)
    k: h(x) - h(y) == h(x - y) = vs_sub_eq(vw, e)
    return by(k)


@theorem(theory="vectors")
def bl_map_zero(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", h: "'a ⇒ 'b", x: a):
    sv, bl = given(is_nspace(V), bounded_linear(V, W, h))
    show(h(scale(0, x)) == scale(0, h(scale(0, x))))
    vv = ns_vset(sv)
    z: scale(0, x) in nset(V) = ns_zero_in(sv)
    m: h(scale(0, scale(0, x))) == scale(0, h(scale(0, x))) = bl_map_scale(bl, z)
    u: scale(0, scale(0, x)) == scale(0, x) = vs_zero_unique(vv)
    return by(m, u)


@theorem(theory="vectors")
def bounded_linear_id(V: "('a set, 'a ⇒ real) prod"):
    sv = given(is_nspace(V))
    show(bounded_linear(V, V, lambda x: x))
    for x in va:
        if x in nset(V):
            n: nnorm(V, x) <= 1 * nnorm(V, x) = linarith
    a1: all(implies(x in nset(V), x in nset(V)) for x in va) = auto
    a2: all(implies(x in nset(V), implies(y in nset(V), x + y == x + y)) for x in va for y in va) = auto
    a3: all(implies(x in nset(V), scale(s, x) == scale(s, x)) for s in real for x in va) = auto
    one: 0 <= real(1) = linarith
    a5: all(implies(x in nset(V), nnorm(V, x) <= 1 * nnorm(V, x)) for x in va) = auto(n)
    return bl_intro(a1, a2, a3, one, a5)


@theorem(theory="vectors")
def bounded_linear_zero(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", h: "'a ⇒ 'b"):
    """The zero map; ``h`` only says which values lie in ``W``."""
    sw, hin = given(is_nspace(W), all(implies(x in nset(V), h(x) in nset(W)) for x in va))
    show(bounded_linear(V, W, lambda x: scale(0, h(x))))
    vw = ns_vset(sw)
    for x in va:
        if x in nset(V):
            zi: scale(0, h(x)) in nset(W) = ns_zero_in(sw)
            zn: nnorm(W, scale(0, h(x))) == 0 = ns_zero_norm(sw)
            n: nnorm(W, scale(0, h(x))) <= 0 * nnorm(V, x) = linarith(zn)
            for y in va:
                if y in nset(V):
                    u1: scale(0, h(x + y)) == scale(0, h(x)) = vs_zero_unique(vw)
                    u2: scale(0, h(x)) + scale(0, h(y)) == scale(0, h(x)) = vs_add_zero(vw)
                    p: scale(0, h(x + y)) == scale(0, h(x)) + scale(0, h(y)) = by(u1, u2)
            for s in real:
                u3: scale(0, h(scale(s, x))) == scale(0, h(x)) = vs_zero_unique(vw)
                u4: scale(s, scale(0, h(x))) == scale(0, h(x)) = vs_scale_zero(vw)
                q: scale(0, h(scale(s, x))) == scale(s, scale(0, h(x))) = by(u3, u4)
    a1: all(implies(x in nset(V), scale(0, h(x)) in nset(W)) for x in va) = auto(zi)
    a2: all(implies(x in nset(V), implies(y in nset(V), scale(0, h(x + y)) == scale(0, h(x)) + scale(0, h(y)))) for x in va for y in va) = auto(p)
    a3: all(implies(x in nset(V), scale(0, h(scale(s, x))) == scale(s, scale(0, h(x)))) for s in real for x in va) = auto(q)
    z: 0 <= real(0) = linarith
    a5: all(implies(x in nset(V), nnorm(W, scale(0, h(x))) <= 0 * nnorm(V, x)) for x in va) = auto(n)
    return bl_intro(a1, a2, a3, z, a5)


@theorem(theory="vectors")
def bounded_linear_comp(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", U: "('c set, 'c ⇒ real) prod", h: "'a ⇒ 'b", k: "'b ⇒ 'c"):
    bh, bk = given(bounded_linear(V, W, h), bounded_linear(W, U, k))
    show(bounded_linear(V, U, lambda x: k(h(x))))
    Bh = bl_bound(bh)
    B, hB = choose(Bh)
    Bk = bl_bound(bk)
    C, hC = choose(Bk)
    B0: 0 <= B = auto
    C0: 0 <= C = auto
    bb: all(implies(x in nset(V), nnorm(W, h(x)) <= B * nnorm(V, x)) for x in va) = auto
    cb: all(implies(y in nset(W), nnorm(U, k(y)) <= C * nnorm(W, y)) for y in vb) = auto
    for x in va:
        if x in nset(V):
            i1: h(x) in nset(W) = bl_in(bh)
            i2: k(h(x)) in nset(U) = bl_in(bk, i1)
            n1: nnorm(W, h(x)) <= B * nnorm(V, x) = bb
            n2: nnorm(U, k(h(x))) <= C * nnorm(W, h(x)) = cb
            n3: C * nnorm(W, h(x)) <= C * (B * nnorm(V, x)) = L.real_le_lmul(C0, n1)
            n4: C * (B * nnorm(V, x)) == C * B * nnorm(V, x) = ring
            n: nnorm(U, k(h(x))) <= C * B * nnorm(V, x) = linarith(n2, n3, n4)
            for y in va:
                if y in nset(V):
                    j: h(y) in nset(W) = bl_in(bh)
                    e1: h(x + y) == h(x) + h(y) = bl_map_add(bh)
                    e2: k(h(x) + h(y)) == k(h(x)) + k(h(y)) = bl_map_add(bk, i1, j)
                    p: k(h(x + y)) == k(h(x)) + k(h(y)) = by(e1, e2)
            for s in real:
                e3: h(scale(s, x)) == scale(s, h(x)) = bl_map_scale(bh)
                e4: k(scale(s, h(x))) == scale(s, k(h(x))) = bl_map_scale(bk, i1)
                q: k(h(scale(s, x))) == scale(s, k(h(x))) = by(e3, e4)
    a1: all(implies(x in nset(V), k(h(x)) in nset(U)) for x in va) = auto(i2)
    a2: all(implies(x in nset(V), implies(y in nset(V), k(h(x + y)) == k(h(x)) + k(h(y)))) for x in va for y in va) = auto(p)
    a3: all(implies(x in nset(V), k(h(scale(s, x))) == scale(s, k(h(x)))) for s in real for x in va) = auto(q)
    z: 0 <= C * B = L.real_le_mul(C0, B0)
    a5: all(implies(x in nset(V), nnorm(U, k(h(x))) <= C * B * nnorm(V, x)) for x in va) = auto(n)
    return bl_intro(a1, a2, a3, z, a5)


@theorem(theory="vectors")
def bounded_linear_add(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", h: "'a ⇒ 'b", k: "'a ⇒ 'b"):
    sw, bh, bk = given(is_nspace(W), bounded_linear(V, W, h), bounded_linear(V, W, k))
    show(bounded_linear(V, W, lambda x: h(x) + k(x)))
    vw = ns_vset(sw)
    Bh = bl_bound(bh)
    B, hB = choose(Bh)
    Bk = bl_bound(bk)
    C, hC = choose(Bk)
    B0: 0 <= B = auto
    C0: 0 <= C = auto
    bb: all(implies(x in nset(V), nnorm(W, h(x)) <= B * nnorm(V, x)) for x in va) = auto
    cb: all(implies(x in nset(V), nnorm(W, k(x)) <= C * nnorm(V, x)) for x in va) = auto
    for x in va:
        if x in nset(V):
            i1: h(x) in nset(W) = bl_in(bh)
            i2: k(x) in nset(W) = bl_in(bk)
            i: h(x) + k(x) in nset(W) = ns_add(sw, i1, i2)
            n1: nnorm(W, h(x)) <= B * nnorm(V, x) = bb
            n2: nnorm(W, k(x)) <= C * nnorm(V, x) = cb
            n3: nnorm(W, h(x) + k(x)) <= nnorm(W, h(x)) + nnorm(W, k(x)) = ns_triangle(sw, i1, i2)
            n4: (B + C) * nnorm(V, x) == B * nnorm(V, x) + C * nnorm(V, x) = ring
            n: nnorm(W, h(x) + k(x)) <= (B + C) * nnorm(V, x) = linarith(n1, n2, n3, n4)
            for y in va:
                if y in nset(V):
                    e1: h(x + y) == h(x) + h(y) = bl_map_add(bh)
                    e2: k(x + y) == k(x) + k(y) = bl_map_add(bk)
                    r: h(x) + h(y) + (k(x) + k(y)) == h(x) + k(x) + (h(y) + k(y)) = vs_add4(vw)
                    p: h(x + y) + k(x + y) == h(x) + k(x) + (h(y) + k(y)) = by(e1, e2, r)
            for s in real:
                e3: h(scale(s, x)) == scale(s, h(x)) = bl_map_scale(bh)
                e4: k(scale(s, x)) == scale(s, k(x)) = bl_map_scale(bk)
                e5: scale(s, h(x) + k(x)) == scale(s, h(x)) + scale(s, k(x)) = vs_scale_add(vw)
                q: h(scale(s, x)) + k(scale(s, x)) == scale(s, h(x) + k(x)) = by(e3, e4, e5)
    a1: all(implies(x in nset(V), h(x) + k(x) in nset(W)) for x in va) = auto(i)
    a2: all(implies(x in nset(V), implies(y in nset(V), h(x + y) + k(x + y) == h(x) + k(x) + (h(y) + k(y)))) for x in va for y in va) = auto(p)
    a3: all(implies(x in nset(V), h(scale(s, x)) + k(scale(s, x)) == scale(s, h(x) + k(x))) for s in real for x in va) = auto(q)
    z: 0 <= B + C = linarith(B0, C0)
    a5: all(implies(x in nset(V), nnorm(W, h(x) + k(x)) <= (B + C) * nnorm(V, x)) for x in va) = auto(n)
    return bl_intro(a1, a2, a3, z, a5)


@theorem(theory="vectors")
def bounded_linear_scale(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", t: real, h: "'a ⇒ 'b"):
    sw, bh = given(is_nspace(W), bounded_linear(V, W, h))
    show(bounded_linear(V, W, lambda x: scale(t, h(x))))
    vw = ns_vset(sw)
    Bh = bl_bound(bh)
    B, hB = choose(Bh)
    B0: 0 <= B = auto
    bb: all(implies(x in nset(V), nnorm(W, h(x)) <= B * nnorm(V, x)) for x in va) = auto
    t0: 0 <= abs(t) = L.real_abs_pos
    for x in va:
        if x in nset(V):
            i1: h(x) in nset(W) = bl_in(bh)
            i: scale(t, h(x)) in nset(W) = ns_scale(sw, i1)
            n1: nnorm(W, h(x)) <= B * nnorm(V, x) = bb
            n2: nnorm(W, scale(t, h(x))) == abs(t) * nnorm(W, h(x)) = ns_scale_norm(sw, i1)
            n3: abs(t) * nnorm(W, h(x)) <= abs(t) * (B * nnorm(V, x)) = L.real_le_lmul(t0, n1)
            n4: abs(t) * (B * nnorm(V, x)) == abs(t) * B * nnorm(V, x) = ring
            n: nnorm(W, scale(t, h(x))) <= abs(t) * B * nnorm(V, x) = linarith(n2, n3, n4)
            for y in va:
                if y in nset(V):
                    e1: h(x + y) == h(x) + h(y) = bl_map_add(bh)
                    e2: scale(t, h(x) + h(y)) == scale(t, h(x)) + scale(t, h(y)) = vs_scale_add(vw)
                    p: scale(t, h(x + y)) == scale(t, h(x)) + scale(t, h(y)) = by(e1, e2)
            for s in real:
                e3: h(scale(s, x)) == scale(s, h(x)) = bl_map_scale(bh)
                e4: scale(t, scale(s, h(x))) == scale(t * s, h(x)) = vs_scale_scale(vw)
                e5: scale(s, scale(t, h(x))) == scale(s * t, h(x)) = vs_scale_scale(vw)
                e6: s * t == t * s = ring
                q: scale(t, h(scale(s, x))) == scale(s, scale(t, h(x))) = by(e3, e4, e5, e6)
    a1: all(implies(x in nset(V), scale(t, h(x)) in nset(W)) for x in va) = auto(i)
    a2: all(implies(x in nset(V), implies(y in nset(V), scale(t, h(x + y)) == scale(t, h(x)) + scale(t, h(y)))) for x in va for y in va) = auto(p)
    a3: all(implies(x in nset(V), scale(t, h(scale(s, x))) == scale(s, scale(t, h(x)))) for s in real for x in va) = auto(q)
    z: 0 <= abs(t) * B = L.real_le_mul(t0, B0)
    a5: all(implies(x in nset(V), nnorm(W, scale(t, h(x))) <= abs(t) * B * nnorm(V, x)) for x in va) = auto(n)
    return bl_intro(a1, a2, a3, z, a5)


# --- The derivative --------------------------------------------------------------------------


@theorem(theory="vectors")
def df_blin(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", f: "'a ⇒ 'b", h: "'a ⇒ 'b", x: a, D: "'a set"):
    df = given(has_frechet(V, W, f, h, x, D))
    show(bounded_linear(V, W, h))
    d = L.has_frechet_def(df)
    return L.conjD1(d)


@theorem(theory="vectors")
def df_eps(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", f: "'a ⇒ 'b", h: "'a ⇒ 'b", x: a, D: "'a set", e: real):
    df, e0 = given(has_frechet(V, W, f, h, x, D), 0 < e)
    show(any(0 < d and all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < d, nnorm(W, f(y) - f(x) - h(y - x)) <= e * nnorm(V, y - x)))) for y in va) for d in real))
    d = L.has_frechet_def(df)
    k = L.conjD2(d)
    imp = k(e)
    return by(blast, imp, e0)


@theorem(theory="vectors")
def df_intro(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", f: "'a ⇒ 'b", h: "'a ⇒ 'b", x: a, D: "'a set"):
    bl, eps = given(
        bounded_linear(V, W, h),
        all(implies(0 < e, any(0 < d and all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < d, nnorm(W, f(y) - f(x) - h(y - x)) <= e * nnorm(V, y - x)))) for y in va) for d in real)) for e in real))
    show(has_frechet(V, W, f, h, x, D))
    c1 = L.conjI(bl, eps)
    return by(L.has_frechet_def, c1)


@theorem(theory="vectors")
def has_frechet_affine(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", f: "'a ⇒ 'b", h: "'a ⇒ 'b", x: a, D: "'a set"):
    """A map that moves exactly as a linear map does has that map as derivative."""
    sv, sw, hx, bl, eq = given(
        is_nspace(V), is_nspace(W), x in nset(V), bounded_linear(V, W, h),
        all(implies(y in nset(V), implies(y in D, f(y) - f(x) == h(y - x))) for y in va))
    show(has_frechet(V, W, f, h, x, D))
    for e in real:
        if 0 < e:
            for y in va:
                if y in nset(V):
                    if y in D:
                        if nnorm(V, y - x) < 1:
                            m: f(y) - f(x) == h(y - x) = eq
                            z: nnorm(W, f(y) - f(x) - h(y - x)) == 0 = ns_norm_diff_zero(sw, m)
                            dv: y - x in nset(V) = ns_sub(sv)
                            n0: 0 <= nnorm(V, y - x) = ns_nonneg(sv, dv)
                            e0: 0 <= e = linarith
                            p: 0 <= e * nnorm(V, y - x) = L.real_le_mul(e0, n0)
                            r: nnorm(W, f(y) - f(x) - h(y - x)) <= e * nnorm(V, y - x) = linarith(z, p)
            one: 0 < real(1) = linarith
            w1: all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < 1, nnorm(W, f(y) - f(x) - h(y - x)) <= e * nnorm(V, y - x)))) for y in va) = auto(r)
            w = L.conjI(one, w1)
            ex: any(0 < d and all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < d, nnorm(W, f(y) - f(x) - h(y - x)) <= e * nnorm(V, y - x)))) for y in va) for d in real) = by(w, witness=1)
    all_: all(implies(0 < e, any(0 < d and all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < d, nnorm(W, f(y) - f(x) - h(y - x)) <= e * nnorm(V, y - x)))) for y in va) for d in real)) for e in real) = auto(ex)
    return df_intro(bl, all_)


@theorem(theory="vectors")
def has_frechet_const(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", k: b, x: a, D: "'a set"):
    sv, sw, hx = given(is_nspace(V), is_nspace(W), x in nset(V))
    show(has_frechet(V, W, lambda y: k, lambda u: scale(0, k), x, D))
    vw = ns_vset(sw)
    zin: all(implies(u in nset(V), k0 == k0) for u in va for k0 in vb) = auto
    for u in va:
        if u in nset(V):
            zi: scale(0, k) in nset(W) = ns_zero_in(sw)
    zm: all(implies(u in nset(V), scale(0, k) in nset(W)) for u in va) = auto(zi)
    bz: bounded_linear(V, W, Fn[a, b](lambda u: scale(0, scale(0, k)))) = bounded_linear_zero(sw, zm)
    for u in va:
        zz: scale(0, scale(0, k)) == scale(0, k) = vs_zero_unique(vw)
    fe: Fn[a, b](lambda u: scale(0, scale(0, k))) == Fn[a, b](lambda u: scale(0, k)) = L.extension(zz)
    bl: bounded_linear(V, W, Fn[a, b](lambda u: scale(0, k))) = by(fe, bz)
    for y in va:
        if y in nset(V):
            if y in D:
                m: k - k == scale(0, k) = vs_sub_self(vw)
    eq: all(implies(y in nset(V), implies(y in D, k - k == scale(0, k))) for y in va) = auto(m)
    return has_frechet_affine(sv, sw, hx, bl, eq)


@theorem(theory="vectors")
def has_frechet_linear(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", h: "'a ⇒ 'b", x: a, D: "'a set"):
    sv, sw, hx, bl = given(is_nspace(V), is_nspace(W), x in nset(V), bounded_linear(V, W, h))
    show(has_frechet(V, W, h, h, x, D))
    for y in va:
        if y in nset(V):
            if y in D:
                m: h(y - x) == h(y) - h(x) = bl_sub(sv, sw, bl)
                n: h(y) - h(x) == h(y - x) = by(m)
    eq: all(implies(y in nset(V), implies(y in D, h(y) - h(x) == h(y - x))) for y in va) = auto(n)
    return has_frechet_affine(sv, sw, hx, bl, eq)


@theorem(theory="vectors")
def has_frechet_id(V: "('a set, 'a ⇒ real) prod", x: a, D: "'a set"):
    sv, hx = given(is_nspace(V), x in nset(V))
    show(has_frechet(V, V, lambda y: y, lambda u: u, x, D))
    bl: bounded_linear(V, V, lambda u: u) = bounded_linear_id(sv)
    return has_frechet_linear(sv, sv, hx, bl)


@theorem(theory="vectors")
def has_frechet_within_subset(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", f: "'a ⇒ 'b", h: "'a ⇒ 'b", x: a, D: "'a set", E: "'a set"):
    df, sub = given(has_frechet(V, W, f, h, x, D), all(implies(y in E, y in D) for y in va))
    show(has_frechet(V, W, f, h, x, E))
    bl: bounded_linear(V, W, h) = df_blin(df)
    for e in real:
        if 0 < e:
            e0: 0 < e
            ex = df_eps(df, e0)
            d, hd = choose(ex)
            d0: 0 < d = auto
            near: all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < d, nnorm(W, f(y) - f(x) - h(y - x)) <= e * nnorm(V, y - x)))) for y in va) = auto
            for y in va:
                if y in nset(V):
                    if y in E:
                        yD: y in D = sub
                        if nnorm(V, y - x) < d:
                            r: nnorm(W, f(y) - f(x) - h(y - x)) <= e * nnorm(V, y - x) = near
            w1: all(implies(y in nset(V), implies(y in E, implies(nnorm(V, y - x) < d, nnorm(W, f(y) - f(x) - h(y - x)) <= e * nnorm(V, y - x)))) for y in va) = auto(r)
            w = L.conjI(d0, w1)
            res: any(0 < d and all(implies(y in nset(V), implies(y in E, implies(nnorm(V, y - x) < d, nnorm(W, f(y) - f(x) - h(y - x)) <= e * nnorm(V, y - x)))) for y in va) for d in real) = by(w, witness=d)
    all_: all(implies(0 < e, any(0 < d and all(implies(y in nset(V), implies(y in E, implies(nnorm(V, y - x) < d, nnorm(W, f(y) - f(x) - h(y - x)) <= e * nnorm(V, y - x)))) for y in va) for d in real)) for e in real) = auto(res)
    return df_intro(bl, all_)


# --- The chain rule --------------------------------------------------------------------------


@theorem(theory="vectors")
def chain_choose(e: real, K: real, H: real):
    """Small numbers ``p`` for the inner and ``q`` for the outer derivative."""
    e0, K0, H0 = given(0 < e, 0 <= K, 0 <= H)
    show(any(any(0 < p and (0 < q and (p <= 1 and q * (K + 1) + H * p <= e)) for q in real) for p in real))
    k1: 0 < K + 1 = linarith(K0)
    h1: 0 < 2 * H + e = linarith(H0, e0)
    e2: 0 < e / 2 = linarith(e0)
    p0: 0 < e / (2 * H + e) = L.real_lt_div(e0, h1)
    q0: 0 < e / 2 / (K + 1) = L.real_lt_div(e2, k1)
    n1: ~(K + 1 == 0) = linarith(k1)
    n2: ~(2 * H + e == 0) = linarith(h1)
    a1: e / 2 / (K + 1) * (K + 1) == e / 2 = L.real_div_rmul(n1)
    a2: e / (2 * H + e) * (2 * H + e) == e = L.real_div_rmul(n2)
    m: 0 < e / (2 * H + e) * e = L.real_lt_mul(p0, e0)
    ex: e / (2 * H + e) * (2 * H + e) == 2 * (H * (e / (2 * H + e))) + e / (2 * H + e) * e = ring
    s: e / 2 / (K + 1) * (K + 1) + H * (e / (2 * H + e)) <= e = linarith(a1, a2, m, ex)
    le0: e <= 1 * (2 * H + e) = linarith(H0)
    le: e / (2 * H + e) <= 1 = by(L.real_le_ldiv_eq, h1, le0)
    c1 = L.conjI(le, s)
    c2 = L.conjI(q0, c1)
    c3 = L.conjI(p0, c2)
    r: any(0 < e / (2 * H + e) and (0 < q and (e / (2 * H + e) <= 1 and q * (K + 1) + H * (e / (2 * H + e)) <= e)) for q in real) = by(c3, witness=e / 2 / (K + 1))
    return by(r, witness=e / (2 * H + e))


@theorem(theory="vectors")
def chain_bound(n: real, m: real, r: real, s: real, t: real, K: real, H: real, p: real, q: real, e: real):
    n0, p1, q0, H0, hm, hr, hs, ht, sm = given(0 <= n, p <= 1, 0 < q, 0 <= H, m <= K * n + r, r <= p * n, s <= q * m, t <= H * r, q * (K + 1) + H * p <= e)
    show(s + t <= e * n)
    a1: n * p <= n * 1 = L.real_le_lmul(n0, p1)
    b1: n * p == p * n = ring
    b2: n * 1 + K * n == (K + 1) * n = ring
    a2: m <= (K + 1) * n = by(linarith, hm, hr, a1, b1, b2)
    q00: 0 <= q = linarith(q0)
    a3: q * m <= q * ((K + 1) * n) = L.real_le_lmul(q00, a2)
    a4: H * r <= H * (p * n) = L.real_le_lmul(H0, hr)
    a5: n * (q * (K + 1) + H * p) <= n * e = L.real_le_lmul(n0, sm)
    b3: n * e == e * n = ring
    a6: n * (q * (K + 1) + H * p) == q * ((K + 1) * n) + H * (p * n) = ring
    return by(linarith, hs, ht, a3, a4, a5, a6, b3)


@theorem(theory="vectors")
def has_frechet_chain(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", U: "('c set, 'c ⇒ real) prod",
                      f: "'a ⇒ 'b", h: "'a ⇒ 'b", g: "'b ⇒ 'c", k: "'b ⇒ 'c", x: a, D: "'a set", E: "'b set"):
    sv, sw, su, fW, fE, gU, hx, fx, df, dg = given(
        is_nspace(V), is_nspace(W), is_nspace(U),
        all(implies(y in nset(V), implies(y in D, f(y) in nset(W))) for y in va),
        all(implies(y in nset(V), implies(y in D, f(y) in E)) for y in va),
        all(implies(z in nset(W), g(z) in nset(U)) for z in vb),
        x in nset(V), f(x) in nset(W),
        has_frechet(V, W, f, h, x, D), has_frechet(W, U, g, k, f(x), E))
    show(has_frechet(V, U, lambda y: g(f(y)), lambda u: k(h(u)), x, D))
    vw = ns_vset(sw)
    vu = ns_vset(su)
    bf: bounded_linear(V, W, h) = df_blin(df)
    bg: bounded_linear(W, U, k) = df_blin(dg)
    bh = bl_bound(bf)
    K, hK = choose(bh)
    bk = bl_bound(bg)
    H, hH = choose(bk)
    K0: 0 <= K = auto
    H0: 0 <= H = auto
    kb: all(implies(w in nset(V), nnorm(W, h(w)) <= K * nnorm(V, w)) for w in va) = auto
    hb: all(implies(z in nset(W), nnorm(U, k(z)) <= H * nnorm(W, z)) for z in vb) = auto
    for e in real:
        if 0 < e:
            e0: 0 < e
            c0 = chain_choose(e0, K0, H0)
            p, hp = choose(c0)
            q, hq = choose(hp)
            p0: 0 < p = auto
            q0: 0 < q = auto
            p1: p <= 1 = auto
            pq: q * (K + 1) + H * p <= e = auto
            ex1 = df_eps(df, p0)
            ex2 = df_eps(dg, q0)
            d1, h1 = choose(ex1)
            d2, h2 = choose(ex2)
            d10: 0 < d1 = auto
            d20: 0 < d2 = auto
            n1: all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < d1, nnorm(W, f(y) - f(x) - h(y - x)) <= p * nnorm(V, y - x)))) for y in va) = auto
            n2: all(implies(z in nset(W), implies(z in E, implies(nnorm(W, z - f(x)) < d2, nnorm(U, g(z) - g(f(x)) - k(z - f(x))) <= q * nnorm(W, z - f(x))))) for z in vb) = auto
            k1: 0 < K + 1 = linarith(K0)
            d3: 0 < d2 / (K + 1) = L.real_lt_div(d20, k1)
            d0: 0 < min(d1, d2 / (K + 1)) = by(L.real_lt_min, d10, d3)
            for y in va:
                if y in nset(V):
                    if y in D:
                        if nnorm(V, y - x) < min(d1, d2 / (K + 1)):
                            yD: y in D
                            yV: y in nset(V)
                            hS: y - x in nset(V) = ns_sub(sv, yV, hx)
                            yW: f(y) in nset(W) = fW
                            yE: f(y) in E = fE
                            near: nnorm(V, y - x) < d1 and nnorm(V, y - x) < d2 / (K + 1) = by(L.real_lt_min)
                            near1: nnorm(V, y - x) < d1 = auto
                            near2: nnorm(V, y - x) < d2 / (K + 1) = auto
                            near3: nnorm(V, y - x) * (K + 1) < d2 = by(L.real_lt_rdiv_eq, k1, near2)
                            nn: 0 <= nnorm(V, y - x) = ns_nonneg(sv, hS)
                            FT: h(y - x) in nset(W) = bl_in(bf, hS)
                            dT: f(y) - f(x) in nset(W) = ns_sub(sw, yW, fx)
                            rT: f(y) - f(x) - h(y - x) in nset(W) = ns_sub(sw, dT, FT)
                            r1: nnorm(W, f(y) - f(x) - h(y - x)) <= p * nnorm(V, y - x) = n1
                            r2: nnorm(W, h(y - x)) <= K * nnorm(V, y - x) = kb
                            sp: h(y - x) + (f(y) - f(x) - h(y - x)) == f(y) - f(x) = vs_add_sub(vw)
                            t0: nnorm(W, h(y - x) + (f(y) - f(x) - h(y - x))) <= nnorm(W, h(y - x)) + nnorm(W, f(y) - f(x) - h(y - x)) = ns_triangle(sw, FT, rT)
                            t1: nnorm(W, f(y) - f(x)) <= nnorm(W, h(y - x)) + nnorm(W, f(y) - f(x) - h(y - x)) = by(sp, t0)
                            t2: nnorm(W, f(y) - f(x)) <= K * nnorm(V, y - x) + nnorm(W, f(y) - f(x) - h(y - x)) = linarith(t1, r2)
                            o1: nnorm(V, y - x) * p <= nnorm(V, y - x) * 1 = L.real_le_lmul(nn, p1)
                            o2: nnorm(V, y - x) * p == p * nnorm(V, y - x) = ring
                            o3: nnorm(V, y - x) * (K + 1) == K * nnorm(V, y - x) + nnorm(V, y - x) * 1 = ring
                            t3: nnorm(W, f(y) - f(x)) < d2 = linarith(t2, r1, o1, o2, o3, near3)
                            s0: nnorm(U, g(f(y)) - g(f(x)) - k(f(y) - f(x))) <= q * nnorm(W, f(y) - f(x)) = n2(f(y))
                            s2: k(f(y) - f(x) - h(y - x)) == k(f(y) - f(x)) - k(h(y - x)) = bl_sub(sw, su, bg, dT, FT)
                            s3: nnorm(U, k(f(y) - f(x) - h(y - x))) <= H * nnorm(W, f(y) - f(x) - h(y - x)) = hb
                            s4: nnorm(U, k(f(y) - f(x)) - k(h(y - x))) <= H * nnorm(W, f(y) - f(x) - h(y - x)) = by(s2, s3)
                            u1: g(f(y)) in nset(U) = gU
                            u2: g(f(x)) in nset(U) = gU
                            u3: k(f(y) - f(x)) in nset(U) = bl_in(bg, dT)
                            u4: k(h(y - x)) in nset(U) = bl_in(bg, FT)
                            u5: g(f(y)) - g(f(x)) in nset(U) = ns_sub(su, u1, u2)
                            u6: g(f(y)) - g(f(x)) - k(f(y) - f(x)) in nset(U) = ns_sub(su, u5, u3)
                            u7: k(f(y) - f(x)) - k(h(y - x)) in nset(U) = ns_sub(su, u3, u4)
                            w0: g(f(y)) - g(f(x)) - k(h(y - x)) == g(f(y)) - g(f(x)) - k(f(y) - f(x)) + (k(f(y) - f(x)) - k(h(y - x))) = vs_regroup(vu)
                            w1: nnorm(U, g(f(y)) - g(f(x)) - k(f(y) - f(x)) + (k(f(y) - f(x)) - k(h(y - x)))) <= nnorm(U, g(f(y)) - g(f(x)) - k(f(y) - f(x))) + nnorm(U, k(f(y) - f(x)) - k(h(y - x))) = ns_triangle(su, u6, u7)
                            w2: nnorm(U, g(f(y)) - g(f(x)) - k(f(y) - f(x))) + nnorm(U, k(f(y) - f(x)) - k(h(y - x))) <= e * nnorm(V, y - x) = chain_bound(nn, p1, q0, H0, t2, r1, s0, s4, pq)
                            w3: nnorm(U, g(f(y)) - g(f(x)) - k(h(y - x))) <= nnorm(U, g(f(y)) - g(f(x)) - k(f(y) - f(x))) + nnorm(U, k(f(y) - f(x)) - k(h(y - x))) = by(w0, w1)
                            fin: nnorm(U, g(f(y)) - g(f(x)) - k(h(y - x))) <= e * nnorm(V, y - x) = linarith(w3, w2)
            z1: all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < min(d1, d2 / (K + 1)), nnorm(U, g(f(y)) - g(f(x)) - k(h(y - x))) <= e * nnorm(V, y - x)))) for y in va) = auto(fin)
            z2 = L.conjI(d0, z1)
            z3: any(0 < d and all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < d, nnorm(U, g(f(y)) - g(f(x)) - k(h(y - x))) <= e * nnorm(V, y - x)))) for y in va) for d in real) = by(z2, witness=min(d1, d2 / (K + 1)))
    bc: bounded_linear(V, U, lambda u: k(h(u))) = bounded_linear_comp(bf, bg)
    z4: all(implies(0 < e, any(0 < d and all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < d, nnorm(U, g(f(y)) - g(f(x)) - k(h(y - x))) <= e * nnorm(V, y - x)))) for y in va) for d in real)) for e in real) = auto(z3)
    return df_intro(bc, z4)


# --- Sums and multiples ----------------------------------------------------------------------


@theorem(theory="vectors")
def has_frechet_add(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", f: "'a ⇒ 'b", h: "'a ⇒ 'b",
                    g: "'a ⇒ 'b", k: "'a ⇒ 'b", x: a, D: "'a set"):
    sv, sw, fW, gW, hx, fx, gx, df, dg = given(
        is_nspace(V), is_nspace(W),
        all(implies(y in nset(V), implies(y in D, f(y) in nset(W))) for y in va),
        all(implies(y in nset(V), implies(y in D, g(y) in nset(W))) for y in va),
        x in nset(V), f(x) in nset(W), g(x) in nset(W),
        has_frechet(V, W, f, h, x, D), has_frechet(V, W, g, k, x, D))
    show(has_frechet(V, W, lambda y: f(y) + g(y), lambda u: h(u) + k(u), x, D))
    vw = ns_vset(sw)
    bf: bounded_linear(V, W, h) = df_blin(df)
    bg: bounded_linear(V, W, k) = df_blin(dg)
    for e in real:
        if 0 < e:
            e2: 0 < e / 2 = linarith
            ex1 = df_eps(df, e2)
            ex2 = df_eps(dg, e2)
            d1, h1 = choose(ex1)
            d2, h2 = choose(ex2)
            d10: 0 < d1 = auto
            d20: 0 < d2 = auto
            n1: all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < d1, nnorm(W, f(y) - f(x) - h(y - x)) <= e / 2 * nnorm(V, y - x)))) for y in va) = auto
            n2: all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < d2, nnorm(W, g(y) - g(x) - k(y - x)) <= e / 2 * nnorm(V, y - x)))) for y in va) = auto
            d0: 0 < min(d1, d2) = by(L.real_lt_min, d10, d20)
            for y in va:
                if y in nset(V):
                    if y in D:
                        if nnorm(V, y - x) < min(d1, d2):
                            yD: y in D
                            yV: y in nset(V)
                            hS: y - x in nset(V) = ns_sub(sv, yV, hx)
                            near: nnorm(V, y - x) < d1 and nnorm(V, y - x) < d2 = by(L.real_lt_min)
                            near1: nnorm(V, y - x) < d1 = auto
                            near2: nnorm(V, y - x) < d2 = auto
                            fy: f(y) in nset(W) = fW
                            gy: g(y) in nset(W) = gW
                            hy: h(y - x) in nset(W) = bl_in(bf, hS)
                            ky: k(y - x) in nset(W) = bl_in(bg, hS)
                            a1: f(y) - f(x) in nset(W) = ns_sub(sw, fy, fx)
                            a2: f(y) - f(x) - h(y - x) in nset(W) = ns_sub(sw, a1, hy)
                            b1: g(y) - g(x) in nset(W) = ns_sub(sw, gy, gx)
                            b2: g(y) - g(x) - k(y - x) in nset(W) = ns_sub(sw, b1, ky)
                            s1: f(y) + g(y) - (f(x) + g(x)) == f(y) - f(x) + (g(y) - g(x)) = vs_sub_add4(vw)
                            s2: f(y) - f(x) + (g(y) - g(x)) - (h(y - x) + k(y - x)) == f(y) - f(x) - h(y - x) + (g(y) - g(x) - k(y - x)) = vs_sub_add4(vw)
                            s: f(y) + g(y) - (f(x) + g(x)) - (h(y - x) + k(y - x)) == f(y) - f(x) - h(y - x) + (g(y) - g(x) - k(y - x)) = by(s1, s2)
                            t: nnorm(W, f(y) - f(x) - h(y - x) + (g(y) - g(x) - k(y - x))) <= nnorm(W, f(y) - f(x) - h(y - x)) + nnorm(W, g(y) - g(x) - k(y - x)) = ns_triangle(sw, a2, b2)
                            r1: nnorm(W, f(y) - f(x) - h(y - x)) <= e / 2 * nnorm(V, y - x) = n1
                            r2: nnorm(W, g(y) - g(x) - k(y - x)) <= e / 2 * nnorm(V, y - x) = n2
                            hl: e / 2 * nnorm(V, y - x) + e / 2 * nnorm(V, y - x) == e * nnorm(V, y - x) = ring
                            t2: nnorm(W, f(y) - f(x) - h(y - x) + (g(y) - g(x) - k(y - x))) <= e * nnorm(V, y - x) = linarith(t, r1, r2, hl)
                            fin: nnorm(W, f(y) + g(y) - (f(x) + g(x)) - (h(y - x) + k(y - x))) <= e * nnorm(V, y - x) = by(s, t2)
            z1: all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < min(d1, d2), nnorm(W, f(y) + g(y) - (f(x) + g(x)) - (h(y - x) + k(y - x))) <= e * nnorm(V, y - x)))) for y in va) = auto(fin)
            z2 = L.conjI(d0, z1)
            z3: any(0 < d and all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < d, nnorm(W, f(y) + g(y) - (f(x) + g(x)) - (h(y - x) + k(y - x))) <= e * nnorm(V, y - x)))) for y in va) for d in real) = by(z2, witness=min(d1, d2))
    bc: bounded_linear(V, W, lambda u: h(u) + k(u)) = bounded_linear_add(sw, bf, bg)
    z4: all(implies(0 < e, any(0 < d and all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < d, nnorm(W, f(y) + g(y) - (f(x) + g(x)) - (h(y - x) + k(y - x))) <= e * nnorm(V, y - x)))) for y in va) for d in real)) for e in real) = auto(z3)
    return df_intro(bc, z4)


@theorem(theory="vectors")
def has_frechet_scale(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", t: real, f: "'a ⇒ 'b", h: "'a ⇒ 'b",
                      x: a, D: "'a set"):
    sv, sw, fW, hx, fx, df = given(
        is_nspace(V), is_nspace(W),
        all(implies(y in nset(V), implies(y in D, f(y) in nset(W))) for y in va),
        x in nset(V), f(x) in nset(W), has_frechet(V, W, f, h, x, D))
    show(has_frechet(V, W, lambda y: scale(t, f(y)), lambda u: scale(t, h(u)), x, D))
    vw = ns_vset(sw)
    bf: bounded_linear(V, W, h) = df_blin(df)
    a0: 0 <= abs(t) = L.real_abs_pos
    a1: 0 < abs(t) + 1 = linarith(a0)
    for e in real:
        if 0 < e:
            e0: 0 < e
            q0: 0 < e / (abs(t) + 1) = L.real_lt_div(e0, a1)
            ex1 = df_eps(df, q0)
            d, hd = choose(ex1)
            d0: 0 < d = auto
            n1: all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < d, nnorm(W, f(y) - f(x) - h(y - x)) <= e / (abs(t) + 1) * nnorm(V, y - x)))) for y in va) = auto
            ne: ~(abs(t) + 1 == 0) = linarith(a1)
            qq: e / (abs(t) + 1) * (abs(t) + 1) == e = L.real_div_rmul(ne)
            for y in va:
                if y in nset(V):
                    if y in D:
                        if nnorm(V, y - x) < d:
                            yD: y in D
                            yV: y in nset(V)
                            hS: y - x in nset(V) = ns_sub(sv, yV, hx)
                            fy: f(y) in nset(W) = fW
                            hy: h(y - x) in nset(W) = bl_in(bf, hS)
                            b1: f(y) - f(x) in nset(W) = ns_sub(sw, fy, fx)
                            b2: f(y) - f(x) - h(y - x) in nset(W) = ns_sub(sw, b1, hy)
                            s1: scale(t, f(y) - f(x)) == scale(t, f(y)) - scale(t, f(x)) = vs_scale_sub(vw)
                            s2: scale(t, f(y) - f(x) - h(y - x)) == scale(t, f(y) - f(x)) - scale(t, h(y - x)) = vs_scale_sub(vw)
                            s: scale(t, f(y)) - scale(t, f(x)) - scale(t, h(y - x)) == scale(t, f(y) - f(x) - h(y - x)) = by(s1, s2)
                            nm: nnorm(W, scale(t, f(y) - f(x) - h(y - x))) == abs(t) * nnorm(W, f(y) - f(x) - h(y - x)) = ns_scale_norm(sw, b2)
                            r1: nnorm(W, f(y) - f(x) - h(y - x)) <= e / (abs(t) + 1) * nnorm(V, y - x) = n1
                            nn: 0 <= nnorm(V, y - x) = ns_nonneg(sv, hS)
                            nr: 0 <= nnorm(W, f(y) - f(x) - h(y - x)) = ns_nonneg(sw, b2)
                            m1: abs(t) * nnorm(W, f(y) - f(x) - h(y - x)) <= (abs(t) + 1) * nnorm(W, f(y) - f(x) - h(y - x)) = linarith(nr)
                            m2: (abs(t) + 1) * nnorm(W, f(y) - f(x) - h(y - x)) <= (abs(t) + 1) * (e / (abs(t) + 1) * nnorm(V, y - x)) = L.real_le_lmul
                            m3: (abs(t) + 1) * (e / (abs(t) + 1) * nnorm(V, y - x)) == e / (abs(t) + 1) * (abs(t) + 1) * nnorm(V, y - x) = ring
                            m4: e / (abs(t) + 1) * (abs(t) + 1) * nnorm(V, y - x) == e * nnorm(V, y - x) = by(qq)
                            t2: nnorm(W, scale(t, f(y) - f(x) - h(y - x))) <= e * nnorm(V, y - x) = linarith(nm, m1, m2, m3, m4)
                            fin: nnorm(W, scale(t, f(y)) - scale(t, f(x)) - scale(t, h(y - x))) <= e * nnorm(V, y - x) = by(s, t2)
            z1: all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < d, nnorm(W, scale(t, f(y)) - scale(t, f(x)) - scale(t, h(y - x))) <= e * nnorm(V, y - x)))) for y in va) = auto(fin)
            z2 = L.conjI(d0, z1)
            z3: any(0 < c0 and all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < c0, nnorm(W, scale(t, f(y)) - scale(t, f(x)) - scale(t, h(y - x))) <= e * nnorm(V, y - x)))) for y in va) for c0 in real) = by(z2, witness=d)
    bc: bounded_linear(V, W, lambda u: scale(t, h(u))) = bounded_linear_scale(sw, bf)
    z4: all(implies(0 < e, any(0 < c0 and all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < c0, nnorm(W, scale(t, f(y)) - scale(t, f(x)) - scale(t, h(y - x))) <= e * nnorm(V, y - x)))) for y in va) for c0 in real)) for e in real) = auto(z3)
    return df_intro(bc, z4)


# --- Uniqueness: helpers ---------------------------------------------------------------------


@theorem(theory="vectors")
def vs_norm_swap(V: "('a set, 'a ⇒ real) prod", x: a, y: a):
    sv, hx, hy = given(is_nspace(V), x in nset(V), y in nset(V))
    show(nnorm(V, x - y) == nnorm(V, y - x))
    vv = ns_vset(sv)
    d: y - x in nset(V) = ns_sub(sv, hy, hx)
    s1: scale(-1, y - x) == scale(-1, y) - scale(-1, x) = vs_scale_sub(vv)
    s2: x - y == x + scale(-1, y) = vs_minus(vv)
    s3: scale(-1, y) - scale(-1, x) == scale(-1, y) + scale(-1, scale(-1, x)) = vs_minus(vv)
    s4: scale(-1, scale(-1, x)) == scale(-1 * -1, x) = vs_scale_scale(vv)
    n: real(-1) * -1 == 1 = ring
    o: scale(1, x) == x = vs_one(vv)
    s5: scale(-1, scale(-1, x)) == x = by(s4, n, o)
    cm: x + scale(-1, y) == scale(-1, y) + x = vs_comm(vv)
    e: x - y == scale(-1, y - x) = by(s1, s2, s3, s5, cm)
    nm: nnorm(V, scale(-1, y - x)) == abs(-1) * nnorm(V, y - x) = ns_scale_norm(sv, d)
    ab: abs(real(-1)) == 1 = linarith
    nx: nnorm(V, x - y) == nnorm(V, scale(-1, y - x)) = by(e)
    m1: abs(real(-1)) * nnorm(V, y - x) == 1 * nnorm(V, y - x) = by(ab)
    m2: 1 * nnorm(V, y - x) == nnorm(V, y - x) = ring
    return linarith(nx, nm, m1, m2)


@theorem(theory="vectors")
def small_zero(p: real, m: real):
    """A number below every multiple of a fixed number is zero."""
    p0, m0, small = given(0 <= p, 0 <= m, all(implies(0 < e, p <= e * m) for e in real))
    show(p == 0)
    if ~(p == 0):
        nz: ~(p == 0)
        pp: 0 < p = linarith(p0, nz)
        m1: 0 < m + 1 = linarith(m0)
        two: 0 < 2 * (m + 1) = linarith(m1)
        e0: 0 < p / (2 * (m + 1)) = L.real_lt_div(pp, two)
        k = small(p / (2 * (m + 1)))
        b: p <= p / (2 * (m + 1)) * m = by(blast, k, e0)
        ne: ~(2 * (m + 1) == 0) = linarith(two)
        q: p / (2 * (m + 1)) * (2 * (m + 1)) == p = L.real_div_rmul(ne)
        x: p / (2 * (m + 1)) * (2 * (m + 1)) == 2 * (p / (2 * (m + 1)) * m) + 2 * (p / (2 * (m + 1))) = ring
        absurd: False = by(linarith, b, q, x, e0, pp)
    return auto


@theorem(theory="vectors")
def cancel_le(t: real, p: real, q: real):
    t0, le = given(0 < t, t * p <= t * q)
    show(p <= q)
    if ~(p <= q):
        nq: ~(p <= q)
        gap: 0 < p - q = linarith(nq)
        more: 0 < t * (p - q) = L.real_lt_mul(t0, gap)
        ex: t * (p - q) == t * p - t * q = ring
        absurd: False = linarith(more, ex, le)
    return auto


@theorem(theory="vectors")
def vs_definite_eq(V: "('a set, 'a ⇒ real) prod", x: a, y: a):
    """In a definite space, vectors at distance zero are equal."""
    sv, dv, hx, hy, z = given(is_nspace(V), is_definite(V), x in nset(V), y in nset(V), nnorm(V, x - y) == 0)
    show(x == y)
    vv = ns_vset(sv)
    d: x - y in nset(V) = ns_sub(sv, hx, hy)
    def_ = L.is_definite_def(dv)
    k = def_(x - y)
    zz: x - y == scale(0, x - y) = by(blast, k, d, z)
    s: y + (x - y) == x = vs_add_sub(vv)
    az: y + scale(0, x - y) == y = vs_add_zero(vv)
    return by(s, zz, az)


# --- Uniqueness ------------------------------------------------------------------------------


@theorem(theory="vectors")
def has_frechet_unique(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", f: "'a ⇒ 'b", h: "'a ⇒ 'b",
                       k: "'a ⇒ 'b", x: a, D: "'a set", r: real):
    sv, sw, dw, hx, fx, fW, r0, around, df, dg = given(
        is_nspace(V), is_nspace(W), is_definite(W), x in nset(V), f(x) in nset(W),
        all(implies(y in nset(V), implies(y in D, f(y) in nset(W))) for y in va),
        0 < r, all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in D)) for y in va),
        has_frechet(V, W, f, h, x, D), has_frechet(V, W, f, k, x, D))
    show(all(implies(u in nset(V), h(u) == k(u)) for u in va))
    vv = ns_vset(sv)
    vw = ns_vset(sw)
    bf: bounded_linear(V, W, h) = df_blin(df)
    bg: bounded_linear(V, W, k) = df_blin(dg)
    for u in va:
        if u in nset(V):
            uv: u in nset(V)
            hu: h(u) in nset(W) = bl_in(bf, uv)
            ku: k(u) in nset(W) = bl_in(bg, uv)
            vd: h(u) - k(u) in nset(W) = ns_sub(sw, hu, ku)
            n0: 0 <= nnorm(W, h(u) - k(u)) = ns_nonneg(sw, vd)
            m: 0 <= nnorm(V, u) = ns_nonneg(sv, uv)
            for e in real:
                if 0 < e:
                    e0: 0 < e
                    e2: 0 < e / 2 = linarith(e0)
                    ex1 = df_eps(df, e2)
                    ex2 = df_eps(dg, e2)
                    d1, h1 = choose(ex1)
                    d2, h2 = choose(ex2)
                    d10: 0 < d1 = auto
                    d20: 0 < d2 = auto
                    n1: all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < d1, nnorm(W, f(y) - f(x) - h(y - x)) <= e / 2 * nnorm(V, y - x)))) for y in va) = auto
                    n2: all(implies(y in nset(V), implies(y in D, implies(nnorm(V, y - x) < d2, nnorm(W, f(y) - f(x) - k(y - x)) <= e / 2 * nnorm(V, y - x)))) for y in va) = auto
                    d12: 0 < min(d1, d2) = by(L.real_lt_min, d10, d20)
                    dm: 0 < min(min(d1, d2), r) = by(L.real_lt_min, d12, r0)
                    mu: 0 < nnorm(V, u) + 1 = linarith(m)
                    t = min(min(d1, d2), r) / (nnorm(V, u) + 1)
                    t0: 0 < t = L.real_lt_div(dm, mu)
                    tne: ~(t == 0) = linarith(t0)
                    ta: abs(t) == t = by(auto, t0)
                    y = x + scale(t, u)
                    su: scale(t, u) in nset(V) = ns_scale(sv, uv)
                    yv: y in nset(V) = ns_add(sv, hx, su)
                    yx: y - x == scale(t, u) = vs_cancel(vv)
                    ny: nnorm(V, scale(t, u)) == abs(t) * nnorm(V, u) = ns_scale_norm(sv, uv)
                    nyx: nnorm(V, y - x) == t * nnorm(V, u) = by(yx, ny, ta)
                    ne: ~(nnorm(V, u) + 1 == 0) = linarith(mu)
                    tm: t * (nnorm(V, u) + 1) == min(min(d1, d2), r) = L.real_div_rmul(ne)
                    tx: t * (nnorm(V, u) + 1) == t * nnorm(V, u) + t = ring
                    lt: nnorm(V, y - x) < min(min(d1, d2), r) = linarith(nyx, tm, tx, t0)
                    two: nnorm(V, y - x) < min(d1, d2) and nnorm(V, y - x) < r = by(L.real_lt_min, lt)
                    l12: nnorm(V, y - x) < min(d1, d2) = auto(two)
                    lr: nnorm(V, y - x) < r = auto(two)
                    three: nnorm(V, y - x) < d1 and nnorm(V, y - x) < d2 = by(L.real_lt_min, l12)
                    l1: nnorm(V, y - x) < d1 = auto(three)
                    l2: nnorm(V, y - x) < d2 = auto(three)
                    yd: y in D = around
                    fy: f(y) in nset(W) = fW
                    r1: nnorm(W, f(y) - f(x) - h(y - x)) <= e / 2 * nnorm(V, y - x) = n1
                    r2: nnorm(W, f(y) - f(x) - k(y - x)) <= e / 2 * nnorm(V, y - x) = n2
                    hy: h(y - x) == scale(t, h(u)) = by(yx, L.bl_map_scale)
                    ky: k(y - x) == scale(t, k(u)) = by(yx, L.bl_map_scale)
                    thu: scale(t, h(u)) in nset(W) = ns_scale(sw, hu)
                    tku: scale(t, k(u)) in nset(W) = ns_scale(sw, ku)
                    w = f(y) - f(x)
                    wv: w in nset(W) = ns_sub(sw, fy, fx)
                    A: w - scale(t, h(u)) in nset(W) = ns_sub(sw, wv, thu)
                    B: w - scale(t, k(u)) in nset(W) = ns_sub(sw, wv, tku)
                    nA: nnorm(W, w - scale(t, h(u))) <= e / 2 * nnorm(V, y - x) = by(r1, hy)
                    nB: nnorm(W, w - scale(t, k(u))) <= e / 2 * nnorm(V, y - x) = by(r2, ky)
                    d: scale(t, h(u) - k(u)) == scale(t, h(u)) - scale(t, k(u)) = vs_scale_sub(vw)
                    rg: scale(t, h(u)) - scale(t, k(u)) == scale(t, h(u)) - w + (w - scale(t, k(u))) = vs_regroup(vw)
                    pv: scale(t, h(u)) - w in nset(W) = ns_sub(sw, thu, wv)
                    ng: w - scale(t, h(u)) in nset(W) = A
                    sw1: nnorm(W, scale(t, h(u)) - w) == nnorm(W, w - scale(t, h(u))) = vs_norm_swap(sw, thu, wv)
                    tri: nnorm(W, scale(t, h(u)) - w + (w - scale(t, k(u)))) <= nnorm(W, scale(t, h(u)) - w) + nnorm(W, w - scale(t, k(u))) = ns_triangle(sw, pv, B)
                    sum_: nnorm(W, scale(t, h(u) - k(u))) == nnorm(W, scale(t, h(u)) - w + (w - scale(t, k(u)))) = by(d, rg)
                    lhs: nnorm(W, scale(t, h(u) - k(u))) == abs(t) * nnorm(W, h(u) - k(u)) = ns_scale_norm(sw, vd)
                    lhs2: nnorm(W, scale(t, h(u) - k(u))) == t * nnorm(W, h(u) - k(u)) = by(lhs, ta)
                    half: e / 2 * nnorm(V, y - x) + e / 2 * nnorm(V, y - x) == e * nnorm(V, y - x) = ring
                    at_: e * nnorm(V, y - x) == e * (t * nnorm(V, u)) = by(nyx)
                    swap: e * (t * nnorm(V, u)) == t * (e * nnorm(V, u)) = ring
                    be: t * nnorm(W, h(u) - k(u)) <= t * (e * nnorm(V, u)) = linarith(lhs2, sum_, tri, sw1, nA, nB, half, at_, swap)
                    fin: nnorm(W, h(u) - k(u)) <= e * nnorm(V, u) = cancel_le(t0, be)
            small: all(implies(0 < e, nnorm(W, h(u) - k(u)) <= e * nnorm(V, u)) for e in real) = auto(fin)
            z: nnorm(W, h(u) - k(u)) == 0 = small_zero(n0, m, small)
            res: h(u) == k(u) = vs_definite_eq(sw, dw, hu, ku, z)
    return auto(res)
