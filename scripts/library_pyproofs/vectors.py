"""Proofs of the ``vectors`` theorems: vector spaces, norms, linear maps and the Frechet derivative.

A vector is any function, ``+`` and ``-`` are pointwise and a space ``V`` is a pair of a set and
a norm (``nset V``, ``nnorm V``).  The first part takes the laws of ``is_vset`` and ``is_seminorm`` apart,
so that later proofs never unfold them again.

A seminorm (``is_seminorm``, ``is_semi_nspace``) may be 0 on a nonzero vector; a norm (``is_norm``,
``is_nspace``) may not.  Most theorems need only a seminorm.
"""
# ruff: noqa: F821, F722, F841, F842

from __future__ import annotations

from typing import TypeVar

from holpy.kernel.type import RealType, TFun, TVar
from holpy.pyproof import Domain, Fn, L, by, choose, given, register_domain, show, theorem

a = TypeVar("a")
b = TypeVar("b")
c = TypeVar("c")

for _n, _v in (("va", "a"), ("vb", "b"), ("vc", "c")):
    register_domain(_n)(lambda _c, _e, _v=_v: Domain(TVar(_v)))
register_domain("vecsA")(lambda _c, _e: Domain(TFun(TVar("a"), RealType)))
register_domain("vecsB")(lambda _c, _e: Domain(TFun(TVar("b"), RealType)))
register_domain("fab")(lambda _c, _e: Domain(TFun(TVar("a"), TVar("b"))))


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
    h, hx = given(is_seminorm(S, N), x in S)
    show(0 <= N(x))
    d = L.is_seminorm_def(h)
    k = L.conjD1(d)
    imp = k(x)
    return by(blast, imp, hx)


@theorem(theory="vectors")
def nm_triangle(S: Set[a], N: "'a ⇒ real", x: a, y: a):
    h, hx, hy = given(is_seminorm(S, N), x in S, y in S)
    show(N(x + y) <= N(x) + N(y))
    d = L.is_seminorm_def(h)
    r = L.conjD2(d)
    k = L.conjD1(r)
    imp = k(x, y)
    return by(blast, imp, hx, hy)


@theorem(theory="vectors")
def nm_scale(S: Set[a], N: "'a ⇒ real", s: real, x: a):
    h, hx = given(is_seminorm(S, N), x in S)
    show(N(scale(s, x)) == abs(s) * N(x))
    d = L.is_seminorm_def(h)
    r = L.conjD2(d)
    k = L.conjD2(r)
    imp = k(s, x)
    return by(blast, imp, hx)


@theorem(theory="vectors")
def ns_vset(V: "('a set, 'a ⇒ real) prod"):
    h = given(is_semi_nspace(V))
    show(is_vset(nset(V)))
    d = L.is_semi_nspace_def(h)
    return L.conjD1(d)


@theorem(theory="vectors")
def ns_norm(V: "('a set, 'a ⇒ real) prod"):
    h = given(is_semi_nspace(V))
    show(is_seminorm(nset(V), nnorm(V)))
    d = L.is_semi_nspace_def(h)
    return L.conjD2(d)


@theorem(theory="vectors")
def ns_nonneg(V: "('a set, 'a ⇒ real) prod", x: a):
    h, hx = given(is_semi_nspace(V), x in nset(V))
    show(0 <= nnorm(V, x))
    nm = ns_norm(h)
    return nm_nonneg(nm, hx)


@theorem(theory="vectors")
def ns_triangle(V: "('a set, 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_semi_nspace(V), x in nset(V), y in nset(V))
    show(nnorm(V, x + y) <= nnorm(V, x) + nnorm(V, y))
    nm = ns_norm(h)
    return nm_triangle(nm, hx, hy)


@theorem(theory="vectors")
def ns_scale_norm(V: "('a set, 'a ⇒ real) prod", s: real, x: a):
    h, hx = given(is_semi_nspace(V), x in nset(V))
    show(nnorm(V, scale(s, x)) == abs(s) * nnorm(V, x))
    nm = ns_norm(h)
    return nm_scale(nm, hx)


@theorem(theory="vectors")
def ns_add(V: "('a set, 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_semi_nspace(V), x in nset(V), y in nset(V))
    show(x + y in nset(V))
    vs = ns_vset(h)
    return vs_add(vs, hx, hy)


@theorem(theory="vectors")
def ns_sub(V: "('a set, 'a ⇒ real) prod", x: a, y: a):
    h, hx, hy = given(is_semi_nspace(V), x in nset(V), y in nset(V))
    show(x - y in nset(V))
    vs = ns_vset(h)
    return vs_sub_in(vs, hx, hy)


@theorem(theory="vectors")
def ns_scale(V: "('a set, 'a ⇒ real) prod", s: real, x: a):
    h, hx = given(is_semi_nspace(V), x in nset(V))
    show(scale(s, x) in nset(V))
    vs = ns_vset(h)
    return vs_scale(vs, hx)


@theorem(theory="vectors")
def ns_zero_in(V: "('a set, 'a ⇒ real) prod", x: a):
    h = given(is_semi_nspace(V))
    show(scale(0, x) in nset(V))
    vs = ns_vset(h)
    return vs_zero_in(vs)


@theorem(theory="vectors")
def ns_zero_norm(V: "('a set, 'a ⇒ real) prod", x: a):
    """The norm of the zero vector is zero."""
    h = given(is_semi_nspace(V))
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
    h = given(is_semi_nspace(V))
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
    h, e = given(is_semi_nspace(V), p == q)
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
    sv, sw, bl, hx, hy = given(is_semi_nspace(V), is_semi_nspace(W), bounded_linear(V, W, h), x in nset(V), y in nset(V))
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
    sv, bl = given(is_semi_nspace(V), bounded_linear(V, W, h))
    show(h(scale(0, x)) == scale(0, h(scale(0, x))))
    vv = ns_vset(sv)
    z: scale(0, x) in nset(V) = ns_zero_in(sv)
    m: h(scale(0, scale(0, x))) == scale(0, h(scale(0, x))) = bl_map_scale(bl, z)
    u: scale(0, scale(0, x)) == scale(0, x) = vs_zero_unique(vv)
    return by(m, u)


@theorem(theory="vectors")
def bounded_linear_id(V: "('a set, 'a ⇒ real) prod"):
    sv = given(is_semi_nspace(V))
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
    sw, hin = given(is_semi_nspace(W), all(implies(x in nset(V), h(x) in nset(W)) for x in va))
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
    sw, bh, bk = given(is_semi_nspace(W), bounded_linear(V, W, h), bounded_linear(V, W, k))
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
    sw, bh = given(is_semi_nspace(W), bounded_linear(V, W, h))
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
        is_semi_nspace(V), is_semi_nspace(W), x in nset(V), bounded_linear(V, W, h),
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
    sv, sw, hx = given(is_semi_nspace(V), is_semi_nspace(W), x in nset(V))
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
    sv, sw, hx, bl = given(is_semi_nspace(V), is_semi_nspace(W), x in nset(V), bounded_linear(V, W, h))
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
    sv, hx = given(is_semi_nspace(V), x in nset(V))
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
        is_semi_nspace(V), is_semi_nspace(W), is_semi_nspace(U),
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
        is_semi_nspace(V), is_semi_nspace(W),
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
        is_semi_nspace(V), is_semi_nspace(W),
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
    sv, hx, hy = given(is_semi_nspace(V), x in nset(V), y in nset(V))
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
    sv, dv, hx, hy, z = given(is_semi_nspace(V), is_definite(V), x in nset(V), y in nset(V), nnorm(V, x - y) == 0)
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
def nspace_semi(V: "('a set, 'a ⇒ real) prod"):
    """A normed space is a seminormed space."""
    h = given(is_nspace(V))
    show(is_semi_nspace(V))
    d = L.is_nspace_def(h)
    vs: is_vset(nset(V)) = L.conjD1(d)
    nm: is_norm(nset(V), nnorm(V)) = L.conjD2(d)
    sn: is_seminorm(nset(V), nnorm(V)) = L.conjD1(L.is_norm_def(nm))
    return by(L.is_semi_nspace_def, L.conjI(vs, sn))


@theorem(theory="vectors")
def nspace_definite(V: "('a set, 'a ⇒ real) prod"):
    """In a normed space only the zero vector has norm 0."""
    h = given(is_nspace(V))
    show(is_definite(V))
    nm: is_norm(nset(V), nnorm(V)) = L.conjD2(L.is_nspace_def(h))
    z = L.conjD2(L.is_norm_def(nm))
    return by(L.is_definite_def, z)


@theorem(theory="vectors")
def nspace_intro(V: "('a set, 'a ⇒ real) prod"):
    """A seminormed space in which only the zero vector has norm 0 is a normed space."""
    h, d = given(is_semi_nspace(V), is_definite(V))
    show(is_nspace(V))
    p = L.is_semi_nspace_def(h)
    vs: is_vset(nset(V)) = L.conjD1(p)
    sn: is_seminorm(nset(V), nnorm(V)) = L.conjD2(p)
    z = L.is_definite_def(d)
    nm: is_norm(nset(V), nnorm(V)) = by(L.is_norm_def, L.conjI(sn, z))
    return by(L.is_nspace_def, L.conjI(vs, nm))


@theorem(theory="vectors")
def has_frechet_unique(V: "('a set, 'a ⇒ real) prod", W: "('b set, 'b ⇒ real) prod", f: "'a ⇒ 'b", h: "'a ⇒ 'b",
                       k: "'a ⇒ 'b", x: a, D: "'a set", r: real):
    sv, nw, hx, fx, fW, r0, around, df, dg = given(
        is_semi_nspace(V), is_nspace(W), x in nset(V), f(x) in nset(W),
        all(implies(y in nset(V), implies(y in D, f(y) in nset(W))) for y in va),
        0 < r, all(implies(y in nset(V), implies(nnorm(V, y - x) < r, y in D)) for y in va),
        has_frechet(V, W, f, h, x, D), has_frechet(V, W, f, k, x, D))
    show(all(implies(u in nset(V), h(u) == k(u)) for u in va))
    sw: is_semi_nspace(W) = nspace_semi(nw)
    dw: is_definite(W) = nspace_definite(nw)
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


# --- Spaces: the real line and functions -----------------------------------------------------


@theorem(theory="vectors")
def vs_intro(S: Set[a]):
    l1, l2, l3, l4, l5, l6, l7, l8, ne, c1, c2 = given(
        all(x + y == y + x for x in va for y in va),
        all(x + y + z == x + (y + z) for x in va for y in va for z in va),
        all(x + scale(0, y) == x for x in va for y in va),
        all(x - y == x + scale(-1, y) for x in va for y in va),
        all(scale(1, x) == x for x in va),
        all(scale(s, scale(t, x)) == scale(s * t, x) for s in real for t in real for x in va),
        all(scale(s + t, x) == scale(s, x) + scale(t, x) for s in real for t in real for x in va),
        all(scale(s, x + y) == scale(s, x) + scale(s, y) for s in real for x in va for y in va),
        any(x in S for x in va),
        all(implies(x in S, implies(y in S, x + y in S)) for x in va for y in va),
        all(implies(x in S, scale(s, x) in S) for s in real for x in va))
    show(is_vset(S))
    a8 = L.conjI(l7, l8)
    a7 = L.conjI(l6, a8)
    a6 = L.conjI(l5, a7)
    a5 = L.conjI(l4, a6)
    a4 = L.conjI(l3, a5)
    a3 = L.conjI(l2, a4)
    a2 = L.conjI(l1, a3)
    b1 = L.conjI(c1, c2)
    b2 = L.conjI(ne, b1)
    all_ = L.conjI(a2, b2)
    return by(L.is_vset_def, all_)


@theorem(theory="vectors")
def vs_subset(S: Set[a], T: Set[a]):
    """A nonempty subset closed under the operations of a space is a space."""
    h, ne, c1, c2 = given(
        is_vset(S), any(x in T for x in va),
        all(implies(x in T, implies(y in T, x + y in T)) for x in va for y in va),
        all(implies(x in T, scale(s, x) in T) for s in real for x in va))
    show(is_vset(T))
    for x in va:
        for y in va:
            p1: x + y == y + x = vs_comm(h)
            p3: x + scale(0, y) == x = vs_add_zero(h)
            p4: x - y == x + scale(-1, y) = vs_minus(h)
            for z in va:
                p2: x + y + z == x + (y + z) = vs_assoc(h)
    for x in va:
        p5: scale(1, x) == x = vs_one(h)
        for s in real:
            for t in real:
                p6: scale(s, scale(t, x)) == scale(s * t, x) = vs_scale_scale(h)
                p7: scale(s + t, x) == scale(s, x) + scale(t, x) = vs_scale_add_left(h)
    for s in real:
        for x in va:
            for y in va:
                p8: scale(s, x + y) == scale(s, x) + scale(s, y) = vs_scale_add(h)
    l1: all(x + y == y + x for x in va for y in va) = auto(p1)
    l2: all(x + y + z == x + (y + z) for x in va for y in va for z in va) = auto(p2)
    l3: all(x + scale(0, y) == x for x in va for y in va) = auto(p3)
    l4: all(x - y == x + scale(-1, y) for x in va for y in va) = auto(p4)
    l5: all(scale(1, x) == x for x in va) = auto(p5)
    l6: all(scale(s, scale(t, x)) == scale(s * t, x) for s in real for t in real for x in va) = auto(p6)
    l7: all(scale(s + t, x) == scale(s, x) + scale(t, x) for s in real for t in real for x in va) = auto(p7)
    l8: all(scale(s, x + y) == scale(s, x) + scale(s, y) for s in real for x in va for y in va) = auto(p8)
    return vs_intro(l1, l2, l3, l4, l5, l6, l7, l8, ne, c1, c2)


@theorem(theory="vectors")
def is_vset_real():
    show(is_vset(Set[real].univ))
    for x in real:
        xu: x in Set[real].univ = L.member_univ
        p5: scale(1, x) == x = by(L.real_scale_def, ring)
        for y in real:
            p1: x + y == y + x = ring
            z: scale(0, y) == 0 * y = L.real_scale_def
            t1: x + scale(0, y) == x + 0 * y = by(z)
            t2: x + 0 * y == x = ring
            p3: x + scale(0, y) == x = by(t1, t2)
            m: scale(-1, y) == -1 * y = L.real_scale_def
            t3: x + scale(-1, y) == x + -1 * y = by(m)
            t4: x - y == x + -1 * y = ring
            p4: x - y == x + scale(-1, y) = by(t3, t4)
            yu: y in Set[real].univ = L.member_univ
            su: x + y in Set[real].univ = L.member_univ
            for w in real:
                p2: x + y + w == x + (y + w) = ring
        for s in real:
            mu: scale(s, x) in Set[real].univ = L.member_univ
            for t in real:
                q1: scale(t, x) == t * x = L.real_scale_def
                q2: scale(s, t * x) == s * (t * x) = L.real_scale_def
                q3: scale(s * t, x) == s * t * x = L.real_scale_def
                q4: s * (t * x) == s * t * x = ring
                p6: scale(s, scale(t, x)) == scale(s * t, x) = by(q1, q2, q3, q4)
                r1: scale(s + t, x) == (s + t) * x = L.real_scale_def
                r2: scale(s, x) == s * x = L.real_scale_def
                r3: scale(t, x) == t * x = L.real_scale_def
                r4: (s + t) * x == s * x + t * x = ring
                p7: scale(s + t, x) == scale(s, x) + scale(t, x) = by(r1, r2, r3, r4)
    for s in real:
        for x in real:
            for y in real:
                u1: scale(s, x + y) == s * (x + y) = L.real_scale_def
                u2: scale(s, x) == s * x = L.real_scale_def
                u3: scale(s, y) == s * y = L.real_scale_def
                u4: s * (x + y) == s * x + s * y = ring
                p8: scale(s, x + y) == scale(s, x) + scale(s, y) = by(u1, u2, u3, u4)
    l1: all(x + y == y + x for x in real for y in real) = auto(p1)
    l2: all(x + y + w == x + (y + w) for x in real for y in real for w in real) = auto(p2)
    l3: all(x + scale(0, y) == x for x in real for y in real) = auto(p3)
    l4: all(x - y == x + scale(-1, y) for x in real for y in real) = auto(p4)
    l5: all(scale(1, x) == x for x in real) = auto(p5)
    l6: all(scale(s, scale(t, x)) == scale(s * t, x) for s in real for t in real for x in real) = auto(p6)
    l7: all(scale(s + t, x) == scale(s, x) + scale(t, x) for s in real for t in real for x in real) = auto(p7)
    l8: all(scale(s, x + y) == scale(s, x) + scale(s, y) for s in real for x in real for y in real) = auto(p8)
    zu: real(0) in Set[real].univ = L.member_univ
    ne: any(x in Set[real].univ for x in real) = by(zu, witness=0)
    c1: all(implies(x in Set[real].univ, implies(y in Set[real].univ, x + y in Set[real].univ)) for x in real for y in real) = auto(su)
    c2: all(implies(x in Set[real].univ, scale(s, x) in Set[real].univ) for s in real for x in real) = auto(mu)
    return vs_intro(l1, l2, l3, l4, l5, l6, l7, l8, ne, c1, c2)


@theorem(theory="vectors")
def is_vset_fun():
    """The laws pass from the values to functions, so to vectors, matrices and random vectors."""
    h = given(is_vset(Set[b].univ))
    show(is_vset(Set[Fn[a, b]].univ))
    for x in fab:
        xu: x in Set[Fn[a, b]].univ = L.member_univ
        for i in va:
            iu: x(i) in Set[b].univ = L.member_univ
            e5: scale(1, x)(i) == scale(1, x(i)) = by(L.fun_scale_def)
            f5: scale(1, x(i)) == x(i) = vs_one(h)
            g5: scale(1, x)(i) == x(i) = by(e5, f5)
        p5: scale(1, x) == x = L.extension(g5)
        for y in fab:
            for i in va:
                a1: (x + y)(i) == x(i) + y(i) = by(L.fun_plus_def)
                a2: (y + x)(i) == y(i) + x(i) = by(L.fun_plus_def)
                a3: x(i) + y(i) == y(i) + x(i) = vs_comm(h)
                g1: (x + y)(i) == (y + x)(i) = by(a1, a2, a3)
                b1: (x + scale(0, y))(i) == x(i) + scale(0, y)(i) = by(L.fun_plus_def)
                b2: scale(0, y)(i) == scale(0, y(i)) = by(L.fun_scale_def)
                b3: x(i) + scale(0, y(i)) == x(i) = vs_add_zero(h)
                g3: (x + scale(0, y))(i) == x(i) = by(b1, b2, b3)
                c1: (x - y)(i) == x(i) - y(i) = by(L.fun_minus_def)
                c2: (x + scale(-1, y))(i) == x(i) + scale(-1, y)(i) = by(L.fun_plus_def)
                c3: scale(-1, y)(i) == scale(-1, y(i)) = by(L.fun_scale_def)
                c4: x(i) - y(i) == x(i) + scale(-1, y(i)) = vs_minus(h)
                g4: (x - y)(i) == (x + scale(-1, y))(i) = by(c1, c2, c3, c4)
            p1: x + y == y + x = L.extension(g1)
            p3: x + scale(0, y) == x = L.extension(g3)
            p4: x - y == x + scale(-1, y) = L.extension(g4)
            su: x + y in Set[Fn[a, b]].univ = L.member_univ
            for z in fab:
                for i in va:
                    d1: (x + y + z)(i) == (x + y)(i) + z(i) = by(L.fun_plus_def)
                    d2: (x + y)(i) == x(i) + y(i) = by(L.fun_plus_def)
                    d3: (x + (y + z))(i) == x(i) + (y + z)(i) = by(L.fun_plus_def)
                    d4: (y + z)(i) == y(i) + z(i) = by(L.fun_plus_def)
                    d5: x(i) + y(i) + z(i) == x(i) + (y(i) + z(i)) = vs_assoc(h)
                    g2: (x + y + z)(i) == (x + (y + z))(i) = by(d1, d2, d3, d4, d5)
                p2: x + y + z == x + (y + z) = L.extension(g2)
        for s in real:
            mu: scale(s, x) in Set[Fn[a, b]].univ = L.member_univ
            for t in real:
                for i in va:
                    h1: scale(s, scale(t, x))(i) == scale(s, scale(t, x)(i)) = by(L.fun_scale_def)
                    h2: scale(t, x)(i) == scale(t, x(i)) = by(L.fun_scale_def)
                    h3: scale(s * t, x)(i) == scale(s * t, x(i)) = by(L.fun_scale_def)
                    h4: scale(s, scale(t, x(i))) == scale(s * t, x(i)) = vs_scale_scale(h)
                    g6: scale(s, scale(t, x))(i) == scale(s * t, x)(i) = by(h1, h2, h3, h4)
                    k1: scale(s + t, x)(i) == scale(s + t, x(i)) = by(L.fun_scale_def)
                    k2: (scale(s, x) + scale(t, x))(i) == scale(s, x)(i) + scale(t, x)(i) = by(L.fun_plus_def)
                    k3: scale(s, x)(i) == scale(s, x(i)) = by(L.fun_scale_def)
                    k4: scale(t, x)(i) == scale(t, x(i)) = by(L.fun_scale_def)
                    k5: scale(s + t, x(i)) == scale(s, x(i)) + scale(t, x(i)) = vs_scale_add_left(h)
                    g7: scale(s + t, x)(i) == (scale(s, x) + scale(t, x))(i) = by(k1, k2, k3, k4, k5)
                p6: scale(s, scale(t, x)) == scale(s * t, x) = L.extension(g6)
                p7: scale(s + t, x) == scale(s, x) + scale(t, x) = L.extension(g7)
    for s in real:
        for x in fab:
            for y in fab:
                for i in va:
                    m1: scale(s, x + y)(i) == scale(s, (x + y)(i)) = by(L.fun_scale_def)
                    m2: (x + y)(i) == x(i) + y(i) = by(L.fun_plus_def)
                    m3: (scale(s, x) + scale(s, y))(i) == scale(s, x)(i) + scale(s, y)(i) = by(L.fun_plus_def)
                    m4: scale(s, x)(i) == scale(s, x(i)) = by(L.fun_scale_def)
                    m5: scale(s, y)(i) == scale(s, y(i)) = by(L.fun_scale_def)
                    m6: scale(s, x(i) + y(i)) == scale(s, x(i)) + scale(s, y(i)) = vs_scale_add(h)
                    g8: scale(s, x + y)(i) == (scale(s, x) + scale(s, y))(i) = by(m1, m2, m3, m4, m5, m6)
                p8: scale(s, x + y) == scale(s, x) + scale(s, y) = L.extension(g8)
    l1: all(x + y == y + x for x in fab for y in fab) = auto(p1)
    l2: all(x + y + z == x + (y + z) for x in fab for y in fab for z in fab) = auto(p2)
    l3: all(x + scale(0, y) == x for x in fab for y in fab) = auto(p3)
    l4: all(x - y == x + scale(-1, y) for x in fab for y in fab) = auto(p4)
    l5: all(scale(1, x) == x for x in fab) = auto(p5)
    l6: all(scale(s, scale(t, x)) == scale(s * t, x) for s in real for t in real for x in fab) = auto(p6)
    l7: all(scale(s + t, x) == scale(s, x) + scale(t, x) for s in real for t in real for x in fab) = auto(p7)
    l8: all(scale(s, x + y) == scale(s, x) + scale(s, y) for s in real for x in fab for y in fab) = auto(p8)
    zs: any(w in Set[b].univ for w in vb) = vs_nonempty(h)
    w = choose(zs)
    wf: Fn[a, b](lambda i: w) in Set[Fn[a, b]].univ = L.member_univ
    ne: any(x in Set[Fn[a, b]].univ for x in fab) = by(wf, witness=Fn[a, b](lambda i: w))
    c1: all(implies(x in Set[Fn[a, b]].univ, implies(y in Set[Fn[a, b]].univ, x + y in Set[Fn[a, b]].univ)) for x in fab for y in fab) = auto(su)
    c2: all(implies(x in Set[Fn[a, b]].univ, scale(s, x) in Set[Fn[a, b]].univ) for s in real for x in fab) = auto(mu)
    return vs_intro(l1, l2, l3, l4, l5, l6, l7, l8, ne, c1, c2)


@theorem(theory="vectors")
def nm_intro(S: Set[a], N: "'a ⇒ real"):
    l1, l2, l3 = given(
        all(implies(x in S, 0 <= N(x)) for x in va),
        all(implies(x in S, implies(y in S, N(x + y) <= N(x) + N(y))) for x in va for y in va),
        all(implies(x in S, N(scale(s, x)) == abs(s) * N(x)) for s in real for x in va))
    show(is_seminorm(S, N))
    c1 = L.conjI(l2, l3)
    c2 = L.conjI(l1, c1)
    return by(L.is_seminorm_def, c2)


@theorem(theory="vectors")
def ns_intro(V: "('a set, 'a ⇒ real) prod"):
    vs, nm = given(is_vset(nset(V)), is_seminorm(nset(V), nnorm(V)))
    show(is_semi_nspace(V))
    c1 = L.conjI(vs, nm)
    return by(L.is_semi_nspace_def, c1)


@theorem(theory="vectors")
def rl_nset():
    show(nset(real_line) == Set[real].univ)
    return by((L.nset_def, L.real_line_def, L.pair_fst_def_1))


@theorem(theory="vectors")
def rl_norm(x: real):
    show(nnorm(real_line, x) == abs(x))
    return by((L.nnorm_def, L.real_line_def, L.pair_snd_def_1))


@theorem(theory="vectors")
def is_semi_nspace_real_line():
    show(is_semi_nspace(real_line))
    sn: nset(real_line) == Set[real].univ = rl_nset
    for x in real:
        if x in Set[real].univ:
            n1: nnorm(real_line, x) == abs(x) = rl_norm
            a0: 0 <= abs(x) = L.real_abs_pos
            p1: 0 <= nnorm(real_line, x) = by(n1, a0)
            for y in real:
                if y in Set[real].univ:
                    n2: nnorm(real_line, y) == abs(y) = rl_norm
                    n3: nnorm(real_line, x + y) == abs(x + y) = rl_norm
                    t: abs(x + y) <= abs(x) + abs(y) = linarith
                    p2: nnorm(real_line, x + y) <= nnorm(real_line, x) + nnorm(real_line, y) = linarith(n1, n2, n3, t)
            for s in real:
                m1: scale(s, x) == s * x = L.real_scale_def
                n4: nnorm(real_line, scale(s, x)) == abs(scale(s, x)) = rl_norm
                m2: abs(s * x) == abs(s) * abs(x) = L.real_abs_mul
                p3: nnorm(real_line, scale(s, x)) == abs(s) * nnorm(real_line, x) = by(n4, m1, m2, n1)
    l1: all(implies(x in Set[real].univ, 0 <= nnorm(real_line, x)) for x in real) = auto(p1)
    l2: all(implies(x in Set[real].univ, implies(y in Set[real].univ, nnorm(real_line, x + y) <= nnorm(real_line, x) + nnorm(real_line, y))) for x in real for y in real) = auto(p2)
    l3: all(implies(x in Set[real].univ, nnorm(real_line, scale(s, x)) == abs(s) * nnorm(real_line, x)) for s in real for x in real) = auto(p3)
    nm: is_seminorm(Set[real].univ, nnorm(real_line)) = nm_intro(l1, l2, l3)
    vs: is_vset(Set[real].univ) = is_vset_real
    vs2: is_vset(nset(real_line)) = by(sn, vs)
    nm2: is_seminorm(nset(real_line), nnorm(real_line)) = by(sn, nm)
    return ns_intro(vs2, nm2)


@theorem(theory="vectors")
def is_definite_real_line():
    show(is_definite(real_line))
    for x in real:
        if x in nset(real_line):
            if nnorm(real_line, x) == 0:
                z: nnorm(real_line, x) == 0
                n: nnorm(real_line, x) == abs(x) = rl_norm
                a0: abs(x) == 0 = by(z, n)
                x0: x == 0 = linarith(a0)
                s: scale(0, x) == 0 * x = L.real_scale_def
                m: 0 * x == 0 = ring
                r: x == scale(0, x) = by(x0, s, m)
    k: all(implies(x in nset(real_line), implies(nnorm(real_line, x) == 0, x == scale(0, x))) for x in real) = auto(r)
    return by(L.is_definite_def, k)


# --- The inner product -----------------------------------------------------------------------


@theorem(theory="vectors")
def vec_scale_at(s: real, x: Fn[a, real], i: a):
    show(scale(s, x)(i) == s * x(i))
    a1: scale(s, x)(i) == scale(s, x(i)) = by(L.fun_scale_def)
    a2: scale(s, x(i)) == s * x(i) = L.real_scale_def
    return by(a1, a2)


@theorem(theory="vectors")
def vec_plus_at(x: Fn[a, real], y: Fn[a, real], i: a):
    show((x + y)(i) == x(i) + y(i))
    return by(L.fun_plus_def)


@theorem(theory="vectors")
def vec_minus_at(x: Fn[a, real], y: Fn[a, real], i: a):
    show((x - y)(i) == x(i) - y(i))
    return by(L.fun_minus_def)


@theorem(theory="vectors")
def vec_dot_comm(J: Set[a], x: Fn[a, real], y: Fn[a, real]):
    show(vec_dot(J, x, y) == vec_dot(J, y, x))
    for i in va:
        if i in J:
            e: x(i) * y(i) == y(i) * x(i) = ring
    s: sum(J, lambda i: x(i) * y(i)) == sum(J, lambda i: y(i) * x(i)) = L.sum_eq(e)
    d1: vec_dot(J, x, y) == sum(J, lambda i: x(i) * y(i)) = L.vec_dot_def
    d2: vec_dot(J, y, x) == sum(J, lambda i: y(i) * x(i)) = L.vec_dot_def
    return by(d1, s, d2)


@theorem(theory="vectors")
def vec_dot_add_left(J: Set[a], x: Fn[a, real], y: Fn[a, real], z: Fn[a, real]):
    fin = given(finite(J))
    show(vec_dot(J, x + y, z) == vec_dot(J, x, z) + vec_dot(J, y, z))
    for i in va:
        if i in J:
            p: (x + y)(i) == x(i) + y(i) = vec_plus_at
            r: (x(i) + y(i)) * z(i) == x(i) * z(i) + y(i) * z(i) = ring
            e: (x + y)(i) * z(i) == x(i) * z(i) + y(i) * z(i) = by(p, r)
    s: sum(J, lambda i: (x + y)(i) * z(i)) == sum(J, lambda i: x(i) * z(i) + y(i) * z(i)) = L.sum_eq(e)
    t: sum(J, lambda i: x(i) * z(i) + y(i) * z(i)) == sum(J, lambda i: x(i) * z(i)) + sum(J, lambda i: y(i) * z(i)) = L.sum_add(fin)
    d1: vec_dot(J, x + y, z) == sum(J, lambda i: (x + y)(i) * z(i)) = L.vec_dot_def
    d2: vec_dot(J, x, z) == sum(J, lambda i: x(i) * z(i)) = L.vec_dot_def
    d3: vec_dot(J, y, z) == sum(J, lambda i: y(i) * z(i)) = L.vec_dot_def
    return by(d1, s, t, d2, d3)


@theorem(theory="vectors")
def vec_dot_scale_left(J: Set[a], c0: real, x: Fn[a, real], y: Fn[a, real]):
    show(vec_dot(J, scale(c0, x), y) == c0 * vec_dot(J, x, y))
    for i in va:
        if i in J:
            p: scale(c0, x)(i) == c0 * x(i) = vec_scale_at
            r: c0 * x(i) * y(i) == c0 * (x(i) * y(i)) = ring
            e: scale(c0, x)(i) * y(i) == c0 * (x(i) * y(i)) = by(p, r)
    s: sum(J, lambda i: scale(c0, x)(i) * y(i)) == sum(J, lambda i: c0 * (x(i) * y(i))) = L.sum_eq(e)
    t: sum(J, lambda i: c0 * (x(i) * y(i))) == c0 * sum(J, lambda i: x(i) * y(i)) = L.sum_lmul
    d1: vec_dot(J, scale(c0, x), y) == sum(J, lambda i: scale(c0, x)(i) * y(i)) = L.vec_dot_def
    d2: vec_dot(J, x, y) == sum(J, lambda i: x(i) * y(i)) = L.vec_dot_def
    return by(d1, s, t, d2)


@theorem(theory="vectors")
def vec_dot_add_right(J: Set[a], x: Fn[a, real], y: Fn[a, real], z: Fn[a, real]):
    fin = given(finite(J))
    show(vec_dot(J, z, x + y) == vec_dot(J, z, x) + vec_dot(J, z, y))
    m: vec_dot(J, x + y, z) == vec_dot(J, x, z) + vec_dot(J, y, z) = vec_dot_add_left(fin)
    s1: vec_dot(J, x + y, z) == vec_dot(J, z, x + y) = vec_dot_comm
    s2: vec_dot(J, x, z) == vec_dot(J, z, x) = vec_dot_comm
    s3: vec_dot(J, y, z) == vec_dot(J, z, y) = vec_dot_comm
    return by(m, s1, s2, s3)


@theorem(theory="vectors")
def vec_dot_scale_right(J: Set[a], c0: real, x: Fn[a, real], y: Fn[a, real]):
    show(vec_dot(J, y, scale(c0, x)) == c0 * vec_dot(J, y, x))
    m: vec_dot(J, scale(c0, x), y) == c0 * vec_dot(J, x, y) = vec_dot_scale_left
    s1: vec_dot(J, scale(c0, x), y) == vec_dot(J, y, scale(c0, x)) = vec_dot_comm
    s2: vec_dot(J, x, y) == vec_dot(J, y, x) = vec_dot_comm
    return by(m, s1, s2)


@theorem(theory="vectors")
def vec_dot_nonneg(J: Set[a], x: Fn[a, real]):
    show(0 <= vec_dot(J, x, x))
    for i in va:
        if i in J:
            e: 0 <= x(i) * x(i) = L.real_le_square
    s: 0 <= sum(J, lambda i: x(i) * x(i)) = L.sum_pos_le(e)
    d: vec_dot(J, x, x) == sum(J, lambda i: x(i) * x(i)) = L.vec_dot_def
    return by(d, s)


@theorem(theory="vectors")
def vec_dot_square(J: Set[a], s: real, x: Fn[a, real], t: real, y: Fn[a, real]):
    fin = given(finite(J))
    show(vec_dot(J, scale(s, x) + scale(t, y), scale(s, x) + scale(t, y))
         == s * s * vec_dot(J, x, x) + 2 * (s * t) * vec_dot(J, x, y) + t * t * vec_dot(J, y, y))
    w = scale(s, x) + scale(t, y)
    o: vec_dot(J, scale(s, x) + scale(t, y), w) == vec_dot(J, scale(s, x), w) + vec_dot(J, scale(t, y), w) = vec_dot_add_left(fin)
    o1: vec_dot(J, scale(s, x), w) == s * vec_dot(J, x, w) = vec_dot_scale_left
    o2: vec_dot(J, scale(t, y), w) == t * vec_dot(J, y, w) = vec_dot_scale_left
    i1: vec_dot(J, x, scale(s, x) + scale(t, y)) == vec_dot(J, x, scale(s, x)) + vec_dot(J, x, scale(t, y)) = vec_dot_add_right(fin)
    i2: vec_dot(J, y, scale(s, x) + scale(t, y)) == vec_dot(J, y, scale(s, x)) + vec_dot(J, y, scale(t, y)) = vec_dot_add_right(fin)
    j1: vec_dot(J, x, scale(s, x)) == s * vec_dot(J, x, x) = vec_dot_scale_right
    j2: vec_dot(J, x, scale(t, y)) == t * vec_dot(J, x, y) = vec_dot_scale_right
    j3: vec_dot(J, y, scale(s, x)) == s * vec_dot(J, y, x) = vec_dot_scale_right
    j4: vec_dot(J, y, scale(t, y)) == t * vec_dot(J, y, y) = vec_dot_scale_right
    cm: vec_dot(J, y, x) == vec_dot(J, x, y) = vec_dot_comm
    k1: vec_dot(J, x, w) == s * vec_dot(J, x, x) + t * vec_dot(J, x, y) = by(i1, j1, j2)
    k2: vec_dot(J, y, w) == s * vec_dot(J, x, y) + t * vec_dot(J, y, y) = by(i2, j3, j4, cm)
    r: (s * (s * vec_dot(J, x, x) + t * vec_dot(J, x, y)) + t * (s * vec_dot(J, x, y) + t * vec_dot(J, y, y))
        == s * s * vec_dot(J, x, x) + 2 * (s * t) * vec_dot(J, x, y) + t * t * vec_dot(J, y, y)) = ring
    u1: vec_dot(J, scale(s, x), w) == s * (s * vec_dot(J, x, x) + t * vec_dot(J, x, y)) = by(o1, k1)
    u2: vec_dot(J, scale(t, y), w) == t * (s * vec_dot(J, x, y) + t * vec_dot(J, y, y)) = by(o2, k2)
    return linarith(o, u1, u2, r)


@theorem(theory="vectors")
def cs_pos(p: real, q: real, d: real):
    q0, low = given(0 < q, 0 <= q * q * p + 2 * (q * -d) * d + -d * -d * q)
    show(d * d <= p * q)
    if ~(d * d <= p * q):
        above: ~(d * d <= p * q)
        gap: 0 < d * d - p * q = linarith(above)
        more: 0 < q * (d * d - p * q) = L.real_lt_mul(q0, gap)
        same: q * q * p + 2 * (q * -d) * d + -d * -d * q == -(q * (d * d - p * q)) = ring
        absurd: False = linarith(more, same, low)
    return auto


@theorem(theory="vectors")
def cs_zero(p: real, q: real, d: real):
    p0, qz, low = given(0 <= p, q == 0, 0 <= d * d * p + 2 * (d * -(p + 1)) * d + -(p + 1) * -(p + 1) * q)
    show(d * d <= p * q)
    zq: -(p + 1) * -(p + 1) * q == -(p + 1) * -(p + 1) * 0 = by(qz)
    same: d * d * p + 2 * (d * -(p + 1)) * d + -(p + 1) * -(p + 1) * 0 == -(p * (d * d)) - 2 * (d * d) = ring
    low0: 0 <= -(p * (d * d)) - 2 * (d * d) = linarith(low, zq, same)
    sq: 0 <= d * d = L.real_le_square
    more: 0 <= p * (d * d) = L.real_le_mul(p0, sq)
    below: d * d <= 0 = linarith(low0, more)
    pq: p * q == p * 0 = by(qz)
    z: p * 0 == 0 = ring
    return linarith(below, pq, z, sq)


@theorem(theory="vectors")
def cs_square(J: Set[a], x: Fn[a, real], y: Fn[a, real]):
    """Cauchy-Schwarz with squares."""
    fin = given(finite(J))
    show(vec_dot(J, x, y) * vec_dot(J, x, y) <= vec_dot(J, x, x) * vec_dot(J, y, y))
    p = vec_dot(J, x, x)
    q = vec_dot(J, y, y)
    d = vec_dot(J, x, y)
    p0: 0 <= p = vec_dot_nonneg
    q0: 0 <= q = vec_dot_nonneg
    if 0 < q:
        qp: 0 < q
        e: vec_dot(J, scale(q, x) + scale(-d, y), scale(q, x) + scale(-d, y)) == q * q * p + 2 * (q * -d) * d + -d * -d * q = vec_dot_square(fin)
        s: 0 <= vec_dot(J, scale(q, x) + scale(-d, y), scale(q, x) + scale(-d, y)) = vec_dot_nonneg
        low: 0 <= q * q * p + 2 * (q * -d) * d + -d * -d * q = by(e, s)
        return cs_pos(qp, low)
    else:
        qn: ~(0 < q)
        qz: q == 0 = linarith(q0, qn)
        e: vec_dot(J, scale(d, x) + scale(-(p + 1), y), scale(d, x) + scale(-(p + 1), y)) == d * d * p + 2 * (d * -(p + 1)) * d + -(p + 1) * -(p + 1) * q = vec_dot_square(fin)
        s: 0 <= vec_dot(J, scale(d, x) + scale(-(p + 1), y), scale(d, x) + scale(-(p + 1), y)) = vec_dot_nonneg
        low: 0 <= d * d * p + 2 * (d * -(p + 1)) * d + -(p + 1) * -(p + 1) * q = by(e, s)
        return cs_zero(p0, qz, low)


@theorem(theory="vectors")
def vec_norm_nonneg(J: Set[a], x: Fn[a, real]):
    show(0 <= vec_norm(J, x))
    low: 0 <= vec_dot(J, x, x) = vec_dot_nonneg
    r: 0 <= sqrt(vec_dot(J, x, x)) = L.sqrt_pos_le(low)
    d: vec_norm(J, x) == sqrt(vec_dot(J, x, x)) = L.vec_norm_def
    return by(d, r)


@theorem(theory="vectors")
def vec_norm_sq(J: Set[a], x: Fn[a, real]):
    show(vec_norm(J, x) * vec_norm(J, x) == vec_dot(J, x, x))
    low: 0 <= vec_dot(J, x, x) = vec_dot_nonneg
    s: power(sqrt(vec_dot(J, x, x)), 2) == vec_dot(J, x, x) = L.sqrt_pow_2(low)
    p: power(sqrt(vec_dot(J, x, x)), 2) == sqrt(vec_dot(J, x, x)) * sqrt(vec_dot(J, x, x)) = L.real_pow_2
    d: vec_norm(J, x) == sqrt(vec_dot(J, x, x)) = L.vec_norm_def
    return by(d, s, p)


@theorem(theory="vectors")
def vec_norm_least(J: Set[a], x: Fn[a, real], u: real):
    """A bound for the square of the norm gives a bound for the norm."""
    u0, low = given(0 <= u, vec_dot(J, x, x) <= u * u)
    show(vec_norm(J, x) <= u)
    p: power(u, 2) == u * u = L.real_pow_2
    k: vec_dot(J, x, x) <= power(u, 2) = linarith(low, p)
    r: sqrt(vec_dot(J, x, x)) <= u = L.real_le_lsqrt(u0, k)
    d: vec_norm(J, x) == sqrt(vec_dot(J, x, x)) = L.vec_norm_def
    return by(d, r)


@theorem(theory="vectors")
def vec_cauchy_schwarz(J: Set[a], x: Fn[a, real], y: Fn[a, real]):
    fin = given(finite(J))
    show(abs(vec_dot(J, x, y)) <= vec_norm(J, x) * vec_norm(J, y))
    d = vec_dot(J, x, y)
    p = vec_dot(J, x, x)
    q = vec_dot(J, y, y)
    k: d * d <= p * q = cs_square(fin)
    s: sqrt(d * d) <= sqrt(p * q) = L.sqrt_mono_le(k)
    w: power(d, 2) == d * d = L.real_pow_2
    a0: sqrt(power(d, 2)) == abs(d) = L.pow_2_sqrt_abs
    a1: sqrt(d * d) == abs(d) = by(w, a0)
    m: sqrt(p * q) == sqrt(p) * sqrt(q) = L.sqrt_mul
    n1: vec_norm(J, x) == sqrt(p) = L.vec_norm_def
    n2: vec_norm(J, y) == sqrt(q) = L.vec_norm_def
    return by(s, a1, m, n1, n2)


@theorem(theory="vectors")
def vec_norm_triangle(J: Set[a], x: Fn[a, real], y: Fn[a, real]):
    fin = given(finite(J))
    show(vec_norm(J, x + y) <= vec_norm(J, x) + vec_norm(J, y))
    p = vec_dot(J, x, x)
    q = vec_dot(J, y, y)
    d = vec_dot(J, x, y)
    l1: vec_dot(J, x + y, x + y) == vec_dot(J, x, x + y) + vec_dot(J, y, x + y) = vec_dot_add_left(fin)
    l2: vec_dot(J, x, x + y) == vec_dot(J, x, x) + vec_dot(J, x, y) = vec_dot_add_right(fin)
    l3: vec_dot(J, y, x + y) == vec_dot(J, y, x) + vec_dot(J, y, y) = vec_dot_add_right(fin)
    cm: vec_dot(J, y, x) == d = vec_dot_comm
    cs: abs(d) <= vec_norm(J, x) * vec_norm(J, y) = vec_cauchy_schwarz(fin)
    sx: vec_norm(J, x) * vec_norm(J, x) == p = vec_norm_sq
    sy: vec_norm(J, y) * vec_norm(J, y) == q = vec_norm_sq
    ex: ((vec_norm(J, x) + vec_norm(J, y)) * (vec_norm(J, x) + vec_norm(J, y))
         == vec_norm(J, x) * vec_norm(J, x) + 2 * (vec_norm(J, x) * vec_norm(J, y)) + vec_norm(J, y) * vec_norm(J, y)) = ring
    ab: d <= abs(d) = linarith
    low: vec_dot(J, x + y, x + y) <= (vec_norm(J, x) + vec_norm(J, y)) * (vec_norm(J, x) + vec_norm(J, y)) = linarith(l1, l2, l3, cm, cs, sx, sy, ex, ab)
    n1: 0 <= vec_norm(J, x) = vec_norm_nonneg
    n2: 0 <= vec_norm(J, y) = vec_norm_nonneg
    u0: 0 <= vec_norm(J, x) + vec_norm(J, y) = linarith(n1, n2)
    return vec_norm_least(u0, low)


@theorem(theory="vectors")
def vec_norm_scale(J: Set[a], s: real, x: Fn[a, real]):
    show(vec_norm(J, scale(s, x)) == abs(s) * vec_norm(J, x))
    p = vec_dot(J, x, x)
    o: vec_dot(J, scale(s, x), scale(s, x)) == s * vec_dot(J, x, scale(s, x)) = vec_dot_scale_left
    i: vec_dot(J, x, scale(s, x)) == s * vec_dot(J, x, x) = vec_dot_scale_right
    r: s * (s * p) == s * s * p = ring
    q: vec_dot(J, scale(s, x), scale(s, x)) == s * s * p = by(o, i, r)
    m: sqrt(s * s * p) == sqrt(s * s) * sqrt(p) = L.sqrt_mul
    w: power(s, 2) == s * s = L.real_pow_2
    a0: sqrt(power(s, 2)) == abs(s) = L.pow_2_sqrt_abs
    a1: sqrt(s * s) == abs(s) = by(w, a0)
    n1: vec_norm(J, scale(s, x)) == sqrt(vec_dot(J, scale(s, x), scale(s, x))) = L.vec_norm_def
    n2: vec_norm(J, x) == sqrt(p) = L.vec_norm_def
    return by(n1, q, m, a1, n2)


@theorem(theory="vectors")
def sum_term_le(J: Set[a], g: "'a ⇒ real", i: a):
    """One term of a sum of nonnegative terms is at most the sum."""
    fin, pos, iJ = given(finite(J), all(implies(j in J, 0 <= g(j)) for j in va), i in J)
    show(g(i) <= sum(J, g))
    d: sum(delete(J, i), g) == sum(J, g) - g(i) = L.sum_delete(fin, iJ)
    for j in va:
        if j in delete(J, i):
            jd: j in delete(J, i)
            jm: ~(j == i) and j in J = by(L.member_delete, jd)
            jJ: j in J = auto(jm)
            p: 0 <= g(j) = pos
    z: 0 <= sum(delete(J, i), g) = L.sum_pos_le(p)
    return linarith(d, z)


@theorem(theory="vectors")
def vec_norm_coord(J: Set[a], x: Fn[a, real], i: a):
    fin, iJ = given(finite(J), i in J)
    show(abs(x(i)) <= vec_norm(J, x))
    for j in va:
        if j in J:
            e: 0 <= x(j) * x(j) = L.real_le_square
    pos: all(implies(j in J, 0 <= x(j) * x(j)) for j in va) = auto(e)
    t: x(i) * x(i) <= sum(J, lambda j: x(j) * x(j)) = sum_term_le(fin, pos, iJ)
    d: vec_dot(J, x, x) == sum(J, lambda j: x(j) * x(j)) = L.vec_dot_def
    k: x(i) * x(i) <= vec_dot(J, x, x) = by(t, d)
    s: sqrt(x(i) * x(i)) <= sqrt(vec_dot(J, x, x)) = L.sqrt_mono_le(k)
    w: power(x(i), 2) == x(i) * x(i) = L.real_pow_2
    a0: sqrt(power(x(i), 2)) == abs(x(i)) = L.pow_2_sqrt_abs
    a1: sqrt(x(i) * x(i)) == abs(x(i)) = by(w, a0)
    n: vec_norm(J, x) == sqrt(vec_dot(J, x, x)) = L.vec_norm_def
    return by(s, a1, n)


@theorem(theory="vectors")
def vec_norm_le_sum(J: Set[a], x: Fn[a, real]):
    fin = given(finite(J))
    show(vec_norm(J, x) <= sum(J, lambda i: abs(x(i))))
    u = sum(J, lambda i: abs(x(i)))
    for j in va:
        if j in J:
            e: 0 <= abs(x(j)) = L.real_abs_pos
    u0: 0 <= sum(J, lambda i: abs(x(i))) = L.sum_pos_le(e)
    pos: all(implies(j in J, 0 <= abs(x(j))) for j in va) = auto(e)
    for i in va:
        if i in J:
            iJ: i in J
            t: abs(x(i)) <= sum(J, lambda j: abs(x(j))) = sum_term_le(fin, pos, iJ)
            a0: 0 <= abs(x(i)) = L.real_abs_pos
            m: abs(x(i)) * abs(x(i)) <= abs(x(i)) * u = L.real_le_lmul(a0, t)
            am: abs(x(i) * x(i)) == abs(x(i)) * abs(x(i)) = L.real_abs_mul
            sq: 0 <= x(i) * x(i) = L.real_le_square
            ap: abs(x(i) * x(i)) == x(i) * x(i) = linarith(sq)
            cm: abs(x(i)) * u == u * abs(x(i)) = ring
            h: x(i) * x(i) <= u * abs(x(i)) = linarith(m, am, ap, cm)
    s: sum(J, lambda i: x(i) * x(i)) <= sum(J, lambda i: u * abs(x(i))) = L.sum_le(fin, h)
    l: sum(J, lambda i: u * abs(x(i))) == u * sum(J, lambda i: abs(x(i))) = L.sum_lmul
    d: vec_dot(J, x, x) == sum(J, lambda i: x(i) * x(i)) = L.vec_dot_def
    k: vec_dot(J, x, x) <= u * u = by(linarith, s, l, d)
    return vec_norm_least(u0, k)


@theorem(theory="vectors")
def vec_norm_eq_0(J: Set[a], x: Fn[a, real]):
    fin = given(finite(J))
    show((vec_norm(J, x) == 0) == all(implies(i in J, x(i) == 0) for i in va))
    if vec_norm(J, x) == 0:
        z: vec_norm(J, x) == 0
        for i in va:
            if i in J:
                iJ: i in J
                c0: abs(x(i)) <= vec_norm(J, x) = vec_norm_coord(fin, iJ)
                r: x(i) == 0 = linarith(c0, z)
        res: all(implies(i in J, x(i) == 0) for i in va) = auto(r)
    fwd: implies(vec_norm(J, x) == 0, all(implies(i in J, x(i) == 0) for i in va)) = auto
    if all(implies(i in J, x(i) == 0) for i in va):
        h: all(implies(i in J, x(i) == 0) for i in va)
        for i in va:
            if i in J:
                q: x(i) == 0 = h
                m: x(i) * x(i) == 0 * 0 = by(q)
                m2: 0 * 0 == real(0) = ring
                t: x(i) * x(i) == 0 = by(m, m2)
        z0: sum(J, lambda i: x(i) * x(i)) == 0 = L.sum_eq_0(t)
        d: vec_dot(J, x, x) == sum(J, lambda i: x(i) * x(i)) = L.vec_dot_def
        d0: vec_dot(J, x, x) == 0 = by(d, z0)
        n: vec_norm(J, x) == sqrt(vec_dot(J, x, x)) = L.vec_norm_def
        s0: sqrt(0) == 0 = L.sqrt_0
        back0: vec_norm(J, x) == 0 = by(n, d0, s0)
    bwd: implies(all(implies(i in J, x(i) == 0) for i in va), vec_norm(J, x) == 0) = auto
    return by(blast, fwd, bwd)


# --- R^J -------------------------------------------------------------------------------------


@theorem(theory="vectors")
def vecs_mem(J: Set[a], x: Fn[a, real]):
    show((x in vecs(J)) == all(implies(~(i in J), x(i) == 0) for i in va))
    return by((L.vecs_def, L.member_collect))


@theorem(theory="vectors")
def vec_space_nset(J: Set[a]):
    show(nset(vec_space(J)) == vecs(J))
    return by((L.nset_def, L.vec_space_def, L.pair_fst_def_1))


@theorem(theory="vectors")
def vec_space_norm(J: Set[a], x: Fn[a, real]):
    show(nnorm(vec_space(J), x) == vec_norm(J, x))
    return by((L.nnorm_def, L.vec_space_def, L.pair_snd_def_1))


@theorem(theory="vectors")
def coord_space_nset(J: Set[a]):
    show(nset(coord_space(J)) == Set[Fn[a, real]].univ)
    return by((L.nset_def, L.coord_space_def, L.pair_fst_def_1))


@theorem(theory="vectors")
def coord_space_norm(J: Set[a], x: Fn[a, real]):
    show(nnorm(coord_space(J), x) == vec_norm(J, x))
    return by((L.nnorm_def, L.coord_space_def, L.pair_snd_def_1))


@theorem(theory="vectors")
def vec_zero_at(x: Fn[a, real], i: a):
    show(scale(0, x)(i) == 0)
    p: scale(0, x)(i) == 0 * x(i) = vec_scale_at
    z: 0 * x(i) == 0 = ring
    return by(p, z)


@theorem(theory="vectors")
def vecs_zero(J: Set[a], x: Fn[a, real]):
    show(scale(0, x) in vecs(J))
    for i in va:
        if ~(i in J):
            z: scale(0, x)(i) == 0 = vec_zero_at
    k: all(implies(~(i in J), scale(0, x)(i) == 0) for i in va) = auto(z)
    return by(L.vecs_mem, k)


@theorem(theory="vectors")
def vecs_add(J: Set[a], x: Fn[a, real], y: Fn[a, real]):
    hx, hy = given(x in vecs(J), y in vecs(J))
    show(x + y in vecs(J))
    zx: all(implies(~(i in J), x(i) == 0) for i in va) = by(L.vecs_mem, hx)
    zy: all(implies(~(i in J), y(i) == 0) for i in va) = by(L.vecs_mem, hy)
    for i in va:
        if ~(i in J):
            a1: x(i) == 0 = zx
            a2: y(i) == 0 = zy
            a3: (x + y)(i) == x(i) + y(i) = vec_plus_at
            z: (x + y)(i) == 0 = linarith(a1, a2, a3)
    k: all(implies(~(i in J), (x + y)(i) == 0) for i in va) = auto(z)
    return by(L.vecs_mem, k)


@theorem(theory="vectors")
def vecs_scale(J: Set[a], s: real, x: Fn[a, real]):
    hx = given(x in vecs(J))
    show(scale(s, x) in vecs(J))
    zx: all(implies(~(i in J), x(i) == 0) for i in va) = by(L.vecs_mem, hx)
    for i in va:
        if ~(i in J):
            a1: x(i) == 0 = zx
            a2: scale(s, x)(i) == s * x(i) = vec_scale_at
            m: s * x(i) == s * 0 = by(a1)
            n: s * 0 == 0 = ring
            z: scale(s, x)(i) == 0 = by(a2, m, n)
    k: all(implies(~(i in J), scale(s, x)(i) == 0) for i in va) = auto(z)
    return by(L.vecs_mem, k)


@theorem(theory="vectors")
def is_vset_vec(J: Set[a]):
    show(is_vset(vecs(J)))
    r: is_vset(Set[real].univ) = is_vset_real
    f: is_vset(Set[Fn[a, real]].univ) = is_vset_fun(r)
    zf: scale(0, Fn[a, real](lambda i: real(0))) in vecs(J) = vecs_zero
    ne: any(x in vecs(J) for x in vecsA) = by(zf, witness=scale(0, Fn[a, real](lambda i: real(0))))
    for x in vecsA:
        if x in vecs(J):
            for y in vecsA:
                if y in vecs(J):
                    p: x + y in vecs(J) = vecs_add
            for s in real:
                q: scale(s, x) in vecs(J) = vecs_scale
    c1: all(implies(x in vecs(J), implies(y in vecs(J), x + y in vecs(J))) for x in vecsA for y in vecsA) = auto(p)
    c2: all(implies(x in vecs(J), scale(s, x) in vecs(J)) for s in real for x in vecsA) = auto(q)
    return vs_subset(f, ne, c1, c2)


@theorem(theory="vectors")
def is_seminorm_vec(J: Set[a], S: "('a ⇒ real) set"):
    fin = given(finite(J))
    show(is_seminorm(S, lambda x: vec_norm(J, x)))
    for x in vecsA:
        if x in S:
            p1: 0 <= vec_norm(J, x) = vec_norm_nonneg
            for y in vecsA:
                if y in S:
                    p2: vec_norm(J, x + y) <= vec_norm(J, x) + vec_norm(J, y) = vec_norm_triangle(fin)
            for s in real:
                p3: vec_norm(J, scale(s, x)) == abs(s) * vec_norm(J, x) = vec_norm_scale
    l1: all(implies(x in S, 0 <= vec_norm(J, x)) for x in vecsA) = auto(p1)
    l2: all(implies(x in S, implies(y in S, vec_norm(J, x + y) <= vec_norm(J, x) + vec_norm(J, y))) for x in vecsA for y in vecsA) = auto(p2)
    l3: all(implies(x in S, vec_norm(J, scale(s, x)) == abs(s) * vec_norm(J, x)) for s in real for x in vecsA) = auto(p3)
    return nm_intro(l1, l2, l3)


@theorem(theory="vectors")
def vec_norm_fun(J: Set[a]):
    show(nnorm(vec_space(J)) == Fn[Fn[a, real], real](lambda x: vec_norm(J, x)))
    for x in vecsA:
        e: nnorm(vec_space(J), x) == vec_norm(J, x) = vec_space_norm
    return by(L.extension, e)


@theorem(theory="vectors")
def coord_norm_fun(J: Set[a]):
    show(nnorm(coord_space(J)) == Fn[Fn[a, real], real](lambda x: vec_norm(J, x)))
    for x in vecsA:
        e: nnorm(coord_space(J), x) == vec_norm(J, x) = coord_space_norm
    return by(L.extension, e)


@theorem(theory="vectors")
def is_semi_nspace_vec_space(J: Set[a]):
    fin = given(finite(J))
    show(is_semi_nspace(vec_space(J)))
    sn: nset(vec_space(J)) == vecs(J) = vec_space_nset
    nf: nnorm(vec_space(J)) == Fn[Fn[a, real], real](lambda x: vec_norm(J, x)) = vec_norm_fun
    v: is_vset(vecs(J)) = is_vset_vec
    n: is_seminorm(vecs(J), lambda x: vec_norm(J, x)) = is_seminorm_vec(fin)
    v2: is_vset(nset(vec_space(J))) = by(sn, v)
    n2: is_seminorm(nset(vec_space(J)), nnorm(vec_space(J))) = by(sn, nf, n)
    return ns_intro(v2, n2)


@theorem(theory="vectors")
def is_semi_nspace_coord_space(J: Set[a]):
    fin = given(finite(J))
    show(is_semi_nspace(coord_space(J)))
    sn: nset(coord_space(J)) == Set[Fn[a, real]].univ = coord_space_nset
    nf: nnorm(coord_space(J)) == Fn[Fn[a, real], real](lambda x: vec_norm(J, x)) = coord_norm_fun
    r: is_vset(Set[real].univ) = is_vset_real
    v: is_vset(Set[Fn[a, real]].univ) = is_vset_fun(r)
    n: is_seminorm(Set[Fn[a, real]].univ, lambda x: vec_norm(J, x)) = is_seminorm_vec(fin)
    v2: is_vset(nset(coord_space(J))) = by(sn, v)
    n2: is_seminorm(nset(coord_space(J)), nnorm(coord_space(J))) = by(sn, nf, n)
    return ns_intro(v2, n2)


@theorem(theory="vectors")
def is_definite_vec_space(J: Set[a]):
    fin = given(finite(J))
    show(is_definite(vec_space(J)))
    sn: nset(vec_space(J)) == vecs(J) = vec_space_nset
    for x in vecsA:
        if x in nset(vec_space(J)):
            if nnorm(vec_space(J), x) == 0:
                xs: x in nset(vec_space(J))
                z0: nnorm(vec_space(J), x) == 0
                xv: x in vecs(J) = by(sn, xs)
                out_: all(implies(~(i in J), x(i) == 0) for i in va) = by(L.vecs_mem, xv)
                nv: nnorm(vec_space(J), x) == vec_norm(J, x) = vec_space_norm
                z: vec_norm(J, x) == 0 = by(z0, nv)
                iff_: (vec_norm(J, x) == 0) == all(implies(i in J, x(i) == 0) for i in va) = vec_norm_eq_0(fin)
                in_: all(implies(i in J, x(i) == 0) for i in va) = by(blast, iff_, z)
                for i in va:
                    if i in J:
                        a0: x(i) == 0 = in_
                    else:
                        a1: x(i) == 0 = out_
                    x0: x(i) == 0 = auto(a0, a1)
                    r: scale(0, x)(i) == 0 = vec_zero_at
                    e: x(i) == scale(0, x)(i) = by(x0, r)
                res: x == scale(0, x) = L.extension(e)
    k: all(implies(x in nset(vec_space(J)), implies(nnorm(vec_space(J), x) == 0, x == scale(0, x))) for x in vecsA) = auto(res)
    return by(L.is_definite_def, k)


# --- The metric and limits -------------------------------------------------------------------


@theorem(theory="vectors")
def is_nspace_real_line():
    show(is_nspace(real_line))
    s: is_semi_nspace(real_line) = L.is_semi_nspace_real_line
    d: is_definite(real_line) = L.is_definite_real_line
    return nspace_intro(s, d)


@theorem(theory="vectors")
def is_nspace_vec_space(J: Set[a]):
    fin = given(finite(J))
    show(is_nspace(vec_space(J)))
    s: is_semi_nspace(vec_space(J)) = is_semi_nspace_vec_space(fin)
    d: is_definite(vec_space(J)) = is_definite_vec_space(fin)
    return nspace_intro(s, d)


@theorem(theory="vectors")
def zero_seminorm(S: Set[a]):
    """The function 0 is a seminorm on every vector space."""
    vs = given(is_vset(S))
    show(is_semi_nspace(Pair(S, Fn[a, real](lambda x: real(0)))))
    N = Fn[a, real](lambda x: real(0))
    V = Pair(S, N)
    es: nset(V) == S = by((L.nset_def, L.pair_fst_def_1))
    en: nnorm(V) == N = by((L.nnorm_def, L.pair_snd_def_1))
    for x in va:
        n0: N(x) == 0 = auto
        g: nnorm(V, x) == 0 = by(en, n0)
    ga: all(nnorm(V, x) == 0 for x in va) = auto(g)
    for x in va:
        if x in nset(V):
            z: nnorm(V, x) == 0 = ga
            p1: 0 <= nnorm(V, x) = linarith(z)
            for y in va:
                if y in nset(V):
                    zy: nnorm(V, y) == 0 = ga
                    zz: nnorm(V, x + y) == 0 = ga
                    p2: nnorm(V, x + y) <= nnorm(V, x) + nnorm(V, y) = linarith(z, zy, zz)
            for s in real:
                zs: nnorm(V, scale(s, x)) == 0 = ga
                m0: abs(s) * nnorm(V, x) == abs(s) * 0 = by(z)
                m: abs(s) * 0 == 0 = ring
                p3: nnorm(V, scale(s, x)) == abs(s) * nnorm(V, x) = linarith(zs, m0, m)
    l1: all(implies(x in nset(V), 0 <= nnorm(V, x)) for x in va) = auto(p1)
    l2: all(implies(x in nset(V), implies(y in nset(V), nnorm(V, x + y) <= nnorm(V, x) + nnorm(V, y))) for x in va for y in va) = auto(p2)
    l3: all(implies(x in nset(V), nnorm(V, scale(s, x)) == abs(s) * nnorm(V, x)) for s in real for x in va) = auto(p3)
    nm: is_seminorm(nset(V), nnorm(V)) = nm_intro(l1, l2, l3)
    vs2: is_vset(nset(V)) = by(es, vs)
    return ns_intro(vs2, nm)


@theorem(theory="vectors")
def zero_seminorm_not_norm():
    """The function 0 on the reals is a seminorm and not a norm: it is 0 at 1."""
    show(is_semi_nspace(Pair(Set[real].univ, Fn[real, real](lambda x: real(0)))) and ~is_nspace(Pair(Set[real].univ, Fn[real, real](lambda x: real(0)))))
    N = Fn[real, real](lambda x: real(0))
    V = Pair(Set[real].univ, N)
    r: is_vset(Set[real].univ) = is_vset_real
    s: is_semi_nspace(V) = zero_seminorm(r)
    if is_nspace(V):
        h: is_nspace(V)
        d = L.is_definite_def(nspace_definite(h))
        es: nset(V) == Set[real].univ = by((L.nset_def, L.pair_fst_def_1))
        en: nnorm(V) == N = by((L.nnorm_def, L.pair_snd_def_1))
        m: real(1) in nset(V) = by(es, L.member_univ)
        z0: N(1) == 0 = auto
        z: nnorm(V, 1) == 0 = by(en, z0)
        e: real(1) == scale(0, real(1)) = by(d, m, z)
        e2: scale(0, real(1)) == 0 * real(1) = L.real_scale_def
        no: False = linarith(e, e2)
    return L.conjI(s, L.negI(no))


@theorem(theory="vectors")
def ns_dist_metric(V: "('a set, 'a ⇒ real) prod"):
    sv, dv = given(is_semi_nspace(V), is_definite(V))
    show(is_metric_space(Pair(nset(V), Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p))))))
    vv = ns_vset(sv)
    for x in va:
        for y in va:
            d_k: Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(x, y)) == nnorm(V, pair_fst(Pair(x, y)) - pair_snd(Pair(x, y))) = auto
            d_1: pair_fst(Pair(x, y)) == x = L.pair_fst_def_1
            d_2: pair_snd(Pair(x, y)) == y = L.pair_snd_def_1
            d: Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(x, y)) == nnorm(V, x - y) = by(d_k, d_1, d_2)
            if x in nset(V) and y in nset(V):
                h: x in nset(V) and y in nset(V)
                xv: x in nset(V) = auto(h)
                yv: y in nset(V) = auto(h)
                sub: x - y in nset(V) = ns_sub(sv, xv, yv)
                n0: 0 <= nnorm(V, x - y) = ns_nonneg(sv, sub)
                p1: 0 <= Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(x, y)) = by(d, n0)
                if nnorm(V, x - y) == 0:
                    z: nnorm(V, x - y) == 0
                    f1: x == y = vs_definite_eq(sv, dv, xv, yv, z)
                z1: implies(nnorm(V, x - y) == 0, x == y) = auto(f1)
                if x == y:
                    e: x == y
                    f2: nnorm(V, x - y) == 0 = ns_norm_diff_zero(sv, e)
                z2: implies(x == y, nnorm(V, x - y) == 0) = auto(f2)
                i2: (nnorm(V, x - y) == 0) == (x == y) = by(blast, z1, z2)
                p2: (Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(x, y)) == 0) == (x == y) = by(d, i2)
                d2_k: Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(y, x)) == nnorm(V, pair_fst(Pair(y, x)) - pair_snd(Pair(y, x))) = auto
                d2_1: pair_fst(Pair(y, x)) == y = L.pair_fst_def_1
                d2_2: pair_snd(Pair(y, x)) == x = L.pair_snd_def_1
                d2: Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(y, x)) == nnorm(V, y - x) = by(d2_k, d2_1, d2_2)
                sw: nnorm(V, x - y) == nnorm(V, y - x) = vs_norm_swap(sv, xv, yv)
                p3: Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(x, y)) == Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(y, x)) = by(d, d2, sw)
            for z in va:
                if x in nset(V) and y in nset(V) and z in nset(V):
                    h3: x in nset(V) and y in nset(V) and z in nset(V)
                    x3: x in nset(V) = auto(h3)
                    y3: y in nset(V) = auto(h3)
                    z3: z in nset(V) = auto(h3)
                    a1: x - y in nset(V) = ns_sub(sv, x3, y3)
                    a2: y - z in nset(V) = ns_sub(sv, y3, z3)
                    rg: x - z == x - y + (y - z) = vs_regroup(vv)
                    t: nnorm(V, x - y + (y - z)) <= nnorm(V, x - y) + nnorm(V, y - z) = ns_triangle(sv, a1, a2)
                    t2: nnorm(V, x - z) <= nnorm(V, x - y) + nnorm(V, y - z) = by(rg, t)
                    e1_k: Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(x, z)) == nnorm(V, pair_fst(Pair(x, z)) - pair_snd(Pair(x, z))) = auto
                    e1_1: pair_fst(Pair(x, z)) == x = L.pair_fst_def_1
                    e1_2: pair_snd(Pair(x, z)) == z = L.pair_snd_def_1
                    e1: Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(x, z)) == nnorm(V, x - z) = by(e1_k, e1_1, e1_2)
                    e2_k: Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(x, y)) == nnorm(V, pair_fst(Pair(x, y)) - pair_snd(Pair(x, y))) = auto
                    e2_1: pair_fst(Pair(x, y)) == x = L.pair_fst_def_1
                    e2_2: pair_snd(Pair(x, y)) == y = L.pair_snd_def_1
                    e2: Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(x, y)) == nnorm(V, x - y) = by(e2_k, e2_1, e2_2)
                    e3_k: Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(y, z)) == nnorm(V, pair_fst(Pair(y, z)) - pair_snd(Pair(y, z))) = auto
                    e3_1: pair_fst(Pair(y, z)) == y = L.pair_fst_def_1
                    e3_2: pair_snd(Pair(y, z)) == z = L.pair_snd_def_1
                    e3: Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(y, z)) == nnorm(V, y - z) = by(e3_k, e3_1, e3_2)
                    p4: Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(x, z)) <= Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(x, y)) + Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(y, z)) = by(e1, e2, e3, t2)
    m1: all(implies(x in nset(V) and y in nset(V), 0 <= Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(x, y))) for x in va for y in va) = auto(p1)
    m2: all(implies(x in nset(V) and y in nset(V), (Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(x, y)) == 0) == (x == y)) for x in va for y in va) = auto(p2)
    m3: all(implies(x in nset(V) and y in nset(V), Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(x, y)) == Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(y, x))) for x in va for y in va) = auto(p3)
    m4: all(implies(x in nset(V) and y in nset(V) and z in nset(V), Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(x, z)) <= Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(x, y)) + Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(y, z))) for x in va for y in va for z in va) = auto(p4)
    c1 = L.conjI(m3, m4)
    c2 = L.conjI(m2, c1)
    c3 = L.conjI(m1, c2)
    return by(L.is_metric_space_def_1, c3)


@theorem(theory="vectors")
def nmetric_mspace(V: "('a set, 'a ⇒ real) prod"):
    sv, dv = given(is_semi_nspace(V), is_definite(V))
    show(mspace(nmetric(V)) == nset(V))
    m: is_metric_space(Pair(nset(V), Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p))))) = ns_dist_metric(sv, dv)
    k: mspace(mk_metric(Pair(nset(V), Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))))) == nset(V) = L.mspace_mk_metric(m)
    d: nmetric(V) == mk_metric(Pair(nset(V), Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p))))) = by(L.nmetric_def)
    return by(d, k)


@theorem(theory="vectors")
def nmetric_mdist(V: "('a set, 'a ⇒ real) prod", x: a, y: a):
    sv, dv = given(is_semi_nspace(V), is_definite(V))
    show(mdist(nmetric(V), Pair(x, y)) == nnorm(V, x - y))
    m: is_metric_space(Pair(nset(V), Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p))))) = ns_dist_metric(sv, dv)
    k: mdist(mk_metric(Pair(nset(V), Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))))) == Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p))) = L.mdist_mk_metric(m)
    d: nmetric(V) == mk_metric(Pair(nset(V), Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p))))) = by(L.nmetric_def)
    k2: mdist(nmetric(V)) == Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p))) = by(d, k)
    e_k: Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(x, y)) == nnorm(V, pair_fst(Pair(x, y)) - pair_snd(Pair(x, y))) = auto
    e_1: pair_fst(Pair(x, y)) == x = L.pair_fst_def_1
    e_2: pair_snd(Pair(x, y)) == y = L.pair_snd_def_1
    e: Fn["('a, 'a) prod", real](lambda p: nnorm(V, pair_fst(p) - pair_snd(p)))(Pair(x, y)) == nnorm(V, x - y) = by(e_k, e_1, e_2)
    return by(k2, e)


@theorem(theory="vectors")
def nlimit_limitin(V: "('a set, 'a ⇒ real) prod", f: "'b ⇒ 'a", l: a, net: "'b net"):
    sv, dv, lv, fv = given(is_semi_nspace(V), is_definite(V), l in nset(V), all(f(t) in nset(V) for t in vb))
    show(nlimit(V, f, l, net) == limitin(mtopology(nmetric(V)), f, l, net))
    ms: mspace(nmetric(V)) == nset(V) = nmetric_mspace(sv, dv)
    lm: l in mspace(nmetric(V)) = by(ms, lv)
    for t in vb:
        ft: f(t) in nset(V) = fv
        ftm: f(t) in mspace(nmetric(V)) = by(ms, ft)
        sub: f(t) - l in nset(V) = ns_sub(sv, ft, lv)
        n0: 0 <= nnorm(V, f(t) - l) = ns_nonneg(sv, sub)
        ab: abs(nnorm(V, f(t) - l) - 0) == nnorm(V, f(t) - l) = linarith(n0)
        md: mdist(nmetric(V), Pair(f(t), l)) == nnorm(V, f(t) - l) = nmetric_mdist(sv, dv)
        for e in real:
            e1: (abs(nnorm(V, f(t) - l) - 0) < e) == (nnorm(V, f(t) - l) < e) = by(ab)
            e2: (mdist(nmetric(V), Pair(f(t), l)) < e) == (nnorm(V, f(t) - l) < e) = by(md)
            e3: (f(t) in mspace(nmetric(V)) and mdist(nmetric(V), Pair(f(t), l)) < e) == (abs(nnorm(V, f(t) - l) - 0) < e) = by(blast, ftm, e1, e2)
    for e in real:
        eqf: Fn["'b", bool](lambda t: f(t) in mspace(nmetric(V)) and mdist(nmetric(V), Pair(f(t), l)) < e) == Fn["'b", bool](lambda t: abs(nnorm(V, f(t) - l) - 0) < e) = L.extension(e3)
        ev: eventually(lambda t: f(t) in mspace(nmetric(V)) and mdist(nmetric(V), Pair(f(t), l)) < e, net) == eventually(lambda t: abs(nnorm(V, f(t) - l) - 0) < e, net) = by(eqf)
    all_: all(eventually(lambda t: f(t) in mspace(nmetric(V)) and mdist(nmetric(V), Pair(f(t), l)) < e, net) == eventually(lambda t: abs(nnorm(V, f(t) - l) - 0) < e, net) for e in real) = auto(ev)
    d1: nlimit(V, f, l, net) == tendsto_real(lambda t: nnorm(V, f(t) - l), 0, net) = by(L.nlimit_def)
    d2: tendsto_real(lambda t: nnorm(V, f(t) - l), 0, net) == all(implies(0 < e, eventually(lambda t: abs(nnorm(V, f(t) - l) - 0) < e, net)) for e in real) = by(L.tendsto_real_def)
    d3: limitin(mtopology(nmetric(V)), f, l, net) == (l in mspace(nmetric(V)) and all(implies(0 < e, eventually(lambda t: f(t) in mspace(nmetric(V)) and mdist(nmetric(V), Pair(f(t), l)) < e, net)) for e in real)) = by(L.limitin_metric)
    d4: limitin(mtopology(nmetric(V)), f, l, net) == all(implies(0 < e, eventually(lambda t: abs(nnorm(V, f(t) - l) - 0) < e, net)) for e in real) = by(blast, d3, lm, all_)
    return by(d1, d2, d4)


@theorem(theory="vectors")
def reallim_shift(f: "'b ⇒ real", l: real, net: "'b net"):
    show(tendsto_real(lambda t: f(t) - l, 0, net) == tendsto_real(f, l, net))
    if tendsto_real(lambda t: f(t) - l, 0, net):
        h: tendsto_real(lambda t: f(t) - l, 0, net)
        c0: tendsto_real(lambda t: l, l, net) = L.reallim_const
        s: tendsto_real(lambda t: f(t) - l + l, 0 + l, net) = L.reallim_add(h, c0)
        for t in vb:
            e: f(t) - l + l == f(t) = ring
        ef: Fn["'b", real](lambda t: f(t) - l + l) == f = L.extension(e)
        z: 0 + l == l = ring
        r: tendsto_real(f, l, net) = by(s, ef, z)
    fwd: implies(tendsto_real(lambda t: f(t) - l, 0, net), tendsto_real(f, l, net)) = auto(r)
    if tendsto_real(f, l, net):
        h2: tendsto_real(f, l, net)
        r2: tendsto_real(lambda t: f(t) - l, 0, net) = L.reallim_null(h2)
    bwd: implies(tendsto_real(f, l, net), tendsto_real(lambda t: f(t) - l, 0, net)) = auto(r2)
    return by(blast, fwd, bwd)


@theorem(theory="vectors")
def nlimit_real_line(f: "'b ⇒ real", l: real, net: "'b net"):
    show(nlimit(real_line, f, l, net) == tendsto_real(f, l, net))
    for t in vb:
        e: nnorm(real_line, f(t) - l) == abs(f(t) - l) = rl_norm
    ef: Fn["'b", real](lambda t: nnorm(real_line, f(t) - l)) == Fn["'b", real](lambda t: abs(f(t) - l)) = L.extension(e)
    d: nlimit(real_line, f, l, net) == tendsto_real(lambda t: nnorm(real_line, f(t) - l), 0, net) = by(L.nlimit_def)
    a1: tendsto_real(lambda t: abs(f(t) - l), 0, net) == tendsto_real(lambda t: f(t) - l, 0, net) = L.reallim_null_abs
    a2: tendsto_real(lambda t: f(t) - l, 0, net) == tendsto_real(f, l, net) = reallim_shift
    return by(d, ef, a1, a2)


@theorem(theory="vectors")
def nlimit_vec_space(J: Set[a], f: "'b ⇒ 'a ⇒ real", l: Fn[a, real], net: "'b net"):
    fin = given(finite(J))
    show(nlimit(vec_space(J), f, l, net) == all(implies(i in J, tendsto_real(lambda t: f(t)(i), l(i), net)) for i in va))
    for t in vb:
        e: nnorm(vec_space(J), f(t) - l) == vec_norm(J, f(t) - l) = vec_space_norm
    ef: Fn["'b", real](lambda t: nnorm(vec_space(J), f(t) - l)) == Fn["'b", real](lambda t: vec_norm(J, f(t) - l)) = L.extension(e)
    d0: nlimit(vec_space(J), f, l, net) == tendsto_real(lambda t: nnorm(vec_space(J), f(t) - l), 0, net) = by(L.nlimit_def)
    d: nlimit(vec_space(J), f, l, net) == tendsto_real(lambda t: vec_norm(J, f(t) - l), 0, net) = by(d0, ef)
    if nlimit(vec_space(J), f, l, net):
        h: nlimit(vec_space(J), f, l, net)
        hn: tendsto_real(lambda t: vec_norm(J, f(t) - l), 0, net) = by(d, h)
        for i in va:
            if i in J:
                iJ: i in J
                for t in vb:
                    c0: abs((f(t) - l)(i)) <= vec_norm(J, f(t) - l) = vec_norm_coord(fin, iJ)
                    m: (f(t) - l)(i) == f(t)(i) - l(i) = vec_minus_at
                    c1: abs(f(t)(i) - l(i)) <= vec_norm(J, f(t) - l) = by(c0, m)
                ev: eventually(lambda t: abs(f(t)(i) - l(i)) <= vec_norm(J, f(t) - l), net) = L.always_eventually(c1)
                z: tendsto_real(lambda t: f(t)(i) - l(i), 0, net) = L.reallim_null_comparison(ev, hn)
                sh: tendsto_real(lambda t: f(t)(i) - l(i), 0, net) == tendsto_real(lambda t: f(t)(i), l(i), net) = reallim_shift
                r: tendsto_real(lambda t: f(t)(i), l(i), net) = by(sh, z)
        res: all(implies(i in J, tendsto_real(lambda t: f(t)(i), l(i), net)) for i in va) = auto(r)
    fwd: implies(nlimit(vec_space(J), f, l, net), all(implies(i in J, tendsto_real(lambda t: f(t)(i), l(i), net)) for i in va)) = auto(res)
    if all(implies(i in J, tendsto_real(lambda t: f(t)(i), l(i), net)) for i in va):
        hc: all(implies(i in J, tendsto_real(lambda t: f(t)(i), l(i), net)) for i in va)
        for i in va:
            if i in J:
                c2: tendsto_real(lambda t: f(t)(i), l(i), net) = hc
                sh2: tendsto_real(lambda t: f(t)(i) - l(i), 0, net) == tendsto_real(lambda t: f(t)(i), l(i), net) = reallim_shift
                z2: tendsto_real(lambda t: f(t)(i) - l(i), 0, net) = by(sh2, c2)
                ab: tendsto_real(lambda t: abs(f(t)(i) - l(i)), 0, net) == tendsto_real(lambda t: f(t)(i) - l(i), 0, net) = L.reallim_null_abs
                z3: tendsto_real(lambda t: abs(f(t)(i) - l(i)), 0, net) = by(ab, z2)
        each: all(implies(i in J, tendsto_real(lambda t: abs(f(t)(i) - l(i)), 0, net)) for i in va) = auto(z3)
        sm: tendsto_real(lambda t: sum(J, lambda i: abs(f(t)(i) - l(i))), 0, net) = L.reallim_null_sum(fin, each)
        for t in vb:
            b0: vec_norm(J, f(t) - l) <= sum(J, lambda i: abs((f(t) - l)(i))) = vec_norm_le_sum(fin)
            for i in va:
                if i in J:
                    m2: (f(t) - l)(i) == f(t)(i) - l(i) = vec_minus_at
                    m3: abs((f(t) - l)(i)) == abs(f(t)(i) - l(i)) = by(m2)
            se: sum(J, lambda i: abs((f(t) - l)(i))) == sum(J, lambda i: abs(f(t)(i) - l(i))) = L.sum_eq(m3)
            n0: 0 <= vec_norm(J, f(t) - l) = vec_norm_nonneg
            an: abs(vec_norm(J, f(t) - l)) == vec_norm(J, f(t) - l) = linarith(n0)
            b1: abs(vec_norm(J, f(t) - l)) <= sum(J, lambda i: abs(f(t)(i) - l(i))) = linarith(an, b0, se)
        ev2: eventually(lambda t: abs(vec_norm(J, f(t) - l)) <= sum(J, lambda i: abs(f(t)(i) - l(i))), net) = L.always_eventually(b1)
        zn: tendsto_real(lambda t: vec_norm(J, f(t) - l), 0, net) = L.reallim_null_comparison(ev2, sm)
        nl: nlimit(vec_space(J), f, l, net) = by(d, zn)
    bwd: implies(all(implies(i in J, tendsto_real(lambda t: f(t)(i), l(i), net)) for i in va), nlimit(vec_space(J), f, l, net)) = auto(nl)
    return by(blast, fwd, bwd)


# --- The real line and the one-variable derivative -------------------------------------------


@theorem(theory="vectors")
def bounded_linear_mult(c0: real):
    show(bounded_linear(real_line, real_line, lambda u: c0 * u))
    rl: is_semi_nspace(real_line) = is_semi_nspace_real_line
    sn: nset(real_line) == Set[real].univ = rl_nset
    for x in real:
        if x in nset(real_line):
            i1: c0 * x in Set[real].univ = L.member_univ
            i: c0 * x in nset(real_line) = by(sn, i1)
            n1: nnorm(real_line, x) == abs(x) = rl_norm
            n2: nnorm(real_line, c0 * x) == abs(c0 * x) = rl_norm
            n3: abs(c0 * x) == abs(c0) * abs(x) = L.real_abs_mul
            n4: abs(c0) * nnorm(real_line, x) == abs(c0) * abs(x) = by(n1)
            n: nnorm(real_line, c0 * x) <= abs(c0) * nnorm(real_line, x) = linarith(n2, n3, n4)
            for y in real:
                if y in nset(real_line):
                    p: c0 * (x + y) == c0 * x + c0 * y = ring
            for s in real:
                s1: scale(s, x) == s * x = L.real_scale_def
                s2: scale(s, c0 * x) == s * (c0 * x) = L.real_scale_def
                s3: c0 * (s * x) == s * (c0 * x) = ring
                q: c0 * scale(s, x) == scale(s, c0 * x) = by(s1, s2, s3)
    a1: all(implies(x in nset(real_line), c0 * x in nset(real_line)) for x in real) = auto(i)
    a2: all(implies(x in nset(real_line), implies(y in nset(real_line), c0 * (x + y) == c0 * x + c0 * y)) for x in real for y in real) = auto(p)
    a3: all(implies(x in nset(real_line), c0 * scale(s, x) == scale(s, c0 * x)) for s in real for x in real) = auto(q)
    z: 0 <= abs(c0) = L.real_abs_pos
    a5: all(implies(x in nset(real_line), nnorm(real_line, c0 * x) <= abs(c0) * nnorm(real_line, x)) for x in real) = auto(n)
    return bl_intro(a1, a2, a3, z, a5)


@theorem(theory="vectors")
def has_frechet_real(f: Fn[real, real], f1: real, x: real, s: "real set"):
    show(has_frechet(real_line, real_line, f, lambda u: f1 * u, x, s) == has_real_derivative(f, f1, within(atreal(x), s)))
    sn: nset(real_line) == Set[real].univ = rl_nset
    dl: has_real_derivative(f, f1, within(atreal(x), s)) == tendsto_real(lambda y: (f(y) - f(x)) / (y - x), f1, within(atreal(x), s)) = by(L.has_real_derivative_withinreal)
    rw: tendsto_real(lambda y: (f(y) - f(x)) / (y - x), f1, within(atreal(x), s)) == all(implies(0 < e, any(0 < d and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, abs((f(y) - f(x)) / (y - x) - f1) < e))) for y in real) for d in real)) for e in real) = by(L.reallim_withinreal)
    if has_frechet(real_line, real_line, f, lambda u: f1 * u, x, s):
        h: has_frechet(real_line, real_line, f, lambda u: f1 * u, x, s)
        for e in real:
            if 0 < e:
                e2: 0 < e / 2 = linarith
                dd = L.has_frechet_def(h)
                k = L.conjD2(dd)
                imp = k(e / 2)
                ex: any(0 < d1 and all(implies(y in nset(real_line), implies(y in s, implies(nnorm(real_line, y - x) < d1, nnorm(real_line, f(y) - f(x) - f1 * (y - x)) <= e / 2 * nnorm(real_line, y - x)))) for y in real) for d1 in real) = by(blast, imp, e2)
                d, hd = choose(ex)
                d0: 0 < d = auto
                near: all(implies(y in nset(real_line), implies(y in s, implies(nnorm(real_line, y - x) < d, nnorm(real_line, f(y) - f(x) - f1 * (y - x)) <= e / 2 * nnorm(real_line, y - x)))) for y in real) = auto
                for y in real:
                    if y in s:
                        if 0 < abs(y - x):
                            if abs(y - x) < d:
                                ys: y in s
                                p0: 0 < abs(y - x)
                                lt: abs(y - x) < d
                                yu: y in Set[real].univ = L.member_univ
                                yv: y in nset(real_line) = by(sn, yu)
                                n1: nnorm(real_line, y - x) == abs(y - x) = rl_norm
                                n2: nnorm(real_line, f(y) - f(x) - f1 * (y - x)) == abs(f(y) - f(x) - f1 * (y - x)) = rl_norm
                                lt2: nnorm(real_line, y - x) < d = by(n1, lt)
                                r0: nnorm(real_line, f(y) - f(x) - f1 * (y - x)) <= e / 2 * nnorm(real_line, y - x) = near
                                r: abs(f(y) - f(x) - f1 * (y - x)) <= e / 2 * abs(y - x) = by(r0, n1, n2)
                                ne: ~(y - x == 0) = linarith(p0)
                                a3: (f(y) - f(x)) / (y - x) * (y - x) == f(y) - f(x) = L.real_div_rmul(ne)
                                a4: ((f(y) - f(x)) / (y - x) - f1) * (y - x) == (f(y) - f(x)) / (y - x) * (y - x) - f1 * (y - x) = ring
                                a5: ((f(y) - f(x)) / (y - x) - f1) * (y - x) == f(y) - f(x) - f1 * (y - x) = linarith(a3, a4)
                                a6: abs(((f(y) - f(x)) / (y - x) - f1) * (y - x)) == abs((f(y) - f(x)) / (y - x) - f1) * abs(y - x) = L.real_abs_mul
                                a7: abs((f(y) - f(x)) / (y - x) - f1) * abs(y - x) == abs(f(y) - f(x) - f1 * (y - x)) = by(a5, a6)
                                cm: abs((f(y) - f(x)) / (y - x) - f1) * abs(y - x) == abs(y - x) * abs((f(y) - f(x)) / (y - x) - f1) = ring
                                cm2: e / 2 * abs(y - x) == abs(y - x) * (e / 2) = ring
                                le: abs(y - x) * abs((f(y) - f(x)) / (y - x) - f1) <= abs(y - x) * (e / 2) = linarith(r, a7, cm, cm2)
                                le2: abs((f(y) - f(x)) / (y - x) - f1) <= e / 2 = cancel_le(p0, le)
                                res: abs((f(y) - f(x)) / (y - x) - f1) < e = linarith(le2, e2)
                w1: all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, abs((f(y) - f(x)) / (y - x) - f1) < e))) for y in real) = auto(res)
                w = L.conjI(d0, w1)
                wx: any(0 < d1 and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d1, abs((f(y) - f(x)) / (y - x) - f1) < e))) for y in real) for d1 in real) = by(w, witness=d)
        all_: all(implies(0 < e, any(0 < d1 and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d1, abs((f(y) - f(x)) / (y - x) - f1) < e))) for y in real) for d1 in real)) for e in real) = auto(wx)
        lim: tendsto_real(lambda y: (f(y) - f(x)) / (y - x), f1, within(atreal(x), s)) = by(rw, all_)
        dv: has_real_derivative(f, f1, within(atreal(x), s)) = by(dl, lim)
    fwd: implies(has_frechet(real_line, real_line, f, lambda u: f1 * u, x, s), has_real_derivative(f, f1, within(atreal(x), s))) = auto(dv)
    if has_real_derivative(f, f1, within(atreal(x), s)):
        g: has_real_derivative(f, f1, within(atreal(x), s))
        lim2: tendsto_real(lambda y: (f(y) - f(x)) / (y - x), f1, within(atreal(x), s)) = by(dl, g)
        eps: all(implies(0 < e, any(0 < d1 and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d1, abs((f(y) - f(x)) / (y - x) - f1) < e))) for y in real) for d1 in real)) for e in real) = by(rw, lim2)
        for e in real:
            if 0 < e:
                ex2: any(0 < d1 and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d1, abs((f(y) - f(x)) / (y - x) - f1) < e))) for y in real) for d1 in real) = eps
                d, hd = choose(ex2)
                d0: 0 < d = auto
                near2: all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, abs((f(y) - f(x)) / (y - x) - f1) < e))) for y in real) = auto
                for y in real:
                    if y in nset(real_line):
                        if y in s:
                            if nnorm(real_line, y - x) < d:
                                ys: y in s
                                lt0: nnorm(real_line, y - x) < d
                                n1: nnorm(real_line, y - x) == abs(y - x) = rl_norm
                                n2: nnorm(real_line, f(y) - f(x) - f1 * (y - x)) == abs(f(y) - f(x) - f1 * (y - x)) = rl_norm
                                lt: abs(y - x) < d = by(n1, lt0)
                                if y - x == 0:
                                    yz: y - x == 0
                                    yx: y == x = linarith(yz)
                                    fy: f(y) == f(x) = by(yx)
                                    m0: f1 * (y - x) == f1 * 0 = by(yz)
                                    m1: f1 * 0 == 0 = ring
                                    z5: f(y) - f(x) - f1 * (y - x) == 0 = linarith(fy, m0, m1)
                                    z7: abs(real(0)) == 0 = L.real_abs_0
                                    z10: abs(f(y) - f(x) - f1 * (y - x)) == 0 = by(z5, z7)
                                    z6: e * abs(y - x) == e * abs(real(0)) = by(yz)
                                    z8: e * abs(real(0)) == e * 0 = by(z7)
                                    z9: e * 0 == 0 = ring
                                    r1: abs(f(y) - f(x) - f1 * (y - x)) <= e * abs(y - x) = linarith(z6, z8, z9, z10)
                                else:
                                    nz: ~(y - x == 0)
                                    p0: 0 < abs(y - x) = by(L.real_abs_nz, nz)
                                    a2: abs((f(y) - f(x)) / (y - x) - f1) < e = near2
                                    a3: (f(y) - f(x)) / (y - x) * (y - x) == f(y) - f(x) = L.real_div_rmul(nz)
                                    a4: ((f(y) - f(x)) / (y - x) - f1) * (y - x) == (f(y) - f(x)) / (y - x) * (y - x) - f1 * (y - x) = ring
                                    a5: ((f(y) - f(x)) / (y - x) - f1) * (y - x) == f(y) - f(x) - f1 * (y - x) = linarith(a3, a4)
                                    a6: abs(((f(y) - f(x)) / (y - x) - f1) * (y - x)) == abs((f(y) - f(x)) / (y - x) - f1) * abs(y - x) = L.real_abs_mul
                                    a7: abs(f(y) - f(x) - f1 * (y - x)) == abs((f(y) - f(x)) / (y - x) - f1) * abs(y - x) = by(a5, a6)
                                    p1: abs((f(y) - f(x)) / (y - x) - f1) <= e = linarith(a2)
                                    a0: 0 <= abs(y - x) = linarith(p0)
                                    a8: abs(y - x) * abs((f(y) - f(x)) / (y - x) - f1) <= abs(y - x) * e = L.real_le_lmul(a0, p1)
                                    a9: abs(y - x) * abs((f(y) - f(x)) / (y - x) - f1) == abs((f(y) - f(x)) / (y - x) - f1) * abs(y - x) = ring
                                    a10: abs(y - x) * e == e * abs(y - x) = ring
                                    r2: abs(f(y) - f(x) - f1 * (y - x)) <= e * abs(y - x) = linarith(a7, a8, a9, a10)
                                r: abs(f(y) - f(x) - f1 * (y - x)) <= e * abs(y - x) = auto(r1, r2)
                                res2: nnorm(real_line, f(y) - f(x) - f1 * (y - x)) <= e * nnorm(real_line, y - x) = by(r, n1, n2)
                w1: all(implies(y in nset(real_line), implies(y in s, implies(nnorm(real_line, y - x) < d, nnorm(real_line, f(y) - f(x) - f1 * (y - x)) <= e * nnorm(real_line, y - x)))) for y in real) = auto(res2)
                w = L.conjI(d0, w1)
                wy: any(0 < d1 and all(implies(y in nset(real_line), implies(y in s, implies(nnorm(real_line, y - x) < d1, nnorm(real_line, f(y) - f(x) - f1 * (y - x)) <= e * nnorm(real_line, y - x)))) for y in real) for d1 in real) = by(w, witness=d)
        all2: all(implies(0 < e, any(0 < d1 and all(implies(y in nset(real_line), implies(y in s, implies(nnorm(real_line, y - x) < d1, nnorm(real_line, f(y) - f(x) - f1 * (y - x)) <= e * nnorm(real_line, y - x)))) for y in real) for d1 in real)) for e in real) = auto(wy)
        bl: bounded_linear(real_line, real_line, lambda u: f1 * u) = bounded_linear_mult
        hf: has_frechet(real_line, real_line, f, lambda u: f1 * u, x, s) = df_intro(bl, all2)
    bwd: implies(has_real_derivative(f, f1, within(atreal(x), s)), has_frechet(real_line, real_line, f, lambda u: f1 * u, x, s)) = auto(hf)
    return by(blast, fwd, bwd)


# --- Coordinates and matrices ----------------------------------------------------------------


@theorem(theory="vectors")
def vec_cut_at(J: Set[a], x: Fn[a, real], i: a):
    show(vec_cut(J, x)(i) == (x(i) if i in J else 0))
    return by(L.vec_cut_def)


@theorem(theory="vectors")
def vec_cut_on(J: Set[a], x: Fn[a, real], i: a):
    iJ = given(i in J)
    show(vec_cut(J, x)(i) == x(i))
    d: vec_cut(J, x)(i) == (x(i) if i in J else 0) = vec_cut_at
    k: (x(i) if i in J else 0) == x(i) = L.if_P(iJ)
    return by(d, k)


@theorem(theory="vectors")
def vec_cut_off(J: Set[a], x: Fn[a, real], i: a):
    iJ = given(~(i in J))
    show(vec_cut(J, x)(i) == 0)
    d: vec_cut(J, x)(i) == (x(i) if i in J else 0) = vec_cut_at
    k: (x(i) if i in J else 0) == 0 = L.if_not_P(iJ)
    return by(d, k)


@theorem(theory="vectors")
def vec_cut_in(J: Set[a], x: Fn[a, real]):
    show(vec_cut(J, x) in vecs(J))
    for i in va:
        if ~(i in J):
            out_: ~(i in J)
            z: vec_cut(J, x)(i) == 0 = vec_cut_off(out_)
    k: all(implies(~(i in J), vec_cut(J, x)(i) == 0) for i in va) = auto(z)
    return by(L.vecs_mem, k)


@theorem(theory="vectors")
def vec_cut_id(J: Set[a], x: Fn[a, real]):
    hx = given(x in vecs(J))
    show(vec_cut(J, x) == x)
    zx: all(implies(~(i in J), x(i) == 0) for i in va) = by(L.vecs_mem, hx)
    for i in va:
        if i in J:
            iJ: i in J
            a1: vec_cut(J, x)(i) == x(i) = vec_cut_on(iJ)
        else:
            nJ: ~(i in J)
            b1: vec_cut(J, x)(i) == 0 = vec_cut_off(nJ)
            b2: x(i) == 0 = zx
            a2: vec_cut(J, x)(i) == x(i) = by(b1, b2)
        e: vec_cut(J, x)(i) == x(i) = auto(a1, a2)
    return by(L.extension, e)


@theorem(theory="vectors")
def vec_dot_cong_right(J: Set[a], x: Fn[a, real], y: Fn[a, real], z: Fn[a, real]):
    same = given(all(implies(i in J, y(i) == z(i)) for i in va))
    show(vec_dot(J, x, y) == vec_dot(J, x, z))
    for i in va:
        if i in J:
            q: y(i) == z(i) = same
            e: x(i) * y(i) == x(i) * z(i) = by(q)
    s: sum(J, lambda i: x(i) * y(i)) == sum(J, lambda i: x(i) * z(i)) = L.sum_eq(e)
    d1: vec_dot(J, x, y) == sum(J, lambda i: x(i) * y(i)) = L.vec_dot_def
    d2: vec_dot(J, x, z) == sum(J, lambda i: x(i) * z(i)) = L.vec_dot_def
    return by(d1, s, d2)


@theorem(theory="vectors")
def vec_norm_cut(J: Set[a], x: Fn[a, real]):
    show(vec_norm(J, vec_cut(J, x)) == vec_norm(J, x))
    for i in va:
        if i in J:
            iJ: i in J
            q: vec_cut(J, x)(i) == x(i) = vec_cut_on(iJ)
    k: all(implies(i in J, vec_cut(J, x)(i) == x(i)) for i in va) = auto(q)
    a1: vec_dot(J, vec_cut(J, x), vec_cut(J, x)) == vec_dot(J, vec_cut(J, x), x) = vec_dot_cong_right(k)
    a2: vec_dot(J, x, vec_cut(J, x)) == vec_dot(J, x, x) = vec_dot_cong_right(k)
    cm: vec_dot(J, vec_cut(J, x), x) == vec_dot(J, x, vec_cut(J, x)) = vec_dot_comm
    d: vec_dot(J, vec_cut(J, x), vec_cut(J, x)) == vec_dot(J, x, x) = by(a1, cm, a2)
    n1: vec_norm(J, vec_cut(J, x)) == sqrt(vec_dot(J, vec_cut(J, x), vec_cut(J, x))) = L.vec_norm_def
    n2: vec_norm(J, x) == sqrt(vec_dot(J, x, x)) = L.vec_norm_def
    return by(n1, d, n2)


@theorem(theory="vectors")
def vec_cut_add(J: Set[a], x: Fn[a, real], y: Fn[a, real]):
    show(vec_cut(J, x + y) == vec_cut(J, x) + vec_cut(J, y))
    for i in va:
        p: (vec_cut(J, x) + vec_cut(J, y))(i) == vec_cut(J, x)(i) + vec_cut(J, y)(i) = vec_plus_at
        if i in J:
            iJ: i in J
            a1: vec_cut(J, x + y)(i) == (x + y)(i) = vec_cut_on(iJ)
            a2: (x + y)(i) == x(i) + y(i) = vec_plus_at
            a3: vec_cut(J, x)(i) == x(i) = vec_cut_on(iJ)
            a4: vec_cut(J, y)(i) == y(i) = vec_cut_on(iJ)
            r1: vec_cut(J, x + y)(i) == (vec_cut(J, x) + vec_cut(J, y))(i) = by(a1, a2, a3, a4, p)
        else:
            nJ: ~(i in J)
            b1: vec_cut(J, x + y)(i) == 0 = vec_cut_off(nJ)
            b3: vec_cut(J, x)(i) == 0 = vec_cut_off(nJ)
            b4: vec_cut(J, y)(i) == 0 = vec_cut_off(nJ)
            r2: vec_cut(J, x + y)(i) == (vec_cut(J, x) + vec_cut(J, y))(i) = linarith(b1, b3, b4, p)
        e: vec_cut(J, x + y)(i) == (vec_cut(J, x) + vec_cut(J, y))(i) = auto(r1, r2)
    return by(L.extension, e)


@theorem(theory="vectors")
def vec_cut_scale(J: Set[a], s: real, x: Fn[a, real]):
    show(vec_cut(J, scale(s, x)) == scale(s, vec_cut(J, x)))
    for i in va:
        p: scale(s, vec_cut(J, x))(i) == s * vec_cut(J, x)(i) = vec_scale_at
        if i in J:
            iJ: i in J
            a1: vec_cut(J, scale(s, x))(i) == scale(s, x)(i) = vec_cut_on(iJ)
            a2: scale(s, x)(i) == s * x(i) = vec_scale_at
            a3: vec_cut(J, x)(i) == x(i) = vec_cut_on(iJ)
            r1: vec_cut(J, scale(s, x))(i) == scale(s, vec_cut(J, x))(i) = by(a1, a2, a3, p)
        else:
            nJ: ~(i in J)
            b1: vec_cut(J, scale(s, x))(i) == 0 = vec_cut_off(nJ)
            b3: vec_cut(J, x)(i) == 0 = vec_cut_off(nJ)
            m: s * vec_cut(J, x)(i) == s * 0 = by(b3)
            z: s * 0 == 0 = ring
            r2: vec_cut(J, scale(s, x))(i) == scale(s, vec_cut(J, x))(i) = linarith(b1, p, m, z)
        e: vec_cut(J, scale(s, x))(i) == scale(s, vec_cut(J, x))(i) = auto(r1, r2)
    return by(L.extension, e)


@theorem(theory="vectors")
def bounded_linear_cut(J: Set[a]):
    fin = given(finite(J))
    show(bounded_linear(coord_space(J), vec_space(J), vec_cut(J)))
    sn: nset(coord_space(J)) == Set[Fn[a, real]].univ = coord_space_nset
    vn: nset(vec_space(J)) == vecs(J) = vec_space_nset
    for x in vecsA:
        if x in nset(coord_space(J)):
            i1: vec_cut(J, x) in vecs(J) = vec_cut_in
            i: vec_cut(J, x) in nset(vec_space(J)) = by(vn, i1)
            n1: nnorm(vec_space(J), vec_cut(J, x)) == vec_norm(J, vec_cut(J, x)) = vec_space_norm
            n2: vec_norm(J, vec_cut(J, x)) == vec_norm(J, x) = vec_norm_cut
            n3: nnorm(coord_space(J), x) == vec_norm(J, x) = coord_space_norm
            n: nnorm(vec_space(J), vec_cut(J, x)) <= 1 * nnorm(coord_space(J), x) = linarith(n1, n2, n3)
            for y in vecsA:
                if y in nset(coord_space(J)):
                    p: vec_cut(J, x + y) == vec_cut(J, x) + vec_cut(J, y) = vec_cut_add
            for s in real:
                q: vec_cut(J, scale(s, x)) == scale(s, vec_cut(J, x)) = vec_cut_scale
    a1: all(implies(x in nset(coord_space(J)), vec_cut(J, x) in nset(vec_space(J))) for x in vecsA) = auto(i)
    a2: all(implies(x in nset(coord_space(J)), implies(y in nset(coord_space(J)), vec_cut(J, x + y) == vec_cut(J, x) + vec_cut(J, y))) for x in vecsA for y in vecsA) = auto(p)
    a3: all(implies(x in nset(coord_space(J)), vec_cut(J, scale(s, x)) == scale(s, vec_cut(J, x))) for s in real for x in vecsA) = auto(q)
    z: 0 <= real(1) = linarith
    a5: all(implies(x in nset(coord_space(J)), nnorm(vec_space(J), vec_cut(J, x)) <= 1 * nnorm(coord_space(J), x)) for x in vecsA) = auto(n)
    return bl_intro(a1, a2, a3, z, a5)


@theorem(theory="vectors")
def has_frechet_cut(J: Set[a], W: "('b set, 'b ⇒ real) prod", f: "('a ⇒ real) ⇒ 'b", h: "('a ⇒ real) ⇒ 'b", x: Fn[a, real]):
    """A derivative on ``vecs J`` gives one on all functions, with the entries outside ``J`` ignored."""
    fin, sw, fW, df = given(
        finite(J), is_semi_nspace(W), all(implies(y in vecs(J), f(y) in nset(W)) for y in vecsA),
        has_frechet(vec_space(J), W, f, h, vec_cut(J, x), Set[Fn[a, real]].univ))
    show(has_frechet(coord_space(J), W, lambda y: f(vec_cut(J, y)), lambda u: h(vec_cut(J, u)), x, Set[Fn[a, real]].univ))
    sc: is_semi_nspace(coord_space(J)) = is_semi_nspace_coord_space(fin)
    sv: is_semi_nspace(vec_space(J)) = is_semi_nspace_vec_space(fin)
    sn: nset(coord_space(J)) == Set[Fn[a, real]].univ = coord_space_nset
    vn: nset(vec_space(J)) == vecs(J) = vec_space_nset
    xu: x in Set[Fn[a, real]].univ = L.member_univ
    xc: x in nset(coord_space(J)) = by(sn, xu)
    bl: bounded_linear(coord_space(J), vec_space(J), vec_cut(J)) = bounded_linear_cut(fin)
    dc: has_frechet(coord_space(J), vec_space(J), vec_cut(J), vec_cut(J), x, Set[Fn[a, real]].univ) = has_frechet_linear(sc, sv, xc, bl)
    for y in vecsA:
        if y in nset(coord_space(J)):
            if y in Set[Fn[a, real]].univ:
                i1: vec_cut(J, y) in vecs(J) = vec_cut_in
                m1: vec_cut(J, y) in nset(vec_space(J)) = by(vn, i1)
                m2: vec_cut(J, y) in Set[Fn[a, real]].univ = L.member_univ
        if y in nset(vec_space(J)):
            ys: y in nset(vec_space(J))
            yv: y in vecs(J) = by(vn, ys)
            g1: f(y) in nset(W) = fW
    a1: all(implies(y in nset(coord_space(J)), implies(y in Set[Fn[a, real]].univ, vec_cut(J, y) in nset(vec_space(J)))) for y in vecsA) = auto(m1)
    a2: all(implies(y in nset(coord_space(J)), implies(y in Set[Fn[a, real]].univ, vec_cut(J, y) in Set[Fn[a, real]].univ)) for y in vecsA) = auto(m2)
    a3: all(implies(z in nset(vec_space(J)), f(z) in nset(W)) for z in vecsA) = auto(g1)
    cx0: vec_cut(J, x) in vecs(J) = vec_cut_in
    cx: vec_cut(J, x) in nset(vec_space(J)) = by(vn, cx0)
    return has_frechet_chain(sc, sv, sw, a1, a2, a3, xc, cx, dc, df)


@theorem(theory="vectors")
def matrix_map_at(J: Set[a], K: Set[b], A: "'b ⇒ 'a ⇒ real", x: Fn[a, real], k: b):
    show(matrix_map(J, K, A, x)(k) == vec_cut(K, lambda k: vec_dot(J, A(k), x))(k))
    return by(L.matrix_map_def)


@theorem(theory="vectors")
def matrix_map_in(J: Set[a], K: Set[b], A: "'b ⇒ 'a ⇒ real", x: Fn[a, real]):
    show(matrix_map(J, K, A, x) in vecs(K))
    e: matrix_map(J, K, A, x) == vec_cut(K, lambda k: vec_dot(J, A(k), x)) = L.matrix_map_def
    c0: vec_cut(K, lambda k: vec_dot(J, A(k), x)) in vecs(K) = vec_cut_in
    return by(e, c0)


@theorem(theory="vectors")
def matrix_map_on(J: Set[a], K: Set[b], A: "'b ⇒ 'a ⇒ real", x: Fn[a, real], k: b):
    kK = given(k in K)
    show(matrix_map(J, K, A, x)(k) == vec_dot(J, A(k), x))
    d: matrix_map(J, K, A, x)(k) == vec_cut(K, lambda k: vec_dot(J, A(k), x))(k) = matrix_map_at
    c0: vec_cut(K, lambda k: vec_dot(J, A(k), x))(k) == vec_dot(J, A(k), x) = vec_cut_on(kK)
    return by(d, c0)


@theorem(theory="vectors")
def matrix_map_off(J: Set[a], K: Set[b], A: "'b ⇒ 'a ⇒ real", x: Fn[a, real], k: b):
    kK = given(~(k in K))
    show(matrix_map(J, K, A, x)(k) == 0)
    d: matrix_map(J, K, A, x)(k) == vec_cut(K, lambda k: vec_dot(J, A(k), x))(k) = matrix_map_at
    c0: vec_cut(K, lambda k: vec_dot(J, A(k), x))(k) == 0 = vec_cut_off(kK)
    return by(d, c0)


@theorem(theory="vectors")
def matrix_map_add(J: Set[a], K: Set[b], A: "'b ⇒ 'a ⇒ real", x: Fn[a, real], y: Fn[a, real]):
    fin = given(finite(J))
    show(matrix_map(J, K, A, x + y) == matrix_map(J, K, A, x) + matrix_map(J, K, A, y))
    for k in vb:
        p: (matrix_map(J, K, A, x) + matrix_map(J, K, A, y))(k) == matrix_map(J, K, A, x)(k) + matrix_map(J, K, A, y)(k) = vec_plus_at
        if k in K:
            kK: k in K
            a1: matrix_map(J, K, A, x + y)(k) == vec_dot(J, A(k), x + y) = matrix_map_on(kK)
            a2: vec_dot(J, A(k), x + y) == vec_dot(J, A(k), x) + vec_dot(J, A(k), y) = vec_dot_add_right(fin)
            a3: matrix_map(J, K, A, x)(k) == vec_dot(J, A(k), x) = matrix_map_on(kK)
            a4: matrix_map(J, K, A, y)(k) == vec_dot(J, A(k), y) = matrix_map_on(kK)
            r1: matrix_map(J, K, A, x + y)(k) == (matrix_map(J, K, A, x) + matrix_map(J, K, A, y))(k) = by(a1, a2, a3, a4, p)
        else:
            nK: ~(k in K)
            b1: matrix_map(J, K, A, x + y)(k) == 0 = matrix_map_off(nK)
            b3: matrix_map(J, K, A, x)(k) == 0 = matrix_map_off(nK)
            b4: matrix_map(J, K, A, y)(k) == 0 = matrix_map_off(nK)
            r2: matrix_map(J, K, A, x + y)(k) == (matrix_map(J, K, A, x) + matrix_map(J, K, A, y))(k) = linarith(b1, b3, b4, p)
        e: matrix_map(J, K, A, x + y)(k) == (matrix_map(J, K, A, x) + matrix_map(J, K, A, y))(k) = auto(r1, r2)
    return by(L.extension, e)


@theorem(theory="vectors")
def matrix_map_scale(J: Set[a], K: Set[b], A: "'b ⇒ 'a ⇒ real", s: real, x: Fn[a, real]):
    show(matrix_map(J, K, A, scale(s, x)) == scale(s, matrix_map(J, K, A, x)))
    for k in vb:
        p: scale(s, matrix_map(J, K, A, x))(k) == s * matrix_map(J, K, A, x)(k) = vec_scale_at
        if k in K:
            kK: k in K
            a1: matrix_map(J, K, A, scale(s, x))(k) == vec_dot(J, A(k), scale(s, x)) = matrix_map_on(kK)
            a2: vec_dot(J, A(k), scale(s, x)) == s * vec_dot(J, A(k), x) = vec_dot_scale_right
            a3: matrix_map(J, K, A, x)(k) == vec_dot(J, A(k), x) = matrix_map_on(kK)
            r1: matrix_map(J, K, A, scale(s, x))(k) == scale(s, matrix_map(J, K, A, x))(k) = by(a1, a2, a3, p)
        else:
            nK: ~(k in K)
            b1: matrix_map(J, K, A, scale(s, x))(k) == 0 = matrix_map_off(nK)
            b3: matrix_map(J, K, A, x)(k) == 0 = matrix_map_off(nK)
            m: s * matrix_map(J, K, A, x)(k) == s * 0 = by(b3)
            z: s * 0 == 0 = ring
            r2: matrix_map(J, K, A, scale(s, x))(k) == scale(s, matrix_map(J, K, A, x))(k) = linarith(b1, p, m, z)
        e: matrix_map(J, K, A, scale(s, x))(k) == scale(s, matrix_map(J, K, A, x))(k) = auto(r1, r2)
    return by(L.extension, e)


@theorem(theory="vectors")
def bounded_linear_matrix(J: Set[a], K: Set[b], A: "'b ⇒ 'a ⇒ real"):
    finJ, finK = given(finite(J), finite(K))
    show(bounded_linear(vec_space(J), vec_space(K), matrix_map(J, K, A)))
    vJ: nset(vec_space(J)) == vecs(J) = vec_space_nset
    vK: nset(vec_space(K)) == vecs(K) = vec_space_nset
    B = sum(K, lambda k: vec_norm(J, A(k)))
    for k in vb:
        if k in K:
            nn: 0 <= vec_norm(J, A(k)) = vec_norm_nonneg
    B0: 0 <= sum(K, lambda k: vec_norm(J, A(k))) = L.sum_pos_le(nn)
    for x in vecsA:
        if x in nset(vec_space(J)):
            i1: matrix_map(J, K, A, x) in vecs(K) = matrix_map_in
            i: matrix_map(J, K, A, x) in nset(vec_space(K)) = by(vK, i1)
            N = vec_norm(J, x)
            N0: 0 <= vec_norm(J, x) = vec_norm_nonneg
            b0: vec_norm(K, matrix_map(J, K, A, x)) <= sum(K, lambda k: abs(matrix_map(J, K, A, x)(k))) = vec_norm_le_sum(finK)
            for k in vb:
                if k in K:
                    kK: k in K
                    m1: matrix_map(J, K, A, x)(k) == vec_dot(J, A(k), x) = matrix_map_on(kK)
                    cs: abs(vec_dot(J, A(k), x)) <= vec_norm(J, A(k)) * vec_norm(J, x) = vec_cauchy_schwarz(finJ)
                    cm: vec_norm(J, A(k)) * vec_norm(J, x) == vec_norm(J, x) * vec_norm(J, A(k)) = ring
                    c0: abs(matrix_map(J, K, A, x)(k)) == abs(vec_dot(J, A(k), x)) = by(m1)
                    c1: abs(matrix_map(J, K, A, x)(k)) <= vec_norm(J, x) * vec_norm(J, A(k)) = linarith(c0, cs, cm)
            s1: sum(K, lambda k: abs(matrix_map(J, K, A, x)(k))) <= sum(K, lambda k: vec_norm(J, x) * vec_norm(J, A(k))) = L.sum_le(finK, c1)
            s2: sum(K, lambda k: vec_norm(J, x) * vec_norm(J, A(k))) == vec_norm(J, x) * sum(K, lambda k: vec_norm(J, A(k))) = L.sum_lmul
            cm2: vec_norm(J, x) * sum(K, lambda k: vec_norm(J, A(k))) == sum(K, lambda k: vec_norm(J, A(k))) * vec_norm(J, x) = ring
            n1: nnorm(vec_space(K), matrix_map(J, K, A, x)) == vec_norm(K, matrix_map(J, K, A, x)) = vec_space_norm
            n2: nnorm(vec_space(J), x) == vec_norm(J, x) = vec_space_norm
            n3: sum(K, lambda k: vec_norm(J, A(k))) * nnorm(vec_space(J), x) == sum(K, lambda k: vec_norm(J, A(k))) * vec_norm(J, x) = by(n2)
            n: nnorm(vec_space(K), matrix_map(J, K, A, x)) <= sum(K, lambda k: vec_norm(J, A(k))) * nnorm(vec_space(J), x) = linarith(n1, b0, s1, s2, cm2, n3)
            for y in vecsA:
                if y in nset(vec_space(J)):
                    p: matrix_map(J, K, A, x + y) == matrix_map(J, K, A, x) + matrix_map(J, K, A, y) = matrix_map_add(finJ)
            for s in real:
                q: matrix_map(J, K, A, scale(s, x)) == scale(s, matrix_map(J, K, A, x)) = matrix_map_scale
    a1: all(implies(x in nset(vec_space(J)), matrix_map(J, K, A, x) in nset(vec_space(K))) for x in vecsA) = auto(i)
    a2: all(implies(x in nset(vec_space(J)), implies(y in nset(vec_space(J)), matrix_map(J, K, A, x + y) == matrix_map(J, K, A, x) + matrix_map(J, K, A, y))) for x in vecsA for y in vecsA) = auto(p)
    a3: all(implies(x in nset(vec_space(J)), matrix_map(J, K, A, scale(s, x)) == scale(s, matrix_map(J, K, A, x))) for s in real for x in vecsA) = auto(q)
    a5: all(implies(x in nset(vec_space(J)), nnorm(vec_space(K), matrix_map(J, K, A, x)) <= sum(K, lambda k: vec_norm(J, A(k))) * nnorm(vec_space(J), x)) for x in vecsA) = auto(n)
    return bl_intro(a1, a2, a3, B0, a5)


@theorem(theory="vectors")
def bounded_linear_dot(J: Set[a], c0: Fn[a, real]):
    fin = given(finite(J))
    show(bounded_linear(vec_space(J), real_line, vec_dot(J, c0)))
    sn: nset(real_line) == Set[real].univ = rl_nset
    for x in vecsA:
        if x in nset(vec_space(J)):
            i1: vec_dot(J, c0, x) in Set[real].univ = L.member_univ
            i: vec_dot(J, c0, x) in nset(real_line) = by(sn, i1)
            n1: nnorm(real_line, vec_dot(J, c0, x)) == abs(vec_dot(J, c0, x)) = rl_norm
            cs: abs(vec_dot(J, c0, x)) <= vec_norm(J, c0) * vec_norm(J, x) = vec_cauchy_schwarz(fin)
            n2: nnorm(vec_space(J), x) == vec_norm(J, x) = vec_space_norm
            n3: vec_norm(J, c0) * nnorm(vec_space(J), x) == vec_norm(J, c0) * vec_norm(J, x) = by(n2)
            n: nnorm(real_line, vec_dot(J, c0, x)) <= vec_norm(J, c0) * nnorm(vec_space(J), x) = linarith(n1, cs, n3)
            for y in vecsA:
                if y in nset(vec_space(J)):
                    p: vec_dot(J, c0, x + y) == vec_dot(J, c0, x) + vec_dot(J, c0, y) = vec_dot_add_right(fin)
            for s in real:
                q1: vec_dot(J, c0, scale(s, x)) == s * vec_dot(J, c0, x) = vec_dot_scale_right
                q2: scale(s, vec_dot(J, c0, x)) == s * vec_dot(J, c0, x) = L.real_scale_def
                q: vec_dot(J, c0, scale(s, x)) == scale(s, vec_dot(J, c0, x)) = by(q1, q2)
    a1: all(implies(x in nset(vec_space(J)), vec_dot(J, c0, x) in nset(real_line)) for x in vecsA) = auto(i)
    a2: all(implies(x in nset(vec_space(J)), implies(y in nset(vec_space(J)), vec_dot(J, c0, x + y) == vec_dot(J, c0, x) + vec_dot(J, c0, y))) for x in vecsA for y in vecsA) = auto(p)
    a3: all(implies(x in nset(vec_space(J)), vec_dot(J, c0, scale(s, x)) == scale(s, vec_dot(J, c0, x))) for s in real for x in vecsA) = auto(q)
    z: 0 <= vec_norm(J, c0) = vec_norm_nonneg
    a5: all(implies(x in nset(vec_space(J)), nnorm(real_line, vec_dot(J, c0, x)) <= vec_norm(J, c0) * nnorm(vec_space(J), x)) for x in vecsA) = auto(n)
    return bl_intro(a1, a2, a3, z, a5)


# --- Worked examples -------------------------------------------------------------------------


@theorem(theory="vectors")
def gradient_square(J: Set[a], c0: Fn[a, real], D: "('a ⇒ real) set"):
    """The gradient of the square of the length, ``x ↦ x · x``, at ``c0`` is ``2 c0``.

    The pattern to copy: give the linear map, then for each ``e`` a distance ``d`` within which the
    remainder is at most ``e`` times the distance.  Here the remainder is ``|y - c0|²``, so
    ``d = e``.
    """
    fin, av = given(finite(J), c0 in vecs(J))
    show(has_gradient(J, lambda x: vec_dot(J, x, x), scale(2, c0), c0, D))
    sv: is_semi_nspace(vec_space(J)) = is_semi_nspace_vec_space(fin)
    bl: bounded_linear(vec_space(J), real_line, vec_dot(J, scale(2, c0))) = bounded_linear_dot(fin)
    vn: nset(vec_space(J)) == vecs(J) = vec_space_nset
    for e in real:
        if 0 < e:
            e0: 0 < e
            for y in vecsA:
                if y in nset(vec_space(J)):
                    if y in D:
                        if nnorm(vec_space(J), y - c0) < e:
                            lt: nnorm(vec_space(J), y - c0) < e
                            v = y - c0
                            n1: nnorm(vec_space(J), y - c0) == vec_norm(J, y - c0) = vec_space_norm
                            for i in va:
                                p1: (scale(1, c0) + scale(1, y - c0))(i) == scale(1, c0)(i) + scale(1, y - c0)(i) = vec_plus_at
                                p2: scale(1, c0)(i) == 1 * c0(i) = vec_scale_at
                                p3: scale(1, y - c0)(i) == 1 * (y - c0)(i) = vec_scale_at
                                p4: (y - c0)(i) == y(i) - c0(i) = vec_minus_at
                                pe: y(i) == (scale(1, c0) + scale(1, y - c0))(i) = linarith(p1, p2, p3, p4)
                            ye: y == scale(1, c0) + scale(1, y - c0) = L.extension(pe)
                            sq: vec_dot(J, scale(1, c0) + scale(1, y - c0), scale(1, c0) + scale(1, y - c0)) == 1 * 1 * vec_dot(J, c0, c0) + 2 * (1 * 1) * vec_dot(J, c0, y - c0) + 1 * 1 * vec_dot(J, y - c0, y - c0) = vec_dot_square(fin)
                            yy: vec_dot(J, y, y) == 1 * 1 * vec_dot(J, c0, c0) + 2 * (1 * 1) * vec_dot(J, c0, y - c0) + 1 * 1 * vec_dot(J, y - c0, y - c0) = by(ye, sq)
                            d2: vec_dot(J, scale(2, c0), y - c0) == 2 * vec_dot(J, c0, y - c0) = vec_dot_scale_left
                            nsq: vec_norm(J, y - c0) * vec_norm(J, y - c0) == vec_dot(J, y - c0, y - c0) = vec_norm_sq
                            rem: vec_dot(J, y, y) - vec_dot(J, c0, c0) - vec_dot(J, scale(2, c0), y - c0) == vec_norm(J, y - c0) * vec_norm(J, y - c0) = linarith(yy, d2, nsq)
                            n0: 0 <= vec_norm(J, y - c0) = vec_norm_nonneg
                            le0: vec_norm(J, y - c0) <= e = linarith(n1, lt)
                            le: vec_norm(J, y - c0) * vec_norm(J, y - c0) <= vec_norm(J, y - c0) * e = L.real_le_lmul(n0, le0)
                            cm: vec_norm(J, y - c0) * e == e * vec_norm(J, y - c0) = ring
                            sq0: 0 <= vec_norm(J, y - c0) * vec_norm(J, y - c0) = L.real_le_square
                            ab: abs(vec_norm(J, y - c0) * vec_norm(J, y - c0)) == vec_norm(J, y - c0) * vec_norm(J, y - c0) = linarith(sq0)
                            r0: abs(vec_dot(J, y, y) - vec_dot(J, c0, c0) - vec_dot(J, scale(2, c0), y - c0)) == abs(vec_norm(J, y - c0) * vec_norm(J, y - c0)) = by(rem)
                            r1: abs(vec_dot(J, y, y) - vec_dot(J, c0, c0) - vec_dot(J, scale(2, c0), y - c0)) <= e * vec_norm(J, y - c0) = linarith(r0, ab, le, cm)
                            m1: nnorm(real_line, vec_dot(J, y, y) - vec_dot(J, c0, c0) - vec_dot(J, scale(2, c0), y - c0)) == abs(vec_dot(J, y, y) - vec_dot(J, c0, c0) - vec_dot(J, scale(2, c0), y - c0)) = rl_norm
                            m2: e * nnorm(vec_space(J), y - c0) == e * vec_norm(J, y - c0) = by(n1)
                            fin_: nnorm(real_line, vec_dot(J, y, y) - vec_dot(J, c0, c0) - vec_dot(J, scale(2, c0), y - c0)) <= e * nnorm(vec_space(J), y - c0) = linarith(m1, r1, m2)
            w1: all(implies(y in nset(vec_space(J)), implies(y in D, implies(nnorm(vec_space(J), y - c0) < e, nnorm(real_line, vec_dot(J, y, y) - vec_dot(J, c0, c0) - vec_dot(J, scale(2, c0), y - c0)) <= e * nnorm(vec_space(J), y - c0)))) for y in vecsA) = auto(fin_)
            w = L.conjI(e0, w1)
            ex: any(0 < d and all(implies(y in nset(vec_space(J)), implies(y in D, implies(nnorm(vec_space(J), y - c0) < d, nnorm(real_line, vec_dot(J, y, y) - vec_dot(J, c0, c0) - vec_dot(J, scale(2, c0), y - c0)) <= e * nnorm(vec_space(J), y - c0)))) for y in vecsA) for d in real) = by(w, witness=e)
    all_: all(implies(0 < e, any(0 < d and all(implies(y in nset(vec_space(J)), implies(y in D, implies(nnorm(vec_space(J), y - c0) < d, nnorm(real_line, vec_dot(J, y, y) - vec_dot(J, c0, c0) - vec_dot(J, scale(2, c0), y - c0)) <= e * nnorm(vec_space(J), y - c0)))) for y in vecsA) for d in real)) for e in real) = auto(ex)
    hf: has_frechet(vec_space(J), real_line, lambda x: vec_dot(J, x, x), vec_dot(J, scale(2, c0)), c0, D) = df_intro(bl, all_)
    return by(L.has_gradient_def, hf)


@theorem(theory="vectors")
def gradient_least_squares(J: Set[a], K: Set[b], A: "'b ⇒ 'a ⇒ real", c0: Fn[a, real]):
    """The derivative of the squared length of ``A x`` at ``c0``, by the chain rule.

    ``x ↦ A x`` is linear, so it is its own derivative; ``z ↦ z · z`` has the derivative
    ``2 z`` (``gradient_square``); ``has_frechet_chain`` composes the two.
    """
    finJ, finK, av = given(finite(J), finite(K), c0 in vecs(J))
    show(has_frechet(vec_space(J), real_line, lambda x: vec_dot(K, matrix_map(J, K, A, x), matrix_map(J, K, A, x)),
                     lambda u: 2 * vec_dot(K, matrix_map(J, K, A, c0), matrix_map(J, K, A, u)), c0, Set[Fn[a, real]].univ))
    M = matrix_map(J, K, A, c0)
    sv: is_semi_nspace(vec_space(J)) = is_semi_nspace_vec_space(finJ)
    sw: is_semi_nspace(vec_space(K)) = is_semi_nspace_vec_space(finK)
    su: is_semi_nspace(real_line) = is_semi_nspace_real_line
    vJ: nset(vec_space(J)) == vecs(J) = vec_space_nset
    vK: nset(vec_space(K)) == vecs(K) = vec_space_nset
    sn: nset(real_line) == Set[real].univ = rl_nset
    bl: bounded_linear(vec_space(J), vec_space(K), matrix_map(J, K, A)) = bounded_linear_matrix(finJ, finK)
    cx: c0 in nset(vec_space(J)) = by(vJ, av)
    mm: matrix_map(J, K, A, c0) in vecs(K) = matrix_map_in
    mx: matrix_map(J, K, A, c0) in nset(vec_space(K)) = by(vK, mm)
    df: has_frechet(vec_space(J), vec_space(K), matrix_map(J, K, A), matrix_map(J, K, A), c0, Set[Fn[a, real]].univ) = has_frechet_linear(sv, sw, cx, bl)
    gg: has_gradient(K, lambda z: vec_dot(K, z, z), scale(2, matrix_map(J, K, A, c0)), matrix_map(J, K, A, c0), Set[Fn[b, real]].univ) = gradient_square(finK, mm)
    dg: has_frechet(vec_space(K), real_line, lambda z: vec_dot(K, z, z), vec_dot(K, scale(2, matrix_map(J, K, A, c0))), matrix_map(J, K, A, c0), Set[Fn[b, real]].univ) = by(L.has_gradient_def, gg)
    for y in vecsA:
        if y in nset(vec_space(J)):
            if y in Set[Fn[a, real]].univ:
                i1: matrix_map(J, K, A, y) in vecs(K) = matrix_map_in
                m1: matrix_map(J, K, A, y) in nset(vec_space(K)) = by(vK, i1)
                m2: matrix_map(J, K, A, y) in Set[Fn[b, real]].univ = L.member_univ
    for z in vecsB:
        if z in nset(vec_space(K)):
            u1: vec_dot(K, z, z) in Set[real].univ = L.member_univ
            g1: vec_dot(K, z, z) in nset(real_line) = by(sn, u1)
    a1: all(implies(y in nset(vec_space(J)), implies(y in Set[Fn[a, real]].univ, matrix_map(J, K, A, y) in nset(vec_space(K)))) for y in vecsA) = auto(m1)
    a2: all(implies(y in nset(vec_space(J)), implies(y in Set[Fn[a, real]].univ, matrix_map(J, K, A, y) in Set[Fn[b, real]].univ)) for y in vecsA) = auto(m2)
    a3: all(implies(z in nset(vec_space(K)), vec_dot(K, z, z) in nset(real_line)) for z in vecsB) = auto(g1)
    ch: has_frechet(vec_space(J), real_line, lambda y: vec_dot(K, matrix_map(J, K, A, y), matrix_map(J, K, A, y)),
                    lambda u: vec_dot(K, scale(2, matrix_map(J, K, A, c0)), matrix_map(J, K, A, u)), c0, Set[Fn[a, real]].univ) = L.has_frechet_chain(sv, sw, su, a1, a2, a3, cx, mx, df, dg, g=Fn[Fn[b, real], real](lambda z: vec_dot(K, z, z)),
                                                                                             k=vec_dot(K, scale(2, matrix_map(J, K, A, c0))), f=matrix_map(J, K, A), h=matrix_map(J, K, A))
    for u in vecsA:
        e: vec_dot(K, scale(2, matrix_map(J, K, A, c0)), matrix_map(J, K, A, u)) == 2 * vec_dot(K, matrix_map(J, K, A, c0), matrix_map(J, K, A, u)) = vec_dot_scale_left
    fe: Fn[Fn[a, real], real](lambda u: vec_dot(K, scale(2, matrix_map(J, K, A, c0)), matrix_map(J, K, A, u))) == Fn[Fn[a, real], real](lambda u: 2 * vec_dot(K, matrix_map(J, K, A, c0), matrix_map(J, K, A, u))) = L.extension(e)
    return by(fe, ch)


@theorem(theory="vectors")
def gradient_least_squares_rn(n: nat, m: nat, A: "nat ⇒ nat ⇒ real", c0: Fn[nat, real]):
    """``gradient_least_squares`` for ``x ∈ R^n`` and an ``m × n`` matrix: ``R^n`` is ``J = {i. i < n}``."""
    av = given(c0 in vecs({i for i in nat if i < n}))
    show(has_frechet(vec_space({i for i in nat if i < n}), real_line,
                     lambda x: vec_dot({k for k in nat if k < m}, matrix_map({i for i in nat if i < n}, {k for k in nat if k < m}, A, x),
                                       matrix_map({i for i in nat if i < n}, {k for k in nat if k < m}, A, x)),
                     lambda u: 2 * vec_dot({k for k in nat if k < m}, matrix_map({i for i in nat if i < n}, {k for k in nat if k < m}, A, c0),
                                           matrix_map({i for i in nat if i < n}, {k for k in nat if k < m}, A, u)),
                     c0, Set[Fn[nat, real]].univ))
    finJ: finite({i for i in nat if i < n}) = L.finite_natseg_lt
    finK: finite({k for k in nat if k < m}) = L.finite_natseg_lt
    return gradient_least_squares(finJ, finK, av)


# --- Partial derivatives ---------------------------------------------------------------------


@theorem(theory="vectors")
def gradient_along(J: Set[a], f: "('a ⇒ real) ⇒ real", g: Fn[a, real], x: Fn[a, real], i: a,
                   e0: Fn[a, real], path: "real ⇒ 'a ⇒ real"):
    """The derivative of ``f`` along the line ``path``, which moves coordinate ``i`` only."""
    fin, xv, iJ, gr, pdef, edef = given(
        finite(J), x in vecs(J), i in J, has_gradient(J, f, g, x, Set[Fn[a, real]].univ),
        all(path(t)(j) == (t if j == i else x(j)) for t in real for j in va),
        all(e0(j) == (real(1) if j == i else real(0)) for j in va))
    show(has_real_derivative(lambda t: f(path(t)), g(i), atreal(x(i))))
    for j in va:
        if ~(j in J):
            nJ: ~(j in J)
            if j == i:
                ji: j == i
                jJ: j in J = by(ji, iJ)
                no: False = by(blast, nJ, jJ)
            ne: ~(j == i) = auto(no)
            v: (real(1) if j == i else real(0)) == real(0) = L.if_not_P(ne)
            w: e0(j) == (real(1) if j == i else real(0)) = edef
            z: e0(j) == 0 = by(w, v)
    ek: all(implies(~(j in J), e0(j) == 0) for j in va) = auto(z)
    ev: e0 in vecs(J) = by(L.vecs_mem, ek)
    zx: all(implies(~(j in J), x(j) == 0) for j in va) = by(L.vecs_mem, xv)
    for t in real:
        for j in va:
            if ~(j in J):
                nJ2: ~(j in J)
                if j == i:
                    ji2: j == i
                    jJ2: j in J = by(ji2, iJ)
                    no2: False = by(blast, nJ2, jJ2)
                ne2: ~(j == i) = auto(no2)
                v2: (t if j == i else x(j)) == x(j) = L.if_not_P(ne2)
                w2: path(t)(j) == (t if j == i else x(j)) = pdef
                x0: x(j) == 0 = zx
                z2: path(t)(j) == 0 = by(w2, v2, x0)
        pk: all(implies(~(j in J), path(t)(j) == 0) for j in va) = auto(z2)
        pv: path(t) in vecs(J) = by(L.vecs_mem, pk)
    sv: is_semi_nspace(vec_space(J)) = is_semi_nspace_vec_space(fin)
    su: is_semi_nspace(real_line) = is_semi_nspace_real_line
    vv: is_vset(nset(vec_space(J))) = ns_vset(sv)
    vn: nset(vec_space(J)) == vecs(J) = vec_space_nset
    sn: nset(real_line) == Set[real].univ = rl_nset
    evs: e0 in nset(vec_space(J)) = by(vn, ev)
    xvs: x in nset(vec_space(J)) = by(vn, xv)
    for u in real:
        if u in nset(real_line):
            l0: scale(u, e0) in nset(vec_space(J)) = ns_scale(sv, evs)
            n1: nnorm(vec_space(J), scale(u, e0)) == abs(u) * nnorm(vec_space(J), e0) = ns_scale_norm(sv, evs)
            n2: nnorm(real_line, u) == abs(u) = rl_norm
            n3a: nnorm(vec_space(J), e0) * nnorm(real_line, u) == nnorm(vec_space(J), e0) * abs(u) = by(n2)
            n3b: nnorm(vec_space(J), e0) * abs(u) == abs(u) * nnorm(vec_space(J), e0) = ring
            n3: nnorm(vec_space(J), e0) * nnorm(real_line, u) == abs(u) * nnorm(vec_space(J), e0) = by(n3a, n3b)
            n: nnorm(vec_space(J), scale(u, e0)) <= nnorm(vec_space(J), e0) * nnorm(real_line, u) = linarith(n1, n3)
            for w in real:
                if w in nset(real_line):
                    p: scale(u + w, e0) == scale(u, e0) + scale(w, e0) = vs_scale_add_left(vv)
            for s in real:
                q1: scale(s, u) == s * u = L.real_scale_def
                q2: scale(s, scale(u, e0)) == scale(s * u, e0) = vs_scale_scale(vv)
                q: scale(scale(s, u), e0) == scale(s, scale(u, e0)) = by(q1, q2)
    a1: all(implies(u in nset(real_line), scale(u, e0) in nset(vec_space(J))) for u in real) = auto(l0)
    a2: all(implies(u in nset(real_line), implies(w in nset(real_line), scale(u + w, e0) == scale(u, e0) + scale(w, e0))) for u in real for w in real) = auto(p)
    a3: all(implies(u in nset(real_line), scale(scale(s, u), e0) == scale(s, scale(u, e0))) for s in real for u in real) = auto(q)
    z3: 0 <= nnorm(vec_space(J), e0) = ns_nonneg(sv, evs)
    a5: all(implies(u in nset(real_line), nnorm(vec_space(J), scale(u, e0)) <= nnorm(vec_space(J), e0) * nnorm(real_line, u)) for u in real) = auto(n)
    lin = Fn[real, Fn[a, real]](lambda u: scale(u, e0))
    bl: bounded_linear(real_line, vec_space(J), lambda u: scale(u, e0)) = bl_intro(a1, a2, a3, z3, a5)
    xu: x(i) in Set[real].univ = L.member_univ
    xr: x(i) in nset(real_line) = by(sn, xu)
    for t in real:
        for j in va:
            w3: path(t)(j) == (t if j == i else x(j)) = pdef
            w4: path(x(i))(j) == (x(i) if j == i else x(j)) = pdef
            m1: (path(t) - path(x(i)))(j) == path(t)(j) - path(x(i))(j) = vec_minus_at
            m2: scale(t - x(i), e0)(j) == (t - x(i)) * e0(j) = vec_scale_at
            m3: e0(j) == (real(1) if j == i else real(0)) = edef
            if j == i:
                ji3: j == i
                c1: (t if j == i else x(j)) == t = L.if_P(ji3)
                c2: (x(i) if j == i else x(j)) == x(i) = L.if_P(ji3)
                c3: (real(1) if j == i else real(0)) == real(1) = L.if_P(ji3)
                k1: path(t)(j) == t = by(w3, c1)
                k2: path(x(i))(j) == x(i) = by(w4, c2)
                k3: e0(j) == 1 = by(m3, c3)
                k4: (t - x(i)) * e0(j) == (t - x(i)) * 1 = by(k3)
                k5: (t - x(i)) * 1 == t - x(i) = ring
                r1: (path(t) - path(x(i)))(j) == scale(t - x(i), e0)(j) = linarith(m1, m2, k1, k2, k4, k5)
            else:
                nj: ~(j == i)
                d1: (t if j == i else x(j)) == x(j) = L.if_not_P(nj)
                d2: (x(i) if j == i else x(j)) == x(j) = L.if_not_P(nj)
                d3: (real(1) if j == i else real(0)) == real(0) = L.if_not_P(nj)
                g1: path(t)(j) == x(j) = by(w3, d1)
                g2: path(x(i))(j) == x(j) = by(w4, d2)
                g3: e0(j) == 0 = by(m3, d3)
                g4: (t - x(i)) * e0(j) == (t - x(i)) * 0 = by(g3)
                g5: (t - x(i)) * 0 == 0 = ring
                r2: (path(t) - path(x(i)))(j) == scale(t - x(i), e0)(j) = linarith(m1, m2, g1, g2, g4, g5)
            pe: (path(t) - path(x(i)))(j) == scale(t - x(i), e0)(j) = auto(r1, r2)
        move: path(t) - path(x(i)) == scale(t - x(i), e0) = L.extension(pe)
    mv: all(implies(t in nset(real_line), implies(t in Set[real].univ, path(t) - path(x(i)) == scale(t - x(i), e0))) for t in real) = auto(move)
    dp: has_frechet(real_line, vec_space(J), path, lambda u: scale(u, e0), x(i), Set[real].univ) = has_frechet_affine(su, sv, xr, bl, mv)
    for j in va:
        w5: path(x(i))(j) == (x(i) if j == i else x(j)) = pdef
        if j == i:
            ji4: j == i
            h1: (x(i) if j == i else x(j)) == x(i) = L.if_P(ji4)
            h2: x(j) == x(i) = by(ji4)
            r3: path(x(i))(j) == x(j) = by(w5, h1, h2)
        else:
            nj4: ~(j == i)
            h3: (x(i) if j == i else x(j)) == x(j) = L.if_not_P(nj4)
            r4: path(x(i))(j) == x(j) = by(w5, h3)
        at_: path(x(i))(j) == x(j) = auto(r3, r4)
    px: path(x(i)) == x = L.extension(at_)
    dg0: has_frechet(vec_space(J), real_line, f, vec_dot(J, g), x, Set[Fn[a, real]].univ) = by(L.has_gradient_def, gr)
    dg: has_frechet(vec_space(J), real_line, f, vec_dot(J, g), path(x(i)), Set[Fn[a, real]].univ) = by(px, dg0)
    for t in real:
        if t in nset(real_line):
            if t in Set[real].univ:
                i1: path(t) in vecs(J) = pv
                m4: path(t) in nset(vec_space(J)) = by(vn, i1)
                m5: path(t) in Set[Fn[a, real]].univ = L.member_univ
    for z in vecsA:
        if z in nset(vec_space(J)):
            u2: f(z) in Set[real].univ = L.member_univ
            g6: f(z) in nset(real_line) = by(sn, u2)
    b1: all(implies(t in nset(real_line), implies(t in Set[real].univ, path(t) in nset(vec_space(J)))) for t in real) = auto(m4)
    b2: all(implies(t in nset(real_line), implies(t in Set[real].univ, path(t) in Set[Fn[a, real]].univ)) for t in real) = auto(m5)
    b3: all(implies(z in nset(vec_space(J)), f(z) in nset(real_line)) for z in vecsA) = auto(g6)
    px1: path(x(i)) in nset(vec_space(J)) = by(px, xvs)
    ch: has_frechet(real_line, real_line, lambda t: f(path(t)), lambda u: vec_dot(J, g, scale(u, e0)), x(i), Set[real].univ) = has_frechet_chain(su, sv, su, b1, b2, b3, xr, px1, dp, dg)
    for j in va:
        if j in J:
            m6: e0(j) == (real(1) if j == i else real(0)) = edef
            if j == i:
                ji5: j == i
                c4: (real(1) if j == i else real(0)) == real(1) = L.if_P(ji5)
                c5: (g(i) if j == i else real(0)) == g(i) = L.if_P(ji5)
                gj: g(j) == g(i) = by(ji5)
                k6: e0(j) == 1 = by(m6, c4)
                k7: g(j) * e0(j) == g(i) * 1 = by(gj, k6)
                k8: g(i) * 1 == g(i) = ring
                s1: g(j) * e0(j) == (g(i) if j == i else real(0)) = by(k7, k8, c5)
            else:
                nj5: ~(j == i)
                d4: (real(1) if j == i else real(0)) == real(0) = L.if_not_P(nj5)
                d5: (g(i) if j == i else real(0)) == real(0) = L.if_not_P(nj5)
                k9: e0(j) == 0 = by(m6, d4)
                k10: g(j) * e0(j) == g(j) * 0 = by(k9)
                k11: g(j) * 0 == 0 = ring
                s2: g(j) * e0(j) == (g(i) if j == i else real(0)) = by(k10, k11, d5)
            se: g(j) * e0(j) == (g(i) if j == i else real(0)) = auto(s1, s2)
    s3: sum(J, lambda j: g(j) * e0(j)) == sum(J, lambda j: g(i) if j == i else real(0)) = L.sum_eq(se)
    s4: sum(J, lambda j: g(i) if j == i else real(0)) == (g(i) if i in J else real(0)) = L.sum_delta
    s5: (g(i) if i in J else real(0)) == g(i) = L.if_P(iJ)
    s6: vec_dot(J, g, e0) == sum(J, lambda j: g(j) * e0(j)) = L.vec_dot_def
    ge: vec_dot(J, g, e0) == g(i) = by(s6, s3, s4, s5)
    for u in real:
        r5: vec_dot(J, g, scale(u, e0)) == u * vec_dot(J, g, e0) = vec_dot_scale_right
        r6: u * vec_dot(J, g, e0) == u * g(i) = by(ge)
        r7: u * g(i) == g(i) * u = ring
        r8: vec_dot(J, g, scale(u, e0)) == g(i) * u = by(r5, r6, r7)
    fe: Fn[real, real](lambda u: vec_dot(J, g, scale(u, e0))) == Fn[real, real](lambda u: g(i) * u) = L.extension(r8)
    ch2: has_frechet(real_line, real_line, lambda t: f(path(t)), lambda u: g(i) * u, x(i), Set[real].univ) = by(fe, ch)
    iff_: has_frechet(real_line, real_line, lambda t: f(path(t)), lambda u: g(i) * u, x(i), Set[real].univ) == has_real_derivative(lambda t: f(path(t)), g(i), within(atreal(x(i)), Set[real].univ)) = has_frechet_real
    dr: has_real_derivative(lambda t: f(path(t)), g(i), within(atreal(x(i)), Set[real].univ)) = by(blast, iff_, ch2)
    wu: within(atreal(x(i)), Set[real].univ) == atreal(x(i)) = L.withinreal_univ
    dr2: has_real_derivative(lambda t: f(path(t)), g(i), atreal(x(i))) = by(wu, dr)
    return dr2


@theorem(theory="vectors")
def has_gradient_partial(J: Set[a], f: "('a ⇒ real) ⇒ real", g: Fn[a, real], x: Fn[a, real], i: a):
    """A gradient gives the derivative in one coordinate."""
    fin, xv, iJ, gr = given(finite(J), x in vecs(J), i in J, has_gradient(J, f, g, x, Set[Fn[a, real]].univ))
    show(has_real_derivative(lambda t: f(lambda j: t if j == i else x(j)), g(i), atreal(x(i))))
    e0 = Fn[a, real](lambda j: real(1) if j == i else real(0))
    path = Fn[real, Fn[a, real]](lambda t: Fn[a, real](lambda j: t if j == i else x(j)))
    pdef: all(path(t)(j) == (t if j == i else x(j)) for t in real for j in va) = auto
    edef: all(e0(j) == (real(1) if j == i else real(0)) for j in va) = auto
    return gradient_along(fin, xv, iJ, gr, pdef, edef)


# The statements, in the order in which they are stored: each after the one before it.
NEW = [
    ('has_gradient', {"name": 'vs_comm', "ty": "thm", "vars": {'S': "'a set", 'x': "'a", 'y': "'a"},
      "prop": 'is_vset S ⟶ x + y = y + x'}),
    ('vs_comm', {"name": 'vs_assoc', "ty": "thm", "vars": {'S': "'a set", 'x': "'a", 'y': "'a", 'z': "'a"},
      "prop": 'is_vset S ⟶ x + y + z = x + (y + z)'}),
    ('vs_assoc', {"name": 'vs_add_zero', "ty": "thm", "vars": {'S': "'a set", 'x': "'a", 'y': "'a"},
      "prop": 'is_vset S ⟶ x + scale 0 y = x'}),
    ('vs_add_zero', {"name": 'vs_minus', "ty": "thm", "vars": {'S': "'a set", 'x': "'a", 'y': "'a"},
      "prop": 'is_vset S ⟶ x - y = x + scale (-1) y'}),
    ('vs_minus', {"name": 'vs_one', "ty": "thm", "vars": {'S': "'a set", 'x': "'a"},
      "prop": 'is_vset S ⟶ scale 1 x = x'}),
    ('vs_one', {"name": 'vs_scale_scale', "ty": "thm", "vars": {'S': "'a set", 's': 'real', 't': 'real', 'x': "'a"},
      "prop": 'is_vset S ⟶ scale s (scale t x) = scale (s * t) x'}),
    ('vs_scale_scale', {"name": 'vs_scale_add_left', "ty": "thm", "vars": {'S': "'a set", 's': 'real', 't': 'real', 'x': "'a"},
      "prop": 'is_vset S ⟶ scale (s + t) x = scale s x + scale t x'}),
    ('vs_scale_add_left', {"name": 'vs_scale_add', "ty": "thm", "vars": {'S': "'a set", 's': 'real', 'x': "'a", 'y': "'a"},
      "prop": 'is_vset S ⟶ scale s (x + y) = scale s x + scale s y'}),
    ('vs_scale_add', {"name": 'vs_nonempty', "ty": "thm", "vars": {'S': "'a set"},
      "prop": 'is_vset S ⟶ (∃x. x ∈ S)'}),
    ('vs_nonempty', {"name": 'vs_add', "ty": "thm", "vars": {'S': "'a set", 'x': "'a", 'y': "'a"},
      "prop": 'is_vset S ⟶ x ∈ S ⟶ y ∈ S ⟶ x + y ∈ S'}),
    ('vs_add', {"name": 'vs_scale', "ty": "thm", "vars": {'S': "'a set", 'x': "'a", 's': 'real'},
      "prop": 'is_vset S ⟶ x ∈ S ⟶ scale s x ∈ S'}),
    ('vs_scale', {"name": 'vs_zero_unique', "ty": "thm", "vars": {'S': "'a set", 'x': "'a", 'y': "'a"},
      "prop": 'is_vset S ⟶ scale 0 x = scale 0 y'}),
    ('vs_zero_unique', {"name": 'vs_zero_in', "ty": "thm", "vars": {'S': "'a set", 'x': "'a"},
      "prop": 'is_vset S ⟶ scale 0 x ∈ S'}),
    ('vs_zero_in', {"name": 'vs_sub_in', "ty": "thm", "vars": {'S': "'a set", 'x': "'a", 'y': "'a"},
      "prop": 'is_vset S ⟶ x ∈ S ⟶ y ∈ S ⟶ x - y ∈ S'}),
    ('vs_sub_in', {"name": 'vs_sub_self', "ty": "thm", "vars": {'S': "'a set", 'x': "'a", 'y': "'a"},
      "prop": 'is_vset S ⟶ x - x = scale 0 y'}),
    ('vs_sub_self', {"name": 'vs_zero_add', "ty": "thm", "vars": {'S': "'a set", 'y': "'a", 'x': "'a"},
      "prop": 'is_vset S ⟶ scale 0 y + x = x'}),
    ('vs_zero_add', {"name": 'vs_add_sub', "ty": "thm", "vars": {'S': "'a set", 'y': "'a", 'x': "'a"},
      "prop": 'is_vset S ⟶ y + (x - y) = x'}),
    ('vs_add_sub', {"name": 'vs_cancel', "ty": "thm", "vars": {'S': "'a set", 'y': "'a", 'x': "'a"},
      "prop": 'is_vset S ⟶ y + x - y = x'}),
    ('vs_cancel', {"name": 'vs_sub_eq', "ty": "thm", "vars": {'S': "'a set", 'y': "'a", 'z': "'a", 'x': "'a"},
      "prop": 'is_vset S ⟶ y + z = x ⟶ x - y = z'}),
    ('vs_sub_eq', {"name": 'vs_add4', "ty": "thm", "vars": {'S': "'a set", 'p': "'a", 'q': "'a", 'r': "'a", 's': "'a"},
      "prop": 'is_vset S ⟶ p + q + (r + s) = p + r + (q + s)'}),
    ('vs_add4', {"name": 'vs_sub_add4', "ty": "thm", "vars": {'S': "'a set", 'p': "'a", 'q': "'a", 'r': "'a", 's': "'a"},
      "prop": 'is_vset S ⟶ p + q - (r + s) = p - r + (q - s)'}),
    ('vs_sub_add4', {"name": 'vs_scale_sub', "ty": "thm", "vars": {'S': "'a set", 't': 'real', 'x': "'a", 'y': "'a"},
      "prop": 'is_vset S ⟶ scale t (x - y) = scale t x - scale t y'}),
    ('vs_scale_sub', {"name": 'vs_scale_zero', "ty": "thm", "vars": {'S': "'a set", 't': 'real', 'x': "'a"},
      "prop": 'is_vset S ⟶ scale t (scale 0 x) = scale 0 x'}),
    ('vs_scale_zero', {"name": 'vs_regroup', "ty": "thm", "vars": {'S': "'a set", 'u': "'a", 'g': "'a", 'w': "'a"},
      "prop": 'is_vset S ⟶ u - g = u - w + (w - g)'}),
    ('vs_regroup', {"name": 'nm_nonneg', "ty": "thm", "vars": {'S': "'a set", 'N': "'a ⇒ real", 'x': "'a"},
      "prop": 'is_seminorm S N ⟶ x ∈ S ⟶ 0 ≤ N x'}),
    ('nm_nonneg', {"name": 'nm_triangle', "ty": "thm", "vars": {'S': "'a set", 'N': "'a ⇒ real", 'x': "'a", 'y': "'a"},
      "prop": 'is_seminorm S N ⟶ x ∈ S ⟶ y ∈ S ⟶ N (x + y) ≤ N x + N y'}),
    ('nm_triangle', {"name": 'nm_scale', "ty": "thm", "vars": {'S': "'a set", 'N': "'a ⇒ real", 'x': "'a", 's': 'real'},
      "prop": 'is_seminorm S N ⟶ x ∈ S ⟶ N (scale s x) = abs s * N x'}),
    ('nm_scale', {"name": 'ns_vset', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod"},
      "prop": 'is_semi_nspace V ⟶ is_vset (nset V)'}),
    ('ns_vset', {"name": 'ns_norm', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod"},
      "prop": 'is_semi_nspace V ⟶ is_seminorm (nset V) (nnorm V)'}),
    ('ns_norm', {"name": 'ns_nonneg', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'x': "'a"},
      "prop": 'is_semi_nspace V ⟶ x ∈ nset V ⟶ 0 ≤ nnorm V x'}),
    ('ns_nonneg', {"name": 'ns_triangle', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'x': "'a", 'y': "'a"},
      "prop": 'is_semi_nspace V ⟶ x ∈ nset V ⟶ y ∈ nset V ⟶ nnorm V (x + y) ≤ nnorm V x + nnorm V y'}),
    ('ns_triangle', {"name": 'ns_scale_norm', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'x': "'a", 's': 'real'},
      "prop": 'is_semi_nspace V ⟶ x ∈ nset V ⟶ nnorm V (scale s x) = abs s * nnorm V x'}),
    ('ns_scale_norm', {"name": 'ns_add', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'x': "'a", 'y': "'a"},
      "prop": 'is_semi_nspace V ⟶ x ∈ nset V ⟶ y ∈ nset V ⟶ x + y ∈ nset V'}),
    ('ns_add', {"name": 'ns_sub', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'x': "'a", 'y': "'a"},
      "prop": 'is_semi_nspace V ⟶ x ∈ nset V ⟶ y ∈ nset V ⟶ x - y ∈ nset V'}),
    ('ns_sub', {"name": 'ns_scale', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'x': "'a", 's': 'real'},
      "prop": 'is_semi_nspace V ⟶ x ∈ nset V ⟶ scale s x ∈ nset V'}),
    ('ns_scale', {"name": 'ns_zero_in', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'x': "'a"},
      "prop": 'is_semi_nspace V ⟶ scale 0 x ∈ nset V'}),
    ('ns_zero_in', {"name": 'ns_zero_norm', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'x': "'a"},
      "prop": 'is_semi_nspace V ⟶ nnorm V (scale 0 x) = 0'}),
    ('ns_zero_norm', {"name": 'ns_norm_sub_self', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'x': "'a", 'y': "'a"},
      "prop": 'is_semi_nspace V ⟶ nnorm V (x - x - scale 0 y) = 0'}),
    ('ns_norm_sub_self', {"name": 'ns_norm_diff_zero', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'p': "'a", 'q': "'a"},
      "prop": 'is_semi_nspace V ⟶ p = q ⟶ nnorm V (p - q) = 0'}),
    ('ns_norm_diff_zero', {"name": 'bl_in', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'h': "'a ⇒ 'b", 'x': "'a"},
      "prop": 'bounded_linear V W h ⟶ x ∈ nset V ⟶ h x ∈ nset W'}),
    ('bl_in', {"name": 'bl_map_add', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'h': "'a ⇒ 'b", 'x': "'a", 'y': "'a"},
      "prop": 'bounded_linear V W h ⟶ x ∈ nset V ⟶ y ∈ nset V ⟶ h (x + y) = h x + h y'}),
    ('bl_map_add', {"name": 'bl_map_scale', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'h': "'a ⇒ 'b", 'x': "'a", 's': 'real'},
      "prop": 'bounded_linear V W h ⟶ x ∈ nset V ⟶ h (scale s x) = scale s (h x)'}),
    ('bl_map_scale', {"name": 'bl_bound', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'h': "'a ⇒ 'b"},
      "prop": 'bounded_linear V W h ⟶ (∃B. 0 ≤ B ∧ (∀x. x ∈ nset V ⟶ nnorm W (h x) ≤ B * nnorm V x))'}),
    ('bl_bound', {"name": 'bl_intro', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'h': "'a ⇒ 'b", 'W': "('b set, 'b ⇒ real) prod", 'B': 'real'},
      "prop": '(∀x. x ∈ nset V ⟶ h x ∈ nset W) ⟶ (∀x. ∀y. x ∈ nset V ⟶ y ∈ nset V ⟶ h (x + y) = h x + h y) ⟶ (∀s. ∀x. x ∈ nset V ⟶ h (scale s x) = scale s (h x)) ⟶ 0 ≤ B ⟶ (∀x. x ∈ nset V ⟶ nnorm W (h x) ≤ B * nnorm V x) ⟶ bounded_linear V W h'}),
    ('bl_intro', {"name": 'bl_sub', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'h': "'a ⇒ 'b", 'x': "'a", 'y': "'a"},
      "prop": 'is_semi_nspace V ⟶ is_semi_nspace W ⟶ bounded_linear V W h ⟶ x ∈ nset V ⟶ y ∈ nset V ⟶ h (x - y) = h x - h y'}),
    ('bl_sub', {"name": 'bl_map_zero', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'h': "'a ⇒ 'b", 'x': "'a"},
      "prop": 'is_semi_nspace V ⟶ bounded_linear V W h ⟶ h (scale 0 x) = scale 0 (h (scale 0 x))'}),
    ('bl_map_zero', {"name": 'bounded_linear_id', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod"},
      "prop": 'is_semi_nspace V ⟶ bounded_linear V V (λx. x)'}),
    ('bounded_linear_id', {"name": 'bounded_linear_zero', "ty": "thm", "vars": {'W': "('b set, 'b ⇒ real) prod", 'V': "('a set, 'a ⇒ real) prod", 'h': "'a ⇒ 'b"},
      "prop": 'is_semi_nspace W ⟶ (∀x. x ∈ nset V ⟶ h x ∈ nset W) ⟶ bounded_linear V W (λx. scale 0 (h x))'}),
    ('bounded_linear_zero', {"name": 'bounded_linear_comp', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'h': "'a ⇒ 'b", 'U': "('c set, 'c ⇒ real) prod", 'k': "'b ⇒ 'c"},
      "prop": 'bounded_linear V W h ⟶ bounded_linear W U k ⟶ bounded_linear V U (λx. k (h x))'}),
    ('bounded_linear_comp', {"name": 'bounded_linear_add', "ty": "thm", "vars": {'W': "('b set, 'b ⇒ real) prod", 'V': "('a set, 'a ⇒ real) prod", 'h': "'a ⇒ 'b", 'k': "'a ⇒ 'b"},
      "prop": 'is_semi_nspace W ⟶ bounded_linear V W h ⟶ bounded_linear V W k ⟶ bounded_linear V W (λx. h x + k x)'}),
    ('bounded_linear_add', {"name": 'bounded_linear_scale', "ty": "thm", "vars": {'W': "('b set, 'b ⇒ real) prod", 'V': "('a set, 'a ⇒ real) prod", 'h': "'a ⇒ 'b", 't': 'real'},
      "prop": 'is_semi_nspace W ⟶ bounded_linear V W h ⟶ bounded_linear V W (λx. scale t (h x))'}),
    ('bounded_linear_scale', {"name": 'df_blin', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'f': "'a ⇒ 'b", 'h': "'a ⇒ 'b", 'x': "'a", 'D': "'a set"},
      "prop": 'has_frechet V W f h x D ⟶ bounded_linear V W h'}),
    ('df_blin', {"name": 'df_eps', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'f': "'a ⇒ 'b", 'h': "'a ⇒ 'b", 'x': "'a", 'D': "'a set", 'e': 'real'},
      "prop": 'has_frechet V W f h x D ⟶ 0 < e ⟶ (∃d. 0 < d ∧ (∀y. y ∈ nset V ⟶ y ∈ D ⟶ nnorm V (y - x) < d ⟶ nnorm W (f y - f x - h (y - x)) ≤ e * nnorm V (y - x)))'}),
    ('df_eps', {"name": 'df_intro', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'h': "'a ⇒ 'b", 'D': "'a set", 'x': "'a", 'f': "'a ⇒ 'b"},
      "prop": 'bounded_linear V W h ⟶ (∀e. 0 < e ⟶ (∃d. 0 < d ∧ (∀y. y ∈ nset V ⟶ y ∈ D ⟶ nnorm V (y - x) < d ⟶ nnorm W (f y - f x - h (y - x)) ≤ e * nnorm V (y - x)))) ⟶ has_frechet V W f h x D'}),
    ('df_intro', {"name": 'has_frechet_affine', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'x': "'a", 'h': "'a ⇒ 'b", 'D': "'a set", 'f': "'a ⇒ 'b"},
      "prop": 'is_semi_nspace V ⟶ is_semi_nspace W ⟶ x ∈ nset V ⟶ bounded_linear V W h ⟶ (∀y. y ∈ nset V ⟶ y ∈ D ⟶ f y - f x = h (y - x)) ⟶ has_frechet V W f h x D'}),
    ('has_frechet_affine', {"name": 'has_frechet_const', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'x': "'a", 'k': "'b", 'D': "'a set"},
      "prop": 'is_semi_nspace V ⟶ is_semi_nspace W ⟶ x ∈ nset V ⟶ has_frechet V W (λy. k) (λu. scale 0 k) x D'}),
    ('has_frechet_const', {"name": 'has_frechet_linear', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'x': "'a", 'h': "'a ⇒ 'b", 'D': "'a set"},
      "prop": 'is_semi_nspace V ⟶ is_semi_nspace W ⟶ x ∈ nset V ⟶ bounded_linear V W h ⟶ has_frechet V W h h x D'}),
    ('has_frechet_linear', {"name": 'has_frechet_id', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'x': "'a", 'D': "'a set"},
      "prop": 'is_semi_nspace V ⟶ x ∈ nset V ⟶ has_frechet V V (λy. y) (λy. y) x D'}),
    ('has_frechet_id', {"name": 'has_frechet_within_subset', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'f': "'a ⇒ 'b", 'h': "'a ⇒ 'b", 'x': "'a", 'D': "'a set", 'E': "'a set"},
      "prop": 'has_frechet V W f h x D ⟶ (∀y. y ∈ E ⟶ y ∈ D) ⟶ has_frechet V W f h x E'}),
    ('has_frechet_within_subset', {"name": 'chain_choose', "ty": "thm", "vars": {'e': 'real', 'K': 'real', 'H': 'real'},
      "prop": '0 < e ⟶ 0 ≤ K ⟶ 0 ≤ H ⟶ (∃p. ∃q. 0 < p ∧ 0 < q ∧ p ≤ 1 ∧ q * (K + 1) + H * p ≤ e)'}),
    ('chain_choose', {"name": 'chain_bound', "ty": "thm", "vars": {'n': 'real', 'p': 'real', 'q': 'real', 'H': 'real', 'm': 'real', 'K': 'real', 'r': 'real', 's': 'real', 't': 'real', 'e': 'real'},
      "prop": '0 ≤ n ⟶ p ≤ 1 ⟶ 0 < q ⟶ 0 ≤ H ⟶ m ≤ K * n + r ⟶ r ≤ p * n ⟶ s ≤ q * m ⟶ t ≤ H * r ⟶ q * (K + 1) + H * p ≤ e ⟶ s + t ≤ e * n'}),
    ('chain_bound', {"name": 'has_frechet_chain', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'U': "('c set, 'c ⇒ real) prod", 'D': "'a set", 'f': "'a ⇒ 'b", 'E': "'b set", 'g': "'b ⇒ 'c", 'x': "'a", 'h': "'a ⇒ 'b", 'k': "'b ⇒ 'c"},
      "prop": 'is_semi_nspace V ⟶ is_semi_nspace W ⟶ is_semi_nspace U ⟶ (∀y. y ∈ nset V ⟶ y ∈ D ⟶ f y ∈ nset W) ⟶ (∀y. y ∈ nset V ⟶ y ∈ D ⟶ f y ∈ E) ⟶ (∀z. z ∈ nset W ⟶ g z ∈ nset U) ⟶ x ∈ nset V ⟶ f x ∈ nset W ⟶ has_frechet V W f h x D ⟶ has_frechet W U g k (f x) E ⟶ has_frechet V U (λy. g (f y)) (λu. k (h u)) x D'}),
    ('has_frechet_chain', {"name": 'has_frechet_add', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'D': "'a set", 'f': "'a ⇒ 'b", 'g': "'a ⇒ 'b", 'x': "'a", 'h': "'a ⇒ 'b", 'k': "'a ⇒ 'b"},
      "prop": 'is_semi_nspace V ⟶ is_semi_nspace W ⟶ (∀y. y ∈ nset V ⟶ y ∈ D ⟶ f y ∈ nset W) ⟶ (∀y. y ∈ nset V ⟶ y ∈ D ⟶ g y ∈ nset W) ⟶ x ∈ nset V ⟶ f x ∈ nset W ⟶ g x ∈ nset W ⟶ has_frechet V W f h x D ⟶ has_frechet V W g k x D ⟶ has_frechet V W (λy. f y + g y) (λu. h u + k u) x D'}),
    ('has_frechet_add', {"name": 'has_frechet_scale', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'D': "'a set", 'f': "'a ⇒ 'b", 'x': "'a", 'h': "'a ⇒ 'b", 't': 'real'},
      "prop": 'is_semi_nspace V ⟶ is_semi_nspace W ⟶ (∀y. y ∈ nset V ⟶ y ∈ D ⟶ f y ∈ nset W) ⟶ x ∈ nset V ⟶ f x ∈ nset W ⟶ has_frechet V W f h x D ⟶ has_frechet V W (λy. scale t (f y)) (λu. scale t (h u)) x D'}),
    ('has_frechet_scale', {"name": 'vs_norm_swap', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'x': "'a", 'y': "'a"},
      "prop": 'is_semi_nspace V ⟶ x ∈ nset V ⟶ y ∈ nset V ⟶ nnorm V (x - y) = nnorm V (y - x)'}),
    ('vs_norm_swap', {"name": 'small_zero', "ty": "thm", "vars": {'p': 'real', 'm': 'real'},
      "prop": '0 ≤ p ⟶ 0 ≤ m ⟶ (∀e. 0 < e ⟶ p ≤ e * m) ⟶ p = 0'}),
    ('small_zero', {"name": 'cancel_le', "ty": "thm", "vars": {'t': 'real', 'p': 'real', 'q': 'real'},
      "prop": '0 < t ⟶ t * p ≤ t * q ⟶ p ≤ q'}),
    ('cancel_le', {"name": 'vs_definite_eq', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'x': "'a", 'y': "'a"},
      "prop": 'is_semi_nspace V ⟶ is_definite V ⟶ x ∈ nset V ⟶ y ∈ nset V ⟶ nnorm V (x - y) = 0 ⟶ x = y'}),
    ('vs_definite_eq', {'name': 'nspace_semi', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod"}, 'prop': 'is_nspace V ⟶ is_semi_nspace V'}),
    ('nspace_semi', {'name': 'nspace_definite', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod"}, 'prop': 'is_nspace V ⟶ is_definite V'}),
    ('nspace_definite', {'name': 'nspace_intro', 'ty': 'thm', 'vars': {'V': "('a set, 'a ⇒ real) prod"}, 'prop': 'is_semi_nspace V ⟶ is_definite V ⟶ is_nspace V'}),
    ('nspace_intro', {"name": 'has_frechet_unique', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'W': "('b set, 'b ⇒ real) prod", 'x': "'a", 'f': "'a ⇒ 'b", 'D': "'a set", 'r': 'real', 'h': "'a ⇒ 'b", 'k': "'a ⇒ 'b"},
      "prop": 'is_semi_nspace V ⟶ is_nspace W ⟶ x ∈ nset V ⟶ f x ∈ nset W ⟶ (∀y. y ∈ nset V ⟶ y ∈ D ⟶ f y ∈ nset W) ⟶ 0 < r ⟶ (∀y. y ∈ nset V ⟶ nnorm V (y - x) < r ⟶ y ∈ D) ⟶ has_frechet V W f h x D ⟶ has_frechet V W f k x D ⟶ (∀u. u ∈ nset V ⟶ h u = k u)'}),
    ('has_frechet_unique', {"name": 'vs_intro', "ty": "thm", "vars": {'S': "'a set"},
      "prop": "(∀x::'a. ∀y. x + y = y + x) ⟶ (∀x::'a. ∀y. ∀z. x + y + z = x + (y + z)) ⟶ (∀x::'a. ∀y. x + scale 0 y = x) ⟶ (∀x::'a. ∀y. x - y = x + scale (-1) y) ⟶ (∀x::'a. scale 1 x = x) ⟶ (∀s. ∀t. ∀x::'a. scale s (scale t x) = scale (s * t) x) ⟶ (∀s. ∀t. ∀x::'a. scale (s + t) x = scale s x + scale t x) ⟶ (∀s. ∀x::'a. ∀y. scale s (x + y) = scale s x + scale s y) ⟶ (∃x. x ∈ S) ⟶ (∀x. ∀y. x ∈ S ⟶ y ∈ S ⟶ x + y ∈ S) ⟶ (∀s. ∀x. x ∈ S ⟶ scale s x ∈ S) ⟶ is_vset S"}),
    ('vs_intro', {"name": 'vs_subset', "ty": "thm", "vars": {'S': "'a set", 'T': "'a set"},
      "prop": 'is_vset S ⟶ (∃x. x ∈ T) ⟶ (∀x. ∀y. x ∈ T ⟶ y ∈ T ⟶ x + y ∈ T) ⟶ (∀s. ∀x. x ∈ T ⟶ scale s x ∈ T) ⟶ is_vset T'}),
    ('vs_subset', {"name": 'is_vset_real', "ty": "thm", "vars": {},
      "prop": 'is_vset (univ::real set)'}),
    ('is_vset_real', {"name": 'is_vset_fun', "ty": "thm", "vars": {},
      "prop": "is_vset (univ::'b set) ⟶ is_vset (univ::('a ⇒ 'b) set)"}),
    ('is_vset_fun', {"name": 'nm_intro', "ty": "thm", "vars": {'S': "'a set", 'N': "'a ⇒ real"},
      "prop": '(∀x. x ∈ S ⟶ 0 ≤ N x) ⟶ (∀x. ∀y. x ∈ S ⟶ y ∈ S ⟶ N (x + y) ≤ N x + N y) ⟶ (∀s. ∀x. x ∈ S ⟶ N (scale s x) = abs s * N x) ⟶ is_seminorm S N'}),
    ('nm_intro', {"name": 'ns_intro', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod"},
      "prop": 'is_vset (nset V) ⟶ is_seminorm (nset V) (nnorm V) ⟶ is_semi_nspace V'}),
    ('ns_intro', {"name": 'rl_nset', "ty": "thm", "vars": {},
      "prop": 'nset real_line = univ'}),
    ('rl_nset', {"name": 'rl_norm', "ty": "thm", "vars": {'x': 'real'},
      "prop": 'nnorm real_line x = abs x'}),
    ('rl_norm', {"name": 'is_semi_nspace_real_line', "ty": "thm", "vars": {},
      "prop": 'is_semi_nspace real_line'}),
    ('is_semi_nspace_real_line', {"name": 'is_definite_real_line', "ty": "thm", "vars": {},
      "prop": 'is_definite real_line'}),
    ('is_definite_real_line', {"name": 'vec_scale_at', "ty": "thm", "vars": {'s': 'real', 'x': "'a ⇒ real", 'i': "'a"},
      "prop": 'scale s x i = s * x i'}),
    ('vec_scale_at', {"name": 'vec_plus_at', "ty": "thm", "vars": {'x': "'a ⇒ real", 'y': "'a ⇒ real", 'i': "'a"},
      "prop": '(x + y) i = x i + y i'}),
    ('vec_plus_at', {"name": 'vec_minus_at', "ty": "thm", "vars": {'x': "'a ⇒ real", 'y': "'a ⇒ real", 'i': "'a"},
      "prop": '(x - y) i = x i - y i'}),
    ('vec_minus_at', {"name": 'vec_dot_comm', "ty": "thm", "vars": {'J': "'a set", 'x': "'a ⇒ real", 'y': "'a ⇒ real"},
      "prop": 'vec_dot J x y = vec_dot J y x'}),
    ('vec_dot_comm', {"name": 'vec_dot_add_left', "ty": "thm", "vars": {'J': "'a set", 'x': "'a ⇒ real", 'y': "'a ⇒ real", 'z': "'a ⇒ real"},
      "prop": 'finite J ⟶ vec_dot J (x + y) z = vec_dot J x z + vec_dot J y z'}),
    ('vec_dot_add_left', {"name": 'vec_dot_scale_left', "ty": "thm", "vars": {'J': "'a set", 'c0': 'real', 'x': "'a ⇒ real", 'y': "'a ⇒ real"},
      "prop": 'vec_dot J (scale c0 x) y = c0 * vec_dot J x y'}),
    ('vec_dot_scale_left', {"name": 'vec_dot_add_right', "ty": "thm", "vars": {'J': "'a set", 'z': "'a ⇒ real", 'x': "'a ⇒ real", 'y': "'a ⇒ real"},
      "prop": 'finite J ⟶ vec_dot J z (x + y) = vec_dot J z x + vec_dot J z y'}),
    ('vec_dot_add_right', {"name": 'vec_dot_scale_right', "ty": "thm", "vars": {'J': "'a set", 'y': "'a ⇒ real", 'c0': 'real', 'x': "'a ⇒ real"},
      "prop": 'vec_dot J y (scale c0 x) = c0 * vec_dot J y x'}),
    ('vec_dot_scale_right', {"name": 'vec_dot_nonneg', "ty": "thm", "vars": {'J': "'a set", 'x': "'a ⇒ real"},
      "prop": '0 ≤ vec_dot J x x'}),
    ('vec_dot_nonneg', {"name": 'vec_dot_square', "ty": "thm", "vars": {'J': "'a set", 's': 'real', 'x': "'a ⇒ real", 't': 'real', 'y': "'a ⇒ real"},
      "prop": 'finite J ⟶ vec_dot J (scale s x + scale t y) (scale s x + scale t y) = s * s * vec_dot J x x + 2 * (s * t) * vec_dot J x y + t * t * vec_dot J y y'}),
    ('vec_dot_square', {"name": 'cs_pos', "ty": "thm", "vars": {'q': 'real', 'p': 'real', 'd': 'real'},
      "prop": '0 < q ⟶ 0 ≤ q * q * p + 2 * (q * -d) * d + -d * -d * q ⟶ d * d ≤ p * q'}),
    ('cs_pos', {"name": 'cs_zero', "ty": "thm", "vars": {'p': 'real', 'q': 'real', 'd': 'real'},
      "prop": '0 ≤ p ⟶ q = 0 ⟶ 0 ≤ d * d * p + 2 * (d * -(p + 1)) * d + -(p + 1) * -(p + 1) * q ⟶ d * d ≤ p * q'}),
    ('cs_zero', {"name": 'cs_square', "ty": "thm", "vars": {'J': "'a set", 'x': "'a ⇒ real", 'y': "'a ⇒ real"},
      "prop": 'finite J ⟶ vec_dot J x y * vec_dot J x y ≤ vec_dot J x x * vec_dot J y y'}),
    ('cs_square', {"name": 'vec_norm_nonneg', "ty": "thm", "vars": {'J': "'a set", 'x': "'a ⇒ real"},
      "prop": '0 ≤ vec_norm J x'}),
    ('vec_norm_nonneg', {"name": 'vec_norm_sq', "ty": "thm", "vars": {'J': "'a set", 'x': "'a ⇒ real"},
      "prop": 'vec_norm J x * vec_norm J x = vec_dot J x x'}),
    ('vec_norm_sq', {"name": 'vec_norm_least', "ty": "thm", "vars": {'u': 'real', 'J': "'a set", 'x': "'a ⇒ real"},
      "prop": '0 ≤ u ⟶ vec_dot J x x ≤ u * u ⟶ vec_norm J x ≤ u'}),
    ('vec_norm_least', {"name": 'vec_cauchy_schwarz', "ty": "thm", "vars": {'J': "'a set", 'x': "'a ⇒ real", 'y': "'a ⇒ real"},
      "prop": 'finite J ⟶ abs (vec_dot J x y) ≤ vec_norm J x * vec_norm J y'}),
    ('vec_cauchy_schwarz', {"name": 'vec_norm_triangle', "ty": "thm", "vars": {'J': "'a set", 'x': "'a ⇒ real", 'y': "'a ⇒ real"},
      "prop": 'finite J ⟶ vec_norm J (x + y) ≤ vec_norm J x + vec_norm J y'}),
    ('vec_norm_triangle', {"name": 'vec_norm_scale', "ty": "thm", "vars": {'J': "'a set", 's': 'real', 'x': "'a ⇒ real"},
      "prop": 'vec_norm J (scale s x) = abs s * vec_norm J x'}),
    ('vec_norm_scale', {"name": 'sum_term_le', "ty": "thm", "vars": {'J': "'a set", 'g': "'a ⇒ real", 'i': "'a"},
      "prop": 'finite J ⟶ (∀j. j ∈ J ⟶ 0 ≤ g j) ⟶ i ∈ J ⟶ g i ≤ sum J g'}),
    ('sum_term_le', {"name": 'vec_norm_coord', "ty": "thm", "vars": {'J': "'a set", 'i': "'a", 'x': "'a ⇒ real"},
      "prop": 'finite J ⟶ i ∈ J ⟶ abs (x i) ≤ vec_norm J x'}),
    ('vec_norm_coord', {"name": 'vec_norm_le_sum', "ty": "thm", "vars": {'J': "'a set", 'x': "'a ⇒ real"},
      "prop": 'finite J ⟶ vec_norm J x ≤ sum J (λi. abs (x i))'}),
    ('vec_norm_le_sum', {"name": 'vec_norm_eq_0', "ty": "thm", "vars": {'J': "'a set", 'x': "'a ⇒ real"},
      "prop": 'finite J ⟶ vec_norm J x = 0 ⟷ (∀i. i ∈ J ⟶ x i = 0)'}),
    ('vec_norm_eq_0', {"name": 'vecs_mem', "ty": "thm", "vars": {'x': "'a ⇒ real", 'J': "'a set"},
      "prop": 'x ∈ vecs J ⟷ (∀i. ¬(i ∈ J) ⟶ x i = 0)'}),
    ('vecs_mem', {"name": 'vec_space_nset', "ty": "thm", "vars": {'J': "'a set"},
      "prop": 'nset (vec_space J) = vecs J'}),
    ('vec_space_nset', {"name": 'vec_space_norm', "ty": "thm", "vars": {'J': "'a set", 'x': "'a ⇒ real"},
      "prop": 'nnorm (vec_space J) x = vec_norm J x'}),
    ('vec_space_norm', {"name": 'coord_space_nset', "ty": "thm", "vars": {'J': "'a set"},
      "prop": 'nset (coord_space J) = univ'}),
    ('coord_space_nset', {"name": 'coord_space_norm', "ty": "thm", "vars": {'J': "'a set", 'x': "'a ⇒ real"},
      "prop": 'nnorm (coord_space J) x = vec_norm J x'}),
    ('coord_space_norm', {"name": 'vec_zero_at', "ty": "thm", "vars": {'x': "'a ⇒ real", 'i': "'a"},
      "prop": 'scale 0 x i = 0'}),
    ('vec_zero_at', {"name": 'vecs_zero', "ty": "thm", "vars": {'x': "'a ⇒ real", 'J': "'a set"},
      "prop": 'scale 0 x ∈ vecs J'}),
    ('vecs_zero', {"name": 'vecs_add', "ty": "thm", "vars": {'x': "'a ⇒ real", 'J': "'a set", 'y': "'a ⇒ real"},
      "prop": 'x ∈ vecs J ⟶ y ∈ vecs J ⟶ x + y ∈ vecs J'}),
    ('vecs_add', {"name": 'vecs_scale', "ty": "thm", "vars": {'x': "'a ⇒ real", 'J': "'a set", 's': 'real'},
      "prop": 'x ∈ vecs J ⟶ scale s x ∈ vecs J'}),
    ('vecs_scale', {"name": 'is_vset_vec', "ty": "thm", "vars": {'J': "'a set"},
      "prop": 'is_vset (vecs J)'}),
    ('is_vset_vec', {"name": 'is_seminorm_vec', "ty": "thm", "vars": {'J': "'a set", 'S': "('a ⇒ real) set"},
      "prop": 'finite J ⟶ is_seminorm S (λx. vec_norm J x)'}),
    ('is_seminorm_vec', {"name": 'vec_norm_fun', "ty": "thm", "vars": {'J': "'a set"},
      "prop": 'nnorm (vec_space J) = (λx. vec_norm J x)'}),
    ('vec_norm_fun', {"name": 'coord_norm_fun', "ty": "thm", "vars": {'J': "'a set"},
      "prop": 'nnorm (coord_space J) = (λx. vec_norm J x)'}),
    ('coord_norm_fun', {"name": 'is_semi_nspace_vec_space', "ty": "thm", "vars": {'J': "'a set"},
      "prop": 'finite J ⟶ is_semi_nspace (vec_space J)'}),
    ('is_semi_nspace_vec_space', {"name": 'is_semi_nspace_coord_space', "ty": "thm", "vars": {'J': "'a set"},
      "prop": 'finite J ⟶ is_semi_nspace (coord_space J)'}),
    ('is_semi_nspace_coord_space', {"name": 'is_definite_vec_space', "ty": "thm", "vars": {'J': "'a set"},
      "prop": 'finite J ⟶ is_definite (vec_space J)'}),
    ('is_definite_vec_space', {'name': 'is_nspace_real_line', 'ty': 'thm', 'vars': {}, 'prop': 'is_nspace real_line'}),
    ('is_nspace_real_line', {'name': 'is_nspace_vec_space', 'ty': 'thm', 'vars': {'J': "'a set"}, 'prop': 'finite J ⟶ is_nspace (vec_space J)'}),
    ('is_nspace_vec_space', {'name': 'zero_seminorm', 'ty': 'thm', 'vars': {'S': "'a set"}, 'prop': 'is_vset S ⟶ is_semi_nspace (Pair S (λx. 0))'}),
    ('zero_seminorm', {'name': 'zero_seminorm_not_norm', 'ty': 'thm', 'vars': {}, 'prop': 'is_semi_nspace (Pair univ (λx::real. 0)) ∧ ¬(is_nspace (Pair univ (λx::real. 0)))'}),
    ('zero_seminorm_not_norm', {"name": 'ns_dist_metric', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod"},
      "prop": 'is_semi_nspace V ⟶ is_definite V ⟶ is_metric_space (Pair (nset V) (λp. nnorm V (pair_fst p - pair_snd p)))'}),
    ('ns_dist_metric', {"name": 'nmetric_mspace', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod"},
      "prop": 'is_semi_nspace V ⟶ is_definite V ⟶ mspace (nmetric V) = nset V'}),
    ('nmetric_mspace', {"name": 'nmetric_mdist', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'x': "'a", 'y': "'a"},
      "prop": 'is_semi_nspace V ⟶ is_definite V ⟶ mdist (nmetric V) (Pair x y) = nnorm V (x - y)'}),
    ('nmetric_mdist', {"name": 'nlimit_limitin', "ty": "thm", "vars": {'V': "('a set, 'a ⇒ real) prod", 'l': "'a", 'f': "'b ⇒ 'a", 'net': "'b net"},
      "prop": 'is_semi_nspace V ⟶ is_definite V ⟶ l ∈ nset V ⟶ (∀t. f t ∈ nset V) ⟶ nlimit V f l net ⟷ limitin (mtopology (nmetric V)) f l net'}),
    ('nlimit_limitin', {"name": 'reallim_shift', "ty": "thm", "vars": {'f': "'b ⇒ real", 'l': 'real', 'net': "'b net"},
      "prop": 'tendsto_real (λt. f t - l) 0 net ⟷ tendsto_real f l net'}),
    ('reallim_shift', {"name": 'nlimit_real_line', "ty": "thm", "vars": {'f': "'b ⇒ real", 'l': 'real', 'net': "'b net"},
      "prop": 'nlimit real_line f l net ⟷ tendsto_real f l net'}),
    ('nlimit_real_line', {"name": 'nlimit_vec_space', "ty": "thm", "vars": {'J': "'a set", 'f': "'b ⇒ 'a ⇒ real", 'l': "'a ⇒ real", 'net': "'b net"},
      "prop": 'finite J ⟶ nlimit (vec_space J) f l net ⟷ (∀i. i ∈ J ⟶ tendsto_real (λt. f t i) (l i) net)'}),
    ('nlimit_vec_space', {"name": 'bounded_linear_mult', "ty": "thm", "vars": {'c0': 'real'},
      "prop": 'bounded_linear real_line real_line (λu. c0 * u)'}),
    ('bounded_linear_mult', {"name": 'has_frechet_real', "ty": "thm", "vars": {'f': 'real ⇒ real', 'f1': 'real', 'x': 'real', 's': 'real set'},
      "prop": 'has_frechet real_line real_line f (λu. f1 * u) x s ⟷ has_real_derivative f f1 (within (atreal x) s)'}),
    ('has_frechet_real', {"name": 'vec_cut_at', "ty": "thm", "vars": {'J': "'a set", 'x': "'a ⇒ real", 'i': "'a"},
      "prop": 'vec_cut J x i = (if i ∈ J then x i else 0)'}),
    ('vec_cut_at', {"name": 'vec_cut_on', "ty": "thm", "vars": {'i': "'a", 'J': "'a set", 'x': "'a ⇒ real"},
      "prop": 'i ∈ J ⟶ vec_cut J x i = x i'}),
    ('vec_cut_on', {"name": 'vec_cut_off', "ty": "thm", "vars": {'i': "'a", 'J': "'a set", 'x': "'a ⇒ real"},
      "prop": '¬(i ∈ J) ⟶ vec_cut J x i = 0'}),
    ('vec_cut_off', {"name": 'vec_cut_in', "ty": "thm", "vars": {'J': "'a set", 'x': "'a ⇒ real"},
      "prop": 'vec_cut J x ∈ vecs J'}),
    ('vec_cut_in', {"name": 'vec_cut_id', "ty": "thm", "vars": {'x': "'a ⇒ real", 'J': "'a set"},
      "prop": 'x ∈ vecs J ⟶ vec_cut J x = x'}),
    ('vec_cut_id', {"name": 'vec_dot_cong_right', "ty": "thm", "vars": {'J': "'a set", 'y': "'a ⇒ real", 'z': "'a ⇒ real", 'x': "'a ⇒ real"},
      "prop": '(∀i. i ∈ J ⟶ y i = z i) ⟶ vec_dot J x y = vec_dot J x z'}),
    ('vec_dot_cong_right', {"name": 'vec_norm_cut', "ty": "thm", "vars": {'J': "'a set", 'x': "'a ⇒ real"},
      "prop": 'vec_norm J (vec_cut J x) = vec_norm J x'}),
    ('vec_norm_cut', {"name": 'vec_cut_add', "ty": "thm", "vars": {'J': "'a set", 'x': "'a ⇒ real", 'y': "'a ⇒ real"},
      "prop": 'vec_cut J (x + y) = vec_cut J x + vec_cut J y'}),
    ('vec_cut_add', {"name": 'vec_cut_scale', "ty": "thm", "vars": {'J': "'a set", 's': 'real', 'x': "'a ⇒ real"},
      "prop": 'vec_cut J (scale s x) = scale s (vec_cut J x)'}),
    ('vec_cut_scale', {"name": 'bounded_linear_cut', "ty": "thm", "vars": {'J': "'a set"},
      "prop": 'finite J ⟶ bounded_linear (coord_space J) (vec_space J) (vec_cut J)'}),
    ('bounded_linear_cut', {"name": 'has_frechet_cut', "ty": "thm", "vars": {'J': "'a set", 'W': "('b set, 'b ⇒ real) prod", 'f': "('a ⇒ real) ⇒ 'b", 'h': "('a ⇒ real) ⇒ 'b", 'x': "'a ⇒ real"},
      "prop": 'finite J ⟶ is_semi_nspace W ⟶ (∀y. y ∈ vecs J ⟶ f y ∈ nset W) ⟶ has_frechet (vec_space J) W f h (vec_cut J x) univ ⟶ has_frechet (coord_space J) W (λy. f (vec_cut J y)) (λu. h (vec_cut J u)) x univ'}),
    ('has_frechet_cut', {"name": 'matrix_map_at', "ty": "thm", "vars": {'J': "'a set", 'K': "'b set", 'A': "'b ⇒ 'a ⇒ real", 'x': "'a ⇒ real", 'k': "'b"},
      "prop": 'matrix_map J K A x k = vec_cut K (λk1. vec_dot J (A k1) x) k'}),
    ('matrix_map_at', {"name": 'matrix_map_in', "ty": "thm", "vars": {'J': "'a set", 'K': "'b set", 'A': "'b ⇒ 'a ⇒ real", 'x': "'a ⇒ real"},
      "prop": 'matrix_map J K A x ∈ vecs K'}),
    ('matrix_map_in', {"name": 'matrix_map_on', "ty": "thm", "vars": {'k': "'b", 'K': "'b set", 'J': "'a set", 'A': "'b ⇒ 'a ⇒ real", 'x': "'a ⇒ real"},
      "prop": 'k ∈ K ⟶ matrix_map J K A x k = vec_dot J (A k) x'}),
    ('matrix_map_on', {"name": 'matrix_map_off', "ty": "thm", "vars": {'k': "'b", 'K': "'b set", 'J': "'a set", 'A': "'b ⇒ 'a ⇒ real", 'x': "'a ⇒ real"},
      "prop": '¬(k ∈ K) ⟶ matrix_map J K A x k = 0'}),
    ('matrix_map_off', {"name": 'matrix_map_add', "ty": "thm", "vars": {'J': "'a set", 'K': "'b set", 'A': "'b ⇒ 'a ⇒ real", 'x': "'a ⇒ real", 'y': "'a ⇒ real"},
      "prop": 'finite J ⟶ matrix_map J K A (x + y) = matrix_map J K A x + matrix_map J K A y'}),
    ('matrix_map_add', {"name": 'matrix_map_scale', "ty": "thm", "vars": {'J': "'a set", 'K': "'b set", 'A': "'b ⇒ 'a ⇒ real", 's': 'real', 'x': "'a ⇒ real"},
      "prop": 'matrix_map J K A (scale s x) = scale s (matrix_map J K A x)'}),
    ('matrix_map_scale', {"name": 'bounded_linear_matrix', "ty": "thm", "vars": {'J': "'a set", 'K': "'b set", 'A': "'b ⇒ 'a ⇒ real"},
      "prop": 'finite J ⟶ finite K ⟶ bounded_linear (vec_space J) (vec_space K) (matrix_map J K A)'}),
    ('bounded_linear_matrix', {"name": 'bounded_linear_dot', "ty": "thm", "vars": {'J': "'a set", 'c0': "'a ⇒ real"},
      "prop": 'finite J ⟶ bounded_linear (vec_space J) real_line (vec_dot J c0)'}),
    ('bounded_linear_dot', {"name": 'gradient_square', "ty": "thm", "vars": {'J': "'a set", 'c0': "'a ⇒ real", 'D': "('a ⇒ real) set"},
      "prop": 'finite J ⟶ c0 ∈ vecs J ⟶ has_gradient J (λx. vec_dot J x x) (scale 2 c0) c0 D'}),
    ('gradient_square', {"name": 'gradient_least_squares', "ty": "thm", "vars": {'J': "'a set", 'K': "'b set", 'c0': "'a ⇒ real", 'A': "'b ⇒ 'a ⇒ real"},
      "prop": 'finite J ⟶ finite K ⟶ c0 ∈ vecs J ⟶ has_frechet (vec_space J) real_line (λy. vec_dot K (matrix_map J K A y) (matrix_map J K A y)) (λu. 2 * vec_dot K (matrix_map J K A c0) (matrix_map J K A u)) c0 univ'}),
    ('gradient_least_squares', {"name": 'gradient_least_squares_rn', "ty": "thm", "vars": {'c0': 'nat ⇒ real', 'n': 'nat', 'm': 'nat', 'A': 'nat ⇒ nat ⇒ real'},
      "prop": 'c0 ∈ vecs ({i. i < n}) ⟶ has_frechet (vec_space ({i. i < n})) real_line (λx. vec_dot ({k. k < m}) (matrix_map ({i. i < n}) ({k. k < m}) A x) (matrix_map ({i. i < n}) ({k. k < m}) A x)) (λu. 2 * vec_dot ({k. k < m}) (matrix_map ({i. i < n}) ({k. k < m}) A c0) (matrix_map ({i. i < n}) ({k. k < m}) A u)) c0 univ'}),
    ('gradient_least_squares_rn', {"name": 'gradient_along', "ty": "thm", "vars": {'J': "'a set", 'x': "'a ⇒ real", 'i': "'a", 'f': "('a ⇒ real) ⇒ real", 'g': "'a ⇒ real", 'path': "real ⇒ 'a ⇒ real", 'e0': "'a ⇒ real"},
      "prop": 'finite J ⟶ x ∈ vecs J ⟶ i ∈ J ⟶ has_gradient J f g x univ ⟶ (∀t. ∀j. path t j = (if j = i then t else x j)) ⟶ (∀j. e0 j = (if j = i then 1 else 0)) ⟶ has_real_derivative (λt. f (path t)) (g i) (atreal (x i))'}),
    ('gradient_along', {"name": 'has_gradient_partial', "ty": "thm", "vars": {'J': "'a set", 'x': "'a ⇒ real", 'i': "'a", 'f': "('a ⇒ real) ⇒ real", 'g': "'a ⇒ real"},
      "prop": 'finite J ⟶ x ∈ vecs J ⟶ i ∈ J ⟶ has_gradient J f g x univ ⟶ has_real_derivative (λt. f (λj. if j = i then t else x j)) (g i) (atreal (x i))'}),
]
