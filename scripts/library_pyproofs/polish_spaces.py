"""Proofs of the ``polish_spaces`` theorems. Metric spaces: complete, totally bounded, compact, Polish."""
# ruff: noqa: F821, F722, F841, F842

from __future__ import annotations

from typing import TypeVar

from holpy.data.set import setT
from holpy.kernel.type import NatType, RealType, TConst, TFun, TVar
from holpy.pyproof import (
    Domain, L, auto, blast, by, chain, choose, given, implies, induct, linarith, register_domain,
    ring, show, theorem)

a = TypeVar("a")
b = TypeVar("b")


@register_domain("polish_sets")
def _polish_sets(_compiler, _node):
    """``s in polish_sets``: ``s`` ranges over the sets of elements of ``'a``."""
    return Domain(setT(TVar("a")))


@register_domain("prod_points")
def _prod_points(_compiler, _node):
    """``x in prod_points``: ``x`` ranges over ``('a, 'b) prod``."""
    return Domain(TConst("prod", TVar("a"), TVar("b")))


@register_domain("polish_sets_b")
def _polish_sets_b(_compiler, _node):
    """``v in polish_sets_b``: ``v`` ranges over the sets of elements of ``'b``."""
    return Domain(setT(TVar("b")))


@register_domain("prod_sets")
def _prod_sets(_compiler, _node):
    """``w in prod_sets``: ``w`` ranges over the sets of pairs."""
    return Domain(setT(TConst("prod", TVar("a"), TVar("b"))))


@register_domain("pts_a")
def _pts_a(_compiler, _node):
    """``x in pts_a``: ``x`` ranges over ``'a``."""
    return Domain(TVar("a"))


@register_domain("pts_b")
def _pts_b(_compiler, _node):
    """``y in pts_b``: ``y`` ranges over ``'b``."""
    return Domain(TVar("b"))


NEW: list = []  # filled at the end of the file


# Subspaces.

@theorem(theory="polish_spaces")
def is_metric_space_submetric(m: "'a metric", s: Set[a]):
    show(is_metric_space(Pair(s & mspace(m), mdist(m))))
    t = s & mspace(m)
    for x in a:
        for y in a:
            if x in t and y in t:
                c1x: x in t = auto
                c1y: y in t = auto
                c1xm: x in mspace(m) = by(blast, c1x)
                c1ym: y in mspace(m) = by(blast, c1y)
                c1: 0 <= mdist(m, Pair(x, y)) = L.mdist_pos_le
    for x in a:
        for y in a:
            if x in t and y in t:
                c2x: x in t = auto
                c2y: y in t = auto
                c2xm: x in mspace(m) = by(blast, c2x)
                c2ym: y in mspace(m) = by(blast, c2y)
                c2: (mdist(m, Pair(x, y)) == 0) == (x == y) = L.mdist_eq_0
    for x in a:
        for y in a:
            if x in t and y in t:
                c3x: x in t = auto
                c3y: y in t = auto
                c3xm: x in mspace(m) = by(blast, c3x)
                c3ym: y in mspace(m) = by(blast, c3y)
                c3: mdist(m, Pair(x, y)) == mdist(m, Pair(y, x)) = L.mdist_sym
    for x in a:
        for y in a:
            for z in a:
                if x in t and y in t and z in t:
                    xt2: x in t = auto
                    yt2: y in t = auto
                    zt2: z in t = auto
                    xm2: x in mspace(m) = by(blast, xt2)
                    ym2: y in mspace(m) = by(blast, yt2)
                    zm2: z in mspace(m) = by(blast, zt2)
                    c4: mdist(m, Pair(x, z)) <= mdist(m, Pair(x, y)) + mdist(m, Pair(y, z)) = L.mdist_triangle
    p1: all(all(implies(x in t and y in t, 0 <= mdist(m, Pair(x, y))) for y in a) for x in a) = auto
    p2: all(all(implies(x in t and y in t, (mdist(m, Pair(x, y)) == 0) == (x == y)) for y in a) for x in a) = auto
    p3: all(all(implies(x in t and y in t, mdist(m, Pair(x, y)) == mdist(m, Pair(y, x))) for y in a) for x in a) = auto
    p4: all(all(all(implies(x in t and y in t and z in t, mdist(m, Pair(x, z)) <= mdist(m, Pair(x, y)) + mdist(m, Pair(y, z))) for z in a) for y in a) for x in a) = auto
    return by(L.is_metric_space_def_1, p1, p2, p3, p4)


@theorem(theory="polish_spaces")
def mspace_submetric(m: "'a metric", s: Set[a]):
    show(mspace(submetric(m, s)) == s & mspace(m))
    i: is_metric_space(Pair(s & mspace(m), mdist(m))) = L.is_metric_space_submetric
    e: submetric(m, s) == mk_metric(Pair(s & mspace(m), mdist(m))) = L.submetric_def
    k: mspace(mk_metric(Pair(s & mspace(m), mdist(m)))) == s & mspace(m) = L.mspace_mk_metric(i)
    return by(e, k)


@theorem(theory="polish_spaces")
def mdist_submetric(m: "'a metric", s: Set[a]):
    show(mdist(submetric(m, s)) == mdist(m))
    i: is_metric_space(Pair(s & mspace(m), mdist(m))) = L.is_metric_space_submetric
    e: submetric(m, s) == mk_metric(Pair(s & mspace(m), mdist(m))) = L.submetric_def
    k: mdist(mk_metric(Pair(s & mspace(m), mdist(m)))) == mdist(m) = L.mdist_mk_metric(i)
    return by(e, k)


@theorem(theory="polish_spaces")
def in_mball_submetric(m: "'a metric", s: Set[a], x: a, y: a, r: real):
    show((y in mball(submetric(m, s), Pair(x, r))) == (x in s and y in s and y in mball(m, Pair(x, r))))
    i1: (y in mball(submetric(m, s), Pair(x, r))) == (x in mspace(submetric(m, s)) and y in mspace(submetric(m, s)) and mdist(submetric(m, s), Pair(x, y)) < r) = L.in_mball
    i2: (y in mball(m, Pair(x, r))) == (x in mspace(m) and y in mspace(m) and mdist(m, Pair(x, y)) < r) = L.in_mball
    sp: mspace(submetric(m, s)) == s & mspace(m) = L.mspace_submetric
    dd: mdist(submetric(m, s)) == mdist(m) = L.mdist_submetric
    xi: (x in s & mspace(m)) == (x in s and x in mspace(m)) = L.member_inter_iff
    yi: (y in s & mspace(m)) == (y in s and y in mspace(m)) = L.member_inter_iff
    return by(auto, i1, i2, sp, dd, xi, yi)


@theorem(theory="polish_spaces")
def mtopology_submetric(m: "'a metric", s: Set[a]):
    show(mtopology(submetric(m, s)) == subtopology(mtopology(m), s))
    k = submetric(m, s)
    sp: mspace(k) == s & mspace(m) = L.mspace_submetric
    for u in polish_sets:
        if open_in(mtopology(k), u):
            ou: open_in(mtopology(k), u) = auto
            d: u <= mspace(k) and all(implies(x in u, any(0 < r and mball(k, Pair(x, r)) <= u for r in real)) for x in a) = by(L.open_in_mtopology, ou)
            d1: u <= mspace(k) = auto
            d2: all(implies(x in u, any(0 < r and mball(k, Pair(x, r)) <= u for r in real)) for x in a) = auto
            T = {y for y in a if any(any(x in u and 0 < r and mball(k, Pair(x, r)) <= u and y in mball(m, Pair(x, r)) for r in real) for x in a)}
            for y in a:
                if y in T:
                    mem: (y in T) == any(any(x in u and 0 < r and mball(k, Pair(x, r)) <= u and y in mball(m, Pair(x, r)) for r in real) for x in a) = L.member_collect
                    ex: any(any(x in u and 0 < r and mball(k, Pair(x, r)) <= u and y in mball(m, Pair(x, r)) for r in real) for x in a) = auto
                    x, hx = choose(ex)
                    r, hr = choose(hx)
                    xu: x in u = auto
                    r0: 0 < r = auto
                    bu: mball(k, Pair(x, r)) <= u = auto
                    yb: y in mball(m, Pair(x, r)) = auto
                    ob: open_in(mtopology(m), mball(m, Pair(x, r))) = L.open_in_mball
                    od: mball(m, Pair(x, r)) <= mspace(m) and all(implies(z in mball(m, Pair(x, r)), any(0 < q and mball(m, Pair(z, q)) <= mball(m, Pair(x, r)) for q in real)) for z in a) = by(L.open_in_mtopology, ob)
                    od2: all(implies(z in mball(m, Pair(x, r)), any(0 < q and mball(m, Pair(z, q)) <= mball(m, Pair(x, r)) for q in real)) for z in a) = auto
                    od1: mball(m, Pair(x, r)) <= mspace(m) = auto
                    ym: y in mspace(m) = by(blast, od1, yb)
                    ex2: any(0 < q and mball(m, Pair(y, q)) <= mball(m, Pair(x, r)) for q in real) = od2(y)
                    q, hq = choose(ex2)
                    q0: 0 < q = auto
                    bq: mball(m, Pair(y, q)) <= mball(m, Pair(x, r)) = auto
                    for z in a:
                        if z in mball(m, Pair(y, q)):
                            zq: z in mball(m, Pair(y, q)) = auto
                            zb: z in mball(m, Pair(x, r)) = by(blast, bq, zq)
                            z1: any(x in u and 0 < r and mball(k, Pair(x, r)) <= u and z in mball(m, Pair(x, r)) for r in real) = by(witness=r)
                            z2: any(any(x in u and 0 < r and mball(k, Pair(x, r)) <= u and z in mball(m, Pair(x, r)) for r in real) for x in a) = by(witness=x)
                            zT: z in T = L.member_collect
                    bT: mball(m, Pair(y, q)) <= T = L.subset_def
                    both: 0 < q and mball(m, Pair(y, q)) <= T = auto
                    g: any(0 < e and mball(m, Pair(y, e)) <= T for e in real) = by(witness=q)
                    res: y in mspace(m) and any(0 < e and mball(m, Pair(y, e)) <= T for e in real) = L.conjI
            for y in a:
                if y in T:
                    h1: y in mspace(m) and any(0 < e and mball(m, Pair(y, e)) <= T for e in real) = auto
                    u1: y in mspace(m) = auto
            T1: T <= mspace(m) = L.subset_def
            for y in a:
                if y in T:
                    h2: y in mspace(m) and any(0 < e and mball(m, Pair(y, e)) <= T for e in real) = auto
                    u2: any(0 < e and mball(m, Pair(y, e)) <= T for e in real) = auto
            TT: T <= mspace(m) and all(implies(y in T, any(0 < e and mball(m, Pair(y, e)) <= T for e in real)) for y in a) = L.conjI
            oT: open_in(mtopology(m), T) = by(L.open_in_mtopology, TT)
            for y in a:
                if y in u:
                    yu0: y in u = auto
                    yk: y in mspace(k) = by(blast, d1, yu0)
                    yk2: y in s & mspace(m) = by(sp, yk)
                    ys: y in s = by(blast, yk2)
                    ym: y in mspace(m) = by(blast, yk2)
                    ex: any(0 < r and mball(k, Pair(y, r)) <= u for r in real) = d2(y)
                    r, hr = choose(ex)
                    r0: 0 < r = auto
                    bu: mball(k, Pair(y, r)) <= u = auto
                    z: (mdist(m, Pair(y, y)) == 0) == (y == y) = L.mdist_eq_0
                    rf: y == y = auto
                    z0: mdist(m, Pair(y, y)) == 0 = auto
                    lt: mdist(m, Pair(y, y)) < r = by(linarith, z0, r0)
                    ib: (y in mball(m, Pair(y, r))) == (y in mspace(m) and y in mspace(m) and mdist(m, Pair(y, y)) < r) = L.in_mball
                    yb: y in mball(m, Pair(y, r)) = by(auto, ib, ym, lt)
                    y1: any(y in u and 0 < q and mball(k, Pair(y, q)) <= u and y in mball(m, Pair(y, q)) for q in real) = by(witness=r)
                    y2: any(any(x in u and 0 < q and mball(k, Pair(x, q)) <= u and y in mball(m, Pair(x, q)) for q in real) for x in a) = by(witness=y)
                    yT: y in T = L.member_collect
                    r2: y in T & s = by(blast, yT, ys)
                if y in T & s:
                    yT2: y in T = by(blast)
                    ys2: y in s = by(blast)
                    mem: (y in T) == any(any(x in u and 0 < r and mball(k, Pair(x, r)) <= u and y in mball(m, Pair(x, r)) for r in real) for x in a) = L.member_collect
                    ex: any(any(x in u and 0 < r and mball(k, Pair(x, r)) <= u and y in mball(m, Pair(x, r)) for r in real) for x in a) = auto
                    x, hx = choose(ex)
                    r, hr = choose(hx)
                    xu: x in u = auto
                    bu: mball(k, Pair(x, r)) <= u = auto
                    yb: y in mball(m, Pair(x, r)) = auto
                    xk: x in mspace(k) = by(blast, d1, xu)
                    xk2: x in s & mspace(m) = by(sp, xk)
                    xs: x in s = by(blast, xk2)
                    inb: (y in mball(k, Pair(x, r))) == (x in s and y in s and y in mball(m, Pair(x, r))) = L.in_mball_submetric
                    ybk: y in mball(k, Pair(x, r)) = by(auto, inb, xs, ys2, yb)
                    r3: y in u = by(blast, bu, ybk)
                iff: (y in u) == (y in T & s) = auto
            eq: u == T & s = L.member_ext
            both: open_in(mtopology(m), T) and u == T & s = auto
            w: any(open_in(mtopology(m), t) and u == t & s for t in polish_sets) = by(witness=T)
            res: open_in(subtopology(mtopology(m), s), u) = by(L.open_in_subtopology, w)
        if open_in(subtopology(mtopology(m), s), u):
            h: open_in(subtopology(mtopology(m), s), u) = auto
            ex: any(open_in(mtopology(m), t) and u == t & s for t in polish_sets) = by(L.open_in_subtopology, h)
            t, ht = choose(ex)
            ot: open_in(mtopology(m), t) = auto
            eq: u == t & s = auto
            d: t <= mspace(m) and all(implies(x in t, any(0 < r and mball(m, Pair(x, r)) <= t for r in real)) for x in a) = by(L.open_in_mtopology, ot)
            d1: t <= mspace(m) = auto
            d2: all(implies(x in t, any(0 < r and mball(m, Pair(x, r)) <= t for r in real)) for x in a) = auto
            for x in a:
                if x in u:
                    xt: x in t & s = by(eq)
                    xt1: x in t = by(blast, xt)
                    xs: x in s = by(blast, xt)
                    xm: x in mspace(m) = by(blast, d1, xt1)
                    xk2: x in s & mspace(m) = by(blast, xs, xm)
                    xk: x in mspace(k) = by(sp, xk2)
            sub: u <= mspace(k) = L.subset_def
            for x in a:
                if x in u:
                    xt: x in t & s = by(eq)
                    xt1: x in t = by(blast, xt)
                    xs: x in s = by(blast, xt)
                    ex2: any(0 < r and mball(m, Pair(x, r)) <= t for r in real) = d2(x)
                    r, hr = choose(ex2)
                    r0: 0 < r = auto
                    bt: mball(m, Pair(x, r)) <= t = auto
                    for y in a:
                        if y in mball(k, Pair(x, r)):
                            inb: (y in mball(k, Pair(x, r))) == (x in s and y in s and y in mball(m, Pair(x, r))) = L.in_mball_submetric
                            yall: x in s and y in s and y in mball(m, Pair(x, r)) = auto
                            ys: y in s = auto
                            yb: y in mball(m, Pair(x, r)) = auto
                            yt: y in t = by(blast, bt, yb)
                            yts: y in t & s = by(blast, yt, ys)
                            yu: y in u = by(eq, yts)
                    bu: mball(k, Pair(x, r)) <= u = L.subset_def
                    both: 0 < r and mball(k, Pair(x, r)) <= u = auto
                    g: any(0 < q and mball(k, Pair(x, q)) <= u for q in real) = by(witness=r)
            all2: u <= mspace(k) and all(implies(x in u, any(0 < q and mball(k, Pair(x, q)) <= u for q in real)) for x in a) = L.conjI
            res2: open_in(mtopology(k), u) = by(L.open_in_mtopology, all2)
        same: open_in(mtopology(k), u) == open_in(subtopology(mtopology(m), s), u) = auto
    return by(L.topology_eq, same)


# Basic facts used all through.

@theorem(theory="polish_spaces")
def polish_mdist_refl(m: "'a metric", x: a):
    given(hx=x in mspace(m))
    show(mdist(m, Pair(x, x)) == 0)
    z: (mdist(m, Pair(x, x)) == 0) == (x == x) = L.mdist_eq_0
    rf: x == x = auto
    return by(auto, z, rf)


@theorem(theory="polish_spaces")
def polish_centre_in_mball(m: "'a metric", x: a, r: real):
    given(hx=x in mspace(m), hr=0 < r)
    show(x in mball(m, Pair(x, r)))
    z: mdist(m, Pair(x, x)) == 0 = L.polish_mdist_refl
    lt: mdist(m, Pair(x, x)) < r = by(linarith, z, hr)
    ib: (x in mball(m, Pair(x, r))) == (x in mspace(m) and x in mspace(m) and mdist(m, Pair(x, x)) < r) = L.in_mball
    return by(auto, ib, hx, lt)


@theorem(theory="polish_spaces")
def polish_limitin_seq(m: "'a metric", u: Fn[nat, a], l: a):
    show(limitin(mtopology(m), u, l, sequentially) == (l in mspace(m) and all(implies(0 < e, any(all(implies(N <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) for n in nat) for N in nat)) for e in real)))
    lm: limitin(mtopology(m), u, l, sequentially) == (l in mspace(m) and all(implies(0 < e, eventually(lambda n: u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e, sequentially)) for e in real)) = L.limitin_metric
    for e in real:
        es: eventually(lambda n: u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e, sequentially) == any(all(implies(N <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) for n in nat) for N in nat) = L.eventually_sequentially
    if limitin(mtopology(m), u, l, sequentially):
        h: limitin(mtopology(m), u, l, sequentially) = auto
        d: l in mspace(m) and all(implies(0 < e, eventually(lambda n: u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e, sequentially)) for e in real) = by(lm, h)
        d1: l in mspace(m) = auto
        d2: all(implies(0 < e, eventually(lambda n: u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e, sequentially)) for e in real) = auto
        for e in real:
            if 0 < e:
                ev: eventually(lambda n: u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e, sequentially) = d2(e)
                w: any(all(implies(N <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) for n in nat) for N in nat) = by(es, ev)
        g: l in mspace(m) and all(implies(0 < e, any(all(implies(N <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) for n in nat) for N in nat)) for e in real) = L.conjI
    if l in mspace(m) and all(implies(0 < e, any(all(implies(N <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) for n in nat) for N in nat)) for e in real):
        k1: l in mspace(m) = auto
        k2: all(implies(0 < e, any(all(implies(N <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) for n in nat) for N in nat)) for e in real) = auto
        for e in real:
            if 0 < e:
                w2: any(all(implies(N <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) for n in nat) for N in nat) = k2(e)
                ev2: eventually(lambda n: u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e, sequentially) = by(es, w2)
        g2: l in mspace(m) and all(implies(0 < e, eventually(lambda n: u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e, sequentially)) for e in real) = L.conjI
        g3: limitin(mtopology(m), u, l, sequentially) = by(lm, g2)
    return auto


@theorem(theory="polish_spaces")
def polish_le_max_left(x: real, y: real):
    show(x <= max(x, y))
    lm: (x <= max(x, y)) == (x <= x or x <= y) = L.real_le_max
    r: x <= x = linarith
    return by(auto, lm, r)


@theorem(theory="polish_spaces")
def polish_le_max_right(x: real, y: real):
    show(y <= max(x, y))
    lm: (y <= max(x, y)) == (y <= x or y <= y) = L.real_le_max
    r: y <= y = linarith
    return by(auto, lm, r)


@theorem(theory="polish_spaces")
def polish_pair_split(p: "('a, 'b) prod", q: "('a, 'b) prod"):
    show((p == q) == (pair_fst(p) == pair_fst(q) and pair_snd(p) == pair_snd(q)))
    if pair_fst(p) == pair_fst(q) and pair_snd(p) == pair_snd(q):
        f1: pair_fst(p) == pair_fst(q) = auto
        f2: pair_snd(p) == pair_snd(q) = auto
        r: p == q = chain((p == Pair(pair_fst(p), pair_snd(p)), L.pair_eta), (... == Pair(pair_fst(q), pair_snd(q)), (f1, f2)), (... == q, L.pair_eta))
    return auto


@theorem(theory="polish_spaces")
def polish_max_triangle(p: real, q: real, r: real, s: real, t: real, u: real):
    given(h1=p <= r + t, h2=q <= s + u)
    show(max(p, q) <= max(r, s) + max(t, u))
    l1: r <= max(r, s) = L.polish_le_max_left
    l2: s <= max(r, s) = L.polish_le_max_right
    l3: t <= max(t, u) = L.polish_le_max_left
    l4: u <= max(t, u) = L.polish_le_max_right
    v1: p <= max(r, s) + max(t, u) = by(linarith, h1, l1, l3)
    v2: q <= max(r, s) + max(t, u) = by(linarith, h2, l2, l4)
    ml: (max(p, q) <= max(r, s) + max(t, u)) == (p <= max(r, s) + max(t, u) and q <= max(r, s) + max(t, u)) = L.real_max_le
    return by(auto, ml, v1, v2)


@theorem(theory="polish_spaces")
def polish_max_zero(p: real, q: real):
    given(hp=0 <= p, hq=0 <= q)
    show((max(p, q) == 0) == (p == 0 and q == 0))
    if max(p, q) == 0:
        l1: p <= max(p, q) = L.polish_le_max_left
        l2: q <= max(p, q) = L.polish_le_max_right
        h: max(p, q) == 0 = auto
        v1: p == 0 = by(linarith, l1, h, hp)
        v2: q == 0 = by(linarith, l2, h, hq)
        r1: p == 0 and q == 0 = L.conjI
    if p == 0 and q == 0:
        w1: p == 0 = auto
        w2: q == 0 = auto
        le: p <= q = by(linarith, w1, w2)
        m1: max(p, q) == q = L.real_max_eq_right
        r2: max(p, q) == 0 = by(linarith, m1, w2)
    return auto


# Products.

@theorem(theory="polish_spaces")
def is_metric_space_prod_metric(m: "'a metric", k: "'b metric"):
    show(is_metric_space(Pair({p for p in prod_points if pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)}, Fn["(('a, 'b) prod, ('a, 'b) prod) prod", real](lambda q: max(mdist(m, Pair(pair_fst(pair_fst(q)), pair_fst(pair_snd(q)))), mdist(k, Pair(pair_snd(pair_fst(q)), pair_snd(pair_snd(q)))))))))
    t = {p for p in prod_points if pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)}
    d = Fn["(('a, 'b) prod, ('a, 'b) prod) prod", real](lambda q: max(mdist(m, Pair(pair_fst(pair_fst(q)), pair_fst(pair_snd(q)))), mdist(k, Pair(pair_snd(pair_fst(q)), pair_snd(pair_snd(q))))))
    for p in prod_points:
        mem: (p in t) == (pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)) = L.member_collect
    for x in prod_points:
        for y in prod_points:
            if x in t and y in t:
                xt: x in t = auto
                xb: pair_fst(x) in mspace(m) and pair_snd(x) in mspace(k) = by(mem, xt)
                x1: pair_fst(x) in mspace(m) = auto
                x2: pair_snd(x) in mspace(k) = auto
                yt: y in t = auto
                yb: pair_fst(y) in mspace(m) and pair_snd(y) in mspace(k) = by(mem, yt)
                y1: pair_fst(y) in mspace(m) = auto
                y2: pair_snd(y) in mspace(k) = auto
                e1: d(Pair(x, y)) == max(mdist(m, Pair(pair_fst(x), pair_fst(y))), mdist(k, Pair(pair_snd(x), pair_snd(y)))) = by((L.pair_fst_def_1, L.pair_snd_def_1))
                c1: 0 <= mdist(m, Pair(pair_fst(x), pair_fst(y))) = L.mdist_pos_le
                l1: mdist(m, Pair(pair_fst(x), pair_fst(y))) <= max(mdist(m, Pair(pair_fst(x), pair_fst(y))), mdist(k, Pair(pair_snd(x), pair_snd(y)))) = L.polish_le_max_left
                q1: 0 <= d(Pair(x, y)) = by(linarith, e1, c1, l1)
    for x in prod_points:
        for y in prod_points:
            if x in t and y in t:
                xt: x in t = auto
                xb: pair_fst(x) in mspace(m) and pair_snd(x) in mspace(k) = by(mem, xt)
                x1: pair_fst(x) in mspace(m) = auto
                x2: pair_snd(x) in mspace(k) = auto
                yt: y in t = auto
                yb: pair_fst(y) in mspace(m) and pair_snd(y) in mspace(k) = by(mem, yt)
                y1: pair_fst(y) in mspace(m) = auto
                y2: pair_snd(y) in mspace(k) = auto
                e2: d(Pair(x, y)) == max(mdist(m, Pair(pair_fst(x), pair_fst(y))), mdist(k, Pair(pair_snd(x), pair_snd(y)))) = by((L.pair_fst_def_1, L.pair_snd_def_1))
                z1: (mdist(m, Pair(pair_fst(x), pair_fst(y))) == 0) == (pair_fst(x) == pair_fst(y)) = L.mdist_eq_0
                z2: (mdist(k, Pair(pair_snd(x), pair_snd(y))) == 0) == (pair_snd(x) == pair_snd(y)) = L.mdist_eq_0
                n1: 0 <= mdist(m, Pair(pair_fst(x), pair_fst(y))) = L.mdist_pos_le
                n2: 0 <= mdist(k, Pair(pair_snd(x), pair_snd(y))) = L.mdist_pos_le
                mz: (max(mdist(m, Pair(pair_fst(x), pair_fst(y))), mdist(k, Pair(pair_snd(x), pair_snd(y)))) == 0) == (mdist(m, Pair(pair_fst(x), pair_fst(y))) == 0 and mdist(k, Pair(pair_snd(x), pair_snd(y))) == 0) = L.polish_max_zero
                pe: (x == y) == (pair_fst(x) == pair_fst(y) and pair_snd(x) == pair_snd(y)) = L.polish_pair_split
                if d(Pair(x, y)) == 0:
                    h0: d(Pair(x, y)) == 0 = auto
                    a0: max(mdist(m, Pair(pair_fst(x), pair_fst(y))), mdist(k, Pair(pair_snd(x), pair_snd(y)))) == 0 = by(linarith, e2, h0)
                    b0: mdist(m, Pair(pair_fst(x), pair_fst(y))) == 0 and mdist(k, Pair(pair_snd(x), pair_snd(y))) == 0 = by(auto, mz, a0)
                    f1: pair_fst(x) == pair_fst(y) = by(auto, b0, z1)
                    f2: pair_snd(x) == pair_snd(y) = by(auto, b0, z2)
                    xy: x == y = by(auto, pe, f1, f2)
                if x == y:
                    g0: pair_fst(x) == pair_fst(y) and pair_snd(x) == pair_snd(y) = by(auto, pe)
                    g1: pair_fst(x) == pair_fst(y) = auto
                    g2: pair_snd(x) == pair_snd(y) = auto
                    a3: mdist(m, Pair(pair_fst(x), pair_fst(y))) == 0 = by(auto, g1, z1)
                    a4: mdist(k, Pair(pair_snd(x), pair_snd(y))) == 0 = by(auto, g2, z2)
                    m1: max(mdist(m, Pair(pair_fst(x), pair_fst(y))), mdist(k, Pair(pair_snd(x), pair_snd(y)))) == 0 = by(auto, mz, a3, a4)
                    d0: d(Pair(x, y)) == 0 = by(linarith, m1, e2)
                q2: (d(Pair(x, y)) == 0) == (x == y) = auto
    for x in prod_points:
        for y in prod_points:
            if x in t and y in t:
                xt: x in t = auto
                xb: pair_fst(x) in mspace(m) and pair_snd(x) in mspace(k) = by(mem, xt)
                x1: pair_fst(x) in mspace(m) = auto
                x2: pair_snd(x) in mspace(k) = auto
                yt: y in t = auto
                yb: pair_fst(y) in mspace(m) and pair_snd(y) in mspace(k) = by(mem, yt)
                y1: pair_fst(y) in mspace(m) = auto
                y2: pair_snd(y) in mspace(k) = auto
                e3: d(Pair(x, y)) == max(mdist(m, Pair(pair_fst(x), pair_fst(y))), mdist(k, Pair(pair_snd(x), pair_snd(y)))) = by((L.pair_fst_def_1, L.pair_snd_def_1))
                e4: d(Pair(y, x)) == max(mdist(m, Pair(pair_fst(y), pair_fst(x))), mdist(k, Pair(pair_snd(y), pair_snd(x)))) = by((L.pair_fst_def_1, L.pair_snd_def_1))
                s1: mdist(m, Pair(pair_fst(x), pair_fst(y))) == mdist(m, Pair(pair_fst(y), pair_fst(x))) = L.mdist_sym
                s2: mdist(k, Pair(pair_snd(x), pair_snd(y))) == mdist(k, Pair(pair_snd(y), pair_snd(x))) = L.mdist_sym
                me: max(mdist(m, Pair(pair_fst(x), pair_fst(y))), mdist(k, Pair(pair_snd(x), pair_snd(y)))) == max(mdist(m, Pair(pair_fst(y), pair_fst(x))), mdist(k, Pair(pair_snd(y), pair_snd(x)))) = by((s1, s2))
                q3: d(Pair(x, y)) == d(Pair(y, x)) = by(linarith, e3, e4, me)
    for x in prod_points:
        for y in prod_points:
            for z in prod_points:
                if x in t and y in t and z in t:
                    xt: x in t = auto
                    xb: pair_fst(x) in mspace(m) and pair_snd(x) in mspace(k) = by(mem, xt)
                    x1: pair_fst(x) in mspace(m) = auto
                    x2: pair_snd(x) in mspace(k) = auto
                    yt: y in t = auto
                    yb: pair_fst(y) in mspace(m) and pair_snd(y) in mspace(k) = by(mem, yt)
                    y1: pair_fst(y) in mspace(m) = auto
                    y2: pair_snd(y) in mspace(k) = auto
                    zt: z in t = auto
                    zb: pair_fst(z) in mspace(m) and pair_snd(z) in mspace(k) = by(mem, zt)
                    z1: pair_fst(z) in mspace(m) = auto
                    z2: pair_snd(z) in mspace(k) = auto
                    e5: d(Pair(x, y)) == max(mdist(m, Pair(pair_fst(x), pair_fst(y))), mdist(k, Pair(pair_snd(x), pair_snd(y)))) = by((L.pair_fst_def_1, L.pair_snd_def_1))
                    e6: d(Pair(y, z)) == max(mdist(m, Pair(pair_fst(y), pair_fst(z))), mdist(k, Pair(pair_snd(y), pair_snd(z)))) = by((L.pair_fst_def_1, L.pair_snd_def_1))
                    e7: d(Pair(x, z)) == max(mdist(m, Pair(pair_fst(x), pair_fst(z))), mdist(k, Pair(pair_snd(x), pair_snd(z)))) = by((L.pair_fst_def_1, L.pair_snd_def_1))
                    t1: mdist(m, Pair(pair_fst(x), pair_fst(z))) <= mdist(m, Pair(pair_fst(x), pair_fst(y))) + mdist(m, Pair(pair_fst(y), pair_fst(z))) = L.mdist_triangle
                    t2: mdist(k, Pair(pair_snd(x), pair_snd(z))) <= mdist(k, Pair(pair_snd(x), pair_snd(y))) + mdist(k, Pair(pair_snd(y), pair_snd(z))) = L.mdist_triangle
                    v3: max(mdist(m, Pair(pair_fst(x), pair_fst(z))), mdist(k, Pair(pair_snd(x), pair_snd(z)))) <= max(mdist(m, Pair(pair_fst(x), pair_fst(y))), mdist(k, Pair(pair_snd(x), pair_snd(y)))) + max(mdist(m, Pair(pair_fst(y), pair_fst(z))), mdist(k, Pair(pair_snd(y), pair_snd(z)))) = L.polish_max_triangle
                    q4: d(Pair(x, z)) <= d(Pair(x, y)) + d(Pair(y, z)) = by(linarith, v3, e5, e6, e7)
    p1: all(all(implies(x in t and y in t, 0 <= d(Pair(x, y))) for y in prod_points) for x in prod_points) = auto
    p2: all(all(implies(x in t and y in t, (d(Pair(x, y)) == 0) == (x == y)) for y in prod_points) for x in prod_points) = auto
    p3: all(all(implies(x in t and y in t, d(Pair(x, y)) == d(Pair(y, x))) for y in prod_points) for x in prod_points) = auto
    p4: all(all(all(implies(x in t and y in t and z in t, d(Pair(x, z)) <= d(Pair(x, y)) + d(Pair(y, z))) for z in prod_points) for y in prod_points) for x in prod_points) = auto
    return by(L.is_metric_space_def_1, p1, p2, p3, p4)


@theorem(theory="polish_spaces")
def mspace_prod_metric(m: "'a metric", k: "'b metric"):
    show(mspace(prod_metric(m, k)) == {p for p in prod_points if pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)})
    i: is_metric_space(Pair({p for p in prod_points if pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)}, Fn["(('a, 'b) prod, ('a, 'b) prod) prod", real](lambda q: max(mdist(m, Pair(pair_fst(pair_fst(q)), pair_fst(pair_snd(q)))), mdist(k, Pair(pair_snd(pair_fst(q)), pair_snd(pair_snd(q)))))))) = L.is_metric_space_prod_metric
    e: prod_metric(m, k) == mk_metric(Pair({p for p in prod_points if pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)}, Fn["(('a, 'b) prod, ('a, 'b) prod) prod", real](lambda q: max(mdist(m, Pair(pair_fst(pair_fst(q)), pair_fst(pair_snd(q)))), mdist(k, Pair(pair_snd(pair_fst(q)), pair_snd(pair_snd(q)))))))) = L.prod_metric_def
    g: mspace(mk_metric(Pair({p for p in prod_points if pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)}, Fn["(('a, 'b) prod, ('a, 'b) prod) prod", real](lambda q: max(mdist(m, Pair(pair_fst(pair_fst(q)), pair_fst(pair_snd(q)))), mdist(k, Pair(pair_snd(pair_fst(q)), pair_snd(pair_snd(q))))))))) == {p for p in prod_points if pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)} = L.mspace_mk_metric(i)
    return by(e, g)


@theorem(theory="polish_spaces")
def polish_in_prod_mspace(m: "'a metric", k: "'b metric", p: "('a, 'b) prod"):
    show((p in mspace(prod_metric(m, k))) == (pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)))
    e: mspace(prod_metric(m, k)) == {p for p in prod_points if pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)} = L.mspace_prod_metric
    c: (p in {p for p in prod_points if pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)}) == (pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)) = L.member_collect
    return by(auto, e, c)


@theorem(theory="polish_spaces")
def mdist_prod_metric(m: "'a metric", k: "'b metric", x: "('a, 'b) prod", y: "('a, 'b) prod"):
    show(mdist(prod_metric(m, k), Pair(x, y)) == max(mdist(m, Pair(pair_fst(x), pair_fst(y))), mdist(k, Pair(pair_snd(x), pair_snd(y)))))
    i: is_metric_space(Pair({p for p in prod_points if pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)}, Fn["(('a, 'b) prod, ('a, 'b) prod) prod", real](lambda q: max(mdist(m, Pair(pair_fst(pair_fst(q)), pair_fst(pair_snd(q)))), mdist(k, Pair(pair_snd(pair_fst(q)), pair_snd(pair_snd(q)))))))) = L.is_metric_space_prod_metric
    e: prod_metric(m, k) == mk_metric(Pair({p for p in prod_points if pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)}, Fn["(('a, 'b) prod, ('a, 'b) prod) prod", real](lambda q: max(mdist(m, Pair(pair_fst(pair_fst(q)), pair_fst(pair_snd(q)))), mdist(k, Pair(pair_snd(pair_fst(q)), pair_snd(pair_snd(q)))))))) = L.prod_metric_def
    g: mdist(mk_metric(Pair({p for p in prod_points if pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)}, Fn["(('a, 'b) prod, ('a, 'b) prod) prod", real](lambda q: max(mdist(m, Pair(pair_fst(pair_fst(q)), pair_fst(pair_snd(q)))), mdist(k, Pair(pair_snd(pair_fst(q)), pair_snd(pair_snd(q))))))))) == Fn["(('a, 'b) prod, ('a, 'b) prod) prod", real](lambda q: max(mdist(m, Pair(pair_fst(pair_fst(q)), pair_fst(pair_snd(q)))), mdist(k, Pair(pair_snd(pair_fst(q)), pair_snd(pair_snd(q)))))) = L.mdist_mk_metric(i)
    d = Fn["(('a, 'b) prod, ('a, 'b) prod) prod", real](lambda q: max(mdist(m, Pair(pair_fst(pair_fst(q)), pair_fst(pair_snd(q)))), mdist(k, Pair(pair_snd(pair_fst(q)), pair_snd(pair_snd(q))))))
    a1: mdist(prod_metric(m, k), Pair(x, y)) == d(Pair(x, y)) = by(e, g)
    a2: d(Pair(x, y)) == max(mdist(m, Pair(pair_fst(x), pair_fst(y))), mdist(k, Pair(pair_snd(x), pair_snd(y)))) = by((L.pair_fst_def_1, L.pair_snd_def_1))
    return chain((mdist(prod_metric(m, k), Pair(x, y)) == d(Pair(x, y)), a1), (... == max(mdist(m, Pair(pair_fst(x), pair_fst(y))), mdist(k, Pair(pair_snd(x), pair_snd(y)))), a2))


@theorem(theory="polish_spaces")
def polish_in_prod_mball(m: "'a metric", k: "'b metric", p: "('a, 'b) prod", q: "('a, 'b) prod", r: real):
    show((q in mball(prod_metric(m, k), Pair(p, r))) == (pair_fst(q) in mball(m, Pair(pair_fst(p), r)) and pair_snd(q) in mball(k, Pair(pair_snd(p), r))))
    b0: (q in mball(prod_metric(m, k), Pair(p, r))) == (p in mspace(prod_metric(m, k)) and q in mspace(prod_metric(m, k)) and mdist(prod_metric(m, k), Pair(p, q)) < r) = L.in_mball
    b1: (pair_fst(q) in mball(m, Pair(pair_fst(p), r))) == (pair_fst(p) in mspace(m) and pair_fst(q) in mspace(m) and mdist(m, Pair(pair_fst(p), pair_fst(q))) < r) = L.in_mball
    b2: (pair_snd(q) in mball(k, Pair(pair_snd(p), r))) == (pair_snd(p) in mspace(k) and pair_snd(q) in mspace(k) and mdist(k, Pair(pair_snd(p), pair_snd(q))) < r) = L.in_mball
    s1: (p in mspace(prod_metric(m, k))) == (pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)) = L.polish_in_prod_mspace
    s2: (q in mspace(prod_metric(m, k))) == (pair_fst(q) in mspace(m) and pair_snd(q) in mspace(k)) = L.polish_in_prod_mspace
    dd: mdist(prod_metric(m, k), Pair(p, q)) == max(mdist(m, Pair(pair_fst(p), pair_fst(q))), mdist(k, Pair(pair_snd(p), pair_snd(q)))) = L.mdist_prod_metric
    ml: (max(mdist(m, Pair(pair_fst(p), pair_fst(q))), mdist(k, Pair(pair_snd(p), pair_snd(q)))) < r) == (mdist(m, Pair(pair_fst(p), pair_fst(q))) < r and mdist(k, Pair(pair_snd(p), pair_snd(q))) < r) = L.real_max_lt
    mm: (mdist(prod_metric(m, k), Pair(p, q)) < r) == (mdist(m, Pair(pair_fst(p), pair_fst(q))) < r and mdist(k, Pair(pair_snd(p), pair_snd(q))) < r) = by(dd, ml)
    return by(auto, b0, b1, b2, s1, s2, mm)


@theorem(theory="polish_spaces")
def mtopology_prod_metric(m: "'a metric", k: "'b metric"):
    show(mtopology(prod_metric(m, k)) == prod_topology(mtopology(m), mtopology(k)))
    pm = prod_metric(m, k)
    for w in prod_sets:
        if open_in(mtopology(pm), w):
            ow: open_in(mtopology(pm), w) = auto
            d: w <= mspace(pm) and all(implies(p in w, any(0 < r and mball(pm, Pair(p, r)) <= w for r in real)) for p in prod_points) = by(L.open_in_mtopology, ow)
            d1: w <= mspace(pm) = auto
            d2: all(implies(p in w, any(0 < r and mball(pm, Pair(p, r)) <= w for r in real)) for p in prod_points) = auto
            for p in prod_points:
                if p in w:
                    pw: p in w = auto
                    ps: p in mspace(pm) = by(L.subsetE, d1, pw)
                    pp: pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k) = by(L.polish_in_prod_mspace, ps)
                    p1: pair_fst(p) in mspace(m) = auto
                    p2: pair_snd(p) in mspace(k) = auto
                    ex: any(0 < r and mball(pm, Pair(p, r)) <= w for r in real) = d2(p)
                    r, hr = choose(ex)
                    r0: 0 < r = auto
                    bw: mball(pm, Pair(p, r)) <= w = auto
                    u1: open_in(mtopology(m), mball(m, Pair(pair_fst(p), r))) = L.open_in_mball
                    u2: open_in(mtopology(k), mball(k, Pair(pair_snd(p), r))) = L.open_in_mball
                    c1: pair_fst(p) in mball(m, Pair(pair_fst(p), r)) = L.polish_centre_in_mball
                    c2: pair_snd(p) in mball(k, Pair(pair_snd(p), r)) = L.polish_centre_in_mball
                    for q in prod_points:
                        if pair_fst(q) in mball(m, Pair(pair_fst(p), r)):
                            if pair_snd(q) in mball(k, Pair(pair_snd(p), r)):
                                h1: pair_fst(q) in mball(m, Pair(pair_fst(p), r)) = auto
                                h2: pair_snd(q) in mball(k, Pair(pair_snd(p), r)) = auto
                                h3: pair_fst(q) in mball(m, Pair(pair_fst(p), r)) and pair_snd(q) in mball(k, Pair(pair_snd(p), r)) = L.conjI
                                h4: q in mball(pm, Pair(p, r)) = by(L.polish_in_prod_mball, h3)
                                h5: q in w = by(L.subsetE, bw, h4)
                    c3: all(implies(pair_fst(q) in mball(m, Pair(pair_fst(p), r)), implies(pair_snd(q) in mball(k, Pair(pair_snd(p), r)), q in w)) for q in prod_points) = auto
                    all1: open_in(mtopology(m), mball(m, Pair(pair_fst(p), r))) and open_in(mtopology(k), mball(k, Pair(pair_snd(p), r))) and pair_fst(p) in mball(m, Pair(pair_fst(p), r)) and pair_snd(p) in mball(k, Pair(pair_snd(p), r)) and all(implies(pair_fst(q) in mball(m, Pair(pair_fst(p), r)), implies(pair_snd(q) in mball(k, Pair(pair_snd(p), r)), q in w)) for q in prod_points) = auto
                    g1: any(open_in(mtopology(m), mball(m, Pair(pair_fst(p), r))) and open_in(mtopology(k), v) and pair_fst(p) in mball(m, Pair(pair_fst(p), r)) and pair_snd(p) in v and all(implies(pair_fst(q) in mball(m, Pair(pair_fst(p), r)), implies(pair_snd(q) in v, q in w)) for q in prod_points) for v in polish_sets_b) = by(witness=mball(k, Pair(pair_snd(p), r)))
                    g2: any(any(open_in(mtopology(m), u) and open_in(mtopology(k), v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) for q in prod_points) for v in polish_sets_b) for u in polish_sets) = by(witness=mball(m, Pair(pair_fst(p), r)))
            res: open_in(prod_topology(mtopology(m), mtopology(k)), w) = L.open_in_prod_topology
        if open_in(prod_topology(mtopology(m), mtopology(k)), w):
            h: open_in(prod_topology(mtopology(m), mtopology(k)), w) = auto
            hd: all(implies(p in w, any(any(open_in(mtopology(m), u) and open_in(mtopology(k), v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) for q in prod_points) for v in polish_sets_b) for u in polish_sets)) for p in prod_points) = by(L.open_in_prod_topology, h)
            for p in prod_points:
                if p in w:
                    pw: p in w = auto
                    ex: any(any(open_in(mtopology(m), u) and open_in(mtopology(k), v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) for q in prod_points) for v in polish_sets_b) for u in polish_sets) = hd(p)
                    u, hu = choose(ex)
                    v, hv = choose(hu)
                    ou: open_in(mtopology(m), u) = auto
                    ov: open_in(mtopology(k), v) = auto
                    pu: pair_fst(p) in u = auto
                    pv: pair_snd(p) in v = auto
                    cl: all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) for q in prod_points) = auto
                    du: u <= mspace(m) and all(implies(x in u, any(0 < r and mball(m, Pair(x, r)) <= u for r in real)) for x in pts_a) = by(L.open_in_mtopology, ou)
                    dv: v <= mspace(k) and all(implies(y in v, any(0 < r and mball(k, Pair(y, r)) <= v for r in real)) for y in pts_b) = by(L.open_in_mtopology, ov)
                    du1: u <= mspace(m) = auto
                    du2: all(implies(x in u, any(0 < r and mball(m, Pair(x, r)) <= u for r in real)) for x in pts_a) = auto
                    dv1: v <= mspace(k) = auto
                    dv2: all(implies(y in v, any(0 < r and mball(k, Pair(y, r)) <= v for r in real)) for y in pts_b) = auto
                    p1: pair_fst(p) in mspace(m) = by(L.subsetE, du1, pu)
                    p2: pair_snd(p) in mspace(k) = by(L.subsetE, dv1, pv)
                    pp: pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k) = L.conjI
                    ps: p in mspace(pm) = by(L.polish_in_prod_mspace, pp)
                    ex1: any(0 < r and mball(m, Pair(pair_fst(p), r)) <= u for r in real) = du2(pair_fst(p))
                    ex2: any(0 < r and mball(k, Pair(pair_snd(p), r)) <= v for r in real) = dv2(pair_snd(p))
                    r, hr = choose(ex1)
                    s, hs = choose(ex2)
                    r0: 0 < r = auto
                    s0: 0 < s = auto
                    bu: mball(m, Pair(pair_fst(p), r)) <= u = auto
                    bv: mball(k, Pair(pair_snd(p), s)) <= v = auto
                    t0: 0 < min(r, s) = by(linarith, r0, s0)
                    lr: min(r, s) <= r = linarith
                    ls: min(r, s) <= s = linarith
                    for q in prod_points:
                        if q in mball(pm, Pair(p, min(r, s))):
                            qb: q in mball(pm, Pair(p, min(r, s))) = auto
                            bb: pair_fst(q) in mball(m, Pair(pair_fst(p), min(r, s))) and pair_snd(q) in mball(k, Pair(pair_snd(p), min(r, s))) = by(L.polish_in_prod_mball, qb)
                            q1: pair_fst(q) in mball(m, Pair(pair_fst(p), min(r, s))) = auto
                            q2: pair_snd(q) in mball(k, Pair(pair_snd(p), min(r, s))) = auto
                            m1: mball(m, Pair(pair_fst(p), min(r, s))) <= mball(m, Pair(pair_fst(p), r)) = L.mball_mono
                            m2: mball(k, Pair(pair_snd(p), min(r, s))) <= mball(k, Pair(pair_snd(p), s)) = L.mball_mono
                            q3: pair_fst(q) in mball(m, Pair(pair_fst(p), r)) = by(L.subsetE, m1, q1)
                            q4: pair_snd(q) in mball(k, Pair(pair_snd(p), s)) = by(L.subsetE, m2, q2)
                            q5: pair_fst(q) in u = by(L.subsetE, bu, q3)
                            q6: pair_snd(q) in v = by(L.subsetE, bv, q4)
                            i1: implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) = cl(q)
                            q7: q in w = by(i1, q5, q6)
                    bw: mball(pm, Pair(p, min(r, s))) <= w = L.subsetI
                    both: 0 < min(r, s) and mball(pm, Pair(p, min(r, s))) <= w = auto
                    g: any(0 < e and mball(pm, Pair(p, e)) <= w for e in real) = by(witness=min(r, s))
                    ps2: p in mspace(pm) = auto
                    g2: p in mspace(pm) and any(0 < e and mball(pm, Pair(p, e)) <= w for e in real) = L.conjI
            for p in prod_points:
                if p in w:
                    z1: p in mspace(pm) and any(0 < e and mball(pm, Pair(p, e)) <= w for e in real) = auto
                    z2: p in mspace(pm) = auto
            T1: w <= mspace(pm) = L.subsetI
            for p in prod_points:
                if p in w:
                    z3: p in mspace(pm) and any(0 < e and mball(pm, Pair(p, e)) <= w for e in real) = auto
                    z4: any(0 < e and mball(pm, Pair(p, e)) <= w for e in real) = auto
            all2: w <= mspace(pm) and all(implies(p in w, any(0 < e and mball(pm, Pair(p, e)) <= w for e in real)) for p in prod_points) = L.conjI
            res2: open_in(mtopology(pm), w) = by(L.open_in_mtopology, all2)
        same: open_in(mtopology(pm), w) == open_in(prod_topology(mtopology(m), mtopology(k)), w) = auto
    return by(L.topology_eq, same)

NEW += [
    ('polish_rec', {'name': 'is_metric_space_submetric', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set"}, 'prop': 'is_metric_space (Pair (s ∩ mspace m) (mdist m))'}),
    ('is_metric_space_submetric', {'name': 'mspace_submetric', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set"}, 'prop': 'mspace (submetric m s) = s ∩ mspace m'}),
    ('mspace_submetric', {'name': 'mdist_submetric', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set"}, 'prop': 'mdist (submetric m s) = mdist m'}),
    ('mdist_submetric', {'name': 'in_mball_submetric', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set", 'x': "'a", 'y': "'a", 'r': 'real'}, 'prop': 'y ∈ mball (submetric m s) (Pair x r) ⟷ x ∈ s ∧ y ∈ s ∧ y ∈ mball m (Pair x r)'}),
    ('in_mball_submetric', {'name': 'mtopology_submetric', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set"}, 'prop': 'mtopology (submetric m s) = subtopology (mtopology m) s'}),
    ('mtopology_submetric', {'name': 'polish_mdist_refl', 'ty': 'thm', 'vars': {'m': "'a metric", 'x': "'a"}, 'prop': 'x ∈ mspace m ⟶ mdist m (Pair x x) = 0'}),
    ('polish_mdist_refl', {'name': 'polish_centre_in_mball', 'ty': 'thm', 'vars': {'m': "'a metric", 'x': "'a", 'r': 'real'}, 'prop': 'x ∈ mspace m ⟶ 0 < r ⟶ x ∈ mball m (Pair x r)'}),
    ('polish_centre_in_mball', {'name': 'polish_limitin_seq', 'ty': 'thm', 'vars': {'m': "'a metric", 'u': "nat ⇒ 'a", 'l': "'a"}, 'prop': ['limitin (mtopology m) u l sequentially ⟷ ', 'l ∈ mspace m ∧ ', '(∀e. 0 < e ⟶ (∃N. ∀n. N ≤ n ⟶ u n ∈ mspace m ∧ mdist m (Pair (u n) l) < e))']}),
    ('polish_limitin_seq', {'name': 'polish_le_max_left', 'ty': 'thm', 'vars': {'x': 'real', 'y': 'real'}, 'prop': 'x ≤ max x y'}),
    ('polish_le_max_left', {'name': 'polish_le_max_right', 'ty': 'thm', 'vars': {'x': 'real', 'y': 'real'}, 'prop': 'y ≤ max x y'}),
    ('polish_le_max_right', {'name': 'polish_pair_split', 'ty': 'thm', 'vars': {'p': "('a, 'b) prod", 'q': "('a, 'b) prod"}, 'prop': 'p = q ⟷ pair_fst p = pair_fst q ∧ pair_snd p = pair_snd q'}),
    ('polish_pair_split', {'name': 'polish_max_triangle', 'ty': 'thm', 'vars': {'p': 'real', 'q': 'real', 'r': 'real', 's': 'real', 't': 'real', 'u': 'real'}, 'prop': 'p ≤ r + t ⟶ q ≤ s + u ⟶ max p q ≤ max r s + max t u'}),
    ('polish_max_triangle', {'name': 'polish_max_zero', 'ty': 'thm', 'vars': {'p': 'real', 'q': 'real'}, 'prop': '0 ≤ p ⟶ 0 ≤ q ⟶ max p q = 0 ⟷ p = 0 ∧ q = 0'}),
    ('polish_max_zero', {'name': 'is_metric_space_prod_metric', 'ty': 'thm', 'vars': {'m': "'a metric", 'k': "'b metric"}, 'prop': ['is_metric_space ', '  (Pair ({p. pair_fst p ∈ mspace m ∧ pair_snd p ∈ mspace k}) ', '     (λq. max (mdist m (Pair (pair_fst (pair_fst q)) (pair_fst (pair_snd q)))) ', '          (mdist k (Pair (pair_snd (pair_fst q)) (pair_snd (pair_snd q))))))']}),
    ('is_metric_space_prod_metric', {'name': 'mspace_prod_metric', 'ty': 'thm', 'vars': {'m': "'a metric", 'k': "'b metric"}, 'prop': 'mspace (prod_metric m k) = {p. pair_fst p ∈ mspace m ∧ pair_snd p ∈ mspace k}'}),
    ('mspace_prod_metric', {'name': 'polish_in_prod_mspace', 'ty': 'thm', 'vars': {'m': "'a metric", 'k': "'b metric", 'p': "('a, 'b) prod"}, 'prop': 'p ∈ mspace (prod_metric m k) ⟷ pair_fst p ∈ mspace m ∧ pair_snd p ∈ mspace k'}),
    ('polish_in_prod_mspace', {'name': 'mdist_prod_metric', 'ty': 'thm', 'vars': {'m': "'a metric", 'k': "'b metric", 'x': "('a, 'b) prod", 'y': "('a, 'b) prod"}, 'prop': ['mdist (prod_metric m k) (Pair x y) = ', 'max (mdist m (Pair (pair_fst x) (pair_fst y))) ', '  (mdist k (Pair (pair_snd x) (pair_snd y)))']}),
    ('mdist_prod_metric', {'name': 'polish_in_prod_mball', 'ty': 'thm', 'vars': {'m': "'a metric", 'k': "'b metric", 'p': "('a, 'b) prod", 'q': "('a, 'b) prod", 'r': 'real'}, 'prop': ['q ∈ mball (prod_metric m k) (Pair p r) ⟷ ', 'pair_fst q ∈ mball m (Pair (pair_fst p) r) ∧ ', 'pair_snd q ∈ mball k (Pair (pair_snd p) r)']}),
    ('polish_in_prod_mball', {'name': 'mtopology_prod_metric', 'ty': 'thm', 'vars': {'m': "'a metric", 'k': "'b metric"}, 'prop': 'mtopology (prod_metric m k) = prod_topology (mtopology m) (mtopology k)'}),
]
