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


@register_domain("seq_points")
def _seq_points(_compiler, _node):
    """``x in seq_points``: ``x`` ranges over the sequences of points."""
    return Domain(TFun(NatType, TVar("a")))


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


@theorem(theory="polish_spaces")
def polish_min_le_left(x: real, y: real):
    show(min(x, y) <= x)
    lm: (min(x, y) <= x) == (x <= x or y <= x) = L.real_min_le
    r: x <= x = linarith
    return by(auto, lm, r)


@theorem(theory="polish_spaces")
def polish_min_le_right(x: real, y: real):
    show(min(x, y) <= y)
    lm: (min(x, y) <= y) == (x <= y or y <= y) = L.real_min_le
    r: y <= y = linarith
    return by(auto, lm, r)


@theorem(theory="polish_spaces")
def polish_le_min(z: real, x: real, y: real):
    given(h1=z <= x, h2=z <= y)
    show(z <= min(x, y))
    lm: (z <= min(x, y)) == (z <= x and z <= y) = L.real_le_min
    return by(auto, lm, h1, h2)


@theorem(theory="polish_spaces")
def polish_min_triangle(p: real, q: real, r: real, c: real):
    given(h=p <= q + r, hq=0 <= q, hr=0 <= r, hc=0 <= c)
    show(min(p, c) <= min(q, c) + min(r, c))
    if q <= c:
        a1: q <= c = auto
        e1: min(q, c) == q = L.real_min_eq_left(a1)
        if r <= c:
            a2: r <= c = auto
            e2: min(r, c) == r = L.real_min_eq_left(a2)
            l1: min(p, c) <= p = L.polish_min_le_left
            g1: min(p, c) <= min(q, c) + min(r, c) = by(linarith, l1, h, e1, e2)
        else:
            a3: c < r = linarith
            e3: min(r, c) == c = L.real_min_eq_right(a3)
            l2: min(p, c) <= c = L.polish_min_le_right
            g2: min(p, c) <= min(q, c) + min(r, c) = by(linarith, l2, e1, e3, hq)
        g3: min(p, c) <= min(q, c) + min(r, c) = auto
    else:
        a4: c < q = linarith
        e4: min(q, c) == c = L.real_min_eq_right(a4)
        l3: min(p, c) <= c = L.polish_min_le_right
        g4: 0 <= min(r, c) = L.polish_le_min(hr, hc)
        g5: min(p, c) <= min(q, c) + min(r, c) = by(linarith, l3, e4, g4)
    return auto


# Countable products: the sequence metric.

@theorem(theory="polish_spaces")
def polish_inv_suc(n: nat):
    show(0 < 1 / (real(n) + 1) and 1 / (real(n) + 1) <= 1)
    p: 0 < real(n) + 1 = linarith
    one: real(0) < real(1) = linarith
    a1: 0 < 1 / (real(n) + 1) = L.real_lt_div(one, p)
    g: 1 <= real(n) + 1 = linarith
    b1: real_inverse(real(n) + 1) <= 1 = L.real_inv_le_1(g)
    e: real_inverse(real(n) + 1) == 1 / (real(n) + 1) = L.real_inverse_divide
    a2: 1 / (real(n) + 1) <= 1 = by(e, b1)
    return L.conjI(a1, a2)


@theorem(theory="polish_spaces")
def polish_inv_suc_mono(i: nat, n: nat):
    given(h=i <= n)
    show(1 / (real(n) + 1) <= 1 / (real(i) + 1))
    p: 0 < real(i) + 1 = linarith
    q: real(i) + 1 <= real(n) + 1 = by(linarith, h)
    b1: real_inverse(real(n) + 1) <= real_inverse(real(i) + 1) = L.real_le_inv2(p, q)
    e1: real_inverse(real(n) + 1) == 1 / (real(n) + 1) = L.real_inverse_divide
    e2: real_inverse(real(i) + 1) == 1 / (real(i) + 1) = L.real_inverse_divide
    return by(linarith, e1, e2, b1)


@theorem(theory="polish_spaces")
def polish_small_inv(e: real):
    given(h=0 < e)
    show(any(1 / (real(N) + 1) < e for N in nat))
    ev: eventually(lambda n: real_inverse(real(n) + 1) < e, sequentially) = by(L.arch_eventually_inv1, h)
    w: any(all(implies(N <= n, real_inverse(real(n) + 1) < e) for n in nat) for N in nat) = by(L.eventually_sequentially, ev)
    N, hN = choose(w)
    i: implies(N <= N, real_inverse(real(N) + 1) < e) = hN(N)
    r: N <= N = linarith
    k: real_inverse(real(N) + 1) < e = by(i, r)
    eq: real_inverse(real(N) + 1) == 1 / (real(N) + 1) = L.real_inverse_divide
    k2: 1 / (real(N) + 1) < e = by(eq, k)
    return by(witness=N)


@theorem(theory="polish_spaces")
def polish_seq_sup(m: Fn[nat, "'a metric"], x: "nat ⇒ 'a", y: "nat ⇒ 'a"):
    given(hx=all(x(n) in mspace(m(n)) for n in nat), hy=all(y(n) in mspace(m(n)) for n in nat))
    show(all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) for n in nat) and all(implies(all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= c for n in nat), sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) <= c) for c in real))
    A = {r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}
    for r in real:
        mem: (r in A) == any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat) = L.member_collect
    for r in real:
        if r in A:
            h1: r in A = auto
            ex: any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat) = by(mem, h1)
            n, hn = choose(ex)
            i: 0 < 1 / (real(n) + 1) and 1 / (real(n) + 1) <= 1 = L.polish_inv_suc
            i2: 1 / (real(n) + 1) <= 1 = auto
            mr: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= 1 / (real(n) + 1) = L.polish_min_le_right
            b: r <= 1 = by(linarith, hn, mr, i2)
    bd: all(implies(r in A, r <= 1) for r in real) = auto
    bnd: any(all(implies(r in A, r <= b) for r in real) for b in real) = by(bd, witness=real(1))
    for n in nat:
        same: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) = auto
        ex2: any(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) == min(mdist(m(k), Pair(x(k), y(k))), 1 / (real(k) + 1)) for k in nat) = by(same, witness=n)
        inA: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) in A = by(mem, ex2)
        le: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= sup(A) = L.element_le_sup(bnd, inA)
    l1: all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= sup(A) for n in nat) = auto
    for c in real:
        if all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= c for n in nat):
            hc: all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= c for n in nat) = auto
            for n in nat:
                same2: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) = auto
                ex3: any(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) == min(mdist(m(k), Pair(x(k), y(k))), 1 / (real(k) + 1)) for k in nat) = by(same2, witness=n)
                in0: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) in A = by(mem, ex3)
                ne0: ~(A == Set[real]()) = by(blast, in0)
            alln: all(~(A == Set[real]()) for n in nat) = auto
            ne: ~(A == Set[real]()) = alln(0)
            for r in real:
                if r in A:
                    h2: r in A = auto
                    ex4: any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat) = by(mem, h2)
                    n, hn = choose(ex4)
                    t: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= c = hc(n)
                    u: r <= c = by(linarith, hn, t)
            ub: all(implies(r in A, r <= c) for r in real) = auto
            s: sup(A) <= c = L.real_sup_le(ne, ub)
    l2: all(implies(all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= c for n in nat), sup(A) <= c) for c in real) = auto
    return L.conjI(l1, l2)


@theorem(theory="polish_spaces")
def polish_seq_term(m: Fn[nat, "'a metric"], x: "nat ⇒ 'a", y: "nat ⇒ 'a", n: nat):
    given(hx=all(x(n) in mspace(m(n)) for n in nat), hy=all(y(n) in mspace(m(n)) for n in nat))
    show(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}))
    s: all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) for n in nat) and all(implies(all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= c for n in nat), sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) <= c) for c in real) = L.polish_seq_sup(hx, hy)
    s1: all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) for n in nat) = L.conjD1(s)
    return s1(n)


@theorem(theory="polish_spaces")
def polish_seq_sup_nonneg(m: Fn[nat, "'a metric"], x: "nat ⇒ 'a", y: "nat ⇒ 'a"):
    given(hx=all(x(n) in mspace(m(n)) for n in nat), hy=all(y(n) in mspace(m(n)) for n in nat))
    show(0 <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}))
    for n in nat:
        xn: x(n) in mspace(m(n)) = hx(n)
        yn: y(n) in mspace(m(n)) = hy(n)
        p0: 0 <= mdist(m(n), Pair(x(n), y(n))) = L.mdist_pos_le
        iv: 0 < 1 / (real(n) + 1) and 1 / (real(n) + 1) <= 1 = L.polish_inv_suc
        iv1: 0 < 1 / (real(n) + 1) = L.conjD1(iv)
        iv0: 0 <= 1 / (real(n) + 1) = by(linarith, iv1)
        mn: 0 <= min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) = L.polish_le_min(p0, iv0)
        tm: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) = L.polish_seq_term
        nn: 0 <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) = by(linarith, mn, tm)
    alln: all(0 <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) for n in nat) = auto
    return alln(0)


@theorem(theory="polish_spaces")
def polish_seq_sup_le(m: Fn[nat, "'a metric"], x: "nat ⇒ 'a", y: "nat ⇒ 'a", c: real):
    given(hx=all(x(n) in mspace(m(n)) for n in nat), hy=all(y(n) in mspace(m(n)) for n in nat), hc=all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= c for n in nat))
    show(sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) <= c)
    s: all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) for n in nat) and all(implies(all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= c for n in nat), sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) <= c) for c in real) = L.polish_seq_sup(hx, hy)
    s2: all(implies(all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= c for n in nat), sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) <= c) for c in real) = L.conjD2(s)
    i: implies(all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= c for n in nat), sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) <= c) = s2(c)
    return by(i, hc)


@theorem(theory="polish_spaces")
def is_metric_space_seq_metric(m: Fn[nat, "'a metric"]):
    show(is_metric_space(Pair({x for x in seq_points if all(x(n) in mspace(m(n)) for n in nat)}, Fn["(nat ⇒ 'a, nat ⇒ 'a) prod", real](lambda p: sup({r for r in real if any(r == min(mdist(m(n), Pair(pair_fst(p)(n), pair_snd(p)(n))), 1 / (real(n) + 1)) for n in nat)})))))
    t = {x for x in seq_points if all(x(n) in mspace(m(n)) for n in nat)}
    d = Fn["(nat ⇒ 'a, nat ⇒ 'a) prod", real](lambda p: sup({r for r in real if any(r == min(mdist(m(n), Pair(pair_fst(p)(n), pair_snd(p)(n))), 1 / (real(n) + 1)) for n in nat)}))
    for x in seq_points:
        mem: (x in t) == all(x(n) in mspace(m(n)) for n in nat) = L.member_collect
    for x in seq_points:
        for y in seq_points:
            ev: d(Pair(x, y)) == sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) = by((L.pair_fst_def_1, L.pair_snd_def_1))
    for x in seq_points:
        for y in seq_points:
            if x in t and y in t:
                xt: x in t = auto
                yt: y in t = auto
                xs: all(x(n) in mspace(m(n)) for n in nat) = by(mem, xt)
                ys: all(y(n) in mspace(m(n)) for n in nat) = by(mem, yt)
                e1: d(Pair(x, y)) == sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) = by((L.pair_fst_def_1, L.pair_snd_def_1))
                sn: 0 <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) = L.polish_seq_sup_nonneg(xs, ys)
                nn: 0 <= d(Pair(x, y)) = by(linarith, sn, e1)
    for x in seq_points:
        for y in seq_points:
            if x in t and y in t:
                xt2: x in t = auto
                yt2: y in t = auto
                xs2: all(x(n) in mspace(m(n)) for n in nat) = by(mem, xt2)
                ys2: all(y(n) in mspace(m(n)) for n in nat) = by(mem, yt2)
                e2: d(Pair(x, y)) == sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) = by((L.pair_fst_def_1, L.pair_snd_def_1))
                if d(Pair(x, y)) == 0:
                    h0: d(Pair(x, y)) == 0 = auto
                    for n in nat:
                        xn: x(n) in mspace(m(n)) = xs2(n)
                        yn: y(n) in mspace(m(n)) = ys2(n)
                        tm2: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) = L.polish_seq_term
                        z: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= 0 = by(linarith, tm2, e2, h0)
                        ml: (min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= 0) == (mdist(m(n), Pair(x(n), y(n))) <= 0 or 1 / (real(n) + 1) <= 0) = L.real_min_le
                        oo: mdist(m(n), Pair(x(n), y(n))) <= 0 or 1 / (real(n) + 1) <= 0 = by(auto, ml, z)
                        iv2: 0 < 1 / (real(n) + 1) and 1 / (real(n) + 1) <= 1 = L.polish_inv_suc
                        iv3: 0 < 1 / (real(n) + 1) = L.conjD1(iv2)
                        no: ~(1 / (real(n) + 1) <= 0) = by(linarith, iv3)
                        le0: mdist(m(n), Pair(x(n), y(n))) <= 0 = by(auto, oo, no)
                        ge0: 0 <= mdist(m(n), Pair(x(n), y(n))) = L.mdist_pos_le
                        eq0: mdist(m(n), Pair(x(n), y(n))) == 0 = by(linarith, le0, ge0)
                        iff0: (mdist(m(n), Pair(x(n), y(n))) == 0) == (x(n) == y(n)) = L.mdist_eq_0
                        same: x(n) == y(n) = by(auto, eq0, iff0)
                    pw: all(x(n) == y(n) for n in nat) = auto
                    xy: x == y = L.extension(pw)
                if x == y:
                    hxy: x == y = auto
                    for n in nat:
                        xn2: x(n) in mspace(m(n)) = xs2(n)
                        z0: mdist(m(n), Pair(x(n), x(n))) == 0 = L.polish_mdist_refl
                        yx: x(n) == y(n) = by(hxy)
                        z1: mdist(m(n), Pair(x(n), y(n))) == 0 = by(yx, z0)
                        mr: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= mdist(m(n), Pair(x(n), y(n))) = L.polish_min_le_left
                        tz: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= 0 = by(linarith, mr, z1)
                    allz: all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= 0 for n in nat) = auto
                    sl: sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) <= 0 = L.polish_seq_sup_le(xs2, ys2, allz)
                    snb: 0 <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) = L.polish_seq_sup_nonneg(xs2, ys2)
                    d0: d(Pair(x, y)) == 0 = by(linarith, sl, snb, e2)
                q2: (d(Pair(x, y)) == 0) == (x == y) = auto
    for x in seq_points:
        for y in seq_points:
            if x in t and y in t:
                xt3: x in t = auto
                yt3: y in t = auto
                xs3: all(x(n) in mspace(m(n)) for n in nat) = by(mem, xt3)
                ys3: all(y(n) in mspace(m(n)) for n in nat) = by(mem, yt3)
                e3: d(Pair(x, y)) == sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) = by((L.pair_fst_def_1, L.pair_snd_def_1))
                e4: d(Pair(y, x)) == sup({r for r in real if any(r == min(mdist(m(n), Pair(y(n), x(n))), 1 / (real(n) + 1)) for n in nat)}) = by((L.pair_fst_def_1, L.pair_snd_def_1))
                for n in nat:
                    xn3: x(n) in mspace(m(n)) = xs3(n)
                    yn3: y(n) in mspace(m(n)) = ys3(n)
                    sy: mdist(m(n), Pair(x(n), y(n))) == mdist(m(n), Pair(y(n), x(n))) = L.mdist_sym
                    t1a: min(mdist(m(n), Pair(y(n), x(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(y(n), x(n))), 1 / (real(n) + 1)) for n in nat)}) = L.polish_seq_term
                    t1: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(y(n), x(n))), 1 / (real(n) + 1)) for n in nat)}) = by(sy, t1a)
                    t2a: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) = L.polish_seq_term
                    t2: min(mdist(m(n), Pair(y(n), x(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) = by(sy, t2a)
                a1: all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(y(n), x(n))), 1 / (real(n) + 1)) for n in nat)}) for n in nat) = auto
                a2: all(min(mdist(m(n), Pair(y(n), x(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) for n in nat) = auto
                s1: sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(y(n), x(n))), 1 / (real(n) + 1)) for n in nat)}) = L.polish_seq_sup_le(xs3, ys3, a1)
                s2: sup({r for r in real if any(r == min(mdist(m(n), Pair(y(n), x(n))), 1 / (real(n) + 1)) for n in nat)}) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) = L.polish_seq_sup_le(ys3, xs3, a2)
                q3: d(Pair(x, y)) == d(Pair(y, x)) = by(linarith, s1, s2, e3, e4)
    for x in seq_points:
        for y in seq_points:
            for z in seq_points:
                if x in t and y in t and z in t:
                    xt4: x in t = auto
                    yt4: y in t = auto
                    zt4: z in t = auto
                    xs4: all(x(n) in mspace(m(n)) for n in nat) = by(mem, xt4)
                    ys4: all(y(n) in mspace(m(n)) for n in nat) = by(mem, yt4)
                    zs4: all(z(n) in mspace(m(n)) for n in nat) = by(mem, zt4)
                    e5: d(Pair(x, y)) == sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) = by((L.pair_fst_def_1, L.pair_snd_def_1))
                    e6: d(Pair(y, z)) == sup({r for r in real if any(r == min(mdist(m(n), Pair(y(n), z(n))), 1 / (real(n) + 1)) for n in nat)}) = by((L.pair_fst_def_1, L.pair_snd_def_1))
                    e7: d(Pair(x, z)) == sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), z(n))), 1 / (real(n) + 1)) for n in nat)}) = by((L.pair_fst_def_1, L.pair_snd_def_1))
                    for n in nat:
                        xn4: x(n) in mspace(m(n)) = xs4(n)
                        yn4: y(n) in mspace(m(n)) = ys4(n)
                        zn4: z(n) in mspace(m(n)) = zs4(n)
                        tr: mdist(m(n), Pair(x(n), z(n))) <= mdist(m(n), Pair(x(n), y(n))) + mdist(m(n), Pair(y(n), z(n))) = L.mdist_triangle
                        g1: 0 <= mdist(m(n), Pair(x(n), y(n))) = L.mdist_pos_le
                        g2: 0 <= mdist(m(n), Pair(y(n), z(n))) = L.mdist_pos_le
                        iv4: 0 < 1 / (real(n) + 1) and 1 / (real(n) + 1) <= 1 = L.polish_inv_suc
                        iv5: 0 < 1 / (real(n) + 1) = L.conjD1(iv4)
                        iv6: 0 <= 1 / (real(n) + 1) = by(linarith, iv5)
                        mt: min(mdist(m(n), Pair(x(n), z(n))), 1 / (real(n) + 1)) <= min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) + min(mdist(m(n), Pair(y(n), z(n))), 1 / (real(n) + 1)) = L.polish_min_triangle(tr, g1, g2, iv6)
                        t3: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) = L.polish_seq_term
                        t4: min(mdist(m(n), Pair(y(n), z(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(y(n), z(n))), 1 / (real(n) + 1)) for n in nat)}) = L.polish_seq_term
                        t5: min(mdist(m(n), Pair(x(n), z(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) + sup({r for r in real if any(r == min(mdist(m(n), Pair(y(n), z(n))), 1 / (real(n) + 1)) for n in nat)}) = by(linarith, mt, t3, t4)
                    a3: all(min(mdist(m(n), Pair(x(n), z(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) + sup({r for r in real if any(r == min(mdist(m(n), Pair(y(n), z(n))), 1 / (real(n) + 1)) for n in nat)}) for n in nat) = auto
                    s3: sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), z(n))), 1 / (real(n) + 1)) for n in nat)}) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) + sup({r for r in real if any(r == min(mdist(m(n), Pair(y(n), z(n))), 1 / (real(n) + 1)) for n in nat)}) = L.polish_seq_sup_le(xs4, zs4, a3)
                    q4: d(Pair(x, z)) <= d(Pair(x, y)) + d(Pair(y, z)) = by(linarith, s3, e5, e6, e7)
    p1: all(all(implies(x in t and y in t, 0 <= d(Pair(x, y))) for y in seq_points) for x in seq_points) = auto
    p2: all(all(implies(x in t and y in t, (d(Pair(x, y)) == 0) == (x == y)) for y in seq_points) for x in seq_points) = auto
    p3: all(all(implies(x in t and y in t, d(Pair(x, y)) == d(Pair(y, x))) for y in seq_points) for x in seq_points) = auto
    p4: all(all(all(implies(x in t and y in t and z in t, d(Pair(x, z)) <= d(Pair(x, y)) + d(Pair(y, z))) for z in seq_points) for y in seq_points) for x in seq_points) = auto
    return by(L.is_metric_space_def_1, p1, p2, p3, p4)


@theorem(theory="polish_spaces")
def mspace_seq_metric(m: Fn[nat, "'a metric"]):
    show(mspace(seq_metric(m)) == {x for x in seq_points if all(x(n) in mspace(m(n)) for n in nat)})
    i: is_metric_space(Pair({x for x in seq_points if all(x(n) in mspace(m(n)) for n in nat)}, Fn["(nat ⇒ 'a, nat ⇒ 'a) prod", real](lambda p: sup({r for r in real if any(r == min(mdist(m(n), Pair(pair_fst(p)(n), pair_snd(p)(n))), 1 / (real(n) + 1)) for n in nat)})))) = L.is_metric_space_seq_metric
    e: seq_metric(m) == mk_metric(Pair({x for x in seq_points if all(x(n) in mspace(m(n)) for n in nat)}, Fn["(nat ⇒ 'a, nat ⇒ 'a) prod", real](lambda p: sup({r for r in real if any(r == min(mdist(m(n), Pair(pair_fst(p)(n), pair_snd(p)(n))), 1 / (real(n) + 1)) for n in nat)})))) = L.seq_metric_def
    g: mspace(mk_metric(Pair({x for x in seq_points if all(x(n) in mspace(m(n)) for n in nat)}, Fn["(nat ⇒ 'a, nat ⇒ 'a) prod", real](lambda p: sup({r for r in real if any(r == min(mdist(m(n), Pair(pair_fst(p)(n), pair_snd(p)(n))), 1 / (real(n) + 1)) for n in nat)}))))) == {x for x in seq_points if all(x(n) in mspace(m(n)) for n in nat)} = L.mspace_mk_metric(i)
    return by(e, g)


@theorem(theory="polish_spaces")
def polish_in_seq_mspace(m: Fn[nat, "'a metric"], x: "nat ⇒ 'a"):
    show((x in mspace(seq_metric(m))) == all(x(n) in mspace(m(n)) for n in nat))
    e: mspace(seq_metric(m)) == {x for x in seq_points if all(x(n) in mspace(m(n)) for n in nat)} = L.mspace_seq_metric
    c: (x in {x for x in seq_points if all(x(n) in mspace(m(n)) for n in nat)}) == all(x(n) in mspace(m(n)) for n in nat) = L.member_collect
    return by(auto, e, c)


@theorem(theory="polish_spaces")
def mdist_seq_metric(m: Fn[nat, "'a metric"], x: "nat ⇒ 'a", y: "nat ⇒ 'a"):
    show(mdist(seq_metric(m), Pair(x, y)) == sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}))
    i: is_metric_space(Pair({x for x in seq_points if all(x(n) in mspace(m(n)) for n in nat)}, Fn["(nat ⇒ 'a, nat ⇒ 'a) prod", real](lambda p: sup({r for r in real if any(r == min(mdist(m(n), Pair(pair_fst(p)(n), pair_snd(p)(n))), 1 / (real(n) + 1)) for n in nat)})))) = L.is_metric_space_seq_metric
    e: seq_metric(m) == mk_metric(Pair({x for x in seq_points if all(x(n) in mspace(m(n)) for n in nat)}, Fn["(nat ⇒ 'a, nat ⇒ 'a) prod", real](lambda p: sup({r for r in real if any(r == min(mdist(m(n), Pair(pair_fst(p)(n), pair_snd(p)(n))), 1 / (real(n) + 1)) for n in nat)})))) = L.seq_metric_def
    g: mdist(mk_metric(Pair({x for x in seq_points if all(x(n) in mspace(m(n)) for n in nat)}, Fn["(nat ⇒ 'a, nat ⇒ 'a) prod", real](lambda p: sup({r for r in real if any(r == min(mdist(m(n), Pair(pair_fst(p)(n), pair_snd(p)(n))), 1 / (real(n) + 1)) for n in nat)}))))) == Fn["(nat ⇒ 'a, nat ⇒ 'a) prod", real](lambda p: sup({r for r in real if any(r == min(mdist(m(n), Pair(pair_fst(p)(n), pair_snd(p)(n))), 1 / (real(n) + 1)) for n in nat)})) = L.mdist_mk_metric(i)
    d = Fn["(nat ⇒ 'a, nat ⇒ 'a) prod", real](lambda p: sup({r for r in real if any(r == min(mdist(m(n), Pair(pair_fst(p)(n), pair_snd(p)(n))), 1 / (real(n) + 1)) for n in nat)}))
    a1: mdist(seq_metric(m), Pair(x, y)) == d(Pair(x, y)) = by(e, g)
    a2: d(Pair(x, y)) == sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) = by((L.pair_fst_def_1, L.pair_snd_def_1))
    return chain((mdist(seq_metric(m), Pair(x, y)) == d(Pair(x, y)), a1), (... == sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}), a2))


@theorem(theory="polish_spaces")
def polish_seq_coord(m: Fn[nat, "'a metric"], x: "nat ⇒ 'a", y: "nat ⇒ 'a", n: nat):
    given(hx=x in mspace(seq_metric(m)), hy=y in mspace(seq_metric(m)), h=mdist(seq_metric(m), Pair(x, y)) < 1 / (real(n) + 1))
    show(x(n) in mspace(m(n)) and y(n) in mspace(m(n)) and mdist(m(n), Pair(x(n), y(n))) <= mdist(seq_metric(m), Pair(x, y)))
    xs: all(x(n) in mspace(m(n)) for n in nat) = by(L.polish_in_seq_mspace, hx)
    ys: all(y(n) in mspace(m(n)) for n in nat) = by(L.polish_in_seq_mspace, hy)
    xn: x(n) in mspace(m(n)) = xs(n)
    yn: y(n) in mspace(m(n)) = ys(n)
    e: mdist(seq_metric(m), Pair(x, y)) == sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) = L.mdist_seq_metric
    t: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) = L.polish_seq_term
    le: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= mdist(seq_metric(m), Pair(x, y)) = by(e, t)
    if mdist(m(n), Pair(x(n), y(n))) <= 1 / (real(n) + 1):
        c1: mdist(m(n), Pair(x(n), y(n))) <= 1 / (real(n) + 1) = auto
        k1: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) == mdist(m(n), Pair(x(n), y(n))) = L.real_min_eq_left(c1)
        r1: mdist(m(n), Pair(x(n), y(n))) <= mdist(seq_metric(m), Pair(x, y)) = by(linarith, k1, le)
    else:
        c2: 1 / (real(n) + 1) < mdist(m(n), Pair(x(n), y(n))) = linarith
        k2: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) == 1 / (real(n) + 1) = L.real_min_eq_right(c2)
        no: False = by(linarith, k2, le, h)
        r2: mdist(m(n), Pair(x(n), y(n))) <= mdist(seq_metric(m), Pair(x, y)) = auto
    return auto


@theorem(theory="polish_spaces")
def polish_seq_dist_le(m: Fn[nat, "'a metric"], x: "nat ⇒ 'a", y: "nat ⇒ 'a", N: nat, c: real):
    given(hx=x in mspace(seq_metric(m)), hy=y in mspace(seq_metric(m)), h=all(implies(n <= N, mdist(m(n), Pair(x(n), y(n))) <= c) for n in nat), hc=1 / (real(N) + 1) <= c)
    show(mdist(seq_metric(m), Pair(x, y)) <= c)
    xs: all(x(n) in mspace(m(n)) for n in nat) = by(L.polish_in_seq_mspace, hx)
    ys: all(y(n) in mspace(m(n)) for n in nat) = by(L.polish_in_seq_mspace, hy)
    for n in nat:
        mr: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= 1 / (real(n) + 1) = L.polish_min_le_right
        ml: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= mdist(m(n), Pair(x(n), y(n))) = L.polish_min_le_left
        if n <= N:
            nN: n <= N = auto
            i: implies(n <= N, mdist(m(n), Pair(x(n), y(n))) <= c) = h(n)
            d: mdist(m(n), Pair(x(n), y(n))) <= c = by(i, nN)
            r1: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= c = by(linarith, ml, d)
        else:
            Nn: N <= n = linarith
            mono: 1 / (real(n) + 1) <= 1 / (real(N) + 1) = L.polish_inv_suc_mono(Nn)
            r2: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= c = by(linarith, mr, mono, hc)
        res: min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= c = auto
    a: all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= c for n in nat) = auto
    s: sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) <= c = L.polish_seq_sup_le(xs, ys, a)
    e: mdist(seq_metric(m), Pair(x, y)) == sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) = L.mdist_seq_metric
    return by(e, s)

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
    ('mtopology_prod_metric', {'name': 'polish_min_le_left', 'ty': 'thm', 'vars': {'x': 'real', 'y': 'real'}, 'prop': 'min x y ≤ x'}),
    ('polish_min_le_left', {'name': 'polish_min_le_right', 'ty': 'thm', 'vars': {'x': 'real', 'y': 'real'}, 'prop': 'min x y ≤ y'}),
    ('polish_min_le_right', {'name': 'polish_le_min', 'ty': 'thm', 'vars': {'z': 'real', 'x': 'real', 'y': 'real'}, 'prop': 'z ≤ x ⟶ z ≤ y ⟶ z ≤ min x y'}),
    ('polish_le_min', {'name': 'polish_min_triangle', 'ty': 'thm', 'vars': {'p': 'real', 'q': 'real', 'r': 'real', 'c': 'real'}, 'prop': 'p ≤ q + r ⟶ 0 ≤ q ⟶ 0 ≤ r ⟶ 0 ≤ c ⟶ min p c ≤ min q c + min r c'}),
    ('polish_min_triangle', {'name': 'polish_inv_suc', 'ty': 'thm', 'vars': {'n': 'nat'}, 'prop': '0 < 1 / (of_nat n + 1) ∧ 1 / (of_nat n + 1) ≤ 1'}),
    ('polish_inv_suc', {'name': 'polish_inv_suc_mono', 'ty': 'thm', 'vars': {'i': 'nat', 'n': 'nat'}, 'prop': 'i ≤ n ⟶ 1 / (of_nat n + 1) ≤ 1 / (of_nat i + 1)'}),
    ('polish_inv_suc_mono', {'name': 'polish_small_inv', 'ty': 'thm', 'vars': {'e': 'real'}, 'prop': '0 < e ⟶ (∃N. 1 / (of_nat N + 1) < e)'}),
    ('polish_small_inv', {'name': 'polish_seq_sup', 'ty': 'thm', 'vars': {'m': "nat ⇒ 'a metric", 'x': "nat ⇒ 'a", 'y': "nat ⇒ 'a"}, 'prop': ['(∀n. x n ∈ mspace (m n)) ', '⟶ (∀n. y n ∈ mspace (m n)) ', '   ⟶ (∀n. min (mdist (m n) (Pair (x n) (y n))) (1 / (of_nat n + 1)) ≤ ', '         sup ', '           ({r. ∃n1. r = min (mdist (m n1) (Pair (x n1) (y n1))) (1 / (of_nat n1 + 1))})) ∧ ', '      (∀c. (∀n. min (mdist (m n) (Pair (x n) (y n))) (1 / (of_nat n + 1)) ≤ c) ', '         ⟶ sup ({r. ∃n. r = min (mdist (m n) (Pair (x n) (y n))) (1 / (of_nat n + 1))}) ≤ c)']}),
    ('polish_seq_sup', {'name': 'polish_seq_term', 'ty': 'thm', 'vars': {'m': "nat ⇒ 'a metric", 'x': "nat ⇒ 'a", 'y': "nat ⇒ 'a", 'n': 'nat'}, 'prop': ['(∀n1. x n1 ∈ mspace (m n1)) ', '⟶ (∀n1. y n1 ∈ mspace (m n1)) ', '   ⟶ min (mdist (m n) (Pair (x n) (y n))) (1 / (of_nat n + 1)) ≤ ', '      sup ', '        ({r. ∃n1. r = min (mdist (m n1) (Pair (x n1) (y n1))) (1 / (of_nat n1 + 1))})']}),
    ('polish_seq_term', {'name': 'polish_seq_sup_nonneg', 'ty': 'thm', 'vars': {'m': "nat ⇒ 'a metric", 'x': "nat ⇒ 'a", 'y': "nat ⇒ 'a"}, 'prop': ['(∀n. x n ∈ mspace (m n)) ', '⟶ (∀n. y n ∈ mspace (m n)) ', '   ⟶ 0 ≤ sup ({r. ∃n. r = min (mdist (m n) (Pair (x n) (y n))) (1 / (of_nat n + 1))})']}),
    ('polish_seq_sup_nonneg', {'name': 'polish_seq_sup_le', 'ty': 'thm', 'vars': {'m': "nat ⇒ 'a metric", 'x': "nat ⇒ 'a", 'y': "nat ⇒ 'a", 'c': 'real'}, 'prop': ['(∀n. x n ∈ mspace (m n)) ', '⟶ (∀n. y n ∈ mspace (m n)) ', '   ⟶ (∀n. min (mdist (m n) (Pair (x n) (y n))) (1 / (of_nat n + 1)) ≤ c) ', '      ⟶ sup ({r. ∃n. r = min (mdist (m n) (Pair (x n) (y n))) (1 / (of_nat n + 1))}) ≤ c']}),
    ('polish_seq_sup_le', {'name': 'is_metric_space_seq_metric', 'ty': 'thm', 'vars': {'m': "nat ⇒ 'a metric"}, 'prop': ['is_metric_space ', '  (Pair ({x. ∀n. x n ∈ mspace (m n)}) ', '     (λp. sup ', '          ({r. ∃n. r = min (mdist (m n) (Pair (pair_fst p n) (pair_snd p n))) (1 / (of_nat n + 1))})))']}),
    ('is_metric_space_seq_metric', {'name': 'mspace_seq_metric', 'ty': 'thm', 'vars': {'m': "nat ⇒ 'a metric"}, 'prop': 'mspace (seq_metric m) = {x. ∀n. x n ∈ mspace (m n)}'}),
    ('mspace_seq_metric', {'name': 'polish_in_seq_mspace', 'ty': 'thm', 'vars': {'m': "nat ⇒ 'a metric", 'x': "nat ⇒ 'a"}, 'prop': 'x ∈ mspace (seq_metric m) ⟷ (∀n. x n ∈ mspace (m n))'}),
    ('polish_in_seq_mspace', {'name': 'mdist_seq_metric', 'ty': 'thm', 'vars': {'m': "nat ⇒ 'a metric", 'x': "nat ⇒ 'a", 'y': "nat ⇒ 'a"}, 'prop': ['mdist (seq_metric m) (Pair x y) = ', 'sup ({r. ∃n. r = min (mdist (m n) (Pair (x n) (y n))) (1 / (of_nat n + 1))})']}),
    ('mdist_seq_metric', {'name': 'polish_seq_coord', 'ty': 'thm', 'vars': {'m': "nat ⇒ 'a metric", 'x': "nat ⇒ 'a", 'y': "nat ⇒ 'a", 'n': 'nat'}, 'prop': ['x ∈ mspace (seq_metric m) ', '⟶ y ∈ mspace (seq_metric m) ', '   ⟶ mdist (seq_metric m) (Pair x y) < 1 / (of_nat n + 1) ', '      ⟶ x n ∈ mspace (m n) ∧ ', '         y n ∈ mspace (m n) ∧ ', '         mdist (m n) (Pair (x n) (y n)) ≤ mdist (seq_metric m) (Pair x y)']}),
    ('polish_seq_coord', {'name': 'polish_seq_dist_le', 'ty': 'thm', 'vars': {'m': "nat ⇒ 'a metric", 'x': "nat ⇒ 'a", 'y': "nat ⇒ 'a", 'N': 'nat', 'c': 'real'}, 'prop': ['x ∈ mspace (seq_metric m) ', '⟶ y ∈ mspace (seq_metric m) ', '   ⟶ (∀n. n ≤ N ⟶ mdist (m n) (Pair (x n) (y n)) ≤ c) ', '      ⟶ 1 / (of_nat N + 1) ≤ c ⟶ mdist (seq_metric m) (Pair x y) ≤ c']}),
]
