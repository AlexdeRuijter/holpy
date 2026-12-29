"""Proofs of the ``polish_spaces`` theorems. Metric spaces: complete, totally bounded, compact, Polish."""
# ruff: noqa: F821, F722, F841, F842

from __future__ import annotations

from typing import TypeVar

from holpy.data.set import setT
from holpy.kernel.type import NatType, RealType, TConst, TFun, TVar
from holpy.pyproof import (
    Domain, Fn, L, Pred, auto, blast, by, chain, choose, given, implies, induct, linarith, register_domain,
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


@register_domain("real_seqs")
def _real_seqs(_compiler, _node):
    """``u in real_seqs``: ``u`` ranges over the real sequences."""
    return Domain(TFun(NatType, RealType))


@register_domain("nat_maps")
def _nat_maps(_compiler, _node):
    """``r in nat_maps``: ``r`` ranges over the maps of the naturals."""
    return Domain(TFun(NatType, NatType))


@register_domain("pt_seqs")
def _pt_seqs(_compiler, _node):
    """``u in pt_seqs``: ``u`` ranges over the sequences of points."""
    return Domain(TFun(NatType, TVar("a")))


@register_domain("pt_seqs_b")
def _pt_seqs_b(_compiler, _node):
    """``u in pt_seqs_b``: ``u`` ranges over the sequences in ``'b``."""
    return Domain(TFun(NatType, TVar("b")))


@register_domain("prod_seqs")
def _prod_seqs(_compiler, _node):
    """``u in prod_seqs``: ``u`` ranges over the sequences of pairs."""
    return Domain(TFun(NatType, TConst("prod", TVar("a"), TVar("b"))))


@register_domain("seqs_of_seqs")
def _seqs_of_seqs(_compiler, _node):
    """``u in seqs_of_seqs``: ``u`` ranges over the sequences of sequences."""
    return Domain(TFun(NatType, TFun(NatType, TVar("a"))))


@register_domain("metrics_b")
def _metrics_b(_compiler, _node):
    """``m in metrics_b``: ``m`` ranges over the metrics on ``'b``."""
    return Domain(TConst("metric", TVar("b")))


@register_domain("metrics")
def _metrics(_compiler, _node):
    """``m in metrics``: ``m`` ranges over the metrics on ``'a``."""
    return Domain(TConst("metric", TVar("a")))


@register_domain("nat_pairs")
def _nat_pairs(_compiler, _node):
    """``p in nat_pairs``: ``p`` ranges over the pairs of naturals."""
    return Domain(TConst("prod", NatType, NatType))


@register_domain("pair_seqs")
def _pair_seqs(_compiler, _node):
    """``f in pair_seqs``: ``f`` ranges over the sequences of pairs of naturals."""
    return Domain(TFun(NatType, TConst("prod", NatType, NatType)))


@register_domain("nat_sets")
def _nat_sets(_compiler, _node):
    """``J in nat_sets``: ``J`` ranges over the sets of naturals."""
    return Domain(setT(NatType))


@register_domain("set_families")
def _set_families(_compiler, _node):
    """``V in set_families``: ``V`` ranges over the families of sets."""
    return Domain(setT(setT(TVar("a"))))


@register_domain("radius_pairs")
def _radius_pairs(_compiler, _node):
    """``q in radius_pairs``: ``q`` ranges over the pairs of a point and a radius."""
    return Domain(TConst("prod", TVar("a"), RealType))


NEW: list = []  # filled at the end of the file


# Subspaces.

@theorem(theory="polish_spaces")
def is_metric_space_submetric(m: "'a metric", s: Set[a]):
    """A subset of a metric space is a metric space under the same distance."""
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
    """The points of a subspace are the points of the set that lie in the space."""
    show(mspace(submetric(m, s)) == s & mspace(m))
    i: is_metric_space(Pair(s & mspace(m), mdist(m))) = L.is_metric_space_submetric
    e: submetric(m, s) == mk_metric(Pair(s & mspace(m), mdist(m))) = L.submetric_def
    k: mspace(mk_metric(Pair(s & mspace(m), mdist(m)))) == s & mspace(m) = L.mspace_mk_metric(i)
    return by(e, k)


@theorem(theory="polish_spaces")
def mdist_submetric(m: "'a metric", s: Set[a]):
    """A subspace has the distance of the whole space."""
    show(mdist(submetric(m, s)) == mdist(m))
    i: is_metric_space(Pair(s & mspace(m), mdist(m))) = L.is_metric_space_submetric
    e: submetric(m, s) == mk_metric(Pair(s & mspace(m), mdist(m))) = L.submetric_def
    k: mdist(mk_metric(Pair(s & mspace(m), mdist(m)))) == mdist(m) = L.mdist_mk_metric(i)
    return by(e, k)


@theorem(theory="polish_spaces")
def in_mball_submetric(m: "'a metric", s: Set[a], x: a, y: a, r: real):
    """A ball of a subspace is the ball of the space cut down to the subset."""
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
    """The topology of a metric subspace is the subspace topology."""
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
    """A point has distance zero from itself."""
    given(hx=x in mspace(m))
    show(mdist(m, Pair(x, x)) == 0)
    z: (mdist(m, Pair(x, x)) == 0) == (x == x) = L.mdist_eq_0
    rf: x == x = auto
    return by(auto, z, rf)


@theorem(theory="polish_spaces")
def polish_centre_in_mball(m: "'a metric", x: a, r: real):
    """A ball of positive radius contains its centre."""
    given(hx=x in mspace(m), hr=0 < r)
    show(x in mball(m, Pair(x, r)))
    z: mdist(m, Pair(x, x)) == 0 = L.polish_mdist_refl
    lt: mdist(m, Pair(x, x)) < r = by(linarith, z, hr)
    ib: (x in mball(m, Pair(x, r))) == (x in mspace(m) and x in mspace(m) and mdist(m, Pair(x, x)) < r) = L.in_mball
    return by(auto, ib, hx, lt)


@theorem(theory="polish_spaces")
def polish_limitin_seq(m: "'a metric", u: Fn[nat, a], l: a):
    """A sequence converges in a metric space when it is eventually within every distance of the limit."""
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
    """The maximum is at least its first argument."""
    show(x <= max(x, y))
    lm: (x <= max(x, y)) == (x <= x or x <= y) = L.real_le_max
    r: x <= x = linarith
    return by(auto, lm, r)


@theorem(theory="polish_spaces")
def polish_le_max_right(x: real, y: real):
    """The maximum is at least its second argument."""
    show(y <= max(x, y))
    lm: (y <= max(x, y)) == (y <= x or y <= y) = L.real_le_max
    r: y <= y = linarith
    return by(auto, lm, r)


@theorem(theory="polish_spaces")
def polish_pair_split(p: "('a, 'b) prod", q: "('a, 'b) prod"):
    """Two pairs are equal exactly when both components are."""
    show((p == q) == (pair_fst(p) == pair_fst(q) and pair_snd(p) == pair_snd(q)))
    if pair_fst(p) == pair_fst(q) and pair_snd(p) == pair_snd(q):
        f1: pair_fst(p) == pair_fst(q) = auto
        f2: pair_snd(p) == pair_snd(q) = auto
        r: p == q = chain((p == Pair(pair_fst(p), pair_snd(p)), L.pair_eta), (... == Pair(pair_fst(q), pair_snd(q)), (f1, f2)), (... == q, L.pair_eta))
    return auto


@theorem(theory="polish_spaces")
def polish_max_triangle(p: real, q: real, r: real, s: real, t: real, u: real):
    """The triangle inequality passes to the maximum of two distances."""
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
    """The maximum of two non-negative numbers is zero exactly when both are."""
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
    """The maximum of the two distances is a metric on the product."""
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
    """The points of a product space are the pairs of points."""
    show(mspace(prod_metric(m, k)) == {p for p in prod_points if pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)})
    i: is_metric_space(Pair({p for p in prod_points if pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)}, Fn["(('a, 'b) prod, ('a, 'b) prod) prod", real](lambda q: max(mdist(m, Pair(pair_fst(pair_fst(q)), pair_fst(pair_snd(q)))), mdist(k, Pair(pair_snd(pair_fst(q)), pair_snd(pair_snd(q)))))))) = L.is_metric_space_prod_metric
    e: prod_metric(m, k) == mk_metric(Pair({p for p in prod_points if pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)}, Fn["(('a, 'b) prod, ('a, 'b) prod) prod", real](lambda q: max(mdist(m, Pair(pair_fst(pair_fst(q)), pair_fst(pair_snd(q)))), mdist(k, Pair(pair_snd(pair_fst(q)), pair_snd(pair_snd(q)))))))) = L.prod_metric_def
    g: mspace(mk_metric(Pair({p for p in prod_points if pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)}, Fn["(('a, 'b) prod, ('a, 'b) prod) prod", real](lambda q: max(mdist(m, Pair(pair_fst(pair_fst(q)), pair_fst(pair_snd(q)))), mdist(k, Pair(pair_snd(pair_fst(q)), pair_snd(pair_snd(q))))))))) == {p for p in prod_points if pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)} = L.mspace_mk_metric(i)
    return by(e, g)


@theorem(theory="polish_spaces")
def polish_in_prod_mspace(m: "'a metric", k: "'b metric", p: "('a, 'b) prod"):
    """A pair is in the product space exactly when its components are in the factors."""
    show((p in mspace(prod_metric(m, k))) == (pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)))
    e: mspace(prod_metric(m, k)) == {p for p in prod_points if pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)} = L.mspace_prod_metric
    c: (p in {p for p in prod_points if pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)}) == (pair_fst(p) in mspace(m) and pair_snd(p) in mspace(k)) = L.member_collect
    return by(auto, e, c)


@theorem(theory="polish_spaces")
def mdist_prod_metric(m: "'a metric", k: "'b metric", x: "('a, 'b) prod", y: "('a, 'b) prod"):
    """The distance in a product space is the maximum of the distances of the components."""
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
    """A ball of the product space is the product of the balls of the factors."""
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
    """The topology of the product metric is the product topology."""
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
    """The minimum is at most its first argument."""
    show(min(x, y) <= x)
    lm: (min(x, y) <= x) == (x <= x or y <= x) = L.real_min_le
    r: x <= x = linarith
    return by(auto, lm, r)


@theorem(theory="polish_spaces")
def polish_min_le_right(x: real, y: real):
    """The minimum is at most its second argument."""
    show(min(x, y) <= y)
    lm: (min(x, y) <= y) == (x <= y or y <= y) = L.real_min_le
    r: y <= y = linarith
    return by(auto, lm, r)


@theorem(theory="polish_spaces")
def polish_le_min(z: real, x: real, y: real):
    """A lower bound of two numbers is a lower bound of their minimum."""
    given(h1=z <= x, h2=z <= y)
    show(z <= min(x, y))
    lm: (z <= min(x, y)) == (z <= x and z <= y) = L.real_le_min
    return by(auto, lm, h1, h2)


@theorem(theory="polish_spaces")
def polish_min_triangle(p: real, q: real, r: real, c: real):
    """The triangle inequality survives cutting the distance off at a non-negative bound."""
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
    """The numbers 1 / (n + 1) lie in (0, 1]."""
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
    """The numbers 1 / (n + 1) decrease with n."""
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
    """The numbers 1 / (n + 1) become smaller than every positive number."""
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
    """The cut-off coordinate distances have a supremum that bounds each of them."""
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
    """Each cut-off coordinate distance is at most the distance of the two sequences."""
    given(hx=all(x(n) in mspace(m(n)) for n in nat), hy=all(y(n) in mspace(m(n)) for n in nat))
    show(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}))
    s: all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) for n in nat) and all(implies(all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= c for n in nat), sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) <= c) for c in real) = L.polish_seq_sup(hx, hy)
    s1: all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) for n in nat) = L.conjD1(s)
    return s1(n)


@theorem(theory="polish_spaces")
def polish_seq_sup_nonneg(m: Fn[nat, "'a metric"], x: "nat ⇒ 'a", y: "nat ⇒ 'a"):
    """The distance of two sequences is non-negative."""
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
    """A bound for all cut-off coordinate distances bounds the distance of the sequences."""
    given(hx=all(x(n) in mspace(m(n)) for n in nat), hy=all(y(n) in mspace(m(n)) for n in nat), hc=all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= c for n in nat))
    show(sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) <= c)
    s: all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) for n in nat) and all(implies(all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= c for n in nat), sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) <= c) for c in real) = L.polish_seq_sup(hx, hy)
    s2: all(implies(all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= c for n in nat), sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) <= c) for c in real) = L.conjD2(s)
    i: implies(all(min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) <= c for n in nat), sup({r for r in real if any(r == min(mdist(m(n), Pair(x(n), y(n))), 1 / (real(n) + 1)) for n in nat)}) <= c) = s2(c)
    return by(i, hc)


@theorem(theory="polish_spaces")
def is_metric_space_seq_metric(m: Fn[nat, "'a metric"]):
    """The supremum of the cut-off coordinate distances is a metric on sequences."""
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
    """The points of the sequence space have their n-th term in the n-th space."""
    show(mspace(seq_metric(m)) == {x for x in seq_points if all(x(n) in mspace(m(n)) for n in nat)})
    i: is_metric_space(Pair({x for x in seq_points if all(x(n) in mspace(m(n)) for n in nat)}, Fn["(nat ⇒ 'a, nat ⇒ 'a) prod", real](lambda p: sup({r for r in real if any(r == min(mdist(m(n), Pair(pair_fst(p)(n), pair_snd(p)(n))), 1 / (real(n) + 1)) for n in nat)})))) = L.is_metric_space_seq_metric
    e: seq_metric(m) == mk_metric(Pair({x for x in seq_points if all(x(n) in mspace(m(n)) for n in nat)}, Fn["(nat ⇒ 'a, nat ⇒ 'a) prod", real](lambda p: sup({r for r in real if any(r == min(mdist(m(n), Pair(pair_fst(p)(n), pair_snd(p)(n))), 1 / (real(n) + 1)) for n in nat)})))) = L.seq_metric_def
    g: mspace(mk_metric(Pair({x for x in seq_points if all(x(n) in mspace(m(n)) for n in nat)}, Fn["(nat ⇒ 'a, nat ⇒ 'a) prod", real](lambda p: sup({r for r in real if any(r == min(mdist(m(n), Pair(pair_fst(p)(n), pair_snd(p)(n))), 1 / (real(n) + 1)) for n in nat)}))))) == {x for x in seq_points if all(x(n) in mspace(m(n)) for n in nat)} = L.mspace_mk_metric(i)
    return by(e, g)


@theorem(theory="polish_spaces")
def polish_in_seq_mspace(m: Fn[nat, "'a metric"], x: "nat ⇒ 'a"):
    """A sequence is in the sequence space exactly when every term is in its space."""
    show((x in mspace(seq_metric(m))) == all(x(n) in mspace(m(n)) for n in nat))
    e: mspace(seq_metric(m)) == {x for x in seq_points if all(x(n) in mspace(m(n)) for n in nat)} = L.mspace_seq_metric
    c: (x in {x for x in seq_points if all(x(n) in mspace(m(n)) for n in nat)}) == all(x(n) in mspace(m(n)) for n in nat) = L.member_collect
    return by(auto, e, c)


@theorem(theory="polish_spaces")
def mdist_seq_metric(m: Fn[nat, "'a metric"], x: "nat ⇒ 'a", y: "nat ⇒ 'a"):
    """The distance in the sequence space is the supremum of the coordinate distances cut off at 1 / (n + 1)."""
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
    """Two sequences closer than 1 / (n + 1) have n-th terms at most as far apart as the sequences."""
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
    """Bounding the finitely many first coordinates bounds the distance of two sequences."""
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


# Convergence, coordinate by coordinate.

@theorem(theory="polish_spaces")
def polish_eventually_upto(P: "nat ⇒ nat ⇒ bool", N: nat):
    """Finitely many properties that each hold eventually hold together eventually."""
    given(h=all(eventually(lambda j: P(k, j), sequentially) for k in nat))
    show(eventually(lambda j: all(implies(k <= N, P(k, j)) for k in nat), sequentially))
    A = {k for k in nat if k <= N}
    for k in nat:
        mem: (k in A) == (k <= N) = L.member_collect
    fin: finite(A) = L.finite_natseg_le
    z: 0 <= N = linarith
    in0: 0 in A = by(mem, z)
    ne: ~(A == Set[nat]()) = by(blast, in0)
    each: all(implies(k in A, eventually(lambda j: P(k, j), sequentially)) for k in nat) = auto
    all1: eventually(lambda j: all(implies(k in A, P(k, j)) for k in nat), sequentially) = by(L.eventually_forall, fin, ne, each)
    for j in nat:
        if all(implies(k in A, P(k, j)) for k in nat):
            hj: all(implies(k in A, P(k, j)) for k in nat) = auto
            for k in nat:
                if k <= N:
                    kn: k <= N = auto
                    ka: k in A = by(mem, kn)
                    i: implies(k in A, P(k, j)) = hj(k)
                    pk: P(k, j) = by(i, ka)
            res: all(implies(k <= N, P(k, j)) for k in nat) = auto
    imp: all(implies(all(implies(k in A, P(k, j)) for k in nat), all(implies(k <= N, P(k, j)) for k in nat)) for j in nat) = auto
    return by(L.eventually_mono, imp, all1)


@theorem(theory="polish_spaces")
def limitin_seq_metric(m: Fn[nat, "'a metric"], u: "nat ⇒ nat ⇒ 'a", l: "nat ⇒ 'a"):
    """A sequence in the sequence space converges exactly when every coordinate does."""
    show(limitin(mtopology(seq_metric(m)), u, l, sequentially) == (l in mspace(seq_metric(m)) and eventually(lambda j: u(j) in mspace(seq_metric(m)), sequentially) and all(limitin(mtopology(m(k)), lambda j: u(j)(k), l(k), sequentially) for k in nat)))
    sm = seq_metric(m)
    lm: limitin(mtopology(sm), u, l, sequentially) == (l in mspace(sm) and all(implies(0 < e, eventually(lambda j: u(j) in mspace(sm) and mdist(sm, Pair(u(j), l)) < e, sequentially)) for e in real)) = L.limitin_metric
    for k in nat:
        lk: limitin(mtopology(m(k)), lambda j: u(j)(k), l(k), sequentially) == (l(k) in mspace(m(k)) and all(implies(0 < e, eventually(lambda j: u(j)(k) in mspace(m(k)) and mdist(m(k), Pair(u(j)(k), l(k))) < e, sequentially)) for e in real)) = L.limitin_metric
    if limitin(mtopology(sm), u, l, sequentially):
        h: limitin(mtopology(sm), u, l, sequentially) = auto
        d: l in mspace(sm) and all(implies(0 < e, eventually(lambda j: u(j) in mspace(sm) and mdist(sm, Pair(u(j), l)) < e, sequentially)) for e in real) = by(lm, h)
        ls: l in mspace(sm) = auto
        da: all(implies(0 < e, eventually(lambda j: u(j) in mspace(sm) and mdist(sm, Pair(u(j), l)) < e, sequentially)) for e in real) = auto
        one: 0 < real(1) = linarith
        ev1: eventually(lambda j: u(j) in mspace(sm) and mdist(sm, Pair(u(j), l)) < real(1), sequentially) = da(real(1))
        imp1: all(implies(u(j) in mspace(sm) and mdist(sm, Pair(u(j), l)) < real(1), u(j) in mspace(sm)) for j in nat) = auto
        evs: eventually(lambda j: u(j) in mspace(sm), sequentially) = by(L.eventually_mono, imp1, ev1)
        for k in nat:
            lall: all(l(n) in mspace(m(n)) for n in nat) = by(L.polish_in_seq_mspace, ls)
            lks: l(k) in mspace(m(k)) = lall(k)
            for e in real:
                if 0 < e:
                    iv: 0 < 1 / (real(k) + 1) and 1 / (real(k) + 1) <= 1 = L.polish_inv_suc
                    iv1: 0 < 1 / (real(k) + 1) = L.conjD1(iv)
                    e0: 0 < e = auto
                    f0: 0 < min(e, 1 / (real(k) + 1)) = by(linarith, e0, iv1)
                    fe: min(e, 1 / (real(k) + 1)) <= e = L.polish_min_le_left
                    fk: min(e, 1 / (real(k) + 1)) <= 1 / (real(k) + 1) = L.polish_min_le_right
                    ev2: eventually(lambda j: u(j) in mspace(sm) and mdist(sm, Pair(u(j), l)) < min(e, 1 / (real(k) + 1)), sequentially) = da(min(e, 1 / (real(k) + 1)))
                    for j in nat:
                        if u(j) in mspace(sm) and mdist(sm, Pair(u(j), l)) < min(e, 1 / (real(k) + 1)):
                            us: u(j) in mspace(sm) = auto
                            dl: mdist(sm, Pair(u(j), l)) < min(e, 1 / (real(k) + 1)) = auto
                            dk: mdist(sm, Pair(u(j), l)) < 1 / (real(k) + 1) = by(linarith, dl, fk)
                            cc: u(j)(k) in mspace(m(k)) and l(k) in mspace(m(k)) and mdist(m(k), Pair(u(j)(k), l(k))) <= mdist(sm, Pair(u(j), l)) = L.polish_seq_coord(us, ls, dk)
                            c1: u(j)(k) in mspace(m(k)) = auto
                            c2: mdist(m(k), Pair(u(j)(k), l(k))) <= mdist(sm, Pair(u(j), l)) = auto
                            c3: mdist(m(k), Pair(u(j)(k), l(k))) < e = by(linarith, c2, dl, fe)
                            r: u(j)(k) in mspace(m(k)) and mdist(m(k), Pair(u(j)(k), l(k))) < e = auto
                    imp2: all(implies(u(j) in mspace(sm) and mdist(sm, Pair(u(j), l)) < min(e, 1 / (real(k) + 1)), u(j)(k) in mspace(m(k)) and mdist(m(k), Pair(u(j)(k), l(k))) < e) for j in nat) = auto
                    ev3: eventually(lambda j: u(j)(k) in mspace(m(k)) and mdist(m(k), Pair(u(j)(k), l(k))) < e, sequentially) = by(L.eventually_mono, imp2, ev2)
            g: l(k) in mspace(m(k)) and all(implies(0 < e, eventually(lambda j: u(j)(k) in mspace(m(k)) and mdist(m(k), Pair(u(j)(k), l(k))) < e, sequentially)) for e in real) = auto
            res: limitin(mtopology(m(k)), lambda j: u(j)(k), l(k), sequentially) = by(lk, g)
        right: l in mspace(sm) and eventually(lambda j: u(j) in mspace(sm), sequentially) and all(limitin(mtopology(m(k)), lambda j: u(j)(k), l(k), sequentially) for k in nat) = auto
    if l in mspace(sm) and eventually(lambda j: u(j) in mspace(sm), sequentially) and all(limitin(mtopology(m(k)), lambda j: u(j)(k), l(k), sequentially) for k in nat):
        ls2: l in mspace(sm) = auto
        evs2: eventually(lambda j: u(j) in mspace(sm), sequentially) = auto
        co: all(limitin(mtopology(m(k)), lambda j: u(j)(k), l(k), sequentially) for k in nat) = auto
        for e in real:
            if 0 < e:
                h2: 0 < e / 2 = linarith
                sm1: any(1 / (real(N) + 1) < e / 2 for N in nat) = L.polish_small_inv(h2)
                N, hN = choose(sm1)
                for k in nat:
                    ck: limitin(mtopology(m(k)), lambda j: u(j)(k), l(k), sequentially) = co(k)
                    dk: l(k) in mspace(m(k)) and all(implies(0 < e, eventually(lambda j: u(j)(k) in mspace(m(k)) and mdist(m(k), Pair(u(j)(k), l(k))) < e, sequentially)) for e in real) = by(lk, ck)
                    dk2: all(implies(0 < e, eventually(lambda j: u(j)(k) in mspace(m(k)) and mdist(m(k), Pair(u(j)(k), l(k))) < e, sequentially)) for e in real) = auto
                    evk: eventually(lambda j: u(j)(k) in mspace(m(k)) and mdist(m(k), Pair(u(j)(k), l(k))) < e / 2, sequentially) = dk2(e / 2)
                    for j in nat:
                        if u(j)(k) in mspace(m(k)) and mdist(m(k), Pair(u(j)(k), l(k))) < e / 2:
                            lt3: mdist(m(k), Pair(u(j)(k), l(k))) < e / 2 = auto
                            le3: mdist(m(k), Pair(u(j)(k), l(k))) <= e / 2 = by(linarith, lt3)
                    imp3: all(implies(u(j)(k) in mspace(m(k)) and mdist(m(k), Pair(u(j)(k), l(k))) < e / 2, mdist(m(k), Pair(u(j)(k), l(k))) <= e / 2) for j in nat) = auto
                    evk2: eventually(lambda j: mdist(m(k), Pair(u(j)(k), l(k))) <= e / 2, sequentially) = by(L.eventually_mono, imp3, evk)
                evall: all(eventually(lambda j: mdist(m(k), Pair(u(j)(k), l(k))) <= e / 2, sequentially) for k in nat) = auto
                upto: eventually(lambda j: all(implies(k <= N, mdist(m(k), Pair(u(j)(k), l(k))) <= e / 2) for k in nat), sequentially) = L.polish_eventually_upto(evall)
                both1: eventually(lambda j: u(j) in mspace(sm), sequentially) & eventually(lambda j: all(implies(k <= N, mdist(m(k), Pair(u(j)(k), l(k))) <= e / 2) for k in nat), sequentially) = L.conjI
                both2: eventually(lambda j: (u(j) in mspace(sm)) & (all(implies(k <= N, mdist(m(k), Pair(u(j)(k), l(k))) <= e / 2) for k in nat)), sequentially) = L.eventually_and
                for j in nat:
                    if (u(j) in mspace(sm)) & (all(implies(k <= N, mdist(m(k), Pair(u(j)(k), l(k))) <= e / 2) for k in nat)):
                        us2: u(j) in mspace(sm) = auto
                        al: all(implies(k <= N, mdist(m(k), Pair(u(j)(k), l(k))) <= e / 2) for k in nat) = auto
                        small: 1 / (real(N) + 1) <= e / 2 = by(linarith, hN)
                        le: mdist(sm, Pair(u(j), l)) <= e / 2 = L.polish_seq_dist_le(us2, ls2, al, small)
                        lt: mdist(sm, Pair(u(j), l)) < e = by(linarith, le, h2)
                        r2: u(j) in mspace(sm) and mdist(sm, Pair(u(j), l)) < e = auto
                imp4: all(implies((u(j) in mspace(sm)) & (all(implies(k <= N, mdist(m(k), Pair(u(j)(k), l(k))) <= e / 2) for k in nat)), u(j) in mspace(sm) and mdist(sm, Pair(u(j), l)) < e) for j in nat) = auto
                fin: eventually(lambda j: u(j) in mspace(sm) and mdist(sm, Pair(u(j), l)) < e, sequentially) = by(L.eventually_mono, imp4, both2)
        g2: l in mspace(sm) and all(implies(0 < e, eventually(lambda j: u(j) in mspace(sm) and mdist(sm, Pair(u(j), l)) < e, sequentially)) for e in real) = auto
        res2: limitin(mtopology(sm), u, l, sequentially) = by(lm, g2)
    return auto


# Complete spaces.

@theorem(theory="polish_spaces")
def polish_le_nat_max_left(i: nat, j: nat):
    """The maximum of two numbers is at least the first."""
    show(i <= max(i, j))
    if i <= j:
        h: i <= j = auto
        d: max(i, j) == (j if i <= j else i) = L.max_def
        f: (j if i <= j else i) == j = L.if_P(h)
        e: max(i, j) == j = by(d, f)
        r1: i <= max(i, j) = by(linarith, e, h)
    else:
        h2: ~(i <= j) = auto
        d2: max(i, j) == (j if i <= j else i) = L.max_def
        f2: (j if i <= j else i) == i = L.if_not_P(h2)
        e2: max(i, j) == i = by(d2, f2)
        r2: i <= max(i, j) = by(linarith, e2)
    return auto


@theorem(theory="polish_spaces")
def polish_le_nat_max_right(i: nat, j: nat):
    """The maximum of two numbers is at least the second."""
    show(j <= max(i, j))
    if i <= j:
        h: i <= j = auto
        d: max(i, j) == (j if i <= j else i) = L.max_def
        f: (j if i <= j else i) == j = L.if_P(h)
        e: max(i, j) == j = by(d, f)
        r1: j <= max(i, j) = by(linarith, e)
    else:
        h2: ~(i <= j) = auto
        d2: max(i, j) == (j if i <= j else i) = L.max_def
        f2: (j if i <= j else i) == i = L.if_not_P(h2)
        e2: max(i, j) == i = by(d2, f2)
        r2: j <= max(i, j) = by(linarith, e2, h2)
    return auto


@theorem(theory="polish_spaces")
def polish_mcauchy_parts(m: "'a metric", u: Fn[nat, a]):
    """A sequence is Cauchy when its terms are in the space and are eventually within every distance of each other."""
    show(mcauchy(m, u) == (all(u(n) in mspace(m) for n in nat) and all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(m, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real)))
    return L.mcauchy_def


@theorem(theory="polish_spaces")
def convergent_imp_mcauchy(m: "'a metric", u: Fn[nat, a], l: a):
    """A convergent sequence is Cauchy."""
    given(hu=all(u(n) in mspace(m) for n in nat), h=limitin(mtopology(m), u, l, sequentially))
    show(mcauchy(m, u))
    d: l in mspace(m) and all(implies(0 < e, any(all(implies(N <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) for n in nat) for N in nat)) for e in real) = by(L.polish_limitin_seq, h)
    ls: l in mspace(m) = auto
    dd: all(implies(0 < e, any(all(implies(N <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) for n in nat) for N in nat)) for e in real) = auto
    for e in real:
        if 0 < e:
            h2: 0 < e / 2 = linarith
            w: any(all(implies(N <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e / 2) for n in nat) for N in nat) = dd(e / 2)
            N, hN = choose(w)
            for i in nat:
                for j in nat:
                    if N <= i:
                        if N <= j:
                            ni: N <= i = auto
                            nj: N <= j = auto
                            a1: implies(N <= i, u(i) in mspace(m) and mdist(m, Pair(u(i), l)) < e / 2) = hN(i)
                            a2: implies(N <= j, u(j) in mspace(m) and mdist(m, Pair(u(j), l)) < e / 2) = hN(j)
                            b1: u(i) in mspace(m) and mdist(m, Pair(u(i), l)) < e / 2 = by(a1, ni)
                            b2: u(j) in mspace(m) and mdist(m, Pair(u(j), l)) < e / 2 = by(a2, nj)
                            ui: u(i) in mspace(m) = auto
                            uj: u(j) in mspace(m) = auto
                            d1: mdist(m, Pair(u(i), l)) < e / 2 = auto
                            d2: mdist(m, Pair(u(j), l)) < e / 2 = auto
                            sy: mdist(m, Pair(l, u(j))) == mdist(m, Pair(u(j), l)) = L.mdist_sym
                            tr: mdist(m, Pair(u(i), u(j))) <= mdist(m, Pair(u(i), l)) + mdist(m, Pair(l, u(j))) = L.mdist_triangle
                            r: mdist(m, Pair(u(i), u(j))) < e = by(linarith, sy, tr, d1, d2)
            al: all(implies(N <= i, implies(N <= j, mdist(m, Pair(u(i), u(j))) < e)) for i in nat for j in nat) = auto
            ex: any(all(implies(M <= i, implies(M <= j, mdist(m, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for M in nat) = by(al, witness=N)
    c: all(u(n) in mspace(m) for n in nat) and all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(m, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real) = auto
    return by(L.polish_mcauchy_parts, c)


@theorem(theory="polish_spaces")
def mcauchy_convergent_subsequence(m: "'a metric", u: Fn[nat, a], r: Fn[nat, nat], l: a):
    """A Cauchy sequence with a convergent subsequence converges to the same limit."""
    given(hu=mcauchy(m, u), hr=all(implies(i < j, r(i) < r(j)) for i in nat for j in nat), h=limitin(mtopology(m), lambda n: u(r(n)), l, sequentially))
    show(limitin(mtopology(m), u, l, sequentially))
    cp: all(u(n) in mspace(m) for n in nat) and all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(m, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real) = by(L.polish_mcauchy_parts, hu)
    um: all(u(n) in mspace(m) for n in nat) = auto
    cc: all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(m, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real) = auto
    d: l in mspace(m) and all(implies(0 < e, any(all(implies(N <= n, u(r(n)) in mspace(m) and mdist(m, Pair(u(r(n)), l)) < e) for n in nat) for N in nat)) for e in real) = by(L.polish_limitin_seq, h)
    ls: l in mspace(m) = auto
    dd: all(implies(0 < e, any(all(implies(N <= n, u(r(n)) in mspace(m) and mdist(m, Pair(u(r(n)), l)) < e) for n in nat) for N in nat)) for e in real) = auto
    for e in real:
        if 0 < e:
            h2: 0 < e / 2 = linarith
            w1: any(all(implies(N <= i, implies(N <= j, mdist(m, Pair(u(i), u(j))) < e / 2)) for i in nat for j in nat) for N in nat) = cc(e / 2)
            w2: any(all(implies(N <= n, u(r(n)) in mspace(m) and mdist(m, Pair(u(r(n)), l)) < e / 2) for n in nat) for N in nat) = dd(e / 2)
            N1, hN1 = choose(w1)
            N2, hN2 = choose(w2)
            for n in nat:
                if N1 <= n:
                    nn: N1 <= n = auto
                    k = max(N1, N2)
                    k1: N1 <= max(N1, N2) = L.polish_le_nat_max_left
                    k2: N2 <= max(N1, N2) = L.polish_le_nat_max_right
                    rg: max(N1, N2) <= r(max(N1, N2)) = L.seq_strict_mono_ge(hr)
                    rk: N1 <= r(max(N1, N2)) = by(linarith, k1, rg)
                    a1: implies(N2 <= max(N1, N2), u(r(max(N1, N2))) in mspace(m) and mdist(m, Pair(u(r(max(N1, N2))), l)) < e / 2) = hN2(max(N1, N2))
                    b1: u(r(max(N1, N2))) in mspace(m) and mdist(m, Pair(u(r(max(N1, N2))), l)) < e / 2 = by(a1, k2)
                    urm: u(r(max(N1, N2))) in mspace(m) = auto
                    d2: mdist(m, Pair(u(r(max(N1, N2))), l)) < e / 2 = auto
                    a2: implies(N1 <= n, implies(N1 <= r(max(N1, N2)), mdist(m, Pair(u(n), u(r(max(N1, N2))))) < e / 2)) = hN1(n, r(max(N1, N2)))
                    d1: mdist(m, Pair(u(n), u(r(max(N1, N2))))) < e / 2 = by(a2, nn, rk)
                    un: u(n) in mspace(m) = um(n)
                    tr: mdist(m, Pair(u(n), l)) <= mdist(m, Pair(u(n), u(r(max(N1, N2))))) + mdist(m, Pair(u(r(max(N1, N2))), l)) = L.mdist_triangle
                    res: mdist(m, Pair(u(n), l)) < e = by(linarith, tr, d1, d2)
                    res2: u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e = auto
            al: all(implies(N1 <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) for n in nat) = auto
            ex: any(all(implies(M <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) for n in nat) for M in nat) = by(al, witness=N1)
    g: l in mspace(m) and all(implies(0 < e, any(all(implies(N <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) for n in nat) for N in nat)) for e in real) = auto
    return by(L.polish_limitin_seq, g)


@theorem(theory="polish_spaces")
def mcomplete_real_euclidean_metric():
    """The real line is complete."""
    show(mcomplete(real_euclidean_metric))
    R = real_euclidean_metric
    for u in real_seqs:
        if mcauchy(R, u):
            hu: mcauchy(R, u) = auto
            cp: all(u(n) in mspace(R) for n in nat) and all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(R, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real) = by(L.polish_mcauchy_parts, hu)
            cc: all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(R, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real) = auto
            one: 0 < real(1) = linarith
            w: any(all(implies(N <= i, implies(N <= j, mdist(R, Pair(u(i), u(j))) < real(1))) for i in nat for j in nat) for N in nat) = cc(real(1))
            N, hN = choose(w)
            I = {n for n in nat if n <= N}
            for n in nat:
                mem: (n in I) == (n <= N) = L.member_collect
            fin: finite(I) = L.finite_natseg_le
            S = image(lambda n: abs(u(n)), I)
            fin2: finite(image(lambda n: abs(u(n)), I)) = L.finite_image
            Nle: N <= N = linarith
            inN: N in I = by(mem, Nle)
            inS: abs(u(N)) in image(lambda n: abs(u(n)), I) = L.image_collectI
            ne: ~(image(lambda n: abs(u(n)), I) == Set[real]()) = by(blast, inS)
            sf: sup(image(lambda n: abs(u(n)), I)) in image(lambda n: abs(u(n)), I) and all(implies(y in image(lambda n: abs(u(n)), I), y <= sup(image(lambda n: abs(u(n)), I))) for y in real) = L.sup_finite(fin2, ne)
            top: all(implies(y in image(lambda n: abs(u(n)), I), y <= sup(image(lambda n: abs(u(n)), I))) for y in real) = L.conjD2(sf)
            B = sup(image(lambda n: abs(u(n)), I)) + 1
            tN: abs(u(N)) <= sup(image(lambda n: abs(u(n)), I)) = by(top, inS)
            for n in nat:
                if n <= N:
                    a1: n <= N = auto
                    an: n in I = by(mem, a1)
                    bn: abs(u(n)) in image(lambda n: abs(u(n)), I) = L.image_collectI
                    t1: abs(u(n)) <= sup(image(lambda n: abs(u(n)), I)) = by(top, bn)
                    r1: abs(u(n)) <= sup(image(lambda n: abs(u(n)), I)) + 1 = by(linarith, t1)
                else:
                    a2: N <= n = linarith
                    c1: implies(N <= n, implies(N <= N, mdist(R, Pair(u(n), u(N))) < real(1))) = hN(n, N)
                    c2: mdist(R, Pair(u(n), u(N))) < real(1) = by(c1, a2, Nle)
                    dd: mdist(R, Pair(u(n), u(N))) == abs(u(N) - u(n)) = L.mdist_real_euclidean_metric
                    d3: abs(u(N) - u(n)) < 1 = by(linarith, c2, dd)
                    d4: -real(1) < u(N) - u(n) and u(N) - u(n) < real(1) = by(L.real_abs_lt, d3)
                    d5: -sup(image(lambda n: abs(u(n)), I)) <= u(N) and u(N) <= sup(image(lambda n: abs(u(n)), I)) = by(L.real_abs_bounds, tN)
                    d6: -(sup(image(lambda n: abs(u(n)), I)) + 1) <= u(n) and u(n) <= sup(image(lambda n: abs(u(n)), I)) + 1 = by(linarith, d4, d5)
                    r2: abs(u(n)) <= sup(image(lambda n: abs(u(n)), I)) + 1 = by(L.real_abs_bounds, d6)
                res: abs(u(n)) <= sup(image(lambda n: abs(u(n)), I)) + 1 = auto
            for n in nat:
                bnd: abs(u(n)) <= sup(image(lambda n: abs(u(n)), I)) + 1 = auto
                b2: -(sup(image(lambda n: abs(u(n)), I)) + 1) <= u(n) and u(n) <= sup(image(lambda n: abs(u(n)), I)) + 1 = by(L.real_abs_bounds, bnd)
                e: real_closed_interval(-(sup(image(lambda n: abs(u(n)), I)) + 1), sup(image(lambda n: abs(u(n)), I)) + 1) == {p for p in real if -(sup(image(lambda n: abs(u(n)), I)) + 1) <= p and p <= sup(image(lambda n: abs(u(n)), I)) + 1} = L.real_closed_interval_def
                c: (u(n) in {p for p in real if -(sup(image(lambda n: abs(u(n)), I)) + 1) <= p and p <= sup(image(lambda n: abs(u(n)), I)) + 1}) == (-(sup(image(lambda n: abs(u(n)), I)) + 1) <= u(n) and u(n) <= sup(image(lambda n: abs(u(n)), I)) + 1) = L.member_collect
                mm: u(n) in real_closed_interval(-(sup(image(lambda n: abs(u(n)), I)) + 1), sup(image(lambda n: abs(u(n)), I)) + 1) = by(auto, e, c, b2)
            inI: all(u(n) in real_closed_interval(-(sup(image(lambda n: abs(u(n)), I)) + 1), sup(image(lambda n: abs(u(n)), I)) + 1) for n in nat) = auto
            cpt: real_compact(real_closed_interval(-(sup(image(lambda n: abs(u(n)), I)) + 1), sup(image(lambda n: abs(u(n)), I)) + 1)) = L.real_compact_interval
            sub: any(l in real_closed_interval(-(sup(image(lambda n: abs(u(n)), I)) + 1), sup(image(lambda n: abs(u(n)), I)) + 1) and any(all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and tendsto_real(lambda n: u(r(n)), l, sequentially) for r in nat_maps) for l in real) = L.real_compact_subsequence(cpt, inI)
            l, hl = choose(sub)
            hl2: any(all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and tendsto_real(lambda n: u(r(n)), l, sequentially) for r in nat_maps) = auto
            r, hr = choose(hl2)
            rm: all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) = auto
            tr: tendsto_real(lambda n: u(r(n)), l, sequentially) = auto
            ts: all(implies(0 < e, any(all(implies(N <= n, abs(u(r(n)) - l) < e) for n in nat) for N in nat)) for e in real) = by(L.reallim_sequentially, tr)
            for e in real:
                if 0 < e:
                    w2: any(all(implies(M <= n, abs(u(r(n)) - l) < e) for n in nat) for M in nat) = ts(e)
                    M, hM = choose(w2)
                    for n in nat:
                        if M <= n:
                            mn: M <= n = auto
                            i: implies(M <= n, abs(u(r(n)) - l) < e) = hM(n)
                            a3: abs(u(r(n)) - l) < e = by(i, mn)
                            dd2: mdist(R, Pair(u(r(n)), l)) == abs(l - u(r(n))) = L.mdist_real_euclidean_metric
                            sp: mspace(R) == Set[real].univ = L.mspace_real_euclidean_metric
                            iu: u(r(n)) in Set[real].univ = L.member_univ
                            im: u(r(n)) in mspace(R) = by(sp, iu)
                            a4: mdist(R, Pair(u(r(n)), l)) < e = by(linarith, dd2, a3)
                            a5: u(r(n)) in mspace(R) and mdist(R, Pair(u(r(n)), l)) < e = auto
                    al: all(implies(M <= n, u(r(n)) in mspace(R) and mdist(R, Pair(u(r(n)), l)) < e) for n in nat) = auto
                    ex: any(all(implies(K <= n, u(r(n)) in mspace(R) and mdist(R, Pair(u(r(n)), l)) < e) for n in nat) for K in nat) = by(al, witness=M)
            sp2: mspace(R) == Set[real].univ = L.mspace_real_euclidean_metric
            lu: l in Set[real].univ = L.member_univ
            lm: l in mspace(R) = by(sp2, lu)
            g: l in mspace(R) and all(implies(0 < e, any(all(implies(N <= n, u(r(n)) in mspace(R) and mdist(R, Pair(u(r(n)), l)) < e) for n in nat) for N in nat)) for e in real) = auto
            lim: limitin(mtopology(R), lambda n: u(r(n)), l, sequentially) = by(L.polish_limitin_seq, g)
            full: limitin(mtopology(R), u, l, sequentially) = L.mcauchy_convergent_subsequence(hu, rm, lim)
            ex3: any(limitin(mtopology(R), u, x, sequentially) for x in real) = by(full, witness=l)
    all1: all(implies(mcauchy(R, u), any(limitin(mtopology(R), u, x, sequentially) for x in real)) for u in real_seqs) = auto
    return by(L.mcomplete_def, all1)


@theorem(theory="polish_spaces")
def polish_closed_in_limit(m: "'a metric", s: Set[a], u: Fn[nat, a], l: a):
    """A closed set contains the limits of its sequences."""
    given(hc=closed_in(mtopology(m), s), hu=all(u(n) in s for n in nat), h=limitin(mtopology(m), u, l, sequentially))
    show(l in s)
    d: l in mspace(m) and all(implies(0 < e, any(all(implies(N <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) for n in nat) for N in nat)) for e in real) = by(L.polish_limitin_seq, h)
    ls: l in mspace(m) = auto
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    cd: s <= topspace(mtopology(m)) and open_in(mtopology(m), diff(topspace(mtopology(m)), s)) = by(L.closed_in_def, hc)
    od: open_in(mtopology(m), diff(topspace(mtopology(m)), s)) = auto
    od2: open_in(mtopology(m), diff(mspace(m), s)) = by(tp, od)
    if l in s:
        r0: l in s = auto
    else:
        nl: ~(l in s) = auto
        md: (l in diff(mspace(m), s)) == (l in mspace(m) and ~(l in s)) = L.member_diff
        ld: l in diff(mspace(m), s) = by(auto, md, ls, nl)
        lf: l in topspace(mtopology(m)) and all(implies(open_in(mtopology(m), v) and l in v, eventually(lambda n: u(n) in v, sequentially)) for v in polish_sets) = by(L.limitin_def, h)
        la: all(implies(open_in(mtopology(m), v) and l in v, eventually(lambda n: u(n) in v, sequentially)) for v in polish_sets) = auto
        i: implies(open_in(mtopology(m), diff(mspace(m), s)) and l in diff(mspace(m), s), eventually(lambda n: u(n) in diff(mspace(m), s), sequentially)) = la(diff(mspace(m), s))
        both: open_in(mtopology(m), diff(mspace(m), s)) and l in diff(mspace(m), s) = auto
        ev: eventually(lambda n: u(n) in diff(mspace(m), s), sequentially) = by(i, both)
        ex: any(u(n) in diff(mspace(m), s) for n in nat) = L.eventually_happens_sequentially(ev)
        n, hn = choose(ex)
        md2: (u(n) in diff(mspace(m), s)) == (u(n) in mspace(m) and ~(u(n) in s)) = L.member_diff
        a1: ~(u(n) in s) = by(auto, md2, hn)
        a2: u(n) in s = hu(n)
        no: False = by(auto, a1, a2)
        r1: l in s = auto
    return auto


@theorem(theory="polish_spaces")
def polish_closed_in_seq(m: "'a metric", s: Set[a]):
    """A set that contains the limits of its sequences is closed."""
    given(hs=s <= mspace(m), h=all(implies(all(u(n) in s for n in nat), implies(limitin(mtopology(m), u, l, sequentially), l in s)) for u in pt_seqs for l in pts_a))
    show(closed_in(mtopology(m), s))
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    D = diff(mspace(m), s)
    for x in pts_a:
        md: (x in diff(mspace(m), s)) == (x in mspace(m) and ~(x in s)) = L.member_diff
    for x in pts_a:
        if x in diff(mspace(m), s):
            xd: x in diff(mspace(m), s) = auto
            x1: x in mspace(m) and ~(x in s) = by(md, xd)
            xm: x in mspace(m) = auto
            xn: ~(x in s) = auto
            if any(0 < r and mball(m, Pair(x, r)) <= diff(mspace(m), s) for r in real):
                got: any(0 < r and mball(m, Pair(x, r)) <= diff(mspace(m), s) for r in real) = auto
            else:
                none: ~any(0 < r and mball(m, Pair(x, r)) <= diff(mspace(m), s) for r in real) = auto
                for n in nat:
                    iv: 0 < 1 / (real(n) + 1) and 1 / (real(n) + 1) <= 1 = L.polish_inv_suc
                    iv1: 0 < 1 / (real(n) + 1) = L.conjD1(iv)
                    if any(y in s and y in mball(m, Pair(x, 1 / (real(n) + 1))) for y in pts_a):
                        ok: any(y in s and y in mball(m, Pair(x, 1 / (real(n) + 1))) for y in pts_a) = auto
                    else:
                        nok: ~any(y in s and y in mball(m, Pair(x, 1 / (real(n) + 1))) for y in pts_a) = auto
                        for y in pts_a:
                            if y in mball(m, Pair(x, 1 / (real(n) + 1))):
                                yb: y in mball(m, Pair(x, 1 / (real(n) + 1))) = auto
                                i1: (y in mball(m, Pair(x, 1 / (real(n) + 1)))) == (x in mspace(m) and y in mspace(m) and mdist(m, Pair(x, y)) < 1 / (real(n) + 1)) = L.in_mball
                                yall: x in mspace(m) and y in mspace(m) and mdist(m, Pair(x, y)) < 1 / (real(n) + 1) = by(i1, yb)
                                ym: y in mspace(m) = auto
                                if y in s:
                                    ys: y in s = auto
                                    pr: y in s and y in mball(m, Pair(x, 1 / (real(n) + 1))) = auto
                                    ex: any(z in s and z in mball(m, Pair(x, 1 / (real(n) + 1))) for z in pts_a) = by(pr, witness=y)
                                    no0: False = by(auto, ex, nok)
                                ys2: ~(y in s) = auto
                                md3: (y in diff(mspace(m), s)) == (y in mspace(m) and ~(y in s)) = L.member_diff
                                yd: y in diff(mspace(m), s) = by(auto, md3, ym, ys2)
                        bs: mball(m, Pair(x, 1 / (real(n) + 1))) <= diff(mspace(m), s) = L.subsetI
                        pr2: 0 < 1 / (real(n) + 1) and mball(m, Pair(x, 1 / (real(n) + 1))) <= diff(mspace(m), s) = auto
                        ex2: any(0 < r and mball(m, Pair(x, r)) <= diff(mspace(m), s) for r in real) = by(pr2, witness=1 / (real(n) + 1))
                        no1: False = by(auto, ex2, none)
                        ok2: any(y in s and y in mball(m, Pair(x, 1 / (real(n) + 1))) for y in pts_a) = auto
                    fin: any(y in s and y in mball(m, Pair(x, 1 / (real(n) + 1))) for y in pts_a) = auto
                u = Fn[nat, "'a"](lambda n: Some(Pred[a](lambda y: y in s and y in mball(m, Pair(x, 1 / (real(n) + 1))))))
                for n in nat:
                    ex3: any(y in s and y in mball(m, Pair(x, 1 / (real(n) + 1))) for y in pts_a) = fin(n)
                    wex3, hwex3 = choose(ex3)
                    pick: Some(Pred[a](lambda y: y in s and y in mball(m, Pair(x, 1 / (real(n) + 1))))) in s and Some(Pred[a](lambda y: y in s and y in mball(m, Pair(x, 1 / (real(n) + 1))))) in mball(m, Pair(x, 1 / (real(n) + 1))) = L.someI(P=Pred[a](lambda y: y in s and y in mball(m, Pair(x, 1 / (real(n) + 1)))), x=wex3)
                    us: u(n) in s = L.conjD1(pick)
                for n in nat:
                    ex4: any(y in s and y in mball(m, Pair(x, 1 / (real(n) + 1))) for y in pts_a) = fin(n)
                    wex4, hwex4 = choose(ex4)
                    pick2: Some(Pred[a](lambda y: y in s and y in mball(m, Pair(x, 1 / (real(n) + 1))))) in s and Some(Pred[a](lambda y: y in s and y in mball(m, Pair(x, 1 / (real(n) + 1))))) in mball(m, Pair(x, 1 / (real(n) + 1))) = L.someI(P=Pred[a](lambda y: y in s and y in mball(m, Pair(x, 1 / (real(n) + 1)))), x=wex4)
                    ub: u(n) in mball(m, Pair(x, 1 / (real(n) + 1))) = L.conjD2(pick2)
                uall: all(u(n) in s for n in nat) = auto
                for e in real:
                    if 0 < e:
                        sm: any(1 / (real(N) + 1) < e for N in nat) = L.polish_small_inv
                        N, hN = choose(sm)
                        for n in nat:
                            if N <= n:
                                Nn: N <= n = auto
                                mono: 1 / (real(n) + 1) <= 1 / (real(N) + 1) = L.polish_inv_suc_mono(Nn)
                                b0: u(n) in mball(m, Pair(x, 1 / (real(n) + 1))) = ub(n)
                                i2: (u(n) in mball(m, Pair(x, 1 / (real(n) + 1)))) == (x in mspace(m) and u(n) in mspace(m) and mdist(m, Pair(x, u(n))) < 1 / (real(n) + 1)) = L.in_mball
                                al: x in mspace(m) and u(n) in mspace(m) and mdist(m, Pair(x, u(n))) < 1 / (real(n) + 1) = by(i2, b0)
                                um: u(n) in mspace(m) = auto
                                dl: mdist(m, Pair(x, u(n))) < 1 / (real(n) + 1) = auto
                                sy: mdist(m, Pair(u(n), x)) == mdist(m, Pair(x, u(n))) = L.mdist_sym
                                dr: mdist(m, Pair(u(n), x)) < e = by(linarith, sy, dl, mono, hN)
                                pr3: u(n) in mspace(m) and mdist(m, Pair(u(n), x)) < e = auto
                        al2: all(implies(N <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), x)) < e) for n in nat) = auto
                        ex5: any(all(implies(M <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), x)) < e) for n in nat) for M in nat) = by(al2, witness=N)
                g: x in mspace(m) and all(implies(0 < e, any(all(implies(N <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), x)) < e) for n in nat) for N in nat)) for e in real) = auto
                lim: limitin(mtopology(m), u, x, sequentially) = by(L.polish_limitin_seq, g)
                i4: implies(all(u(n) in s for n in nat), implies(limitin(mtopology(m), u, x, sequentially), x in s)) = h(u, x)
                xs: x in s = by(i4, uall, lim)
                no2: False = by(auto, xs, xn)
                got2: any(0 < r and mball(m, Pair(x, r)) <= diff(mspace(m), s) for r in real) = auto
            res: any(0 < r and mball(m, Pair(x, r)) <= diff(mspace(m), s) for r in real) = auto
    for x in pts_a:
        if x in diff(mspace(m), s):
            z1: x in diff(mspace(m), s) = auto
            z2: x in mspace(m) and ~(x in s) = by(md, z1)
            z3: x in mspace(m) = auto
    Dsub: diff(mspace(m), s) <= mspace(m) = L.subsetI
    o: diff(mspace(m), s) <= mspace(m) and all(implies(x in diff(mspace(m), s), any(0 < r and mball(m, Pair(x, r)) <= diff(mspace(m), s) for r in real)) for x in pts_a) = auto
    od: open_in(mtopology(m), diff(mspace(m), s)) = by(L.open_in_mtopology, o)
    od2: open_in(mtopology(m), diff(topspace(mtopology(m)), s)) = by(tp, od)
    ss: s <= topspace(mtopology(m)) = by(tp, hs)
    both: s <= topspace(mtopology(m)) and open_in(mtopology(m), diff(topspace(mtopology(m)), s)) = auto
    return by(L.closed_in_def, both)


@theorem(theory="polish_spaces")
def polish_limitin_submetric(m: "'a metric", s: Set[a], u: Fn[nat, a], l: a):
    """A sequence in a subset converges in the subspace exactly when it converges in the space to a point of the subset."""
    given(hu=all(u(n) in s for n in nat), hl=l in s)
    show(limitin(mtopology(submetric(m, s)), u, l, sequentially) == limitin(mtopology(m), u, l, sequentially))
    k = submetric(m, s)
    sp: mspace(k) == s & mspace(m) = L.mspace_submetric
    dd: mdist(k) == mdist(m) = L.mdist_submetric
    a1: limitin(mtopology(k), u, l, sequentially) == (l in mspace(k) and all(implies(0 < e, any(all(implies(N <= n, u(n) in mspace(k) and mdist(k, Pair(u(n), l)) < e) for n in nat) for N in nat)) for e in real)) = L.polish_limitin_seq
    a2: limitin(mtopology(m), u, l, sequentially) == (l in mspace(m) and all(implies(0 < e, any(all(implies(N <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) for n in nat) for N in nat)) for e in real)) = L.polish_limitin_seq
    for n in nat:
        us: u(n) in s = hu(n)
        mi: (u(n) in s & mspace(m)) == (u(n) in s and u(n) in mspace(m)) = L.member_inter_iff
        q: (u(n) in mspace(k)) == (u(n) in mspace(m)) = by(auto, sp, mi, us)
    ml: (l in s & mspace(m)) == (l in s and l in mspace(m)) = L.member_inter_iff
    ql: (l in mspace(k)) == (l in mspace(m)) = by(auto, sp, ml, hl)
    for e in real:
        for N in nat:
            for n in nat:
                q1: (u(n) in mspace(k)) == (u(n) in mspace(m)) = q(n)
                q2: mdist(k, Pair(u(n), l)) == mdist(m, Pair(u(n), l)) = by(dd)
                q3: implies(N <= n, u(n) in mspace(k) and mdist(k, Pair(u(n), l)) < e) == implies(N <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) = by(q1, q2)
            q4: all(implies(N <= n, u(n) in mspace(k) and mdist(k, Pair(u(n), l)) < e) for n in nat) == all(implies(N <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) for n in nat) = by(q3)
        q5: any(all(implies(N <= n, u(n) in mspace(k) and mdist(k, Pair(u(n), l)) < e) for n in nat) for N in nat) == any(all(implies(N <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) for n in nat) for N in nat) = by(q4)
    q6: all(implies(0 < e, any(all(implies(N <= n, u(n) in mspace(k) and mdist(k, Pair(u(n), l)) < e) for n in nat) for N in nat)) for e in real) == all(implies(0 < e, any(all(implies(N <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) for n in nat) for N in nat)) for e in real) = by(q5)
    return by(auto, a1, a2, ql, q6)


@theorem(theory="polish_spaces")
def mcauchy_submetric(m: "'a metric", s: Set[a], u: Fn[nat, a]):
    """A sequence is Cauchy in a subspace exactly when it lies in the subset and is Cauchy in the space."""
    show(mcauchy(submetric(m, s), u) == (all(u(n) in s for n in nat) and mcauchy(m, u)))
    k = submetric(m, s)
    sp: mspace(k) == s & mspace(m) = L.mspace_submetric
    dd: mdist(k) == mdist(m) = L.mdist_submetric
    c1: mcauchy(k, u) == (all(u(n) in mspace(k) for n in nat) and all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(k, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real)) = L.polish_mcauchy_parts
    c2: mcauchy(m, u) == (all(u(n) in mspace(m) for n in nat) and all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(m, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real)) = L.polish_mcauchy_parts
    for n in nat:
        mi: (u(n) in s & mspace(m)) == (u(n) in s and u(n) in mspace(m)) = L.member_inter_iff
        q: (u(n) in mspace(k)) == (u(n) in s and u(n) in mspace(m)) = by(auto, sp, mi)
    qa: all(u(n) in mspace(k) for n in nat) == (all(u(n) in s for n in nat) and all(u(n) in mspace(m) for n in nat)) = by(blast, q)
    for e in real:
        for N in nat:
            for i in nat:
                for j in nat:
                    q1: implies(N <= i, implies(N <= j, mdist(k, Pair(u(i), u(j))) < e)) == implies(N <= i, implies(N <= j, mdist(m, Pair(u(i), u(j))) < e)) = by(dd)
            q2: all(implies(N <= i, implies(N <= j, mdist(k, Pair(u(i), u(j))) < e)) for i in nat for j in nat) == all(implies(N <= i, implies(N <= j, mdist(m, Pair(u(i), u(j))) < e)) for i in nat for j in nat) = by(q1)
        q3: any(all(implies(N <= i, implies(N <= j, mdist(k, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for N in nat) == any(all(implies(N <= i, implies(N <= j, mdist(m, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for N in nat) = by(q2)
    q4: all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(k, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real) == all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(m, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real) = by(q3)
    return by(auto, c1, c2, qa, q4)


@theorem(theory="polish_spaces")
def closed_imp_mcomplete_submetric(m: "'a metric", s: Set[a]):
    """A closed subset of a complete space is complete."""
    given(hm=mcomplete(m), hc=closed_in(mtopology(m), s))
    show(mcomplete(submetric(m, s)))
    k = submetric(m, s)
    all_m: all(implies(mcauchy(m, v), any(limitin(mtopology(m), v, l, sequentially) for l in pts_a)) for v in pt_seqs) = by(L.mcomplete_def, hm)
    for u in pt_seqs:
        if mcauchy(k, u):
            hu: mcauchy(k, u) = auto
            h2: all(u(n) in s for n in nat) and mcauchy(m, u) = by(L.mcauchy_submetric, hu)
            us: all(u(n) in s for n in nat) = auto
            um: mcauchy(m, u) = auto
            i: implies(mcauchy(m, u), any(limitin(mtopology(m), u, l, sequentially) for l in pts_a)) = all_m(u)
            ex: any(limitin(mtopology(m), u, l, sequentially) for l in pts_a) = by(i, um)
            l, hl = choose(ex)
            ls: l in s = L.polish_closed_in_limit(hc, us, hl)
            eq: limitin(mtopology(k), u, l, sequentially) == limitin(mtopology(m), u, l, sequentially) = L.polish_limitin_submetric(us, ls)
            lk: limitin(mtopology(k), u, l, sequentially) = by(auto, eq, hl)
            ex2: any(limitin(mtopology(k), u, x, sequentially) for x in pts_a) = by(lk, witness=l)
    all1: all(implies(mcauchy(k, u), any(limitin(mtopology(k), u, x, sequentially) for x in pts_a)) for u in pt_seqs) = auto
    return by(L.mcomplete_def, all1)


@theorem(theory="polish_spaces")
def mcomplete_imp_closed_in(m: "'a metric", s: Set[a]):
    """A complete subset of a metric space is closed."""
    given(hs=s <= mspace(m), hc=mcomplete(submetric(m, s)))
    show(closed_in(mtopology(m), s))
    k = submetric(m, s)
    all_k: all(implies(mcauchy(k, v), any(limitin(mtopology(k), v, l, sequentially) for l in pts_a)) for v in pt_seqs) = by(L.mcomplete_def, hc)
    for u in pt_seqs:
        for l in pts_a:
            if all(u(n) in s for n in nat):
                if limitin(mtopology(m), u, l, sequentially):
                    us: all(u(n) in s for n in nat) = auto
                    lim: limitin(mtopology(m), u, l, sequentially) = auto
                    for n in nat:
                        u1: u(n) in s = us(n)
                        u2: u(n) in mspace(m) = by(L.subsetE, hs, u1)
                    um: all(u(n) in mspace(m) for n in nat) = auto
                    cm: mcauchy(m, u) = L.convergent_imp_mcauchy(um, lim)
                    both: all(u(n) in s for n in nat) and mcauchy(m, u) = auto
                    ck: mcauchy(k, u) = by(L.mcauchy_submetric, both)
                    i: implies(mcauchy(k, u), any(limitin(mtopology(k), u, x, sequentially) for x in pts_a)) = all_k(u)
                    ex: any(limitin(mtopology(k), u, x, sequentially) for x in pts_a) = by(i, ck)
                    y, hy = choose(ex)
                    d: y in mspace(k) and all(implies(0 < e, eventually(lambda n: u(n) in mspace(k) and mdist(k, Pair(u(n), y)) < e, sequentially)) for e in real) = by(L.limitin_metric, hy)
                    yk: y in mspace(k) = auto
                    sp: mspace(k) == s & mspace(m) = L.mspace_submetric
                    yk2: y in s & mspace(m) = by(sp, yk)
                    ys: y in s = by(blast, yk2)
                    eq: limitin(mtopology(k), u, y, sequentially) == limitin(mtopology(m), u, y, sequentially) = L.polish_limitin_submetric(us, ys)
                    ly: limitin(mtopology(m), u, y, sequentially) = by(auto, eq, hy)
                    nt: ~trivial_limit(sequentially) = L.trivial_limit_sequentially
                    same: y == l = L.limitin_metric_unique(nt, ly, lim)
                    res: l in s = by(same, ys)
    h: all(implies(all(u(n) in s for n in nat), implies(limitin(mtopology(m), u, l, sequentially), l in s)) for u in pt_seqs for l in pts_a) = auto
    return L.polish_closed_in_seq(hs, h)


@theorem(theory="polish_spaces")
def mcomplete_submetric(m: "'a metric", s: Set[a]):
    """A subset of a complete space is complete exactly when it is closed."""
    given(hm=mcomplete(m), hs=s <= mspace(m))
    show(mcomplete(submetric(m, s)) == closed_in(mtopology(m), s))
    if mcomplete(submetric(m, s)):
        c: mcomplete(submetric(m, s)) = auto
        r1: closed_in(mtopology(m), s) = L.mcomplete_imp_closed_in(hs, c)
    if closed_in(mtopology(m), s):
        d: closed_in(mtopology(m), s) = auto
        r2: mcomplete(submetric(m, s)) = L.closed_imp_mcomplete_submetric(hm, d)
    return auto


@theorem(theory="polish_spaces")
def mcomplete_prod_metric(m: "'a metric", k: "'b metric"):
    """The product of two complete spaces is complete."""
    given(hm=mcomplete(m), hk=mcomplete(k))
    show(mcomplete(prod_metric(m, k)))
    pm = prod_metric(m, k)
    am: all(implies(mcauchy(m, v), any(limitin(mtopology(m), v, l, sequentially) for l in pts_a)) for v in pt_seqs) = by(L.mcomplete_def, hm)
    ak: all(implies(mcauchy(k, v), any(limitin(mtopology(k), v, l, sequentially) for l in pts_b)) for v in pt_seqs_b) = by(L.mcomplete_def, hk)
    for u in prod_seqs:
        if mcauchy(pm, u):
            hu: mcauchy(pm, u) = auto
            cp: all(u(n) in mspace(pm) for n in nat) and all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(pm, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real) = by(L.polish_mcauchy_parts, hu)
            um: all(u(n) in mspace(pm) for n in nat) = auto
            cc: all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(pm, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real) = auto
            f = Fn[nat, "'a"](lambda n: pair_fst(u(n)))
            g = Fn[nat, "'b"](lambda n: pair_snd(u(n)))
            for n in nat:
                i0: u(n) in mspace(pm) = um(n)
                pp: pair_fst(u(n)) in mspace(m) and pair_snd(u(n)) in mspace(k) = by(L.polish_in_prod_mspace, i0)
                p1: pair_fst(u(n)) in mspace(m) = auto
                p2: pair_snd(u(n)) in mspace(k) = auto
            fm: all(pair_fst(u(n)) in mspace(m) for n in nat) = auto
            gm: all(pair_snd(u(n)) in mspace(k) for n in nat) = auto
            for e in real:
                if 0 < e:
                    e0: 0 < e = auto
                    w: any(all(implies(N <= i, implies(N <= j, mdist(pm, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for N in nat) = cc(e)
                    N, hN = choose(w)
                    for i in nat:
                        for j in nat:
                            if N <= i:
                                if N <= j:
                                    ni: N <= i = auto
                                    nj: N <= j = auto
                                    a1: implies(N <= i, implies(N <= j, mdist(pm, Pair(u(i), u(j))) < e)) = hN(i, j)
                                    a2: mdist(pm, Pair(u(i), u(j))) < e = by(a1, ni, nj)
                                    a3: mdist(pm, Pair(u(i), u(j))) == max(mdist(m, Pair(pair_fst(u(i)), pair_fst(u(j)))), mdist(k, Pair(pair_snd(u(i)), pair_snd(u(j))))) = L.mdist_prod_metric
                                    a4: max(mdist(m, Pair(pair_fst(u(i)), pair_fst(u(j)))), mdist(k, Pair(pair_snd(u(i)), pair_snd(u(j))))) < e = by(linarith, a2, a3)
                                    a5: mdist(m, Pair(pair_fst(u(i)), pair_fst(u(j)))) < e and mdist(k, Pair(pair_snd(u(i)), pair_snd(u(j)))) < e = by(L.real_max_lt, a4)
                                    b1: mdist(m, Pair(pair_fst(u(i)), pair_fst(u(j)))) < e = auto
                    z1: all(implies(N <= i, implies(N <= j, mdist(m, Pair(pair_fst(u(i)), pair_fst(u(j)))) < e)) for i in nat for j in nat) = auto
                    y1: any(all(implies(M <= i, implies(M <= j, mdist(m, Pair(f(i), f(j))) < e)) for i in nat for j in nat) for M in nat) = by(z1, witness=N)
            for e in real:
                if 0 < e:
                    e0: 0 < e = auto
                    w: any(all(implies(N <= i, implies(N <= j, mdist(pm, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for N in nat) = cc(e)
                    N, hN = choose(w)
                    for i in nat:
                        for j in nat:
                            if N <= i:
                                if N <= j:
                                    ni: N <= i = auto
                                    nj: N <= j = auto
                                    a1: implies(N <= i, implies(N <= j, mdist(pm, Pair(u(i), u(j))) < e)) = hN(i, j)
                                    a2: mdist(pm, Pair(u(i), u(j))) < e = by(a1, ni, nj)
                                    a3: mdist(pm, Pair(u(i), u(j))) == max(mdist(m, Pair(pair_fst(u(i)), pair_fst(u(j)))), mdist(k, Pair(pair_snd(u(i)), pair_snd(u(j))))) = L.mdist_prod_metric
                                    a4: max(mdist(m, Pair(pair_fst(u(i)), pair_fst(u(j)))), mdist(k, Pair(pair_snd(u(i)), pair_snd(u(j))))) < e = by(linarith, a2, a3)
                                    a5: mdist(m, Pair(pair_fst(u(i)), pair_fst(u(j)))) < e and mdist(k, Pair(pair_snd(u(i)), pair_snd(u(j)))) < e = by(L.real_max_lt, a4)
                                    b1: mdist(k, Pair(pair_snd(u(i)), pair_snd(u(j)))) < e = auto
                    z1: all(implies(N <= i, implies(N <= j, mdist(k, Pair(pair_snd(u(i)), pair_snd(u(j)))) < e)) for i in nat for j in nat) = auto
                    y1: any(all(implies(M <= i, implies(M <= j, mdist(k, Pair(g(i), g(j))) < e)) for i in nat for j in nat) for M in nat) = by(z1, witness=N)
            yf: all(implies(0 < e, any(all(implies(M <= i, implies(M <= j, mdist(m, Pair(f(i), f(j))) < e)) for i in nat for j in nat) for M in nat)) for e in real) = auto
            yg: all(implies(0 < e, any(all(implies(M <= i, implies(M <= j, mdist(k, Pair(g(i), g(j))) < e)) for i in nat for j in nat) for M in nat)) for e in real) = auto
            ff: all(f(n) in mspace(m) for n in nat) = by(fm)
            gg: all(g(n) in mspace(k) for n in nat) = by(gm)
            fc: all(f(n) in mspace(m) for n in nat) and all(implies(0 < e, any(all(implies(M <= i, implies(M <= j, mdist(m, Pair(f(i), f(j))) < e)) for i in nat for j in nat) for M in nat)) for e in real) = auto
            gc: all(g(n) in mspace(k) for n in nat) and all(implies(0 < e, any(all(implies(M <= i, implies(M <= j, mdist(k, Pair(g(i), g(j))) < e)) for i in nat for j in nat) for M in nat)) for e in real) = auto
            cf: mcauchy(m, f) = by(L.polish_mcauchy_parts, fc)
            cg: mcauchy(k, g) = by(L.polish_mcauchy_parts, gc)
            if1: implies(mcauchy(m, f), any(limitin(mtopology(m), f, l, sequentially) for l in pts_a)) = am(f)
            ig1: implies(mcauchy(k, g), any(limitin(mtopology(k), g, l, sequentially) for l in pts_b)) = ak(g)
            ef: any(limitin(mtopology(m), f, l, sequentially) for l in pts_a) = by(if1, cf)
            eg: any(limitin(mtopology(k), g, l, sequentially) for l in pts_b) = by(ig1, cg)
            x, hx = choose(ef)
            y, hy = choose(eg)
            dx: x in mspace(m) and all(implies(0 < e, any(all(implies(N <= n, f(n) in mspace(m) and mdist(m, Pair(f(n), x)) < e) for n in nat) for N in nat)) for e in real) = by(L.polish_limitin_seq, hx)
            dy: y in mspace(k) and all(implies(0 < e, any(all(implies(N <= n, g(n) in mspace(k) and mdist(k, Pair(g(n), y)) < e) for n in nat) for N in nat)) for e in real) = by(L.polish_limitin_seq, hy)
            xm: x in mspace(m) = auto
            ym: y in mspace(k) = auto
            dx2: all(implies(0 < e, any(all(implies(N <= n, f(n) in mspace(m) and mdist(m, Pair(f(n), x)) < e) for n in nat) for N in nat)) for e in real) = auto
            dy2: all(implies(0 < e, any(all(implies(N <= n, g(n) in mspace(k) and mdist(k, Pair(g(n), y)) < e) for n in nat) for N in nat)) for e in real) = auto
            l = Pair(x, y)
            fx: pair_fst(Pair(x, y)) == x = L.pair_fst_def_1
            sy: pair_snd(Pair(x, y)) == y = L.pair_snd_def_1
            lp: pair_fst(Pair(x, y)) in mspace(m) and pair_snd(Pair(x, y)) in mspace(k) = by(auto, fx, sy, xm, ym)
            lm: Pair(x, y) in mspace(pm) = by(L.polish_in_prod_mspace, lp)
            for e in real:
                if 0 < e:
                    w1: any(all(implies(N <= n, f(n) in mspace(m) and mdist(m, Pair(f(n), x)) < e) for n in nat) for N in nat) = dx2(e)
                    w2: any(all(implies(N <= n, g(n) in mspace(k) and mdist(k, Pair(g(n), y)) < e) for n in nat) for N in nat) = dy2(e)
                    N1, h1 = choose(w1)
                    N2, h2 = choose(w2)
                    for n in nat:
                        if max(N1, N2) <= n:
                            mx: max(N1, N2) <= n = auto
                            k1: N1 <= max(N1, N2) = L.polish_le_nat_max_left
                            k2: N2 <= max(N1, N2) = L.polish_le_nat_max_right
                            n1: N1 <= n = by(linarith, k1, mx)
                            n2: N2 <= n = by(linarith, k2, mx)
                            c1: implies(N1 <= n, f(n) in mspace(m) and mdist(m, Pair(f(n), x)) < e) = h1(n)
                            c2: implies(N2 <= n, g(n) in mspace(k) and mdist(k, Pair(g(n), y)) < e) = h2(n)
                            d1: f(n) in mspace(m) and mdist(m, Pair(f(n), x)) < e = by(c1, n1)
                            d2: g(n) in mspace(k) and mdist(k, Pair(g(n), y)) < e = by(c2, n2)
                            d3: mdist(m, Pair(pair_fst(u(n)), x)) < e = auto
                            d4: mdist(k, Pair(pair_snd(u(n)), y)) < e = auto
                            e3: mdist(pm, Pair(u(n), Pair(x, y))) == max(mdist(m, Pair(pair_fst(u(n)), pair_fst(Pair(x, y)))), mdist(k, Pair(pair_snd(u(n)), pair_snd(Pair(x, y))))) = L.mdist_prod_metric
                            e4: mdist(pm, Pair(u(n), Pair(x, y))) == max(mdist(m, Pair(pair_fst(u(n)), x)), mdist(k, Pair(pair_snd(u(n)), y))) = by(fx, sy, e3)
                            d5: mdist(m, Pair(pair_fst(u(n)), x)) < e and mdist(k, Pair(pair_snd(u(n)), y)) < e = L.conjI
                            d6: max(mdist(m, Pair(pair_fst(u(n)), x)), mdist(k, Pair(pair_snd(u(n)), y))) < e = by(L.real_max_lt, d5)
                            d7: mdist(pm, Pair(u(n), Pair(x, y))) < e = by(linarith, e4, d6)
                            uu: u(n) in mspace(pm) = um(n)
                            d8: u(n) in mspace(pm) and mdist(pm, Pair(u(n), Pair(x, y))) < e = auto
                    al: all(implies(max(N1, N2) <= n, u(n) in mspace(pm) and mdist(pm, Pair(u(n), Pair(x, y))) < e) for n in nat) = auto
                    ex: any(all(implies(M <= n, u(n) in mspace(pm) and mdist(pm, Pair(u(n), Pair(x, y))) < e) for n in nat) for M in nat) = by(al, witness=max(N1, N2))
            gl: Pair(x, y) in mspace(pm) and all(implies(0 < e, any(all(implies(N <= n, u(n) in mspace(pm) and mdist(pm, Pair(u(n), Pair(x, y))) < e) for n in nat) for N in nat)) for e in real) = auto
            lim: limitin(mtopology(pm), u, Pair(x, y), sequentially) = by(L.polish_limitin_seq, gl)
            exl: any(limitin(mtopology(pm), u, z, sequentially) for z in prod_points) = by(lim, witness=Pair(x, y))
    all1: all(implies(mcauchy(pm, u), any(limitin(mtopology(pm), u, z, sequentially) for z in prod_points)) for u in prod_seqs) = auto
    return by(L.mcomplete_def, all1)


@theorem(theory="polish_spaces")
def mcomplete_seq_metric(m: Fn[nat, "'a metric"]):
    """A countable product of complete spaces is complete."""
    given(h=all(mcomplete(m(n)) for n in nat))
    show(mcomplete(seq_metric(m)))
    sm = seq_metric(m)
    for u in seqs_of_seqs:
        if mcauchy(sm, u):
            hu: mcauchy(sm, u) = auto
            cp: all(u(n) in mspace(sm) for n in nat) and all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(sm, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real) = by(L.polish_mcauchy_parts, hu)
            um: all(u(n) in mspace(sm) for n in nat) = auto
            cc: all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(sm, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real) = auto
            for k in nat:
                for n in nat:
                    i0: u(n) in mspace(sm) = um(n)
                    al: all(u(n)(p) in mspace(m(p)) for p in nat) = by(L.polish_in_seq_mspace, i0)
                    c0: u(n)(k) in mspace(m(k)) = al(k)
                ck: all(u(n)(k) in mspace(m(k)) for n in nat) = auto
                for e in real:
                    if 0 < e:
                        e0: 0 < e = auto
                        iv: 0 < 1 / (real(k) + 1) and 1 / (real(k) + 1) <= 1 = L.polish_inv_suc
                        iv1: 0 < 1 / (real(k) + 1) = L.conjD1(iv)
                        f0: 0 < min(e, 1 / (real(k) + 1)) = by(linarith, e0, iv1)
                        fe: min(e, 1 / (real(k) + 1)) <= e = L.polish_min_le_left
                        fk: min(e, 1 / (real(k) + 1)) <= 1 / (real(k) + 1) = L.polish_min_le_right
                        w: any(all(implies(N <= i, implies(N <= j, mdist(sm, Pair(u(i), u(j))) < min(e, 1 / (real(k) + 1)))) for i in nat for j in nat) for N in nat) = cc(min(e, 1 / (real(k) + 1)))
                        N, hN = choose(w)
                        for i in nat:
                            for j in nat:
                                if N <= i:
                                    if N <= j:
                                        ni: N <= i = auto
                                        nj: N <= j = auto
                                        a1: implies(N <= i, implies(N <= j, mdist(sm, Pair(u(i), u(j))) < min(e, 1 / (real(k) + 1)))) = hN(i, j)
                                        a2: mdist(sm, Pair(u(i), u(j))) < min(e, 1 / (real(k) + 1)) = by(a1, ni, nj)
                                        a3: mdist(sm, Pair(u(i), u(j))) < 1 / (real(k) + 1) = by(linarith, a2, fk)
                                        ui: u(i) in mspace(sm) = um(i)
                                        uj: u(j) in mspace(sm) = um(j)
                                        co: u(i)(k) in mspace(m(k)) and u(j)(k) in mspace(m(k)) and mdist(m(k), Pair(u(i)(k), u(j)(k))) <= mdist(sm, Pair(u(i), u(j))) = L.polish_seq_coord(ui, uj, a3)
                                        c2: mdist(m(k), Pair(u(i)(k), u(j)(k))) <= mdist(sm, Pair(u(i), u(j))) = auto
                                        c3: mdist(m(k), Pair(u(i)(k), u(j)(k))) < e = by(linarith, c2, a2, fe)
                        z: all(implies(N <= i, implies(N <= j, mdist(m(k), Pair(u(i)(k), u(j)(k))) < e)) for i in nat for j in nat) = auto
                        y: any(all(implies(M <= i, implies(M <= j, mdist(m(k), Pair(u(i)(k), u(j)(k))) < e)) for i in nat for j in nat) for M in nat) = by(z, witness=N)
                yf: all(implies(0 < e, any(all(implies(M <= i, implies(M <= j, mdist(m(k), Pair(u(i)(k), u(j)(k))) < e)) for i in nat for j in nat) for M in nat)) for e in real) = auto
                f = Fn[nat, "'a"](lambda n: u(n)(k))
                fc: all(f(n) in mspace(m(k)) for n in nat) and all(implies(0 < e, any(all(implies(M <= i, implies(M <= j, mdist(m(k), Pair(f(i), f(j))) < e)) for i in nat for j in nat) for M in nat)) for e in real) = by(auto, ck, yf)
                cf: mcauchy(m(k), f) = by(L.polish_mcauchy_parts, fc)
                hk: mcomplete(m(k)) = h(k)
                am: all(implies(mcauchy(m(k), v), any(limitin(mtopology(m(k)), v, x, sequentially) for x in pts_a)) for v in pt_seqs) = by(L.mcomplete_def, hk)
                imp: implies(mcauchy(m(k), f), any(limitin(mtopology(m(k)), f, x, sequentially) for x in pts_a)) = am(f)
                ex: any(limitin(mtopology(m(k)), f, x, sequentially) for x in pts_a) = by(imp, cf)
                wx, hwx = choose(ex)
                lim: limitin(mtopology(m(k)), lambda j: u(j)(k), Some(Pred[a](lambda x: limitin(mtopology(m(k)), lambda j: u(j)(k), x, sequentially))), sequentially) = L.someI(P=Pred[a](lambda x: limitin(mtopology(m(k)), lambda j: u(j)(k), x, sequentially)), x=wx)
            lims: all(limitin(mtopology(m(k)), lambda j: u(j)(k), Some(Pred[a](lambda x: limitin(mtopology(m(k)), lambda j: u(j)(k), x, sequentially))), sequentially) for k in nat) = auto
            l = Fn[nat, "'a"](lambda k: Some(Pred[a](lambda x: limitin(mtopology(m(k)), lambda j: u(j)(k), x, sequentially))))
            for k in nat:
                li: limitin(mtopology(m(k)), lambda j: u(j)(k), l(k), sequentially) = lims(k)
                d: l(k) in mspace(m(k)) and all(implies(0 < e, eventually(lambda j: u(j)(k) in mspace(m(k)) and mdist(m(k), Pair(u(j)(k), l(k))) < e, sequentially)) for e in real) = by(L.limitin_metric, li)
                lk: l(k) in mspace(m(k)) = auto
            lall: all(l(k) in mspace(m(k)) for k in nat) = auto
            ls: l in mspace(sm) = by(L.polish_in_seq_mspace, lall)
            lall2: all(limitin(mtopology(m(k)), lambda j: u(j)(k), l(k), sequentially) for k in nat) = by(lims)
            for n in nat:
                i1: u(n) in mspace(sm) = um(n)
                i2: implies(true, u(n) in mspace(sm)) = auto
            evs: eventually(lambda j: u(j) in mspace(sm), sequentially) = L.always_eventually(um)
            eq: limitin(mtopology(sm), u, l, sequentially) == (l in mspace(sm) and eventually(lambda j: u(j) in mspace(sm), sequentially) and all(limitin(mtopology(m(k)), lambda j: u(j)(k), l(k), sequentially) for k in nat)) = L.limitin_seq_metric
            both: l in mspace(sm) and eventually(lambda j: u(j) in mspace(sm), sequentially) and all(limitin(mtopology(m(k)), lambda j: u(j)(k), l(k), sequentially) for k in nat) = auto
            final: limitin(mtopology(sm), u, l, sequentially) = by(eq, both)
            exl: any(limitin(mtopology(sm), u, z, sequentially) for z in seq_points) = by(final, witness=l)
    all1: all(implies(mcauchy(sm, u), any(limitin(mtopology(sm), u, z, sequentially) for z in seq_points)) for u in seqs_of_seqs) = auto
    return by(L.mcomplete_def, all1)


# The contraction principle.

@theorem(theory="polish_spaces")
def polish_rec_add1(g: "nat ⇒ 'a ⇒ 'a", x: a, n: nat):
    """The recursion step of polish_rec written with n + 1."""
    show(polish_rec(g, x, n + 1) == g(n, polish_rec(g, x, n)))
    e: polish_rec(g, x, Suc(n)) == g(n, polish_rec(g, x, n)) = L.polish_rec_def_2
    sn: n + 1 == Suc(n) = L.add_1_right
    return by(sn, e)


@theorem(theory="polish_spaces")
def polish_le_epsilon(x: real, y: real):
    """A number at most y + e for every positive e is at most y."""
    given(h=all(implies(0 < e, x <= y + e) for e in real))
    show(x <= y)
    if x <= y:
        r1: x <= y = auto
    else:
        c: y < x = linarith
        h2: 0 < (x - y) / 2 = by(linarith, c)
        i: implies(0 < (x - y) / 2, x <= y + (x - y) / 2) = h((x - y) / 2)
        k: x <= y + (x - y) / 2 = by(i, h2)
        no: False = by(linarith, k, c)
        r2: x <= y = auto
    return auto


@theorem(theory="polish_spaces")
def polish_iterate_in(m: "'a metric", f: Fn[a, a], x: a, n: nat):
    """The iterates of a map of the space into itself stay in the space."""
    given(hx=x in mspace(m), h=all(implies(y in mspace(m), f(y) in mspace(m)) for y in pts_a))
    show(polish_rec(lambda k: lambda y: f(y), x, n) in mspace(m))
    match n:
        case 0:
            e: polish_rec(lambda k: lambda y: f(y), x, 0) == x = L.polish_rec_def_1
            return by(e, hx)
        case Suc(p):
            ih = polish_iterate_in(m, f, x, p)
            e2: polish_rec(lambda k: lambda y: f(y), x, Suc(p)) == f(polish_rec(lambda k: lambda y: f(y), x, p)) = L.polish_rec_def_2
            e3: p + 1 == Suc(p) = L.add_1_right
            i: implies(polish_rec(lambda k: lambda y: f(y), x, p) in mspace(m), f(polish_rec(lambda k: lambda y: f(y), x, p)) in mspace(m)) = h(polish_rec(lambda k: lambda y: f(y), x, p))
            j: f(polish_rec(lambda k: lambda y: f(y), x, p)) in mspace(m) = by(i, ih)
            return by(e3, e2, j)


@theorem(theory="polish_spaces")
def polish_contraction_step(m: "'a metric", u: Fn[nat, a], q: real, n: nat):
    """Successive iterates of a contraction get closer geometrically."""
    given(q0=0 <= q, hu=all(u(k) in mspace(m) for k in nat), h=all(mdist(m, Pair(u(k + 1), u(k + 1 + 1))) <= q * mdist(m, Pair(u(k), u(k + 1))) for k in nat))
    show(mdist(m, Pair(u(n), u(n + 1))) <= power(q, n) * mdist(m, Pair(u(0), u(1))))
    match n:
        case 0:
            e: power(q, 0) == 1 = L.real_nat_power_def_1
            ml: 1 * mdist(m, Pair(u(0), u(1))) == mdist(m, Pair(u(0), u(1))) = ring
            mz: power(q, 0) * mdist(m, Pair(u(0), u(1))) == mdist(m, Pair(u(0), u(1))) = by(e, ml)
            n1: 0 + 1 == 1 = linarith
            a0: mdist(m, Pair(u(0), u(0 + 1))) == mdist(m, Pair(u(0), u(1))) = by(n1)
            r: mdist(m, Pair(u(0), u(0 + 1))) <= power(q, 0) * mdist(m, Pair(u(0), u(1))) = by(linarith, a0, mz)
            return r
        case Suc(p):
            ih = polish_contraction_step(m, u, q, p)
            s: mdist(m, Pair(u(p + 1), u(p + 1 + 1))) <= q * mdist(m, Pair(u(p), u(p + 1))) = h(p)
            t: q * mdist(m, Pair(u(p), u(p + 1))) <= q * (power(q, p) * mdist(m, Pair(u(0), u(1)))) = L.real_le_lmul(q0, ih)
            sn: p + 1 == Suc(p) = L.add_1_right
            ps: power(q, Suc(p)) == q * power(q, p) = L.real_nat_power_def_2
            ps1: power(q, p + 1) == q * power(q, p) = by(sn, ps)
            eq0: q * (power(q, p) * mdist(m, Pair(u(0), u(1)))) == q * power(q, p) * mdist(m, Pair(u(0), u(1))) = ring
            eq: q * (power(q, p) * mdist(m, Pair(u(0), u(1)))) == power(q, p + 1) * mdist(m, Pair(u(0), u(1))) = by(ps1, eq0)
            return by(linarith, s, t, eq)


@theorem(theory="polish_spaces")
def polish_contraction_tail(m: "'a metric", u: Fn[nat, a], q: real, c: real, n: nat, j: nat):
    """The distance from the n-th iterate to a later one is bounded by a geometric sum."""
    given(q0=0 <= q, c0=0 <= c, hu=all(u(k) in mspace(m) for k in nat), h=all(mdist(m, Pair(u(k), u(k + 1))) <= power(q, k) * (c * (1 - q)) for k in nat))
    show(mdist(m, Pair(u(n), u(n + j))) <= power(q, n) * c * (1 - power(q, j)))
    match j:
        case 0:
            um: u(n) in mspace(m) = hu(n)
            z: mdist(m, Pair(u(n), u(n))) == 0 = L.polish_mdist_refl
            e: power(q, 0) == 1 = L.real_nat_power_def_1
            n0: n + 0 == n = L.add_0_right
            a0: u(n + 0) == u(n) = by(n0)
            z2: mdist(m, Pair(u(n), u(n + 0))) == 0 = by(a0, z)
            ee: power(q, n) * c * (1 - power(q, 0)) == 0 = by(auto, e)
            return by(linarith, z2, ee)
        case Suc(p):
            ih = polish_contraction_tail(m, u, q, c, n, p)
            x1: u(n) in mspace(m) = hu(n)
            x2: u(n + p) in mspace(m) = hu(n + p)
            x3: u(n + p + 1) in mspace(m) = hu(n + p + 1)
            tr: mdist(m, Pair(u(n), u(n + p + 1))) <= mdist(m, Pair(u(n), u(n + p))) + mdist(m, Pair(u(n + p), u(n + p + 1))) = L.mdist_triangle
            s: mdist(m, Pair(u(n + p), u(n + p + 1))) <= power(q, n + p) * (c * (1 - q)) = h(n + p)
            pa: power(q, n + p) == power(q, n) * power(q, p) = L.real_pow_add
            s2: mdist(m, Pair(u(n + p), u(n + p + 1))) <= power(q, n) * power(q, p) * (c * (1 - q)) = by(pa, s)
            sn: p + 1 == Suc(p) = L.add_1_right
            ps: power(q, Suc(p)) == q * power(q, p) = L.real_nat_power_def_2
            eq0: power(q, n) * c * (1 - power(q, p)) + power(q, n) * power(q, p) * (c * (1 - q)) == power(q, n) * c * (1 - q * power(q, p)) = ring
            ps1: power(q, p + 1) == q * power(q, p) = by(sn, ps)
            eq: power(q, n) * c * (1 - power(q, p)) + power(q, n) * power(q, p) * (c * (1 - q)) == power(q, n) * c * (1 - power(q, p + 1)) = by(ps1, eq0)
            res: mdist(m, Pair(u(n), u(n + p + 1))) <= power(q, n) * c * (1 - power(q, p + 1)) = by(linarith, tr, s2, ih, eq)
            na: n + (p + 1) == n + p + 1 = linarith
            res2: mdist(m, Pair(u(n), u(n + (p + 1)))) <= power(q, n) * c * (1 - power(q, p + 1)) = by(na, res)
            return res2


@theorem(theory="polish_spaces")
def polish_contraction_orbit(m: "'a metric", f: Fn[a, a], q: real, x: a):
    """The iterates of a contraction of a complete space converge to a fixed point at a geometric rate."""
    given(hm=mcomplete(m), q0=0 <= q, q1=q < 1, hf=all(implies(y in mspace(m), f(y) in mspace(m)) for y in pts_a), hc=all(implies(y in mspace(m) and z in mspace(m), mdist(m, Pair(f(y), f(z))) <= q * mdist(m, Pair(y, z))) for y in pts_a for z in pts_a), xm=x in mspace(m))
    show(any(l in mspace(m) and f(l) == l and limitin(mtopology(m), lambda n: polish_rec(lambda k: lambda z: f(z), x, n), l, sequentially) and all(mdist(m, Pair(polish_rec(lambda k: lambda z: f(z), x, n), l)) <= power(q, n) * mdist(m, Pair(x, f(x))) / (1 - q) for n in nat) for l in pts_a))
    am: all(implies(mcauchy(m, v), any(limitin(mtopology(m), v, w, sequentially) for w in pts_a)) for v in pt_seqs) = by(L.mcomplete_def, hm)
    q1p: 0 < 1 - q = by(linarith, q1)
    qnz: ~(1 - q == 0) = by(linarith, q1)
    q1b: q <= 1 = by(linarith, q1)
    u = Fn[nat, "'a"](lambda n: polish_rec(lambda k: lambda z: f(z), x, n))
    for n in nat:
        um0: polish_rec(lambda k: lambda z: f(z), x, n) in mspace(m) = L.polish_iterate_in(xm, hf)
        um1: u(n) in mspace(m) = by(um0)
    um: all(u(n) in mspace(m) for n in nat) = auto
    for n in nat:
        st: polish_rec(lambda k: lambda z: f(z), x, n + 1) == f(polish_rec(lambda k: lambda z: f(z), x, n)) = L.polish_rec_add1
        st2: u(n + 1) == f(u(n)) = by(st)
    rc: all(u(n + 1) == f(u(n)) for n in nat) = auto
    b0: polish_rec(lambda k: lambda z: f(z), x, 0) == x = L.polish_rec_def_1
    u0: u(0) == x = by(b0)
    u1a: u(0 + 1) == f(u(0)) = rc(0)
    n1: 0 + 1 == 1 = linarith
    u1: u(1) == f(x) = by(n1, u1a, u0)
    for k in nat:
        a1: u(k) in mspace(m) = um(k)
        a2: u(k + 1) in mspace(m) = um(k + 1)
        a3: u(k + 1) == f(u(k)) = rc(k)
        a4: u(k + 1 + 1) == f(u(k + 1)) = rc(k + 1)
        both: u(k) in mspace(m) and u(k + 1) in mspace(m) = auto
        i: implies(u(k) in mspace(m) and u(k + 1) in mspace(m), mdist(m, Pair(f(u(k)), f(u(k + 1)))) <= q * mdist(m, Pair(u(k), u(k + 1)))) = hc(u(k), u(k + 1))
        c: mdist(m, Pair(f(u(k)), f(u(k + 1)))) <= q * mdist(m, Pair(u(k), u(k + 1))) = by(i, both)
        c2: mdist(m, Pair(u(k + 1), u(k + 1 + 1))) <= q * mdist(m, Pair(u(k), u(k + 1))) = by(a3, a4, c)
    step: all(mdist(m, Pair(u(k + 1), u(k + 1 + 1))) <= q * mdist(m, Pair(u(k), u(k + 1))) for k in nat) = auto
    d0 = mdist(m, Pair(x, f(x)))
    C = mdist(m, Pair(x, f(x))) / (1 - q)
    fx: f(x) in mspace(m) = hf(x)
    dn: 0 <= mdist(m, Pair(x, f(x))) = L.mdist_pos_le
    cm: mdist(m, Pair(x, f(x))) / (1 - q) * (1 - q) == mdist(m, Pair(x, f(x))) = L.real_div_rmul(qnz)
    zz: 0 * (1 - q) == 0 = ring
    dn2: 0 * (1 - q) <= mdist(m, Pair(x, f(x))) = by(zz, dn)
    cpos: 0 <= mdist(m, Pair(x, f(x))) / (1 - q) = by(L.real_le_rdiv_eq, q1p, dn2)
    for k in nat:
        s1: mdist(m, Pair(u(k), u(k + 1))) <= power(q, k) * mdist(m, Pair(u(0), u(1))) = L.polish_contraction_step(q0, um, step)
        s2: mdist(m, Pair(u(0), u(1))) == mdist(m, Pair(x, f(x))) = by(u0, u1)
        s3: mdist(m, Pair(u(k), u(k + 1))) <= power(q, k) * (mdist(m, Pair(x, f(x))) / (1 - q) * (1 - q)) = by(cm, s2, s1)
    geo: all(mdist(m, Pair(u(k), u(k + 1))) <= power(q, k) * (mdist(m, Pair(x, f(x))) / (1 - q) * (1 - q)) for k in nat) = auto
    for n in nat:
        for j in nat:
            t1: mdist(m, Pair(u(n), u(n + j))) <= power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) * (1 - power(q, j)) = L.polish_contraction_tail(q0, cpos, um, geo)
            pj: 0 <= power(q, j) = L.real_pow_le(q0)
            pn: 0 <= power(q, n) = L.real_pow_le(q0)
            pc: 0 <= power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) = L.real_le_mul(pn, cpos)
            pp: 0 <= power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) * power(q, j) = L.real_le_mul(pc, pj)
            ex: power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) * (1 - power(q, j)) == power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) - power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) * power(q, j) = ring
            t2: mdist(m, Pair(u(n), u(n + j))) <= power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) = by(linarith, t1, pp, ex)
    tail: all(mdist(m, Pair(u(n), u(n + j))) <= power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) for n in nat for j in nat) = auto
    for e in real:
        if 0 < e:
            e0: 0 < e = auto
            cp1: 0 < mdist(m, Pair(x, f(x))) / (1 - q) + 1 = by(linarith, cpos)
            cp0: 0 <= mdist(m, Pair(x, f(x))) / (1 - q) + 1 = by(linarith, cp1)
            y0: 0 < e / (mdist(m, Pair(x, f(x))) / (1 - q) + 1) = L.real_lt_div(e0, cp1)
            ar: any(power(q, N) < e / (mdist(m, Pair(x, f(x))) / (1 - q) + 1) for N in nat) = L.real_arch_pow_inv(y0, q1)
            N, hN = choose(ar)
            cnz: ~(mdist(m, Pair(x, f(x))) / (1 - q) + 1 == 0) = by(linarith, cp1)
            back: e / (mdist(m, Pair(x, f(x))) / (1 - q) + 1) * (mdist(m, Pair(x, f(x))) / (1 - q) + 1) == e = L.real_div_rmul(cnz)
            for n in nat:
                if N <= n:
                    Nn: N <= n = auto
                    mono: power(q, n) <= power(q, N) = L.real_pow_mono_inv(q0, q1b, Nn)
                    pn2: 0 <= power(q, n) = L.real_pow_le(q0)
                    le1: power(q, n) <= e / (mdist(m, Pair(x, f(x))) / (1 - q) + 1) = by(linarith, mono, hN)
                    eq_self: mdist(m, Pair(x, f(x))) / (1 - q) + 1 <= mdist(m, Pair(x, f(x))) / (1 - q) + 1 = linarith
                    le2: power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q) + 1) <= e / (mdist(m, Pair(x, f(x))) / (1 - q) + 1) * (mdist(m, Pair(x, f(x))) / (1 - q) + 1) = L.real_le_mul2(pn2, le1, cp0, eq_self)
                    pN: 0 <= power(q, N) = L.real_pow_le(q0)
                    le3: power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q) + 1) <= e = by(back, le2)
                    ex2: power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q) + 1) == power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) + power(q, n) = ring
                    le4: power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) <= e - power(q, n) = by(linarith, le3, ex2)
            small: all(implies(N <= n, power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) <= e - power(q, n)) for n in nat) = auto
            NN: any(all(implies(M <= n, power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) <= e - power(q, n)) for n in nat) for M in nat) = by(small, witness=N)
    smallall: all(implies(0 < e, any(all(implies(M <= n, power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) <= e - power(q, n)) for n in nat) for M in nat)) for e in real) = auto

    for e in real:
        if 0 < e:
            h2: 0 < e / 2 = linarith
            sm: any(all(implies(M <= n, power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) <= e / 2 - power(q, n)) for n in nat) for M in nat) = smallall(e / 2)
            M, hM = choose(sm)
            for i in nat:
                for j in nat:
                    if M <= i:
                        if M <= j:
                            mi: M <= i = auto
                            mj: M <= j = auto
                            ui: u(i) in mspace(m) = um(i)
                            uj: u(j) in mspace(m) = um(j)
                            if i <= j:
                                ij: i <= j = auto
                                sj: i + (j - i) == j = by(linarith, ij)
                                t1: mdist(m, Pair(u(i), u(i + (j - i)))) <= power(q, i) * (mdist(m, Pair(x, f(x))) / (1 - q)) = tail(i, j - i)
                                t2: mdist(m, Pair(u(i), u(j))) <= power(q, i) * (mdist(m, Pair(x, f(x))) / (1 - q)) = by(sj, t1)
                                b1: implies(M <= i, power(q, i) * (mdist(m, Pair(x, f(x))) / (1 - q)) <= e / 2 - power(q, i)) = hM(i)
                                b2: power(q, i) * (mdist(m, Pair(x, f(x))) / (1 - q)) <= e / 2 - power(q, i) = by(b1, mi)
                                pi: 0 <= power(q, i) = L.real_pow_le(q0)
                                r1: mdist(m, Pair(u(i), u(j))) < e = by(linarith, t2, b2, pi, h2)
                            else:
                                ji: j <= i = linarith
                                si: j + (i - j) == i = by(linarith, ji)
                                s1: mdist(m, Pair(u(j), u(j + (i - j)))) <= power(q, j) * (mdist(m, Pair(x, f(x))) / (1 - q)) = tail(j, i - j)
                                s2: mdist(m, Pair(u(j), u(i))) <= power(q, j) * (mdist(m, Pair(x, f(x))) / (1 - q)) = by(si, s1)
                                c1: implies(M <= j, power(q, j) * (mdist(m, Pair(x, f(x))) / (1 - q)) <= e / 2 - power(q, j)) = hM(j)
                                c2: power(q, j) * (mdist(m, Pair(x, f(x))) / (1 - q)) <= e / 2 - power(q, j) = by(c1, mj)
                                pj2: 0 <= power(q, j) = L.real_pow_le(q0)
                                sy: mdist(m, Pair(u(i), u(j))) == mdist(m, Pair(u(j), u(i))) = L.mdist_sym
                                r2: mdist(m, Pair(u(i), u(j))) < e = by(linarith, sy, s2, c2, pj2, h2)
                            r3: mdist(m, Pair(u(i), u(j))) < e = auto
            z: all(implies(M <= i, implies(M <= j, mdist(m, Pair(u(i), u(j))) < e)) for i in nat for j in nat) = auto
            y: any(all(implies(K <= i, implies(K <= j, mdist(m, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for K in nat) = by(z, witness=M)
    cy: all(implies(0 < e, any(all(implies(K <= i, implies(K <= j, mdist(m, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for K in nat)) for e in real) = auto
    cc: all(u(n) in mspace(m) for n in nat) and all(implies(0 < e, any(all(implies(K <= i, implies(K <= j, mdist(m, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for K in nat)) for e in real) = auto
    cau: mcauchy(m, u) = by(L.polish_mcauchy_parts, cc)
    imp: implies(mcauchy(m, u), any(limitin(mtopology(m), u, w, sequentially) for w in pts_a)) = am(u)
    ex: any(limitin(mtopology(m), u, w, sequentially) for w in pts_a) = by(imp, cau)
    l, hl = choose(ex)
    d: l in mspace(m) and all(implies(0 < e, any(all(implies(K <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) for n in nat) for K in nat)) for e in real) = by(L.polish_limitin_seq, hl)
    lm: l in mspace(m) = auto
    near: all(implies(0 < e, any(all(implies(K <= n, u(n) in mspace(m) and mdist(m, Pair(u(n), l)) < e) for n in nat) for K in nat)) for e in real) = auto
    for n in nat:
        for e in real:
            if 0 < e:
                nw: any(all(implies(K <= k, u(k) in mspace(m) and mdist(m, Pair(u(k), l)) < e) for k in nat) for K in nat) = near(e)
                K, hK = choose(nw)
                k = max(K, n)
                k1: K <= max(K, n) = L.polish_le_nat_max_left
                k2: n <= max(K, n) = L.polish_le_nat_max_right
                sk: n + (max(K, n) - n) == max(K, n) = by(linarith, k2)
                t1: mdist(m, Pair(u(n), u(n + (max(K, n) - n)))) <= power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) = tail(n, max(K, n) - n)
                t2: mdist(m, Pair(u(n), u(max(K, n)))) <= power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) = by(sk, t1)
                i1: implies(K <= max(K, n), u(max(K, n)) in mspace(m) and mdist(m, Pair(u(max(K, n)), l)) < e) = hK(max(K, n))
                i2: u(max(K, n)) in mspace(m) and mdist(m, Pair(u(max(K, n)), l)) < e = by(i1, k1)
                ukm: u(max(K, n)) in mspace(m) = auto
                ukd: mdist(m, Pair(u(max(K, n)), l)) < e = auto
                un: u(n) in mspace(m) = um(n)
                tr: mdist(m, Pair(u(n), l)) <= mdist(m, Pair(u(n), u(max(K, n)))) + mdist(m, Pair(u(max(K, n)), l)) = L.mdist_triangle
                le: mdist(m, Pair(u(n), l)) <= power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) + e = by(linarith, tr, t2, ukd)
        all_e: all(implies(0 < e, mdist(m, Pair(u(n), l)) <= power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) + e) for e in real) = auto
        rt: mdist(m, Pair(u(n), l)) <= power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) = L.polish_le_epsilon(all_e)
        d1: power(q, n) * mdist(m, Pair(x, f(x))) / (1 - q) == power(q, n) * mdist(m, Pair(x, f(x))) * real_inverse(1 - q) = L.real_divide_def
        d2: mdist(m, Pair(x, f(x))) / (1 - q) == mdist(m, Pair(x, f(x))) * real_inverse(1 - q) = L.real_divide_def
        d3: power(q, n) * mdist(m, Pair(x, f(x))) * real_inverse(1 - q) == power(q, n) * (mdist(m, Pair(x, f(x))) * real_inverse(1 - q)) = ring
        asc: power(q, n) * mdist(m, Pair(x, f(x))) / (1 - q) == power(q, n) * (mdist(m, Pair(x, f(x))) / (1 - q)) = by(d1, d2, d3)
        rt2: mdist(m, Pair(polish_rec(lambda k: lambda z: f(z), x, n), l)) <= power(q, n) * mdist(m, Pair(x, f(x))) / (1 - q) = by(asc, rt)
    rate: all(mdist(m, Pair(polish_rec(lambda k: lambda z: f(z), x, n), l)) <= power(q, n) * mdist(m, Pair(x, f(x))) / (1 - q) for n in nat) = auto
    flm: f(l) in mspace(m) = hf(l)
    for e in real:
        if 0 < e:
            h3: 0 < e / 2 = linarith
            nw2: any(all(implies(K <= k, u(k) in mspace(m) and mdist(m, Pair(u(k), l)) < e / 2) for k in nat) for K in nat) = near(e / 2)
            K, hK = choose(nw2)
            kk: K <= K = linarith
            kk1: K <= K + 1 = linarith
            a1: implies(K <= K, u(K) in mspace(m) and mdist(m, Pair(u(K), l)) < e / 2) = hK(K)
            a2: implies(K <= K + 1, u(K + 1) in mspace(m) and mdist(m, Pair(u(K + 1), l)) < e / 2) = hK(K + 1)
            b1: u(K) in mspace(m) and mdist(m, Pair(u(K), l)) < e / 2 = by(a1, kk)
            b2: u(K + 1) in mspace(m) and mdist(m, Pair(u(K + 1), l)) < e / 2 = by(a2, kk1)
            c1: u(K) in mspace(m) = auto
            c2: u(K + 1) in mspace(m) = auto
            d1: mdist(m, Pair(u(K), l)) < e / 2 = auto
            d2: mdist(m, Pair(u(K + 1), l)) < e / 2 = auto
            sy: mdist(m, Pair(l, u(K))) == mdist(m, Pair(u(K), l)) = L.mdist_sym
            prem: l in mspace(m) and u(K) in mspace(m) = auto
            ci: implies(l in mspace(m) and u(K) in mspace(m), mdist(m, Pair(f(l), f(u(K)))) <= q * mdist(m, Pair(l, u(K)))) = hc(l, u(K))
            cf: mdist(m, Pair(f(l), f(u(K)))) <= q * mdist(m, Pair(l, u(K))) = by(ci, prem)
            nx: u(K + 1) == f(u(K)) = rc(K)
            cf2: mdist(m, Pair(f(l), u(K + 1))) <= q * mdist(m, Pair(l, u(K))) = by(nx, cf)
            dn0: 0 <= mdist(m, Pair(l, u(K))) = L.mdist_pos_le
            dself: mdist(m, Pair(l, u(K))) <= mdist(m, Pair(l, u(K))) = linarith
            mono: q * mdist(m, Pair(l, u(K))) <= 1 * mdist(m, Pair(l, u(K))) = L.real_le_mul2(q0, q1b, dn0, dself)
            tr: mdist(m, Pair(f(l), l)) <= mdist(m, Pair(f(l), u(K + 1))) + mdist(m, Pair(u(K + 1), l)) = L.mdist_triangle
            le: mdist(m, Pair(f(l), l)) <= 0 + e = by(linarith, tr, cf2, mono, sy, d1, d2)
    all_f: all(implies(0 < e, mdist(m, Pair(f(l), l)) <= 0 + e) for e in real) = auto
    z0: mdist(m, Pair(f(l), l)) <= 0 = L.polish_le_epsilon(all_f)
    z1: 0 <= mdist(m, Pair(f(l), l)) = L.mdist_pos_le
    z2: mdist(m, Pair(f(l), l)) == 0 = by(linarith, z0, z1)
    z3: (mdist(m, Pair(f(l), l)) == 0) == (f(l) == l) = L.mdist_eq_0
    fix: f(l) == l = by(auto, z2, z3)
    ueq: u == Fn[nat, "'a"](lambda n: polish_rec(lambda k: lambda z: f(z), x, n)) = auto
    lim2: limitin(mtopology(m), lambda n: polish_rec(lambda k: lambda z: f(z), x, n), l, sequentially) = by(ueq, hl)
    res: l in mspace(m) and f(l) == l and limitin(mtopology(m), lambda n: polish_rec(lambda k: lambda z: f(z), x, n), l, sequentially) and all(mdist(m, Pair(polish_rec(lambda k: lambda z: f(z), x, n), l)) <= power(q, n) * mdist(m, Pair(x, f(x))) / (1 - q) for n in nat) = auto
    return by(res, witness=l)


@theorem(theory="polish_spaces")
def contraction_fixpoint(m: "'a metric", f: Fn[a, a], q: real):
    """Banach's theorem: a contraction of a non-empty complete space has exactly one fixed point and every orbit converges to it."""
    given(hm=mcomplete(m), ne=~(mspace(m) == Set[a]()), q0=0 <= q, q1=q < 1, hf=all(implies(y in mspace(m), f(y) in mspace(m)) for y in pts_a), hc=all(implies(y in mspace(m) and z in mspace(m), mdist(m, Pair(f(y), f(z))) <= q * mdist(m, Pair(y, z))) for y in pts_a for z in pts_a))
    show(any(l in mspace(m) and f(l) == l and all(implies(y in mspace(m) and f(y) == y, y == l) for y in pts_a) and all(implies(x in mspace(m), limitin(mtopology(m), lambda n: polish_rec(lambda k: lambda z: f(z), x, n), l, sequentially) and all(mdist(m, Pair(polish_rec(lambda k: lambda z: f(z), x, n), l)) <= power(q, n) * mdist(m, Pair(x, f(x))) / (1 - q) for n in nat)) for x in pts_a) for l in pts_a))
    q1p: 0 < 1 - q = by(linarith, q1)
    for y in pts_a:
        for z in pts_a:
            if y in mspace(m) and z in mspace(m):
                if f(y) == y:
                    if f(z) == z:
                        fy: f(y) == y = auto
                        fz: f(z) == z = auto
                        ym: y in mspace(m) = auto
                        zm: z in mspace(m) = auto
                        prem: y in mspace(m) and z in mspace(m) = auto
                        ci: implies(y in mspace(m) and z in mspace(m), mdist(m, Pair(f(y), f(z))) <= q * mdist(m, Pair(y, z))) = hc(y, z)
                        c: mdist(m, Pair(f(y), f(z))) <= q * mdist(m, Pair(y, z)) = by(ci, prem)
                        c2: mdist(m, Pair(y, z)) <= q * mdist(m, Pair(y, z)) = by(fy, fz, c)
                        dn: 0 <= mdist(m, Pair(y, z)) = L.mdist_pos_le
                        if mdist(m, Pair(y, z)) == 0:
                            z0: mdist(m, Pair(y, z)) == 0 = auto
                        else:
                            nz: ~(mdist(m, Pair(y, z)) == 0) = auto
                            pos: 0 < mdist(m, Pair(y, z)) = by(linarith, dn, nz)
                            pr: 0 < (1 - q) * mdist(m, Pair(y, z)) = L.real_lt_mul(q1p, pos)
                            ex: (1 - q) * mdist(m, Pair(y, z)) == mdist(m, Pair(y, z)) - q * mdist(m, Pair(y, z)) = ring
                            no: False = by(linarith, pr, ex, c2)
                            z1: mdist(m, Pair(y, z)) == 0 = auto
                        zz: mdist(m, Pair(y, z)) == 0 = auto
                        iff0: (mdist(m, Pair(y, z)) == 0) == (y == z) = L.mdist_eq_0
                        yz: y == z = by(auto, zz, iff0)
    uniq: all(implies(y in mspace(m) and z in mspace(m), implies(f(y) == y, implies(f(z) == z, y == z))) for y in pts_a for z in pts_a) = auto
    some: any(x in mspace(m) for x in pts_a) = by(blast, ne)
    x0, hx0 = choose(some)
    o0: any(l in mspace(m) and f(l) == l and limitin(mtopology(m), lambda n: polish_rec(lambda k: lambda z: f(z), x0, n), l, sequentially) and all(mdist(m, Pair(polish_rec(lambda k: lambda z: f(z), x0, n), l)) <= power(q, n) * mdist(m, Pair(x0, f(x0))) / (1 - q) for n in nat) for l in pts_a) = L.polish_contraction_orbit(hm, q0, q1, hf, hc, hx0)
    l, hl = choose(o0)
    lm: l in mspace(m) = auto
    lf: f(l) == l = auto
    for y in pts_a:
        if y in mspace(m) and f(y) == y:
            yy: y in mspace(m) and l in mspace(m) = auto
            yf: f(y) == y = auto
            res1: y == l = by(uniq, yy, yf, lf)
    only: all(implies(y in mspace(m) and f(y) == y, y == l) for y in pts_a) = auto
    for x in pts_a:
        if x in mspace(m):
            xm: x in mspace(m) = auto
            o1: any(w in mspace(m) and f(w) == w and limitin(mtopology(m), lambda n: polish_rec(lambda k: lambda z: f(z), x, n), w, sequentially) and all(mdist(m, Pair(polish_rec(lambda k: lambda z: f(z), x, n), w)) <= power(q, n) * mdist(m, Pair(x, f(x))) / (1 - q) for n in nat) for w in pts_a) = L.polish_contraction_orbit(hm, q0, q1, hf, hc, xm)
            w, hw = choose(o1)
            wm: w in mspace(m) = auto
            wf: f(w) == w = auto
            prem2: w in mspace(m) and f(w) == w = auto
            wl: w == l = by(only, prem2)
            lim: limitin(mtopology(m), lambda n: polish_rec(lambda k: lambda z: f(z), x, n), w, sequentially) = auto
            rt: all(mdist(m, Pair(polish_rec(lambda k: lambda z: f(z), x, n), w)) <= power(q, n) * mdist(m, Pair(x, f(x))) / (1 - q) for n in nat) = auto
            lim_l: limitin(mtopology(m), lambda n: polish_rec(lambda k: lambda z: f(z), x, n), l, sequentially) = by(wl, lim)
            rt_l: all(mdist(m, Pair(polish_rec(lambda k: lambda z: f(z), x, n), l)) <= power(q, n) * mdist(m, Pair(x, f(x))) / (1 - q) for n in nat) = by(wl, rt)
            res2: limitin(mtopology(m), lambda n: polish_rec(lambda k: lambda z: f(z), x, n), l, sequentially) and all(mdist(m, Pair(polish_rec(lambda k: lambda z: f(z), x, n), l)) <= power(q, n) * mdist(m, Pair(x, f(x))) / (1 - q) for n in nat) = auto
    each: all(implies(x in mspace(m), limitin(mtopology(m), lambda n: polish_rec(lambda k: lambda z: f(z), x, n), l, sequentially) and all(mdist(m, Pair(polish_rec(lambda k: lambda z: f(z), x, n), l)) <= power(q, n) * mdist(m, Pair(x, f(x))) / (1 - q) for n in nat)) for x in pts_a) = auto
    final: l in mspace(m) and f(l) == l and all(implies(y in mspace(m) and f(y) == y, y == l) for y in pts_a) and all(implies(x in mspace(m), limitin(mtopology(m), lambda n: polish_rec(lambda k: lambda z: f(z), x, n), l, sequentially) and all(mdist(m, Pair(polish_rec(lambda k: lambda z: f(z), x, n), l)) <= power(q, n) * mdist(m, Pair(x, f(x))) / (1 - q) for n in nat)) for x in pts_a) = auto
    return by(final, witness=l)


# Baire's category theorem.

@theorem(theory="polish_spaces")
def polish_baire_step(m: "'a metric", g: "nat ⇒ 'a set", c: a, r: real, n: nat):
    """Inside every ball a dense open set contains the closure of a smaller ball."""
    given(og=open_in(mtopology(m), g(n)), dg=closure_of(mtopology(m), g(n)) == mspace(m), cm=c in mspace(m), r0=0 < r)
    show(any(pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(c, r)) and y in g(n)) for y in pts_a) for q in radius_pairs))
    ob: open_in(mtopology(m), mball(m, Pair(c, r))) = L.open_in_mball
    cb: c in mball(m, Pair(c, r)) = L.polish_centre_in_mball(cm, r0)
    cc: c in closure_of(mtopology(m), g(n)) = by(dg, cm)
    ic: (c in closure_of(mtopology(m), g(n))) == (c in topspace(mtopology(m)) and all(implies(open_in(mtopology(m), t), implies(c in t, any(y in g(n) and y in t for y in pts_a))) for t in polish_sets)) = L.in_closure_of
    d: c in topspace(mtopology(m)) and all(implies(open_in(mtopology(m), t), implies(c in t, any(y in g(n) and y in t for y in pts_a))) for t in polish_sets) = by(ic, cc)
    d2: all(implies(open_in(mtopology(m), t), implies(c in t, any(y in g(n) and y in t for y in pts_a))) for t in polish_sets) = auto
    i1: implies(open_in(mtopology(m), mball(m, Pair(c, r))), implies(c in mball(m, Pair(c, r)), any(y in g(n) and y in mball(m, Pair(c, r)) for y in pts_a))) = d2(mball(m, Pair(c, r)))
    ex: any(y in g(n) and y in mball(m, Pair(c, r)) for y in pts_a) = by(i1, ob, cb)
    z, hz = choose(ex)
    zg: z in g(n) = auto
    zb: z in mball(m, Pair(c, r)) = auto
    oi: open_in(mtopology(m), g(n) & mball(m, Pair(c, r))) = L.open_in_inter(og, ob)
    zi: z in g(n) & mball(m, Pair(c, r)) = by(blast, zg, zb)
    oo: g(n) & mball(m, Pair(c, r)) <= mspace(m) and all(implies(x in g(n) & mball(m, Pair(c, r)), any(0 < s and mball(m, Pair(x, s)) <= g(n) & mball(m, Pair(c, r)) for s in real)) for x in pts_a) = by(L.open_in_mtopology, oi)
    oo1: g(n) & mball(m, Pair(c, r)) <= mspace(m) = auto
    oo2: all(implies(x in g(n) & mball(m, Pair(c, r)), any(0 < s and mball(m, Pair(x, s)) <= g(n) & mball(m, Pair(c, r)) for s in real)) for x in pts_a) = auto
    zm: z in mspace(m) = by(L.subsetE, oo1, zi)
    i2: implies(z in g(n) & mball(m, Pair(c, r)), any(0 < s and mball(m, Pair(z, s)) <= g(n) & mball(m, Pair(c, r)) for s in real)) = oo2(z)
    ex2: any(0 < s and mball(m, Pair(z, s)) <= g(n) & mball(m, Pair(c, r)) for s in real) = by(i2, zi)
    s, hs = choose(ex2)
    s0: 0 < s = auto
    sb: mball(m, Pair(z, s)) <= g(n) & mball(m, Pair(c, r)) = auto
    iv: 0 < 1 / (real(n) + 1) and 1 / (real(n) + 1) <= 1 = L.polish_inv_suc
    iv1: 0 < 1 / (real(n) + 1) = L.conjD1(iv)
    h2: 0 < s / 2 = by(linarith, s0)
    lm: (0 < min(s / 2, 1 / (real(n) + 1))) == (0 < s / 2 and 0 < 1 / (real(n) + 1)) = L.real_lt_min
    t0: 0 < min(s / 2, 1 / (real(n) + 1)) = by(auto, lm, h2, iv1)
    t1: min(s / 2, 1 / (real(n) + 1)) <= s / 2 = L.polish_min_le_left
    t2: min(s / 2, 1 / (real(n) + 1)) <= 1 / (real(n) + 1) = L.polish_min_le_right
    fz: pair_fst(Pair(z, min(s / 2, 1 / (real(n) + 1)))) == z = L.pair_fst_def_1
    sz: pair_snd(Pair(z, min(s / 2, 1 / (real(n) + 1)))) == min(s / 2, 1 / (real(n) + 1)) = L.pair_snd_def_1
    for y in pts_a:
        if y in mspace(m) and mdist(m, Pair(z, y)) <= min(s / 2, 1 / (real(n) + 1)):
            ym: y in mspace(m) = auto
            yd: mdist(m, Pair(z, y)) <= min(s / 2, 1 / (real(n) + 1)) = auto
            lt: mdist(m, Pair(z, y)) < s = by(linarith, yd, t1, s0)
            ib: (y in mball(m, Pair(z, s))) == (z in mspace(m) and y in mspace(m) and mdist(m, Pair(z, y)) < s) = L.in_mball
            yb: y in mball(m, Pair(z, s)) = by(auto, ib, zm, ym, lt)
            yi: y in g(n) & mball(m, Pair(c, r)) = by(L.subsetE, sb, yb)
            yg: y in g(n) = by(blast, yi)
            yc: y in mball(m, Pair(c, r)) = by(blast, yi)
            res: y in mball(m, Pair(c, r)) and y in g(n) = L.conjI(yc, yg)
    al: all(implies(y in mspace(m) and mdist(m, Pair(z, y)) <= min(s / 2, 1 / (real(n) + 1)), y in mball(m, Pair(c, r)) and y in g(n)) for y in pts_a) = auto
    a1: pair_fst(Pair(z, min(s / 2, 1 / (real(n) + 1)))) in mspace(m) = by(fz, zm)
    a2: 0 < pair_snd(Pair(z, min(s / 2, 1 / (real(n) + 1)))) = by(sz, t0)
    a3: pair_snd(Pair(z, min(s / 2, 1 / (real(n) + 1)))) <= 1 / (real(n) + 1) = by(sz, t2)
    a4: all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(Pair(z, min(s / 2, 1 / (real(n) + 1)))), y)) <= pair_snd(Pair(z, min(s / 2, 1 / (real(n) + 1)))), y in mball(m, Pair(c, r)) and y in g(n)) for y in pts_a) = by(fz, sz, al)
    all4: pair_fst(Pair(z, min(s / 2, 1 / (real(n) + 1)))) in mspace(m) and 0 < pair_snd(Pair(z, min(s / 2, 1 / (real(n) + 1)))) and pair_snd(Pair(z, min(s / 2, 1 / (real(n) + 1)))) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(Pair(z, min(s / 2, 1 / (real(n) + 1)))), y)) <= pair_snd(Pair(z, min(s / 2, 1 / (real(n) + 1)))), y in mball(m, Pair(c, r)) and y in g(n)) for y in pts_a) = auto
    return by(all4, witness=Pair(z, min(s / 2, 1 / (real(n) + 1))))


@theorem(theory="polish_spaces")
def polish_baire_state(m: "'a metric", g: "nat ⇒ 'a set", c: a, r: real, n: nat):
    """The chosen smaller ball has the properties of polish_baire_step."""
    given(og=open_in(mtopology(m), g(n)), dg=closure_of(mtopology(m), g(n)) == mspace(m), cm=c in mspace(m), r0=0 < r)
    show(pair_fst(Some(Pred["('a, real) prod"](lambda q: pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(c, r)) and y in g(n)) for y in pts_a)))) in mspace(m) and 0 < pair_snd(Some(Pred["('a, real) prod"](lambda q: pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(c, r)) and y in g(n)) for y in pts_a)))) and pair_snd(Some(Pred["('a, real) prod"](lambda q: pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(c, r)) and y in g(n)) for y in pts_a)))) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(Some(Pred["('a, real) prod"](lambda q: pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(c, r)) and y in g(n)) for y in pts_a)))), y)) <= pair_snd(Some(Pred["('a, real) prod"](lambda q: pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(c, r)) and y in g(n)) for y in pts_a)))), y in mball(m, Pair(c, r)) and y in g(n)) for y in pts_a))
    ex: any(pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(c, r)) and y in g(n)) for y in pts_a) for q in radius_pairs) = L.polish_baire_step(og, dg, cm, r0)
    w, hw = choose(ex)
    res: pair_fst(Some(Pred["('a, real) prod"](lambda q: pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(c, r)) and y in g(n)) for y in pts_a)))) in mspace(m) and 0 < pair_snd(Some(Pred["('a, real) prod"](lambda q: pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(c, r)) and y in g(n)) for y in pts_a)))) and pair_snd(Some(Pred["('a, real) prod"](lambda q: pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(c, r)) and y in g(n)) for y in pts_a)))) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(Some(Pred["('a, real) prod"](lambda q: pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(c, r)) and y in g(n)) for y in pts_a)))), y)) <= pair_snd(Some(Pred["('a, real) prod"](lambda q: pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(c, r)) and y in g(n)) for y in pts_a)))), y in mball(m, Pair(c, r)) and y in g(n)) for y in pts_a) = L.someI(P=Pred["('a, real) prod"](lambda q: pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(c, r)) and y in g(n)) for y in pts_a)), x=w)
    return res


@theorem(theory="polish_spaces")
def polish_baire_seq(m: "'a metric", g: "nat ⇒ 'a set", x: a, r0: real):
    """The nested balls of Baire's argument exist."""
    given(h=all(open_in(mtopology(m), g(n)) and closure_of(mtopology(m), g(n)) == mspace(m) for n in nat), xm=x in mspace(m), r0p=0 < r0)
    show(any(any(c(0) == x and r(0) == r0 and all(c(n) in mspace(m) and 0 < r(n) and c(n + 1) in mspace(m) and 0 < r(n + 1) and r(n + 1) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(c(n + 1), y)) <= r(n + 1), y in mball(m, Pair(c(n), r(n))) and y in g(n)) for y in pts_a) for n in nat) for r in real_seqs) for c in pt_seqs))
    step = Fn[nat, "('a, real) prod ⇒ ('a, real) prod"](lambda n: Fn["('a, real) prod", "('a, real) prod"](lambda w: Some(Pred["('a, real) prod"](lambda q: pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(pair_fst(w), pair_snd(w))) and y in g(n)) for y in pts_a)))))
    p = Fn[nat, "('a, real) prod"](lambda n: polish_rec(step, Pair(x, r0), n))
    b0: polish_rec(step, Pair(x, r0), 0) == Pair(x, r0) = L.polish_rec_def_1
    p0: p(0) == Pair(x, r0) = by(b0)
    e1: pair_fst(Pair(x, r0)) == x = L.pair_fst_def_1
    e2: pair_snd(Pair(x, r0)) == r0 = L.pair_snd_def_1
    f0: pair_fst(p(0)) == x = by(p0, e1)
    s0: pair_snd(p(0)) == r0 = by(p0, e2)
    for n in nat:
        rs: polish_rec(step, Pair(x, r0), n + 1) == step(n, polish_rec(step, Pair(x, r0), n)) = L.polish_rec_add1
        rs2: p(n + 1) == Some(Pred["('a, real) prod"](lambda q: pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(pair_fst(p(n)), pair_snd(p(n)))) and y in g(n)) for y in pts_a))) = by(rs)
    for n in nat:
        if pair_fst(p(n)) in mspace(m) and 0 < pair_snd(p(n)):
            a1: pair_fst(p(n)) in mspace(m) = auto
            a2: 0 < pair_snd(p(n)) = auto
            hn: open_in(mtopology(m), g(n)) and closure_of(mtopology(m), g(n)) == mspace(m) = h(n)
            og: open_in(mtopology(m), g(n)) = L.conjD1(hn)
            dg: closure_of(mtopology(m), g(n)) == mspace(m) = L.conjD2(hn)
            st: pair_fst(Some(Pred["('a, real) prod"](lambda q: pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(pair_fst(p(n)), pair_snd(p(n)))) and y in g(n)) for y in pts_a)))) in mspace(m) and 0 < pair_snd(Some(Pred["('a, real) prod"](lambda q: pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(pair_fst(p(n)), pair_snd(p(n)))) and y in g(n)) for y in pts_a)))) and pair_snd(Some(Pred["('a, real) prod"](lambda q: pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(pair_fst(p(n)), pair_snd(p(n)))) and y in g(n)) for y in pts_a)))) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(Some(Pred["('a, real) prod"](lambda q: pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(pair_fst(p(n)), pair_snd(p(n)))) and y in g(n)) for y in pts_a)))), y)) <= pair_snd(Some(Pred["('a, real) prod"](lambda q: pair_fst(q) in mspace(m) and 0 < pair_snd(q) and pair_snd(q) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(q), y)) <= pair_snd(q), y in mball(m, Pair(pair_fst(p(n)), pair_snd(p(n)))) and y in g(n)) for y in pts_a)))), y in mball(m, Pair(pair_fst(p(n)), pair_snd(p(n)))) and y in g(n)) for y in pts_a) = L.polish_baire_state(og, dg, a1, a2)
            res: pair_fst(p(n + 1)) in mspace(m) and 0 < pair_snd(p(n + 1)) and pair_snd(p(n + 1)) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(p(n + 1)), y)) <= pair_snd(p(n + 1)), y in mball(m, Pair(pair_fst(p(n)), pair_snd(p(n)))) and y in g(n)) for y in pts_a) = by(st, rs2)
    nxt: all(implies(pair_fst(p(n)) in mspace(m) and 0 < pair_snd(p(n)), pair_fst(p(n + 1)) in mspace(m) and 0 < pair_snd(p(n + 1)) and pair_snd(p(n + 1)) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(p(n + 1)), y)) <= pair_snd(p(n + 1)), y in mball(m, Pair(pair_fst(p(n)), pair_snd(p(n)))) and y in g(n)) for y in pts_a)) for n in nat) = auto
    base: pair_fst(p(0)) in mspace(m) and 0 < pair_snd(p(0)) = by(auto, f0, s0, xm, r0p)
    for n in nat:
        if pair_fst(p(n)) in mspace(m) and 0 < pair_snd(p(n)):
            i: implies(pair_fst(p(n)) in mspace(m) and 0 < pair_snd(p(n)), pair_fst(p(n + 1)) in mspace(m) and 0 < pair_snd(p(n + 1)) and pair_snd(p(n + 1)) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(p(n + 1)), y)) <= pair_snd(p(n + 1)), y in mball(m, Pair(pair_fst(p(n)), pair_snd(p(n)))) and y in g(n)) for y in pts_a)) = nxt(n)
            j: pair_fst(p(n + 1)) in mspace(m) and 0 < pair_snd(p(n + 1)) and pair_snd(p(n + 1)) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(p(n + 1)), y)) <= pair_snd(p(n + 1)), y in mball(m, Pair(pair_fst(p(n)), pair_snd(p(n)))) and y in g(n)) for y in pts_a) = by(i)
            k: pair_fst(p(Suc(n))) in mspace(m) and 0 < pair_snd(p(Suc(n))) = by(auto, j, L.add_1_right)
    stp: all(implies(pair_fst(p(n)) in mspace(m) and 0 < pair_snd(p(n)), pair_fst(p(Suc(n))) in mspace(m) and 0 < pair_snd(p(Suc(n)))) for n in nat) = auto
    for n in nat:
        good: pair_fst(p(n)) in mspace(m) and 0 < pair_snd(p(n)) = L.nat_induct(base, stp, P=lambda k: pair_fst(p(k)) in mspace(m) and 0 < pair_snd(p(k)), n=n)
    c = Fn[nat, "'a"](lambda n: pair_fst(p(n)))
    r = Fn[nat, real](lambda n: pair_snd(p(n)))
    c0: c(0) == x = by(f0)
    r00: r(0) == r0 = by(s0)
    for n in nat:
        g1: pair_fst(p(n)) in mspace(m) and 0 < pair_snd(p(n)) = good(n)
        i: implies(pair_fst(p(n)) in mspace(m) and 0 < pair_snd(p(n)), pair_fst(p(n + 1)) in mspace(m) and 0 < pair_snd(p(n + 1)) and pair_snd(p(n + 1)) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(p(n + 1)), y)) <= pair_snd(p(n + 1)), y in mball(m, Pair(pair_fst(p(n)), pair_snd(p(n)))) and y in g(n)) for y in pts_a)) = nxt(n)
        j: pair_fst(p(n + 1)) in mspace(m) and 0 < pair_snd(p(n + 1)) and pair_snd(p(n + 1)) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(pair_fst(p(n + 1)), y)) <= pair_snd(p(n + 1)), y in mball(m, Pair(pair_fst(p(n)), pair_snd(p(n)))) and y in g(n)) for y in pts_a) = by(i, g1)
        k: c(n) in mspace(m) and 0 < r(n) and c(n + 1) in mspace(m) and 0 < r(n + 1) and r(n + 1) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(c(n + 1), y)) <= r(n + 1), y in mball(m, Pair(c(n), r(n))) and y in g(n)) for y in pts_a) = by(auto, g1, j)
    al: all(c(n) in mspace(m) and 0 < r(n) and c(n + 1) in mspace(m) and 0 < r(n + 1) and r(n + 1) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(c(n + 1), y)) <= r(n + 1), y in mball(m, Pair(c(n), r(n))) and y in g(n)) for y in pts_a) for n in nat) = auto
    both: c(0) == x and r(0) == r0 and all(c(n) in mspace(m) and 0 < r(n) and c(n + 1) in mspace(m) and 0 < r(n + 1) and r(n + 1) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(c(n + 1), y)) <= r(n + 1), y in mball(m, Pair(c(n), r(n))) and y in g(n)) for y in pts_a) for n in nat) = by(auto, c0, r00, al)
    inner: any(c(0) == x and s(0) == r0 and all(c(n) in mspace(m) and 0 < s(n) and c(n + 1) in mspace(m) and 0 < s(n + 1) and s(n + 1) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(c(n + 1), y)) <= s(n + 1), y in mball(m, Pair(c(n), s(n))) and y in g(n)) for y in pts_a) for n in nat) for s in real_seqs) = by(both, witness=r)
    return by(inner, witness=c)


@theorem(theory="polish_spaces")
def polish_decreasing(A: "nat ⇒ 'a set", i: nat, j: nat):
    """A sequence of sets that shrinks at each step is decreasing."""
    given(h=all(A(Suc(n)) <= A(n) for n in nat), ij=i <= j)
    show(A(j) <= A(i))
    base: implies(i <= 0, A(0) <= A(i)) = by(blast)
    for k in nat:
        if implies(i <= k, A(k) <= A(i)):
            ih: implies(i <= k, A(k) <= A(i)) = auto
            if i <= Suc(k):
                if i == Suc(k):
                    q: A(Suc(k)) <= A(i) = by(blast)
                else:
                    le: i <= k = auto
                    rec: A(k) <= A(i) = by(ih, le)
                    st: A(Suc(k)) <= A(k) = h(k)
                    q2: A(Suc(k)) <= A(i) = by(L.subset_trans, st, rec)
    stp: all(implies(implies(i <= k, A(k) <= A(i)), implies(i <= Suc(k), A(Suc(k)) <= A(i))) for k in nat) = auto
    res: A(j) <= A(i) = L.nat_induct(base, stp, ij, P=lambda k: implies(i <= k, A(k) <= A(i)), n=j)


@theorem(theory="polish_spaces")
def baire_category(m: "'a metric", g: "nat ⇒ 'a set"):
    """Baire's theorem: in a complete metric space a countable intersection of dense open sets is dense."""
    given(hm=mcomplete(m), h=all(open_in(mtopology(m), g(n)) and closure_of(mtopology(m), g(n)) == mspace(m) for n in nat))
    show(closure_of(mtopology(m), {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)}) == mspace(m))
    G = {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)}
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    am: all(implies(mcauchy(m, v), any(limitin(mtopology(m), v, l, sequentially) for l in pts_a)) for v in pt_seqs) = by(L.mcomplete_def, hm)
    for x in pts_a:
        ic: (x in closure_of(mtopology(m), {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)})) == (x in topspace(mtopology(m)) and all(implies(open_in(mtopology(m), t), implies(x in t, any(y in {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)} and y in t for y in pts_a))) for t in polish_sets)) = L.in_closure_of
    for x in pts_a:
        if x in mspace(m):
            for t in polish_sets:
                if open_in(mtopology(m), t):
                    if x in t:
                        xm: x in mspace(m) = auto
                        ot: open_in(mtopology(m), t) = auto
                        xt: x in t = auto
                        od: t <= mspace(m) and all(implies(z in t, any(0 < s and mball(m, Pair(z, s)) <= t for s in real)) for z in pts_a) = by(L.open_in_mtopology, ot)
                        od2: all(implies(z in t, any(0 < s and mball(m, Pair(z, s)) <= t for s in real)) for z in pts_a) = auto
                        i0: implies(x in t, any(0 < s and mball(m, Pair(x, s)) <= t for s in real)) = od2(x)
                        ex0: any(0 < s and mball(m, Pair(x, s)) <= t for s in real) = by(i0, xt)
                        r0, hr0 = choose(ex0)
                        r0p: 0 < r0 = auto
                        r0b: mball(m, Pair(x, r0)) <= t = auto
                        sq: any(any(c(0) == x and r(0) == r0 and all(c(n) in mspace(m) and 0 < r(n) and c(n + 1) in mspace(m) and 0 < r(n + 1) and r(n + 1) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(c(n + 1), y)) <= r(n + 1), y in mball(m, Pair(c(n), r(n))) and y in g(n)) for y in pts_a) for n in nat) for r in real_seqs) for c in pt_seqs) = L.polish_baire_seq(h, xm, r0p)
                        c, hc = choose(sq)
                        ex1: any(c(0) == x and r(0) == r0 and all(c(n) in mspace(m) and 0 < r(n) and c(n + 1) in mspace(m) and 0 < r(n + 1) and r(n + 1) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(c(n + 1), y)) <= r(n + 1), y in mball(m, Pair(c(n), r(n))) and y in g(n)) for y in pts_a) for n in nat) for r in real_seqs) = auto
                        r, hr = choose(ex1)
                        c0: c(0) == x = auto
                        r00: r(0) == r0 = auto
                        al: all(c(n) in mspace(m) and 0 < r(n) and c(n + 1) in mspace(m) and 0 < r(n + 1) and r(n + 1) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(c(n + 1), y)) <= r(n + 1), y in mball(m, Pair(c(n), r(n))) and y in g(n)) for y in pts_a) for n in nat) = auto
                        C = Fn[nat, "'a set"](lambda n: {y for y in pts_a if y in mspace(m) and mdist(m, Pair(c(n), y)) <= r(n)})
                        for n in nat:
                            an: c(n) in mspace(m) and 0 < r(n) and c(n + 1) in mspace(m) and 0 < r(n + 1) and r(n + 1) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(c(n + 1), y)) <= r(n + 1), y in mball(m, Pair(c(n), r(n))) and y in g(n)) for y in pts_a) = al(n)
                        for n in nat:
                            for y in pts_a:
                                mc: (y in C(n)) == (y in mspace(m) and mdist(m, Pair(c(n), y)) <= r(n)) = L.member_collect
                        for n in nat:
                            for y in pts_a:
                                if y in C(Suc(n)):
                                    an: c(n) in mspace(m) and 0 < r(n) and c(n + 1) in mspace(m) and 0 < r(n + 1) and r(n + 1) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(c(n + 1), y)) <= r(n + 1), y in mball(m, Pair(c(n), r(n))) and y in g(n)) for y in pts_a) = al(n)
                                    a4: all(implies(y in mspace(m) and mdist(m, Pair(c(n + 1), y)) <= r(n + 1), y in mball(m, Pair(c(n), r(n))) and y in g(n)) for y in pts_a) = by(an)
                                    w: (y in C(n + 1)) == (y in mspace(m) and mdist(m, Pair(c(n + 1), y)) <= r(n + 1)) = L.member_collect
                                    yin: y in C(Suc(n)) = auto
                                    sn: Suc(n) == n + 1 = by(L.add_1_right)
                                    yin2: y in C(n + 1) = by(yin, sn)
                                    yb: y in mspace(m) and mdist(m, Pair(c(n + 1), y)) <= r(n + 1) = by(auto, yin2, w)
                                    ic4: implies(y in mspace(m) and mdist(m, Pair(c(n + 1), y)) <= r(n + 1), y in mball(m, Pair(c(n), r(n))) and y in g(n)) = a4(y)
                                    yr: y in mball(m, Pair(c(n), r(n))) and y in g(n) = by(ic4, yb)
                                    ym: y in mspace(m) = auto
                                    inb: (y in mball(m, Pair(c(n), r(n)))) == (c(n) in mspace(m) and y in mspace(m) and mdist(m, Pair(c(n), y)) < r(n)) = L.in_mball
                                    yb2: y in mball(m, Pair(c(n), r(n))) = by(blast, yr)
                                    lt: mdist(m, Pair(c(n), y)) < r(n) = by(auto, inb, yb2)
                                    le: mdist(m, Pair(c(n), y)) <= r(n) = linarith(lt)
                                    w2: (y in C(n)) == (y in mspace(m) and mdist(m, Pair(c(n), y)) <= r(n)) = L.member_collect
                                    res: y in C(n) = by(auto, w2, ym, le)
                        for n in nat:
                            sub0: all(implies(y in C(Suc(n)), y in C(n)) for y in pts_a) = auto
                            sub: C(Suc(n)) <= C(n) = by(L.subsetI, sub0)
                        subs: all(C(Suc(n)) <= C(n) for n in nat) = auto
                        for i in nat:
                            for j in nat:
                                if i <= j:
                                    ij: i <= j = auto
                                    dec: C(j) <= C(i) = L.polish_decreasing(subs, ij, A=C, i=i, j=j)
                        for i in nat:
                            for j in nat:
                                if i <= j:
                                    ij: i <= j = auto
                                    dec: C(j) <= C(i) = L.polish_decreasing(subs, ij, A=C, i=i, j=j)
                                    an: c(j) in mspace(m) and 0 < r(j) and c(j + 1) in mspace(m) and 0 < r(j + 1) and r(j + 1) <= 1 / (real(j) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(c(j + 1), y)) <= r(j + 1), y in mball(m, Pair(c(j), r(j))) and y in g(j)) for y in pts_a) = al(j)
                                    cm: c(j) in mspace(m) = by(blast, an)
                                    rp: 0 < r(j) = by(blast, an)
                                    z: mdist(m, Pair(c(j), c(j))) == 0 = L.polish_mdist_refl(cm)
                                    le: mdist(m, Pair(c(j), c(j))) <= r(j) = linarith(z, rp)
                                    mj: (c(j) in C(j)) == (c(j) in mspace(m) and mdist(m, Pair(c(j), c(j))) <= r(j)) = L.member_collect
                                    inj: c(j) in C(j) = by(auto, mj, cm, le)
                                    ini: c(j) in C(i) = by(L.subsetE, dec, inj)
                                    mi: (c(j) in C(i)) == (c(j) in mspace(m) and mdist(m, Pair(c(i), c(j))) <= r(i)) = L.member_collect
                                    dij: mdist(m, Pair(c(i), c(j))) <= r(i) = by(auto, mi, ini)
                        near: all(all(implies(i <= j, mdist(m, Pair(c(i), c(j))) <= r(i)) for j in nat) for i in nat) = auto
                        for e in real:
                            if 0 < e:
                                e3: 0 < e / 3 = linarith
                                si: any(1 / (real(N) + 1) < e / 3 for N in nat) = L.polish_small_inv(e3)
                                N, hN = choose(si)
                                an: c(N) in mspace(m) and 0 < r(N) and c(N + 1) in mspace(m) and 0 < r(N + 1) and r(N + 1) <= 1 / (real(N) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(c(N + 1), y)) <= r(N + 1), y in mball(m, Pair(c(N), r(N))) and y in g(N)) for y in pts_a) = al(N)
                                rN: r(N + 1) <= 1 / (real(N) + 1) = by(blast, an)
                                an1: c(N + 1) in mspace(m) and 0 < r(N + 1) and c(N + 1 + 1) in mspace(m) and 0 < r(N + 1 + 1) and r(N + 1 + 1) <= 1 / (real(N + 1) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(c(N + 1 + 1), y)) <= r(N + 1 + 1), y in mball(m, Pair(c(N + 1), r(N + 1))) and y in g(N + 1)) for y in pts_a) = al(N + 1)
                                c1m: c(N + 1) in mspace(m) = by(blast, an1)
                                for i in nat:
                                    for j in nat:
                                        if N + 1 <= i and N + 1 <= j:
                                            li: N + 1 <= i = auto
                                            lj: N + 1 <= j = auto
                                            ni: all(implies(N + 1 <= j, mdist(m, Pair(c(N + 1), c(j))) <= r(N + 1)) for j in nat) = near(N + 1)
                                            a: implies(N + 1 <= i, mdist(m, Pair(c(N + 1), c(i))) <= r(N + 1)) = ni(i)
                                            b: implies(N + 1 <= j, mdist(m, Pair(c(N + 1), c(j))) <= r(N + 1)) = ni(j)
                                            di: mdist(m, Pair(c(N + 1), c(i))) <= r(N + 1) = by(a, li)
                                            dj: mdist(m, Pair(c(N + 1), c(j))) <= r(N + 1) = by(b, lj)
                                            ai: c(i) in mspace(m) and 0 < r(i) and c(i + 1) in mspace(m) and 0 < r(i + 1) and r(i + 1) <= 1 / (real(i) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(c(i + 1), y)) <= r(i + 1), y in mball(m, Pair(c(i), r(i))) and y in g(i)) for y in pts_a) = al(i)
                                            aj: c(j) in mspace(m) and 0 < r(j) and c(j + 1) in mspace(m) and 0 < r(j + 1) and r(j + 1) <= 1 / (real(j) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(c(j + 1), y)) <= r(j + 1), y in mball(m, Pair(c(j), r(j))) and y in g(j)) for y in pts_a) = al(j)
                                            cim: c(i) in mspace(m) = by(blast, ai)
                                            cjm: c(j) in mspace(m) = by(blast, aj)
                                            sy: mdist(m, Pair(c(i), c(N + 1))) == mdist(m, Pair(c(N + 1), c(i))) = L.mdist_sym
                                            tr: mdist(m, Pair(c(i), c(j))) <= mdist(m, Pair(c(i), c(N + 1))) + mdist(m, Pair(c(N + 1), c(j))) = L.mdist_triangle(cim, c1m, cjm)
                                            fin: mdist(m, Pair(c(i), c(j))) < e = linarith(tr, sy, di, dj, rN, hN, e3)
                                w: any(all(all(implies(M <= i, implies(M <= j, mdist(m, Pair(c(i), c(j))) < e)) for j in nat) for i in nat) for M in nat) = by(auto, witness=N + 1)
                        cms: all(c(n) in mspace(m) for n in nat) = by(al)
                        cau0: all(implies(0 < e, any(all(all(implies(M <= i, implies(M <= j, mdist(m, Pair(c(i), c(j))) < e)) for j in nat) for i in nat) for M in nat)) for e in real) = auto
                        cau: mcauchy(m, c) = by(L.mcauchy_def, cms, cau0)
                        ia: implies(mcauchy(m, c), any(limitin(mtopology(m), c, l, sequentially) for l in pts_a)) = am(c)
                        lex: any(limitin(mtopology(m), c, l, sequentially) for l in pts_a) = by(ia, cau)
                        l, hl = choose(lex)
                        lim: l in mspace(m) and all(implies(0 < e, any(all(implies(M <= n, c(n) in mspace(m) and mdist(m, Pair(c(n), l)) < e) for n in nat) for M in nat)) for e in real) = by(L.polish_limitin_seq, hl)
                        lm: l in mspace(m) = by(blast, lim)
                        lim2: all(implies(0 < e, any(all(implies(M <= n, c(n) in mspace(m) and mdist(m, Pair(c(n), l)) < e) for n in nat) for M in nat)) for e in real) = by(blast, lim)
                        for n in nat:
                            an: c(n) in mspace(m) and 0 < r(n) and c(n + 1) in mspace(m) and 0 < r(n + 1) and r(n + 1) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(c(n + 1), y)) <= r(n + 1), y in mball(m, Pair(c(n), r(n))) and y in g(n)) for y in pts_a) = al(n)
                            cnm: c(n) in mspace(m) = by(blast, an)
                            for e in real:
                                if 0 < e:
                                    he: 0 < e = auto
                                    le2: implies(0 < e, any(all(implies(M <= k, c(k) in mspace(m) and mdist(m, Pair(c(k), l)) < e) for k in nat) for M in nat)) = lim2(e)
                                    ex: any(all(implies(M <= k, c(k) in mspace(m) and mdist(m, Pair(c(k), l)) < e) for k in nat) for M in nat) = by(le2, he)
                                    M, hM = choose(ex)
                                    mk = max(M, n)
                                    b1: M <= max(M, n) = L.polish_le_nat_max_left
                                    b2: n <= max(M, n) = L.polish_le_nat_max_right
                                    ik: implies(M <= max(M, n), c(max(M, n)) in mspace(m) and mdist(m, Pair(c(max(M, n)), l)) < e) = hM(max(M, n))
                                    ck: c(max(M, n)) in mspace(m) and mdist(m, Pair(c(max(M, n)), l)) < e = by(ik, b1)
                                    ckm: c(max(M, n)) in mspace(m) = by(blast, ck)
                                    ckl: mdist(m, Pair(c(max(M, n)), l)) < e = by(blast, ck)
                                    nn: all(implies(n <= j, mdist(m, Pair(c(n), c(j))) <= r(n)) for j in nat) = near(n)
                                    nk: implies(n <= max(M, n), mdist(m, Pair(c(n), c(max(M, n)))) <= r(n)) = nn(max(M, n))
                                    dk: mdist(m, Pair(c(n), c(max(M, n)))) <= r(n) = by(nk, b2)
                                    tr: mdist(m, Pair(c(n), l)) <= mdist(m, Pair(c(n), c(max(M, n)))) + mdist(m, Pair(c(max(M, n)), l)) = L.mdist_triangle(cnm, ckm, lm)
                                    q: mdist(m, Pair(c(n), l)) <= r(n) + e = linarith(tr, dk, ckl)
                            qs: all(implies(0 < e, mdist(m, Pair(c(n), l)) <= r(n) + e) for e in real) = auto
                            le: mdist(m, Pair(c(n), l)) <= r(n) = L.polish_le_epsilon(qs)
                        inball: all(mdist(m, Pair(c(n), l)) <= r(n) for n in nat) = auto
                        for n in nat:
                            an: c(n) in mspace(m) and 0 < r(n) and c(n + 1) in mspace(m) and 0 < r(n + 1) and r(n + 1) <= 1 / (real(n) + 1) and all(implies(y in mspace(m) and mdist(m, Pair(c(n + 1), y)) <= r(n + 1), y in mball(m, Pair(c(n), r(n))) and y in g(n)) for y in pts_a) = al(n)
                            a4: all(implies(y in mspace(m) and mdist(m, Pair(c(n + 1), y)) <= r(n + 1), y in mball(m, Pair(c(n), r(n))) and y in g(n)) for y in pts_a) = by(blast, an)
                            d1: mdist(m, Pair(c(n + 1), l)) <= r(n + 1) = inball(n + 1)
                            i4: implies(l in mspace(m) and mdist(m, Pair(c(n + 1), l)) <= r(n + 1), l in mball(m, Pair(c(n), r(n))) and l in g(n)) = a4(l)
                            res: l in mball(m, Pair(c(n), r(n))) and l in g(n) = by(i4, lm, d1)
                            gn: l in g(n) = L.conjD2(res)
                        allg: all(l in g(n) for n in nat) = by(auto)
                        res0: l in mball(m, Pair(c(0), r(0))) and l in g(0) = by(auto)
                        b0: l in mball(m, Pair(x, r0)) = by(res0, c0, r00)
                        lt: l in t = by(L.subsetE, r0b, b0)
                        lG0: (l in {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)}) == (l in mspace(m) and all(l in g(n) for n in nat)) = L.member_collect
                        lG: l in {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)} = by(auto, lG0, lm, allg)
                        both: l in {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)} and l in t = L.conjI(lG, lt)
                        found: any(y in {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)} and y in t for y in pts_a) = by(both, witness=l)
            xm2: x in mspace(m) = auto
            tx: x in topspace(mtopology(m)) = by(auto, tp, xm2)
            every: all(implies(open_in(mtopology(m), t), implies(x in t, any(y in {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)} and y in t for y in pts_a))) for t in polish_sets) = auto
            ic2: (x in closure_of(mtopology(m), {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)})) == (x in topspace(mtopology(m)) and all(implies(open_in(mtopology(m), t), implies(x in t, any(y in {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)} and y in t for y in pts_a))) for t in polish_sets)) = L.in_closure_of
            inc: x in closure_of(mtopology(m), {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)}) = by(auto, ic2, tx, every)
    for x in pts_a:
        if x in closure_of(mtopology(m), {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)}):
            ic3: (x in closure_of(mtopology(m), {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)})) == (x in topspace(mtopology(m)) and all(implies(open_in(mtopology(m), t), implies(x in t, any(y in {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)} and y in t for y in pts_a))) for t in polish_sets)) = L.in_closure_of
            xc: x in closure_of(mtopology(m), {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)}) = auto
            d: x in topspace(mtopology(m)) and all(implies(open_in(mtopology(m), t), implies(x in t, any(y in {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)} and y in t for y in pts_a))) for t in polish_sets) = by(auto, ic3, xc)
            dt: x in topspace(mtopology(m)) = L.conjD1(d)
            r1: x in mspace(m) = by(dt, tp)
    a1: all(implies(x in mspace(m), x in closure_of(mtopology(m), {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)})) for x in pts_a) = auto
    a2: all(implies(x in closure_of(mtopology(m), {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)}), x in mspace(m)) for x in pts_a) = auto
    s1: mspace(m) <= closure_of(mtopology(m), {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)}) = by(L.subsetI, a1)
    s2: closure_of(mtopology(m), {x for x in pts_a if x in mspace(m) and all(x in g(n) for n in nat)}) <= mspace(m) = by(L.subsetI, a2)
    return by(L.subset_antisym, s2, s1)


# Compactness in metric spaces.

@theorem(theory="polish_spaces")
def polish_finite_max(k: Set[b], f: Fn[b, nat]):
    """A function on a finite set has an upper bound among the numbers."""
    given(hk=finite(k))
    show(any(all(implies(c in k, f(c) <= N) for c in pts_b) for N in nat))
    fi: finite(image(f, k)) = L.finite_image(hk)
    nf: finite(image(f, k)) == any(all(implies(x in image(f, k), x <= a) for x in nat) for a in nat) = L.nat_finite
    ex: any(all(implies(x in image(f, k), x <= a) for x in nat) for a in nat) = by(auto, nf, fi)
    N, hN = choose(ex)
    for c in pts_b:
        if c in k:
            ck: c in k = auto
            ii: (f(c) in image(f, k)) == any(f(c) == f(x) and x in k for x in pts_b) = L.in_image
            ex2: any(f(c) == f(x) and x in k for x in pts_b) = by(ck, witness=c)
            im: f(c) in image(f, k) = by(auto, ii, ex2)
            i: implies(f(c) in image(f, k), f(c) <= N) = hN(f(c))
            le: f(c) <= N = by(i, im)
    al: all(implies(c in k, f(c) <= N) for c in pts_b) = auto
    return by(al, witness=N)


@theorem(theory="polish_spaces")
def polish_strict_mono(r: Fn[nat, nat], i: nat, j: nat):
    """A sequence that increases at each step is strictly increasing."""
    given(h=all(r(n) < r(Suc(n)) for n in nat), ij=i < j)
    show(r(i) < r(j))
    nz: ~(i < 0) = linarith
    base: implies(i < 0, r(i) < r(0)) = by(blast, nz)
    for k in nat:
        if implies(i < k, r(i) < r(k)):
            ih: implies(i < k, r(i) < r(k)) = auto
            if i < Suc(k):
                st: r(k) < r(Suc(k)) = h(k)
                if i == k:
                    eq: i == k = auto
                    q: r(i) < r(Suc(k)) = by(auto, st, eq)
                else:
                    le: i < k = auto
                    a: r(i) < r(k) = by(ih, le)
                    q2: r(i) < r(Suc(k)) = linarith(a, st)
    stp: all(implies(implies(i < k, r(i) < r(k)), implies(i < Suc(k), r(i) < r(Suc(k)))) for k in nat) = auto
    res: r(i) < r(j) = L.nat_induct(base, stp, ij, P=lambda k: implies(i < k, r(i) < r(k)), n=j)


@theorem(theory="polish_spaces")
def polish_cluster_subseq(m: "'a metric", u: Fn[nat, a], l: a):
    """A cluster point of a sequence is the limit of a subsequence."""
    given(hl=l in mspace(m), hu=all(u(n) in mspace(m) for n in nat), cl=all(implies(0 < e, all(any(N <= n and mdist(m, Pair(u(n), l)) < e for n in nat) for N in nat)) for e in real))
    show(any(all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps))
    start = Some(Pred[nat](lambda p: mdist(m, Pair(u(p), l)) < 1))
    step = Fn[nat, "nat ⇒ nat"](lambda k: Fn[nat, nat](lambda q: Some(Pred[nat](lambda p: q < p and mdist(m, Pair(u(p), l)) < 1 / (real(k) + 1)))))
    r = Fn[nat, nat](lambda n: polish_rec(step, start, n))
    for k in nat:
        rs: polish_rec(step, start, k + 1) == step(k, polish_rec(step, start, k)) = L.polish_rec_add1
        rs2: r(Suc(k)) == Some(Pred[nat](lambda p: r(k) < p and mdist(m, Pair(u(p), l)) < 1 / (real(k) + 1))) = by(rs, L.add_1_right)
        iv: 0 < 1 / (real(k) + 1) and 1 / (real(k) + 1) <= 1 = L.polish_inv_suc
        iv1: 0 < 1 / (real(k) + 1) = L.conjD1(iv)
        ci: implies(0 < 1 / (real(k) + 1), all(any(N <= n and mdist(m, Pair(u(n), l)) < 1 / (real(k) + 1) for n in nat) for N in nat)) = cl(1 / (real(k) + 1))
        al: all(any(N <= n and mdist(m, Pair(u(n), l)) < 1 / (real(k) + 1) for n in nat) for N in nat) = by(ci, iv1)
        ex: any(Suc(r(k)) <= n and mdist(m, Pair(u(n), l)) < 1 / (real(k) + 1) for n in nat) = al(Suc(r(k)))
        w, hw = choose(ex)
        w1: Suc(r(k)) <= w = auto
        w2: r(k) < w = linarith(w1)
        w3: mdist(m, Pair(u(w), l)) < 1 / (real(k) + 1) = auto
        both: r(k) < w and mdist(m, Pair(u(w), l)) < 1 / (real(k) + 1) = L.conjI(w2, w3)
        sm: r(k) < Some(Pred[nat](lambda p: r(k) < p and mdist(m, Pair(u(p), l)) < 1 / (real(k) + 1))) and mdist(m, Pair(u(Some(Pred[nat](lambda p: r(k) < p and mdist(m, Pair(u(p), l)) < 1 / (real(k) + 1)))), l)) < 1 / (real(k) + 1) = L.someI(both, P=Pred[nat](lambda p: r(k) < p and mdist(m, Pair(u(p), l)) < 1 / (real(k) + 1)), x=w)
        st: r(k) < r(Suc(k)) and mdist(m, Pair(u(r(Suc(k))), l)) < 1 / (real(k) + 1) = by(sm, rs2)
    sts: all(r(k) < r(Suc(k)) and mdist(m, Pair(u(r(Suc(k))), l)) < 1 / (real(k) + 1) for k in nat) = auto
    for n in nat:
        sn: r(n) < r(Suc(n)) and mdist(m, Pair(u(r(Suc(n))), l)) < 1 / (real(n) + 1) = sts(n)
        inc: r(n) < r(Suc(n)) = L.conjD1(sn)
    incs: all(r(n) < r(Suc(n)) for n in nat) = auto
    for i in nat:
        for j in nat:
            if i < j:
                ij: i < j = auto
                mono: r(i) < r(j) = L.polish_strict_mono(incs, ij, r=r, i=i, j=j)
    monos: all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) = auto
    for e in real:
        if 0 < e:
            he: 0 < e = auto
            si: any(1 / (real(N) + 1) < e for N in nat) = L.polish_small_inv(he)
            N, hN = choose(si)
            for n in nat:
                if N + 1 <= n:
                    nl: N + 1 <= n = auto
                    eq: Suc(n - 1) == n = linarith(nl)
                    np: N <= n - 1 = linarith(nl)
                    sp: r(n - 1) < r(Suc(n - 1)) and mdist(m, Pair(u(r(Suc(n - 1))), l)) < 1 / (real(n - 1) + 1) = sts(n - 1)
                    d1: mdist(m, Pair(u(r(Suc(n - 1))), l)) < 1 / (real(n - 1) + 1) = L.conjD2(sp)
                    mo: 1 / (real(n - 1) + 1) <= 1 / (real(N) + 1) = L.polish_inv_suc_mono(np)
                    d2: mdist(m, Pair(u(r(Suc(n - 1))), l)) < e = linarith(d1, mo, hN)
                    d3: mdist(m, Pair(u(r(n)), l)) < e = by(d2, eq)
                    um: u(r(n)) in mspace(m) = hu(r(n))
                    res1: u(r(n)) in mspace(m) and mdist(m, Pair(u(r(n)), l)) < e = L.conjI(um, d3)
            w: any(all(implies(M <= n, u(r(n)) in mspace(m) and mdist(m, Pair(u(r(n)), l)) < e) for n in nat) for M in nat) = by(auto, witness=N + 1)
    al: all(implies(0 < e, any(all(implies(M <= n, u(r(n)) in mspace(m) and mdist(m, Pair(u(r(n)), l)) < e) for n in nat) for M in nat)) for e in real) = auto
    ls: limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) == (l in mspace(m) and all(implies(0 < e, any(all(implies(M <= n, u(r(n)) in mspace(m) and mdist(m, Pair(u(r(n)), l)) < e) for n in nat) for M in nat)) for e in real)) = L.polish_limitin_seq
    lim: limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) = by(auto, ls, hl, al)
    both: all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) = L.conjI(monos, lim)
    return by(both, witness=r)


@theorem(theory="polish_spaces")
def polish_compact_cluster(m: "'a metric", s: Set[a], u: Fn[nat, a]):
    """A sequence in a compact set has a cluster point in the set."""
    given(h=compact_in(mtopology(m), s), us=all(u(n) in s for n in nat))
    show(any(l in s and all(implies(0 < e, all(any(N <= n and mdist(m, Pair(u(n), l)) < e for n in nat) for N in nat)) for e in real) for l in pts_a))
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    ssT: s <= topspace(mtopology(m)) = L.compact_in_subset_topspace(h)
    ssM: s <= mspace(m) = by(ssT, tp)
    if any(l in s and all(implies(0 < e, all(any(N <= n and mdist(m, Pair(u(n), l)) < e for n in nat) for N in nat)) for e in real) for l in pts_a):
        found: any(l in s and all(implies(0 < e, all(any(N <= n and mdist(m, Pair(u(n), l)) < e for n in nat) for N in nat)) for e in real) for l in pts_a) = auto
    else:
        none: ~any(l in s and all(implies(0 < e, all(any(N <= n and mdist(m, Pair(u(n), l)) < e for n in nat) for N in nat)) for e in real) for l in pts_a) = auto
        W = {t for t in polish_sets if open_in(mtopology(m), t) and any(all(implies(N <= n, ~(u(n) in t)) for n in nat) for N in nat)}
        for t in polish_sets:
            mw: (t in W) == (open_in(mtopology(m), t) and any(all(implies(N <= n, ~(u(n) in t)) for n in nat) for N in nat)) = L.member_collect
        for t in polish_sets:
            if t in W:
                a: open_in(mtopology(m), t) and any(all(implies(N <= n, ~(u(n) in t)) for n in nat) for N in nat) = by(auto, mw)
                o: open_in(mtopology(m), t) = L.conjD1(a)
        allopen: all(implies(t in W, open_in(mtopology(m), t)) for t in polish_sets) = auto
        for x in pts_a:
            if x in s:
                xs: x in s = auto
                xm: x in mspace(m) = by(L.subsetE, ssM, xs)
                if all(implies(0 < e, all(any(N <= n and mdist(m, Pair(u(n), x)) < e for n in nat) for N in nat)) for e in real):
                    cl: all(implies(0 < e, all(any(N <= n and mdist(m, Pair(u(n), x)) < e for n in nat) for N in nat)) for e in real) = auto
                    both0: x in s and all(implies(0 < e, all(any(N <= n and mdist(m, Pair(u(n), x)) < e for n in nat) for N in nat)) for e in real) = L.conjI(xs, cl)
                    w: any(l in s and all(implies(0 < e, all(any(N <= n and mdist(m, Pair(u(n), l)) < e for n in nat) for N in nat)) for e in real) for l in pts_a) = by(both0, witness=x)
                    bad0: False = by(blast, w, none)
                nc: ~all(implies(0 < e, all(any(N <= n and mdist(m, Pair(u(n), x)) < e for n in nat) for N in nat)) for e in real) = auto
                ex: any(0 < e and any(all(implies(N <= n, ~(mdist(m, Pair(u(n), x)) < e)) for n in nat) for N in nat) for e in real) = by(blast, nc)
                e, he = choose(ex)
                e0: 0 < e = auto
                exN: any(all(implies(N <= n, ~(mdist(m, Pair(u(n), x)) < e)) for n in nat) for N in nat) = auto
                N, hN = choose(exN)
                ob: open_in(mtopology(m), mball(m, Pair(x, e))) = L.open_in_mball
                for n in nat:
                    if N <= n:
                        le: N <= n = auto
                        i: implies(N <= n, ~(mdist(m, Pair(u(n), x)) < e)) = hN(n)
                        nd: ~(mdist(m, Pair(u(n), x)) < e) = by(i, le)
                        if u(n) in mball(m, Pair(x, e)):
                            bm: u(n) in mball(m, Pair(x, e)) = auto
                            ib: (u(n) in mball(m, Pair(x, e))) == (x in mspace(m) and u(n) in mspace(m) and mdist(m, Pair(x, u(n))) < e) = L.in_mball
                            lt: mdist(m, Pair(x, u(n))) < e = by(auto, ib, bm)
                            un: u(n) in s = us(n)
                            unm: u(n) in mspace(m) = by(L.subsetE, ssM, un)
                            sy: mdist(m, Pair(u(n), x)) == mdist(m, Pair(x, u(n))) = L.mdist_sym
                            lt2: mdist(m, Pair(u(n), x)) < e = by(lt, sy)
                            bad: False = by(blast, lt2, nd)
                        nin: ~(u(n) in mball(m, Pair(x, e))) = auto
                av: all(implies(N <= n, ~(u(n) in mball(m, Pair(x, e)))) for n in nat) = auto
                avx: any(all(implies(M <= n, ~(u(n) in mball(m, Pair(x, e)))) for n in nat) for M in nat) = by(av, witness=N)
                mwb: (mball(m, Pair(x, e)) in W) == (open_in(mtopology(m), mball(m, Pair(x, e))) and any(all(implies(M <= n, ~(u(n) in mball(m, Pair(x, e)))) for n in nat) for M in nat)) = L.member_collect
                bw: mball(m, Pair(x, e)) in W = by(auto, mwb, ob, avx)
                cx: x in mball(m, Pair(x, e)) = L.polish_centre_in_mball(xm, e0)
                both: x in mball(m, Pair(x, e)) and mball(m, Pair(x, e)) in W = L.conjI(cx, bw)
                in1: any(x in t and t in W for t in polish_sets) = by(both, witness=mball(m, Pair(x, e)))
                un: x in Union(W) = by(L.member_Union, in1)
        cov0: all(implies(x in s, x in Union(W)) for x in pts_a) = auto
        cov: s <= Union(W) = by(L.subsetI, cov0)
        fin: any(finite(V) and V <= W and s <= Union(V) for V in set_families) = L.compact_in_subcover(h, allopen, cov)
        V, hV = choose(fin)
        fv: finite(V) = auto
        vw: V <= W = auto
        sv: s <= Union(V) = auto
        Nf = Fn["'a set", nat](lambda t: Some(Pred[nat](lambda N: all(implies(N <= n, ~(u(n) in t)) for n in nat))))
        mx: any(all(implies(t in V, Nf(t) <= M) for t in polish_sets) for M in nat) = by(L.polish_finite_max, fv)
        M, hM = choose(mx)
        um: u(M) in s = us(M)
        uu: u(M) in Union(V) = by(L.subsetE, sv, um)
        ex: any(u(M) in t and t in V for t in polish_sets) = by(L.member_Union, uu)
        t, ht = choose(ex)
        ut: u(M) in t = auto
        tv: t in V = auto
        tw: t in W = by(L.subsetE, vw, tv)
        a: open_in(mtopology(m), t) and any(all(implies(N <= n, ~(u(n) in t)) for n in nat) for N in nat) = by(auto, tw, mw)
        exN: any(all(implies(N <= n, ~(u(n) in t)) for n in nat) for N in nat) = L.conjD2(a)
        N0, hN0 = choose(exN)
        sm: all(implies(Some(Pred[nat](lambda N: all(implies(N <= n, ~(u(n) in t)) for n in nat))) <= n, ~(u(n) in t)) for n in nat) = L.someI(hN0, P=Pred[nat](lambda N: all(implies(N <= n, ~(u(n) in t)) for n in nat)), x=N0)
        i: implies(t in V, Nf(t) <= M) = hM(t)
        le: Nf(t) <= M = by(i, tv)
        j: implies(Nf(t) <= M, ~(u(M) in t)) = sm(M)
        no: ~(u(M) in t) = by(j, le)
        bad: False = by(blast, no, ut)
        found2: any(l in s and all(implies(0 < e, all(any(N <= n and mdist(m, Pair(u(n), l)) < e for n in nat) for N in nat)) for e in real) for l in pts_a) = by(blast, bad)


@theorem(theory="polish_spaces")
def compact_in_imp_seq_compact_in(m: "'a metric", s: Set[a]):
    """A compact subset of a metric space is sequentially compact."""
    given(h=compact_in(mtopology(m), s))
    show(seq_compact_in(mtopology(m), s))
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    ssT: s <= topspace(mtopology(m)) = L.compact_in_subset_topspace(h)
    ssM: s <= mspace(m) = by(ssT, tp)
    for u in pt_seqs:
        if all(u(n) in s for n in nat):
            us: all(u(n) in s for n in nat) = auto
            for n in nat:
                un: u(n) in s = us(n)
                um0: u(n) in mspace(m) = by(L.subsetE, ssM, un)
            um: all(u(n) in mspace(m) for n in nat) = auto
            cluster: any(l in s and all(implies(0 < e, all(any(N <= n and mdist(m, Pair(u(n), l)) < e for n in nat) for N in nat)) for e in real) for l in pts_a) = by(L.polish_compact_cluster, h, us)
            l, hl = choose(cluster)
            ls: l in s = auto
            cl: all(implies(0 < e, all(any(N <= n and mdist(m, Pair(u(n), l)) < e for n in nat) for N in nat)) for e in real) = auto
            lm: l in mspace(m) = by(L.subsetE, ssM, ls)
            sub: any(all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps) = L.polish_cluster_subseq(lm, um, cl)
            r, hr = choose(sub)
            t3: l in s and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) = by(auto, ls, hr)
            inr: any(l in s and all(implies(i < j, q(i) < q(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(q(n)), l, sequentially) for q in nat_maps) = by(t3, witness=r)
            res: any(any(k in s and all(implies(i < j, q(i) < q(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(q(n)), k, sequentially) for q in nat_maps) for k in pts_a) = by(inr, witness=l)
    al: all(implies(all(u(n) in s for n in nat), any(any(k in s and all(implies(i < j, q(i) < q(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(q(n)), k, sequentially) for q in nat_maps) for k in pts_a)) for u in pt_seqs) = auto
    return by(L.seq_compact_in_def, ssT, al)


@theorem(theory="polish_spaces")
def polish_increasing(A: "nat ⇒ 'a set", i: nat, j: nat):
    """A sequence of sets that grows at each step is increasing."""
    given(h=all(A(n) <= A(Suc(n)) for n in nat), ij=i <= j)
    show(A(i) <= A(j))
    base: implies(i <= 0, A(i) <= A(0)) = by(blast)
    for k in nat:
        if implies(i <= k, A(i) <= A(k)):
            ih: implies(i <= k, A(i) <= A(k)) = auto
            if i <= Suc(k):
                if i == Suc(k):
                    q: A(i) <= A(Suc(k)) = by(blast)
                else:
                    le: i <= k = auto
                    rec: A(i) <= A(k) = by(ih, le)
                    st: A(k) <= A(Suc(k)) = h(k)
                    q2: A(i) <= A(Suc(k)) = by(L.subset_trans, rec, st)
    stp: all(implies(implies(i <= k, A(i) <= A(k)), implies(i <= Suc(k), A(i) <= A(Suc(k)))) for k in nat) = auto
    res: A(i) <= A(j) = L.nat_induct(base, stp, ij, P=lambda k: implies(i <= k, A(i) <= A(k)), n=j)


@theorem(theory="polish_spaces")
def seq_compact_in_imp_totally_bounded_in(m: "'a metric", s: Set[a]):
    """A sequentially compact set is totally bounded."""
    given(h=seq_compact_in(mtopology(m), s))
    show(totally_bounded_in(m, s))
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    d: s <= topspace(mtopology(m)) and all(implies(all(u(n) in s for n in nat), any(any(l in s and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps) for l in pts_a)) for u in pt_seqs) = by(L.seq_compact_in_def, h)
    ssT: s <= topspace(mtopology(m)) = L.conjD1(d)
    ssM: s <= mspace(m) = by(ssT, tp)
    sq: all(implies(all(u(n) in s for n in nat), any(any(l in s and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps) for l in pts_a)) for u in pt_seqs) = L.conjD2(d)
    for e in real:
        if 0 < e:
            e0: 0 < e = auto
            if any(finite(k) and k <= s and all(implies(x in s, any(c in k and x in mball(m, Pair(c, e)) for c in pts_a)) for x in pts_a) for k in polish_sets):
                found: any(finite(k) and k <= s and all(implies(x in s, any(c in k and x in mball(m, Pair(c, e)) for c in pts_a)) for x in pts_a) for k in polish_sets) = auto
            else:
                none: ~any(finite(k) and k <= s and all(implies(x in s, any(c in k and x in mball(m, Pair(c, e)) for c in pts_a)) for x in pts_a) for k in polish_sets) = auto
                pick = Fn["'a set", "'a"](lambda k: Some(Pred[a](lambda x: x in s and all(implies(c in k, ~(x in mball(m, Pair(c, e)))) for c in pts_a))))
                step = Fn[nat, "'a set ⇒ 'a set"](lambda n: Fn["'a set", "'a set"](lambda k: insert(pick(k), k)))
                K = Fn[nat, "'a set"](lambda n: polish_rec(step, empty_set(), n))
                u = Fn[nat, "'a"](lambda n: pick(K(n)))
                for k in polish_sets:
                    if finite(k) and k <= s:
                        fk: finite(k) = auto
                        ks: k <= s = auto
                        if all(implies(x in s, any(c in k and x in mball(m, Pair(c, e)) for c in pts_a)) for x in pts_a):
                            cov: all(implies(x in s, any(c in k and x in mball(m, Pair(c, e)) for c in pts_a)) for x in pts_a) = auto
                            all3: finite(k) and k <= s and all(implies(x in s, any(c in k and x in mball(m, Pair(c, e)) for c in pts_a)) for x in pts_a) = by(auto, fk, ks, cov)
                            wit: any(finite(j) and j <= s and all(implies(x in s, any(c in j and x in mball(m, Pair(c, e)) for c in pts_a)) for x in pts_a) for j in polish_sets) = by(all3, witness=k)
                            bad: False = by(blast, wit, none)
                        unc: ~all(implies(x in s, any(c in k and x in mball(m, Pair(c, e)) for c in pts_a)) for x in pts_a) = auto
                        ex: any(x in s and all(implies(c in k, ~(x in mball(m, Pair(c, e)))) for c in pts_a) for x in pts_a) = by(blast, unc)
                        w, hw = choose(ex)
                        sm: pick(k) in s and all(implies(c in k, ~(pick(k) in mball(m, Pair(c, e)))) for c in pts_a) = L.someI(hw, P=Pred[a](lambda x: x in s and all(implies(c in k, ~(x in mball(m, Pair(c, e)))) for c in pts_a)), x=w)
                good: all(implies(finite(k) and k <= s, pick(k) in s and all(implies(c in k, ~(pick(k) in mball(m, Pair(c, e)))) for c in pts_a)) for k in polish_sets) = auto
                b0: polish_rec(step, empty_set(), 0) == empty_set() = L.polish_rec_def_1
                k0: K(0) == empty_set() = by(b0)
                for n in nat:
                    rs: polish_rec(step, empty_set(), n + 1) == step(n, polish_rec(step, empty_set(), n)) = L.polish_rec_add1
                    ks: K(Suc(n)) == insert(u(n), K(n)) = by(rs, L.add_1_right)
                fe: finite(empty_set()) = L.finite_empty
                for z in pts_a:
                    if z in empty_set():
                        ne: ~(z in empty_set()) = L.member_empty
                        zi: z in empty_set() = auto
                        zz: z in s = by(blast, ne, zi)
                es0: all(implies(z in empty_set(), z in s) for z in pts_a) = auto
                es: empty_set() <= s = by(L.subsetI, es0)
                base0: finite(empty_set()) and empty_set() <= s = L.conjI(fe, es)
                bf: finite(K(0)) = by(L.finite_empty, k0)
                bs: K(0) <= s = by(es, k0)
                base: finite(K(0)) and K(0) <= s = L.conjI(bf, bs)
                for n in nat:
                    if finite(K(n)) and K(n) <= s:
                        ih: finite(K(n)) and K(n) <= s = auto
                        f1: finite(K(n)) = L.conjD1(ih)
                        f2: K(n) <= s = L.conjD2(ih)
                        g: implies(finite(K(n)) and K(n) <= s, pick(K(n)) in s and all(implies(c in K(n), ~(pick(K(n)) in mball(m, Pair(c, e)))) for c in pts_a)) = good(K(n))
                        g2: pick(K(n)) in s and all(implies(c in K(n), ~(pick(K(n)) in mball(m, Pair(c, e)))) for c in pts_a) = by(g, ih)
                        ps: u(n) in s = by(auto, g2)
                        fi: finite(insert(u(n), K(n))) = L.finite_insert(f1)
                        for z in pts_a:
                            if z in insert(u(n), K(n)):
                                mi: (z in insert(u(n), K(n))) == (z == u(n) or z in K(n)) = L.member_insert
                                zi: z in insert(u(n), K(n)) = auto
                                or1: z == u(n) or z in K(n) = by(auto, mi, zi)
                                if z == u(n):
                                    eq: z == u(n) = auto
                                    zs: z in s = by(ps, eq)
                                else:
                                    neq: ~(z == u(n)) = auto
                                    zk: z in K(n) = by(blast, or1, neq)
                                    zs2: z in s = by(L.subsetE, f2, zk)
                        sub0: all(implies(z in insert(u(n), K(n)), z in s) for z in pts_a) = auto
                        sub: insert(u(n), K(n)) <= s = by(L.subsetI, sub0)
                        ks: K(Suc(n)) == insert(u(n), K(n)) = auto
                        r1: finite(K(Suc(n))) = by(fi, ks)
                        r2: K(Suc(n)) <= s = by(sub, ks)
                        res: finite(K(Suc(n))) and K(Suc(n)) <= s = L.conjI(r1, r2)
                stp: all(implies(finite(K(n)) and K(n) <= s, finite(K(Suc(n))) and K(Suc(n)) <= s) for n in nat) = auto
                for n in nat:
                    inv: finite(K(n)) and K(n) <= s = L.nat_induct(base, stp, P=lambda j: finite(K(j)) and K(j) <= s, n=n)
                    g: implies(finite(K(n)) and K(n) <= s, pick(K(n)) in s and all(implies(c in K(n), ~(pick(K(n)) in mball(m, Pair(c, e)))) for c in pts_a)) = good(K(n))
                    g2: pick(K(n)) in s and all(implies(c in K(n), ~(pick(K(n)) in mball(m, Pair(c, e)))) for c in pts_a) = by(g, inv)
                    un: u(n) in s = by(auto, g2)
                    far: all(implies(c in K(n), ~(u(n) in mball(m, Pair(c, e)))) for c in pts_a) = by(auto, g2)
                uns: all(u(n) in s for n in nat) = auto
                for n in nat:
                    k1: K(Suc(n)) == insert(u(n), K(n)) = ks(n)
                    for z in pts_a:
                        if z in K(n):
                            zk: z in K(n) = auto
                            mz: (z in insert(u(n), K(n))) == (z == u(n) or z in K(n)) = L.member_insert
                            zi: z in insert(u(n), K(n)) = by(auto, mz, zk)
                            zs: z in K(Suc(n)) = by(zi, k1)
                    sb0: all(implies(z in K(n), z in K(Suc(n))) for z in pts_a) = auto
                    sb: K(n) <= K(Suc(n)) = by(L.subsetI, sb0)
                ss: all(K(n) <= K(Suc(n)) for n in nat) = auto
                for i in nat:
                    for j in nat:
                        if i < j:
                            ij: i < j = auto
                            sij: Suc(i) <= j = linarith(ij)
                            mono: K(Suc(i)) <= K(j) = L.polish_increasing(ss, sij, A=K, i=Suc(i), j=j)
                            mi: (u(i) in insert(u(i), K(i))) == (u(i) == u(i) or u(i) in K(i)) = L.member_insert
                            ui: u(i) in insert(u(i), K(i)) = by(auto, mi)
                            ks1: K(Suc(i)) == insert(u(i), K(i)) = ks(i)
                            uis: u(i) in K(Suc(i)) = by(ui, ks1)
                            uj: u(i) in K(j) = by(L.subsetE, mono, uis)
                            fj: all(implies(c in K(j), ~(u(j) in mball(m, Pair(c, e)))) for c in pts_a) = far(j)
                            fc: implies(u(i) in K(j), ~(u(j) in mball(m, Pair(u(i), e)))) = fj(u(i))
                            no: ~(u(j) in mball(m, Pair(u(i), e))) = by(fc, uj)
                sep: all(all(implies(i < j, ~(u(j) in mball(m, Pair(u(i), e)))) for j in nat) for i in nat) = auto
                sq1: implies(all(u(n) in s for n in nat), any(any(l in s and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps) for l in pts_a)) = sq(u)
                exl: any(any(l in s and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps) for l in pts_a) = by(sq1, uns)
                l, hl = choose(exl)
                exr: any(l in s and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps) = auto
                r, hr = choose(exr)
                mono: all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) = auto
                lim: limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) = auto
                for n in nat:
                    a0: u(r(n)) in s = uns(r(n))
                    a1: u(r(n)) in mspace(m) = by(L.subsetE, ssM, a0)
                urm: all(u(r(n)) in mspace(m) for n in nat) = auto
                cau: mcauchy(m, lambda n: u(r(n))) = L.convergent_imp_mcauchy(urm, lim)
                cp: all(u(r(n)) in mspace(m) for n in nat) and all(implies(0 < d, any(all(implies(N <= i, implies(N <= j, mdist(m, Pair(u(r(i)), u(r(j)))) < d)) for i in nat for j in nat) for N in nat)) for d in real) = by(L.polish_mcauchy_parts, cau)
                cc: all(implies(0 < d, any(all(implies(N <= i, implies(N <= j, mdist(m, Pair(u(r(i)), u(r(j)))) < d)) for i in nat for j in nat) for N in nat)) for d in real) = L.conjD2(cp)
                ce: implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(m, Pair(u(r(i)), u(r(j)))) < e)) for i in nat for j in nat) for N in nat)) = cc(e)
                exN: any(all(implies(N <= i, implies(N <= j, mdist(m, Pair(u(r(i)), u(r(j)))) < e)) for i in nat for j in nat) for N in nat) = by(ce, e0)
                N, hN = choose(exN)
                n1: N <= N = linarith
                n2: N <= N + 1 = linarith
                n3: N < N + 1 = linarith
                q1: implies(N <= N, implies(N <= N + 1, mdist(m, Pair(u(r(N)), u(r(N + 1)))) < e)) = hN(N, N + 1)
                q: mdist(m, Pair(u(r(N)), u(r(N + 1)))) < e = by(q1, n1, n2)
                rr: implies(N < N + 1, r(N) < r(N + 1)) = mono(N, N + 1)
                rl: r(N) < r(N + 1) = by(rr, n3)
                s1: all(implies(r(N) < j, ~(u(j) in mball(m, Pair(u(r(N)), e)))) for j in nat) = sep(r(N))
                s2: implies(r(N) < r(N + 1), ~(u(r(N + 1)) in mball(m, Pair(u(r(N)), e)))) = s1(r(N + 1))
                out: ~(u(r(N + 1)) in mball(m, Pair(u(r(N)), e))) = by(s2, rl)
                m1: u(r(N)) in mspace(m) = urm(N)
                m2: u(r(N + 1)) in mspace(m) = urm(N + 1)
                ib: (u(r(N + 1)) in mball(m, Pair(u(r(N)), e))) == (u(r(N)) in mspace(m) and u(r(N + 1)) in mspace(m) and mdist(m, Pair(u(r(N)), u(r(N + 1)))) < e) = L.in_mball
                inn: u(r(N + 1)) in mball(m, Pair(u(r(N)), e)) = by(auto, ib, m1, m2, q)
                bad2: False = by(blast, inn, out)
                found2: any(finite(k) and k <= s and all(implies(x in s, any(c in k and x in mball(m, Pair(c, e)) for c in pts_a)) for x in pts_a) for k in polish_sets) = by(blast, bad2)
    al: all(implies(0 < e, any(finite(k) and k <= s and all(implies(x in s, any(c in k and x in mball(m, Pair(c, e)) for c in pts_a)) for x in pts_a) for k in polish_sets)) for e in real) = auto
    return by(L.totally_bounded_in_def, al)


@theorem(theory="polish_spaces")
def seq_compact_in_imp_mcomplete(m: "'a metric", s: Set[a]):
    """A sequentially compact set is complete."""
    given(h=seq_compact_in(mtopology(m), s))
    show(mcomplete(submetric(m, s)))
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    d: s <= topspace(mtopology(m)) and all(implies(all(u(n) in s for n in nat), any(any(l in s and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps) for l in pts_a)) for u in pt_seqs) = by(L.seq_compact_in_def, h)
    sq: all(implies(all(u(n) in s for n in nat), any(any(l in s and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps) for l in pts_a)) for u in pt_seqs) = L.conjD2(d)
    k = submetric(m, s)
    for u in pt_seqs:
        if mcauchy(k, u):
            cs: all(u(n) in s for n in nat) and mcauchy(m, u) = by(L.mcauchy_submetric, auto)
            us: all(u(n) in s for n in nat) = L.conjD1(cs)
            cm: mcauchy(m, u) = L.conjD2(cs)
            sq1: implies(all(u(n) in s for n in nat), any(any(l in s and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps) for l in pts_a)) = sq(u)
            exl: any(any(l in s and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps) for l in pts_a) = by(sq1, us)
            l, hl = choose(exl)
            exr: any(l in s and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps) = auto
            r, hr = choose(exr)
            ls: l in s = auto
            mono: all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) = auto
            lim: limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) = auto
            full: limitin(mtopology(m), u, l, sequentially) = L.mcauchy_convergent_subsequence(cm, mono, lim)
            eq: limitin(mtopology(k), u, l, sequentially) == limitin(mtopology(m), u, l, sequentially) = L.polish_limitin_submetric(us, ls)
            lk: limitin(mtopology(k), u, l, sequentially) = by(auto, eq, full)
            res: any(limitin(mtopology(k), u, x, sequentially) for x in pts_a) = by(lk, witness=l)
    al: all(implies(mcauchy(k, u), any(limitin(mtopology(k), u, x, sequentially) for x in pts_a)) for u in pt_seqs) = auto
    return by(L.mcomplete_def, al)


@theorem(theory="polish_spaces")
def lebesgue_number_lemma(m: "'a metric", s: Set[a], U: Set[Set[a]]):
    """Lebesgue's number lemma: for an open cover of a sequentially compact set there is a radius such that every ball about a point of the set lies in one member."""
    given(h=seq_compact_in(mtopology(m), s), o=all(implies(t in U, open_in(mtopology(m), t)) for t in polish_sets), cov=s <= Union(U))
    show(any(0 < e and all(implies(x in s, any(t in U and mball(m, Pair(x, e)) <= t for t in polish_sets)) for x in pts_a) for e in real))
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    d: s <= topspace(mtopology(m)) and all(implies(all(u(n) in s for n in nat), any(any(l in s and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps) for l in pts_a)) for u in pt_seqs) = by(L.seq_compact_in_def, h)
    ssT: s <= topspace(mtopology(m)) = L.conjD1(d)
    ssM: s <= mspace(m) = by(ssT, tp)
    sq: all(implies(all(u(n) in s for n in nat), any(any(l in s and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps) for l in pts_a)) for u in pt_seqs) = L.conjD2(d)
    if any(0 < e and all(implies(x in s, any(t in U and mball(m, Pair(x, e)) <= t for t in polish_sets)) for x in pts_a) for e in real):
        found: any(0 < e and all(implies(x in s, any(t in U and mball(m, Pair(x, e)) <= t for t in polish_sets)) for x in pts_a) for e in real) = auto
    else:
        none: ~any(0 < e and all(implies(x in s, any(t in U and mball(m, Pair(x, e)) <= t for t in polish_sets)) for x in pts_a) for e in real) = auto
        bad = Fn[nat, "'a"](lambda n: Some(Pred[a](lambda x: x in s and all(implies(t in U, ~(mball(m, Pair(x, 1 / (real(n) + 1))) <= t)) for t in polish_sets))))
        for n in nat:
            iv: 0 < 1 / (real(n) + 1) and 1 / (real(n) + 1) <= 1 = L.polish_inv_suc
            iv1: 0 < 1 / (real(n) + 1) = L.conjD1(iv)
            if all(implies(x in s, any(t in U and mball(m, Pair(x, 1 / (real(n) + 1))) <= t for t in polish_sets)) for x in pts_a):
                al0: all(implies(x in s, any(t in U and mball(m, Pair(x, 1 / (real(n) + 1))) <= t for t in polish_sets)) for x in pts_a) = auto
                both: 0 < 1 / (real(n) + 1) and all(implies(x in s, any(t in U and mball(m, Pair(x, 1 / (real(n) + 1))) <= t for t in polish_sets)) for x in pts_a) = L.conjI(iv1, al0)
                w: any(0 < e and all(implies(x in s, any(t in U and mball(m, Pair(x, e)) <= t for t in polish_sets)) for x in pts_a) for e in real) = by(both, witness=1 / (real(n) + 1))
                f: False = by(blast, w, none)
            nall: ~all(implies(x in s, any(t in U and mball(m, Pair(x, 1 / (real(n) + 1))) <= t for t in polish_sets)) for x in pts_a) = auto
            ex: any(x in s and all(implies(t in U, ~(mball(m, Pair(x, 1 / (real(n) + 1))) <= t)) for t in polish_sets) for x in pts_a) = by(blast, nall)
            w2, hw = choose(ex)
            sm: bad(n) in s and all(implies(t in U, ~(mball(m, Pair(bad(n), 1 / (real(n) + 1))) <= t)) for t in polish_sets) = L.someI(hw, P=Pred[a](lambda x: x in s and all(implies(t in U, ~(mball(m, Pair(x, 1 / (real(n) + 1))) <= t)) for t in polish_sets)), x=w2)
        good: all(bad(n) in s and all(implies(t in U, ~(mball(m, Pair(bad(n), 1 / (real(n) + 1))) <= t)) for t in polish_sets) for n in nat) = auto
        for n in nat:
            gn: bad(n) in s and all(implies(t in U, ~(mball(m, Pair(bad(n), 1 / (real(n) + 1))) <= t)) for t in polish_sets) = good(n)
            bs: bad(n) in s = L.conjD1(gn)
        bss: all(bad(n) in s for n in nat) = auto
        sq1: implies(all(bad(n) in s for n in nat), any(any(l in s and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: bad(r(n)), l, sequentially) for r in nat_maps) for l in pts_a)) = sq(bad)
        exl: any(any(l in s and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: bad(r(n)), l, sequentially) for r in nat_maps) for l in pts_a) = by(sq1, bss)
        l, hl = choose(exl)
        exr: any(l in s and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: bad(r(n)), l, sequentially) for r in nat_maps) = auto
        r, hr = choose(exr)
        ls: l in s = auto
        mono: all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) = auto
        lim: limitin(mtopology(m), lambda n: bad(r(n)), l, sequentially) = auto
        lu: l in Union(U) = by(L.subsetE, cov, ls)
        ext: any(l in t and t in U for t in polish_sets) = by(L.member_Union, lu)
        t, ht = choose(ext)
        lt: l in t = auto
        tu: t in U = auto
        i: implies(t in U, open_in(mtopology(m), t)) = o(t)
        ot: open_in(mtopology(m), t) = by(i, tu)
        od: t <= mspace(m) and all(implies(z in t, any(0 < c and mball(m, Pair(z, c)) <= t for c in real)) for z in pts_a) = by(L.open_in_mtopology, ot)
        od2: all(implies(z in t, any(0 < c and mball(m, Pair(z, c)) <= t for c in real)) for z in pts_a) = L.conjD2(od)
        il: implies(l in t, any(0 < c and mball(m, Pair(l, c)) <= t for c in real)) = od2(l)
        exc: any(0 < c and mball(m, Pair(l, c)) <= t for c in real) = by(il, lt)
        c, hc = choose(exc)
        c0: 0 < c = auto
        cb: mball(m, Pair(l, c)) <= t = auto
        lm: l in mspace(m) = by(L.subsetE, ssM, ls)
        ch: 0 < c / 2 = by(linarith, c0)
        li: l in mspace(m) and all(implies(0 < e, any(all(implies(N <= n, bad(r(n)) in mspace(m) and mdist(m, Pair(bad(r(n)), l)) < e) for n in nat) for N in nat)) for e in real) = by(L.polish_limitin_seq, lim)
        li2: all(implies(0 < e, any(all(implies(N <= n, bad(r(n)) in mspace(m) and mdist(m, Pair(bad(r(n)), l)) < e) for n in nat) for N in nat)) for e in real) = L.conjD2(li)
        ic: implies(0 < c / 2, any(all(implies(N <= n, bad(r(n)) in mspace(m) and mdist(m, Pair(bad(r(n)), l)) < c / 2) for n in nat) for N in nat)) = li2(c / 2)
        exN: any(all(implies(N <= n, bad(r(n)) in mspace(m) and mdist(m, Pair(bad(r(n)), l)) < c / 2) for n in nat) for N in nat) = by(ic, ch)
        N, hN = choose(exN)
        si: any(1 / (real(M) + 1) < c / 2 for M in nat) = L.polish_small_inv(ch)
        M, hM = choose(si)
        n = max(N, M)
        a1: N <= max(N, M) = L.polish_le_nat_max_left
        a2: M <= max(N, M) = L.polish_le_nat_max_right
        ge: max(N, M) <= r(max(N, M)) = L.seq_strict_mono_ge(mono)
        nn: implies(N <= max(N, M), bad(r(max(N, M))) in mspace(m) and mdist(m, Pair(bad(r(max(N, M))), l)) < c / 2) = hN(max(N, M))
        nb: bad(r(max(N, M))) in mspace(m) and mdist(m, Pair(bad(r(max(N, M))), l)) < c / 2 = by(nn, a1)
        bm: bad(r(max(N, M))) in mspace(m) = L.conjD1(nb)
        bd: mdist(m, Pair(bad(r(max(N, M))), l)) < c / 2 = L.conjD2(nb)
        mle: M <= r(max(N, M)) = linarith(a2, ge)
        inv: 1 / (real(r(max(N, M))) + 1) <= 1 / (real(M) + 1) = L.polish_inv_suc_mono(mle)
        for y in pts_a:
            if y in mball(m, Pair(bad(r(max(N, M))), 1 / (real(r(max(N, M))) + 1))):
                yb: y in mball(m, Pair(bad(r(max(N, M))), 1 / (real(r(max(N, M))) + 1))) = auto
                ib: (y in mball(m, Pair(bad(r(max(N, M))), 1 / (real(r(max(N, M))) + 1)))) == (bad(r(max(N, M))) in mspace(m) and y in mspace(m) and mdist(m, Pair(bad(r(max(N, M))), y)) < 1 / (real(r(max(N, M))) + 1)) = L.in_mball
                yd: bad(r(max(N, M))) in mspace(m) and y in mspace(m) and mdist(m, Pair(bad(r(max(N, M))), y)) < 1 / (real(r(max(N, M))) + 1) = by(auto, ib, yb)
                ym: y in mspace(m) = by(blast, yd)
                dy: mdist(m, Pair(bad(r(max(N, M))), y)) < 1 / (real(r(max(N, M))) + 1) = by(blast, yd)
                sy: mdist(m, Pair(l, bad(r(max(N, M))))) == mdist(m, Pair(bad(r(max(N, M))), l)) = L.mdist_sym(lm, bm)
                tr: mdist(m, Pair(l, y)) <= mdist(m, Pair(l, bad(r(max(N, M))))) + mdist(m, Pair(bad(r(max(N, M))), y)) = L.mdist_triangle(lm, bm, ym)
                ly: mdist(m, Pair(l, y)) < c = linarith(tr, sy, bd, dy, inv, hM)
                lb: (y in mball(m, Pair(l, c))) == (l in mspace(m) and y in mspace(m) and mdist(m, Pair(l, y)) < c) = L.in_mball
                yin: y in mball(m, Pair(l, c)) = by(auto, lb, lm, ym, ly)
                yt: y in t = by(L.subsetE, cb, yin)
        sb0: all(implies(y in mball(m, Pair(bad(r(max(N, M))), 1 / (real(r(max(N, M))) + 1))), y in t) for y in pts_a) = auto
        sb: mball(m, Pair(bad(r(max(N, M))), 1 / (real(r(max(N, M))) + 1))) <= t = by(L.subsetI, sb0)
        gn: bad(r(max(N, M))) in s and all(implies(t in U, ~(mball(m, Pair(bad(r(max(N, M))), 1 / (real(r(max(N, M))) + 1))) <= t)) for t in polish_sets) = good(r(max(N, M)))
        gn2: all(implies(t in U, ~(mball(m, Pair(bad(r(max(N, M))), 1 / (real(r(max(N, M))) + 1))) <= t)) for t in polish_sets) = L.conjD2(gn)
        no: implies(t in U, ~(mball(m, Pair(bad(r(max(N, M))), 1 / (real(r(max(N, M))) + 1))) <= t)) = gn2(t)
        no2: ~(mball(m, Pair(bad(r(max(N, M))), 1 / (real(r(max(N, M))) + 1))) <= t) = by(no, tu)
        f2: False = by(blast, no2, sb)
        found2: any(0 < e and all(implies(x in s, any(t in U and mball(m, Pair(x, e)) <= t for t in polish_sets)) for x in pts_a) for e in real) = by(blast, f2)


@theorem(theory="polish_spaces")
def seq_compact_in_imp_compact_in(m: "'a metric", s: Set[a]):
    """A sequentially compact subset of a metric space is compact."""
    given(h=seq_compact_in(mtopology(m), s))
    show(compact_in(mtopology(m), s))
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    d: s <= topspace(mtopology(m)) and all(implies(all(u(n) in s for n in nat), any(any(l in s and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps) for l in pts_a)) for u in pt_seqs) = by(L.seq_compact_in_def, h)
    ssT: s <= topspace(mtopology(m)) = L.conjD1(d)
    tb: totally_bounded_in(m, s) = L.seq_compact_in_imp_totally_bounded_in(h)
    tbd: all(implies(0 < e, any(finite(k) and k <= s and all(implies(x in s, any(c in k and x in mball(m, Pair(c, e)) for c in pts_a)) for x in pts_a) for k in polish_sets)) for e in real) = by(L.totally_bounded_in_def, tb)
    for W in set_families:
        if all(implies(t in W, open_in(mtopology(m), t)) for t in polish_sets):
            if s <= Union(W):
                o: all(implies(t in W, open_in(mtopology(m), t)) for t in polish_sets) = auto
                cov: s <= Union(W) = auto
                le: any(0 < e and all(implies(x in s, any(t in W and mball(m, Pair(x, e)) <= t for t in polish_sets)) for x in pts_a) for e in real) = L.lebesgue_number_lemma(h, o, cov)
                e, he = choose(le)
                e0: 0 < e = auto
                al: all(implies(x in s, any(t in W and mball(m, Pair(x, e)) <= t for t in polish_sets)) for x in pts_a) = auto
                ie: implies(0 < e, any(finite(k) and k <= s and all(implies(x in s, any(c in k and x in mball(m, Pair(c, e)) for c in pts_a)) for x in pts_a) for k in polish_sets)) = tbd(e)
                exk: any(finite(k) and k <= s and all(implies(x in s, any(c in k and x in mball(m, Pair(c, e)) for c in pts_a)) for x in pts_a) for k in polish_sets) = by(ie, e0)
                k, hk = choose(exk)
                fk: finite(k) = auto
                ks: k <= s = auto
                kc: all(implies(x in s, any(c in k and x in mball(m, Pair(c, e)) for c in pts_a)) for x in pts_a) = auto
                T = Fn["'a", "'a set"](lambda c: Some(Pred["'a set"](lambda t: t in W and mball(m, Pair(c, e)) <= t)))
                for c in pts_a:
                    if c in k:
                        ck: c in k = auto
                        cs: c in s = by(L.subsetE, ks, ck)
                        ic: implies(c in s, any(t in W and mball(m, Pair(c, e)) <= t for t in polish_sets)) = al(c)
                        ex: any(t in W and mball(m, Pair(c, e)) <= t for t in polish_sets) = by(ic, cs)
                        t, ht = choose(ex)
                        sm: T(c) in W and mball(m, Pair(c, e)) <= T(c) = L.someI(ht, P=Pred["'a set"](lambda t: t in W and mball(m, Pair(c, e)) <= t), x=t)
                Tg: all(implies(c in k, T(c) in W and mball(m, Pair(c, e)) <= T(c)) for c in pts_a) = auto
                V = image(T, k)
                fv: finite(V) = L.finite_image(fk)
                for t in polish_sets:
                    if t in V:
                        im: (t in image(T, k)) == any(t == T(c) and c in k for c in pts_a) = L.in_image
                        tv: t in V = auto
                        ex: any(t == T(c) and c in k for c in pts_a) = by(auto, im, tv)
                        c, hc = choose(ex)
                        ck: c in k = auto
                        g: implies(c in k, T(c) in W and mball(m, Pair(c, e)) <= T(c)) = Tg(c)
                        g2: T(c) in W and mball(m, Pair(c, e)) <= T(c) = by(g, ck)
                        tc: T(c) in W = L.conjD1(g2)
                        tw: t in W = by(auto, tc, hc)
                vw0: all(implies(t in V, t in W) for t in polish_sets) = auto
                vw: V <= W = by(L.subsetI, vw0)
                for x in pts_a:
                    if x in s:
                        xs: x in s = auto
                        ix: implies(x in s, any(c in k and x in mball(m, Pair(c, e)) for c in pts_a)) = kc(x)
                        ex: any(c in k and x in mball(m, Pair(c, e)) for c in pts_a) = by(ix, xs)
                        c, hc = choose(ex)
                        ck: c in k = auto
                        xb: x in mball(m, Pair(c, e)) = auto
                        g: implies(c in k, T(c) in W and mball(m, Pair(c, e)) <= T(c)) = Tg(c)
                        g2: T(c) in W and mball(m, Pair(c, e)) <= T(c) = by(g, ck)
                        sub: mball(m, Pair(c, e)) <= T(c) = L.conjD2(g2)
                        xt: x in T(c) = by(L.subsetE, sub, xb)
                        im: (T(c) in image(T, k)) == any(T(c) == T(z) and z in k for z in pts_a) = L.in_image
                        ck2: T(c) == T(c) and c in k = by(auto, ck)
                        ex2: any(T(c) == T(z) and z in k for z in pts_a) = by(ck2, witness=c)
                        tv: T(c) in V = by(auto, im, ex2)
                        both: x in T(c) and T(c) in V = L.conjI(xt, tv)
                        ux: any(x in t and t in V for t in polish_sets) = by(both, witness=T(c))
                        xu: x in Union(V) = by(L.member_Union, ux)
                cv0: all(implies(x in s, x in Union(V)) for x in pts_a) = auto
                cv: s <= Union(V) = by(L.subsetI, cv0)
                all3: finite(V) and V <= W and s <= Union(V) = by(auto, fv, vw, cv)
                res: any(finite(Z) and Z <= W and s <= Union(Z) for Z in set_families) = by(all3, witness=V)
    every: all(implies(all(implies(t in W, open_in(mtopology(m), t)) for t in polish_sets), implies(s <= Union(W), any(finite(Z) and Z <= W and s <= Union(Z) for Z in set_families))) for W in set_families) = auto
    res2: compact_in(mtopology(m), s) = L.compact_in_intro(ssT, every)


@theorem(theory="polish_spaces")
def polish_infinite_piece(m: "'a metric", u: Fn[nat, a], J: Set[nat], k: Set[a], e: real):
    """If infinitely many terms lie in finitely many balls then one ball holds infinitely many."""
    given(hk=finite(k), hJ=all(any(N <= n and n in J for n in nat) for N in nat), hc=all(implies(n in J, any(c in k and u(n) in mball(m, Pair(c, e)) for c in pts_a)) for n in nat))
    show(any(c in k and all(any(N <= n and n in J and u(n) in mball(m, Pair(c, e)) for n in nat) for N in nat) for c in pts_a))
    if any(c in k and all(any(N <= n and n in J and u(n) in mball(m, Pair(c, e)) for n in nat) for N in nat) for c in pts_a):
        found: any(c in k and all(any(N <= n and n in J and u(n) in mball(m, Pair(c, e)) for n in nat) for N in nat) for c in pts_a) = auto
    else:
        none: ~any(c in k and all(any(N <= n and n in J and u(n) in mball(m, Pair(c, e)) for n in nat) for N in nat) for c in pts_a) = auto
        for c in pts_a:
            if c in k:
                ck: c in k = auto
                if all(any(N <= n and n in J and u(n) in mball(m, Pair(c, e)) for n in nat) for N in nat):
                    al: all(any(N <= n and n in J and u(n) in mball(m, Pair(c, e)) for n in nat) for N in nat) = auto
                    both: c in k and all(any(N <= n and n in J and u(n) in mball(m, Pair(c, e)) for n in nat) for N in nat) = L.conjI(ck, al)
                    w: any(d in k and all(any(N <= n and n in J and u(n) in mball(m, Pair(d, e)) for n in nat) for N in nat) for d in pts_a) = by(both, witness=c)
                    f: False = by(blast, w, none)
                na: ~all(any(N <= n and n in J and u(n) in mball(m, Pair(c, e)) for n in nat) for N in nat) = auto
                ex: any(all(implies(N <= n and n in J, ~(u(n) in mball(m, Pair(c, e)))) for n in nat) for N in nat) = by(blast, na)
        bnd: all(implies(c in k, any(all(implies(N <= n and n in J, ~(u(n) in mball(m, Pair(c, e)))) for n in nat) for N in nat)) for c in pts_a) = auto
        T = Fn["'a", nat](lambda c: Some(Pred[nat](lambda N: all(implies(N <= n and n in J, ~(u(n) in mball(m, Pair(c, e)))) for n in nat))))
        mx: any(all(implies(c in k, T(c) <= M) for c in pts_a) for M in nat) = by(L.polish_finite_max, hk)
        M, hM = choose(mx)
        exn: any(M <= n and n in J for n in nat) = hJ(M)
        n, hn = choose(exn)
        mn: M <= n = auto
        nj: n in J = auto
        ic: implies(n in J, any(c in k and u(n) in mball(m, Pair(c, e)) for c in pts_a)) = hc(n)
        ex: any(c in k and u(n) in mball(m, Pair(c, e)) for c in pts_a) = by(ic, nj)
        c, hc2 = choose(ex)
        ck: c in k = auto
        un: u(n) in mball(m, Pair(c, e)) = auto
        b0: implies(c in k, any(all(implies(N <= i and i in J, ~(u(i) in mball(m, Pair(c, e)))) for i in nat) for N in nat)) = bnd(c)
        b1: any(all(implies(N <= i and i in J, ~(u(i) in mball(m, Pair(c, e)))) for i in nat) for N in nat) = by(b0, ck)
        N, hN = choose(b1)
        sm: all(implies(Some(Pred[nat](lambda N: all(implies(N <= i and i in J, ~(u(i) in mball(m, Pair(c, e)))) for i in nat))) <= i and i in J, ~(u(i) in mball(m, Pair(c, e)))) for i in nat) = L.someI(hN, P=Pred[nat](lambda N: all(implies(N <= i and i in J, ~(u(i) in mball(m, Pair(c, e)))) for i in nat)), x=N)
        tm: implies(c in k, T(c) <= M) = hM(c)
        tc: T(c) <= M = by(tm, ck)
        le: T(c) <= n = linarith(tc, mn)
        j: implies(T(c) <= n and n in J, ~(u(n) in mball(m, Pair(c, e)))) = sm(n)
        both2: T(c) <= n and n in J = L.conjI(le, nj)
        no: ~(u(n) in mball(m, Pair(c, e))) = by(j, both2)
        bad: False = by(blast, no, un)
        found2: any(c in k and all(any(N <= n and n in J and u(n) in mball(m, Pair(c, e)) for n in nat) for N in nat) for c in pts_a) = by(blast, bad)


@theorem(theory="polish_spaces")
def polish_shrink(m: "'a metric", s: Set[a], u: Fn[nat, a], J: Set[nat], n: nat):
    """In a totally bounded set an infinite set of indices has an infinite part whose terms lie in one small ball."""
    given(tb=totally_bounded_in(m, s), us=all(u(n) in s for n in nat), inf=all(any(N <= i and i in J for i in nat) for N in nat))
    show(any(J2 <= J and all(any(N <= i and i in J2 for i in nat) for N in nat) and any(all(implies(i in J2, u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a) for J2 in nat_sets))
    tbd: all(implies(0 < e, any(finite(k) and k <= s and all(implies(x in s, any(c in k and x in mball(m, Pair(c, e)) for c in pts_a)) for x in pts_a) for k in polish_sets)) for e in real) = by(L.totally_bounded_in_def, tb)
    iv: 0 < 1 / (real(n) + 1) and 1 / (real(n) + 1) <= 1 = L.polish_inv_suc
    iv1: 0 < 1 / (real(n) + 1) = L.conjD1(iv)
    ie: implies(0 < 1 / (real(n) + 1), any(finite(f) and f <= s and all(implies(x in s, any(c in f and x in mball(m, Pair(c, 1 / (real(n) + 1))) for c in pts_a)) for x in pts_a) for f in polish_sets)) = tbd(1 / (real(n) + 1))
    ex: any(finite(f) and f <= s and all(implies(x in s, any(c in f and x in mball(m, Pair(c, 1 / (real(n) + 1))) for c in pts_a)) for x in pts_a) for f in polish_sets) = by(ie, iv1)
    f, hf = choose(ex)
    fc: finite(f) = auto
    cov2: all(implies(x in s, any(c in f and x in mball(m, Pair(c, 1 / (real(n) + 1))) for c in pts_a)) for x in pts_a) = auto
    for i in nat:
        if i in J:
            ui: u(i) in s = us(i)
            c2: implies(u(i) in s, any(c in f and u(i) in mball(m, Pair(c, 1 / (real(n) + 1))) for c in pts_a)) = cov2(u(i))
            c3: any(c in f and u(i) in mball(m, Pair(c, 1 / (real(n) + 1))) for c in pts_a) = by(c2, ui)
    hc: all(implies(i in J, any(c in f and u(i) in mball(m, Pair(c, 1 / (real(n) + 1))) for c in pts_a)) for i in nat) = auto
    pc: any(c in f and all(any(N <= i and i in J and u(i) in mball(m, Pair(c, 1 / (real(n) + 1))) for i in nat) for N in nat) for c in pts_a) = L.polish_infinite_piece(fc, inf, hc)
    c, hw = choose(pc)
    big: all(any(N <= i and i in J and u(i) in mball(m, Pair(c, 1 / (real(n) + 1))) for i in nat) for N in nat) = auto
    J2 = {i for i in nat if i in J and u(i) in mball(m, Pair(c, 1 / (real(n) + 1)))}
    for i in nat:
        mc: (i in {i for i in nat if i in J and u(i) in mball(m, Pair(c, 1 / (real(n) + 1)))}) == (i in J and u(i) in mball(m, Pair(c, 1 / (real(n) + 1)))) = L.member_collect
    for i in nat:
        if i in J2:
            a1: i in J and u(i) in mball(m, Pair(c, 1 / (real(n) + 1))) = by(auto, mc)
            a2: i in J = L.conjD1(a1)
    for i in nat:
        if i in J2:
            a1: i in J and u(i) in mball(m, Pair(c, 1 / (real(n) + 1))) = by(auto, mc)
            a3: u(i) in mball(m, Pair(c, 1 / (real(n) + 1))) = L.conjD2(a1)
    sub0: all(implies(i in J2, i in J) for i in nat) = auto
    sub: J2 <= J = by(L.subsetI, sub0)
    balls: all(implies(i in J2, u(i) in mball(m, Pair(c, 1 / (real(n) + 1)))) for i in nat) = auto
    for N in nat:
        e1: any(N <= i and i in J and u(i) in mball(m, Pair(c, 1 / (real(n) + 1))) for i in nat) = big(N)
        i, hi = choose(e1)
        nle: N <= i = auto
        both: i in J and u(i) in mball(m, Pair(c, 1 / (real(n) + 1))) = auto
        in2: i in J2 = by(auto, mc, both)
        b2: N <= i and i in J2 = L.conjI(nle, in2)
        res: any(N <= i and i in J2 for i in nat) = by(b2, witness=i)
    infs: all(any(N <= i and i in J2 for i in nat) for N in nat) = auto
    cb: any(all(implies(i in J2, u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a) = by(balls, witness=c)
    all3: J2 <= J and all(any(N <= i and i in J2 for i in nat) for N in nat) and any(all(implies(i in J2, u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a) = by(auto, sub, infs, cb)
    return by(all3, witness=J2)

@theorem(theory="polish_spaces")
def totally_bounded_in_mcomplete_imp_seq_compact_in(m: "'a metric", s: Set[a]):
    """A totally bounded and complete set is sequentially compact."""
    given(ss=s <= mspace(m), tb=totally_bounded_in(m, s), cp=mcomplete(submetric(m, s)))
    show(seq_compact_in(mtopology(m), s))
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    ssT: s <= topspace(mtopology(m)) = by(ss, tp)
    tbd: all(implies(0 < e, any(finite(k) and k <= s and all(implies(x in s, any(c in k and x in mball(m, Pair(c, e)) for c in pts_a)) for x in pts_a) for k in polish_sets)) for e in real) = by(L.totally_bounded_in_def, tb)
    k = submetric(m, s)
    cm: all(implies(mcauchy(k, v), any(limitin(mtopology(k), v, l, sequentially) for l in pts_a)) for v in pt_seqs) = by(L.mcomplete_def, cp)
    for u in pt_seqs:
        if all(u(n) in s for n in nat):
            us: all(u(n) in s for n in nat) = auto
            step = Fn[nat, "nat set ⇒ nat set"](lambda n: Fn["nat set", "nat set"](lambda J: Some(Pred["nat set"](lambda J2: J2 <= J and all(any(N <= i and i in J2 for i in nat) for N in nat) and any(all(implies(i in J2, u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a)))))
            UNIV = {i for i in nat if i == i}
            J = Fn[nat, "nat set"](lambda n: polish_rec(step, UNIV, n))
            b0: polish_rec(step, UNIV, 0) == UNIV = L.polish_rec_def_1
            j0: J(0) == UNIV = by(b0)
            for n in nat:
                rs: polish_rec(step, UNIV, n + 1) == step(n, polish_rec(step, UNIV, n)) = L.polish_rec_add1
                js: J(Suc(n)) == Some(Pred["nat set"](lambda J2: J2 <= J(n) and all(any(N <= i and i in J2 for i in nat) for N in nat) and any(all(implies(i in J2, u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a))) = by(rs, L.add_1_right)
            for n in nat:
                if all(any(N <= i and i in J(n) for i in nat) for N in nat):
                    inf: all(any(N <= i and i in J(n) for i in nat) for N in nat) = auto
                    ex: any(J2 <= J(n) and all(any(N <= i and i in J2 for i in nat) for N in nat) and any(all(implies(i in J2, u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a) for J2 in nat_sets) = L.polish_shrink(tb, us, inf)
                    w, hw = choose(ex)
                    sm: Some(Pred["nat set"](lambda J2: J2 <= J(n) and all(any(N <= i and i in J2 for i in nat) for N in nat) and any(all(implies(i in J2, u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a))) <= J(n) and all(any(N <= i and i in Some(Pred["nat set"](lambda J2: J2 <= J(n) and all(any(N <= i and i in J2 for i in nat) for N in nat) and any(all(implies(i in J2, u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a))) for i in nat) for N in nat) and any(all(implies(i in Some(Pred["nat set"](lambda J2: J2 <= J(n) and all(any(N <= i and i in J2 for i in nat) for N in nat) and any(all(implies(i in J2, u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a))), u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a) = L.someI(hw, P=Pred["nat set"](lambda J2: J2 <= J(n) and all(any(N <= i and i in J2 for i in nat) for N in nat) and any(all(implies(i in J2, u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a)), x=w)
                    js1: J(Suc(n)) == Some(Pred["nat set"](lambda J2: J2 <= J(n) and all(any(N <= i and i in J2 for i in nat) for N in nat) and any(all(implies(i in J2, u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a))) = js(n)
                    res: J(Suc(n)) <= J(n) and all(any(N <= i and i in J(Suc(n)) for i in nat) for N in nat) and any(all(implies(i in J(Suc(n)), u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a) = by(sm, js1)
            stp0: all(implies(all(any(N <= i and i in J(n) for i in nat) for N in nat), J(Suc(n)) <= J(n) and all(any(N <= i and i in J(Suc(n)) for i in nat) for N in nat) and any(all(implies(i in J(Suc(n)), u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a)) for n in nat) = auto
            for n in nat:
                if all(any(N <= i and i in J(n) for i in nat) for N in nat):
                    inf: all(any(N <= i and i in J(n) for i in nat) for N in nat) = auto
                    i1: implies(all(any(N <= i and i in J(n) for i in nat) for N in nat), J(Suc(n)) <= J(n) and all(any(N <= i and i in J(Suc(n)) for i in nat) for N in nat) and any(all(implies(i in J(Suc(n)), u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a)) = stp0(n)
                    r1: J(Suc(n)) <= J(n) and all(any(N <= i and i in J(Suc(n)) for i in nat) for N in nat) and any(all(implies(i in J(Suc(n)), u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a) = by(i1, inf)
                    r2: all(any(N <= i and i in J(Suc(n)) for i in nat) for N in nat) = by(blast, r1)
            stp: all(implies(all(any(N <= i and i in J(n) for i in nat) for N in nat), all(any(N <= i and i in J(Suc(n)) for i in nat) for N in nat)) for n in nat) = auto
            for N in nat:
                mu: (N in {i for i in nat if i == i}) == (N == N) = L.member_collect
                nU: N in UNIV = by(auto, mu)
                nj: N in J(0) = by(nU, j0)
                le: N <= N = linarith
                b1: N <= N and N in J(0) = L.conjI(le, nj)
                ex: any(N <= i and i in J(0) for i in nat) = by(b1, witness=N)
            base: all(any(N <= i and i in J(0) for i in nat) for N in nat) = auto
            for n in nat:
                inf: all(any(N <= i and i in J(n) for i in nat) for N in nat) = L.nat_induct(base, stp, P=lambda j: all(any(N <= i and i in J(j) for i in nat) for N in nat), n=n)
            infs: all(all(any(N <= i and i in J(n) for i in nat) for N in nat) for n in nat) = auto
            for n in nat:
                inf: all(any(N <= i and i in J(n) for i in nat) for N in nat) = infs(n)
                i1: implies(all(any(N <= i and i in J(n) for i in nat) for N in nat), J(Suc(n)) <= J(n) and all(any(N <= i and i in J(Suc(n)) for i in nat) for N in nat) and any(all(implies(i in J(Suc(n)), u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a)) = stp0(n)
                r1: J(Suc(n)) <= J(n) and all(any(N <= i and i in J(Suc(n)) for i in nat) for N in nat) and any(all(implies(i in J(Suc(n)), u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a) = by(i1, inf)
                sub: J(Suc(n)) <= J(n) = by(blast, r1)
                cb: any(all(implies(i in J(Suc(n)), u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a) = by(blast, r1)
            subs: all(J(Suc(n)) <= J(n) for n in nat) = auto
            balls: all(any(all(implies(i in J(Suc(n)), u(i) in mball(m, Pair(z, 1 / (real(n) + 1)))) for i in nat) for z in pts_a) for n in nat) = auto
            start = Some(Pred[nat](lambda p: p in J(1)))
            pick = Fn[nat, "nat ⇒ nat"](lambda n: Fn[nat, nat](lambda q: Some(Pred[nat](lambda p: q < p and p in J(Suc(Suc(n)))))))
            r = Fn[nat, nat](lambda n: polish_rec(pick, start, n))
            r0: polish_rec(pick, start, 0) == start = L.polish_rec_def_1
            e1: r(0) == start = by(r0)
            inf1: all(any(N <= i and i in J(1) for i in nat) for N in nat) = infs(1)
            ex1: any(0 <= i and i in J(1) for i in nat) = inf1(0)
            w1, hw1 = choose(ex1)
            w1in: w1 in J(1) = auto
            sm1: start in J(1) = L.someI(w1in, P=Pred[nat](lambda p: p in J(1)), x=w1)
            one: Suc(0) == 1 = by(auto)
            r0in: r(0) in J(Suc(0)) = by(sm1, e1, one)
            for n in nat:
                rs: polish_rec(pick, start, n + 1) == pick(n, polish_rec(pick, start, n)) = L.polish_rec_add1
                rs2: r(Suc(n)) == Some(Pred[nat](lambda p: r(n) < p and p in J(Suc(Suc(n))))) = by(rs, L.add_1_right)
                inf2: all(any(N <= i and i in J(Suc(Suc(n))) for i in nat) for N in nat) = infs(Suc(Suc(n)))
                ex2: any(Suc(r(n)) <= i and i in J(Suc(Suc(n))) for i in nat) = inf2(Suc(r(n)))
                w, hw = choose(ex2)
                w1: Suc(r(n)) <= w = auto
                w2: r(n) < w = linarith(w1)
                w3: w in J(Suc(Suc(n))) = auto
                both: r(n) < w and w in J(Suc(Suc(n))) = L.conjI(w2, w3)
                sm: r(n) < Some(Pred[nat](lambda p: r(n) < p and p in J(Suc(Suc(n))))) and Some(Pred[nat](lambda p: r(n) < p and p in J(Suc(Suc(n))))) in J(Suc(Suc(n))) = L.someI(both, P=Pred[nat](lambda p: r(n) < p and p in J(Suc(Suc(n)))), x=w)
                st: r(n) < r(Suc(n)) and r(Suc(n)) in J(Suc(Suc(n))) = by(sm, rs2)
            sts: all(r(n) < r(Suc(n)) and r(Suc(n)) in J(Suc(Suc(n))) for n in nat) = auto
            for n in nat:
                sn: r(n) < r(Suc(n)) and r(Suc(n)) in J(Suc(Suc(n))) = sts(n)
                inc: r(n) < r(Suc(n)) = L.conjD1(sn)
            incs: all(r(n) < r(Suc(n)) for n in nat) = auto
            for n in nat:
                if r(n) in J(Suc(n)):
                    sq0: r(n) < r(Suc(n)) and r(Suc(n)) in J(Suc(Suc(n))) = sts(n)
                    sq1: r(Suc(n)) in J(Suc(Suc(n))) = L.conjD2(sq0)
            stq: all(implies(r(n) in J(Suc(n)), r(Suc(n)) in J(Suc(Suc(n)))) for n in nat) = auto
            for n in nat:
                rin: r(n) in J(Suc(n)) = L.nat_induct(r0in, stq, P=lambda j: r(j) in J(Suc(j)), n=n)
            rins: all(r(n) in J(Suc(n)) for n in nat) = auto
            for i in nat:
                for j in nat:
                    if i < j:
                        ij: i < j = auto
                        mono: r(i) < r(j) = L.polish_strict_mono(incs, ij, r=r, i=i, j=j)
            monos: all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) = auto
            for n in nat:
                a0: u(r(n)) in s = us(r(n))
            urs: all(u(r(n)) in s for n in nat) = auto
            for n in nat:
                a1: u(r(n)) in s = urs(n)
                a2: u(r(n)) in mspace(m) = by(L.subsetE, ss, a1)
            urm: all(u(r(n)) in mspace(m) for n in nat) = auto
            for e in real:
                if 0 < e:
                    e0: 0 < e = auto
                    h3: 0 < e / 3 = linarith
                    si: any(1 / (real(N) + 1) < e / 3 for N in nat) = L.polish_small_inv(h3)
                    N, hN = choose(si)
                    bex: any(all(implies(i in J(Suc(N)), u(i) in mball(m, Pair(z, 1 / (real(N) + 1)))) for i in nat) for z in pts_a) = balls(N)
                    c, hc = choose(bex)
                    for i in nat:
                        for j in nat:
                            if Suc(N) <= i and Suc(N) <= j:
                                li: Suc(N) <= i = auto
                                lj: Suc(N) <= j = auto
                                ri: r(i) in J(Suc(i)) = rins(i)
                                rj: r(j) in J(Suc(j)) = rins(j)
                                li2: Suc(N) <= Suc(i) = linarith(li)
                                lj2: Suc(N) <= Suc(j) = linarith(lj)
                                di: J(Suc(i)) <= J(Suc(N)) = L.polish_decreasing(subs, li2, A=J, i=Suc(N), j=Suc(i))
                                dj: J(Suc(j)) <= J(Suc(N)) = L.polish_decreasing(subs, lj2, A=J, i=Suc(N), j=Suc(j))
                                ai: r(i) in J(Suc(N)) = by(L.subsetE, di, ri)
                                aj: r(j) in J(Suc(N)) = by(L.subsetE, dj, rj)
                                bN: all(implies(q in J(Suc(N)), u(q) in mball(m, Pair(c, 1 / (real(N) + 1)))) for q in nat) = by(hc)
                                bi: implies(r(i) in J(Suc(N)), u(r(i)) in mball(m, Pair(c, 1 / (real(N) + 1)))) = bN(r(i))
                                bj: implies(r(j) in J(Suc(N)), u(r(j)) in mball(m, Pair(c, 1 / (real(N) + 1)))) = bN(r(j))
                                ci: u(r(i)) in mball(m, Pair(c, 1 / (real(N) + 1))) = by(bi, ai)
                                cj: u(r(j)) in mball(m, Pair(c, 1 / (real(N) + 1))) = by(bj, aj)
                                ib1: (u(r(i)) in mball(m, Pair(c, 1 / (real(N) + 1)))) == (c in mspace(m) and u(r(i)) in mspace(m) and mdist(m, Pair(c, u(r(i)))) < 1 / (real(N) + 1)) = L.in_mball
                                ib2: (u(r(j)) in mball(m, Pair(c, 1 / (real(N) + 1)))) == (c in mspace(m) and u(r(j)) in mspace(m) and mdist(m, Pair(c, u(r(j)))) < 1 / (real(N) + 1)) = L.in_mball
                                f1: c in mspace(m) and u(r(i)) in mspace(m) and mdist(m, Pair(c, u(r(i)))) < 1 / (real(N) + 1) = by(auto, ib1, ci)
                                f2: c in mspace(m) and u(r(j)) in mspace(m) and mdist(m, Pair(c, u(r(j)))) < 1 / (real(N) + 1) = by(auto, ib2, cj)
                                cm1: c in mspace(m) = by(blast, f1)
                                um1: u(r(i)) in mspace(m) = by(blast, f1)
                                um2: u(r(j)) in mspace(m) = by(blast, f2)
                                d1: mdist(m, Pair(c, u(r(i)))) < 1 / (real(N) + 1) = by(blast, f1)
                                d2: mdist(m, Pair(c, u(r(j)))) < 1 / (real(N) + 1) = by(blast, f2)
                                sy: mdist(m, Pair(u(r(i)), c)) == mdist(m, Pair(c, u(r(i)))) = L.mdist_sym(um1, cm1)
                                tr: mdist(m, Pair(u(r(i)), u(r(j)))) <= mdist(m, Pair(u(r(i)), c)) + mdist(m, Pair(c, u(r(j)))) = L.mdist_triangle(um1, cm1, um2)
                                fin: mdist(m, Pair(u(r(i)), u(r(j)))) < e = linarith(tr, sy, d1, d2, hN, e0)
                    w: any(all(all(implies(M <= i, implies(M <= j, mdist(m, Pair(u(r(i)), u(r(j)))) < e)) for j in nat) for i in nat) for M in nat) = by(auto, witness=Suc(N))
            cau0: all(implies(0 < e, any(all(all(implies(M <= i, implies(M <= j, mdist(m, Pair(u(r(i)), u(r(j)))) < e)) for j in nat) for i in nat) for M in nat)) for e in real) = auto
            cau: mcauchy(m, lambda n: u(r(n))) = by(L.mcauchy_def, urm, cau0)
            cauk: mcauchy(k, lambda n: u(r(n))) = by(L.mcauchy_submetric, urs, cau)
            ia: implies(mcauchy(k, lambda n: u(r(n))), any(limitin(mtopology(k), lambda n: u(r(n)), l, sequentially) for l in pts_a)) = cm(lambda n: u(r(n)))
            lex: any(limitin(mtopology(k), lambda n: u(r(n)), l, sequentially) for l in pts_a) = by(ia, cauk)
            l, hl = choose(lex)
            lk: l in mspace(k) and all(implies(0 < e, any(all(implies(M <= n, u(r(n)) in mspace(k) and mdist(k, Pair(u(r(n)), l)) < e) for n in nat) for M in nat)) for e in real) = by(L.polish_limitin_seq, hl)
            lk1: l in mspace(k) = L.conjD1(lk)
            sp: mspace(k) == s & mspace(m) = L.mspace_submetric
            mi: (l in s & mspace(m)) == (l in s and l in mspace(m)) = L.member_inter_iff
            lin: l in s and l in mspace(m) = by(auto, lk1, sp, mi)
            ls: l in s = L.conjD1(lin)
            eq: limitin(mtopology(k), lambda n: u(r(n)), l, sequentially) == limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) = L.polish_limitin_submetric(urs, ls)
            lim: limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) = by(auto, eq, hl)
            t3: l in s and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) = by(auto, ls, monos, lim)
            inr: any(l in s and all(implies(i < j, q(i) < q(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(q(n)), l, sequentially) for q in nat_maps) = by(t3, witness=r)
            res2: any(any(z in s and all(implies(i < j, q(i) < q(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(q(n)), z, sequentially) for q in nat_maps) for z in pts_a) = by(inr, witness=l)
    al: all(implies(all(u(n) in s for n in nat), any(any(z in s and all(implies(i < j, q(i) < q(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(q(n)), z, sequentially) for q in nat_maps) for z in pts_a)) for u in pt_seqs) = auto
    res3: seq_compact_in(mtopology(m), s) = by(L.seq_compact_in_def, ssT, al)


@theorem(theory="polish_spaces")
def compact_in_eq_seq_compact_in(m: "'a metric", s: Set[a]):
    """In a metric space compactness and sequential compactness agree."""
    show(compact_in(mtopology(m), s) == seq_compact_in(mtopology(m), s))
    if compact_in(mtopology(m), s):
        c1: compact_in(mtopology(m), s) = auto
        r1: seq_compact_in(mtopology(m), s) = L.compact_in_imp_seq_compact_in(c1)
    if seq_compact_in(mtopology(m), s):
        c2: seq_compact_in(mtopology(m), s) = auto
        r2: compact_in(mtopology(m), s) = L.seq_compact_in_imp_compact_in(c2)
    return auto


@theorem(theory="polish_spaces")
def compact_in_eq_totally_bounded_mcomplete(m: "'a metric", s: Set[a]):
    """A subset of a metric space is compact exactly when it is totally bounded and complete."""
    given(ss=s <= mspace(m))
    show(compact_in(mtopology(m), s) == (totally_bounded_in(m, s) and mcomplete(submetric(m, s))))
    if compact_in(mtopology(m), s):
        c1: compact_in(mtopology(m), s) = auto
        sq: seq_compact_in(mtopology(m), s) = L.compact_in_imp_seq_compact_in(c1)
        t1: totally_bounded_in(m, s) = L.seq_compact_in_imp_totally_bounded_in(sq)
        t2: mcomplete(submetric(m, s)) = L.seq_compact_in_imp_mcomplete(sq)
        r1: totally_bounded_in(m, s) and mcomplete(submetric(m, s)) = L.conjI(t1, t2)
    if totally_bounded_in(m, s) and mcomplete(submetric(m, s)):
        both: totally_bounded_in(m, s) and mcomplete(submetric(m, s)) = auto
        t1: totally_bounded_in(m, s) = L.conjD1(both)
        t2: mcomplete(submetric(m, s)) = L.conjD2(both)
        sq: seq_compact_in(mtopology(m), s) = L.totally_bounded_in_mcomplete_imp_seq_compact_in(ss, t1, t2)
        r2: compact_in(mtopology(m), s) = L.seq_compact_in_imp_compact_in(sq)
    return auto


@theorem(theory="polish_spaces")
def compact_uniformly_continuous(m: "'a metric", m2: "'b metric", f: Fn[a, b]):
    """A continuous map on a compact metric space is uniformly continuous."""
    given(h=compact_space(mtopology(m)), cf=continuous_map(mtopology(m), mtopology(m2), f))
    show(all(implies(0 < e, any(0 < d and all(implies(x in mspace(m) and y in mspace(m) and mdist(m, Pair(x, y)) < d, mdist(m2, Pair(f(x), f(y))) < e) for x in pts_a for y in pts_a) for d in real)) for e in real))
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    tp2: topspace(mtopology(m2)) == mspace(m2) = L.topspace_mtopology
    cs: compact_in(mtopology(m), topspace(mtopology(m))) = by(L.compact_space_def, h)
    cs2: compact_in(mtopology(m), mspace(m)) = by(cs, tp)
    sq: seq_compact_in(mtopology(m), mspace(m)) = L.compact_in_imp_seq_compact_in(cs2)
    cm: all(implies(x in topspace(mtopology(m)), f(x) in topspace(mtopology(m2))) for x in pts_a) and all(implies(open_in(mtopology(m2), w), open_in(mtopology(m), {x for x in pts_a if x in topspace(mtopology(m)) and f(x) in w})) for w in polish_sets_b) = by(L.continuous_map_def, cf)
    into: all(implies(x in topspace(mtopology(m)), f(x) in topspace(mtopology(m2))) for x in pts_a) = L.conjD1(cm)
    pre: all(implies(open_in(mtopology(m2), w), open_in(mtopology(m), {x for x in pts_a if x in topspace(mtopology(m)) and f(x) in w})) for w in polish_sets_b) = L.conjD2(cm)
    for e in real:
        if 0 < e:
            e0: 0 < e = auto
            h2: 0 < e / 2 = linarith
            U = {t for t in polish_sets if open_in(mtopology(m), t) and all(implies(p in t and q in t, mdist(m2, Pair(f(p), f(q))) < e) for p in pts_a for q in pts_a)}
            for t in polish_sets:
                mu: (t in U) == (open_in(mtopology(m), t) and all(implies(p in t and q in t, mdist(m2, Pair(f(p), f(q))) < e) for p in pts_a for q in pts_a)) = L.member_collect
            for t in polish_sets:
                if t in U:
                    a1: open_in(mtopology(m), t) and all(implies(p in t and q in t, mdist(m2, Pair(f(p), f(q))) < e) for p in pts_a for q in pts_a) = by(auto, mu)
                    o1: open_in(mtopology(m), t) = L.conjD1(a1)
            op: all(implies(t in U, open_in(mtopology(m), t)) for t in polish_sets) = auto
            for x in pts_a:
                if x in mspace(m):
                    xm: x in mspace(m) = auto
                    xt: x in topspace(mtopology(m)) = by(xm, tp)
                    ix: implies(x in topspace(mtopology(m)), f(x) in topspace(mtopology(m2))) = into(x)
                    fx: f(x) in mspace(m2) = by(auto, ix, xt, tp2)
                    ob: open_in(mtopology(m2), mball(m2, Pair(f(x), e / 2))) = L.open_in_mball
                    W = {z for z in pts_a if z in topspace(mtopology(m)) and f(z) in mball(m2, Pair(f(x), e / 2))}
                    ip: implies(open_in(mtopology(m2), mball(m2, Pair(f(x), e / 2))), open_in(mtopology(m), {z for z in pts_a if z in topspace(mtopology(m)) and f(z) in mball(m2, Pair(f(x), e / 2))})) = pre(mball(m2, Pair(f(x), e / 2)))
                    ow: open_in(mtopology(m), W) = by(ip, ob)
                    for z in pts_a:
                        mw: (z in W) == (z in topspace(mtopology(m)) and f(z) in mball(m2, Pair(f(x), e / 2))) = L.member_collect
                    cx: f(x) in mball(m2, Pair(f(x), e / 2)) = L.polish_centre_in_mball(fx, h2)
                    xw: x in W = by(auto, mw, xt, cx)
                    for p in pts_a:
                        for q in pts_a:
                            if p in W and q in W:
                                pw: p in W = auto
                                qw: q in W = auto
                                p1: p in topspace(mtopology(m)) and f(p) in mball(m2, Pair(f(x), e / 2)) = by(auto, mw, pw)
                                q1: q in topspace(mtopology(m)) and f(q) in mball(m2, Pair(f(x), e / 2)) = by(auto, mw, qw)
                                p2: f(p) in mball(m2, Pair(f(x), e / 2)) = L.conjD2(p1)
                                q2: f(q) in mball(m2, Pair(f(x), e / 2)) = L.conjD2(q1)
                                ip1: (f(p) in mball(m2, Pair(f(x), e / 2))) == (f(x) in mspace(m2) and f(p) in mspace(m2) and mdist(m2, Pair(f(x), f(p))) < e / 2) = L.in_mball
                                iq1: (f(q) in mball(m2, Pair(f(x), e / 2))) == (f(x) in mspace(m2) and f(q) in mspace(m2) and mdist(m2, Pair(f(x), f(q))) < e / 2) = L.in_mball
                                p3: f(x) in mspace(m2) and f(p) in mspace(m2) and mdist(m2, Pair(f(x), f(p))) < e / 2 = by(auto, ip1, p2)
                                q3: f(x) in mspace(m2) and f(q) in mspace(m2) and mdist(m2, Pair(f(x), f(q))) < e / 2 = by(auto, iq1, q2)
                                pm: f(p) in mspace(m2) = by(blast, p3)
                                qm: f(q) in mspace(m2) = by(blast, q3)
                                dp: mdist(m2, Pair(f(x), f(p))) < e / 2 = by(blast, p3)
                                dq: mdist(m2, Pair(f(x), f(q))) < e / 2 = by(blast, q3)
                                sy: mdist(m2, Pair(f(p), f(x))) == mdist(m2, Pair(f(x), f(p))) = L.mdist_sym(pm, fx)
                                tr: mdist(m2, Pair(f(p), f(q))) <= mdist(m2, Pair(f(p), f(x))) + mdist(m2, Pair(f(x), f(q))) = L.mdist_triangle(pm, fx, qm)
                                fin: mdist(m2, Pair(f(p), f(q))) < e = linarith(tr, sy, dp, dq)
                    wp: all(implies(p in W and q in W, mdist(m2, Pair(f(p), f(q))) < e) for p in pts_a for q in pts_a) = auto
                    mwu: (W in U) == (open_in(mtopology(m), W) and all(implies(p in W and q in W, mdist(m2, Pair(f(p), f(q))) < e) for p in pts_a for q in pts_a)) = L.member_collect
                    wu: W in U = by(auto, mwu, ow, wp)
                    both: x in W and W in U = L.conjI(xw, wu)
                    in1: any(x in t and t in U for t in polish_sets) = by(both, witness=W)
                    res: x in Union(U) = by(L.member_Union, in1)
            cv0: all(implies(x in mspace(m), x in Union(U)) for x in pts_a) = auto
            cov: mspace(m) <= Union(U) = by(L.subsetI, cv0)
            le: any(0 < d and all(implies(x in mspace(m), any(t in U and mball(m, Pair(x, d)) <= t for t in polish_sets)) for x in pts_a) for d in real) = L.lebesgue_number_lemma(sq, op, cov)
            d, hd = choose(le)
            d0: 0 < d = auto
            al: all(implies(x in mspace(m), any(t in U and mball(m, Pair(x, d)) <= t for t in polish_sets)) for x in pts_a) = auto
            for x in pts_a:
                for y in pts_a:
                    if x in mspace(m) and y in mspace(m) and mdist(m, Pair(x, y)) < d:
                        xm: x in mspace(m) = auto
                        ym: y in mspace(m) = auto
                        xy: mdist(m, Pair(x, y)) < d = auto
                        ic: implies(x in mspace(m), any(t in U and mball(m, Pair(x, d)) <= t for t in polish_sets)) = al(x)
                        ex: any(t in U and mball(m, Pair(x, d)) <= t for t in polish_sets) = by(ic, xm)
                        t, ht = choose(ex)
                        tu: t in U = auto
                        tb: mball(m, Pair(x, d)) <= t = auto
                        cx: x in mball(m, Pair(x, d)) = L.polish_centre_in_mball(xm, d0)
                        ib: (y in mball(m, Pair(x, d))) == (x in mspace(m) and y in mspace(m) and mdist(m, Pair(x, y)) < d) = L.in_mball
                        yb: y in mball(m, Pair(x, d)) = by(auto, ib, xm, ym, xy)
                        xt: x in t = by(L.subsetE, tb, cx)
                        yt: y in t = by(L.subsetE, tb, yb)
                        a1: open_in(mtopology(m), t) and all(implies(p in t and q in t, mdist(m2, Pair(f(p), f(q))) < e) for p in pts_a for q in pts_a) = by(auto, mu, tu)
                        a2: all(implies(p in t and q in t, mdist(m2, Pair(f(p), f(q))) < e) for p in pts_a for q in pts_a) = L.conjD2(a1)
                        a3: implies(x in t and y in t, mdist(m2, Pair(f(x), f(y))) < e) = a2(x, y)
                        a4: x in t and y in t = L.conjI(xt, yt)
                        res2: mdist(m2, Pair(f(x), f(y))) < e = by(a3, a4)
            al2: all(implies(x in mspace(m) and y in mspace(m) and mdist(m, Pair(x, y)) < d, mdist(m2, Pair(f(x), f(y))) < e) for x in pts_a for y in pts_a) = auto
            both2: 0 < d and all(implies(x in mspace(m) and y in mspace(m) and mdist(m, Pair(x, y)) < d, mdist(m2, Pair(f(x), f(y))) < e) for x in pts_a for y in pts_a) = L.conjI(d0, al2)
            res3: any(0 < c and all(implies(x in mspace(m) and y in mspace(m) and mdist(m, Pair(x, y)) < c, mdist(m2, Pair(f(x), f(y))) < e) for x in pts_a for y in pts_a) for c in real) = by(both2, witness=d)
    return auto


@theorem(theory="polish_spaces")
def polish_reach_diagonal(u: Fn[nat, "(nat, nat) prod"]):
    """The diagonal walk through the pairs of numbers visits every pair."""
    given(u0=u(0) == Pair(0, 0), us=all(u(n + 1) == (Pair(pair_snd(u(n)) + 1, 0) if pair_fst(u(n)) == 0 else Pair(pair_fst(u(n)) - 1, pair_snd(u(n)) + 1)) for n in nat))
    show(all(all(implies(j <= d, any(u(n) == Pair(d - j, j) for n in nat)) for j in nat) for d in nat))
    # walk along one diagonal from its start
    for d in nat:
        if any(u(n) == Pair(d, 0) for n in nat):
            st: any(u(n) == Pair(d, 0) for n in nat) = auto
            z0: d - 0 == d = by(arith)
            n0, hn0 = choose(st)
            q0: u(n0) == Pair(d - 0, 0) = by(hn0, z0)
            ex0: any(u(n) == Pair(d - 0, 0) for n in nat) = by(q0, witness=n0)
            base: implies(0 <= d, any(u(n) == Pair(d - 0, 0) for n in nat)) = by(blast, ex0)
            for j in nat:
                if implies(j <= d, any(u(n) == Pair(d - j, j) for n in nat)):
                    ih: implies(j <= d, any(u(n) == Pair(d - j, j) for n in nat)) = auto
                    if Suc(j) <= d:
                        le: j <= d = linarith
                        ex: any(u(n) == Pair(d - j, j) for n in nat) = by(ih, le)
                        n, hn = choose(ex)
                        f1: pair_fst(Pair(d - j, j)) == d - j = L.pair_fst_def_1
                        f2: pair_snd(Pair(d - j, j)) == j = L.pair_snd_def_1
                        a0: pair_fst(u(n)) == d - j = by(hn, f1)
                        b0: pair_snd(u(n)) == j = by(hn, f2)
                        sle: Suc(j) <= d = auto
                        pos: 0 < d - j = linarith(sle)
                        nz: ~(pair_fst(u(n)) == 0) = linarith(a0, pos)
                        nx: u(n + 1) == (Pair(pair_snd(u(n)) + 1, 0) if pair_fst(u(n)) == 0 else Pair(pair_fst(u(n)) - 1, pair_snd(u(n)) + 1)) = us(n)
                        v: (Pair(pair_snd(u(n)) + 1, 0) if pair_fst(u(n)) == 0 else Pair(pair_fst(u(n)) - 1, pair_snd(u(n)) + 1)) == Pair(pair_fst(u(n)) - 1, pair_snd(u(n)) + 1) = L.if_not_P(nz)
                        sub: d - j - 1 == d - Suc(j) = by(arith)
                        sj: j + 1 == Suc(j) = L.add_1_right
                        eq: u(n + 1) == Pair(d - Suc(j), Suc(j)) = by(auto, nx, v, a0, b0, sub, sj)
                        res: any(u(k) == Pair(d - Suc(j), Suc(j)) for k in nat) = by(eq, witness=n + 1)
            stp: all(implies(implies(j <= d, any(u(n) == Pair(d - j, j) for n in nat)), implies(Suc(j) <= d, any(u(n) == Pair(d - Suc(j), Suc(j)) for n in nat))) for j in nat) = auto
            for j in nat:
                if j <= d:
                    le: j <= d = auto
                    all_j: any(u(n) == Pair(d - j, j) for n in nat) = L.nat_induct(base, stp, le, P=lambda k: implies(k <= d, any(u(n) == Pair(d - k, k) for n in nat)), n=j)
    walk: all(implies(any(u(n) == Pair(d, 0) for n in nat), all(implies(j <= d, any(u(n) == Pair(d - j, j) for n in nat)) for j in nat)) for d in nat) = auto
    start0: any(u(n) == Pair(0, 0) for n in nat) = by(u0, witness=0)
    for d in nat:
        if any(u(n) == Pair(d, 0) for n in nat):
            st: any(u(n) == Pair(d, 0) for n in nat) = auto
            w: implies(any(u(n) == Pair(d, 0) for n in nat), all(implies(j <= d, any(u(n) == Pair(d - j, j) for n in nat)) for j in nat)) = walk(d)
            al: all(implies(j <= d, any(u(n) == Pair(d - j, j) for n in nat)) for j in nat) = by(w, st)
            last: implies(d <= d, any(u(n) == Pair(d - d, d) for n in nat)) = al(d)
            le: d <= d = linarith
            ex: any(u(n) == Pair(d - d, d) for n in nat) = by(last, le)
            n, hn = choose(ex)
            z: d - d == 0 = by(arith)
            f1: pair_fst(Pair(d - d, d)) == d - d = L.pair_fst_def_1
            f2: pair_snd(Pair(d - d, d)) == d = L.pair_snd_def_1
            a0: pair_fst(u(n)) == 0 = by(hn, z, f1)
            b0: pair_snd(u(n)) == d = by(hn, f2)
            nx: u(n + 1) == (Pair(pair_snd(u(n)) + 1, 0) if pair_fst(u(n)) == 0 else Pair(pair_fst(u(n)) - 1, pair_snd(u(n)) + 1)) = us(n)
            v: (Pair(pair_snd(u(n)) + 1, 0) if pair_fst(u(n)) == 0 else Pair(pair_fst(u(n)) - 1, pair_snd(u(n)) + 1)) == Pair(pair_snd(u(n)) + 1, 0) = L.if_P(a0)
            sd: d + 1 == Suc(d) = L.add_1_right
            eq: u(n + 1) == Pair(Suc(d), 0) = by(auto, nx, v, b0, sd)
            nxt: any(u(k) == Pair(Suc(d), 0) for k in nat) = by(eq, witness=n + 1)
    dst: all(implies(any(u(n) == Pair(d, 0) for n in nat), any(u(n) == Pair(Suc(d), 0) for n in nat)) for d in nat) = auto
    for d in nat:
        have: any(u(n) == Pair(d, 0) for n in nat) = L.nat_induct(start0, dst, P=lambda k: any(u(n) == Pair(k, 0) for n in nat), n=d)
        w: implies(any(u(n) == Pair(d, 0) for n in nat), all(implies(j <= d, any(u(n) == Pair(d - j, j) for n in nat)) for j in nat)) = walk(d)
        res: all(implies(j <= d, any(u(n) == Pair(d - j, j) for n in nat)) for j in nat) = by(w, have)
    return auto


# Separable metric spaces.

@theorem(theory="polish_spaces")
def polish_pairs_countable():
    """The pairs of natural numbers are countable."""
    show(countable(Set["(nat, nat) prod"].univ))
    step = Fn[nat, "(nat, nat) prod ⇒ (nat, nat) prod"](lambda n: Fn["(nat, nat) prod", "(nat, nat) prod"](lambda p: Pair(pair_snd(p) + 1, 0) if pair_fst(p) == 0 else Pair(pair_fst(p) - 1, pair_snd(p) + 1)))
    u = Fn[nat, "(nat, nat) prod"](lambda n: polish_rec(step, Pair(0, 0), n))
    b0: polish_rec(step, Pair(0, 0), 0) == Pair(0, 0) = L.polish_rec_def_1
    u0: u(0) == Pair(0, 0) = by(b0)
    for n in nat:
        rs: polish_rec(step, Pair(0, 0), n + 1) == step(n, polish_rec(step, Pair(0, 0), n)) = L.polish_rec_add1
        us: u(n + 1) == (Pair(pair_snd(u(n)) + 1, 0) if pair_fst(u(n)) == 0 else Pair(pair_fst(u(n)) - 1, pair_snd(u(n)) + 1)) = by(rs)
    reach: all(all(implies(j <= d, any(u(n) == Pair(d - j, j) for n in nat)) for j in nat) for d in nat) = L.polish_reach_diagonal(u0, us)
    for p in nat_pairs:
        a = pair_fst(p)
        b = pair_snd(p)
        r1: all(implies(j <= pair_fst(p) + pair_snd(p), any(u(n) == Pair(pair_fst(p) + pair_snd(p) - j, j) for n in nat)) for j in nat) = reach(pair_fst(p) + pair_snd(p))
        le: pair_snd(p) <= pair_fst(p) + pair_snd(p) = linarith
        r2: implies(pair_snd(p) <= pair_fst(p) + pair_snd(p), any(u(n) == Pair(pair_fst(p) + pair_snd(p) - pair_snd(p), pair_snd(p)) for n in nat)) = r1(pair_snd(p))
        r3: any(u(n) == Pair(pair_fst(p) + pair_snd(p) - pair_snd(p), pair_snd(p)) for n in nat) = by(r2, le)
        n, hn = choose(r3)
        sub: pair_fst(p) + pair_snd(p) - pair_snd(p) == pair_fst(p) = by(arith)
        f1: pair_fst(Pair(pair_fst(p), pair_snd(p))) == pair_fst(p) = L.pair_fst_def_1
        f2: pair_snd(Pair(pair_fst(p), pair_snd(p))) == pair_snd(p) = L.pair_snd_def_1
        sp: Pair(pair_fst(p), pair_snd(p)) == p = by(L.polish_pair_split, f1, f2)
        eq: u(n) == p = by(auto, hn, sub, sp)
        res: any(u(k) == p for k in nat) = by(eq, witness=n)
    al: all(implies(p in Set["(nat, nat) prod"].univ, any(u(k) == p for k in nat)) for p in nat_pairs) = auto
    ex: any(all(implies(p in Set["(nat, nat) prod"].univ, any(f(k) == p for k in nat)) for p in nat_pairs) for f in pair_seqs) = by(al, witness=u)
    return by(L.countable_def, ex)


@theorem(theory="polish_spaces")
def polish_picked(B2: Set[Set[a]]):
    """The chosen points of the non-empty members of a family lie in them."""
    given(m2=all((v in B2) == (v in B2 and any(x in v for x in pts_a)) for v in polish_sets))
    show(all(implies(v in B2, Some(Pred[a](lambda x: x in v)) in v and Some(Pred[a](lambda x: x in v)) in image(lambda w: Some(Pred[a](lambda x: x in w)), B2)) for v in polish_sets))
    for v in polish_sets:
        if v in B2:
            vb: v in B2 = auto
            e1: (v in B2) == (v in B2 and any(x in v for x in pts_a)) = m2(v)
            ne: any(x in v for x in pts_a) = by(auto, e1, vb)
            w, hw = choose(ne)
            sm: Some(Pred[a](lambda x: x in v)) in v = L.someI(hw, P=Pred[a](lambda x: x in v), x=w)
            im: (Some(Pred[a](lambda x: x in v)) in image(lambda w: Some(Pred[a](lambda x: x in w)), B2)) == any(Some(Pred[a](lambda x: x in v)) == Some(Pred[a](lambda x: x in z)) and z in B2 for z in polish_sets) = L.in_image
            q: Some(Pred[a](lambda x: x in v)) == Some(Pred[a](lambda x: x in v)) and v in B2 = by(auto, vb)
            ex: any(Some(Pred[a](lambda x: x in v)) == Some(Pred[a](lambda x: x in z)) and z in B2 for z in polish_sets) = by(q, witness=v)
            ii: Some(Pred[a](lambda x: x in v)) in image(lambda w: Some(Pred[a](lambda x: x in w)), B2) = by(auto, im, ex)
            res: Some(Pred[a](lambda x: x in v)) in v and Some(Pred[a](lambda x: x in v)) in image(lambda w: Some(Pred[a](lambda x: x in w)), B2) = L.conjI(sm, ii)
    return auto


@theorem(theory="polish_spaces")
def polish_second_countable_imp_separable(top: "'a topology"):
    """A second countable space is separable."""
    given(h=second_countable(top))
    show(separable_space(top))
    d: any(countable(B) and all(implies(v in B, open_in(top, v)) for v in polish_sets) and all(all(implies(open_in(top, w), implies(x in w, any(v in B and x in v and v <= w for v in polish_sets))) for x in pts_a) for w in polish_sets) for B in set_families) = by(L.second_countable_def, h)
    B, hB = choose(d)
    cB: countable(B) = auto
    op: all(implies(v in B, open_in(top, v)) for v in polish_sets) = auto
    base: all(all(implies(open_in(top, w), implies(x in w, any(v in B and x in v and v <= w for v in polish_sets))) for x in pts_a) for w in polish_sets) = auto
    pick = Fn["'a set", "'a"](lambda v: Some(Pred[a](lambda x: x in v)))
    B2 = {v for v in polish_sets if v in B and any(x in v for x in pts_a)}
    C = image(pick, B2)
    for v in polish_sets:
        m2: (v in B2) == (v in B and any(x in v for x in pts_a)) = L.member_collect
    for v in polish_sets:
        if v in B2:
            v0: v in B2 = auto
            mm: (v in B2) == (v in B and any(x in v for x in pts_a)) = L.member_collect
            both0: v in B and any(x in v for x in pts_a) = by(auto, mm, v0)
            vv: v in B = L.conjD1(both0)
    s2: all(implies(v in B2, v in B) for v in polish_sets) = auto
    sub: B2 <= B = by(L.subsetI, s2)
    cB2: countable(B2) = L.countable_subset(cB, sub)
    cC: countable(C) = L.countable_image(cB2)
    for v in polish_sets:
        nv: (v in B2) == (v in B2 and any(x in v for x in pts_a)) = by(blast, m2)
    ne: all((v in B2) == (v in B2 and any(x in v for x in pts_a)) for v in polish_sets) = auto
    picked: all(implies(v in B2, pick(v) in v and pick(v) in C) for v in polish_sets) = L.polish_picked(ne)
    for y in pts_a:
        if y in C:
            im: (y in image(pick, B2)) == any(y == pick(v) and v in B2 for v in polish_sets) = L.in_image
            yc: y in C = auto
            ex: any(y == pick(v) and v in B2 for v in polish_sets) = by(auto, im, yc)
            v, hv = choose(ex)
            vb: v in B2 = auto
            p: implies(v in B2, pick(v) in v and pick(v) in C) = picked(v)
            p2: pick(v) in v and pick(v) in C = by(p, vb)
            pv: pick(v) in v = L.conjD1(p2)
            v2: v in B and any(x in v for x in pts_a) = by(auto, m2, vb)
            vB: v in B = L.conjD1(v2)
            i: implies(v in B, open_in(top, v)) = op(v)
            ov: open_in(top, v) = by(i, vB)
            ss: v <= topspace(top) = L.open_in_subset(ov)
            pt: pick(v) in topspace(top) = by(L.subsetE, ss, pv)
            yt: y in topspace(top) = by(auto, pt, hv)
    ct0: all(implies(y in C, y in topspace(top)) for y in pts_a) = auto
    ct: C <= topspace(top) = by(L.subsetI, ct0)
    for x in pts_a:
        if x in topspace(top):
            xt: x in topspace(top) = auto
            for w in polish_sets:
                if open_in(top, w) and x in w:
                    ow: open_in(top, w) and x in w = auto
                    ba: all(implies(open_in(top, w), implies(z in w, any(v in B and z in v and v <= w for v in polish_sets))) for z in pts_a) = base(w)
                    bx: implies(open_in(top, w), implies(x in w, any(v in B and x in v and v <= w for v in polish_sets))) = ba(x)
                    ow1: open_in(top, w) = L.conjD1(ow)
                    ow2: x in w = L.conjD2(ow)
                    ex: any(v in B and x in v and v <= w for v in polish_sets) = by(bx, ow1, ow2)
                    v, hv = choose(ex)
                    vB: v in B = auto
                    xv: x in v = auto
                    vw: v <= w = auto
                    ne: any(z in v for z in pts_a) = by(xv, witness=x)
                    both: v in B and any(z in v for z in pts_a) = L.conjI(vB, ne)
                    vb2: v in B2 = by(auto, m2, both)
                    p: implies(v in B2, pick(v) in v and pick(v) in C) = picked(v)
                    p2: pick(v) in v and pick(v) in C = by(p, vb2)
                    pv: pick(v) in v = L.conjD1(p2)
                    pc: pick(v) in C = L.conjD2(p2)
                    pw: pick(v) in w = by(L.subsetE, vw, pv)
                    q: pick(v) in C and pick(v) in w = L.conjI(pc, pw)
                    res: any(y in C and y in w for y in pts_a) = by(q, witness=pick(v))
            every: all(implies(open_in(top, w) and x in w, any(y in C and y in w for y in pts_a)) for w in polish_sets) = auto
            ev2: all(implies(open_in(top, w), implies(x in w, any(y in C and y in w for y in pts_a))) for w in polish_sets) = by(auto, every)
            ic: (x in closure_of(top, C)) == (x in topspace(top) and all(implies(open_in(top, w), implies(x in w, any(y in C and y in w for y in pts_a))) for w in polish_sets)) = L.in_closure_of
            inc: x in closure_of(top, C) = by(auto, ic, xt, ev2)
    a1: all(implies(x in topspace(top), x in closure_of(top, C)) for x in pts_a) = auto
    s1: topspace(top) <= closure_of(top, C) = by(L.subsetI, a1)
    s3: closure_of(top, C) <= topspace(top) = L.closure_of_subset_topspace
    eq: closure_of(top, C) == topspace(top) = by(L.subset_antisym, s3, s1)
    all3: countable(C) and C <= topspace(top) and closure_of(top, C) == topspace(top) = by(auto, cC, ct, eq)
    ex3: any(countable(c) and c <= topspace(top) and closure_of(top, c) == topspace(top) for c in polish_sets) = by(all3, witness=C)
    return by(L.separable_space_def, ex3)


@theorem(theory="polish_spaces")
def polish_separable_imp_second_countable(m: "'a metric"):
    """A separable metric space is second countable."""
    given(h=separable_space(mtopology(m)))
    show(second_countable(mtopology(m)))
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    d: any(countable(c) and c <= topspace(mtopology(m)) and closure_of(mtopology(m), c) == topspace(mtopology(m)) for c in polish_sets) = by(L.separable_space_def, h)
    C, hC = choose(d)
    cC: countable(C) = auto
    dense: closure_of(mtopology(m), C) == topspace(mtopology(m)) = auto
    en: any(all(implies(x in C, any(e(n) == x for n in nat)) for x in pts_a) for e in pt_seqs) = by(L.countable_def, cC)
    e, he = choose(en)
    ball = Fn["(nat, nat) prod", "'a set"](lambda p: mball(m, Pair(e(pair_fst(p)), 1 / (real(pair_snd(p)) + 1))))
    B = image(ball, Set["(nat, nat) prod"].univ)
    cU: countable(Set["(nat, nat) prod"].univ) = L.polish_pairs_countable
    cB: countable(B) = L.countable_image(cU)
    for v in polish_sets:
        if v in B:
            vb: v in B = auto
            im: (v in image(ball, Set["(nat, nat) prod"].univ)) == any(v == ball(p) and p in Set["(nat, nat) prod"].univ for p in nat_pairs) = L.in_image
            ex: any(v == ball(p) and p in Set["(nat, nat) prod"].univ for p in nat_pairs) = by(auto, im, vb)
            p, hp = choose(ex)
            eq: v == mball(m, Pair(e(pair_fst(p)), 1 / (real(pair_snd(p)) + 1))) = auto
            ob: open_in(mtopology(m), mball(m, Pair(e(pair_fst(p)), 1 / (real(pair_snd(p)) + 1)))) = L.open_in_mball
            ov: open_in(mtopology(m), v) = by(ob, eq)
    op: all(implies(v in B, open_in(mtopology(m), v)) for v in polish_sets) = auto
    for w in polish_sets:
        for x in pts_a:
            if open_in(mtopology(m), w):
                if x in w:
                    ow: open_in(mtopology(m), w) = auto
                    xw: x in w = auto
                    od: w <= mspace(m) and all(implies(z in w, any(0 < r and mball(m, Pair(z, r)) <= w for r in real)) for z in pts_a) = by(L.open_in_mtopology, ow)
                    wm: w <= mspace(m) = L.conjD1(od)
                    od2: all(implies(z in w, any(0 < r and mball(m, Pair(z, r)) <= w for r in real)) for z in pts_a) = L.conjD2(od)
                    i1: implies(x in w, any(0 < r and mball(m, Pair(x, r)) <= w for r in real)) = od2(x)
                    ex: any(0 < r and mball(m, Pair(x, r)) <= w for r in real) = by(i1, xw)
                    r, hr = choose(ex)
                    r0: 0 < r = auto
                    rb: mball(m, Pair(x, r)) <= w = auto
                    h2: 0 < r / 2 = linarith
                    si: any(1 / (real(k) + 1) < r / 2 for k in nat) = L.polish_small_inv(h2)
                    k, hk = choose(si)
                    iv: 0 < 1 / (real(k) + 1) and 1 / (real(k) + 1) <= 1 = L.polish_inv_suc
                    iv1: 0 < 1 / (real(k) + 1) = L.conjD1(iv)
                    xm: x in mspace(m) = by(L.subsetE, wm, xw)
                    xt: x in topspace(mtopology(m)) = by(xm, tp)
                    ic: (x in closure_of(mtopology(m), C)) == (x in topspace(mtopology(m)) and all(implies(open_in(mtopology(m), t), implies(x in t, any(y in C and y in t for y in pts_a))) for t in polish_sets)) = L.in_closure_of
                    xc: x in closure_of(mtopology(m), C) = by(dense, xt)
                    d2: x in topspace(mtopology(m)) and all(implies(open_in(mtopology(m), t), implies(x in t, any(y in C and y in t for y in pts_a))) for t in polish_sets) = by(auto, ic, xc)
                    d3: all(implies(open_in(mtopology(m), t), implies(x in t, any(y in C and y in t for y in pts_a))) for t in polish_sets) = L.conjD2(d2)
                    j1: implies(open_in(mtopology(m), mball(m, Pair(x, 1 / (real(k) + 1)))), implies(x in mball(m, Pair(x, 1 / (real(k) + 1))), any(y in C and y in mball(m, Pair(x, 1 / (real(k) + 1))) for y in pts_a))) = d3(mball(m, Pair(x, 1 / (real(k) + 1))))
                    ob: open_in(mtopology(m), mball(m, Pair(x, 1 / (real(k) + 1)))) = L.open_in_mball
                    cx: x in mball(m, Pair(x, 1 / (real(k) + 1))) = L.polish_centre_in_mball(xm, iv1)
                    ey: any(y in C and y in mball(m, Pair(x, 1 / (real(k) + 1))) for y in pts_a) = by(j1, ob, cx)
                    y, hy = choose(ey)
                    yc: y in C = auto
                    yb: y in mball(m, Pair(x, 1 / (real(k) + 1))) = auto
                    ib: (y in mball(m, Pair(x, 1 / (real(k) + 1)))) == (x in mspace(m) and y in mspace(m) and mdist(m, Pair(x, y)) < 1 / (real(k) + 1)) = L.in_mball
                    yd: x in mspace(m) and y in mspace(m) and mdist(m, Pair(x, y)) < 1 / (real(k) + 1) = by(auto, ib, yb)
                    ym: y in mspace(m) = by(blast, yd)
                    dxy: mdist(m, Pair(x, y)) < 1 / (real(k) + 1) = by(blast, yd)
                    ei: implies(y in C, any(e(n) == y for n in nat)) = he(y)
                    en2: any(e(n) == y for n in nat) = by(ei, yc)
                    n, hn = choose(en2)
                    p = Pair(n, k)
                    f1: pair_fst(Pair(n, k)) == n = L.pair_fst_def_1
                    f2: pair_snd(Pair(n, k)) == k = L.pair_snd_def_1
                    bv: ball(Pair(n, k)) == mball(m, Pair(y, 1 / (real(k) + 1))) = by(auto, f1, f2, hn)
                    mu: Pair(n, k) in Set["(nat, nat) prod"].univ = L.member_univ
                    im: (ball(Pair(n, k)) in image(ball, Set["(nat, nat) prod"].univ)) == any(ball(Pair(n, k)) == ball(q) and q in Set["(nat, nat) prod"].univ for q in nat_pairs) = L.in_image
                    q0: ball(Pair(n, k)) == ball(Pair(n, k)) and Pair(n, k) in Set["(nat, nat) prod"].univ = by(auto, mu)
                    ex2: any(ball(Pair(n, k)) == ball(q) and q in Set["(nat, nat) prod"].univ for q in nat_pairs) = by(q0, witness=Pair(n, k))
                    inB: ball(Pair(n, k)) in B = by(auto, im, ex2)
                    vB: mball(m, Pair(y, 1 / (real(k) + 1))) in B = by(inB, bv)
                    sy: mdist(m, Pair(y, x)) == mdist(m, Pair(x, y)) = L.mdist_sym(ym, xm)
                    yx: mdist(m, Pair(y, x)) < 1 / (real(k) + 1) = by(sy, dxy)
                    ib2: (x in mball(m, Pair(y, 1 / (real(k) + 1)))) == (y in mspace(m) and x in mspace(m) and mdist(m, Pair(y, x)) < 1 / (real(k) + 1)) = L.in_mball
                    xv: x in mball(m, Pair(y, 1 / (real(k) + 1))) = by(auto, ib2, ym, xm, yx)
                    for z in pts_a:
                        if z in mball(m, Pair(y, 1 / (real(k) + 1))):
                            zb: z in mball(m, Pair(y, 1 / (real(k) + 1))) = auto
                            ib3: (z in mball(m, Pair(y, 1 / (real(k) + 1)))) == (y in mspace(m) and z in mspace(m) and mdist(m, Pair(y, z)) < 1 / (real(k) + 1)) = L.in_mball
                            zd: y in mspace(m) and z in mspace(m) and mdist(m, Pair(y, z)) < 1 / (real(k) + 1) = by(auto, ib3, zb)
                            zm: z in mspace(m) = by(blast, zd)
                            dyz: mdist(m, Pair(y, z)) < 1 / (real(k) + 1) = by(blast, zd)
                            tr: mdist(m, Pair(x, z)) <= mdist(m, Pair(x, y)) + mdist(m, Pair(y, z)) = L.mdist_triangle(xm, ym, zm)
                            lt: mdist(m, Pair(x, z)) < r = linarith(tr, dxy, dyz, hk)
                            ib4: (z in mball(m, Pair(x, r))) == (x in mspace(m) and z in mspace(m) and mdist(m, Pair(x, z)) < r) = L.in_mball
                            zr: z in mball(m, Pair(x, r)) = by(auto, ib4, xm, zm, lt)
                            zw: z in w = by(L.subsetE, rb, zr)
                    s0: all(implies(z in mball(m, Pair(y, 1 / (real(k) + 1))), z in w) for z in pts_a) = auto
                    sw: mball(m, Pair(y, 1 / (real(k) + 1))) <= w = by(L.subsetI, s0)
                    all3: mball(m, Pair(y, 1 / (real(k) + 1))) in B and x in mball(m, Pair(y, 1 / (real(k) + 1))) and mball(m, Pair(y, 1 / (real(k) + 1))) <= w = by(auto, vB, xv, sw)
                    res: any(v in B and x in v and v <= w for v in polish_sets) = by(all3, witness=mball(m, Pair(y, 1 / (real(k) + 1))))
    base: all(all(implies(open_in(mtopology(m), w), implies(x in w, any(v in B and x in v and v <= w for v in polish_sets))) for x in pts_a) for w in polish_sets) = auto
    all4: countable(B) and all(implies(v in B, open_in(mtopology(m), v)) for v in polish_sets) and all(all(implies(open_in(mtopology(m), w), implies(x in w, any(v in B and x in v and v <= w for v in polish_sets))) for x in pts_a) for w in polish_sets) = by(auto, cB, op, base)
    ex4: any(countable(Z) and all(implies(v in Z, open_in(mtopology(m), v)) for v in polish_sets) and all(all(implies(open_in(mtopology(m), w), implies(x in w, any(v in Z and x in v and v <= w for v in polish_sets))) for x in pts_a) for w in polish_sets) for Z in set_families) = by(all4, witness=B)
    return by(L.second_countable_def, ex4)


@theorem(theory="polish_spaces")
def separable_space_eq_second_countable(m: "'a metric"):
    """A metric space is separable exactly when it is second countable."""
    show(separable_space(mtopology(m)) == second_countable(mtopology(m)))
    if separable_space(mtopology(m)):
        s1: separable_space(mtopology(m)) = auto
        r1: second_countable(mtopology(m)) = L.polish_separable_imp_second_countable(s1)
    if second_countable(mtopology(m)):
        s2: second_countable(mtopology(m)) = auto
        r2: separable_space(mtopology(m)) = L.polish_second_countable_imp_separable(s2)
    return auto


@theorem(theory="polish_spaces")
def polish_second_countable_subtopology(top: "'a topology", s: Set[a]):
    """A subspace of a second countable space is second countable."""
    given(h=second_countable(top))
    show(second_countable(subtopology(top, s)))
    d: any(countable(B) and all(implies(v in B, open_in(top, v)) for v in polish_sets) and all(all(implies(open_in(top, w), implies(x in w, any(v in B and x in v and v <= w for v in polish_sets))) for x in pts_a) for w in polish_sets) for B in set_families) = by(L.second_countable_def, h)
    B, hB = choose(d)
    cB: countable(B) = auto
    op: all(implies(v in B, open_in(top, v)) for v in polish_sets) = auto
    base: all(all(implies(open_in(top, w), implies(x in w, any(v in B and x in v and v <= w for v in polish_sets))) for x in pts_a) for w in polish_sets) = auto
    cut = Fn["'a set", "'a set"](lambda v: v & s)
    B2 = image(cut, B)
    cB2: countable(B2) = L.countable_image(cB)
    for u in polish_sets:
        if u in B2:
            ub: u in B2 = auto
            im: (u in image(cut, B)) == any(u == cut(v) and v in B for v in polish_sets) = L.in_image
            ex: any(u == cut(v) and v in B for v in polish_sets) = by(auto, im, ub)
            v, hv = choose(ex)
            vB: v in B = auto
            eq: u == v & s = auto
            i: implies(v in B, open_in(top, v)) = op(v)
            ov: open_in(top, v) = by(i, vB)
            q: any(open_in(top, t) and u == t & s for t in polish_sets) = by(auto, ov, eq, witness=v)
            ou: open_in(subtopology(top, s), u) = by(L.open_in_subtopology, q)
    op2: all(implies(u in B2, open_in(subtopology(top, s), u)) for u in polish_sets) = auto
    for w in polish_sets:
        for x in pts_a:
            if open_in(subtopology(top, s), w):
                if x in w:
                    ow: open_in(subtopology(top, s), w) = auto
                    xw: x in w = auto
                    ex: any(open_in(top, t) and w == t & s for t in polish_sets) = by(L.open_in_subtopology, ow)
                    t, ht = choose(ex)
                    ot: open_in(top, t) = auto
                    we: w == t & s = auto
                    mi: (x in t & s) == (x in t and x in s) = L.member_inter_iff
                    xts: x in t and x in s = by(auto, mi, xw, we)
                    xt: x in t = L.conjD1(xts)
                    xs: x in s = L.conjD2(xts)
                    ba: all(implies(open_in(top, t), implies(z in t, any(v in B and z in v and v <= t for v in polish_sets))) for z in pts_a) = base(t)
                    bx: implies(open_in(top, t), implies(x in t, any(v in B and x in v and v <= t for v in polish_sets))) = ba(x)
                    ev: any(v in B and x in v and v <= t for v in polish_sets) = by(bx, ot, xt)
                    v, hv = choose(ev)
                    vB: v in B = auto
                    xv: x in v = auto
                    vt: v <= t = auto
                    im: (v & s in image(cut, B)) == any(v & s == cut(z) and z in B for z in polish_sets) = L.in_image
                    q0: v & s == cut(v) and v in B = by(auto, vB)
                    ex2: any(v & s == cut(z) and z in B for z in polish_sets) = by(q0, witness=v)
                    inB: v & s in B2 = by(auto, im, ex2)
                    mi2: (x in v & s) == (x in v and x in s) = L.member_inter_iff
                    xvs: x in v & s = by(auto, mi2, xv, xs)
                    for z in pts_a:
                        if z in v & s:
                            zv: z in v & s = auto
                            mi3: (z in v & s) == (z in v and z in s) = L.member_inter_iff
                            z1: z in v and z in s = by(auto, mi3, zv)
                            z2: z in v = L.conjD1(z1)
                            z3: z in s = L.conjD2(z1)
                            z4: z in t = by(L.subsetE, vt, z2)
                            mi4: (z in t & s) == (z in t and z in s) = L.member_inter_iff
                            z5: z in w = by(auto, mi4, z4, z3, we)
                    s0: all(implies(z in v & s, z in w) for z in pts_a) = auto
                    sw: v & s <= w = by(L.subsetI, s0)
                    all3: v & s in B2 and x in v & s and v & s <= w = by(auto, inB, xvs, sw)
                    res: any(u in B2 and x in u and u <= w for u in polish_sets) = by(all3, witness=v & s)
    base2: all(all(implies(open_in(subtopology(top, s), w), implies(x in w, any(u in B2 and x in u and u <= w for u in polish_sets))) for x in pts_a) for w in polish_sets) = auto
    all4: countable(B2) and all(implies(u in B2, open_in(subtopology(top, s), u)) for u in polish_sets) and all(all(implies(open_in(subtopology(top, s), w), implies(x in w, any(u in B2 and x in u and u <= w for u in polish_sets))) for x in pts_a) for w in polish_sets) = by(auto, cB2, op2, base2)
    ex4: any(countable(Z) and all(implies(u in Z, open_in(subtopology(top, s), u)) for u in polish_sets) and all(all(implies(open_in(subtopology(top, s), w), implies(x in w, any(u in Z and x in u and u <= w for u in polish_sets))) for x in pts_a) for w in polish_sets) for Z in set_families) = by(all4, witness=B2)
    return by(L.second_countable_def, ex4)


@theorem(theory="polish_spaces")
def separable_space_submetric(m: "'a metric", s: Set[a]):
    """A subspace of a separable metric space is separable."""
    given(h=separable_space(mtopology(m)))
    show(separable_space(mtopology(submetric(m, s))))
    sc: second_countable(mtopology(m)) = L.polish_separable_imp_second_countable(h)
    sc2: second_countable(subtopology(mtopology(m), s)) = L.polish_second_countable_subtopology(sc)
    eq: mtopology(submetric(m, s)) == subtopology(mtopology(m), s) = L.mtopology_submetric
    sc3: second_countable(mtopology(submetric(m, s))) = by(sc2, eq)
    res: separable_space(mtopology(submetric(m, s))) = L.polish_second_countable_imp_separable(sc3)


@theorem(theory="polish_spaces")
def totally_bounded_in_imp_separable_space(m: "'a metric"):
    """A totally bounded metric space is separable."""
    given(tb=totally_bounded_in(m, mspace(m)))
    show(separable_space(mtopology(m)))
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    tbd: all(implies(0 < e, any(finite(k) and k <= mspace(m) and all(implies(x in mspace(m), any(c in k and x in mball(m, Pair(c, e)) for c in pts_a)) for x in pts_a) for k in polish_sets)) for e in real) = by(L.totally_bounded_in_def, tb)
    net = Fn[nat, "'a set"](lambda n: Some(Pred["'a set"](lambda f: finite(f) and f <= mspace(m) and all(implies(x in mspace(m), any(c in f and x in mball(m, Pair(c, 1 / (real(n) + 1))) for c in pts_a)) for x in pts_a))))
    for n in nat:
        iv: 0 < 1 / (real(n) + 1) and 1 / (real(n) + 1) <= 1 = L.polish_inv_suc
        iv1: 0 < 1 / (real(n) + 1) = L.conjD1(iv)
        ie: implies(0 < 1 / (real(n) + 1), any(finite(f) and f <= mspace(m) and all(implies(x in mspace(m), any(c in f and x in mball(m, Pair(c, 1 / (real(n) + 1))) for c in pts_a)) for x in pts_a) for f in polish_sets)) = tbd(1 / (real(n) + 1))
        ex: any(finite(f) and f <= mspace(m) and all(implies(x in mspace(m), any(c in f and x in mball(m, Pair(c, 1 / (real(n) + 1))) for c in pts_a)) for x in pts_a) for f in polish_sets) = by(ie, iv1)
        f, hf = choose(ex)
        sm: finite(net(n)) and net(n) <= mspace(m) and all(implies(x in mspace(m), any(c in net(n) and x in mball(m, Pair(c, 1 / (real(n) + 1))) for c in pts_a)) for x in pts_a) = L.someI(hf, P=Pred["'a set"](lambda f: finite(f) and f <= mspace(m) and all(implies(x in mspace(m), any(c in f and x in mball(m, Pair(c, 1 / (real(n) + 1))) for c in pts_a)) for x in pts_a)), x=f)
    nets: all(finite(net(n)) and net(n) <= mspace(m) and all(implies(x in mspace(m), any(c in net(n) and x in mball(m, Pair(c, 1 / (real(n) + 1))) for c in pts_a)) for x in pts_a) for n in nat) = auto
    enum = Fn[nat, "nat ⇒ 'a"](lambda n: Some(Pred["nat ⇒ 'a"](lambda e: all(implies(x in net(n), any(e(k) == x for k in nat)) for x in pts_a))))
    for n in nat:
        sn: finite(net(n)) and net(n) <= mspace(m) and all(implies(x in mspace(m), any(c in net(n) and x in mball(m, Pair(c, 1 / (real(n) + 1))) for c in pts_a)) for x in pts_a) = nets(n)
        fn: finite(net(n)) = L.conjD1(sn)
        cn: countable(net(n)) = L.finite_imp_countable(fn)
        en: any(all(implies(x in net(n), any(e(k) == x for k in nat)) for x in pts_a) for e in pt_seqs) = by(L.countable_def, cn)
        e, he = choose(en)
        sm: all(implies(x in net(n), any(enum(n)(k) == x for k in nat)) for x in pts_a) = L.someI(he, P=Pred["nat ⇒ 'a"](lambda e: all(implies(x in net(n), any(e(k) == x for k in nat)) for x in pts_a)), x=e)
    enums: all(all(implies(x in net(n), any(enum(n)(k) == x for k in nat)) for x in pts_a) for n in nat) = auto
    g = Fn["(nat, nat) prod", "'a"](lambda p: enum(pair_fst(p))(pair_snd(p)))
    D = image(g, Set["(nat, nat) prod"].univ)
    cU: countable(Set["(nat, nat) prod"].univ) = L.polish_pairs_countable
    cD: countable(D) = L.countable_image(cU)
    C = {x for x in pts_a if x in D and any(x in net(n) for n in nat)}
    cC: countable(C) = L.countable_restrict(cD)
    for x in pts_a:
        if x in C:
            mc: (x in C) == (x in D and any(x in net(n) for n in nat)) = L.member_collect
            xc: x in C = auto
            both: x in D and any(x in net(n) for n in nat) = by(auto, mc, xc)
            exn: any(x in net(n) for n in nat) = L.conjD2(both)
            n, hn = choose(exn)
            sn: finite(net(n)) and net(n) <= mspace(m) and all(implies(z in mspace(m), any(c in net(n) and z in mball(m, Pair(c, 1 / (real(n) + 1))) for c in pts_a)) for z in pts_a) = nets(n)
            sub: net(n) <= mspace(m) = by(blast, sn)
            xm: x in mspace(m) = by(L.subsetE, sub, hn)
            xt: x in topspace(mtopology(m)) = by(xm, tp)
    ct0: all(implies(x in C, x in topspace(mtopology(m))) for x in pts_a) = auto
    ct: C <= topspace(mtopology(m)) = by(L.subsetI, ct0)
    for x in pts_a:
        if x in topspace(mtopology(m)):
            xt: x in topspace(mtopology(m)) = auto
            xm: x in mspace(m) = by(xt, tp)
            for w in polish_sets:
                if open_in(mtopology(m), w):
                    if x in w:
                        ow: open_in(mtopology(m), w) = auto
                        xw: x in w = auto
                        od: w <= mspace(m) and all(implies(z in w, any(0 < r and mball(m, Pair(z, r)) <= w for r in real)) for z in pts_a) = by(L.open_in_mtopology, ow)
                        od2: all(implies(z in w, any(0 < r and mball(m, Pair(z, r)) <= w for r in real)) for z in pts_a) = L.conjD2(od)
                        i1: implies(x in w, any(0 < r and mball(m, Pair(x, r)) <= w for r in real)) = od2(x)
                        ex: any(0 < r and mball(m, Pair(x, r)) <= w for r in real) = by(i1, xw)
                        r, hr = choose(ex)
                        r0: 0 < r = auto
                        rb: mball(m, Pair(x, r)) <= w = auto
                        si: any(1 / (real(n) + 1) < r for n in nat) = L.polish_small_inv(r0)
                        n, hn = choose(si)
                        sn: finite(net(n)) and net(n) <= mspace(m) and all(implies(z in mspace(m), any(c in net(n) and z in mball(m, Pair(c, 1 / (real(n) + 1))) for c in pts_a)) for z in pts_a) = nets(n)
                        cov: all(implies(z in mspace(m), any(c in net(n) and z in mball(m, Pair(c, 1 / (real(n) + 1))) for c in pts_a)) for z in pts_a) = by(blast, sn)
                        sub: net(n) <= mspace(m) = by(blast, sn)
                        i2: implies(x in mspace(m), any(c in net(n) and x in mball(m, Pair(c, 1 / (real(n) + 1))) for c in pts_a)) = cov(x)
                        ex2: any(c in net(n) and x in mball(m, Pair(c, 1 / (real(n) + 1))) for c in pts_a) = by(i2, xm)
                        c, hc = choose(ex2)
                        cn: c in net(n) = auto
                        xb: x in mball(m, Pair(c, 1 / (real(n) + 1))) = auto
                        e0: all(implies(z in net(n), any(enum(n)(k) == z for k in nat)) for z in pts_a) = enums(n)
                        e1: implies(c in net(n), any(enum(n)(k) == c for k in nat)) = e0(c)
                        e2: any(enum(n)(k) == c for k in nat) = by(e1, cn)
                        k, hk = choose(e2)
                        f1: pair_fst(Pair(n, k)) == n = L.pair_fst_def_1
                        f2: pair_snd(Pair(n, k)) == k = L.pair_snd_def_1
                        gv: g(Pair(n, k)) == c = by(auto, f1, f2, hk)
                        mu: Pair(n, k) in Set["(nat, nat) prod"].univ = L.member_univ
                        im: (c in image(g, Set["(nat, nat) prod"].univ)) == any(c == g(q) and q in Set["(nat, nat) prod"].univ for q in nat_pairs) = L.in_image
                        q0: c == g(Pair(n, k)) and Pair(n, k) in Set["(nat, nat) prod"].univ = by(auto, gv, mu)
                        ex3: any(c == g(q) and q in Set["(nat, nat) prod"].univ for q in nat_pairs) = by(q0, witness=Pair(n, k))
                        cD1: c in D = by(auto, im, ex3)
                        cnet: any(c in net(j) for j in nat) = by(cn, witness=n)
                        mc: (c in C) == (c in D and any(c in net(j) for j in nat)) = L.member_collect
                        cC1: c in C = by(auto, mc, cD1, cnet)
                        cm: c in mspace(m) = by(L.subsetE, sub, cn)
                        ib: (x in mball(m, Pair(c, 1 / (real(n) + 1)))) == (c in mspace(m) and x in mspace(m) and mdist(m, Pair(c, x)) < 1 / (real(n) + 1)) = L.in_mball
                        xd: c in mspace(m) and x in mspace(m) and mdist(m, Pair(c, x)) < 1 / (real(n) + 1) = by(auto, ib, xb)
                        dcx: mdist(m, Pair(c, x)) < 1 / (real(n) + 1) = by(blast, xd)
                        sy: mdist(m, Pair(x, c)) == mdist(m, Pair(c, x)) = L.mdist_sym(xm, cm)
                        lt: mdist(m, Pair(x, c)) < r = linarith(sy, dcx, hn)
                        ib2: (c in mball(m, Pair(x, r))) == (x in mspace(m) and c in mspace(m) and mdist(m, Pair(x, c)) < r) = L.in_mball
                        cr: c in mball(m, Pair(x, r)) = by(auto, ib2, xm, cm, lt)
                        cw: c in w = by(L.subsetE, rb, cr)
                        q: c in C and c in w = L.conjI(cC1, cw)
                        res: any(y in C and y in w for y in pts_a) = by(q, witness=c)
            every: all(implies(open_in(mtopology(m), w), implies(x in w, any(y in C and y in w for y in pts_a))) for w in polish_sets) = auto
            ic: (x in closure_of(mtopology(m), C)) == (x in topspace(mtopology(m)) and all(implies(open_in(mtopology(m), w), implies(x in w, any(y in C and y in w for y in pts_a))) for w in polish_sets)) = L.in_closure_of
            inc: x in closure_of(mtopology(m), C) = by(auto, ic, xt, every)
    a1: all(implies(x in topspace(mtopology(m)), x in closure_of(mtopology(m), C)) for x in pts_a) = auto
    s1: topspace(mtopology(m)) <= closure_of(mtopology(m), C) = by(L.subsetI, a1)
    s3: closure_of(mtopology(m), C) <= topspace(mtopology(m)) = L.closure_of_subset_topspace
    eq: closure_of(mtopology(m), C) == topspace(mtopology(m)) = by(L.subset_antisym, s3, s1)
    all3: countable(C) and C <= topspace(mtopology(m)) and closure_of(mtopology(m), C) == topspace(mtopology(m)) = by(auto, cC, ct, eq)
    ex4: any(countable(c) and c <= topspace(mtopology(m)) and closure_of(mtopology(m), c) == topspace(mtopology(m)) for c in polish_sets) = by(all3, witness=C)
    return by(L.separable_space_def, ex4)


@theorem(theory="polish_spaces")
def compact_space_imp_separable_space(m: "'a metric"):
    """A compact metric space is separable."""
    given(h=compact_space(mtopology(m)))
    show(separable_space(mtopology(m)))
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    cs: compact_in(mtopology(m), topspace(mtopology(m))) = by(L.compact_space_def, h)
    cs2: compact_in(mtopology(m), mspace(m)) = by(cs, tp)
    sq: seq_compact_in(mtopology(m), mspace(m)) = L.compact_in_imp_seq_compact_in(cs2)
    tb: totally_bounded_in(m, mspace(m)) = L.seq_compact_in_imp_totally_bounded_in(sq)
    res: separable_space(mtopology(m)) = L.totally_bounded_in_imp_separable_space(tb)


# Polish spaces.

@theorem(theory="polish_spaces")
def polish_countable_union(A: "nat ⇒ 'a set"):
    """A countable union of countable sets is contained in a countable set."""
    given(h=all(countable(A(n)) for n in nat))
    show(any(countable(c) and all(all(implies(x in A(n), x in c) for x in pts_a) for n in nat) and all(implies(x in c, any(x in A(n) for n in nat)) for x in pts_a) for c in polish_sets))
    enum = Fn[nat, "nat ⇒ 'a"](lambda n: Some(Pred["nat ⇒ 'a"](lambda e: all(implies(x in A(n), any(e(k) == x for k in nat)) for x in pts_a))))
    for n in nat:
        cn: countable(A(n)) = h(n)
        en: any(all(implies(x in A(n), any(e(k) == x for k in nat)) for x in pts_a) for e in pt_seqs) = by(L.countable_def, cn)
        e, he = choose(en)
        sm: all(implies(x in A(n), any(enum(n)(k) == x for k in nat)) for x in pts_a) = L.someI(he, P=Pred["nat ⇒ 'a"](lambda e: all(implies(x in A(n), any(e(k) == x for k in nat)) for x in pts_a)), x=e)
    enums: all(all(implies(x in A(n), any(enum(n)(k) == x for k in nat)) for x in pts_a) for n in nat) = auto
    g = Fn["(nat, nat) prod", "'a"](lambda p: enum(pair_fst(p))(pair_snd(p)))
    D = image(g, Set["(nat, nat) prod"].univ)
    cU: countable(Set["(nat, nat) prod"].univ) = L.polish_pairs_countable
    cD: countable(D) = L.countable_image(cU)
    C = {x for x in pts_a if x in D and any(x in A(n) for n in nat)}
    cC: countable(C) = L.countable_restrict(cD)
    for n in nat:
        for x in pts_a:
            if x in A(n):
                xa: x in A(n) = auto
                e0: all(implies(z in A(n), any(enum(n)(k) == z for k in nat)) for z in pts_a) = enums(n)
                e1: implies(x in A(n), any(enum(n)(k) == x for k in nat)) = e0(x)
                e2: any(enum(n)(k) == x for k in nat) = by(e1, xa)
                k, hk = choose(e2)
                f1: pair_fst(Pair(n, k)) == n = L.pair_fst_def_1
                f2: pair_snd(Pair(n, k)) == k = L.pair_snd_def_1
                gv: g(Pair(n, k)) == x = by(auto, f1, f2, hk)
                mu: Pair(n, k) in Set["(nat, nat) prod"].univ = L.member_univ
                im: (x in image(g, Set["(nat, nat) prod"].univ)) == any(x == g(q) and q in Set["(nat, nat) prod"].univ for q in nat_pairs) = L.in_image
                q0: x == g(Pair(n, k)) and Pair(n, k) in Set["(nat, nat) prod"].univ = by(auto, gv, mu)
                ex3: any(x == g(q) and q in Set["(nat, nat) prod"].univ for q in nat_pairs) = by(q0, witness=Pair(n, k))
                xD: x in D = by(auto, im, ex3)
                xn: any(x in A(j) for j in nat) = by(xa, witness=n)
                mc: (x in C) == (x in D and any(x in A(j) for j in nat)) = L.member_collect
                xC: x in C = by(auto, mc, xD, xn)
    a1: all(all(implies(x in A(n), x in C) for x in pts_a) for n in nat) = auto
    for x in pts_a:
        if x in C:
            xc: x in C = auto
            mc: (x in C) == (x in D and any(x in A(j) for j in nat)) = L.member_collect
            both: x in D and any(x in A(j) for j in nat) = by(auto, mc, xc)
            r: any(x in A(j) for j in nat) = L.conjD2(both)
    a2: all(implies(x in C, any(x in A(n) for n in nat)) for x in pts_a) = auto
    all3: countable(C) and all(all(implies(x in A(n), x in C) for x in pts_a) for n in nat) and all(implies(x in C, any(x in A(n) for n in nat)) for x in pts_a) = by(auto, cC, a1, a2)
    return by(all3, witness=C)


@theorem(theory="polish_spaces")
def polish_separable_cover(m: "'a metric", s: "nat ⇒ 'a set"):
    """A metric space covered by countably many separable subspaces is separable."""
    given(sub=all(s(n) <= mspace(m) for n in nat), sep=all(separable_space(mtopology(submetric(m, s(n)))) for n in nat), cov=all(implies(x in mspace(m), any(x in s(n) for n in nat)) for x in pts_a))
    show(separable_space(mtopology(m)))
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    D = Fn[nat, "'a set"](lambda n: Some(Pred["'a set"](lambda c: countable(c) and c <= topspace(mtopology(submetric(m, s(n)))) and closure_of(mtopology(submetric(m, s(n))), c) == topspace(mtopology(submetric(m, s(n)))))))
    for n in nat:
        sn: separable_space(mtopology(submetric(m, s(n)))) = sep(n)
        d: any(countable(c) and c <= topspace(mtopology(submetric(m, s(n)))) and closure_of(mtopology(submetric(m, s(n))), c) == topspace(mtopology(submetric(m, s(n)))) for c in polish_sets) = by(L.separable_space_def, sn)
        c, hc = choose(d)
        sm: countable(D(n)) and D(n) <= topspace(mtopology(submetric(m, s(n)))) and closure_of(mtopology(submetric(m, s(n))), D(n)) == topspace(mtopology(submetric(m, s(n)))) = L.someI(hc, P=Pred["'a set"](lambda c: countable(c) and c <= topspace(mtopology(submetric(m, s(n)))) and closure_of(mtopology(submetric(m, s(n))), c) == topspace(mtopology(submetric(m, s(n))))), x=c)
    ds: all(countable(D(n)) and D(n) <= topspace(mtopology(submetric(m, s(n)))) and closure_of(mtopology(submetric(m, s(n))), D(n)) == topspace(mtopology(submetric(m, s(n)))) for n in nat) = auto
    for n in nat:
        dn: countable(D(n)) and D(n) <= topspace(mtopology(submetric(m, s(n)))) and closure_of(mtopology(submetric(m, s(n))), D(n)) == topspace(mtopology(submetric(m, s(n)))) = ds(n)
        cn: countable(D(n)) = L.conjD1(dn)
    cns: all(countable(D(n)) for n in nat) = auto
    un: any(countable(c) and all(all(implies(x in D(n), x in c) for x in pts_a) for n in nat) and all(implies(x in c, any(x in D(n) for n in nat)) for x in pts_a) for c in polish_sets) = L.polish_countable_union(cns)
    C, hC = choose(un)
    cC: countable(C) = auto
    up: all(all(implies(x in D(n), x in C) for x in pts_a) for n in nat) = auto
    down: all(implies(x in C, any(x in D(n) for n in nat)) for x in pts_a) = auto
    for n in nat:
        sn0: s(n) <= mspace(m) = sub(n)
        sp: mspace(submetric(m, s(n))) == s(n) & mspace(m) = L.mspace_submetric
        tps: topspace(mtopology(submetric(m, s(n)))) == mspace(submetric(m, s(n))) = L.topspace_mtopology
        for x in pts_a:
            mi: (x in s(n) & mspace(m)) == (x in s(n) and x in mspace(m)) = L.member_inter_iff
            if x in topspace(mtopology(submetric(m, s(n)))):
                xt: x in topspace(mtopology(submetric(m, s(n)))) = auto
                x2: x in s(n) & mspace(m) = by(auto, xt, tps, sp)
                x3: x in s(n) and x in mspace(m) = by(auto, mi, x2)
        t1: all(implies(x in topspace(mtopology(submetric(m, s(n)))), x in s(n) and x in mspace(m)) for x in pts_a) = auto
    top: all(all(implies(x in topspace(mtopology(submetric(m, s(n)))), x in s(n) and x in mspace(m)) for x in pts_a) for n in nat) = auto
    for x in pts_a:
        if x in C:
            xc: x in C = auto
            i0: implies(x in C, any(x in D(n) for n in nat)) = down(x)
            ex: any(x in D(n) for n in nat) = by(i0, xc)
            n, hn = choose(ex)
            dn: countable(D(n)) and D(n) <= topspace(mtopology(submetric(m, s(n)))) and closure_of(mtopology(submetric(m, s(n))), D(n)) == topspace(mtopology(submetric(m, s(n)))) = ds(n)
            dsub: D(n) <= topspace(mtopology(submetric(m, s(n)))) = by(blast, dn)
            xt: x in topspace(mtopology(submetric(m, s(n)))) = by(L.subsetE, dsub, hn)
            t2: all(implies(z in topspace(mtopology(submetric(m, s(n)))), z in s(n) and z in mspace(m)) for z in pts_a) = top(n)
            t3: implies(x in topspace(mtopology(submetric(m, s(n)))), x in s(n) and x in mspace(m)) = t2(x)
            t4: x in s(n) and x in mspace(m) = by(t3, xt)
            xm: x in mspace(m) = L.conjD2(t4)
            xT: x in topspace(mtopology(m)) = by(xm, tp)
    ct0: all(implies(x in C, x in topspace(mtopology(m))) for x in pts_a) = auto
    ct: C <= topspace(mtopology(m)) = by(L.subsetI, ct0)
    for x in pts_a:
        if x in topspace(mtopology(m)):
            xt: x in topspace(mtopology(m)) = auto
            xm: x in mspace(m) = by(xt, tp)
            for w in polish_sets:
                if open_in(mtopology(m), w):
                    if x in w:
                        ow: open_in(mtopology(m), w) = auto
                        xw: x in w = auto
                        i1: implies(x in mspace(m), any(x in s(n) for n in nat)) = cov(x)
                        ex: any(x in s(n) for n in nat) = by(i1, xm)
                        n, hn = choose(ex)
                        dn: countable(D(n)) and D(n) <= topspace(mtopology(submetric(m, s(n)))) and closure_of(mtopology(submetric(m, s(n))), D(n)) == topspace(mtopology(submetric(m, s(n)))) = ds(n)
                        dense: closure_of(mtopology(submetric(m, s(n))), D(n)) == topspace(mtopology(submetric(m, s(n)))) = by(blast, dn)
                        sp: mspace(submetric(m, s(n))) == s(n) & mspace(m) = L.mspace_submetric
                        tps: topspace(mtopology(submetric(m, s(n)))) == mspace(submetric(m, s(n))) = L.topspace_mtopology
                        mi: (x in s(n) & mspace(m)) == (x in s(n) and x in mspace(m)) = L.member_inter_iff
                        x2: x in s(n) & mspace(m) = by(auto, mi, hn, xm)
                        xts: x in topspace(mtopology(submetric(m, s(n)))) = by(auto, x2, tps, sp)
                        xc: x in closure_of(mtopology(submetric(m, s(n))), D(n)) = by(dense, xts)
                        mt: mtopology(submetric(m, s(n))) == subtopology(mtopology(m), s(n)) = L.mtopology_submetric
                        q: any(open_in(mtopology(m), t) and w & s(n) == t & s(n) for t in polish_sets) = by(auto, ow, witness=w)
                        o1: open_in(subtopology(mtopology(m), s(n)), w & s(n)) = by(L.open_in_subtopology, q)
                        o2: open_in(mtopology(submetric(m, s(n))), w & s(n)) = by(o1, mt)
                        mi2: (x in w & s(n)) == (x in w and x in s(n)) = L.member_inter_iff
                        xws: x in w & s(n) = by(auto, mi2, xw, hn)
                        ic: (x in closure_of(mtopology(submetric(m, s(n))), D(n))) == (x in topspace(mtopology(submetric(m, s(n)))) and all(implies(open_in(mtopology(submetric(m, s(n))), t), implies(x in t, any(y in D(n) and y in t for y in pts_a))) for t in polish_sets)) = L.in_closure_of
                        d2: x in topspace(mtopology(submetric(m, s(n)))) and all(implies(open_in(mtopology(submetric(m, s(n))), t), implies(x in t, any(y in D(n) and y in t for y in pts_a))) for t in polish_sets) = by(auto, ic, xc)
                        d3: all(implies(open_in(mtopology(submetric(m, s(n))), t), implies(x in t, any(y in D(n) and y in t for y in pts_a))) for t in polish_sets) = L.conjD2(d2)
                        j1: implies(open_in(mtopology(submetric(m, s(n))), w & s(n)), implies(x in w & s(n), any(y in D(n) and y in w & s(n) for y in pts_a))) = d3(w & s(n))
                        ey: any(y in D(n) and y in w & s(n) for y in pts_a) = by(j1, o2, xws)
                        y, hy = choose(ey)
                        yd: y in D(n) = auto
                        yws: y in w & s(n) = auto
                        mi3: (y in w & s(n)) == (y in w and y in s(n)) = L.member_inter_iff
                        y1: y in w and y in s(n) = by(auto, mi3, yws)
                        yw: y in w = L.conjD1(y1)
                        u0: all(implies(z in D(n), z in C) for z in pts_a) = up(n)
                        u1: implies(y in D(n), y in C) = u0(y)
                        yc: y in C = by(u1, yd)
                        qq: y in C and y in w = L.conjI(yc, yw)
                        res: any(z in C and z in w for z in pts_a) = by(qq, witness=y)
            every: all(implies(open_in(mtopology(m), w), implies(x in w, any(y in C and y in w for y in pts_a))) for w in polish_sets) = auto
            ic: (x in closure_of(mtopology(m), C)) == (x in topspace(mtopology(m)) and all(implies(open_in(mtopology(m), w), implies(x in w, any(y in C and y in w for y in pts_a))) for w in polish_sets)) = L.in_closure_of
            inc: x in closure_of(mtopology(m), C) = by(auto, ic, xt, every)
    a1: all(implies(x in topspace(mtopology(m)), x in closure_of(mtopology(m), C)) for x in pts_a) = auto
    s1: topspace(mtopology(m)) <= closure_of(mtopology(m), C) = by(L.subsetI, a1)
    s3: closure_of(mtopology(m), C) <= topspace(mtopology(m)) = L.closure_of_subset_topspace
    eq: closure_of(mtopology(m), C) == topspace(mtopology(m)) = by(L.subset_antisym, s3, s1)
    all3: countable(C) and C <= topspace(mtopology(m)) and closure_of(mtopology(m), C) == topspace(mtopology(m)) = by(auto, cC, ct, eq)
    ex4: any(countable(c) and c <= topspace(mtopology(m)) and closure_of(mtopology(m), c) == topspace(mtopology(m)) for c in polish_sets) = by(all3, witness=C)
    return by(L.separable_space_def, ex4)


@theorem(theory="polish_spaces")
def polish_space_mtopology(m: "'a metric"):
    """A complete separable metric space has a Polish topology."""
    given(hc=mcomplete(m), hs=separable_space(mtopology(m)))
    show(polish_space(mtopology(m)))
    both: mcomplete(m) and mtopology(m) == mtopology(m) = by(auto, hc)
    ex: any(mcomplete(k) and mtopology(m) == mtopology(k) for k in metrics) = by(both, witness=m)
    cm: completely_metrizable_space(mtopology(m)) = by(L.completely_metrizable_space_def, ex)
    all2: separable_space(mtopology(m)) and completely_metrizable_space(mtopology(m)) = L.conjI(hs, cm)
    res: polish_space(mtopology(m)) = by(L.polish_space_def, all2)


@theorem(theory="polish_spaces")
def polish_space_euclideanreal():
    """The real line is Polish."""
    show(polish_space(euclideanreal()))
    mt: mtopology(real_euclidean_metric()) == euclideanreal() = L.mtopology_real_euclidean_metric
    hc: mcomplete(real_euclidean_metric()) = L.mcomplete_real_euclidean_metric
    sp: mspace(real_euclidean_metric()) == Set[real].univ = L.mspace_real_euclidean_metric
    s = Fn[nat, "real set"](lambda n: {p for p in real if -real(n) <= p and p <= real(n)})
    for n in nat:
        for p in real:
            if p in s(n):
                pu: p in Set[real].univ = L.member_univ
                pm: p in mspace(real_euclidean_metric()) = by(pu, sp)
        mu: all(implies(p in s(n), p in mspace(real_euclidean_metric())) for p in real) = auto
        sub: s(n) <= mspace(real_euclidean_metric()) = by(L.subsetI, mu)
    subs: all(s(n) <= mspace(real_euclidean_metric()) for n in nat) = auto
    for n in nat:
        ci: compact_in(euclideanreal(), {p for p in real if -real(n) <= p and p <= real(n)}) = L.compact_in_euclideanreal_interval
        cs0: compact_in(euclideanreal(), s(n)) = by(ci)
        cst: (compact_in(subtopology(euclideanreal(), s(n)), s(n))) == (compact_in(euclideanreal(), s(n)) and s(n) <= s(n)) = L.compact_in_subtopology
        r0: s(n) <= s(n) = L.subset_refl
        cs1: compact_in(subtopology(euclideanreal(), s(n)), s(n)) = by(auto, cst, cs0, r0)
        ms: mtopology(submetric(real_euclidean_metric(), s(n))) == subtopology(mtopology(real_euclidean_metric()), s(n)) = L.mtopology_submetric
        ms2: mtopology(submetric(real_euclidean_metric(), s(n))) == subtopology(euclideanreal(), s(n)) = by(ms, mt)
        tps: topspace(mtopology(submetric(real_euclidean_metric(), s(n)))) == mspace(submetric(real_euclidean_metric(), s(n))) = L.topspace_mtopology
        spm: mspace(submetric(real_euclidean_metric(), s(n))) == s(n) & mspace(real_euclidean_metric()) = L.mspace_submetric
        for p in real:
            mi: (p in s(n) & mspace(real_euclidean_metric())) == (p in s(n) and p in mspace(real_euclidean_metric())) = L.member_inter_iff
            pu: p in Set[real].univ = L.member_univ
            u: p in mspace(real_euclidean_metric()) = by(pu, sp)
            iff: (p in s(n) & mspace(real_euclidean_metric())) == (p in s(n)) = by(auto, mi, u)
        same: all((p in s(n) & mspace(real_euclidean_metric())) == (p in s(n)) for p in real) = auto
        inter: s(n) & mspace(real_euclidean_metric()) == s(n) = by(L.member_ext, same)
        full: topspace(mtopology(submetric(real_euclidean_metric(), s(n)))) == s(n) = by(tps, spm, inter)
        cs2: compact_in(mtopology(submetric(real_euclidean_metric(), s(n))), topspace(mtopology(submetric(real_euclidean_metric(), s(n))))) = by(cs1, ms2, full)
        cps: compact_space(mtopology(submetric(real_euclidean_metric(), s(n)))) = by(L.compact_space_def, cs2)
        sep: separable_space(mtopology(submetric(real_euclidean_metric(), s(n)))) = L.compact_space_imp_separable_space(cps)
    seps: all(separable_space(mtopology(submetric(real_euclidean_metric(), s(n)))) for n in nat) = auto
    for p in real:
        if p in mspace(real_euclidean_metric()):
            ar: any(abs(p) <= real(n) for n in nat) = L.real_arch_simple
            n, hn = choose(ar)
            bnd: -real(n) <= p and p <= real(n) = by(auto, L.real_abs_bounds, hn)
            mc: (p in {q for q in real if -real(n) <= q and q <= real(n)}) == (-real(n) <= p and p <= real(n)) = L.member_collect
            ins: p in s(n) = by(auto, mc, bnd)
            res: any(p in s(k) for k in nat) = by(ins, witness=n)
    cov: all(implies(p in mspace(real_euclidean_metric()), any(p in s(n) for n in nat)) for p in real) = auto
    hsep: separable_space(mtopology(real_euclidean_metric())) = L.polish_separable_cover(subs, seps, cov)
    ps: polish_space(mtopology(real_euclidean_metric())) = L.polish_space_mtopology(hc, hsep)
    res: polish_space(euclideanreal()) = by(ps, mt)


@theorem(theory="polish_spaces")
def polish_space_closed_subset(top: "'a topology", s: Set[a]):
    """A closed subset of a Polish space is Polish."""
    given(hp=polish_space(top), hc=closed_in(top, s))
    show(polish_space(subtopology(top, s)))
    d: separable_space(top) and completely_metrizable_space(top) = by(L.polish_space_def, hp)
    sep: separable_space(top) = L.conjD1(d)
    cm: completely_metrizable_space(top) = L.conjD2(d)
    ex: any(mcomplete(k) and top == mtopology(k) for k in metrics) = by(L.completely_metrizable_space_def, cm)
    m, hm = choose(ex)
    mc: mcomplete(m) = auto
    te: top == mtopology(m) = auto
    cl: closed_in(mtopology(m), s) = by(hc, te)
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    cd: s <= topspace(mtopology(m)) and open_in(mtopology(m), topspace(mtopology(m)) - s) = by(L.closed_in_def, cl)
    ss0: s <= topspace(mtopology(m)) = L.conjD1(cd)
    ss: s <= mspace(m) = by(ss0, tp)
    eq: mcomplete(submetric(m, s)) == closed_in(mtopology(m), s) = L.mcomplete_submetric(mc, ss)
    mcs: mcomplete(submetric(m, s)) = by(eq, cl)
    sm: separable_space(mtopology(m)) = by(sep, te)
    ssm: separable_space(mtopology(submetric(m, s))) = L.separable_space_submetric(sm)
    ps: polish_space(mtopology(submetric(m, s))) = L.polish_space_mtopology(mcs, ssm)
    mt: mtopology(submetric(m, s)) == subtopology(mtopology(m), s) = L.mtopology_submetric
    mt2: mtopology(submetric(m, s)) == subtopology(top, s) = by(mt, te)
    res: polish_space(subtopology(top, s)) = by(ps, mt2)


@theorem(theory="polish_spaces")
def polish_compact_imp_mcomplete(m: "'a metric"):
    """A compact metric space is complete."""
    given(h=compact_space(mtopology(m)))
    show(mcomplete(m))
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    cs: compact_in(mtopology(m), topspace(mtopology(m))) = by(L.compact_space_def, h)
    cs2: compact_in(mtopology(m), mspace(m)) = by(cs, tp)
    sq: seq_compact_in(mtopology(m), mspace(m)) = L.compact_in_imp_seq_compact_in(cs2)
    d: mspace(m) <= topspace(mtopology(m)) and all(implies(all(u(n) in mspace(m) for n in nat), any(any(l in mspace(m) and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps) for l in pts_a)) for u in pt_seqs) = by(L.seq_compact_in_def, sq)
    sqa: all(implies(all(u(n) in mspace(m) for n in nat), any(any(l in mspace(m) and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps) for l in pts_a)) for u in pt_seqs) = L.conjD2(d)
    for u in pt_seqs:
        if mcauchy(m, u):
            cu: mcauchy(m, u) = auto
            cp: all(u(n) in mspace(m) for n in nat) and all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(m, Pair(u(i), u(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real) = by(L.polish_mcauchy_parts, cu)
            um: all(u(n) in mspace(m) for n in nat) = L.conjD1(cp)
            s1: implies(all(u(n) in mspace(m) for n in nat), any(any(l in mspace(m) and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps) for l in pts_a)) = sqa(u)
            exl: any(any(l in mspace(m) and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps) for l in pts_a) = by(s1, um)
            l, hl = choose(exl)
            exr: any(l in mspace(m) and all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) and limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) for r in nat_maps) = auto
            r, hr = choose(exr)
            mono: all(implies(i < j, r(i) < r(j)) for i in nat for j in nat) = auto
            lim: limitin(mtopology(m), lambda n: u(r(n)), l, sequentially) = auto
            full: limitin(mtopology(m), u, l, sequentially) = L.mcauchy_convergent_subsequence(cu, mono, lim)
            res: any(limitin(mtopology(m), u, x, sequentially) for x in pts_a) = by(full, witness=l)
    al: all(implies(mcauchy(m, u), any(limitin(mtopology(m), u, x, sequentially) for x in pts_a)) for u in pt_seqs) = auto
    return by(L.mcomplete_def, al)


@theorem(theory="polish_spaces")
def polish_space_compact(m: "'a metric"):
    """A compact metric space is Polish."""
    given(h=compact_space(mtopology(m)))
    show(polish_space(mtopology(m)))
    hc: mcomplete(m) = L.polish_compact_imp_mcomplete(h)
    hs: separable_space(mtopology(m)) = L.compact_space_imp_separable_space(h)
    res: polish_space(mtopology(m)) = L.polish_space_mtopology(hc, hs)


@theorem(theory="polish_spaces")
def polish_pullback_opens(m: "'a metric", k: "'b metric", top: "'a topology", top2: "'b topology", f: Fn[a, b], g: Fn[b, a]):
    """A metric carried over by a homeomorphism has the open sets of the image space."""
    given(te=top == mtopology(m), tt=topspace(top) == mspace(m), ksp=mspace(k) == topspace(top2), kv=all(all(mdist(k, Pair(y, z)) == mdist(m, Pair(g(y), g(z))) for z in pts_b) for y in pts_b), into=all(implies(x in topspace(top), f(x) in topspace(top2)) for x in pts_a), fpre=all(implies(open_in(top2, w), open_in(top, {x for x in pts_a if x in topspace(top) and f(x) in w})) for w in polish_sets_b), ginto=all(implies(y in topspace(top2), g(y) in topspace(top)) for y in pts_b), gpre=all(implies(open_in(top, w), open_in(top2, {y for y in pts_b if y in topspace(top2) and g(y) in w})) for w in polish_sets), fg=all(implies(y in topspace(top2), f(g(y)) == y) for y in pts_b), gf=all(implies(x in topspace(top), g(f(x)) == x) for x in pts_a))
    show(all(open_in(mtopology(k), U) == open_in(top2, U) for U in polish_sets_b))
    for U in polish_sets_b:
        okU: open_in(mtopology(k), U) == (U <= mspace(k) and all(implies(y in U, any(0 < r and mball(k, Pair(y, r)) <= U for r in real)) for y in pts_b)) = L.open_in_mtopology
        if open_in(top2, U):
            ou: open_in(top2, U) = auto
            us: U <= topspace(top2) = L.open_in_subset(ou)
            usk: U <= mspace(k) = by(us, ksp)
            for y in pts_b:
                if y in U:
                    yu: y in U = auto
                    yt: y in topspace(top2) = by(L.subsetE, us, yu)
                    W = {x for x in pts_a if x in topspace(top) and f(x) in U}
                    ip: implies(open_in(top2, U), open_in(top, {x for x in pts_a if x in topspace(top) and f(x) in U})) = fpre(U)
                    ow: open_in(top, W) = by(ip, ou)
                    owm: open_in(mtopology(m), W) = by(ow, te)
                    om: W <= mspace(m) and all(implies(x in W, any(0 < r and mball(m, Pair(x, r)) <= W for r in real)) for x in pts_a) = by(L.open_in_mtopology, owm)
                    om2: all(implies(x in W, any(0 < r and mball(m, Pair(x, r)) <= W for r in real)) for x in pts_a) = L.conjD2(om)
                    for x in pts_a:
                        mw: (x in W) == (x in topspace(top) and f(x) in U) = L.member_collect
                    i1: implies(y in topspace(top2), g(y) in topspace(top)) = ginto(y)
                    gy: g(y) in topspace(top) = by(i1, yt)
                    fgy: f(g(y)) == y = by(fg, yt)
                    fgu: f(g(y)) in U = by(yu, fgy)
                    gw: g(y) in W = by(auto, mw, gy, fgu)
                    ib: implies(g(y) in W, any(0 < r and mball(m, Pair(g(y), r)) <= W for r in real)) = om2(g(y))
                    ex: any(0 < r and mball(m, Pair(g(y), r)) <= W for r in real) = by(ib, gw)
                    r, hr = choose(ex)
                    r0: 0 < r = auto
                    rb: mball(m, Pair(g(y), r)) <= W = auto
                    for z in pts_b:
                        if z in mball(k, Pair(y, r)):
                            zb: z in mball(k, Pair(y, r)) = auto
                            ibk: (z in mball(k, Pair(y, r))) == (y in mspace(k) and z in mspace(k) and mdist(k, Pair(y, z)) < r) = L.in_mball
                            zd: y in mspace(k) and z in mspace(k) and mdist(k, Pair(y, z)) < r = by(auto, ibk, zb)
                            zk: z in mspace(k) = by(blast, zd)
                            zt: z in topspace(top2) = by(zk, ksp)
                            dk: mdist(k, Pair(y, z)) < r = by(blast, zd)
                            w1: mdist(k, Pair(y, z)) == mdist(m, Pair(g(y), g(z))) = by(kv)
                            dm: mdist(m, Pair(g(y), g(z))) < r = linarith(dk, w1)
                            j1: implies(y in topspace(top2), g(y) in topspace(top)) = ginto(y)
                            j2: implies(z in topspace(top2), g(z) in topspace(top)) = ginto(z)
                            gz: g(z) in topspace(top) = by(j2, zt)
                            gym: g(y) in mspace(m) = by(gy, tt)
                            gzm: g(z) in mspace(m) = by(gz, tt)
                            ibm: (g(z) in mball(m, Pair(g(y), r))) == (g(y) in mspace(m) and g(z) in mspace(m) and mdist(m, Pair(g(y), g(z))) < r) = L.in_mball
                            gzb: g(z) in mball(m, Pair(g(y), r)) = by(auto, ibm, gym, gzm, dm)
                            gzw: g(z) in W = by(L.subsetE, rb, gzb)
                            wz: g(z) in topspace(top) and f(g(z)) in U = by(auto, mw, gzw)
                            fu: f(g(z)) in U = L.conjD2(wz)
                            fgz: f(g(z)) == z = by(fg, zt)
                            zu: z in U = by(fu, fgz)
                    s0: all(implies(z in mball(k, Pair(y, r)), z in U) for z in pts_b) = auto
                    bs: mball(k, Pair(y, r)) <= U = by(L.subsetI, s0)
                    both: 0 < r and mball(k, Pair(y, r)) <= U = L.conjI(r0, bs)
                    res: any(0 < c and mball(k, Pair(y, c)) <= U for c in real) = by(both, witness=r)
            balls: all(implies(y in U, any(0 < r and mball(k, Pair(y, r)) <= U for r in real)) for y in pts_b) = auto
            ok: open_in(mtopology(k), U) = by(auto, okU, usk, balls)
        if open_in(mtopology(k), U):
            ok0: open_in(mtopology(k), U) = auto
            d: U <= mspace(k) and all(implies(y in U, any(0 < r and mball(k, Pair(y, r)) <= U for r in real)) for y in pts_b) = by(auto, okU, ok0)
            usk: U <= mspace(k) = L.conjD1(d)
            balls: all(implies(y in U, any(0 < r and mball(k, Pair(y, r)) <= U for r in real)) for y in pts_b) = L.conjD2(d)
            us: U <= topspace(top2) = by(usk, ksp)
            F = {w for w in polish_sets_b if open_in(top2, w) and w <= U}
            for w in polish_sets_b:
                mf: (w in F) == (open_in(top2, w) and w <= U) = L.member_collect
            for w in polish_sets_b:
                if w in F:
                    wf: w in F = auto
                    a1: open_in(top2, w) and w <= U = by(auto, mf, wf)
                    ow: open_in(top2, w) = L.conjD1(a1)
            allo: all(implies(w in F, open_in(top2, w)) for w in polish_sets_b) = auto
            oU: open_in(top2, Union(F)) = L.open_in_Union(allo)
            for y in pts_b:
                if y in U:
                    yu: y in U = auto
                    yt: y in topspace(top2) = by(L.subsetE, us, yu)
                    ib0: implies(y in U, any(0 < r and mball(k, Pair(y, r)) <= U for r in real)) = balls(y)
                    ex: any(0 < r and mball(k, Pair(y, r)) <= U for r in real) = by(ib0, yu)
                    r, hr = choose(ex)
                    r0: 0 < r = auto
                    rb: mball(k, Pair(y, r)) <= U = auto
                    i1: implies(y in topspace(top2), g(y) in topspace(top)) = ginto(y)
                    gy: g(y) in topspace(top) = by(i1, yt)
                    gym: g(y) in mspace(m) = by(gy, tt)
                    B = mball(m, Pair(g(y), r))
                    om: open_in(mtopology(m), mball(m, Pair(g(y), r))) = L.open_in_mball
                    omt: open_in(top, mball(m, Pair(g(y), r))) = by(om, te)
                    ip: implies(open_in(top, mball(m, Pair(g(y), r))), open_in(top2, {z for z in pts_b if z in topspace(top2) and g(z) in mball(m, Pair(g(y), r))})) = gpre(mball(m, Pair(g(y), r)))
                    W = {z for z in pts_b if z in topspace(top2) and g(z) in mball(m, Pair(g(y), r))}
                    ow: open_in(top2, W) = by(ip, omt)
                    for z in pts_b:
                        mw: (z in W) == (z in topspace(top2) and g(z) in mball(m, Pair(g(y), r))) = L.member_collect
                    cin: g(y) in mball(m, Pair(g(y), r)) = L.polish_centre_in_mball(gym, r0)
                    yw: y in W = by(auto, mw, yt, cin)
                    for z in pts_b:
                        if z in W:
                            zw: z in W = auto
                            a1: z in topspace(top2) and g(z) in mball(m, Pair(g(y), r)) = by(auto, mw, zw)
                            zt: z in topspace(top2) = L.conjD1(a1)
                            gzb: g(z) in mball(m, Pair(g(y), r)) = L.conjD2(a1)
                            ibm: (g(z) in mball(m, Pair(g(y), r))) == (g(y) in mspace(m) and g(z) in mspace(m) and mdist(m, Pair(g(y), g(z))) < r) = L.in_mball
                            a2: g(y) in mspace(m) and g(z) in mspace(m) and mdist(m, Pair(g(y), g(z))) < r = by(auto, ibm, gzb)
                            dm: mdist(m, Pair(g(y), g(z))) < r = by(blast, a2)
                            w1: mdist(k, Pair(y, z)) == mdist(m, Pair(g(y), g(z))) = by(kv)
                            dk: mdist(k, Pair(y, z)) < r = linarith(dm, w1)
                            yk: y in mspace(k) = by(yt, ksp)
                            zk: z in mspace(k) = by(zt, ksp)
                            ibk: (z in mball(k, Pair(y, r))) == (y in mspace(k) and z in mspace(k) and mdist(k, Pair(y, z)) < r) = L.in_mball
                            zb: z in mball(k, Pair(y, r)) = by(auto, ibk, yk, zk, dk)
                            zu: z in U = by(L.subsetE, rb, zb)
                    s0: all(implies(z in W, z in U) for z in pts_b) = auto
                    wu: W <= U = by(L.subsetI, s0)
                    mfw: (W in F) == (open_in(top2, W) and W <= U) = L.member_collect
                    wf: W in F = by(auto, mfw, ow, wu)
                    both: y in W and W in F = L.conjI(yw, wf)
                    in1: any(y in t and t in F for t in polish_sets_b) = by(both, witness=W)
                    yU: y in Union(F) = by(L.member_Union, in1)
            s1: all(implies(y in U, y in Union(F)) for y in pts_b) = auto
            u1: U <= Union(F) = by(L.subsetI, s1)
            for y in pts_b:
                if y in Union(F):
                    yuf: y in Union(F) = auto
                    ex: any(y in t and t in F for t in polish_sets_b) = by(L.member_Union, yuf)
                    t, ht = choose(ex)
                    yt1: y in t = auto
                    tf: t in F = auto
                    a1: open_in(top2, t) and t <= U = by(auto, mf, tf)
                    tu: t <= U = L.conjD2(a1)
                    yu: y in U = by(L.subsetE, tu, yt1)
            s2: all(implies(y in Union(F), y in U) for y in pts_b) = auto
            u2: Union(F) <= U = by(L.subsetI, s2)
            eq: Union(F) == U = by(L.subset_antisym, u2, u1)
            ok2: open_in(top2, U) = by(oU, eq)
        iff: open_in(mtopology(k), U) == open_in(top2, U) = auto
    return auto


@theorem(theory="polish_spaces")
def polish_separable_image(top: "'a topology", top2: "'b topology", f: Fn[a, b]):
    """A continuous image of a separable space is separable."""
    given(hs=separable_space(top), cf=continuous_map(top, top2, f), sur=all(implies(y in topspace(top2), any(x in topspace(top) and f(x) == y for x in pts_a)) for y in pts_b))
    show(separable_space(top2))
    d: any(countable(c) and c <= topspace(top) and closure_of(top, c) == topspace(top) for c in polish_sets) = by(L.separable_space_def, hs)
    C, hC = choose(d)
    cC: countable(C) = auto
    csub: C <= topspace(top) = auto
    dense: closure_of(top, C) == topspace(top) = auto
    cm: all(implies(x in topspace(top), f(x) in topspace(top2)) for x in pts_a) and all(implies(open_in(top2, w), open_in(top, {x for x in pts_a if x in topspace(top) and f(x) in w})) for w in polish_sets_b) = by(L.continuous_map_def, cf)
    into: all(implies(x in topspace(top), f(x) in topspace(top2)) for x in pts_a) = L.conjD1(cm)
    pre: all(implies(open_in(top2, w), open_in(top, {x for x in pts_a if x in topspace(top) and f(x) in w})) for w in polish_sets_b) = L.conjD2(cm)
    E2 = image(f, C)
    cE: countable(E2) = L.countable_image(cC)
    for y in pts_b:
        if y in E2:
            im: (y in image(f, C)) == any(y == f(x) and x in C for x in pts_a) = L.in_image
            ye: y in E2 = auto
            ex: any(y == f(x) and x in C for x in pts_a) = by(auto, im, ye)
            x, hx = choose(ex)
            xc: x in C = auto
            xt: x in topspace(top) = by(L.subsetE, csub, xc)
            i: implies(x in topspace(top), f(x) in topspace(top2)) = into(x)
            fx: f(x) in topspace(top2) = by(i, xt)
            yt: y in topspace(top2) = by(auto, fx, hx)
    ct0: all(implies(y in E2, y in topspace(top2)) for y in pts_b) = auto
    ct: E2 <= topspace(top2) = by(L.subsetI, ct0)
    for y in pts_b:
        if y in topspace(top2):
            yt: y in topspace(top2) = auto
            for w in polish_sets_b:
                if open_in(top2, w):
                    if y in w:
                        ow: open_in(top2, w) = auto
                        yw: y in w = auto
                        i0: implies(y in topspace(top2), any(x in topspace(top) and f(x) == y for x in pts_a)) = sur(y)
                        ex: any(x in topspace(top) and f(x) == y for x in pts_a) = by(i0, yt)
                        x, hx = choose(ex)
                        xt: x in topspace(top) = auto
                        fxy: f(x) == y = auto
                        fw: f(x) in w = by(yw, fxy)
                        V = {z for z in pts_a if z in topspace(top) and f(z) in w}
                        ip: implies(open_in(top2, w), open_in(top, {z for z in pts_a if z in topspace(top) and f(z) in w})) = pre(w)
                        ov: open_in(top, V) = by(ip, ow)
                        for z in pts_a:
                            mv: (z in V) == (z in topspace(top) and f(z) in w) = L.member_collect
                        xv: x in V = by(auto, mv, xt, fw)
                        xc: x in closure_of(top, C) = by(dense, xt)
                        ic: (x in closure_of(top, C)) == (x in topspace(top) and all(implies(open_in(top, t), implies(x in t, any(z in C and z in t for z in pts_a))) for t in polish_sets)) = L.in_closure_of
                        d2: x in topspace(top) and all(implies(open_in(top, t), implies(x in t, any(z in C and z in t for z in pts_a))) for t in polish_sets) = by(auto, ic, xc)
                        d3: all(implies(open_in(top, t), implies(x in t, any(z in C and z in t for z in pts_a))) for t in polish_sets) = L.conjD2(d2)
                        j: implies(open_in(top, V), implies(x in V, any(z in C and z in V for z in pts_a))) = d3(V)
                        ez: any(z in C and z in V for z in pts_a) = by(j, ov, xv)
                        z, hz = choose(ez)
                        zc: z in C = auto
                        zv: z in V = auto
                        z1: z in topspace(top) and f(z) in w = by(auto, mv, zv)
                        zw: f(z) in w = L.conjD2(z1)
                        im: (f(z) in image(f, C)) == any(f(z) == f(q) and q in C for q in pts_a) = L.in_image
                        q0: f(z) == f(z) and z in C = by(auto, zc)
                        ex2: any(f(z) == f(q) and q in C for q in pts_a) = by(q0, witness=z)
                        inE: f(z) in E2 = by(auto, im, ex2)
                        qq: f(z) in E2 and f(z) in w = L.conjI(inE, zw)
                        res: any(p in E2 and p in w for p in pts_b) = by(qq, witness=f(z))
            every: all(implies(open_in(top2, w), implies(y in w, any(p in E2 and p in w for p in pts_b))) for w in polish_sets_b) = auto
            ic: (y in closure_of(top2, E2)) == (y in topspace(top2) and all(implies(open_in(top2, w), implies(y in w, any(p in E2 and p in w for p in pts_b))) for w in polish_sets_b)) = L.in_closure_of
            inc: y in closure_of(top2, E2) = by(auto, ic, yt, every)
    a1: all(implies(y in topspace(top2), y in closure_of(top2, E2)) for y in pts_b) = auto
    s1: topspace(top2) <= closure_of(top2, E2) = by(L.subsetI, a1)
    s3: closure_of(top2, E2) <= topspace(top2) = L.closure_of_subset_topspace
    eq: closure_of(top2, E2) == topspace(top2) = by(L.subset_antisym, s3, s1)
    all3: countable(E2) and E2 <= topspace(top2) and closure_of(top2, E2) == topspace(top2) = by(auto, cE, ct, eq)
    ex4: any(countable(c) and c <= topspace(top2) and closure_of(top2, c) == topspace(top2) for c in polish_sets_b) = by(all3, witness=E2)
    return by(L.separable_space_def, ex4)


@theorem(theory="polish_spaces")
def polish_space_homeomorphic_image(top: "'a topology", top2: "'b topology", f: Fn[a, b], g: Fn[b, a]):
    """A space homeomorphic to a Polish space is Polish."""
    given(hp=polish_space(top), hm=homeomorphic_maps(top, top2, f, g))
    show(polish_space(top2))
    d0: separable_space(top) and completely_metrizable_space(top) = by(L.polish_space_def, hp)
    sep: separable_space(top) = L.conjD1(d0)
    cm: completely_metrizable_space(top) = L.conjD2(d0)
    ex: any(mcomplete(k) and top == mtopology(k) for k in metrics) = by(L.completely_metrizable_space_def, cm)
    m, hm2 = choose(ex)
    mc: mcomplete(m) = auto
    te: top == mtopology(m) = auto
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    tt: topspace(top) == mspace(m) = by(tp, te)
    hd: continuous_map(top, top2, f) and continuous_map(top2, top, g) and all(implies(x in topspace(top), g(f(x)) == x) for x in pts_a) and all(implies(y in topspace(top2), f(g(y)) == y) for y in pts_b) = by(L.homeomorphic_maps_def, hm)
    cf: continuous_map(top, top2, f) = by(blast, hd)
    cg: continuous_map(top2, top, g) = by(blast, hd)
    gf: all(implies(x in topspace(top), g(f(x)) == x) for x in pts_a) = by(blast, hd)
    fg: all(implies(y in topspace(top2), f(g(y)) == y) for y in pts_b) = by(blast, hd)
    fm: all(implies(x in topspace(top), f(x) in topspace(top2)) for x in pts_a) and all(implies(open_in(top2, w), open_in(top, {x for x in pts_a if x in topspace(top) and f(x) in w})) for w in polish_sets_b) = by(L.continuous_map_def, cf)
    into: all(implies(x in topspace(top), f(x) in topspace(top2)) for x in pts_a) = L.conjD1(fm)
    fpre: all(implies(open_in(top2, w), open_in(top, {x for x in pts_a if x in topspace(top) and f(x) in w})) for w in polish_sets_b) = L.conjD2(fm)
    gm: all(implies(y in topspace(top2), g(y) in topspace(top)) for y in pts_b) and all(implies(open_in(top, w), open_in(top2, {y for y in pts_b if y in topspace(top2) and g(y) in w})) for w in polish_sets) = by(L.continuous_map_def, cg)
    ginto: all(implies(y in topspace(top2), g(y) in topspace(top)) for y in pts_b) = L.conjD1(gm)
    gpre: all(implies(open_in(top, w), open_in(top2, {y for y in pts_b if y in topspace(top2) and g(y) in w})) for w in polish_sets) = L.conjD2(gm)
    for y in pts_b:
        if y in topspace(top2):
            yt0: y in topspace(top2) = auto
            gy0: g(y) in topspace(top) = by(ginto, yt0)
            gy: g(y) in mspace(m) = by(gy0, tt)
    gmem: all(implies(y in topspace(top2), g(y) in mspace(m)) for y in pts_b) = auto
    for y in pts_b:
        if y in topspace(top2):
            yt: y in topspace(top2) = auto
            fgy: f(g(y)) == y = by(fg, yt)
    fgm: all(implies(y in topspace(top2), f(g(y)) == y) for y in pts_b) = auto
    d2 = Fn["('b, 'b) prod", real](lambda q: mdist(m, Pair(g(pair_fst(q)), g(pair_snd(q)))))
    for y in pts_b:
        for z in pts_b:
            e1: pair_fst(Pair(y, z)) == y = L.pair_fst_def_1
            e2: pair_snd(Pair(y, z)) == z = L.pair_snd_def_1
            val: d2(Pair(y, z)) == mdist(m, Pair(g(y), g(z))) = by(e1, e2)
    vals: all(all(d2(Pair(y, z)) == mdist(m, Pair(g(y), g(z))) for z in pts_b) for y in pts_b) = auto
    S = topspace(top2)
    for y in pts_b:
        for z in pts_b:
            if y in S and z in S:
                ys: y in S = auto
                zs: z in S = auto
                g1: g(y) in mspace(m) = by(gmem, ys)
                g2: g(z) in mspace(m) = by(gmem, zs)
                nn: 0 <= mdist(m, Pair(g(y), g(z))) = L.mdist_pos_le(g1, g2)
                v: d2(Pair(y, z)) == mdist(m, Pair(g(y), g(z))) = by(vals)
                r1: 0 <= d2(Pair(y, z)) = linarith(nn, v)
    p1: all(all(implies(y in S and z in S, 0 <= d2(Pair(y, z))) for z in pts_b) for y in pts_b) = auto
    for y in pts_b:
        for z in pts_b:
            if y in S and z in S:
                ys: y in S = auto
                zs: z in S = auto
                g1: g(y) in mspace(m) = by(gmem, ys)
                g2: g(z) in mspace(m) = by(gmem, zs)
                v: d2(Pair(y, z)) == mdist(m, Pair(g(y), g(z))) = by(vals)
                e0: (mdist(m, Pair(g(y), g(z))) == 0) == (g(y) == g(z)) = L.mdist_eq_0(g1, g2)
                if g(y) == g(z):
                    q: g(y) == g(z) = auto
                    f1: f(g(y)) == y = by(fgm, ys)
                    f2: f(g(z)) == z = by(fgm, zs)
                    yz: y == z = by(auto, q, f1, f2)
                inj: (g(y) == g(z)) == (y == z) = by(auto)
                r2: (d2(Pair(y, z)) == 0) == (y == z) = by(auto, v, e0, inj)
    p2: all(all(implies(y in S and z in S, (d2(Pair(y, z)) == 0) == (y == z)) for z in pts_b) for y in pts_b) = auto
    for y in pts_b:
        for z in pts_b:
            if y in S and z in S:
                ys: y in S = auto
                zs: z in S = auto
                g1: g(y) in mspace(m) = by(gmem, ys)
                g2: g(z) in mspace(m) = by(gmem, zs)
                sy: mdist(m, Pair(g(y), g(z))) == mdist(m, Pair(g(z), g(y))) = L.mdist_sym(g1, g2)
                v1: d2(Pair(y, z)) == mdist(m, Pair(g(y), g(z))) = by(vals)
                v2: d2(Pair(z, y)) == mdist(m, Pair(g(z), g(y))) = by(vals)
                r3: d2(Pair(y, z)) == d2(Pair(z, y)) = by(auto, v1, v2, sy)
    p3: all(all(implies(y in S and z in S, d2(Pair(y, z)) == d2(Pair(z, y))) for z in pts_b) for y in pts_b) = auto
    for x in pts_b:
        for y in pts_b:
            for z in pts_b:
                if x in S and y in S and z in S:
                    xs: x in S = auto
                    ys: y in S = auto
                    zs: z in S = auto
                    g0: g(x) in mspace(m) = by(gmem, xs)
                    g1: g(y) in mspace(m) = by(gmem, ys)
                    g2: g(z) in mspace(m) = by(gmem, zs)
                    tr: mdist(m, Pair(g(x), g(z))) <= mdist(m, Pair(g(x), g(y))) + mdist(m, Pair(g(y), g(z))) = L.mdist_triangle(g0, g1, g2)
                    v1: d2(Pair(x, z)) == mdist(m, Pair(g(x), g(z))) = by(vals)
                    v2: d2(Pair(x, y)) == mdist(m, Pair(g(x), g(y))) = by(vals)
                    v3: d2(Pair(y, z)) == mdist(m, Pair(g(y), g(z))) = by(vals)
                    r4: d2(Pair(x, z)) <= d2(Pair(x, y)) + d2(Pair(y, z)) = linarith(tr, v1, v2, v3)
    p4: all(all(all(implies(x in S and y in S and z in S, d2(Pair(x, z)) <= d2(Pair(x, y)) + d2(Pair(y, z))) for z in pts_b) for y in pts_b) for x in pts_b) = auto
    ms: is_metric_space(Pair(S, d2)) = by(L.is_metric_space_def_1, p1, p2, p3, p4)
    k = mk_metric(Pair(S, d2))
    ksp: mspace(k) == S = L.mspace_mk_metric(ms)
    kd: mdist(k) == d2 = L.mdist_mk_metric(ms)
    for y in pts_b:
        for z in pts_b:
            k1: mdist(k, Pair(y, z)) == d2(Pair(y, z)) = by(kd)
            w1: d2(Pair(y, z)) == mdist(m, Pair(g(y), g(z))) = by(vals)
            k2: mdist(k, Pair(y, z)) == mdist(m, Pair(g(y), g(z))) = by(k1, w1)
    kv: all(all(mdist(k, Pair(y, z)) == mdist(m, Pair(g(y), g(z))) for z in pts_b) for y in pts_b) = auto
    open_eq: all(open_in(mtopology(k), U) == open_in(top2, U) for U in polish_sets_b) = L.polish_pullback_opens(te, tt, ksp, kv, into, fpre, ginto, gpre, fgm, gf)
    teq: mtopology(k) == top2 = by(L.topology_eq, open_eq)
    for v in pt_seqs_b:
        if mcauchy(k, v):
            cv: mcauchy(k, v) = auto
            cp: all(v(n) in mspace(k) for n in nat) and all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(k, Pair(v(i), v(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real) = by(L.polish_mcauchy_parts, cv)
            vk: all(v(n) in mspace(k) for n in nat) = L.conjD1(cp)
            cc: all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(k, Pair(v(i), v(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real) = L.conjD2(cp)
            for n in nat:
                v1: v(n) in mspace(k) = vk(n)
                v2: v(n) in S = by(v1, ksp)
                v3: g(v(n)) in mspace(m) = by(gmem, v2)
            vs: all(v(n) in S for n in nat) = by(auto, vk, ksp)
            gv: all(g(v(n)) in mspace(m) for n in nat) = auto
            for e in real:
                if 0 < e:
                    e0: 0 < e = auto
                    i0: implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(k, Pair(v(i), v(j))) < e)) for i in nat for j in nat) for N in nat)) = cc(e)
                    exN: any(all(implies(N <= i, implies(N <= j, mdist(k, Pair(v(i), v(j))) < e)) for i in nat for j in nat) for N in nat) = by(i0, e0)
                    N, hN = choose(exN)
                    for i in nat:
                        for j in nat:
                            if N <= i and N <= j:
                                li: N <= i = auto
                                lj: N <= j = auto
                                h1: implies(N <= i, implies(N <= j, mdist(k, Pair(v(i), v(j))) < e)) = hN(i, j)
                                h2: mdist(k, Pair(v(i), v(j))) < e = by(h1, li, lj)
                                w: mdist(k, Pair(v(i), v(j))) == mdist(m, Pair(g(v(i)), g(v(j)))) = by(kv)
                                h3: mdist(m, Pair(g(v(i)), g(v(j)))) < e = linarith(h2, w)
                    res: any(all(implies(N <= i, implies(N <= j, mdist(m, Pair(g(v(i)), g(v(j)))) < e)) for i in nat for j in nat) for N in nat) = by(auto, witness=N)
            gc: all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(m, Pair(g(v(i)), g(v(j)))) < e)) for i in nat for j in nat) for N in nat)) for e in real) = auto
            gcau: mcauchy(m, lambda n: g(v(n))) = by(L.mcauchy_def, gv, gc)
            cmm: all(implies(mcauchy(m, q), any(limitin(mtopology(m), q, l, sequentially) for l in pts_a)) for q in pt_seqs) = by(L.mcomplete_def, mc)
            ia: implies(mcauchy(m, lambda n: g(v(n))), any(limitin(mtopology(m), lambda n: g(v(n)), l, sequentially) for l in pts_a)) = cmm(lambda n: g(v(n)))
            lex: any(limitin(mtopology(m), lambda n: g(v(n)), l, sequentially) for l in pts_a) = by(ia, gcau)
            l, hl = choose(lex)
            lm: l in mspace(m) and all(implies(0 < e, any(all(implies(N <= n, g(v(n)) in mspace(m) and mdist(m, Pair(g(v(n)), l)) < e) for n in nat) for N in nat)) for e in real) = by(L.polish_limitin_seq, hl)
            l1: l in mspace(m) = L.conjD1(lm)
            l2: all(implies(0 < e, any(all(implies(N <= n, g(v(n)) in mspace(m) and mdist(m, Pair(g(v(n)), l)) < e) for n in nat) for N in nat)) for e in real) = L.conjD2(lm)
            lt: l in topspace(top) = by(l1, tt)
            ifl: implies(l in topspace(top), f(l) in topspace(top2)) = into(l)
            fl: f(l) in S = by(ifl, lt)
            gfl: g(f(l)) == l = by(gf, lt)
            flk: f(l) in mspace(k) = by(fl, ksp)
            for e in real:
                if 0 < e:
                    e0: 0 < e = auto
                    i0: implies(0 < e, any(all(implies(N <= n, g(v(n)) in mspace(m) and mdist(m, Pair(g(v(n)), l)) < e) for n in nat) for N in nat)) = l2(e)
                    exN: any(all(implies(N <= n, g(v(n)) in mspace(m) and mdist(m, Pair(g(v(n)), l)) < e) for n in nat) for N in nat) = by(i0, e0)
                    N, hN = choose(exN)
                    for n in nat:
                        if N <= n:
                            ln: N <= n = auto
                            h1: implies(N <= n, g(v(n)) in mspace(m) and mdist(m, Pair(g(v(n)), l)) < e) = hN(n)
                            h2: g(v(n)) in mspace(m) and mdist(m, Pair(g(v(n)), l)) < e = by(h1, ln)
                            h3: mdist(m, Pair(g(v(n)), l)) < e = L.conjD2(h2)
                            w: mdist(k, Pair(v(n), f(l))) == mdist(m, Pair(g(v(n)), g(f(l)))) = by(kv)
                            w2: mdist(m, Pair(g(v(n)), g(f(l)))) == mdist(m, Pair(g(v(n)), l)) = by(gfl)
                            h4: mdist(k, Pair(v(n), f(l))) < e = linarith(h3, w, w2)
                            vn: v(n) in mspace(k) = vk(n)
                            h5: v(n) in mspace(k) and mdist(k, Pair(v(n), f(l))) < e = L.conjI(vn, h4)
                    res: any(all(implies(N <= n, v(n) in mspace(k) and mdist(k, Pair(v(n), f(l))) < e) for n in nat) for N in nat) = by(auto, witness=N)
            lim2: all(implies(0 < e, any(all(implies(N <= n, v(n) in mspace(k) and mdist(k, Pair(v(n), f(l))) < e) for n in nat) for N in nat)) for e in real) = auto
            ls: limitin(mtopology(k), v, f(l), sequentially) == (f(l) in mspace(k) and all(implies(0 < e, any(all(implies(N <= n, v(n) in mspace(k) and mdist(k, Pair(v(n), f(l))) < e) for n in nat) for N in nat)) for e in real)) = L.polish_limitin_seq
            lim: limitin(mtopology(k), v, f(l), sequentially) = by(auto, ls, flk, lim2)
            found: any(limitin(mtopology(k), v, q, sequentially) for q in pts_b) = by(lim, witness=f(l))
    al: all(implies(mcauchy(k, v), any(limitin(mtopology(k), v, q, sequentially) for q in pts_b)) for v in pt_seqs_b) = auto
    kc: mcomplete(k) = by(L.mcomplete_def, al)
    for y in pts_b:
        if y in topspace(top2):
            yt: y in topspace(top2) = auto
            i1: implies(y in topspace(top2), g(y) in topspace(top)) = ginto(y)
            gy: g(y) in topspace(top) = by(i1, yt)
            fy: f(g(y)) == y = by(fg, yt)
            both: g(y) in topspace(top) and f(g(y)) == y = L.conjI(gy, fy)
            res: any(x in topspace(top) and f(x) == y for x in pts_a) = by(both, witness=g(y))
    sur: all(implies(y in topspace(top2), any(x in topspace(top) and f(x) == y for x in pts_a)) for y in pts_b) = auto
    s2: separable_space(top2) = L.polish_separable_image(sep, cf, sur)
    s3: separable_space(mtopology(k)) = by(s2, teq)
    ps: polish_space(mtopology(k)) = L.polish_space_mtopology(kc, s3)
    res2: polish_space(top2) = by(ps, teq)


@theorem(theory="polish_spaces")
def polish_separable_prod(top: "'a topology", top2: "'b topology"):
    """The product of two separable spaces is separable."""
    given(hs=separable_space(top), hs2=separable_space(top2))
    show(separable_space(prod_topology(top, top2)))
    d: any(countable(c) and c <= topspace(top) and closure_of(top, c) == topspace(top) for c in polish_sets) = by(L.separable_space_def, hs)
    C, hC = choose(d)
    cC: countable(C) = auto
    csub: C <= topspace(top) = auto
    dense: closure_of(top, C) == topspace(top) = auto
    d0: any(countable(c) and c <= topspace(top2) and closure_of(top2, c) == topspace(top2) for c in polish_sets_b) = by(L.separable_space_def, hs2)
    C2, hC2 = choose(d0)
    cC2: countable(C2) = auto
    csub2: C2 <= topspace(top2) = auto
    dense2: closure_of(top2, C2) == topspace(top2) = auto
    en: any(all(implies(x in C, any(e(n) == x for n in nat)) for x in pts_a) for e in pt_seqs) = by(L.countable_def, cC)
    e, he = choose(en)
    en2: any(all(implies(y in C2, any(e2(n) == y for n in nat)) for y in pts_b) for e2 in pt_seqs_b) = by(L.countable_def, cC2)
    e2, he2 = choose(en2)
    g = Fn["(nat, nat) prod", "('a, 'b) prod"](lambda p: Pair(e(pair_fst(p)), e2(pair_snd(p))))
    D = image(g, Set["(nat, nat) prod"].univ)
    cU: countable(Set["(nat, nat) prod"].univ) = L.polish_pairs_countable
    cD: countable(D) = L.countable_image(cU)
    P = prod_topology(top, top2)
    tps: topspace(P) == {p for p in prod_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)} = L.topspace_prod_topology
    R = {p for p in prod_points if p in D and pair_fst(p) in C and pair_snd(p) in C2}
    cR: countable(R) = L.countable_restrict(cD)
    for p in prod_points:
        mr: (p in R) == (p in D and pair_fst(p) in C and pair_snd(p) in C2) = L.member_collect
        mt: (p in {q for q in prod_points if pair_fst(q) in topspace(top) and pair_snd(q) in topspace(top2)}) == (pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)) = L.member_collect
    for p in prod_points:
        if p in R:
            pr: p in R = auto
            mr: (p in R) == (p in D and pair_fst(p) in C and pair_snd(p) in C2) = L.member_collect
            mt: (p in {q for q in prod_points if pair_fst(q) in topspace(top) and pair_snd(q) in topspace(top2)}) == (pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)) = L.member_collect
            a1: p in D and pair_fst(p) in C and pair_snd(p) in C2 = by(auto, mr, pr)
            c1: pair_fst(p) in C = by(blast, a1)
            c2: pair_snd(p) in C2 = by(blast, a1)
            t1: pair_fst(p) in topspace(top) = by(L.subsetE, csub, c1)
            t2: pair_snd(p) in topspace(top2) = by(L.subsetE, csub2, c2)
            both: pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2) = L.conjI(t1, t2)
            inR: p in topspace(P) = by(auto, mt, both, tps)
    rt0: all(implies(p in R, p in topspace(P)) for p in prod_points) = auto
    rt: R <= topspace(P) = by(L.subsetI, rt0)
    for x in prod_points:
        if x in topspace(P):
            xt: x in topspace(P) = auto
            mt: (x in {q for q in prod_points if pair_fst(q) in topspace(top) and pair_snd(q) in topspace(top2)}) == (pair_fst(x) in topspace(top) and pair_snd(x) in topspace(top2)) = L.member_collect
            xx: pair_fst(x) in topspace(top) and pair_snd(x) in topspace(top2) = by(auto, mt, xt, tps)
            x1: pair_fst(x) in topspace(top) = L.conjD1(xx)
            x2: pair_snd(x) in topspace(top2) = L.conjD2(xx)
            for w in prod_sets:
                if open_in(P, w):
                    if x in w:
                        ow: open_in(P, w) = auto
                        xw: x in w = auto
                        od: all(implies(p in w, any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) for q in prod_points) for v in polish_sets_b) for u in polish_sets)) for p in prod_points) = by(L.open_in_prod_topology, ow)
                        i0: implies(x in w, any(any(open_in(top, u) and open_in(top2, v) and pair_fst(x) in u and pair_snd(x) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) for q in prod_points) for v in polish_sets_b) for u in polish_sets)) = od(x)
                        ex: any(any(open_in(top, u) and open_in(top2, v) and pair_fst(x) in u and pair_snd(x) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) for q in prod_points) for v in polish_sets_b) for u in polish_sets) = by(i0, xw)
                        u, hu = choose(ex)
                        ex1: any(open_in(top, u) and open_in(top2, v) and pair_fst(x) in u and pair_snd(x) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) for q in prod_points) for v in polish_sets_b) = auto
                        v, hv = choose(ex1)
                        ou: open_in(top, u) = auto
                        ov: open_in(top2, v) = auto
                        xu: pair_fst(x) in u = auto
                        xv: pair_snd(x) in v = auto
                        box: all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) for q in prod_points) = auto
                        xc1: pair_fst(x) in closure_of(top, C) = by(dense, x1)
                        xc2: pair_snd(x) in closure_of(top2, C2) = by(dense2, x2)
                        ic1: (pair_fst(x) in closure_of(top, C)) == (pair_fst(x) in topspace(top) and all(implies(open_in(top, t), implies(pair_fst(x) in t, any(y in C and y in t for y in pts_a))) for t in polish_sets)) = L.in_closure_of
                        ic2: (pair_snd(x) in closure_of(top2, C2)) == (pair_snd(x) in topspace(top2) and all(implies(open_in(top2, t), implies(pair_snd(x) in t, any(y in C2 and y in t for y in pts_b))) for t in polish_sets_b)) = L.in_closure_of
                        d1: pair_fst(x) in topspace(top) and all(implies(open_in(top, t), implies(pair_fst(x) in t, any(y in C and y in t for y in pts_a))) for t in polish_sets) = by(auto, ic1, xc1)
                        d2: pair_snd(x) in topspace(top2) and all(implies(open_in(top2, t), implies(pair_snd(x) in t, any(y in C2 and y in t for y in pts_b))) for t in polish_sets_b) = by(auto, ic2, xc2)
                        d3: all(implies(open_in(top, t), implies(pair_fst(x) in t, any(y in C and y in t for y in pts_a))) for t in polish_sets) = L.conjD2(d1)
                        d4: all(implies(open_in(top2, t), implies(pair_snd(x) in t, any(y in C2 and y in t for y in pts_b))) for t in polish_sets_b) = L.conjD2(d2)
                        j1: implies(open_in(top, u), implies(pair_fst(x) in u, any(y in C and y in u for y in pts_a))) = d3(u)
                        j2: implies(open_in(top2, v), implies(pair_snd(x) in v, any(y in C2 and y in v for y in pts_b))) = d4(v)
                        ey1: any(y in C and y in u for y in pts_a) = by(j1, ou, xu)
                        ey2: any(y in C2 and y in v for y in pts_b) = by(j2, ov, xv)
                        y1, h1 = choose(ey1)
                        y2, h2 = choose(ey2)
                        y1c: y1 in C = auto
                        y1u: y1 in u = auto
                        y2c: y2 in C2 = auto
                        y2v: y2 in v = auto
                        k1i: implies(y1 in C, any(e(n) == y1 for n in nat)) = he(y1)
                        k1x: any(e(n) == y1 for n in nat) = by(k1i, y1c)
                        k2i: implies(y2 in C2, any(e2(n) == y2 for n in nat)) = he2(y2)
                        k2x: any(e2(n) == y2 for n in nat) = by(k2i, y2c)
                        n1, hn1 = choose(k1x)
                        n2, hn2 = choose(k2x)
                        f1: pair_fst(Pair(n1, n2)) == n1 = L.pair_fst_def_1
                        f2: pair_snd(Pair(n1, n2)) == n2 = L.pair_snd_def_1
                        gv: g(Pair(n1, n2)) == Pair(y1, y2) = by(auto, f1, f2, hn1, hn2)
                        mu: Pair(n1, n2) in Set["(nat, nat) prod"].univ = L.member_univ
                        im: (Pair(y1, y2) in image(g, Set["(nat, nat) prod"].univ)) == any(Pair(y1, y2) == g(q) and q in Set["(nat, nat) prod"].univ for q in nat_pairs) = L.in_image
                        q0: Pair(y1, y2) == g(Pair(n1, n2)) and Pair(n1, n2) in Set["(nat, nat) prod"].univ = by(auto, gv, mu)
                        ex3: any(Pair(y1, y2) == g(q) and q in Set["(nat, nat) prod"].univ for q in nat_pairs) = by(q0, witness=Pair(n1, n2))
                        inD: Pair(y1, y2) in D = by(auto, im, ex3)
                        p1: pair_fst(Pair(y1, y2)) == y1 = L.pair_fst_def_1
                        p2: pair_snd(Pair(y1, y2)) == y2 = L.pair_snd_def_1
                        pc1: pair_fst(Pair(y1, y2)) in C = by(y1c, p1)
                        pc2: pair_snd(Pair(y1, y2)) in C2 = by(y2c, p2)
                        mr: (Pair(y1, y2) in R) == (Pair(y1, y2) in D and pair_fst(Pair(y1, y2)) in C and pair_snd(Pair(y1, y2)) in C2) = L.member_collect
                        inRR: Pair(y1, y2) in R = by(auto, mr, inD, pc1, pc2)
                        pu: pair_fst(Pair(y1, y2)) in u = by(y1u, p1)
                        pv: pair_snd(Pair(y1, y2)) in v = by(y2v, p2)
                        b1: implies(pair_fst(Pair(y1, y2)) in u, implies(pair_snd(Pair(y1, y2)) in v, Pair(y1, y2) in w)) = box(Pair(y1, y2))
                        inw: Pair(y1, y2) in w = by(b1, pu, pv)
                        qq: Pair(y1, y2) in R and Pair(y1, y2) in w = L.conjI(inRR, inw)
                        res: any(p in R and p in w for p in prod_points) = by(qq, witness=Pair(y1, y2))
            every: all(implies(open_in(P, w), implies(x in w, any(p in R and p in w for p in prod_points))) for w in prod_sets) = auto
            ic: (x in closure_of(P, R)) == (x in topspace(P) and all(implies(open_in(P, w), implies(x in w, any(p in R and p in w for p in prod_points))) for w in prod_sets)) = L.in_closure_of
            inc: x in closure_of(P, R) = by(auto, ic, xt, every)
    a1: all(implies(x in topspace(P), x in closure_of(P, R)) for x in prod_points) = auto
    s1: topspace(P) <= closure_of(P, R) = by(L.subsetI, a1)
    s3: closure_of(P, R) <= topspace(P) = L.closure_of_subset_topspace
    eq: closure_of(P, R) == topspace(P) = by(L.subset_antisym, s3, s1)
    all3: countable(R) and R <= topspace(P) and closure_of(P, R) == topspace(P) = by(auto, cR, rt, eq)
    ex4: any(countable(c) and c <= topspace(P) and closure_of(P, c) == topspace(P) for c in prod_sets) = by(all3, witness=R)
    res2: separable_space(prod_topology(top, top2)) = by(L.separable_space_def, ex4)


@theorem(theory="polish_spaces")
def polish_space_prod_topology(top: "'a topology", top2: "'b topology"):
    """The product of two Polish spaces is Polish."""
    given(hp=polish_space(top), hp2=polish_space(top2))
    show(polish_space(prod_topology(top, top2)))
    d: separable_space(top) and completely_metrizable_space(top) = by(L.polish_space_def, hp)
    sep: separable_space(top) = L.conjD1(d)
    cm: completely_metrizable_space(top) = L.conjD2(d)
    ex: any(mcomplete(k) and top == mtopology(k) for k in metrics) = by(L.completely_metrizable_space_def, cm)
    m, hm = choose(ex)
    mc: mcomplete(m) = auto
    te: top == mtopology(m) = auto
    d2: separable_space(top2) and completely_metrizable_space(top2) = by(L.polish_space_def, hp2)
    sep2: separable_space(top2) = L.conjD1(d2)
    cm2: completely_metrizable_space(top2) = L.conjD2(d2)
    ex2: any(mcomplete(k) and top2 == mtopology(k) for k in metrics_b) = by(L.completely_metrizable_space_def, cm2)
    k, hk = choose(ex2)
    kc: mcomplete(k) = auto
    te2: top2 == mtopology(k) = auto
    pc: mcomplete(prod_metric(m, k)) = L.mcomplete_prod_metric(mc, kc)
    mt: mtopology(prod_metric(m, k)) == prod_topology(mtopology(m), mtopology(k)) = L.mtopology_prod_metric
    mt2: mtopology(prod_metric(m, k)) == prod_topology(top, top2) = by(mt, te, te2)
    sp: separable_space(prod_topology(top, top2)) = L.polish_separable_prod(sep, sep2)
    sp2: separable_space(mtopology(prod_metric(m, k))) = by(sp, mt2)
    ps: polish_space(mtopology(prod_metric(m, k))) = L.polish_space_mtopology(pc, sp2)
    res: polish_space(prod_topology(top, top2)) = by(ps, mt2)


@theorem(theory="polish_spaces")
def polish_dense_sequence(m: "'a metric", z: a):
    """A non-empty separable metric space has a dense sequence."""
    given(hs=separable_space(mtopology(m)), hz=z in mspace(m))
    show(any(all(f(k) in mspace(m) for k in nat) and all(implies(x in mspace(m), all(implies(0 < r, any(mdist(m, Pair(x, f(k))) < r for k in nat)) for r in real)) for x in pts_a) for f in pt_seqs))
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    d: any(countable(c) and c <= topspace(mtopology(m)) and closure_of(mtopology(m), c) == topspace(mtopology(m)) for c in polish_sets) = by(L.separable_space_def, hs)
    C, hC = choose(d)
    cC: countable(C) = auto
    csub: C <= topspace(mtopology(m)) = auto
    csm: C <= mspace(m) = by(csub, tp)
    dense: closure_of(mtopology(m), C) == topspace(mtopology(m)) = auto
    en: any(all(implies(x in C, any(e(n) == x for n in nat)) for x in pts_a) for e in pt_seqs) = by(L.countable_def, cC)
    e, he = choose(en)
    f = Fn[nat, "'a"](lambda k: e(k) if e(k) in mspace(m) else z)
    for k in nat:
        if e(k) in mspace(m):
            h1: e(k) in mspace(m) = auto
            v1: (e(k) if e(k) in mspace(m) else z) == e(k) = L.if_P(h1)
            r1: f(k) in mspace(m) = by(h1, v1)
        else:
            h2: ~(e(k) in mspace(m)) = auto
            v2: (e(k) if e(k) in mspace(m) else z) == z = L.if_not_P(h2)
            r2: f(k) in mspace(m) = by(hz, v2)
    fm: all(f(k) in mspace(m) for k in nat) = auto
    for x in pts_a:
        if x in mspace(m):
            xm: x in mspace(m) = auto
            for r in real:
                if 0 < r:
                    r0: 0 < r = auto
                    xt: x in topspace(mtopology(m)) = by(xm, tp)
                    xc: x in closure_of(mtopology(m), C) = by(dense, xt)
                    ic: (x in closure_of(mtopology(m), C)) == (x in topspace(mtopology(m)) and all(implies(open_in(mtopology(m), t), implies(x in t, any(y in C and y in t for y in pts_a))) for t in polish_sets)) = L.in_closure_of
                    d2: x in topspace(mtopology(m)) and all(implies(open_in(mtopology(m), t), implies(x in t, any(y in C and y in t for y in pts_a))) for t in polish_sets) = by(auto, ic, xc)
                    d3: all(implies(open_in(mtopology(m), t), implies(x in t, any(y in C and y in t for y in pts_a))) for t in polish_sets) = L.conjD2(d2)
                    j: implies(open_in(mtopology(m), mball(m, Pair(x, r))), implies(x in mball(m, Pair(x, r)), any(y in C and y in mball(m, Pair(x, r)) for y in pts_a))) = d3(mball(m, Pair(x, r)))
                    ob: open_in(mtopology(m), mball(m, Pair(x, r))) = L.open_in_mball
                    cx: x in mball(m, Pair(x, r)) = L.polish_centre_in_mball(xm, r0)
                    ey: any(y in C and y in mball(m, Pair(x, r)) for y in pts_a) = by(j, ob, cx)
                    y, hy = choose(ey)
                    yc: y in C = auto
                    yb: y in mball(m, Pair(x, r)) = auto
                    ib: (y in mball(m, Pair(x, r))) == (x in mspace(m) and y in mspace(m) and mdist(m, Pair(x, y)) < r) = L.in_mball
                    yd: x in mspace(m) and y in mspace(m) and mdist(m, Pair(x, y)) < r = by(auto, ib, yb)
                    ym: y in mspace(m) = by(blast, yd)
                    dxy: mdist(m, Pair(x, y)) < r = by(blast, yd)
                    ei: implies(y in C, any(e(n) == y for n in nat)) = he(y)
                    ex: any(e(n) == y for n in nat) = by(ei, yc)
                    k, hk = choose(ex)
                    ekm: e(k) in mspace(m) = by(ym, hk)
                    v: (e(k) if e(k) in mspace(m) else z) == e(k) = L.if_P(ekm)
                    fk: f(k) == y = by(v, hk)
                    lt: mdist(m, Pair(x, f(k))) < r = by(dxy, fk)
                    res: any(mdist(m, Pair(x, f(n))) < r for n in nat) = by(lt, witness=k)
    al: all(implies(x in mspace(m), all(implies(0 < r, any(mdist(m, Pair(x, f(k))) < r for k in nat)) for r in real)) for x in pts_a) = auto
    both: all(f(k) in mspace(m) for k in nat) and all(implies(x in mspace(m), all(implies(0 < r, any(mdist(m, Pair(x, f(k))) < r for k in nat)) for r in real)) for x in pts_a) = L.conjI(fm, al)
    return by(both, witness=f)


@theorem(theory="polish_spaces")
def polish_dense_sequence_separable(m: "'a metric", f: Fn[nat, a]):
    """A metric space with a dense sequence is separable."""
    given(fm=all(f(k) in mspace(m) for k in nat), dn=all(implies(x in mspace(m), all(implies(0 < r, any(mdist(m, Pair(x, f(k))) < r for k in nat)) for r in real)) for x in pts_a))
    show(separable_space(mtopology(m)))
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    C = image(f, Set[nat].univ)
    cU: countable(Set[nat].univ) = L.nat_countable
    cC: countable(C) = L.countable_image(cU)
    for y in pts_a:
        if y in C:
            im: (y in image(f, Set[nat].univ)) == any(y == f(k) and k in Set[nat].univ for k in nat) = L.in_image
            yc: y in C = auto
            ex: any(y == f(k) and k in Set[nat].univ for k in nat) = by(auto, im, yc)
            k, hk = choose(ex)
            eq: y == f(k) = auto
            fk: f(k) in mspace(m) = fm(k)
            ym: y in mspace(m) = by(fk, eq)
            yt: y in topspace(mtopology(m)) = by(ym, tp)
    ct0: all(implies(y in C, y in topspace(mtopology(m))) for y in pts_a) = auto
    ct: C <= topspace(mtopology(m)) = by(L.subsetI, ct0)
    for x in pts_a:
        if x in topspace(mtopology(m)):
            xt: x in topspace(mtopology(m)) = auto
            xm: x in mspace(m) = by(xt, tp)
            for w in polish_sets:
                if open_in(mtopology(m), w):
                    if x in w:
                        ow: open_in(mtopology(m), w) = auto
                        xw: x in w = auto
                        od: w <= mspace(m) and all(implies(z in w, any(0 < r and mball(m, Pair(z, r)) <= w for r in real)) for z in pts_a) = by(L.open_in_mtopology, ow)
                        od2: all(implies(z in w, any(0 < r and mball(m, Pair(z, r)) <= w for r in real)) for z in pts_a) = L.conjD2(od)
                        i1: implies(x in w, any(0 < r and mball(m, Pair(x, r)) <= w for r in real)) = od2(x)
                        ex: any(0 < r and mball(m, Pair(x, r)) <= w for r in real) = by(i1, xw)
                        r, hr = choose(ex)
                        r0: 0 < r = auto
                        rb: mball(m, Pair(x, r)) <= w = auto
                        a1: implies(x in mspace(m), all(implies(0 < s, any(mdist(m, Pair(x, f(k))) < s for k in nat)) for s in real)) = dn(x)
                        a2: all(implies(0 < s, any(mdist(m, Pair(x, f(k))) < s for k in nat)) for s in real) = by(a1, xm)
                        a3: implies(0 < r, any(mdist(m, Pair(x, f(k))) < r for k in nat)) = a2(r)
                        ek: any(mdist(m, Pair(x, f(k))) < r for k in nat) = by(a3, r0)
                        k, hk = choose(ek)
                        fk: f(k) in mspace(m) = fm(k)
                        ib: (f(k) in mball(m, Pair(x, r))) == (x in mspace(m) and f(k) in mspace(m) and mdist(m, Pair(x, f(k))) < r) = L.in_mball
                        inb: f(k) in mball(m, Pair(x, r)) = by(auto, ib, xm, fk, hk)
                        fw: f(k) in w = by(L.subsetE, rb, inb)
                        mu: k in Set[nat].univ = L.member_univ
                        im: (f(k) in image(f, Set[nat].univ)) == any(f(k) == f(j) and j in Set[nat].univ for j in nat) = L.in_image
                        q0: f(k) == f(k) and k in Set[nat].univ = by(auto, mu)
                        ex2: any(f(k) == f(j) and j in Set[nat].univ for j in nat) = by(q0, witness=k)
                        inC: f(k) in C = by(auto, im, ex2)
                        qq: f(k) in C and f(k) in w = L.conjI(inC, fw)
                        res: any(y in C and y in w for y in pts_a) = by(qq, witness=f(k))
            every: all(implies(open_in(mtopology(m), w), implies(x in w, any(y in C and y in w for y in pts_a))) for w in polish_sets) = auto
            ic: (x in closure_of(mtopology(m), C)) == (x in topspace(mtopology(m)) and all(implies(open_in(mtopology(m), w), implies(x in w, any(y in C and y in w for y in pts_a))) for w in polish_sets)) = L.in_closure_of
            inc: x in closure_of(mtopology(m), C) = by(auto, ic, xt, every)
    a1: all(implies(x in topspace(mtopology(m)), x in closure_of(mtopology(m), C)) for x in pts_a) = auto
    s1: topspace(mtopology(m)) <= closure_of(mtopology(m), C) = by(L.subsetI, a1)
    s3: closure_of(mtopology(m), C) <= topspace(mtopology(m)) = L.closure_of_subset_topspace
    eq: closure_of(mtopology(m), C) == topspace(mtopology(m)) = by(L.subset_antisym, s3, s1)
    all3: countable(C) and C <= topspace(mtopology(m)) and closure_of(mtopology(m), C) == topspace(mtopology(m)) = by(auto, cC, ct, eq)
    ex4: any(countable(c) and c <= topspace(mtopology(m)) and closure_of(mtopology(m), c) == topspace(mtopology(m)) for c in polish_sets) = by(all3, witness=C)
    res2: separable_space(mtopology(m)) = by(L.separable_space_def, ex4)


@theorem(theory="polish_spaces")
def polish_separable_empty(m: "'a metric"):
    """An empty metric space is separable."""
    given(h=all(~(x in mspace(m)) for x in pts_a))
    show(separable_space(mtopology(m)))
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    f = Fn[nat, "'a"](lambda n: Some(Pred[a](lambda y: True)))
    for x in pts_a:
        nx: ~(x in mspace(m)) = h(x)
        if x in mspace(m):
            xin: x in mspace(m) = auto
            bad: False = by(blast, nx, xin)
            r0: any(f(n) == x for n in nat) = by(blast, bad)
    ex0: all(implies(x in mspace(m), any(f(n) == x for n in nat)) for x in pts_a) = auto
    ex: any(all(implies(x in mspace(m), any(g(n) == x for n in nat)) for x in pts_a) for g in pt_seqs) = by(ex0, witness=f)
    cC: countable(mspace(m)) = by(L.countable_def, ex)
    r: mspace(m) <= mspace(m) = L.subset_refl
    sub: mspace(m) <= topspace(mtopology(m)) = by(r, tp)
    cl: closure_of(mtopology(m), mspace(m)) <= topspace(mtopology(m)) = L.closure_of_subset_topspace
    for x in pts_a:
        nx: ~(x in mspace(m)) = h(x)
        if x in topspace(mtopology(m)):
            xt: x in topspace(mtopology(m)) = auto
            xm: x in mspace(m) = by(xt, tp)
            bad: False = by(blast, xm, nx)
            r2: x in closure_of(mtopology(m), mspace(m)) = by(blast, bad)
    a1: all(implies(x in topspace(mtopology(m)), x in closure_of(mtopology(m), mspace(m))) for x in pts_a) = auto
    s1: topspace(mtopology(m)) <= closure_of(mtopology(m), mspace(m)) = by(L.subsetI, a1)
    eq: closure_of(mtopology(m), mspace(m)) == topspace(mtopology(m)) = by(L.subset_antisym, cl, s1)
    all3: countable(mspace(m)) and mspace(m) <= topspace(mtopology(m)) and closure_of(mtopology(m), mspace(m)) == topspace(mtopology(m)) = by(auto, cC, sub, eq)
    ex4: any(countable(c) and c <= topspace(mtopology(m)) and closure_of(mtopology(m), c) == topspace(mtopology(m)) for c in polish_sets) = by(all3, witness=mspace(m))
    return by(L.separable_space_def, ex4)


@theorem(theory="polish_spaces")
def polish_seq_approx(m: Fn[nat, "'a metric"], x: "nat ⇒ 'a", z: "nat ⇒ 'a", e: Fn[nat, "nat ⇒ 'a"], u: "nat ⇒ (nat, nat) prod", E: Fn[nat, "nat ⇒ (nat ⇒ 'a)"], c: real):
    """Sequences built from finitely many terms of dense sequences approximate every point of the sequence space."""
    given(xc=all(x(n) in mspace(m(n)) for n in nat), es=all(all(e(n)(k) in mspace(m(n)) for k in nat) and all(implies(y in mspace(m(n)), all(implies(0 < r, any(mdist(m(n), Pair(y, e(n)(k))) < r for k in nat)) for r in real)) for y in pts_a) for n in nat), e0=E(0) == (lambda k: z), vals=all(all(all(E(Suc(N))(k)(i) == (e(N)(pair_snd(u(k))) if i == N else E(N)(pair_fst(u(k)))(i)) for i in nat) for k in nat) for N in nat), hu=all(implies(p in Set["(nat, nat) prod"].univ, any(u(k) == p for k in nat)) for p in nat_pairs), hc=0 < c)
    show(all(any(all(implies(i < N, mdist(m(i), Pair(x(i), E(N)(k)(i))) < c) for i in nat) and all(implies(N <= i, E(N)(k)(i) == z(i)) for i in nat) for k in nat) for N in nat))
    for i in nat:
        a0: E(0)(0)(i) == z(i) = by(e0)
    for i in nat:
        nz: ~(i < 0) = linarith
        l0: implies(i < 0, mdist(m(i), Pair(x(i), E(0)(0)(i))) < c) = by(blast, nz)
    for i in nat:
        h0: implies(0 <= i, E(0)(0)(i) == z(i)) = by(auto, e0)
    lo0: all(implies(i < 0, mdist(m(i), Pair(x(i), E(0)(0)(i))) < c) for i in nat) = auto
    hi0: all(implies(0 <= i, E(0)(0)(i) == z(i)) for i in nat) = auto
    base0: all(implies(i < 0, mdist(m(i), Pair(x(i), E(0)(0)(i))) < c) for i in nat) and all(implies(0 <= i, E(0)(0)(i) == z(i)) for i in nat) = L.conjI(lo0, hi0)
    base: any(all(implies(i < 0, mdist(m(i), Pair(x(i), E(0)(k)(i))) < c) for i in nat) and all(implies(0 <= i, E(0)(k)(i) == z(i)) for i in nat) for k in nat) = by(base0, witness=0)
    for N in nat:
        if any(all(implies(i < N, mdist(m(i), Pair(x(i), E(N)(k)(i))) < c) for i in nat) and all(implies(N <= i, E(N)(k)(i) == z(i)) for i in nat) for k in nat):
            ih: any(all(implies(i < N, mdist(m(i), Pair(x(i), E(N)(k)(i))) < c) for i in nat) and all(implies(N <= i, E(N)(k)(i) == z(i)) for i in nat) for k in nat) = auto
            k, hk = choose(ih)
            low: all(implies(i < N, mdist(m(i), Pair(x(i), E(N)(k)(i))) < c) for i in nat) = auto
            high: all(implies(N <= i, E(N)(k)(i) == z(i)) for i in nat) = auto
            en: all(e(N)(j) in mspace(m(N)) for j in nat) and all(implies(y in mspace(m(N)), all(implies(0 < r, any(mdist(m(N), Pair(y, e(N)(j))) < r for j in nat)) for r in real)) for y in pts_a) = es(N)
            enh: all(implies(y in mspace(m(N)), all(implies(0 < r, any(mdist(m(N), Pair(y, e(N)(j))) < r for j in nat)) for r in real)) for y in pts_a) = L.conjD2(en)
            xN: x(N) in mspace(m(N)) = xc(N)
            a1: implies(x(N) in mspace(m(N)), all(implies(0 < r, any(mdist(m(N), Pair(x(N), e(N)(j))) < r for j in nat)) for r in real)) = enh(x(N))
            a2: all(implies(0 < r, any(mdist(m(N), Pair(x(N), e(N)(j))) < r for j in nat)) for r in real) = by(a1, xN)
            a3: implies(0 < c, any(mdist(m(N), Pair(x(N), e(N)(j))) < c for j in nat)) = a2(c)
            a4: any(mdist(m(N), Pair(x(N), e(N)(j))) < c for j in nat) = by(a3, hc)
            j, hj = choose(a4)
            mu: Pair(k, j) in Set["(nat, nat) prod"].univ = L.member_univ
            hu1: implies(Pair(k, j) in Set["(nat, nat) prod"].univ, any(u(q) == Pair(k, j) for q in nat)) = hu(Pair(k, j))
            exq: any(u(q) == Pair(k, j) for q in nat) = by(hu1, mu)
            q, hq = choose(exq)
            f1: pair_fst(Pair(k, j)) == k = L.pair_fst_def_1
            f2: pair_snd(Pair(k, j)) == j = L.pair_snd_def_1
            uf: pair_fst(u(q)) == k = by(hq, f1)
            us: pair_snd(u(q)) == j = by(hq, f2)
            for i in nat:
                if i < Suc(N):
                    v: E(Suc(N))(q)(i) == (e(N)(pair_snd(u(q))) if i == N else E(N)(pair_fst(u(q)))(i)) = by(vals)
                    if i == N:
                        iN: i == N = auto
                        v1: (e(N)(pair_snd(u(q))) if i == N else E(N)(pair_fst(u(q)))(i)) == e(N)(pair_snd(u(q))) = L.if_P(iN)
                        val: E(Suc(N))(q)(i) == e(N)(j) = by(auto, v, v1, us)
                        r1: mdist(m(i), Pair(x(i), E(Suc(N))(q)(i))) < c = by(hj, val, iN)
                    else:
                        iN2: ~(i == N) = auto
                        v2: (e(N)(pair_snd(u(q))) if i == N else E(N)(pair_fst(u(q)))(i)) == E(N)(pair_fst(u(q)))(i) = L.if_not_P(iN2)
                        val2: E(Suc(N))(q)(i) == E(N)(k)(i) = by(auto, v, v2, uf)
                        lt: i < N = auto
                        li: implies(i < N, mdist(m(i), Pair(x(i), E(N)(k)(i))) < c) = low(i)
                        d1: mdist(m(i), Pair(x(i), E(N)(k)(i))) < c = by(li, lt)
                        r2: mdist(m(i), Pair(x(i), E(Suc(N))(q)(i))) < c = by(d1, val2)
            lowS: all(implies(i < Suc(N), mdist(m(i), Pair(x(i), E(Suc(N))(q)(i))) < c) for i in nat) = auto
            for i in nat:
                if Suc(N) <= i:
                    v: E(Suc(N))(q)(i) == (e(N)(pair_snd(u(q))) if i == N else E(N)(pair_fst(u(q)))(i)) = by(vals)
                    ni: ~(i == N) = auto
                    v2: (e(N)(pair_snd(u(q))) if i == N else E(N)(pair_fst(u(q)))(i)) == E(N)(pair_fst(u(q)))(i) = L.if_not_P(ni)
                    Ni: N <= i = auto
                    h1: E(N)(k)(i) == z(i) = by(high, Ni)
                    r3: E(Suc(N))(q)(i) == z(i) = by(auto, v, v2, uf, h1)
            highS: all(implies(Suc(N) <= i, E(Suc(N))(q)(i) == z(i)) for i in nat) = auto
            both: all(implies(i < Suc(N), mdist(m(i), Pair(x(i), E(Suc(N))(q)(i))) < c) for i in nat) and all(implies(Suc(N) <= i, E(Suc(N))(q)(i) == z(i)) for i in nat) = L.conjI(lowS, highS)
            res: any(all(implies(i < Suc(N), mdist(m(i), Pair(x(i), E(Suc(N))(w)(i))) < c) for i in nat) and all(implies(Suc(N) <= i, E(Suc(N))(w)(i) == z(i)) for i in nat) for w in nat) = by(both, witness=q)
    stp: all(implies(any(all(implies(i < N, mdist(m(i), Pair(x(i), E(N)(k)(i))) < c) for i in nat) and all(implies(N <= i, E(N)(k)(i) == z(i)) for i in nat) for k in nat), any(all(implies(i < Suc(N), mdist(m(i), Pair(x(i), E(Suc(N))(w)(i))) < c) for i in nat) and all(implies(Suc(N) <= i, E(Suc(N))(w)(i) == z(i)) for i in nat) for w in nat)) for N in nat) = auto
    for N in nat:
        res: any(all(implies(i < N, mdist(m(i), Pair(x(i), E(N)(k)(i))) < c) for i in nat) and all(implies(N <= i, E(N)(k)(i) == z(i)) for i in nat) for k in nat) = L.nat_induct(base, stp, P=lambda j: any(all(implies(i < j, mdist(m(i), Pair(x(i), E(j)(k)(i))) < c) for i in nat) and all(implies(j <= i, E(j)(k)(i) == z(i)) for i in nat) for k in nat), n=N)
    return auto


@theorem(theory="polish_spaces")
def polish_space_seq_metric(m: Fn[nat, "'a metric"]):
    """A countable product of complete separable metric spaces is Polish."""
    given(hc=all(mcomplete(m(n)) for n in nat), hs=all(separable_space(mtopology(m(n))) for n in nat))
    show(polish_space(mtopology(seq_metric(m))))
    cm: mcomplete(seq_metric(m)) = L.mcomplete_seq_metric(hc)
    S = seq_metric(m)
    if any(z in mspace(seq_metric(m)) for z in seq_points):
        ne: any(z in mspace(seq_metric(m)) for z in seq_points) = auto
        z, hz = choose(ne)
        zc: all(z(n) in mspace(m(n)) for n in nat) = by(L.polish_in_seq_mspace, hz)
        e = Fn[nat, "nat ⇒ 'a"](lambda n: Some(Pred["nat ⇒ 'a"](lambda f: all(f(k) in mspace(m(n)) for k in nat) and all(implies(x in mspace(m(n)), all(implies(0 < r, any(mdist(m(n), Pair(x, f(k))) < r for k in nat)) for r in real)) for x in pts_a))))
        for n in nat:
            sn: separable_space(mtopology(m(n))) = hs(n)
            zn: z(n) in mspace(m(n)) = zc(n)
            d: any(all(f(k) in mspace(m(n)) for k in nat) and all(implies(x in mspace(m(n)), all(implies(0 < r, any(mdist(m(n), Pair(x, f(k))) < r for k in nat)) for r in real)) for x in pts_a) for f in pt_seqs) = L.polish_dense_sequence(sn, zn)
            f, hf = choose(d)
            sm: all(e(n)(k) in mspace(m(n)) for k in nat) and all(implies(x in mspace(m(n)), all(implies(0 < r, any(mdist(m(n), Pair(x, e(n)(k))) < r for k in nat)) for r in real)) for x in pts_a) = L.someI(hf, P=Pred["nat ⇒ 'a"](lambda f: all(f(k) in mspace(m(n)) for k in nat) and all(implies(x in mspace(m(n)), all(implies(0 < r, any(mdist(m(n), Pair(x, f(k))) < r for k in nat)) for r in real)) for x in pts_a)), x=f)
        es: all(all(e(n)(k) in mspace(m(n)) for k in nat) and all(implies(x in mspace(m(n)), all(implies(0 < r, any(mdist(m(n), Pair(x, e(n)(k))) < r for k in nat)) for r in real)) for x in pts_a) for n in nat) = auto
        cU: countable(Set["(nat, nat) prod"].univ) = L.polish_pairs_countable
        exu: any(all(implies(p in Set["(nat, nat) prod"].univ, any(u(k) == p for k in nat)) for p in nat_pairs) for u in pair_seqs) = by(L.countable_def, cU)
        u, hu = choose(exu)
        step = Fn[nat, "(nat ⇒ (nat ⇒ 'a)) ⇒ (nat ⇒ (nat ⇒ 'a))"](lambda N: Fn["nat ⇒ (nat ⇒ 'a)", "nat ⇒ (nat ⇒ 'a)"](lambda F: Fn[nat, "nat ⇒ 'a"](lambda k: Fn[nat, "'a"](lambda i: e(N)(pair_snd(u(k))) if i == N else F(pair_fst(u(k)))(i)))))
        start = Fn[nat, "nat ⇒ 'a"](lambda k: z)
        E = Fn[nat, "nat ⇒ (nat ⇒ 'a)"](lambda N: polish_rec(step, start, N))
        b0: polish_rec(step, start, 0) == start = L.polish_rec_def_1
        e0: E(0) == start = by(b0)
        for N in nat:
            rs: polish_rec(step, start, N + 1) == step(N, polish_rec(step, start, N)) = L.polish_rec_add1
            for k in nat:
                for i in nat:
                    v: E(Suc(N))(k)(i) == (e(N)(pair_snd(u(k))) if i == N else E(N)(pair_fst(u(k)))(i)) = by(rs, L.add_1_right)
        vals: all(all(all(E(Suc(N))(k)(i) == (e(N)(pair_snd(u(k))) if i == N else E(N)(pair_fst(u(k)))(i)) for i in nat) for k in nat) for N in nat) = auto
        # every member of the family lies in the product
        for k in nat:
            for i in nat:
                zi: z(i) in mspace(m(i)) = zc(i)
                q: E(0)(k)(i) in mspace(m(i)) = by(zi, e0)
        base: all(all(E(0)(k)(i) in mspace(m(i)) for i in nat) for k in nat) = auto
        for N in nat:
            if all(all(E(N)(k)(i) in mspace(m(i)) for i in nat) for k in nat):
                ih: all(all(E(N)(k)(i) in mspace(m(i)) for i in nat) for k in nat) = auto
                for k in nat:
                    for i in nat:
                        v: E(Suc(N))(k)(i) == (e(N)(pair_snd(u(k))) if i == N else E(N)(pair_fst(u(k)))(i)) = by(vals)
                        if i == N:
                            iN: i == N = auto
                            v1: (e(N)(pair_snd(u(k))) if i == N else E(N)(pair_fst(u(k)))(i)) == e(N)(pair_snd(u(k))) = L.if_P(iN)
                            en: all(e(N)(j) in mspace(m(N)) for j in nat) and all(implies(x in mspace(m(N)), all(implies(0 < r, any(mdist(m(N), Pair(x, e(N)(j))) < r for j in nat)) for r in real)) for x in pts_a) = es(N)
                            enm: all(e(N)(j) in mspace(m(N)) for j in nat) = L.conjD1(en)
                            em: e(N)(pair_snd(u(k))) in mspace(m(N)) = enm(pair_snd(u(k)))
                            r1: E(Suc(N))(k)(i) in mspace(m(i)) = by(auto, v, v1, em, iN)
                        else:
                            iN2: ~(i == N) = auto
                            v2: (e(N)(pair_snd(u(k))) if i == N else E(N)(pair_fst(u(k)))(i)) == E(N)(pair_fst(u(k)))(i) = L.if_not_P(iN2)
                            row: all(E(N)(pair_fst(u(k)))(j) in mspace(m(j)) for j in nat) = ih(pair_fst(u(k)))
                            old: E(N)(pair_fst(u(k)))(i) in mspace(m(i)) = row(i)
                            r2: E(Suc(N))(k)(i) in mspace(m(i)) = by(auto, v, v2, old)
                res: all(all(E(Suc(N))(k)(i) in mspace(m(i)) for i in nat) for k in nat) = auto
        stp: all(implies(all(all(E(N)(k)(i) in mspace(m(i)) for i in nat) for k in nat), all(all(E(Suc(N))(k)(i) in mspace(m(i)) for i in nat) for k in nat)) for N in nat) = auto
        for N in nat:
            inp: all(all(E(N)(k)(i) in mspace(m(i)) for i in nat) for k in nat) = L.nat_induct(base, stp, P=lambda j: all(all(E(j)(k)(i) in mspace(m(i)) for i in nat) for k in nat), n=N)
        inpr: all(all(all(E(N)(k)(i) in mspace(m(i)) for i in nat) for k in nat) for N in nat) = auto
        g = Fn[nat, "nat ⇒ 'a"](lambda k: E(pair_fst(u(k)))(pair_snd(u(k))))
        for k in nat:
            row1: all(all(E(pair_fst(u(k)))(j)(i) in mspace(m(i)) for i in nat) for j in nat) = inpr(pair_fst(u(k)))
            row2: all(E(pair_fst(u(k)))(pair_snd(u(k)))(i) in mspace(m(i)) for i in nat) = row1(pair_snd(u(k)))
            row3: all(g(k)(i) in mspace(m(i)) for i in nat) = by(row2)
            gm: g(k) in mspace(seq_metric(m)) = by(L.polish_in_seq_mspace, row3)
        gms: all(g(k) in mspace(seq_metric(m)) for k in nat) = auto
        for x in seq_points:
            if x in mspace(seq_metric(m)):
                xm: x in mspace(seq_metric(m)) = auto
                xc: all(x(n) in mspace(m(n)) for n in nat) = by(L.polish_in_seq_mspace, xm)
                for r in real:
                    if 0 < r:
                        r0: 0 < r = auto
                        h2: 0 < r / 2 = linarith
                        near: all(any(all(implies(i < N, mdist(m(i), Pair(x(i), E(N)(k)(i))) < r / 2) for i in nat) and all(implies(N <= i, E(N)(k)(i) == z(i)) for i in nat) for k in nat) for N in nat) = L.polish_seq_approx(xc, es, e0, vals, hu, h2)
                        si: any(1 / (real(M) + 1) < r / 2 for M in nat) = L.polish_small_inv(h2)
                        M, hM = choose(si)
                        ex: any(all(implies(i < Suc(M), mdist(m(i), Pair(x(i), E(Suc(M))(k)(i))) < r / 2) for i in nat) and all(implies(Suc(M) <= i, E(Suc(M))(k)(i) == z(i)) for i in nat) for k in nat) = near(Suc(M))
                        k, hk = choose(ex)
                        low: all(implies(i < Suc(M), mdist(m(i), Pair(x(i), E(Suc(M))(k)(i))) < r / 2) for i in nat) = auto
                        row1: all(all(E(Suc(M))(j)(i) in mspace(m(i)) for i in nat) for j in nat) = inpr(Suc(M))
                        row2: all(E(Suc(M))(k)(i) in mspace(m(i)) for i in nat) = row1(k)
                        ym: E(Suc(M))(k) in mspace(seq_metric(m)) = by(L.polish_in_seq_mspace, row2)
                        for i in nat:
                            if i <= M:
                                lt: i < Suc(M) = auto
                                li: implies(i < Suc(M), mdist(m(i), Pair(x(i), E(Suc(M))(k)(i))) < r / 2) = low(i)
                                d1: mdist(m(i), Pair(x(i), E(Suc(M))(k)(i))) < r / 2 = by(li, lt)
                                d2: mdist(m(i), Pair(x(i), E(Suc(M))(k)(i))) <= r / 2 = linarith(d1)
                        small: all(implies(i <= M, mdist(m(i), Pair(x(i), E(Suc(M))(k)(i))) <= r / 2) for i in nat) = auto
                        hM2: 1 / (real(M) + 1) <= r / 2 = linarith(hM)
                        dle: mdist(seq_metric(m), Pair(x, E(Suc(M))(k))) <= r / 2 = L.polish_seq_dist_le(xm, ym, small, hM2)
                        mu: Pair(Suc(M), k) in Set["(nat, nat) prod"].univ = L.member_univ
                        hu1: implies(Pair(Suc(M), k) in Set["(nat, nat) prod"].univ, any(u(j) == Pair(Suc(M), k) for j in nat)) = hu(Pair(Suc(M), k))
                        exj: any(u(j) == Pair(Suc(M), k) for j in nat) = by(hu1, mu)
                        j, hj = choose(exj)
                        f1: pair_fst(Pair(Suc(M), k)) == Suc(M) = L.pair_fst_def_1
                        f2: pair_snd(Pair(Suc(M), k)) == k = L.pair_snd_def_1
                        gj: g(j) == E(Suc(M))(k) = by(auto, hj, f1, f2)
                        w: mdist(seq_metric(m), Pair(x, g(j))) == mdist(seq_metric(m), Pair(x, E(Suc(M))(k))) = by(gj)
                        dlt: mdist(seq_metric(m), Pair(x, g(j))) < r = linarith(w, dle, r0)
                        res: any(mdist(seq_metric(m), Pair(x, g(n))) < r for n in nat) = by(dlt, witness=j)
        dn: all(implies(x in mspace(seq_metric(m)), all(implies(0 < r, any(mdist(seq_metric(m), Pair(x, g(k))) < r for k in nat)) for r in real)) for x in seq_points) = auto
        sep: separable_space(mtopology(seq_metric(m))) = L.polish_dense_sequence_separable(gms, dn)
        ps: polish_space(mtopology(seq_metric(m))) = L.polish_space_mtopology(cm, sep)
    else:
        nn: ~any(z in mspace(seq_metric(m)) for z in seq_points) = auto
        none: all(~(x in mspace(seq_metric(m))) for x in seq_points) = by(blast, nn)
        sep2: separable_space(mtopology(seq_metric(m))) = L.polish_separable_empty(none)
        ps2: polish_space(mtopology(seq_metric(m))) = L.polish_space_mtopology(cm, sep2)
    return auto


# The distance to a set, used for open and G-delta subsets.

@theorem(theory="polish_spaces")
def polish_nonempty_of_member(s: Set[a], x: a):
    """A set with a member is not empty."""
    given(hx=x in s)
    show(~(s == empty_set()))
    if s == empty_set():
        eq: s == empty_set() = auto
        ne: ~(x in empty_set()) = L.member_empty
        xe: x in empty_set() = by(hx, eq)
        bad: False = by(blast, ne, xe)
    res: ~(s == empty_set()) = auto

@theorem(theory="polish_spaces")
def polish_setdist_le(m: "'a metric", C: Set[a], x: a, c: a):
    """The distance to a set is at most the distance to each of its points."""
    given(cm=C <= mspace(m), xm=x in mspace(m), cc=c in C)
    show(inf({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}) <= mdist(m, Pair(x, c)))
    mc: (mdist(m, Pair(x, c)) in {t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}) == any(d in C and mdist(m, Pair(x, c)) == mdist(m, Pair(x, d)) for d in pts_a) = L.member_collect
    q: c in C and mdist(m, Pair(x, c)) == mdist(m, Pair(x, c)) = by(auto, cc)
    ex: any(d in C and mdist(m, Pair(x, c)) == mdist(m, Pair(x, d)) for d in pts_a) = by(q, witness=c)
    mem: mdist(m, Pair(x, c)) in {t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)} = by(auto, mc, ex)
    for t in real:
        if t in {t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}:
            mt: (t in {t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}) == any(d in C and t == mdist(m, Pair(x, d)) for d in pts_a) = L.member_collect
            tin: t in {t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)} = auto
            et: any(d in C and t == mdist(m, Pair(x, d)) for d in pts_a) = by(auto, mt, tin)
            d, hd = choose(et)
            dC: d in C = auto
            dm: d in mspace(m) = by(L.subsetE, cm, dC)
            nn: 0 <= mdist(m, Pair(x, d)) = L.mdist_pos_le(xm, dm)
            res: 0 <= t = by(auto, nn, hd)
    low: all(implies(t in {t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}, 0 <= t) for t in real) = auto
    bl: any(all(implies(t in {t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}, b <= t) for t in real) for b in real) = by(low, witness=real(0))
    res2: inf({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}) <= mdist(m, Pair(x, c)) = L.inf_le_element(bl, mem)


@theorem(theory="polish_spaces")
def polish_le_setdist(m: "'a metric", C: Set[a], x: a, b: real):
    """A lower bound for the distances to the points of a non-empty set bounds the distance to the set."""
    given(ne=any(c in C for c in pts_a), h=all(implies(c in C, b <= mdist(m, Pair(x, c))) for c in pts_a))
    show(b <= inf({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}))
    w, hw = choose(ne)
    mc: (mdist(m, Pair(x, w)) in {t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}) == any(d in C and mdist(m, Pair(x, w)) == mdist(m, Pair(x, d)) for d in pts_a) = L.member_collect
    q: w in C and mdist(m, Pair(x, w)) == mdist(m, Pair(x, w)) = by(auto, hw)
    ex: any(d in C and mdist(m, Pair(x, w)) == mdist(m, Pair(x, d)) for d in pts_a) = by(q, witness=w)
    mem: mdist(m, Pair(x, w)) in {t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)} = by(auto, mc, ex)
    ne2: ~({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)} == empty_set()) = by(L.polish_nonempty_of_member, mem)
    for t in real:
        if t in {t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}:
            mt: (t in {t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}) == any(d in C and t == mdist(m, Pair(x, d)) for d in pts_a) = L.member_collect
            tin: t in {t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)} = auto
            et: any(d in C and t == mdist(m, Pair(x, d)) for d in pts_a) = by(auto, mt, tin)
            d, hd = choose(et)
            dC: d in C = auto
            i: implies(d in C, b <= mdist(m, Pair(x, d))) = h(d)
            bd: b <= mdist(m, Pair(x, d)) = by(i, dC)
            res: b <= t = by(auto, bd, hd)
    low: all(implies(t in {t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}, b <= t) for t in real) = auto
    res2: b <= inf({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}) = L.real_le_inf(ne2, low)


@theorem(theory="polish_spaces")
def polish_setdist_lipschitz(m: "'a metric", C: Set[a], x: a, y: a):
    """The distance to a set changes by at most the distance moved."""
    given(cm=C <= mspace(m), ne=any(c in C for c in pts_a), xm=x in mspace(m), ym=y in mspace(m))
    show(inf({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}) <= mdist(m, Pair(x, y)) + inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}))
    for c in pts_a:
        if c in C:
            cc: c in C = auto
            a1: inf({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}) <= mdist(m, Pair(x, c)) = L.polish_setdist_le(cm, xm, cc)
            dm: c in mspace(m) = by(L.subsetE, cm, cc)
            tr: mdist(m, Pair(x, c)) <= mdist(m, Pair(x, y)) + mdist(m, Pair(y, c)) = L.mdist_triangle(xm, ym, dm)
            a2: inf({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}) - mdist(m, Pair(x, y)) <= mdist(m, Pair(y, c)) = linarith(a1, tr)
    all1: all(implies(c in C, inf({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}) - mdist(m, Pair(x, y)) <= mdist(m, Pair(y, c))) for c in pts_a) = auto
    a3: inf({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}) - mdist(m, Pair(x, y)) <= inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) = L.polish_le_setdist(ne, all1)
    res: inf({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}) <= mdist(m, Pair(x, y)) + inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) = linarith(a3)


@theorem(theory="polish_spaces")
def polish_inv_near(x: real, e: real):
    """The map x to 1 / x is continuous at positive numbers."""
    given(hx=0 < x, he=0 < e)
    show(any(0 < d and all(implies(abs(y - x) < d, 0 < y and abs(1 / y - 1 / x) < e) for y in real) for d in real))
    xx: 0 < x * x = L.real_lt_mul(hx, hx)
    h2: 0 < x * x / 2 = linarith(xx)
    ex: 0 < e * (x * x / 2) = L.real_lt_mul(he, h2)
    hx2: 0 < x / 2 = linarith(hx)
    lm: (0 < min(x / 2, e * (x * x / 2))) == (0 < x / 2 and 0 < e * (x * x / 2)) = L.real_lt_min
    d0: 0 < min(x / 2, e * (x * x / 2)) = by(auto, lm, hx2, ex)
    m1: min(x / 2, e * (x * x / 2)) <= x / 2 = L.polish_min_le_left
    m2: min(x / 2, e * (x * x / 2)) <= e * (x * x / 2) = L.polish_min_le_right
    for y in real:
        if abs(y - x) < min(x / 2, e * (x * x / 2)):
            hy: abs(y - x) < min(x / 2, e * (x * x / 2)) = auto
            b1: abs(y - x) < x / 2 = linarith(hy, m1)
            b2: abs(y - x) < e * (x * x / 2) = linarith(hy, m2)
            xge: 0 <= x = linarith(hx)
            bb: -(x / 2) < y - x and y - x < x / 2 = by(L.real_abs_lt, b1)
            yl: x / 2 < y = by(linarith, bb)
            y0: 0 < y = linarith(yl, hx)
            yle: x / 2 <= y = linarith(yl)
            xnz: ~(x == 0) = linarith(hx)
            ynz: ~(y == 0) = linarith(y0)
            px: 1 / x * x == 1 = L.real_div_rmul(xnz)
            py: 1 / y * y == 1 = L.real_div_rmul(ynz)
            id1: (1 / y - 1 / x) * (x * y) == x * (1 / y * y) - y * (1 / x * x) = ring
            qa0: x * (1 / y * y) == x * 1 = by(py)
            qa1: x * 1 == x = ring
            qa: x * (1 / y * y) == x = by(auto, qa0, qa1)
            qb0: y * (1 / x * x) == y * 1 = by(px)
            qb1: y * 1 == y = ring
            qb: y * (1 / x * x) == y = by(auto, qb0, qb1)
            id2: (1 / y - 1 / x) * (x * y) == x - y = linarith(id1, qa, qb)
            pos: 0 < x * y = L.real_lt_mul(hx, y0)
            am: abs((1 / y - 1 / x) * (x * y)) == abs(1 / y - 1 / x) * abs(x * y) = L.real_abs_mul
            pge: x * y >= 0 = linarith(pos)
            ap: abs(x * y) == x * y = L.real_abs_pos_eq(pge)
            ng: x - y == -(y - x) = linarith
            an: abs(-(y - x)) == abs(y - x) = L.real_abs_neg
            sy: abs(x - y) == abs(y - x) = by(auto, ng, an)
            eq: abs(1 / y - 1 / x) * (x * y) == abs(y - x) = by(auto, am, ap, sy, id2)
            sq: x * (x / 2) <= x * y = L.real_le_lmul(xge, yle)
            sq2: x * x / 2 <= x * y = linarith(sq)
            if e <= abs(1 / y - 1 / x):
                big: e <= abs(1 / y - 1 / x) = auto
                ege: 0 <= e = linarith(he)
                qge: 0 <= x * x / 2 = linarith(h2)
                pr: e * (x * x / 2) <= abs(1 / y - 1 / x) * (x * y) = L.real_le_mul2(ege, big, qge, sq2)
                bad: False = linarith(pr, eq, b2)
            small: abs(1 / y - 1 / x) < e = by(auto)
            res: 0 < y and abs(1 / y - 1 / x) < e = L.conjI(y0, small)
    al: all(implies(abs(y - x) < min(x / 2, e * (x * x / 2)), 0 < y and abs(1 / y - 1 / x) < e) for y in real) = auto
    both: 0 < min(x / 2, e * (x * x / 2)) and all(implies(abs(y - x) < min(x / 2, e * (x * x / 2)), 0 < y and abs(1 / y - 1 / x) < e) for y in real) = L.conjI(d0, al)
    return by(both, witness=min(x / 2, e * (x * x / 2)))


# Small facts on reciprocals and absolute values.

@theorem(theory="polish_spaces")
def polish_inv_cancel(x: real):
    """A positive number times its reciprocal is one."""
    given(hx=0 < x)
    show(1 / x * x == 1)
    nz: ~(x == 0) = linarith(hx)
    return by(L.real_div_rmul, nz)


@theorem(theory="polish_spaces")
def polish_abs_swap(x: real, y: real):
    """The absolute difference is symmetric."""
    show(abs(x - y) == abs(y - x))
    ng: x - y == -(y - x) = linarith
    an: abs(-(y - x)) == abs(y - x) = L.real_abs_neg
    return by(auto, ng, an)


@theorem(theory="polish_spaces")
def polish_le_abs(x: real):
    """A number lies between minus and plus its absolute value."""
    show(-abs(x) <= x and x <= abs(x))
    bb: (abs(x) <= abs(x)) == (-abs(x) <= x and x <= abs(x)) = L.real_abs_bounds
    r: abs(x) <= abs(x) = linarith
    return by(auto, bb, r)


@theorem(theory="polish_spaces")
def polish_abs_triangle(x: real, y: real, z: real):
    """The triangle inequality for absolute differences."""
    show(abs(x - z) <= abs(x - y) + abs(y - z))
    a: -abs(x - y) <= x - y and x - y <= abs(x - y) = L.polish_le_abs
    b: -abs(y - z) <= y - z and y - z <= abs(y - z) = L.polish_le_abs
    a1: -abs(x - y) <= x - y = L.conjD1(a)
    a2: x - y <= abs(x - y) = L.conjD2(a)
    b1: -abs(y - z) <= y - z = L.conjD1(b)
    b2: y - z <= abs(y - z) = L.conjD2(b)
    l: -(abs(x - y) + abs(y - z)) <= x - z = linarith(a1, b1)
    u: x - z <= abs(x - y) + abs(y - z) = linarith(a2, b2)
    bb: (abs(x - z) <= abs(x - y) + abs(y - z)) == (-(abs(x - y) + abs(y - z)) <= x - z and x - z <= abs(x - y) + abs(y - z)) = L.real_abs_bounds
    return by(auto, bb, l, u)


@theorem(theory="polish_spaces")
def polish_abs_lt_intro(x: real, y: real, p: real, q: real, d: real, c: real):
    """Two numbers within p of each other in both directions differ by less than any bound above p."""
    given(h1=x <= p + y, h2=y <= q + x, e=q == p, h3=p < d, h4=d <= c)
    show(abs(x - y) < c)
    lm: (abs(x - y) < c) == (-c < x - y and x - y < c) = L.real_abs_lt
    a: -c < x - y = linarith(h2, e, h3, h4)
    b: x - y < c = linarith(h1, h3, h4)
    return by(auto, lm, a, b)


@theorem(theory="polish_spaces")
def polish_recip_bound(x: real, B: real):
    """A positive number whose reciprocal is at most B is at least 1 / B."""
    given(hx=0 < x, hB=0 < B, h=1 / x <= B)
    show(1 / B <= x)
    cx: 1 / x * x == 1 = L.polish_inv_cancel(hx)
    cB: 1 / B * B == 1 = L.polish_inv_cancel(hB)
    nx: 0 <= x = linarith(hx)
    m: x * (1 / x) <= x * B = L.real_le_lmul(nx, h)
    r1: 1 <= x * B = linarith(m, cx)
    if x < 1 / B:
        lt: x < 1 / B = auto
        dp: 0 < 1 / B - x = linarith(lt)
        mp: 0 < B * (1 / B - x) = L.real_lt_mul(hB, dp)
        ex: B * (1 / B - x) == B * (1 / B) - B * x = ring
        m2: B * x < B * (1 / B) = linarith(mp, ex)
        e1: B * (1 / B) == 1 / B * B = ring
        e2: B * x == x * B = ring
        bad: False = linarith(m2, e1, e2, cB, r1)
    nl: ~(x < 1 / B) = auto
    return linarith(nl)


# Completeness of the metric on an open set.

@theorem(theory="polish_spaces")
def polish_open_complete(m: "'a metric", U: Set[a], C: Set[a], k: "'a metric"):
    """The metric d(x, y) + abs(1 / d(x, C) - 1 / d(y, C)) on the complement U of C is complete."""
    given(hm=mcomplete(m), um=U <= mspace(m), cm=C <= mspace(m), ne=any(c in C for c in pts_a), fpos=all(implies(x in U, 0 < inf({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)})) for x in pts_a), ce=all((c in C) == (c in mspace(m) and ~(c in U)) for c in pts_a), ksp=mspace(k) == U, kv=all(all(mdist(k, Pair(y, z)) == (mdist(m, Pair(y, z)) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}))) for z in pts_a) for y in pts_a))
    show(mcomplete(k))
    for v in pt_seqs:
        if mcauchy(k, v):
            cv: mcauchy(k, v) = auto
            cp: all(v(n) in mspace(k) for n in nat) and all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(k, Pair(v(i), v(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real) = by(L.polish_mcauchy_parts, cv)
            vk: all(v(n) in mspace(k) for n in nat) = L.conjD1(cp)
            cc: all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(k, Pair(v(i), v(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real) = L.conjD2(cp)
            for n in nat:
                v1: v(n) in mspace(k) = vk(n)
                v2: v(n) in U = by(v1, ksp)
                v3: v(n) in mspace(m) = by(L.subsetE, um, v2)
            vu: all(v(n) in U for n in nat) = by(auto, vk, ksp)
            for n in nat:
                a1: v(n) in U = vu(n)
                a2: v(n) in mspace(m) = by(L.subsetE, um, a1)
            vm: all(v(n) in mspace(m) for n in nat) = auto
            # the distances of the sequence in m are smaller, so it is Cauchy there
            for e in real:
                if 0 < e:
                    e0: 0 < e = auto
                    i0: implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(k, Pair(v(i), v(j))) < e)) for i in nat for j in nat) for N in nat)) = cc(e)
                    exN: any(all(implies(N <= i, implies(N <= j, mdist(k, Pair(v(i), v(j))) < e)) for i in nat for j in nat) for N in nat) = by(i0, e0)
                    N, hN = choose(exN)
                    for i in nat:
                        for j in nat:
                            if N <= i and N <= j:
                                li: N <= i = auto
                                lj: N <= j = auto
                                h1: implies(N <= i, implies(N <= j, mdist(k, Pair(v(i), v(j))) < e)) = hN(i, j)
                                h2: mdist(k, Pair(v(i), v(j))) < e = by(h1, li, lj)
                                w: mdist(k, Pair(v(i), v(j))) == (mdist(m, Pair(v(i), v(j))) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(i), c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(j), c)) for c in pts_a)}))) = by(kv)
                                an: 0 <= abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(i), c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(j), c)) for c in pts_a)})) = L.real_abs_pos
                                h3: mdist(m, Pair(v(i), v(j))) < e = linarith(h2, w, an)
                    res: any(all(implies(N <= i, implies(N <= j, mdist(m, Pair(v(i), v(j))) < e)) for i in nat for j in nat) for N in nat) = by(auto, witness=N)
            gc: all(implies(0 < e, any(all(implies(N <= i, implies(N <= j, mdist(m, Pair(v(i), v(j))) < e)) for i in nat for j in nat) for N in nat)) for e in real) = auto
            gcau: mcauchy(m, v) = by(L.mcauchy_def, vm, gc)
            cmm: all(implies(mcauchy(m, q), any(limitin(mtopology(m), q, l, sequentially) for l in pts_a)) for q in pt_seqs) = by(L.mcomplete_def, hm)
            ia: implies(mcauchy(m, v), any(limitin(mtopology(m), v, l, sequentially) for l in pts_a)) = cmm(v)
            lex: any(limitin(mtopology(m), v, l, sequentially) for l in pts_a) = by(ia, gcau)
            l, hl = choose(lex)
            lm: l in mspace(m) and all(implies(0 < e, any(all(implies(N <= n, v(n) in mspace(m) and mdist(m, Pair(v(n), l)) < e) for n in nat) for N in nat)) for e in real) = by(L.polish_limitin_seq, hl)
            l1: l in mspace(m) = L.conjD1(lm)
            l2: all(implies(0 < e, any(all(implies(N <= n, v(n) in mspace(m) and mdist(m, Pair(v(n), l)) < e) for n in nat) for N in nat)) for e in real) = L.conjD2(lm)
            # the reciprocal distances stay bounded, so the limit is not in the complement
            one: 0 < real(1) = linarith
            j0: implies(0 < real(1), any(all(implies(N <= i, implies(N <= j, mdist(k, Pair(v(i), v(j))) < real(1))) for i in nat for j in nat) for N in nat)) = cc(real(1))
            ex1: any(all(implies(N <= i, implies(N <= j, mdist(k, Pair(v(i), v(j))) < real(1))) for i in nat for j in nat) for N in nat) = by(j0, one)
            N0, hN0 = choose(ex1)
            B = 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)}) + 1
            a0: v(N0) in U = vu(N0)
            p0: implies(v(N0) in U, 0 < inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)})) = fpos(v(N0))
            p1: 0 < inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)}) = by(p0, a0)
            z1: 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)}) * inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)}) == 1 = L.polish_inv_cancel(p1)
            ip: 0 < 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)}) = L.real_lt_div(one, p1)
            bpos: 0 < 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)}) + 1 = linarith(ip)
            for n in nat:
                if N0 <= n:
                    ln: N0 <= n = auto
                    l0: N0 <= N0 = linarith
                    h1: implies(N0 <= n, implies(N0 <= N0, mdist(k, Pair(v(n), v(N0))) < real(1))) = hN0(n, N0)
                    h2: mdist(k, Pair(v(n), v(N0))) < real(1) = by(h1, ln, l0)
                    w: mdist(k, Pair(v(n), v(N0))) == (mdist(m, Pair(v(n), v(N0))) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)}))) = by(kv)
                    an: v(n) in mspace(m) = vm(n)
                    a1: v(N0) in mspace(m) = vm(N0)
                    nn: 0 <= mdist(m, Pair(v(n), v(N0))) = L.mdist_pos_le(an, a1)
                    la: -abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)})) <= 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)}) and 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)}) <= abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)})) = L.polish_le_abs
                    ab: 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)}) <= abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)})) = L.conjD2(la)
                    bd: 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) <= 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)}) + 1 = linarith(h2, w, nn, ab)
                    a2: v(n) in U = vu(n)
                    q0: implies(v(n) in U, 0 < inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)})) = fpos(v(n))
                    q1: 0 < inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) = by(q0, a2)
                    low: 1 / (1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)}) + 1) <= inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) = L.polish_recip_bound(q1, bpos, bd)
            lows: all(implies(N0 <= n, 1 / (1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)}) + 1) <= inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)})) for n in nat) = auto
            for e in real:
                if 0 < e:
                    e0: 0 < e = auto
                    j1: implies(0 < e, any(all(implies(N <= n, v(n) in mspace(m) and mdist(m, Pair(v(n), l)) < e) for n in nat) for N in nat)) = l2(e)
                    exN: any(all(implies(N <= n, v(n) in mspace(m) and mdist(m, Pair(v(n), l)) < e) for n in nat) for N in nat) = by(j1, e0)
                    N, hN = choose(exN)
                    n = N + N0
                    b1: N <= N + N0 = linarith
                    b2: N0 <= N + N0 = linarith
                    k1: implies(N <= N + N0, v(N + N0) in mspace(m) and mdist(m, Pair(v(N + N0), l)) < e) = hN(N + N0)
                    k2: v(N + N0) in mspace(m) and mdist(m, Pair(v(N + N0), l)) < e = by(k1, b1)
                    k3: mdist(m, Pair(v(N + N0), l)) < e = L.conjD2(k2)
                    k4: v(N + N0) in mspace(m) = L.conjD1(k2)
                    k5: implies(N0 <= N + N0, 1 / (1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)}) + 1) <= inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N + N0), c)) for c in pts_a)})) = lows(N + N0)
                    k6: 1 / (1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)}) + 1) <= inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N + N0), c)) for c in pts_a)}) = by(k5, b2)
                    lip: inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N + N0), c)) for c in pts_a)}) <= mdist(m, Pair(v(N + N0), l)) + inf({t for t in real if any(c in C and t == mdist(m, Pair(l, c)) for c in pts_a)}) = L.polish_setdist_lipschitz(cm, ne, k4, l1)
                    r: 1 / (1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)}) + 1) <= inf({t for t in real if any(c in C and t == mdist(m, Pair(l, c)) for c in pts_a)}) + e = linarith(k6, lip, k3)
            qs: all(implies(0 < e, 1 / (1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)}) + 1) <= inf({t for t in real if any(c in C and t == mdist(m, Pair(l, c)) for c in pts_a)}) + e) for e in real) = auto
            fl: 1 / (1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)}) + 1) <= inf({t for t in real if any(c in C and t == mdist(m, Pair(l, c)) for c in pts_a)}) = L.polish_le_epsilon(qs)
            bi: 0 < 1 / (1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(N0), c)) for c in pts_a)}) + 1) = L.real_lt_div(one, bpos)
            flpos: 0 < inf({t for t in real if any(c in C and t == mdist(m, Pair(l, c)) for c in pts_a)}) = linarith(fl, bi)
            if ~(l in U):
                nu: ~(l in U) = auto
                cl: (l in C) == (l in mspace(m) and ~(l in U)) = ce(l)
                lc: l in C = by(auto, cl, l1, nu)
                z2: inf({t for t in real if any(c in C and t == mdist(m, Pair(l, c)) for c in pts_a)}) <= mdist(m, Pair(l, l)) = L.polish_setdist_le(cm, l1, lc)
                z3: mdist(m, Pair(l, l)) == 0 = L.polish_mdist_refl(l1)
                bad: False = linarith(z2, z3, flpos)
            lu: l in U = auto
            lk: l in mspace(k) = by(lu, ksp)
            for e in real:
                if 0 < e:
                    e0: 0 < e = auto
                    h2: 0 < e / 2 = linarith
                    nx: any(0 < d and all(implies(abs(y - inf({t for t in real if any(c in C and t == mdist(m, Pair(l, c)) for c in pts_a)})) < d, 0 < y and abs(1 / y - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(l, c)) for c in pts_a)})) < e / 2) for y in real) for d in real) = L.polish_inv_near(flpos, h2)
                    d, hd = choose(nx)
                    d0: 0 < d = auto
                    dn: all(implies(abs(y - inf({t for t in real if any(c in C and t == mdist(m, Pair(l, c)) for c in pts_a)})) < d, 0 < y and abs(1 / y - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(l, c)) for c in pts_a)})) < e / 2) for y in real) = auto
                    mm: (0 < min(d, e / 2)) == (0 < d and 0 < e / 2) = L.real_lt_min
                    t0: 0 < min(d, e / 2) = by(auto, mm, d0, h2)
                    j1: implies(0 < min(d, e / 2), any(all(implies(N <= n, v(n) in mspace(m) and mdist(m, Pair(v(n), l)) < min(d, e / 2)) for n in nat) for N in nat)) = l2(min(d, e / 2))
                    exN: any(all(implies(N <= n, v(n) in mspace(m) and mdist(m, Pair(v(n), l)) < min(d, e / 2)) for n in nat) for N in nat) = by(j1, t0)
                    N, hN = choose(exN)
                    for n in nat:
                        if N <= n:
                            ln: N <= n = auto
                            h1: implies(N <= n, v(n) in mspace(m) and mdist(m, Pair(v(n), l)) < min(d, e / 2)) = hN(n)
                            h3: v(n) in mspace(m) and mdist(m, Pair(v(n), l)) < min(d, e / 2) = by(h1, ln)
                            h4: mdist(m, Pair(v(n), l)) < min(d, e / 2) = L.conjD2(h3)
                            h5: v(n) in mspace(m) = L.conjD1(h3)
                            m1: min(d, e / 2) <= d = L.polish_min_le_left
                            m2: min(d, e / 2) <= e / 2 = L.polish_min_le_right
                            l3: inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) <= mdist(m, Pair(v(n), l)) + inf({t for t in real if any(c in C and t == mdist(m, Pair(l, c)) for c in pts_a)}) = L.polish_setdist_lipschitz(cm, ne, h5, l1)
                            l4: inf({t for t in real if any(c in C and t == mdist(m, Pair(l, c)) for c in pts_a)}) <= mdist(m, Pair(l, v(n))) + inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) = L.polish_setdist_lipschitz(cm, ne, l1, h5)
                            sy: mdist(m, Pair(l, v(n))) == mdist(m, Pair(v(n), l)) = L.mdist_sym(l1, h5)
                            ap: abs(inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) - inf({t for t in real if any(c in C and t == mdist(m, Pair(l, c)) for c in pts_a)})) < d = by(L.polish_abs_lt_intro, l3, l4, sy, h4, m1)
                            i2: implies(abs(inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) - inf({t for t in real if any(c in C and t == mdist(m, Pair(l, c)) for c in pts_a)})) < d, 0 < inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) and abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(l, c)) for c in pts_a)})) < e / 2) = dn(inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}))
                            i3: 0 < inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) and abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(l, c)) for c in pts_a)})) < e / 2 = by(i2, ap)
                            i4: abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(l, c)) for c in pts_a)})) < e / 2 = L.conjD2(i3)
                            w: mdist(k, Pair(v(n), l)) == (mdist(m, Pair(v(n), l)) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(v(n), c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(l, c)) for c in pts_a)}))) = by(kv)
                            h6: mdist(k, Pair(v(n), l)) < e = linarith(w, h4, m2, i4)
                            vn: v(n) in mspace(k) = vk(n)
                            h7: v(n) in mspace(k) and mdist(k, Pair(v(n), l)) < e = L.conjI(vn, h6)
                    res: any(all(implies(N <= n, v(n) in mspace(k) and mdist(k, Pair(v(n), l)) < e) for n in nat) for N in nat) = by(auto, witness=N)
            lim2: all(implies(0 < e, any(all(implies(N <= n, v(n) in mspace(k) and mdist(k, Pair(v(n), l)) < e) for n in nat) for N in nat)) for e in real) = auto
            ls: limitin(mtopology(k), v, l, sequentially) == (l in mspace(k) and all(implies(0 < e, any(all(implies(N <= n, v(n) in mspace(k) and mdist(k, Pair(v(n), l)) < e) for n in nat) for N in nat)) for e in real)) = L.polish_limitin_seq
            lim: limitin(mtopology(k), v, l, sequentially) = by(auto, ls, lk, lim2)
            found: any(limitin(mtopology(k), v, q, sequentially) for q in pts_a) = by(lim, witness=l)
    al: all(implies(mcauchy(k, v), any(limitin(mtopology(k), v, q, sequentially) for q in pts_a)) for v in pt_seqs) = auto
    return by(L.mcomplete_def, al)


@theorem(theory="polish_spaces")
def polish_open_topology(m: "'a metric", U: Set[a], C: Set[a], k: "'a metric"):
    """The metric d(x, y) + abs(1 / d(x, C) - 1 / d(y, C)) induces the subspace topology of U."""
    given(um=U <= mspace(m), ou=open_in(mtopology(m), U), cm=C <= mspace(m), ne=any(c in C for c in pts_a), fpos=all(implies(x in U, 0 < inf({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)})) for x in pts_a), ksp=mspace(k) == U, kv=all(all(mdist(k, Pair(y, z)) == (mdist(m, Pair(y, z)) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}))) for z in pts_a) for y in pts_a))
    show(mtopology(k) == subtopology(mtopology(m), U))
    for W in polish_sets:
        okW: open_in(mtopology(k), W) == (W <= mspace(k) and all(implies(y in W, any(0 < r and mball(k, Pair(y, r)) <= W for r in real)) for y in pts_a)) = L.open_in_mtopology
        sm: mtopology(submetric(m, U)) == subtopology(mtopology(m), U) = L.mtopology_submetric
        okS: open_in(mtopology(submetric(m, U)), W) == (W <= mspace(submetric(m, U)) and all(implies(y in W, any(0 < r and mball(submetric(m, U), Pair(y, r)) <= W for r in real)) for y in pts_a)) = L.open_in_mtopology
        sp: mspace(submetric(m, U)) == U & mspace(m) = L.mspace_submetric
        for y in pts_a:
            mi: (y in U & mspace(m)) == (y in U and y in mspace(m)) = L.member_inter_iff
            if y in U:
                yy: y in U = auto
                my: y in mspace(m) = by(L.subsetE, um, yy)
            sub0: implies(y in U, y in mspace(m)) = auto
            iff: (y in U & mspace(m)) == (y in U) = by(auto, mi, sub0)
        same: all((y in U & mspace(m)) == (y in U) for y in pts_a) = auto
        inter: U & mspace(m) == U = by(L.member_ext, same)
        sp2: mspace(submetric(m, U)) == U = by(sp, inter)
        if open_in(mtopology(k), W):
            wk: open_in(mtopology(k), W) = auto
            d: W <= mspace(k) and all(implies(y in W, any(0 < r and mball(k, Pair(y, r)) <= W for r in real)) for y in pts_a) = by(auto, okW, wk)
            wsub0: W <= mspace(k) = L.conjD1(d)
            wu: W <= U = by(wsub0, ksp)
            wsm: W <= mspace(submetric(m, U)) = by(wu, sp2)
            balls: all(implies(y in W, any(0 < r and mball(k, Pair(y, r)) <= W for r in real)) for y in pts_a) = L.conjD2(d)
            for y in pts_a:
                if y in W:
                    yw: y in W = auto
                    yu: y in U = by(L.subsetE, wu, yw)
                    ym: y in mspace(m) = by(L.subsetE, um, yu)
                    i0: implies(y in W, any(0 < r and mball(k, Pair(y, r)) <= W for r in real)) = balls(y)
                    ex: any(0 < r and mball(k, Pair(y, r)) <= W for r in real) = by(i0, yw)
                    r, hr = choose(ex)
                    r0: 0 < r = auto
                    rb: mball(k, Pair(y, r)) <= W = auto
                    p0: implies(y in U, 0 < inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)})) = fpos(y)
                    fy: 0 < inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) = by(p0, yu)
                    h2: 0 < r / 2 = linarith
                    nx: any(0 < d and all(implies(abs(t - inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)})) < d, 0 < t and abs(1 / t - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)})) < r / 2) for t in real) for d in real) = L.polish_inv_near(fy, h2)
                    dd, hd = choose(nx)
                    d0: 0 < dd = auto
                    dn: all(implies(abs(t - inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)})) < dd, 0 < t and abs(1 / t - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)})) < r / 2) for t in real) = auto
                    mm: (0 < min(dd, r / 2)) == (0 < dd and 0 < r / 2) = L.real_lt_min
                    t0: 0 < min(dd, r / 2) = by(auto, mm, d0, h2)
                    for z in pts_a:
                        if z in mball(submetric(m, U), Pair(y, min(dd, r / 2))):
                            zb: z in mball(submetric(m, U), Pair(y, min(dd, r / 2))) = auto
                            ib: (z in mball(submetric(m, U), Pair(y, min(dd, r / 2)))) == (y in mspace(submetric(m, U)) and z in mspace(submetric(m, U)) and mdist(submetric(m, U), Pair(y, z)) < min(dd, r / 2)) = L.in_mball
                            zd: y in mspace(submetric(m, U)) and z in mspace(submetric(m, U)) and mdist(submetric(m, U), Pair(y, z)) < min(dd, r / 2) = by(auto, ib, zb)
                            z1: z in mspace(submetric(m, U)) = by(blast, zd)
                            zu: z in U = by(z1, sp2)
                            zm: z in mspace(m) = by(L.subsetE, um, zu)
                            md: mdist(submetric(m, U)) == mdist(m) = L.mdist_submetric
                            dl: mdist(submetric(m, U), Pair(y, z)) < min(dd, r / 2) = by(blast, zd)
                            dm: mdist(m, Pair(y, z)) < min(dd, r / 2) = by(dl, md)
                            m1: min(dd, r / 2) <= dd = L.polish_min_le_left
                            m2: min(dd, r / 2) <= r / 2 = L.polish_min_le_right
                            l3: inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}) <= mdist(m, Pair(z, y)) + inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) = L.polish_setdist_lipschitz(cm, ne, zm, ym)
                            l4: inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) <= mdist(m, Pair(y, z)) + inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}) = L.polish_setdist_lipschitz(cm, ne, ym, zm)
                            sy: mdist(m, Pair(z, y)) == mdist(m, Pair(y, z)) = L.mdist_sym(zm, ym)
                            sy2: mdist(m, Pair(y, z)) == mdist(m, Pair(z, y)) = L.mdist_sym(ym, zm)
                            dm2: mdist(m, Pair(z, y)) < min(dd, r / 2) = by(sy, dm)
                            ap: abs(inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}) - inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)})) < dd = by(L.polish_abs_lt_intro, l3, l4, sy2, dm2, m1)
                            i2: implies(abs(inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}) - inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)})) < dd, 0 < inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}) and abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)})) < r / 2) = dn(inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}))
                            i3: 0 < inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}) and abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)})) < r / 2 = by(i2, ap)
                            i4: abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)})) < r / 2 = L.conjD2(i3)
                            sw: abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)})) == abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)})) = L.polish_abs_swap
                            w: mdist(k, Pair(y, z)) == (mdist(m, Pair(y, z)) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}))) = by(kv)
                            dk: mdist(k, Pair(y, z)) < r = linarith(w, sw, i4, dm, m2)
                            yk: y in mspace(k) = by(yu, ksp)
                            zk: z in mspace(k) = by(zu, ksp)
                            ibk: (z in mball(k, Pair(y, r))) == (y in mspace(k) and z in mspace(k) and mdist(k, Pair(y, z)) < r) = L.in_mball
                            zbk: z in mball(k, Pair(y, r)) = by(auto, ibk, yk, zk, dk)
                            zw: z in W = by(L.subsetE, rb, zbk)
                    s0: all(implies(z in mball(submetric(m, U), Pair(y, min(dd, r / 2))), z in W) for z in pts_a) = auto
                    bs: mball(submetric(m, U), Pair(y, min(dd, r / 2))) <= W = by(L.subsetI, s0)
                    both: 0 < min(dd, r / 2) and mball(submetric(m, U), Pair(y, min(dd, r / 2))) <= W = L.conjI(t0, bs)
                    res: any(0 < c and mball(submetric(m, U), Pair(y, c)) <= W for c in real) = by(both, witness=min(dd, r / 2))
            bl: all(implies(y in W, any(0 < r and mball(submetric(m, U), Pair(y, r)) <= W for r in real)) for y in pts_a) = auto
            os: open_in(mtopology(submetric(m, U)), W) = by(auto, okS, wsm, bl)
            o1: open_in(subtopology(mtopology(m), U), W) = by(os, sm)
        if open_in(subtopology(mtopology(m), U), W):
            ws: open_in(subtopology(mtopology(m), U), W) = auto
            os: open_in(mtopology(submetric(m, U)), W) = by(ws, sm)
            d: W <= mspace(submetric(m, U)) and all(implies(y in W, any(0 < r and mball(submetric(m, U), Pair(y, r)) <= W for r in real)) for y in pts_a) = by(auto, okS, os)
            wsub0: W <= mspace(submetric(m, U)) = L.conjD1(d)
            wu: W <= U = by(wsub0, sp2)
            wk: W <= mspace(k) = by(wu, ksp)
            balls: all(implies(y in W, any(0 < r and mball(submetric(m, U), Pair(y, r)) <= W for r in real)) for y in pts_a) = L.conjD2(d)
            for y in pts_a:
                if y in W:
                    yw: y in W = auto
                    yu: y in U = by(L.subsetE, wu, yw)
                    ym: y in mspace(m) = by(L.subsetE, um, yu)
                    i0: implies(y in W, any(0 < r and mball(submetric(m, U), Pair(y, r)) <= W for r in real)) = balls(y)
                    ex: any(0 < r and mball(submetric(m, U), Pair(y, r)) <= W for r in real) = by(i0, yw)
                    r, hr = choose(ex)
                    r0: 0 < r = auto
                    rb: mball(submetric(m, U), Pair(y, r)) <= W = auto
                    for z in pts_a:
                        if z in mball(k, Pair(y, r)):
                            zb: z in mball(k, Pair(y, r)) = auto
                            ib: (z in mball(k, Pair(y, r))) == (y in mspace(k) and z in mspace(k) and mdist(k, Pair(y, z)) < r) = L.in_mball
                            zd: y in mspace(k) and z in mspace(k) and mdist(k, Pair(y, z)) < r = by(auto, ib, zb)
                            z1: z in mspace(k) = by(blast, zd)
                            zu: z in U = by(z1, ksp)
                            zm: z in mspace(m) = by(L.subsetE, um, zu)
                            dk: mdist(k, Pair(y, z)) < r = by(blast, zd)
                            w: mdist(k, Pair(y, z)) == (mdist(m, Pair(y, z)) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}))) = by(kv)
                            an: 0 <= abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)})) = L.real_abs_pos
                            dm: mdist(m, Pair(y, z)) < r = linarith(dk, w, an)
                            md: mdist(submetric(m, U)) == mdist(m) = L.mdist_submetric
                            dsm: mdist(submetric(m, U), Pair(y, z)) < r = by(dm, md)
                            ys: y in mspace(submetric(m, U)) = by(yu, sp2)
                            zs: z in mspace(submetric(m, U)) = by(zu, sp2)
                            ibs: (z in mball(submetric(m, U), Pair(y, r))) == (y in mspace(submetric(m, U)) and z in mspace(submetric(m, U)) and mdist(submetric(m, U), Pair(y, z)) < r) = L.in_mball
                            zbs: z in mball(submetric(m, U), Pair(y, r)) = by(auto, ibs, ys, zs, dsm)
                            zw: z in W = by(L.subsetE, rb, zbs)
                    s0: all(implies(z in mball(k, Pair(y, r)), z in W) for z in pts_a) = auto
                    bs: mball(k, Pair(y, r)) <= W = by(L.subsetI, s0)
                    both: 0 < r and mball(k, Pair(y, r)) <= W = L.conjI(r0, bs)
                    res: any(0 < c and mball(k, Pair(y, c)) <= W for c in real) = by(both, witness=r)
            bl: all(implies(y in W, any(0 < r and mball(k, Pair(y, r)) <= W for r in real)) for y in pts_a) = auto
            o2: open_in(mtopology(k), W) = by(auto, okW, wk, bl)
        i1: implies(open_in(mtopology(k), W), open_in(subtopology(mtopology(m), U), W)) = auto
        i2: implies(open_in(subtopology(mtopology(m), U), W), open_in(mtopology(k), W)) = auto
        eqv: open_in(mtopology(k), W) == open_in(subtopology(mtopology(m), U), W) = by(taut, i1, i2)
    all_eq: all(open_in(mtopology(k), W) == open_in(subtopology(mtopology(m), U), W) for W in polish_sets) = auto
    return by(L.topology_eq, all_eq)


# Open subsets of a complete metric space carry a complete metric.

@theorem(theory="polish_spaces")
def polish_open_complement_metric(m: "'a metric", U: Set[a], C: Set[a]):
    """An open subset of a complete metric space, not the whole space, has a complete metric for its topology."""
    given(hm=mcomplete(m), ou=open_in(mtopology(m), U), ce=all((c in C) == (c in mspace(m) and ~(c in U)) for c in pts_a), ne=any(c in C for c in pts_a))
    show(any(mcomplete(k) and mtopology(k) == subtopology(mtopology(m), U) for k in metrics))
    od: U <= mspace(m) and all(implies(z in U, any(0 < r and mball(m, Pair(z, r)) <= U for r in real)) for z in pts_a) = by(L.open_in_mtopology, ou)
    um: U <= mspace(m) = L.conjD1(od)
    od2: all(implies(z in U, any(0 < r and mball(m, Pair(z, r)) <= U for r in real)) for z in pts_a) = L.conjD2(od)
    for c in pts_a:
        cc: (c in C) == (c in mspace(m) and ~(c in U)) = ce(c)
        if c in C:
            cin: c in C = auto
            cm0: c in mspace(m) = by(auto, cc, cin)
    cm1: all(implies(c in C, c in mspace(m)) for c in pts_a) = auto
    cm: C <= mspace(m) = by(L.subsetI, cm1)
    # the distance to the complement is positive on U
    for x in pts_a:
        if x in U:
            xu: x in U = auto
            xm: x in mspace(m) = by(L.subsetE, um, xu)
            i0: implies(x in U, any(0 < r and mball(m, Pair(x, r)) <= U for r in real)) = od2(x)
            ex: any(0 < r and mball(m, Pair(x, r)) <= U for r in real) = by(i0, xu)
            r, hr = choose(ex)
            r0: 0 < r = auto
            rb: mball(m, Pair(x, r)) <= U = auto
            for c in pts_a:
                if c in C:
                    cin: c in C = auto
                    cc: (c in C) == (c in mspace(m) and ~(c in U)) = ce(c)
                    cp: c in mspace(m) and ~(c in U) = by(auto, cc, cin)
                    cmm: c in mspace(m) = L.conjD1(cp)
                    cnu: ~(c in U) = L.conjD2(cp)
                    if mdist(m, Pair(x, c)) < r:
                        lt: mdist(m, Pair(x, c)) < r = auto
                        ib: (c in mball(m, Pair(x, r))) == (x in mspace(m) and c in mspace(m) and mdist(m, Pair(x, c)) < r) = L.in_mball
                        inb: c in mball(m, Pair(x, r)) = by(auto, ib, xm, cmm, lt)
                        cu: c in U = by(L.subsetE, rb, inb)
                        bad: False = by(blast, cu, cnu)
                    nl: ~(mdist(m, Pair(x, c)) < r) = auto
                    ge: r <= mdist(m, Pair(x, c)) = linarith(nl)
            al: all(implies(c in C, r <= mdist(m, Pair(x, c))) for c in pts_a) = auto
            rf: r <= inf({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}) = L.polish_le_setdist(ne, al)
            pos: 0 < inf({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}) = linarith(r0, rf)
    fpos: all(implies(x in U, 0 < inf({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)})) for x in pts_a) = auto
    d2 = Fn["('a, 'a) prod", real](lambda q: mdist(m, Pair(pair_fst(q), pair_snd(q))) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(pair_fst(q), c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(pair_snd(q), c)) for c in pts_a)})))
    for y in pts_a:
        for z in pts_a:
            e1: pair_fst(Pair(y, z)) == y = L.pair_fst_def_1
            e2: pair_snd(Pair(y, z)) == z = L.pair_snd_def_1
            val: d2(Pair(y, z)) == (mdist(m, Pair(y, z)) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}))) = by(e1, e2)
    vals: all(all(d2(Pair(y, z)) == (mdist(m, Pair(y, z)) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}))) for z in pts_a) for y in pts_a) = auto
    for y in pts_a:
        for z in pts_a:
            if y in U and z in U:
                ys: y in U = auto
                zs: z in U = auto
                ym: y in mspace(m) = by(L.subsetE, um, ys)
                zm: z in mspace(m) = by(L.subsetE, um, zs)
                v: d2(Pair(y, z)) == (mdist(m, Pair(y, z)) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}))) = by(vals)
                v2: d2(Pair(z, y)) == (mdist(m, Pair(z, y)) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}))) = by(vals)
                nn: 0 <= mdist(m, Pair(y, z)) = L.mdist_pos_le(ym, zm)
                an: 0 <= abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)})) = L.real_abs_pos
                r1: 0 <= d2(Pair(y, z)) = linarith(v, nn, an)
    p1: all(all(implies(y in U and z in U, 0 <= d2(Pair(y, z))) for z in pts_a) for y in pts_a) = auto
    for y in pts_a:
        for z in pts_a:
            if y in U and z in U:
                ys: y in U = auto
                zs: z in U = auto
                ym: y in mspace(m) = by(L.subsetE, um, ys)
                zm: z in mspace(m) = by(L.subsetE, um, zs)
                v: d2(Pair(y, z)) == (mdist(m, Pair(y, z)) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}))) = by(vals)
                e0: (mdist(m, Pair(y, z)) == 0) == (y == z) = L.mdist_eq_0(ym, zm)
                nn: 0 <= mdist(m, Pair(y, z)) = L.mdist_pos_le(ym, zm)
                an: 0 <= abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)})) = L.real_abs_pos
                if d2(Pair(y, z)) == 0:
                    z0: d2(Pair(y, z)) == 0 = auto
                    dz: mdist(m, Pair(y, z)) == 0 = linarith(z0, v, nn, an)
                    yz: y == z = by(auto, e0, dz)
                if y == z:
                    q: y == z = auto
                    dz: mdist(m, Pair(y, z)) == 0 = by(auto, e0, q)
                    hh: 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) == 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}) = by(q)
                    ha: 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}) == 0 = linarith(hh)
                    zz: (abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)})) == 0) == (1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}) == 0) = L.real_abs_zero
                    az: abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)})) == 0 = by(auto, zz, ha)
                    z1: d2(Pair(y, z)) == 0 = linarith(v, dz, az)
                r2: (d2(Pair(y, z)) == 0) == (y == z) = auto
    p2: all(all(implies(y in U and z in U, (d2(Pair(y, z)) == 0) == (y == z)) for z in pts_a) for y in pts_a) = auto
    for y in pts_a:
        for z in pts_a:
            if y in U and z in U:
                ys: y in U = auto
                zs: z in U = auto
                ym: y in mspace(m) = by(L.subsetE, um, ys)
                zm: z in mspace(m) = by(L.subsetE, um, zs)
                v: d2(Pair(y, z)) == (mdist(m, Pair(y, z)) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}))) = by(vals)
                v2: d2(Pair(z, y)) == (mdist(m, Pair(z, y)) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}))) = by(vals)
                sy: mdist(m, Pair(y, z)) == mdist(m, Pair(z, y)) = L.mdist_sym(ym, zm)
                ab: abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)})) == abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)})) = L.polish_abs_swap
                r3: d2(Pair(y, z)) == d2(Pair(z, y)) = linarith(v, v2, sy, ab)
    p3: all(all(implies(y in U and z in U, d2(Pair(y, z)) == d2(Pair(z, y))) for z in pts_a) for y in pts_a) = auto
    for x in pts_a:
        for y in pts_a:
            for z in pts_a:
                if x in U and y in U and z in U:
                    xs: x in U = auto
                    ys: y in U = auto
                    zs: z in U = auto
                    xm: x in mspace(m) = by(L.subsetE, um, xs)
                    ym: y in mspace(m) = by(L.subsetE, um, ys)
                    zm: z in mspace(m) = by(L.subsetE, um, zs)
                    tr: mdist(m, Pair(x, z)) <= mdist(m, Pair(x, y)) + mdist(m, Pair(y, z)) = L.mdist_triangle(xm, ym, zm)
                    v1: d2(Pair(x, z)) == (mdist(m, Pair(x, z)) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}))) = by(vals)
                    v2: d2(Pair(x, y)) == (mdist(m, Pair(x, y)) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}))) = by(vals)
                    v3: d2(Pair(y, z)) == (mdist(m, Pair(y, z)) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}))) = by(vals)
                    at: abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)})) <= abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(x, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)})) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)})) = L.polish_abs_triangle
                    r4: d2(Pair(x, z)) <= d2(Pair(x, y)) + d2(Pair(y, z)) = linarith(tr, at, v1, v2, v3)
    p4: all(all(all(implies(x in U and y in U and z in U, d2(Pair(x, z)) <= d2(Pair(x, y)) + d2(Pair(y, z))) for z in pts_a) for y in pts_a) for x in pts_a) = auto
    ms: is_metric_space(Pair(U, d2)) = by(L.is_metric_space_def_1, p1, p2, p3, p4)
    k = mk_metric(Pair(U, d2))
    ksp: mspace(k) == U = L.mspace_mk_metric(ms)
    kd: mdist(k) == d2 = L.mdist_mk_metric(ms)
    for y in pts_a:
        for z in pts_a:
            k1: mdist(k, Pair(y, z)) == d2(Pair(y, z)) = by(kd)
            w1: d2(Pair(y, z)) == (mdist(m, Pair(y, z)) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}))) = by(vals)
            k2: mdist(k, Pair(y, z)) == (mdist(m, Pair(y, z)) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}))) = by(k1, w1)
    kv: all(all(mdist(k, Pair(y, z)) == (mdist(m, Pair(y, z)) + abs(1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(y, c)) for c in pts_a)}) - 1 / inf({t for t in real if any(c in C and t == mdist(m, Pair(z, c)) for c in pts_a)}))) for z in pts_a) for y in pts_a) = auto
    kc: mcomplete(k) = L.polish_open_complete(hm, um, cm, ne, fpos, ce, ksp, kv)
    ke: mtopology(k) == subtopology(mtopology(m), U) = L.polish_open_topology(um, ou, cm, ne, fpos, ksp, kv)
    both: mcomplete(k) and mtopology(k) == subtopology(mtopology(m), U) = L.conjI(kc, ke)
    res: any(mcomplete(j) and mtopology(j) == subtopology(mtopology(m), U) for j in metrics) = by(both, witness=k)


# Open subsets of a Polish space are Polish.

@theorem(theory="polish_spaces")
def polish_space_open_subset(top: "'a topology", U: Set[a]):
    """An open subset of a Polish space is Polish in the subspace topology."""
    given(hp=polish_space(top), ho=open_in(top, U))
    show(polish_space(subtopology(top, U)))
    d: separable_space(top) and completely_metrizable_space(top) = by(L.polish_space_def, hp)
    sep: separable_space(top) = L.conjD1(d)
    cm: completely_metrizable_space(top) = L.conjD2(d)
    ex: any(mcomplete(k) and top == mtopology(k) for k in metrics) = by(L.completely_metrizable_space_def, cm)
    m, hm = choose(ex)
    mc: mcomplete(m) = auto
    te: top == mtopology(m) = auto
    om: open_in(mtopology(m), U) = by(ho, te)
    od: U <= mspace(m) and all(implies(z in U, any(0 < r and mball(m, Pair(z, r)) <= U for r in real)) for z in pts_a) = by(L.open_in_mtopology, om)
    um: U <= mspace(m) = L.conjD1(od)
    if any(c in mspace(m) and ~(c in U) for c in pts_a):
        ne0: any(c in mspace(m) and ~(c in U) for c in pts_a) = auto
        C = {c for c in pts_a if c in mspace(m) and ~(c in U)}
        for c in pts_a:
            ce1: (c in C) == (c in mspace(m) and ~(c in U)) = L.member_collect
        ce: all((c in C) == (c in mspace(m) and ~(c in U)) for c in pts_a) = auto
        c0, hc0 = choose(ne0)
        mcl: (c0 in C) == (c0 in mspace(m) and ~(c0 in U)) = L.member_collect
        cin: c0 in C = by(auto, mcl, hc0)
        ne: any(c in C for c in pts_a) = by(cin, witness=c0)
        kx: any(mcomplete(k) and mtopology(k) == subtopology(mtopology(m), U) for k in metrics) = L.polish_open_complement_metric(mc, om, ce, ne)
        k, hk = choose(kx)
        kc: mcomplete(k) = auto
        kt: mtopology(k) == subtopology(mtopology(m), U) = auto
        sm: separable_space(mtopology(m)) = by(sep, te)
        sc: second_countable(mtopology(m)) = L.polish_separable_imp_second_countable(sm)
        sc2: second_countable(subtopology(mtopology(m), U)) = L.polish_second_countable_subtopology(sc)
        ss: separable_space(subtopology(mtopology(m), U)) = L.polish_second_countable_imp_separable(sc2)
        sk: separable_space(mtopology(k)) = by(ss, kt)
        ps: polish_space(mtopology(k)) = L.polish_space_mtopology(kc, sk)
        kt2: mtopology(k) == subtopology(top, U) = by(kt, te)
        res: polish_space(subtopology(top, U)) = by(ps, kt2)
    if ~any(c in mspace(m) and ~(c in U) for c in pts_a):
        none: ~any(c in mspace(m) and ~(c in U) for c in pts_a) = auto
        tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
        for c in pts_a:
            if c in mspace(m):
                cm0: c in mspace(m) = auto
                if ~(c in U):
                    nu: ~(c in U) = auto
                    both0: c in mspace(m) and ~(c in U) = L.conjI(cm0, nu)
                    w: any(c in mspace(m) and ~(c in U) for c in pts_a) = by(both0, witness=c)
                    bad: False = by(blast, none, w)
                cu: c in U = auto
        mu0: all(implies(c in mspace(m), c in U) for c in pts_a) = auto
        mu: mspace(m) <= U = by(L.subsetI, mu0)
        ueq: U == mspace(m) = by(L.subset_antisym, um, mu)
        W = mspace(m) - U
        for y in pts_a:
            df: (y in mspace(m) - U) == (y in mspace(m) and ~(y in U)) = L.member_diff
            if y in mspace(m) - U:
                a1: y in mspace(m) - U = auto
                a2: y in mspace(m) and ~(y in U) = by(auto, df, a1)
                a3: y in mspace(m) = L.conjD1(a2)
                a4: ~(y in U) = L.conjD2(a2)
                a5: y in U = by(L.subsetE, mu, a3)
                bad: False = by(blast, a4, a5)
            nw: ~(y in mspace(m) - U) = auto
        nwa: all(~(y in mspace(m) - U) for y in pts_a) = auto
        for y in pts_a:
            n1: ~(y in mspace(m) - U) = nwa(y)
            i1: implies(y in mspace(m) - U, y in mspace(m)) = by(taut, n1)
        sub0: all(implies(y in mspace(m) - U, y in mspace(m)) for y in pts_a) = auto
        wsub: mspace(m) - U <= mspace(m) = by(L.subsetI, sub0)
        for y in pts_a:
            n2: ~(y in mspace(m) - U) = nwa(y)
            i2: implies(y in mspace(m) - U, any(0 < r and mball(m, Pair(y, r)) <= mspace(m) - U for r in real)) = by(taut, n2)
        balls: all(implies(y in mspace(m) - U, any(0 < r and mball(m, Pair(y, r)) <= mspace(m) - U for r in real)) for y in pts_a) = auto
        okW: open_in(mtopology(m), mspace(m) - U) == (mspace(m) - U <= mspace(m) and all(implies(y in mspace(m) - U, any(0 < r and mball(m, Pair(y, r)) <= mspace(m) - U for r in real)) for y in pts_a)) = L.open_in_mtopology
        ow: open_in(mtopology(m), mspace(m) - U) = by(auto, okW, wsub, balls)
        ts: topspace(top) == mspace(m) = by(tp, te)
        ow2: open_in(top, topspace(top) - U) = by(ow, te, ts)
        us: U <= topspace(top) = by(um, ts)
        both: U <= topspace(top) and open_in(top, topspace(top) - U) = L.conjI(us, ow2)
        cl: closed_in(top, U) = by(L.closed_in_def, both)
        res2: polish_space(subtopology(top, U)) = L.polish_space_closed_subset(hp, cl)
    either: any(c in mspace(m) and ~(c in U) for c in pts_a) or ~any(c in mspace(m) and ~(c in U) for c in pts_a) = auto
    return by(taut, either, res, res2)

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
    ('polish_seq_dist_le', {'name': 'polish_eventually_upto', 'ty': 'thm', 'vars': {'P': 'nat ⇒ nat ⇒ bool', 'N': 'nat'}, 'prop': ['(∀k. eventually (λj. P k j) sequentially) ', '⟶ eventually (λj. ∀k. k ≤ N ⟶ P k j) sequentially']}),
    ('polish_eventually_upto', {'name': 'limitin_seq_metric', 'ty': 'thm', 'vars': {'m': "nat ⇒ 'a metric", 'u': "nat ⇒ nat ⇒ 'a", 'l': "nat ⇒ 'a"}, 'prop': ['limitin (mtopology (seq_metric m)) u l sequentially ⟷ ', 'l ∈ mspace (seq_metric m) ∧ ', 'eventually (λj. u j ∈ mspace (seq_metric m)) sequentially ∧ ', '(∀k. limitin (mtopology (m k)) (λj. u j k) (l k) sequentially)']}),
    ('limitin_seq_metric', {'name': 'polish_le_nat_max_left', 'ty': 'thm', 'vars': {'i': 'nat', 'j': 'nat'}, 'prop': 'i ≤ max i j'}),
    ('polish_le_nat_max_left', {'name': 'polish_le_nat_max_right', 'ty': 'thm', 'vars': {'i': 'nat', 'j': 'nat'}, 'prop': 'j ≤ max i j'}),
    ('polish_le_nat_max_right', {'name': 'polish_mcauchy_parts', 'ty': 'thm', 'vars': {'m': "'a metric", 'u': "nat ⇒ 'a"}, 'prop': ['mcauchy m u ⟷ ', '(∀n. u n ∈ mspace m) ∧ ', '(∀e. 0 < e ⟶ (∃N. ∀i. ∀j. N ≤ i ⟶ N ≤ j ⟶ mdist m (Pair (u i) (u j)) < e))']}),
    ('polish_mcauchy_parts', {'name': 'convergent_imp_mcauchy', 'ty': 'thm', 'vars': {'m': "'a metric", 'u': "nat ⇒ 'a", 'l': "'a"}, 'prop': '(∀n. u n ∈ mspace m) ⟶ limitin (mtopology m) u l sequentially ⟶ mcauchy m u'}),
    ('convergent_imp_mcauchy', {'name': 'mcauchy_convergent_subsequence', 'ty': 'thm', 'vars': {'m': "'a metric", 'u': "nat ⇒ 'a", 'r': 'nat ⇒ nat', 'l': "'a"}, 'prop': ['mcauchy m u ', '⟶ (∀i. ∀j. i < j ⟶ r i < r j) ', '   ⟶ limitin (mtopology m) (λn. u (r n)) l sequentially ', '      ⟶ limitin (mtopology m) u l sequentially']}),
    ('mcauchy_convergent_subsequence', {'name': 'mcomplete_real_euclidean_metric', 'ty': 'thm', 'vars': {}, 'prop': 'mcomplete real_euclidean_metric'}),
    ('mcomplete_real_euclidean_metric', {'name': 'polish_closed_in_limit', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set", 'u': "nat ⇒ 'a", 'l': "'a"}, 'prop': ['closed_in (mtopology m) s ', '⟶ (∀n. u n ∈ s) ⟶ limitin (mtopology m) u l sequentially ⟶ l ∈ s']}),
    ('polish_closed_in_limit', {'name': 'polish_closed_in_seq', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set"}, 'prop': ['s ⊆ mspace m ', '⟶ (∀u. ∀l. (∀n. u n ∈ s) ⟶ limitin (mtopology m) u l sequentially ⟶ l ∈ s) ', '   ⟶ closed_in (mtopology m) s']}),
    ('polish_closed_in_seq', {'name': 'polish_limitin_submetric', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set", 'u': "nat ⇒ 'a", 'l': "'a"}, 'prop': ['(∀n. u n ∈ s) ', '⟶ l ∈ s ', '   ⟶ limitin (mtopology (submetric m s)) u l sequentially ⟷ ', '      limitin (mtopology m) u l sequentially']}),
    ('polish_limitin_submetric', {'name': 'mcauchy_submetric', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set", 'u': "nat ⇒ 'a"}, 'prop': 'mcauchy (submetric m s) u ⟷ (∀n. u n ∈ s) ∧ mcauchy m u'}),
    ('mcauchy_submetric', {'name': 'closed_imp_mcomplete_submetric', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set"}, 'prop': 'mcomplete m ⟶ closed_in (mtopology m) s ⟶ mcomplete (submetric m s)'}),
    ('closed_imp_mcomplete_submetric', {'name': 'mcomplete_imp_closed_in', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set"}, 'prop': 's ⊆ mspace m ⟶ mcomplete (submetric m s) ⟶ closed_in (mtopology m) s'}),
    ('mcomplete_imp_closed_in', {'name': 'mcomplete_submetric', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set"}, 'prop': ['mcomplete m ', '⟶ s ⊆ mspace m ⟶ mcomplete (submetric m s) ⟷ closed_in (mtopology m) s']}),
    ('mcomplete_submetric', {'name': 'mcomplete_prod_metric', 'ty': 'thm', 'vars': {'m': "'a metric", 'k': "'b metric"}, 'prop': 'mcomplete m ⟶ mcomplete k ⟶ mcomplete (prod_metric m k)'}),
    ('mcomplete_prod_metric', {'name': 'mcomplete_seq_metric', 'ty': 'thm', 'vars': {'m': "nat ⇒ 'a metric"}, 'prop': '(∀n. mcomplete (m n)) ⟶ mcomplete (seq_metric m)'}),
    ('mcomplete_seq_metric', {'name': 'polish_rec_add1', 'ty': 'thm', 'vars': {'g': "nat ⇒ 'a ⇒ 'a", 'x': "'a", 'n': 'nat'}, 'prop': 'polish_rec g x (n + 1) = g n (polish_rec g x n)'}),
    ('polish_rec_add1', {'name': 'polish_le_epsilon', 'ty': 'thm', 'vars': {'x': 'real', 'y': 'real'}, 'prop': '(∀e. 0 < e ⟶ x ≤ y + e) ⟶ x ≤ y'}),
    ('polish_le_epsilon', {'name': 'polish_iterate_in', 'ty': 'thm', 'vars': {'m': "'a metric", 'f': "'a ⇒ 'a", 'x': "'a", 'n': 'nat'}, 'prop': ['x ∈ mspace m ', '⟶ (∀y. y ∈ mspace m ⟶ f y ∈ mspace m) ⟶ polish_rec (λk. λy. f y) x n ∈ mspace m']}),
    ('polish_iterate_in', {'name': 'polish_contraction_step', 'ty': 'thm', 'vars': {'m': "'a metric", 'u': "nat ⇒ 'a", 'q': 'real', 'n': 'nat'}, 'prop': ['0 ≤ q ', '⟶ (∀k. u k ∈ mspace m) ', '   ⟶ (∀k. mdist m (Pair (u (k + 1)) (u (k + 1 + 1))) ≤ ', '         q * mdist m (Pair (u k) (u (k + 1)))) ', '      ⟶ mdist m (Pair (u n) (u (n + 1))) ≤ q ^ n * mdist m (Pair (u 0) (u 1))']}),
    ('polish_contraction_step', {'name': 'polish_contraction_tail', 'ty': 'thm', 'vars': {'m': "'a metric", 'u': "nat ⇒ 'a", 'q': 'real', 'c': 'real', 'n': 'nat', 'j': 'nat'}, 'prop': ['0 ≤ q ', '⟶ 0 ≤ c ', '   ⟶ (∀k. u k ∈ mspace m) ', '      ⟶ (∀k. mdist m (Pair (u k) (u (k + 1))) ≤ q ^ k * (c * (1 - q))) ', '         ⟶ mdist m (Pair (u n) (u (n + j))) ≤ q ^ n * c * (1 - q ^ j)']}),
    ('polish_contraction_tail', {'name': 'polish_contraction_orbit', 'ty': 'thm', 'vars': {'m': "'a metric", 'f': "'a ⇒ 'a", 'q': 'real', 'x': "'a"}, 'prop': ['mcomplete m ', '⟶ 0 ≤ q ', '   ⟶ q < 1 ', '      ⟶ (∀y. y ∈ mspace m ⟶ f y ∈ mspace m) ', '         ⟶ (∀y. ∀z. y ∈ mspace m ∧ z ∈ mspace m ', '                 ⟶ mdist m (Pair (f y) (f z)) ≤ q * mdist m (Pair y z)) ', '            ⟶ x ∈ mspace m ', '               ⟶ (∃l. l ∈ mspace m ∧ ', '                     f l = l ∧ ', '                     limitin (mtopology m) (λn. polish_rec (λk. λz. f z) x n) l sequentially ∧ ', '                     (∀n. mdist m (Pair (polish_rec (λk. λz. f z) x n) l) ≤ ', '                        q ^ n * mdist m (Pair x (f x)) / (1 - q)))']}),
    ('polish_contraction_orbit', {'name': 'contraction_fixpoint', 'ty': 'thm', 'vars': {'m': "'a metric", 'f': "'a ⇒ 'a", 'q': 'real'}, 'prop': ['mcomplete m ', '⟶ ¬(mspace m = ∅) ', '   ⟶ 0 ≤ q ', '      ⟶ q < 1 ', '         ⟶ (∀y. y ∈ mspace m ⟶ f y ∈ mspace m) ', '            ⟶ (∀y. ∀z. y ∈ mspace m ∧ z ∈ mspace m ', '                    ⟶ mdist m (Pair (f y) (f z)) ≤ q * mdist m (Pair y z)) ', '               ⟶ (∃l. l ∈ mspace m ∧ ', '                     f l = l ∧ ', '                     (∀y. y ∈ mspace m ∧ f y = y ⟶ y = l) ∧ ', '                     (∀x. x ∈ mspace m ', '                        ⟶ limitin (mtopology m) (λn. polish_rec (λk. λz. f z) x n) l sequentially ∧ ', '                           (∀n. mdist m (Pair (polish_rec (λk. λz. f z) x n) l) ≤ ', '                              q ^ n * mdist m (Pair x (f x)) / (1 - q))))']}),
    ('contraction_fixpoint', {'name': 'polish_baire_step', 'ty': 'thm', 'vars': {'m': "'a metric", 'g': "nat ⇒ 'a set", 'c': "'a", 'r': 'real', 'n': 'nat'}, 'prop': ['open_in (mtopology m) (g n) ', '⟶ closure_of (mtopology m) (g n) = mspace m ', '   ⟶ c ∈ mspace m ', '      ⟶ 0 < r ', '         ⟶ (∃q. pair_fst q ∈ mspace m ∧ ', '               0 < pair_snd q ∧ ', '               pair_snd q ≤ 1 / (of_nat n + 1) ∧ ', '               (∀y. y ∈ mspace m ∧ mdist m (Pair (pair_fst q) y) ≤ pair_snd q ', '                  ⟶ y ∈ mball m (Pair c r) ∧ y ∈ g n))']}),
    ('polish_baire_step', {'name': 'polish_baire_state', 'ty': 'thm', 'vars': {'m': "'a metric", 'g': "nat ⇒ 'a set", 'c': "'a", 'r': 'real', 'n': 'nat'}, 'prop': ['open_in (mtopology m) (g n) ', '⟶ closure_of (mtopology m) (g n) = mspace m ', '   ⟶ c ∈ mspace m ', '      ⟶ 0 < r ', '         ⟶ pair_fst ', '              (SOME q. pair_fst q ∈ mspace m ∧ ', '                 0 < pair_snd q ∧ ', '                 pair_snd q ≤ 1 / (of_nat n + 1) ∧ ', '                 (∀y. y ∈ mspace m ∧ mdist m (Pair (pair_fst q) y) ≤ pair_snd q ', '                    ⟶ y ∈ mball m (Pair c r) ∧ y ∈ g n)) ∈ ', '            mspace m ∧ ', '            0 < ', '            pair_snd ', '              (SOME q. pair_fst q ∈ mspace m ∧ ', '                 0 < pair_snd q ∧ ', '                 pair_snd q ≤ 1 / (of_nat n + 1) ∧ ', '                 (∀y. y ∈ mspace m ∧ mdist m (Pair (pair_fst q) y) ≤ pair_snd q ', '                    ⟶ y ∈ mball m (Pair c r) ∧ y ∈ g n)) ∧ ', '            pair_snd ', '              (SOME q. pair_fst q ∈ mspace m ∧ ', '                 0 < pair_snd q ∧ ', '                 pair_snd q ≤ 1 / (of_nat n + 1) ∧ ', '                 (∀y. y ∈ mspace m ∧ mdist m (Pair (pair_fst q) y) ≤ pair_snd q ', '                    ⟶ y ∈ mball m (Pair c r) ∧ y ∈ g n)) ≤ ', '            1 / (of_nat n + 1) ∧ ', '            (∀y. y ∈ mspace m ∧ ', '               mdist m ', '                 (Pair ', '                    (pair_fst ', '                       (SOME q. pair_fst q ∈ mspace m ∧ ', '                          0 < pair_snd q ∧ ', '                          pair_snd q ≤ 1 / (of_nat n + 1) ∧ ', '                          (∀y1. y1 ∈ mspace m ∧ mdist m (Pair (pair_fst q) y1) ≤ pair_snd q ', '                             ⟶ y1 ∈ mball m (Pair c r) ∧ y1 ∈ g n))) ', '                    y) ≤ ', '               pair_snd ', '                 (SOME q. pair_fst q ∈ mspace m ∧ ', '                    0 < pair_snd q ∧ ', '                    pair_snd q ≤ 1 / (of_nat n + 1) ∧ ', '                    (∀y1. y1 ∈ mspace m ∧ mdist m (Pair (pair_fst q) y1) ≤ pair_snd q ', '                       ⟶ y1 ∈ mball m (Pair c r) ∧ y1 ∈ g n)) ', '               ⟶ y ∈ mball m (Pair c r) ∧ y ∈ g n)']}),
    ('polish_baire_state', {'name': 'polish_baire_seq', 'ty': 'thm', 'vars': {'m': "'a metric", 'g': "nat ⇒ 'a set", 'x': "'a", 'r0': 'real'}, 'prop': ['(∀n. open_in (mtopology m) (g n) ∧ closure_of (mtopology m) (g n) = mspace m) ', '⟶ x ∈ mspace m ', '   ⟶ 0 < r0 ', '      ⟶ (∃c. ∃r. c 0 = x ∧ ', '              r 0 = r0 ∧ ', '              (∀n. c n ∈ mspace m ∧ ', '                 0 < r n ∧ ', '                 c (n + 1) ∈ mspace m ∧ ', '                 0 < r (n + 1) ∧ ', '                 r (n + 1) ≤ 1 / (of_nat n + 1) ∧ ', '                 (∀y. y ∈ mspace m ∧ mdist m (Pair (c (n + 1)) y) ≤ r (n + 1) ', '                    ⟶ y ∈ mball m (Pair (c n) (r n)) ∧ y ∈ g n)))']}),
    ('polish_baire_seq', {'name': 'polish_decreasing', 'ty': 'thm', 'vars': {'A': "nat ⇒ 'a set", 'i': 'nat', 'j': 'nat'}, 'prop': '(∀n. A (Suc n) ⊆ A n) ⟶ i ≤ j ⟶ A j ⊆ A i'}),
    ('polish_decreasing', {'name': 'baire_category', 'ty': 'thm', 'vars': {'m': "'a metric", 'g': "nat ⇒ 'a set"}, 'prop': ['mcomplete m ', '⟶ (∀n. open_in (mtopology m) (g n) ∧ closure_of (mtopology m) (g n) = mspace m) ', '   ⟶ closure_of (mtopology m) ({x. x ∈ mspace m ∧ (∀n. x ∈ g n)}) = mspace m']}),
    ('baire_category', {'name': 'polish_finite_max', 'ty': 'thm', 'vars': {'k': "'b set", 'f': "'b ⇒ nat"}, 'prop': 'finite k ⟶ (∃N. ∀c. c ∈ k ⟶ f c ≤ N)'}),
    ('polish_finite_max', {'name': 'polish_strict_mono', 'ty': 'thm', 'vars': {'r': 'nat ⇒ nat', 'i': 'nat', 'j': 'nat'}, 'prop': '(∀n. r n < r (Suc n)) ⟶ i < j ⟶ r i < r j'}),
    ('polish_strict_mono', {'name': 'polish_cluster_subseq', 'ty': 'thm', 'vars': {'m': "'a metric", 'u': "nat ⇒ 'a", 'l': "'a"}, 'prop': ['l ∈ mspace m ', '⟶ (∀n. u n ∈ mspace m) ', '   ⟶ (∀e. 0 < e ⟶ (∀N. ∃n. N ≤ n ∧ mdist m (Pair (u n) l) < e)) ', '      ⟶ (∃r. (∀i. ∀j. i < j ⟶ r i < r j) ∧ limitin (mtopology m) (λn. u (r n)) l sequentially)']}),
    ('polish_cluster_subseq', {'name': 'polish_compact_cluster', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set", 'u': "nat ⇒ 'a"}, 'prop': ['compact_in (mtopology m) s ', '⟶ (∀n. u n ∈ s) ', '   ⟶ (∃l. l ∈ s ∧ (∀e. 0 < e ⟶ (∀N. ∃n. N ≤ n ∧ mdist m (Pair (u n) l) < e)))']}),
    ('polish_compact_cluster', {'name': 'compact_in_imp_seq_compact_in', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set"}, 'prop': 'compact_in (mtopology m) s ⟶ seq_compact_in (mtopology m) s'}),
    ('compact_in_imp_seq_compact_in', {'name': 'polish_increasing', 'ty': 'thm', 'vars': {'A': "nat ⇒ 'a set", 'i': 'nat', 'j': 'nat'}, 'prop': '(∀n. A n ⊆ A (Suc n)) ⟶ i ≤ j ⟶ A i ⊆ A j'}),
    ('polish_increasing', {'name': 'seq_compact_in_imp_totally_bounded_in', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set"}, 'prop': 'seq_compact_in (mtopology m) s ⟶ totally_bounded_in m s'}),
    ('seq_compact_in_imp_totally_bounded_in', {'name': 'seq_compact_in_imp_mcomplete', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set"}, 'prop': 'seq_compact_in (mtopology m) s ⟶ mcomplete (submetric m s)'}),
    ('seq_compact_in_imp_mcomplete', {'name': 'lebesgue_number_lemma', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set", 'U': "'a set set"}, 'prop': ['seq_compact_in (mtopology m) s ', '⟶ (∀t. t ∈ U ⟶ open_in (mtopology m) t) ', '   ⟶ s ⊆ ⋃U ⟶ (∃e. 0 < e ∧ (∀x. x ∈ s ⟶ (∃t. t ∈ U ∧ mball m (Pair x e) ⊆ t)))']}),
    ('lebesgue_number_lemma', {'name': 'seq_compact_in_imp_compact_in', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set"}, 'prop': 'seq_compact_in (mtopology m) s ⟶ compact_in (mtopology m) s'}),
    ('seq_compact_in_imp_compact_in', {'name': 'polish_infinite_piece', 'ty': 'thm', 'vars': {'m': "'a metric", 'u': "nat ⇒ 'a", 'J': 'nat set', 'k': "'a set", 'e': 'real'}, 'prop': ['finite k ', '⟶ (∀N. ∃n. N ≤ n ∧ n ∈ J) ', '   ⟶ (∀n. n ∈ J ⟶ (∃c. c ∈ k ∧ u n ∈ mball m (Pair c e))) ', '      ⟶ (∃c. c ∈ k ∧ (∀N. ∃n. N ≤ n ∧ n ∈ J ∧ u n ∈ mball m (Pair c e)))']}),
    ('polish_infinite_piece', {'name': 'polish_shrink', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set", 'u': "nat ⇒ 'a", 'J': 'nat set', 'n': 'nat'}, 'prop': ['totally_bounded_in m s ', '⟶ (∀n1. u n1 ∈ s) ', '   ⟶ (∀N. ∃i. N ≤ i ∧ i ∈ J) ', '      ⟶ (∃J2. J2 ⊆ J ∧ ', '            (∀N. ∃i. N ≤ i ∧ i ∈ J2) ∧ ', '            (∃z. ∀i. i ∈ J2 ⟶ u i ∈ mball m (Pair z (1 / (of_nat n + 1)))))']}),
    ('polish_shrink', {'name': 'totally_bounded_in_mcomplete_imp_seq_compact_in', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set"}, 'prop': ['s ⊆ mspace m ', '⟶ totally_bounded_in m s ', '   ⟶ mcomplete (submetric m s) ⟶ seq_compact_in (mtopology m) s']}),
    ('totally_bounded_in_mcomplete_imp_seq_compact_in', {'name': 'compact_in_eq_seq_compact_in', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set"}, 'prop': 'compact_in (mtopology m) s ⟷ seq_compact_in (mtopology m) s'}),
    ('compact_in_eq_seq_compact_in', {'name': 'compact_in_eq_totally_bounded_mcomplete', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set"}, 'prop': ['s ⊆ mspace m ', '⟶ compact_in (mtopology m) s ⟷ totally_bounded_in m s ∧ mcomplete (submetric m s)']}),
    ('compact_in_eq_totally_bounded_mcomplete', {'name': 'compact_uniformly_continuous', 'ty': 'thm', 'vars': {'m': "'a metric", 'm2': "'b metric", 'f': "'a ⇒ 'b"}, 'prop': ['compact_space (mtopology m) ', '⟶ continuous_map (mtopology m) (mtopology m2) f ', '   ⟶ (∀e. 0 < e ', '         ⟶ (∃d. 0 < d ∧ ', '               (∀x. ∀y. x ∈ mspace m ∧ y ∈ mspace m ∧ mdist m (Pair x y) < d ', '                    ⟶ mdist m2 (Pair (f x) (f y)) < e)))']}),
    ('compact_uniformly_continuous', {'name': 'polish_reach_diagonal', 'ty': 'thm', 'vars': {'u': 'nat ⇒ (nat, nat) prod'}, 'prop': ['u 0 = Pair 0 0 ', '⟶ (∀n. u (n + 1) = ', '      (if pair_fst (u n) = 0 then ', '         Pair (pair_snd (u n) + 1) 0', '       else ', '         Pair (pair_fst (u n) - 1) (pair_snd (u n) + 1))) ', '   ⟶ (∀d. ∀j. j ≤ d ⟶ (∃n. u n = Pair (d - j) j))']}),
    ('polish_reach_diagonal', {'name': 'polish_pairs_countable', 'ty': 'thm', 'vars': {}, 'prop': 'countable (univ::(nat, nat) prod set)'}),
    ('polish_pairs_countable', {'name': 'polish_picked', 'ty': 'thm', 'vars': {'B2': "'a set set"}, 'prop': ['(∀v. v ∈ B2 ⟷ v ∈ B2 ∧ (∃x. x ∈ v)) ', '⟶ (∀v. v ∈ B2 ⟶ (SOME x. x ∈ v) ∈ v ∧ (SOME x. x ∈ v) ∈ image (λw. SOME x. x ∈ w) B2)']}),
    ('polish_picked', {'name': 'polish_second_countable_imp_separable', 'ty': 'thm', 'vars': {'top': "'a topology"}, 'prop': 'second_countable top ⟶ separable_space top'}),
    ('polish_second_countable_imp_separable', {'name': 'polish_separable_imp_second_countable', 'ty': 'thm', 'vars': {'m': "'a metric"}, 'prop': 'separable_space (mtopology m) ⟶ second_countable (mtopology m)'}),
    ('polish_separable_imp_second_countable', {'name': 'separable_space_eq_second_countable', 'ty': 'thm', 'vars': {'m': "'a metric"}, 'prop': 'separable_space (mtopology m) ⟷ second_countable (mtopology m)'}),
    ('separable_space_eq_second_countable', {'name': 'polish_second_countable_subtopology', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'second_countable top ⟶ second_countable (subtopology top s)'}),
    ('polish_second_countable_subtopology', {'name': 'separable_space_submetric', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "'a set"}, 'prop': 'separable_space (mtopology m) ⟶ separable_space (mtopology (submetric m s))'}),
    ('separable_space_submetric', {'name': 'totally_bounded_in_imp_separable_space', 'ty': 'thm', 'vars': {'m': "'a metric"}, 'prop': 'totally_bounded_in m (mspace m) ⟶ separable_space (mtopology m)'}),
    ('totally_bounded_in_imp_separable_space', {'name': 'compact_space_imp_separable_space', 'ty': 'thm', 'vars': {'m': "'a metric"}, 'prop': 'compact_space (mtopology m) ⟶ separable_space (mtopology m)'}),
    ('compact_space_imp_separable_space', {'name': 'polish_countable_union', 'ty': 'thm', 'vars': {'A': "nat ⇒ 'a set"}, 'prop': ['(∀n. countable (A n)) ', '⟶ (∃c. countable c ∧ (∀n. ∀x. x ∈ A n ⟶ x ∈ c) ∧ (∀x. x ∈ c ⟶ (∃n. x ∈ A n)))']}),
    ('polish_countable_union', {'name': 'polish_separable_cover', 'ty': 'thm', 'vars': {'m': "'a metric", 's': "nat ⇒ 'a set"}, 'prop': ['(∀n. s n ⊆ mspace m) ', '⟶ (∀n. separable_space (mtopology (submetric m (s n)))) ', '   ⟶ (∀x. x ∈ mspace m ⟶ (∃n. x ∈ s n)) ⟶ separable_space (mtopology m)']}),
    ('polish_separable_cover', {'name': 'polish_space_mtopology', 'ty': 'thm', 'vars': {'m': "'a metric"}, 'prop': 'mcomplete m ⟶ separable_space (mtopology m) ⟶ polish_space (mtopology m)'}),
    ('polish_space_mtopology', {'name': 'polish_space_euclideanreal', 'ty': 'thm', 'vars': {}, 'prop': 'polish_space euclideanreal'}),
    ('polish_space_euclideanreal', {'name': 'polish_space_closed_subset', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'polish_space top ⟶ closed_in top s ⟶ polish_space (subtopology top s)'}),
    ('polish_space_closed_subset', {'name': 'polish_compact_imp_mcomplete', 'ty': 'thm', 'vars': {'m': "'a metric"}, 'prop': 'compact_space (mtopology m) ⟶ mcomplete m'}),
    ('polish_compact_imp_mcomplete', {'name': 'polish_space_compact', 'ty': 'thm', 'vars': {'m': "'a metric"}, 'prop': 'compact_space (mtopology m) ⟶ polish_space (mtopology m)'}),
    ('polish_space_compact', {'name': 'polish_pullback_opens', 'ty': 'thm', 'vars': {'m': "'a metric", 'k': "'b metric", 'top': "'a topology", 'top2': "'b topology", 'f': "'a ⇒ 'b", 'g': "'b ⇒ 'a"}, 'prop': ['top = mtopology m ', '⟶ topspace top = mspace m ', '   ⟶ mspace k = topspace top2 ', '      ⟶ (∀y. ∀z. mdist k (Pair y z) = mdist m (Pair (g y) (g z))) ', '         ⟶ (∀x. x ∈ topspace top ⟶ f x ∈ topspace top2) ', '            ⟶ (∀w. open_in top2 w ⟶ open_in top ({x. x ∈ topspace top ∧ f x ∈ w})) ', '               ⟶ (∀y. y ∈ topspace top2 ⟶ g y ∈ topspace top) ', '                  ⟶ (∀w. open_in top w ⟶ open_in top2 ({y. y ∈ topspace top2 ∧ g y ∈ w})) ', '                     ⟶ (∀y. y ∈ topspace top2 ⟶ f (g y) = y) ', '                        ⟶ (∀x. x ∈ topspace top ⟶ g (f x) = x) ', '                           ⟶ (∀U. open_in (mtopology k) U ⟷ open_in top2 U)']}),
    ('polish_pullback_opens', {'name': 'polish_separable_image', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'f': "'a ⇒ 'b"}, 'prop': ['separable_space top ', '⟶ continuous_map top top2 f ', '   ⟶ (∀y. y ∈ topspace top2 ⟶ (∃x. x ∈ topspace top ∧ f x = y)) ', '      ⟶ separable_space top2']}),
    ('polish_separable_image', {'name': 'polish_space_homeomorphic_image', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'f': "'a ⇒ 'b", 'g': "'b ⇒ 'a"}, 'prop': 'polish_space top ⟶ homeomorphic_maps top top2 f g ⟶ polish_space top2'}),
    ('polish_space_homeomorphic_image', {'name': 'polish_separable_prod', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology"}, 'prop': ['separable_space top ', '⟶ separable_space top2 ⟶ separable_space (prod_topology top top2)']}),
    ('polish_separable_prod', {'name': 'polish_space_prod_topology', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology"}, 'prop': 'polish_space top ⟶ polish_space top2 ⟶ polish_space (prod_topology top top2)'}),
    ('polish_space_prod_topology', {'name': 'polish_dense_sequence', 'ty': 'thm', 'vars': {'m': "'a metric", 'z': "'a"}, 'prop': ['separable_space (mtopology m) ', '⟶ z ∈ mspace m ', '   ⟶ (∃f. (∀k::nat. f k ∈ mspace m) ∧ ', '         (∀x. x ∈ mspace m ⟶ (∀r. 0 < r ⟶ (∃k. mdist m (Pair x (f k)) < r))))']}),
    ('polish_dense_sequence', {'name': 'polish_dense_sequence_separable', 'ty': 'thm', 'vars': {'m': "'a metric", 'f': "nat ⇒ 'a"}, 'prop': ['(∀k. f k ∈ mspace m) ', '⟶ (∀x. x ∈ mspace m ⟶ (∀r. 0 < r ⟶ (∃k. mdist m (Pair x (f k)) < r))) ', '   ⟶ separable_space (mtopology m)']}),
    ('polish_dense_sequence_separable', {'name': 'polish_separable_empty', 'ty': 'thm', 'vars': {'m': "'a metric"}, 'prop': '(∀x. ¬(x ∈ mspace m)) ⟶ separable_space (mtopology m)'}),
    ('polish_separable_empty', {'name': 'polish_seq_approx', 'ty': 'thm', 'vars': {'m': "nat ⇒ 'a metric", 'x': "nat ⇒ 'a", 'z': "nat ⇒ 'a", 'e': "nat ⇒ nat ⇒ 'a", 'u': 'nat ⇒ (nat, nat) prod', 'E': "nat ⇒ nat ⇒ nat ⇒ 'a", 'c': 'real'}, 'prop': ['(∀n. x n ∈ mspace (m n)) ', '⟶ (∀n. (∀k. e n k ∈ mspace (m n)) ∧ ', '      (∀y. y ∈ mspace (m n) ⟶ (∀r. 0 < r ⟶ (∃k. mdist (m n) (Pair y (e n k)) < r)))) ', '   ⟶ E 0 = (λk. z) ', '      ⟶ (∀N. ∀k. ∀i. E (Suc N) k i = (if i = N then e N (pair_snd (u k)) else E N (pair_fst (u k)) i)) ', '         ⟶ (∀p. p ∈ univ ⟶ (∃k. u k = p)) ', '            ⟶ 0 < c ', '               ⟶ (∀N. ∃k. (∀i. i < N ⟶ mdist (m i) (Pair (x i) (E N k i)) < c) ∧ ', '                       (∀i. N ≤ i ⟶ E N k i = z i))']}),
    ('polish_seq_approx', {'name': 'polish_space_seq_metric', 'ty': 'thm', 'vars': {'m': "nat ⇒ 'a metric"}, 'prop': ['(∀n. mcomplete (m n)) ', '⟶ (∀n. separable_space (mtopology (m n))) ', '   ⟶ polish_space (mtopology (seq_metric m))']}),
    ('polish_space_seq_metric', {'name': 'polish_nonempty_of_member', 'ty': 'thm', 'vars': {'s': "'a set", 'x': "'a"}, 'prop': 'x ∈ s ⟶ ¬(s = ∅)'}),
    ('polish_nonempty_of_member', {'name': 'polish_setdist_le', 'ty': 'thm', 'vars': {'m': "'a metric", 'C': "'a set", 'x': "'a", 'c': "'a"}, 'prop': ['C ⊆ mspace m ', '⟶ x ∈ mspace m ', '   ⟶ c ∈ C ⟶ inf ({t. ∃c1. c1 ∈ C ∧ t = mdist m (Pair x c1)}) ≤ mdist m (Pair x c)']}),
    ('polish_setdist_le', {'name': 'polish_le_setdist', 'ty': 'thm', 'vars': {'m': "'a metric", 'C': "'a set", 'x': "'a", 'b': 'real'}, 'prop': ['(∃c. c ∈ C) ', '⟶ (∀c. c ∈ C ⟶ b ≤ mdist m (Pair x c)) ', '   ⟶ b ≤ inf ({t. ∃c. c ∈ C ∧ t = mdist m (Pair x c)})']}),
    ('polish_le_setdist', {'name': 'polish_setdist_lipschitz', 'ty': 'thm', 'vars': {'m': "'a metric", 'C': "'a set", 'x': "'a", 'y': "'a"}, 'prop': ['C ⊆ mspace m ', '⟶ (∃c. c ∈ C) ', '   ⟶ x ∈ mspace m ', '      ⟶ y ∈ mspace m ', '         ⟶ inf ({t. ∃c. c ∈ C ∧ t = mdist m (Pair x c)}) ≤ ', '            mdist m (Pair x y) + inf ({t. ∃c. c ∈ C ∧ t = mdist m (Pair y c)})']}),
    ('polish_setdist_lipschitz', {'name': 'polish_inv_near', 'ty': 'thm', 'vars': {'x': 'real', 'e': 'real'}, 'prop': ['0 < x ', '⟶ 0 < e ⟶ (∃d. 0 < d ∧ (∀y. abs (y - x) < d ⟶ 0 < y ∧ abs (1 / y - 1 / x) < e))']}),
    ('polish_inv_near', {'name': 'polish_inv_cancel', 'ty': 'thm', 'vars': {'x': 'real'}, 'prop': '0 < x ⟶ 1 / x * x = 1'}),
    ('polish_inv_cancel', {'name': 'polish_abs_swap', 'ty': 'thm', 'vars': {'x': 'real', 'y': 'real'}, 'prop': 'abs (x - y) = abs (y - x)'}),
    ('polish_abs_swap', {'name': 'polish_le_abs', 'ty': 'thm', 'vars': {'x': 'real'}, 'prop': '-(abs x) ≤ x ∧ x ≤ abs x'}),
    ('polish_le_abs', {'name': 'polish_abs_triangle', 'ty': 'thm', 'vars': {'x': 'real', 'y': 'real', 'z': 'real'}, 'prop': 'abs (x - z) ≤ abs (x - y) + abs (y - z)'}),
    ('polish_abs_triangle', {'name': 'polish_abs_lt_intro', 'ty': 'thm', 'vars': {'x': 'real', 'y': 'real', 'p': 'real', 'q': 'real', 'd': 'real', 'c': 'real'}, 'prop': 'x ≤ p + y ⟶ y ≤ q + x ⟶ q = p ⟶ p < d ⟶ d ≤ c ⟶ abs (x - y) < c'}),
    ('polish_abs_lt_intro', {'name': 'polish_recip_bound', 'ty': 'thm', 'vars': {'x': 'real', 'B': 'real'}, 'prop': '0 < x ⟶ 0 < B ⟶ 1 / x ≤ B ⟶ 1 / B ≤ x'}),
    ('polish_recip_bound', {'name': 'polish_open_complete', 'ty': 'thm', 'vars': {'m': "'a metric", 'U': "'a set", 'C': "'a set", 'k': "'a metric"}, 'prop': ['mcomplete m ', '⟶ U ⊆ mspace m ', '   ⟶ C ⊆ mspace m ', '      ⟶ (∃c. c ∈ C) ', '         ⟶ (∀x. x ∈ U ⟶ 0 < inf ({t. ∃c. c ∈ C ∧ t = mdist m (Pair x c)})) ', '            ⟶ (∀c. c ∈ C ⟷ c ∈ mspace m ∧ ¬(c ∈ U)) ', '               ⟶ mspace k = U ', '                  ⟶ (∀y. ∀z. mdist k (Pair y z) = ', '                          mdist m (Pair y z) + ', '                          abs ', '                            (1 / inf ({t. ∃c. c ∈ C ∧ t = mdist m (Pair y c)}) - ', '                             1 / inf ({t. ∃c. c ∈ C ∧ t = mdist m (Pair z c)}))) ', '                     ⟶ mcomplete k']}),
    ('polish_open_complete', {'name': 'polish_open_topology', 'ty': 'thm', 'vars': {'m': "'a metric", 'U': "'a set", 'C': "'a set", 'k': "'a metric"}, 'prop': ['U ⊆ mspace m ', '⟶ open_in (mtopology m) U ', '   ⟶ C ⊆ mspace m ', '      ⟶ (∃c. c ∈ C) ', '         ⟶ (∀x. x ∈ U ⟶ 0 < inf ({t. ∃c. c ∈ C ∧ t = mdist m (Pair x c)})) ', '            ⟶ mspace k = U ', '               ⟶ (∀y. ∀z. mdist k (Pair y z) = ', '                       mdist m (Pair y z) + ', '                       abs ', '                         (1 / inf ({t. ∃c. c ∈ C ∧ t = mdist m (Pair y c)}) - ', '                          1 / inf ({t. ∃c. c ∈ C ∧ t = mdist m (Pair z c)}))) ', '                  ⟶ mtopology k = subtopology (mtopology m) U']}),
    ('polish_open_topology', {'name': 'polish_open_complement_metric', 'ty': 'thm', 'vars': {'m': "'a metric", 'U': "'a set", 'C': "'a set"}, 'prop': ['mcomplete m ', '⟶ open_in (mtopology m) U ', '   ⟶ (∀c. c ∈ C ⟷ c ∈ mspace m ∧ ¬(c ∈ U)) ', '      ⟶ (∃c. c ∈ C) ⟶ (∃k. mcomplete k ∧ mtopology k = subtopology (mtopology m) U)']}),
    ('polish_open_complement_metric', {'name': 'polish_space_open_subset', 'ty': 'thm', 'vars': {'top': "'a topology", 'U': "'a set"}, 'prop': 'polish_space top ⟶ open_in top U ⟶ polish_space (subtopology top U)'}),
]
