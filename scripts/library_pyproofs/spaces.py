"""Proofs of the ``spaces`` theorems. Topological spaces: closure, continuity, Hausdorff, compact, separable."""
# ruff: noqa: F722, F821, F841, F842

from __future__ import annotations

from typing import TypeVar

from holpy.data.set import setT
from holpy.kernel.type import NatType, RealType, TConst, TFun, TVar
from holpy.pyproof import (
    Domain, L, auto, blast, by, choose, given, implies, induct, register_domain, show, theorem)

a = TypeVar("a")
b = TypeVar("b")


@register_domain("subsets")
def _subsets(_compiler, _node):
    """``s in subsets``: ``s`` ranges over the sets of elements of ``'a``."""
    return Domain(setT(TVar("a")))


@register_domain("points")
def _points(_compiler, _node):
    """``x in points``: ``x`` ranges over ``'a``."""
    return Domain(TVar("a"))


@register_domain("families")
def _families(_compiler, _node):
    """``k in families``: ``k`` ranges over the sets of subsets of ``'a``."""
    return Domain(setT(setT(TVar("a"))))


NEW: list = []  # filled at the end of the file


# Closed sets.

@theorem(theory="spaces")
def open_in_subopen(top: "'a topology", s: Set[a]):
    """A set is open iff each of its points has an open neighbourhood inside it."""
    show(open_in(top, s) == all(implies(x in s, any(open_in(top, t) and x in t and t <= s for t in subsets)) for x in a))
    if open_in(top, s):
        os: open_in(top, s) = auto
        for x in a:
            if x in s:
                r: s <= s = L.subset_refl
                xs: x in s = auto
                both: open_in(top, s) and x in s and s <= s = auto
                ex: any(open_in(top, t) and x in t and t <= s for t in subsets) = by(witness=s)
    if all(implies(x in s, any(open_in(top, t) and x in t and t <= s for t in subsets)) for x in a):
        h: all(implies(x in s, any(open_in(top, t) and x in t and t <= s for t in subsets)) for x in a) = auto
        F = {t for t in subsets if open_in(top, t) and t <= s}
        for t in subsets:
            if t in F:
                m: (t in F) == (open_in(top, t) and t <= s) = L.member_collect
                o: open_in(top, t) = auto
        w: open_in(top, Union(F)) = L.open_in_Union
        for x in a:
            if x in Union(F):
                ex2: any(x in t and t in F for t in subsets) = L.member_Union
                t, ht = choose(ex2)
                tF: t in F = auto
                m2: (t in F) == (open_in(top, t) and t <= s) = L.member_collect
                ts: t <= s = auto
                xt: x in t = auto
                xs2: x in s = by(L.subsetE, ts, xt)
            if x in s:
                ex3: any(open_in(top, t) and x in t and t <= s for t in subsets) = h(x)
                t, ht = choose(ex3)
                tp: open_in(top, t) and t <= s = auto
                m3: (t in F) == (open_in(top, t) and t <= s) = L.member_collect
                tF2: t in F = auto
                xt2: x in t = auto
                pr: x in t and t in F = auto
                ex4: any(x in t and t in F for t in subsets) = by(witness=t)
                xu: x in Union(F) = L.member_Union
            iff: (x in Union(F)) == (x in s) = auto
        eq: Union(F) == s = L.member_ext
        r2: open_in(top, s) = by(eq, w)
    return auto


@theorem(theory="spaces")
def closed_in_subset(top: "'a topology", s: Set[a]):
    """A closed set lies in the space."""
    given(h=closed_in(top, s))
    show(s <= topspace(top))
    d = L.closed_in_def(h)
    return auto


@theorem(theory="spaces")
def closed_in_empty(top: "'a topology"):
    """The empty set is closed."""
    show(closed_in(top, Set[a]()))
    e: diff(topspace(top), Set[a]()) == topspace(top) = by(blast)
    o: open_in(top, topspace(top)) = L.open_in_topspace
    o2: open_in(top, diff(topspace(top), Set[a]())) = by(e, o)
    s: Set[a]() <= topspace(top) = L.subset_empty
    both: Set[a]() <= topspace(top) and open_in(top, diff(topspace(top), Set[a]())) = auto
    return by(L.closed_in_def, both)


@theorem(theory="spaces")
def closed_in_topspace(top: "'a topology"):
    """The whole space is closed."""
    show(closed_in(top, topspace(top)))
    e: diff(topspace(top), topspace(top)) == Set[a]() = by(blast)
    o: open_in(top, Set[a]()) = L.open_in_empty
    o2: open_in(top, diff(topspace(top), topspace(top))) = by(e, o)
    s: topspace(top) <= topspace(top) = L.subset_refl
    both: topspace(top) <= topspace(top) and open_in(top, diff(topspace(top), topspace(top))) = auto
    return by(L.closed_in_def, both)


@theorem(theory="spaces")
def closed_in_union(top: "'a topology", s: Set[a], t: Set[a]):
    """The union of two closed sets is closed."""
    given(hs=closed_in(top, s), ht=closed_in(top, t))
    show(closed_in(top, s | t))
    ds = L.closed_in_def(hs)
    dt = L.closed_in_def(ht)
    os: open_in(top, diff(topspace(top), s)) = auto
    ot: open_in(top, diff(topspace(top), t)) = auto
    oi: open_in(top, diff(topspace(top), s) & diff(topspace(top), t)) = L.open_in_inter
    e: diff(topspace(top), s) & diff(topspace(top), t) == diff(topspace(top), s | t) = by(blast)
    o: open_in(top, diff(topspace(top), s | t)) = by(e, oi)
    ss: s <= topspace(top) = auto
    ts: t <= topspace(top) = auto
    sub: s | t <= topspace(top) = by(blast, ss, ts)
    both: s | t <= topspace(top) and open_in(top, diff(topspace(top), s | t)) = auto
    return by(L.closed_in_def, both)


@theorem(theory="spaces")
def closed_in_Inter(top: "'a topology", k: Set[Set[a]]):
    """The intersection of a nonempty family of closed sets is closed."""
    given(ne=~(k == Set[Set[a]]()), h=all(implies(s in k, closed_in(top, s)) for s in subsets))
    show(closed_in(top, Inter(k)))
    D = {d for d in subsets if any(s in k and d == diff(topspace(top), s) for s in subsets)}
    for d in subsets:
        if d in D:
            md: (d in D) == any(s in k and d == diff(topspace(top), s) for s in subsets) = L.member_collect
            ex: any(s in k and d == diff(topspace(top), s) for s in subsets) = auto
            s, hs = choose(ex)
            sk: s in k = auto
            c: closed_in(top, s) = h(s)
            cd = L.closed_in_def(c)
            o1: open_in(top, diff(topspace(top), s)) = auto
            od: open_in(top, d) = by(hs, o1)
    w: open_in(top, Union(D)) = L.open_in_Union
    some: any(s in k for s in subsets) = by(blast, ne)
    s0, hs0 = choose(some)
    c0: closed_in(top, s0) = h(s0)
    cd0 = L.closed_in_def(c0)
    s0top: s0 <= topspace(top) = auto
    i0: Inter(k) <= s0 = L.Inter_subset
    sub: Inter(k) <= topspace(top) = L.subset_trans
    for x in a:
        if x in Union(D):
            ex2: any(x in d and d in D for d in subsets) = L.member_Union
            d, hd = choose(ex2)
            dD: d in D = auto
            md: (d in D) == any(s in k and d == diff(topspace(top), s) for s in subsets) = L.member_collect
            ex3: any(s in k and d == diff(topspace(top), s) for s in subsets) = auto
            s, hs = choose(ex3)
            xd: x in d = auto
            de: d == diff(topspace(top), s) = auto
            xd2: x in diff(topspace(top), s) = by(de, xd)
            m: x in topspace(top) and ~(x in s) = L.member_diff
            sk: s in k = auto
            if x in Inter(k):
                all_: all(implies(s in k, x in s) for s in subsets) = L.member_Inter
                xs: x in s = all_(s)
                f: False = auto
            nI: ~(x in Inter(k)) = auto
            top1: x in topspace(top) = auto
            md3: (x in diff(topspace(top), Inter(k))) == (x in topspace(top) and ~(x in Inter(k))) = L.member_diff
            r1: x in diff(topspace(top), Inter(k)) = auto
        if x in diff(topspace(top), Inter(k)):
            m2: x in topspace(top) and ~(x in Inter(k)) = L.member_diff
            ni: ~all(implies(s in k, x in s) for s in subsets) = by(L.member_Inter, m2)
            ex4: any(s in k and ~(x in s) for s in subsets) = by(blast, ni)
            s, hs = choose(ex4)
            sk: s in k = auto
            d1: diff(topspace(top), s) == diff(topspace(top), s) = auto
            pr: s in k and diff(topspace(top), s) == diff(topspace(top), s) = auto
            ex5: any(t in k and diff(topspace(top), s) == diff(topspace(top), t) for t in subsets) = by(witness=s)
            md2: (diff(topspace(top), s) in D) == any(t in k and diff(topspace(top), s) == diff(topspace(top), t) for t in subsets) = L.member_collect
            dD: diff(topspace(top), s) in D = auto
            xd3: x in diff(topspace(top), s) = by(L.member_diff, m2, hs)
            pr2: x in diff(topspace(top), s) and diff(topspace(top), s) in D = auto
            ex6: any(x in d and d in D for d in subsets) = by(witness=diff(topspace(top), s))
            r2: x in Union(D) = L.member_Union
        iff: (x in Union(D)) == (x in diff(topspace(top), Inter(k))) = auto
    eq: Union(D) == diff(topspace(top), Inter(k)) = L.member_ext
    o: open_in(top, diff(topspace(top), Inter(k))) = by(eq, w)
    both: Inter(k) <= topspace(top) and open_in(top, diff(topspace(top), Inter(k))) = auto
    return by(L.closed_in_def, both)


@theorem(theory="spaces")
def closed_in_inter(top: "'a topology", s: Set[a], t: Set[a]):
    """The intersection of two closed sets is closed."""
    given(hs=closed_in(top, s), ht=closed_in(top, t))
    show(closed_in(top, s & t))
    ds = L.closed_in_def(hs)
    dt = L.closed_in_def(ht)
    os: open_in(top, diff(topspace(top), s)) = auto
    ot: open_in(top, diff(topspace(top), t)) = auto
    ou: open_in(top, diff(topspace(top), s) | diff(topspace(top), t)) = L.open_in_union
    e: diff(topspace(top), s) | diff(topspace(top), t) == diff(topspace(top), s & t) = by(blast)
    o: open_in(top, diff(topspace(top), s & t)) = by(e, ou)
    ss: s <= topspace(top) = auto
    sub: s & t <= topspace(top) = by(blast, ss)
    both: s & t <= topspace(top) and open_in(top, diff(topspace(top), s & t)) = auto
    return by(L.closed_in_def, both)


@theorem(theory="spaces")
def open_in_closed_in_eq(top: "'a topology", s: Set[a]):
    """A set is open iff it lies in the space and its complement is closed."""
    show(open_in(top, s) == (s <= topspace(top) and closed_in(top, diff(topspace(top), s))))
    if open_in(top, s):
        os: open_in(top, s) = auto
        st: s <= topspace(top) = L.open_in_subset
        e: diff(topspace(top), diff(topspace(top), s)) == s = by(blast, st)
        o2: open_in(top, diff(topspace(top), diff(topspace(top), s))) = by(e, os)
        sub: diff(topspace(top), s) <= topspace(top) = L.subset_diff
        both: diff(topspace(top), s) <= topspace(top) and open_in(top, diff(topspace(top), diff(topspace(top), s))) = auto
        c: closed_in(top, diff(topspace(top), s)) = by(L.closed_in_def, both)
        r: s <= topspace(top) and closed_in(top, diff(topspace(top), s)) = auto
    if s <= topspace(top) and closed_in(top, diff(topspace(top), s)):
        st: s <= topspace(top) = auto
        c: closed_in(top, diff(topspace(top), s)) = auto
        cd = L.closed_in_def(c)
        o2: open_in(top, diff(topspace(top), diff(topspace(top), s))) = auto
        e: diff(topspace(top), diff(topspace(top), s)) == s = by(blast, st)
        o: open_in(top, s) = by(e, o2)
    return auto


@theorem(theory="spaces")
def open_in_diff(top: "'a topology", s: Set[a], t: Set[a]):
    """An open set minus a closed set is open."""
    given(hs=open_in(top, s), ht=closed_in(top, t))
    show(open_in(top, diff(s, t)))
    st: s <= topspace(top) = L.open_in_subset
    dt = L.closed_in_def(ht)
    ot: open_in(top, diff(topspace(top), t)) = auto
    oi: open_in(top, s & diff(topspace(top), t)) = L.open_in_inter
    e: s & diff(topspace(top), t) == diff(s, t) = by(blast, st)
    return by(e, oi)


@theorem(theory="spaces")
def closed_in_diff(top: "'a topology", s: Set[a], t: Set[a]):
    """A closed set minus an open set is closed."""
    given(hs=closed_in(top, s), ht=open_in(top, t))
    show(closed_in(top, diff(s, t)))
    tt: t <= topspace(top) = L.open_in_subset
    ds = L.closed_in_def(hs)
    ss: s <= topspace(top) = auto
    tc: t <= topspace(top) and closed_in(top, diff(topspace(top), t)) = by(L.open_in_closed_in_eq, ht)
    c2: closed_in(top, diff(topspace(top), t)) = auto
    ci: closed_in(top, s & diff(topspace(top), t)) = L.closed_in_inter
    e: s & diff(topspace(top), t) == diff(s, t) = by(blast, ss)
    return by(e, ci)


@theorem(theory="spaces")
def closed_in_Union(top: "'a topology", k: Set[Set[a]]):
    """The union of finitely many closed sets is closed."""
    given(fk=finite(k), h=all(implies(s in k, closed_in(top, s)) for s in subsets))
    show(closed_in(top, Union(k)))
    if all(implies(s in Set[Set[a]](), closed_in(top, s)) for s in subsets):
        c0: closed_in(top, Set[a]()) = L.closed_in_empty
        u0: Union(Set[Set[a]]()) == Set[a]() = L.Union_empty
        b0c: closed_in(top, Union(Set[Set[a]]())) = by(u0, c0)
    for y in subsets:
        for r in families:
            if implies(all(implies(s in r, closed_in(top, s)) for s in subsets), closed_in(top, Union(r))):
                if all(implies(s in insert(y, r), closed_in(top, s)) for s in subsets):
                    hi: all(implies(s in insert(y, r), closed_in(top, s)) for s in subsets) = auto
                    ey: (y in insert(y, r)) == (y == y or y in r) = L.member_insert
                    yin: y in insert(y, r) = auto
                    cy: closed_in(top, y) = hi(y)
                    for s in subsets:
                        if s in r:
                            es: (s in insert(y, r)) == (s == y or s in r) = L.member_insert
                            sin: s in insert(y, r) = auto
                            cs: closed_in(top, s) = hi(s)
                    cr: closed_in(top, Union(r)) = auto
                    cu: closed_in(top, y | Union(r)) = L.closed_in_union
                    for x in a:
                        if x in Union(insert(y, r)):
                            ex: any(x in s and s in insert(y, r) for s in subsets) = L.member_Union
                            s, hs = choose(ex)
                            mi: (s in insert(y, r)) == (s == y or s in r) = L.member_insert
                            either: s == y or s in r = auto
                            if s == y:
                                xy: x in y = auto
                                u1: (x in y | Union(r)) == (x in y or x in Union(r)) = L.member_union_iff
                                p1: x in y | Union(r) = auto
                            if s in r:
                                pr: x in s and s in r = auto
                                ex2: any(x in s and s in r for s in subsets) = by(witness=s)
                                xr: x in Union(r) = L.member_Union
                                u2: (x in y | Union(r)) == (x in y or x in Union(r)) = L.member_union_iff
                                p2: x in y | Union(r) = auto
                            q: x in y | Union(r) = auto
                        if x in y | Union(r):
                            either2: x in y or x in Union(r) = L.member_union_iff
                            if x in y:
                                pr3: x in y and y in insert(y, r) = auto
                                ex3: any(x in s and s in insert(y, r) for s in subsets) = by(witness=y)
                                p3: x in Union(insert(y, r)) = L.member_Union
                            if x in Union(r):
                                ex4: any(x in s and s in r for s in subsets) = L.member_Union
                                s, hs = choose(ex4)
                                mi2: (s in insert(y, r)) == (s == y or s in r) = L.member_insert
                                sr: s in r = auto
                                sin2: s in insert(y, r) = auto
                                pr4: x in s and s in insert(y, r) = auto
                                ex5: any(x in s and s in insert(y, r) for s in subsets) = by(witness=s)
                                p4: x in Union(insert(y, r)) = L.member_Union
                            q2: x in Union(insert(y, r)) = auto
                        iff: (x in Union(insert(y, r))) == (x in y | Union(r)) = auto
                    eq: Union(insert(y, r)) == y | Union(r) = L.member_ext
                    goal: closed_in(top, Union(insert(y, r))) = by(eq, cu)
    res: implies(all(implies(s in k, closed_in(top, s)) for s in subsets), closed_in(top, Union(k))) = induct(L.finite_induct, k)
    return auto


# Subspaces.

@theorem(theory="spaces")
def istopology_subtopology(top: "'a topology", s: Set[a]):
    """The traces of the open sets on a subset form a topology."""
    show(istopology({u for u in subsets if any(open_in(top, t) and u == t & s for t in subsets)}))
    F = {u for u in subsets if any(open_in(top, t) and u == t & s for t in subsets)}
    for u in subsets:
        mF: (u in F) == any(open_in(top, t) and u == t & s for t in subsets) = L.member_collect
    e0: open_in(top, Set[a]()) = L.open_in_empty
    z: Set[a]() == Set[a]() & s = by(blast)
    both0: open_in(top, Set[a]()) and Set[a]() == Set[a]() & s = auto
    ex0: any(open_in(top, t) and Set[a]() == t & s for t in subsets) = by(witness=Set[a]())
    m0: (Set[a]() in F) == any(open_in(top, t) and Set[a]() == t & s for t in subsets) = mF(Set[a]())
    z0: Set[a]() in F = auto
    for u in subsets:
        for v in subsets:
            if u in F and v in F:
                mu: (u in F) == any(open_in(top, t) and u == t & s for t in subsets) = mF(u)
                mv: (v in F) == any(open_in(top, t) and v == t & s for t in subsets) = mF(v)
                exu: any(open_in(top, t) and u == t & s for t in subsets) = auto
                exv: any(open_in(top, t) and v == t & s for t in subsets) = auto
                p, hp = choose(exu)
                q, hq = choose(exv)
                op: open_in(top, p) = auto
                oq: open_in(top, q) = auto
                ue: u == p & s = auto
                ve: v == q & s = auto
                o: open_in(top, p & q) = L.open_in_inter
                e: u & v == p & q & s = by(blast, ue, ve)
                both: open_in(top, p & q) and u & v == p & q & s = auto
                ex: any(open_in(top, t) and u & v == t & s for t in subsets) = by(witness=p & q)
                mi: (u & v in F) == any(open_in(top, t) and u & v == t & s for t in subsets) = mF(u & v)
                r: u & v in F = auto
    for k in families:
        if k <= F:
            G = {t for t in subsets if open_in(top, t) and t & s in k}
            for t in subsets:
                mG: (t in G) == (open_in(top, t) and t & s in k) = L.member_collect
                o: implies(t in G, open_in(top, t)) = by(blast, mG)
            oG: open_in(top, Union(G)) = L.open_in_Union
            for x in a:
                if x in Union(k):
                    ex: any(x in u and u in k for u in subsets) = L.member_Union
                    u, hu = choose(ex)
                    xu: x in u = auto
                    uk: u in k = auto
                    uF: u in F = by(L.subsetE, uk)
                    mu: (u in F) == any(open_in(top, t) and u == t & s for t in subsets) = mF(u)
                    exu: any(open_in(top, t) and u == t & s for t in subsets) = auto
                    t, ht = choose(exu)
                    ot: open_in(top, t) = auto
                    ue: u == t & s = auto
                    tk: t & s in k = by(ue, uk)
                    mG: (t in G) == (open_in(top, t) and t & s in k) = L.member_collect
                    tG: t in G = auto
                    xts: x in t & s = by(ue, xu)
                    mi: (x in t & s) == (x in t and x in s) = L.member_inter_iff
                    xt: x in t = auto
                    pr: x in t and t in G = auto
                    ex2: any(x in t and t in G for t in subsets) = by(witness=t)
                    xG: x in Union(G) = L.member_Union
                    xs: x in s = auto
                    mi2: (x in Union(G) & s) == (x in Union(G) and x in s) = L.member_inter_iff
                    r1: x in Union(G) & s = auto
                if x in Union(G) & s:
                    mi3: (x in Union(G) & s) == (x in Union(G) and x in s) = L.member_inter_iff
                    xG: x in Union(G) = auto
                    ex3: any(x in t and t in G for t in subsets) = by(L.member_Union, xG)
                    t, ht = choose(ex3)
                    mG: (t in G) == (open_in(top, t) and t & s in k) = L.member_collect
                    tk: t & s in k = auto
                    mi4: (x in t & s) == (x in t and x in s) = L.member_inter_iff
                    xts: x in t & s = auto
                    pr2: x in t & s and t & s in k = auto
                    ex4: any(x in u and u in k for u in subsets) = by(witness=t & s)
                    r2: x in Union(k) = L.member_Union
                iff: (x in Union(k)) == (x in Union(G) & s) = auto
            eq: Union(k) == Union(G) & s = L.member_ext
            both: open_in(top, Union(G)) and Union(k) == Union(G) & s = auto
            exk: any(open_in(top, t) and Union(k) == t & s for t in subsets) = by(witness=Union(G))
            mk: (Union(k) in F) == any(open_in(top, t) and Union(k) == t & s for t in subsets) = mF(Union(k))
            r3: Union(k) in F = auto
    return by(L.istopology_def, auto)


@theorem(theory="spaces")
def open_in_subtopology(top: "'a topology", s: Set[a], u: Set[a]):
    """The open sets of a subspace are the traces of the open sets."""
    show(open_in(subtopology(top, s), u) == any(open_in(top, t) and u == t & s for t in subsets))
    F = Pred[Set[a]](lambda u: any(open_in(top, t) and u == t & s for t in subsets))
    laws: istopology(collect(F)) = L.istopology_subtopology
    d: open_in(mk_topology(F)) == F = L.topology_rep_abs
    e: open_in(subtopology(top, s)) == F = by((L.subtopology_def, d))
    return by(auto, e)


@theorem(theory="spaces")
def topspace_subtopology(top: "'a topology", s: Set[a]):
    """The space of a subspace is the trace of the whole space."""
    show(topspace(subtopology(top, s)) == topspace(top) & s)
    sub = subtopology(top, s)
    ot: open_in(top, topspace(top)) = L.open_in_topspace
    both: open_in(top, topspace(top)) and topspace(top) & s == topspace(top) & s = auto
    ex: any(open_in(top, t) and topspace(top) & s == t & s for t in subsets) = by(witness=topspace(top))
    o1: open_in(sub, topspace(top) & s) = by(L.open_in_subtopology, ex)
    s1: topspace(top) & s <= topspace(sub) = L.open_in_subset
    o2: open_in(sub, topspace(sub)) = L.open_in_topspace
    ex2: any(open_in(top, t) and topspace(sub) == t & s for t in subsets) = by(L.open_in_subtopology, o2)
    t, ht = choose(ex2)
    op: open_in(top, t) = auto
    te: topspace(sub) == t & s = auto
    ts: t <= topspace(top) = L.open_in_subset
    s2: topspace(sub) <= topspace(top) & s = by(blast, te, ts)
    return by(blast, s1, s2)


@theorem(theory="spaces")
def closed_in_subtopology(top: "'a topology", s: Set[a], u: Set[a]):
    """The closed sets of a subspace are the traces of the closed sets."""
    show(closed_in(subtopology(top, s), u) == any(closed_in(top, c) and u == c & s for c in subsets))
    sub = subtopology(top, s)
    ts: topspace(sub) == topspace(top) & s = L.topspace_subtopology
    cd: closed_in(sub, u) == (u <= topspace(sub) and open_in(sub, diff(topspace(sub), u))) = L.closed_in_def
    if closed_in(sub, u):
        h: u <= topspace(sub) and open_in(sub, diff(topspace(sub), u)) = by(cd)
        us: u <= topspace(sub) = auto
        o: open_in(sub, diff(topspace(sub), u)) = auto
        ex: any(open_in(top, t) and diff(topspace(sub), u) == t & s for t in subsets) = by(L.open_in_subtopology, o)
        t, ht = choose(ex)
        ot: open_in(top, t) = auto
        de: diff(topspace(sub), u) == t & s = auto
        ct: closed_in(top, topspace(top)) = L.closed_in_topspace
        c: closed_in(top, diff(topspace(top), t)) = L.closed_in_diff
        us2: u <= topspace(top) & s = by(ts, us)
        de2: diff(topspace(top) & s, u) == t & s = by(ts, de)
        e: u == diff(topspace(top), t) & s = by(blast, us2, de2)
        both: closed_in(top, diff(topspace(top), t)) and u == diff(topspace(top), t) & s = auto
        r: any(closed_in(top, c) and u == c & s for c in subsets) = by(witness=diff(topspace(top), t))
    if any(closed_in(top, c) and u == c & s for c in subsets):
        h2: any(closed_in(top, c) and u == c & s for c in subsets) = auto
        c, hc = choose(h2)
        cc: closed_in(top, c) = auto
        ue: u == c & s = auto
        dc: c <= topspace(top) and open_in(top, diff(topspace(top), c)) = by(L.closed_in_def, cc)
        oc: open_in(top, diff(topspace(top), c)) = auto
        cs: c <= topspace(top) = auto
        us: u <= topspace(sub) = by(blast, ts, ue, cs)
        e: diff(topspace(sub), u) == diff(topspace(top), c) & s = by(blast, ts, ue)
        both: open_in(top, diff(topspace(top), c)) and diff(topspace(sub), u) == diff(topspace(top), c) & s = auto
        ex2: any(open_in(top, t) and diff(topspace(sub), u) == t & s for t in subsets) = by(witness=diff(topspace(top), c))
        o2: open_in(sub, diff(topspace(sub), u)) = by(L.open_in_subtopology, ex2)
        both2: u <= topspace(sub) and open_in(sub, diff(topspace(sub), u)) = auto
        r2: closed_in(sub, u) = by(cd, both2)
    return auto


@theorem(theory="spaces")
def open_in_subtopology_inter(top: "'a topology", s: Set[a], t: Set[a]):
    """The trace of an open set is open in the subspace."""
    given(h=open_in(top, t))
    show(open_in(subtopology(top, s), t & s))
    both: open_in(top, t) and t & s == t & s = auto
    ex: any(open_in(top, v) and t & s == v & s for v in subsets) = by(witness=t)
    return by(L.open_in_subtopology, ex)


@theorem(theory="spaces")
def subtopology_subtopology(top: "'a topology", s: Set[a], t: Set[a]):
    """A subspace of a subspace is the subspace on the intersection."""
    show(subtopology(subtopology(top, s), t) == subtopology(top, s & t))
    inner = subtopology(top, s)
    for u in subsets:
        e1: open_in(subtopology(inner, t), u) == any(open_in(inner, v) and u == v & t for v in subsets) = L.open_in_subtopology
        e2: open_in(subtopology(top, s & t), u) == any(open_in(top, w) and u == w & (s & t) for w in subsets) = L.open_in_subtopology
        if any(open_in(inner, v) and u == v & t for v in subsets):
            ex: any(open_in(inner, v) and u == v & t for v in subsets) = auto
            v, hv = choose(ex)
            ov: open_in(inner, v) = auto
            ue: u == v & t = auto
            exw: any(open_in(top, w) and v == w & s for w in subsets) = by(L.open_in_subtopology, ov)
            w, hw = choose(exw)
            ow: open_in(top, w) = auto
            ve: v == w & s = auto
            f: u == w & (s & t) = by(blast, ue, ve)
            both: open_in(top, w) and u == w & (s & t) = auto
            r1: any(open_in(top, w) and u == w & (s & t) for w in subsets) = by(witness=w)
        if any(open_in(top, w) and u == w & (s & t) for w in subsets):
            ex2: any(open_in(top, w) and u == w & (s & t) for w in subsets) = auto
            w, hw = choose(ex2)
            ow: open_in(top, w) = auto
            ue: u == w & (s & t) = auto
            ov: open_in(inner, w & s) = L.open_in_subtopology_inter
            f: u == w & s & t = by(blast, ue)
            both: open_in(inner, w & s) and u == w & s & t = auto
            r2: any(open_in(inner, v) and u == v & t for v in subsets) = by(witness=w & s)
        iff: open_in(subtopology(inner, t), u) == open_in(subtopology(top, s & t), u) = auto
    return L.topology_eq


@theorem(theory="spaces")
def subtopology_superset(top: "'a topology", s: Set[a]):
    """Restricting to a set containing the space changes nothing."""
    given(h=topspace(top) <= s)
    show(subtopology(top, s) == top)
    for u in subsets:
        e: open_in(subtopology(top, s), u) == any(open_in(top, t) and u == t & s for t in subsets) = L.open_in_subtopology
        if open_in(top, u):
            o: open_in(top, u) = auto
            us: u <= topspace(top) = L.open_in_subset
            f: u == u & s = by(blast, us, h)
            both: open_in(top, u) and u == u & s = auto
            r1: any(open_in(top, t) and u == t & s for t in subsets) = by(witness=u)
        if any(open_in(top, t) and u == t & s for t in subsets):
            ex: any(open_in(top, t) and u == t & s for t in subsets) = auto
            t, ht = choose(ex)
            ot: open_in(top, t) = auto
            ue: u == t & s = auto
            ts: t <= topspace(top) = L.open_in_subset
            f2: u == t = by(blast, ue, ts, h)
            r2: open_in(top, u) = by(f2, ot)
        iff: open_in(subtopology(top, s), u) == open_in(top, u) = auto
    return L.topology_eq


@theorem(theory="spaces")
def subtopology_topspace(top: "'a topology"):
    """Restricting to the space itself changes nothing."""
    show(subtopology(top, topspace(top)) == top)
    r: topspace(top) <= topspace(top) = L.subset_refl
    return L.subtopology_superset


# Closure and interior.

@theorem(theory="spaces")
def in_closure_of(top: "'a topology", s: Set[a], x: a):
    """A point is in the closure iff every open neighbourhood of it meets the set."""
    show((x in closure_of(top, s)) == (x in topspace(top) and all(implies(open_in(top, t), implies(x in t, any(y in s and y in t for y in points))) for t in subsets)))
    d: closure_of(top, s) == {x for x in points if x in topspace(top) and all(implies(open_in(top, t), implies(x in t, any(y in s and y in t for y in points))) for t in subsets)} = L.closure_of_def
    m: (x in {x for x in points if x in topspace(top) and all(implies(open_in(top, t), implies(x in t, any(y in s and y in t for y in points))) for t in subsets)}) == (x in topspace(top) and all(implies(open_in(top, t), implies(x in t, any(y in s and y in t for y in points))) for t in subsets)) = L.member_collect
    return by(d, m)


@theorem(theory="spaces")
def closure_of_subset_topspace(top: "'a topology", s: Set[a]):
    """A closure lies in the space."""
    show(closure_of(top, s) <= topspace(top))
    for x in a:
        if x in closure_of(top, s):
            m: x in topspace(top) and all(implies(open_in(top, t), implies(x in t, any(y in s and y in t for y in points))) for t in subsets) = by(L.in_closure_of)
            r: x in topspace(top) = auto
    return L.subset_def


@theorem(theory="spaces")
def closure_of_subset(top: "'a topology", s: Set[a]):
    """A set in the space lies in its closure."""
    given(h=s <= topspace(top))
    show(s <= closure_of(top, s))
    for x in a:
        if x in s:
            xs: x in s = auto
            xt: x in topspace(top) = by(L.subsetE, h, xs)
            for t in subsets:
                if open_in(top, t):
                    if x in t:
                        both: x in s and x in t = auto
                        ex: any(y in s and y in t for y in points) = by(witness=x)
            pr: x in topspace(top) and all(implies(open_in(top, t), implies(x in t, any(y in s and y in t for y in points))) for t in subsets) = auto
            r: x in closure_of(top, s) = by(L.in_closure_of, pr)
    return L.subset_def


@theorem(theory="spaces")
def closed_in_closure_of(top: "'a topology", s: Set[a]):
    """A closure is closed."""
    show(closed_in(top, closure_of(top, s)))
    c = closure_of(top, s)
    sub: c <= topspace(top) = L.closure_of_subset_topspace
    D = diff(topspace(top), c)
    for x in a:
        if x in D:
            md: (x in D) == (x in topspace(top) and ~(x in c)) = L.member_diff
            xt: x in topspace(top) = auto
            nc: ~(x in c) = auto
            mc: (x in c) == (x in topspace(top) and all(implies(open_in(top, t), implies(x in t, any(y in s and y in t for y in points))) for t in subsets)) = L.in_closure_of
            na: ~all(implies(open_in(top, t), implies(x in t, any(y in s and y in t for y in points))) for t in subsets) = by(blast, mc, nc, xt)
            ex: any(open_in(top, t) and x in t and ~any(y in s and y in t for y in points) for t in subsets) = by(blast, na)
            t, ht = choose(ex)
            ot: open_in(top, t) = auto
            xt2: x in t = auto
            no: ~any(y in s and y in t for y in points) = auto
            ts: t <= topspace(top) = L.open_in_subset
            for z in a:
                if z in t:
                    zt: z in topspace(top) = by(L.subsetE, ts)
                    if z in c:
                        mz: (z in c) == (z in topspace(top) and all(implies(open_in(top, v), implies(z in v, any(y in s and y in v for y in points))) for v in subsets)) = L.in_closure_of
                        az: all(implies(open_in(top, v), implies(z in v, any(y in s and y in v for y in points))) for v in subsets) = auto
                        some: any(y in s and y in t for y in points) = az(t)
                        f: False = auto
                    nz: ~(z in c) = auto
                    md2: (z in D) == (z in topspace(top) and ~(z in c)) = L.member_diff
                    zD: z in D = auto
            tD: t <= D = L.subset_def
            pr: open_in(top, t) and x in t and t <= D = auto
            r: any(open_in(top, t) and x in t and t <= D for t in subsets) = by(witness=t)
    all_: all(implies(x in D, any(open_in(top, t) and x in t and t <= D for t in subsets)) for x in a) = auto
    o: open_in(top, D) = by(L.open_in_subopen, all_)
    both: c <= topspace(top) and open_in(top, D) = auto
    return by(L.closed_in_def, both)


@theorem(theory="spaces")
def closure_of_minimal(top: "'a topology", s: Set[a], c: Set[a]):
    """The closure lies in every closed set containing the set."""
    given(hs=s <= c, hc=closed_in(top, c))
    show(closure_of(top, s) <= c)
    dc: c <= topspace(top) and open_in(top, diff(topspace(top), c)) = by(L.closed_in_def, hc)
    o: open_in(top, diff(topspace(top), c)) = auto
    for x in a:
        if x in closure_of(top, s):
            m: x in topspace(top) and all(implies(open_in(top, t), implies(x in t, any(y in s and y in t for y in points))) for t in subsets) = by(L.in_closure_of)
            al: all(implies(open_in(top, t), implies(x in t, any(y in s and y in t for y in points))) for t in subsets) = auto
            xt: x in topspace(top) = auto
            if ~(x in c):
                md: (x in diff(topspace(top), c)) == (x in topspace(top) and ~(x in c)) = L.member_diff
                xd: x in diff(topspace(top), c) = auto
                ex: any(y in s and y in diff(topspace(top), c) for y in points) = al(diff(topspace(top), c))
                y, hy = choose(ex)
                ys: y in s = auto
                yd: y in diff(topspace(top), c) = auto
                md2: (y in diff(topspace(top), c)) == (y in topspace(top) and ~(y in c)) = L.member_diff
                yc: y in c = by(L.subsetE, hs, ys)
                f: False = auto
            r: x in c = auto
    return L.subset_def


@theorem(theory="spaces")
def closure_of_mono(top: "'a topology", s: Set[a], t: Set[a]):
    """Closure is monotone."""
    given(h=s <= t)
    show(closure_of(top, s) <= closure_of(top, t))
    for x in a:
        if x in closure_of(top, s):
            m: x in topspace(top) and all(implies(open_in(top, u), implies(x in u, any(y in s and y in u for y in points))) for u in subsets) = by(L.in_closure_of)
            al: all(implies(open_in(top, u), implies(x in u, any(y in s and y in u for y in points))) for u in subsets) = auto
            xt: x in topspace(top) = auto
            for u in subsets:
                if open_in(top, u):
                    if x in u:
                        ex: any(y in s and y in u for y in points) = al(u)
                        y, hy = choose(ex)
                        ys: y in s = auto
                        yt: y in t = by(L.subsetE, h, ys)
                        both: y in t and y in u = auto
                        ex2: any(z in t and z in u for z in points) = by(witness=y)
            pr: x in topspace(top) and all(implies(open_in(top, u), implies(x in u, any(y in t and y in u for y in points))) for u in subsets) = auto
            r: x in closure_of(top, t) = by(L.in_closure_of, pr)
    return L.subset_def


@theorem(theory="spaces")
def closure_of_eq(top: "'a topology", s: Set[a]):
    """A set equals its closure iff it is closed."""
    show((closure_of(top, s) == s) == closed_in(top, s))
    if closure_of(top, s) == s:
        e: closure_of(top, s) == s = auto
        c: closed_in(top, closure_of(top, s)) = L.closed_in_closure_of
        r: closed_in(top, s) = by(e, c)
    if closed_in(top, s):
        c2: closed_in(top, s) = auto
        ss: s <= topspace(top) = L.closed_in_subset
        r1: s <= closure_of(top, s) = L.closure_of_subset
        sr: s <= s = L.subset_refl
        r2: closure_of(top, s) <= s = L.closure_of_minimal
        e2: closure_of(top, s) == s = by(L.subset_antisym, r2, r1)
    return auto


@theorem(theory="spaces")
def in_interior_of(top: "'a topology", s: Set[a], x: a):
    """A point is in the interior iff it has an open neighbourhood inside the set."""
    show((x in interior_of(top, s)) == any(open_in(top, t) and x in t and t <= s for t in subsets))
    d: interior_of(top, s) == {x for x in points if any(open_in(top, t) and x in t and t <= s for t in subsets)} = L.interior_of_def
    m: (x in {x for x in points if any(open_in(top, t) and x in t and t <= s for t in subsets)}) == any(open_in(top, t) and x in t and t <= s for t in subsets) = L.member_collect
    return by(d, m)


@theorem(theory="spaces")
def interior_of_subset(top: "'a topology", s: Set[a]):
    """The interior lies in the set."""
    show(interior_of(top, s) <= s)
    for x in a:
        if x in interior_of(top, s):
            ex: any(open_in(top, t) and x in t and t <= s for t in subsets) = by(L.in_interior_of)
            t, ht = choose(ex)
            xt: x in t = auto
            ts: t <= s = auto
            r: x in s = by(L.subsetE, ts, xt)
    return L.subset_def


@theorem(theory="spaces")
def interior_of_maximal(top: "'a topology", s: Set[a], t: Set[a]):
    """Every open set inside the set lies in the interior."""
    given(hs=t <= s, ht=open_in(top, t))
    show(t <= interior_of(top, s))
    for x in a:
        if x in t:
            pr: open_in(top, t) and x in t and t <= s = auto
            ex: any(open_in(top, u) and x in u and u <= s for u in subsets) = by(witness=t)
            r: x in interior_of(top, s) = by(L.in_interior_of, ex)
    return L.subset_def


@theorem(theory="spaces")
def open_in_interior_of(top: "'a topology", s: Set[a]):
    """An interior is open."""
    show(open_in(top, interior_of(top, s)))
    i = interior_of(top, s)
    for x in a:
        if x in i:
            ex: any(open_in(top, t) and x in t and t <= s for t in subsets) = by(L.in_interior_of)
            t, ht = choose(ex)
            ot: open_in(top, t) = auto
            xt: x in t = auto
            ts: t <= s = auto
            ti: t <= i = L.interior_of_maximal
            pr: open_in(top, t) and x in t and t <= i = auto
            r: any(open_in(top, t) and x in t and t <= i for t in subsets) = by(witness=t)
    al: all(implies(x in i, any(open_in(top, t) and x in t and t <= i for t in subsets)) for x in a) = auto
    return by(L.open_in_subopen, al)


@theorem(theory="spaces")
def interior_of_subset_topspace(top: "'a topology", s: Set[a]):
    """An interior lies in the space."""
    show(interior_of(top, s) <= topspace(top))
    o: open_in(top, interior_of(top, s)) = L.open_in_interior_of
    return by(L.open_in_subset, o)


@theorem(theory="spaces")
def interior_of_mono(top: "'a topology", s: Set[a], t: Set[a]):
    """Interior is monotone."""
    given(h=s <= t)
    show(interior_of(top, s) <= interior_of(top, t))
    o: open_in(top, interior_of(top, s)) = L.open_in_interior_of
    s1: interior_of(top, s) <= s = L.interior_of_subset
    s2: interior_of(top, s) <= t = L.subset_trans
    return L.interior_of_maximal


@theorem(theory="spaces")
def interior_of_eq(top: "'a topology", s: Set[a]):
    """A set equals its interior iff it is open."""
    show((interior_of(top, s) == s) == open_in(top, s))
    if interior_of(top, s) == s:
        e: interior_of(top, s) == s = auto
        o: open_in(top, interior_of(top, s)) = L.open_in_interior_of
        r: open_in(top, s) = by(e, o)
    if open_in(top, s):
        o2: open_in(top, s) = auto
        sr: s <= s = L.subset_refl
        r1: s <= interior_of(top, s) = L.interior_of_maximal
        r2: interior_of(top, s) <= s = L.interior_of_subset
        e2: interior_of(top, s) == s = by(L.subset_antisym, r2, r1)
    return auto


# Product topology.

@register_domain("pair_sets")
def _pair_sets(_compiler, _node):
    """``w in pair_sets``: ``w`` ranges over the sets of pairs."""
    return Domain(setT(TConst("prod", TVar("a"), TVar("b"))))


@register_domain("pair_families")
def _pair_families(_compiler, _node):
    """``k in pair_families``: ``k`` ranges over the sets of sets of pairs."""
    return Domain(setT(setT(TConst("prod", TVar("a"), TVar("b")))))


@register_domain("pair_points")
def _pair_points(_compiler, _node):
    """``p in pair_points``: ``p`` ranges over the pairs."""
    return Domain(TConst("prod", TVar("a"), TVar("b")))


@register_domain("bsubsets")
def _bsubsets(_compiler, _node):
    """``v in bsubsets``: ``v`` ranges over the sets of elements of ``'b``."""
    return Domain(setT(TVar("b")))


@register_domain("bpoints")
def _bpoints(_compiler, _node):
    """``y in bpoints``: ``y`` ranges over ``'b``."""
    return Domain(TVar("b"))


@theorem(theory="spaces")
def istopology_prod_topology(top: "'a topology", top2: "'b topology"):
    """The unions of open rectangles form a topology."""
    show(istopology({w for w in pair_sets if all(implies(p in w, any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) for q in pair_points) for v in bsubsets) for u in subsets)) for p in pair_points)}))
    F = {w for w in pair_sets if all(implies(p in w, any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) for q in pair_points) for v in bsubsets) for u in subsets)) for p in pair_points)}
    for w in pair_sets:
        mF: (w in F) == all(implies(p in w, any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) for q in pair_points) for v in bsubsets) for u in subsets)) for p in pair_points) = L.member_collect
    E = Set["('a, 'b) prod"]()
    for p in pair_points:
        if p in E:
            no: ~(p in E) = L.member_empty
            f: any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in E)) for q in pair_points) for v in bsubsets) for u in subsets) = auto
    m0: (E in F) == all(implies(p in E, any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in E)) for q in pair_points) for v in bsubsets) for u in subsets)) for p in pair_points) = mF(E)
    z0: E in F = auto
    for s in pair_sets:
        for t in pair_sets:
            if s in F and t in F:
                ms: (s in F) == all(implies(p in s, any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in s)) for q in pair_points) for v in bsubsets) for u in subsets)) for p in pair_points) = mF(s)
                mt: (t in F) == all(implies(p in t, any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in t)) for q in pair_points) for v in bsubsets) for u in subsets)) for p in pair_points) = mF(t)
                hs: all(implies(p in s, any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in s)) for q in pair_points) for v in bsubsets) for u in subsets)) for p in pair_points) = auto
                ht: all(implies(p in t, any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in t)) for q in pair_points) for v in bsubsets) for u in subsets)) for p in pair_points) = auto
                for p in pair_points:
                    if p in s & t:
                        mi: (p in s & t) == (p in s and p in t) = L.member_inter_iff
                        ps: p in s = auto
                        pt: p in t = auto
                        e1: any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in s)) for q in pair_points) for v in bsubsets) for u in subsets) = hs(p)
                        e2: any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in t)) for q in pair_points) for v in bsubsets) for u in subsets) = ht(p)
                        u1, hu1 = choose(e1)
                        v1, hv1 = choose(hu1)
                        u2, hu2 = choose(e2)
                        v2, hv2 = choose(hu2)
                        o1: open_in(top, u1) = auto
                        o2: open_in(top, u2) = auto
                        o3: open_in(top2, v1) = auto
                        o4: open_in(top2, v2) = auto
                        ou: open_in(top, u1 & u2) = L.open_in_inter
                        ov: open_in(top2, v1 & v2) = L.open_in_inter
                        mu: (pair_fst(p) in u1 & u2) == (pair_fst(p) in u1 and pair_fst(p) in u2) = L.member_inter_iff
                        mv: (pair_snd(p) in v1 & v2) == (pair_snd(p) in v1 and pair_snd(p) in v2) = L.member_inter_iff
                        fu: pair_fst(p) in u1 & u2 = auto
                        fv: pair_snd(p) in v1 & v2 = auto
                        a1: all(implies(pair_fst(q) in u1, implies(pair_snd(q) in v1, q in s)) for q in pair_points) = auto
                        a2: all(implies(pair_fst(q) in u2, implies(pair_snd(q) in v2, q in t)) for q in pair_points) = auto
                        for q in pair_points:
                            if pair_fst(q) in u1 & u2:
                                if pair_snd(q) in v1 & v2:
                                    mq1: (pair_fst(q) in u1 & u2) == (pair_fst(q) in u1 and pair_fst(q) in u2) = L.member_inter_iff
                                    mq2: (pair_snd(q) in v1 & v2) == (pair_snd(q) in v1 and pair_snd(q) in v2) = L.member_inter_iff
                                    q1: pair_fst(q) in u1 = auto
                                    q2: pair_snd(q) in v1 = auto
                                    q3: pair_fst(q) in u2 = auto
                                    q4: pair_snd(q) in v2 = auto
                                    qs: q in s = a1(q)
                                    qt: q in t = a2(q)
                                    mq: (q in s & t) == (q in s and q in t) = L.member_inter_iff
                                    r: q in s & t = auto
                        pr: open_in(top, u1 & u2) and open_in(top2, v1 & v2) and pair_fst(p) in u1 & u2 and pair_snd(p) in v1 & v2 and all(implies(pair_fst(q) in u1 & u2, implies(pair_snd(q) in v1 & v2, q in s & t)) for q in pair_points) = auto
                        ev: any(open_in(top, u1 & u2) and open_in(top2, v) and pair_fst(p) in u1 & u2 and pair_snd(p) in v and all(implies(pair_fst(q) in u1 & u2, implies(pair_snd(q) in v, q in s & t)) for q in pair_points) for v in bsubsets) = by(witness=v1 & v2)
                        eu: any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in s & t)) for q in pair_points) for v in bsubsets) for u in subsets) = by(witness=u1 & u2)
                mst: (s & t in F) == all(implies(p in s & t, any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in s & t)) for q in pair_points) for v in bsubsets) for u in subsets)) for p in pair_points) = mF(s & t)
                r2: s & t in F = auto
    for k in pair_families:
        if k <= F:
            for p in pair_points:
                if p in Union(k):
                    ex: any(p in w and w in k for w in pair_sets) = L.member_Union
                    w, hw = choose(ex)
                    pw: p in w = auto
                    wk: w in k = auto
                    wF: w in F = by(L.subsetE, wk)
                    mw: (w in F) == all(implies(p in w, any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) for q in pair_points) for v in bsubsets) for u in subsets)) for p in pair_points) = mF(w)
                    hw2: all(implies(p in w, any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) for q in pair_points) for v in bsubsets) for u in subsets)) for p in pair_points) = auto
                    e1: any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) for q in pair_points) for v in bsubsets) for u in subsets) = hw2(p)
                    u1, hu1 = choose(e1)
                    v1, hv1 = choose(hu1)
                    o1: open_in(top, u1) = auto
                    o3: open_in(top2, v1) = auto
                    fu: pair_fst(p) in u1 = auto
                    fv: pair_snd(p) in v1 = auto
                    a1: all(implies(pair_fst(q) in u1, implies(pair_snd(q) in v1, q in w)) for q in pair_points) = auto
                    for q in pair_points:
                        if pair_fst(q) in u1:
                            if pair_snd(q) in v1:
                                qw: q in w = a1(q)
                                both: q in w and w in k = auto
                                exq: any(q in z and z in k for z in pair_sets) = by(witness=w)
                                r: q in Union(k) = L.member_Union
                    pr: open_in(top, u1) and open_in(top2, v1) and pair_fst(p) in u1 and pair_snd(p) in v1 and all(implies(pair_fst(q) in u1, implies(pair_snd(q) in v1, q in Union(k))) for q in pair_points) = auto
                    ev: any(open_in(top, u1) and open_in(top2, v) and pair_fst(p) in u1 and pair_snd(p) in v and all(implies(pair_fst(q) in u1, implies(pair_snd(q) in v, q in Union(k))) for q in pair_points) for v in bsubsets) = by(witness=v1)
                    eu: any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in Union(k))) for q in pair_points) for v in bsubsets) for u in subsets) = by(witness=u1)
            mk: (Union(k) in F) == all(implies(p in Union(k), any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in Union(k))) for q in pair_points) for v in bsubsets) for u in subsets)) for p in pair_points) = mF(Union(k))
            r3: Union(k) in F = auto
    return by(L.istopology_def, auto)


@theorem(theory="spaces")
def open_in_prod_topology(top: "'a topology", top2: "'b topology", w: "('a, 'b) prod set"):
    """A set is open in the product iff each point has an open rectangle around it inside the set."""
    show(open_in(prod_topology(top, top2), w) == all(implies(p in w, any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) for q in pair_points) for v in bsubsets) for u in subsets)) for p in pair_points))
    F = Pred["('a, 'b) prod set"](lambda w: all(implies(p in w, any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) for q in pair_points) for v in bsubsets) for u in subsets)) for p in pair_points))
    laws: istopology(collect(F)) = L.istopology_prod_topology
    d: open_in(mk_topology(F)) == F = L.topology_rep_abs
    e: open_in(prod_topology(top, top2)) == F = by((L.prod_topology_def, d))
    return by(auto, e)


@theorem(theory="spaces")
def open_in_prod_rectangle(top: "'a topology", top2: "'b topology", u: Set[a], v: Set[b]):
    """A product of open sets is open."""
    given(hu=open_in(top, u), hv=open_in(top2, v))
    show(open_in(prod_topology(top, top2), {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in v}))
    R = {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in v}
    for p in pair_points:
        mR: (p in R) == (pair_fst(p) in u and pair_snd(p) in v) = L.member_collect
    for p in pair_points:
        if p in R:
            m: (p in R) == (pair_fst(p) in u and pair_snd(p) in v) = mR(p)
            f1: pair_fst(p) in u = auto
            f2: pair_snd(p) in v = auto
            for q in pair_points:
                if pair_fst(q) in u:
                    if pair_snd(q) in v:
                        mq: (q in R) == (pair_fst(q) in u and pair_snd(q) in v) = mR(q)
                        r: q in R = auto
            pr: open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in R)) for q in pair_points) = auto
            ev: any(open_in(top, u) and open_in(top2, w) and pair_fst(p) in u and pair_snd(p) in w and all(implies(pair_fst(q) in u, implies(pair_snd(q) in w, q in R)) for q in pair_points) for w in bsubsets) = by(witness=v)
            eu: any(any(open_in(top, c) and open_in(top2, w) and pair_fst(p) in c and pair_snd(p) in w and all(implies(pair_fst(q) in c, implies(pair_snd(q) in w, q in R)) for q in pair_points) for w in bsubsets) for c in subsets) = by(witness=u)
    al: all(implies(p in R, any(any(open_in(top, c) and open_in(top2, w) and pair_fst(p) in c and pair_snd(p) in w and all(implies(pair_fst(q) in c, implies(pair_snd(q) in w, q in R)) for q in pair_points) for w in bsubsets) for c in subsets)) for p in pair_points) = auto
    return by(L.open_in_prod_topology, al)


@theorem(theory="spaces")
def topspace_prod_topology(top: "'a topology", top2: "'b topology"):
    """The space of a product is the product of the spaces."""
    show(topspace(prod_topology(top, top2)) == {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)})
    P = prod_topology(top, top2)
    R = {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)}
    o1: open_in(top, topspace(top)) = L.open_in_topspace
    o2: open_in(top2, topspace(top2)) = L.open_in_topspace
    oR: open_in(P, R) = L.open_in_prod_rectangle
    s1: R <= topspace(P) = L.open_in_subset
    oP: open_in(P, topspace(P)) = L.open_in_topspace
    al: all(implies(p in topspace(P), any(any(open_in(top, c) and open_in(top2, w) and pair_fst(p) in c and pair_snd(p) in w and all(implies(pair_fst(q) in c, implies(pair_snd(q) in w, q in topspace(P))) for q in pair_points) for w in bsubsets) for c in subsets)) for p in pair_points) = by(L.open_in_prod_topology, oP)
    for p in pair_points:
        if p in topspace(P):
            e1: any(any(open_in(top, c) and open_in(top2, w) and pair_fst(p) in c and pair_snd(p) in w and all(implies(pair_fst(q) in c, implies(pair_snd(q) in w, q in topspace(P))) for q in pair_points) for w in bsubsets) for c in subsets) = al(p)
            c, hc = choose(e1)
            w, hw = choose(hc)
            oc: open_in(top, c) = auto
            ow: open_in(top2, w) = auto
            fc: pair_fst(p) in c = auto
            sw: pair_snd(p) in w = auto
            cs: c <= topspace(top) = L.open_in_subset
            ws: w <= topspace(top2) = L.open_in_subset
            f1: pair_fst(p) in topspace(top) = by(L.subsetE, cs, fc)
            f2: pair_snd(p) in topspace(top2) = by(L.subsetE, ws, sw)
            m: (p in R) == (pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)) = L.member_collect
            r: p in R = auto
    s2: topspace(P) <= R = L.subset_def
    return by(L.subset_antisym, s2, s1)


# Continuity.

@register_domain("cpoints")
def _cpoints(_compiler, _node):
    """``z in cpoints``: ``z`` ranges over ``'c``."""
    return Domain(TVar("c"))


@register_domain("csubsets")
def _csubsets(_compiler, _node):
    """``v in csubsets``: ``v`` ranges over the sets of elements of ``'c``."""
    return Domain(setT(TVar("c")))


@theorem(theory="spaces")
def continuous_map_in_topspace(top: "'a topology", top2: "'b topology", f: "'a ⇒ 'b", x: a):
    """A continuous map sends points of the space to points of the space."""
    given(h=continuous_map(top, top2, f), hx=x in topspace(top))
    show(f(x) in topspace(top2))
    d = L.continuous_map_def(h)
    return auto


@theorem(theory="spaces")
def continuous_map_open_preimage(top: "'a topology", top2: "'b topology", f: "'a ⇒ 'b", u: Set[b]):
    """The preimage of an open set under a continuous map is open."""
    given(h=continuous_map(top, top2, f), hu=open_in(top2, u))
    show(open_in(top, {x for x in points if x in topspace(top) and f(x) in u}))
    d = L.continuous_map_def(h)
    return auto


@theorem(theory="spaces")
def continuous_map_intro(top: "'a topology", top2: "'b topology", f: "'a ⇒ 'b"):
    """A map into the space with open preimages is continuous."""
    given(h1=all(implies(x in topspace(top), f(x) in topspace(top2)) for x in points), h2=all(implies(open_in(top2, u), open_in(top, {x for x in points if x in topspace(top) and f(x) in u})) for u in bsubsets))
    show(continuous_map(top, top2, f))
    both: all(implies(x in topspace(top), f(x) in topspace(top2)) for x in points) and all(implies(open_in(top2, u), open_in(top, {x for x in points if x in topspace(top) and f(x) in u})) for u in bsubsets) = auto
    return by(L.continuous_map_def, both)


@theorem(theory="spaces")
def continuous_map_pointwise(top: "'a topology", top2: "'b topology", f: "'a ⇒ 'b"):
    """A map is continuous iff it is continuous at every point."""
    show(continuous_map(top, top2, f) == all(implies(x in topspace(top), f(x) in topspace(top2) and all(implies(open_in(top2, u), implies(f(x) in u, any(open_in(top, v) and x in v and all(implies(z in v, f(z) in u) for z in points) for v in subsets))) for u in bsubsets)) for x in points))
    if continuous_map(top, top2, f):
        h: continuous_map(top, top2, f) = auto
        for x in points:
            if x in topspace(top):
                fx: f(x) in topspace(top2) = L.continuous_map_in_topspace
                for u in bsubsets:
                    if open_in(top2, u):
                        if f(x) in u:
                            V = {z for z in points if z in topspace(top) and f(z) in u}
                            o: open_in(top, V) = L.continuous_map_open_preimage
                            m: (x in V) == (x in topspace(top) and f(x) in u) = L.member_collect
                            xV: x in V = auto
                            for z in points:
                                if z in V:
                                    mz: (z in V) == (z in topspace(top) and f(z) in u) = L.member_collect
                                    r: f(z) in u = auto
                            pr: open_in(top, V) and x in V and all(implies(z in V, f(z) in u) for z in points) = auto
                            ex: any(open_in(top, v) and x in v and all(implies(z in v, f(z) in u) for z in points) for v in subsets) = by(witness=V)
                al: f(x) in topspace(top2) and all(implies(open_in(top2, u), implies(f(x) in u, any(open_in(top, v) and x in v and all(implies(z in v, f(z) in u) for z in points) for v in subsets))) for u in bsubsets) = auto
    if all(implies(x in topspace(top), f(x) in topspace(top2) and all(implies(open_in(top2, u), implies(f(x) in u, any(open_in(top, v) and x in v and all(implies(z in v, f(z) in u) for z in points) for v in subsets))) for u in bsubsets)) for x in points):
        h2: all(implies(x in topspace(top), f(x) in topspace(top2) and all(implies(open_in(top2, u), implies(f(x) in u, any(open_in(top, v) and x in v and all(implies(z in v, f(z) in u) for z in points) for v in subsets))) for u in bsubsets)) for x in points) = auto
        for x in points:
            if x in topspace(top):
                q: f(x) in topspace(top2) and all(implies(open_in(top2, u), implies(f(x) in u, any(open_in(top, v) and x in v and all(implies(z in v, f(z) in u) for z in points) for v in subsets))) for u in bsubsets) = h2(x)
                r: f(x) in topspace(top2) = auto
        for u in bsubsets:
            if open_in(top2, u):
                V = {x for x in points if x in topspace(top) and f(x) in u}
                for x in points:
                    if x in V:
                        m: (x in V) == (x in topspace(top) and f(x) in u) = L.member_collect
                        xt: x in topspace(top) = auto
                        fu: f(x) in u = auto
                        q2: f(x) in topspace(top2) and all(implies(open_in(top2, w), implies(f(x) in w, any(open_in(top, v) and x in v and all(implies(z in v, f(z) in w) for z in points) for v in subsets))) for w in bsubsets) = h2(x)
                        al2: all(implies(open_in(top2, w), implies(f(x) in w, any(open_in(top, v) and x in v and all(implies(z in v, f(z) in w) for z in points) for v in subsets))) for w in bsubsets) = auto
                        ex: any(open_in(top, v) and x in v and all(implies(z in v, f(z) in u) for z in points) for v in subsets) = al2(u)
                        v, hv = choose(ex)
                        ov: open_in(top, v) = auto
                        xv: x in v = auto
                        av: all(implies(z in v, f(z) in u) for z in points) = auto
                        vs: v <= topspace(top) = L.open_in_subset
                        for z in points:
                            if z in v:
                                zt: z in topspace(top) = by(L.subsetE, vs)
                                zu: f(z) in u = av(z)
                                mz: (z in V) == (z in topspace(top) and f(z) in u) = L.member_collect
                                zV: z in V = auto
                        sub: v <= V = L.subset_def
                        pr: open_in(top, v) and x in v and v <= V = auto
                        ex2: any(open_in(top, t) and x in t and t <= V for t in subsets) = by(witness=v)
                al3: all(implies(x in V, any(open_in(top, t) and x in t and t <= V for t in subsets)) for x in points) = auto
                oV: open_in(top, V) = by(L.open_in_subopen, al3)
        in1: all(implies(x in topspace(top), f(x) in topspace(top2)) for x in points) = auto
        r2: continuous_map(top, top2, f) = L.continuous_map_intro
    return auto


@theorem(theory="spaces")
def continuous_map_id(top: "'a topology"):
    """The identity is continuous."""
    show(continuous_map(top, top, lambda x: x))
    g = Fn[a, a](lambda x: x)
    for x in points:
        if x in topspace(top):
            m: g(x) in topspace(top) = auto
    for u in subsets:
        if open_in(top, u):
            o: open_in(top, u) = auto
            us: u <= topspace(top) = L.open_in_subset
            V = {x for x in points if x in topspace(top) and g(x) in u}
            for x in points:
                m: (x in V) == (x in topspace(top) and g(x) in u) = L.member_collect
                if x in u:
                    xt: x in topspace(top) = by(L.subsetE, us)
                iff: (x in V) == (x in u) = auto
            e: V == u = L.member_ext
            oV: open_in(top, V) = by(e, o)
    r: continuous_map(top, top, g) = L.continuous_map_intro
    return auto


@theorem(theory="spaces")
def continuous_map_const(top: "'a topology", top2: "'b topology", c: b):
    """A constant map is continuous."""
    given(h=c in topspace(top2))
    show(continuous_map(top, top2, lambda x: c))
    g = Fn[a, b](lambda x: c)
    for x in points:
        if x in topspace(top):
            e: g(x) == c = auto
            m: g(x) in topspace(top2) = by(e, h)
            for u in bsubsets:
                if open_in(top2, u):
                    if g(x) in u:
                        ot: open_in(top, topspace(top)) = L.open_in_topspace
                        for z in points:
                            if z in topspace(top):
                                ez: g(z) == g(x) = auto
                                q: g(z) in u = auto
                        pr: open_in(top, topspace(top)) and x in topspace(top) and all(implies(z in topspace(top), g(z) in u) for z in points) = auto
                        ex: any(open_in(top, v) and x in v and all(implies(z in v, g(z) in u) for z in points) for v in subsets) = by(witness=topspace(top))
            al: g(x) in topspace(top2) and all(implies(open_in(top2, u), implies(g(x) in u, any(open_in(top, v) and x in v and all(implies(z in v, g(z) in u) for z in points) for v in subsets))) for u in bsubsets) = auto
    al3: all(implies(x in topspace(top), g(x) in topspace(top2) and all(implies(open_in(top2, u), implies(g(x) in u, any(open_in(top, v) and x in v and all(implies(z in v, g(z) in u) for z in points) for v in subsets))) for u in bsubsets)) for x in points) = auto
    r: continuous_map(top, top2, g) = by(L.continuous_map_pointwise, al3)
    return auto


@theorem(theory="spaces")
def continuous_map_eq(top: "'a topology", top2: "'b topology", f: "'a ⇒ 'b", g: "'a ⇒ 'b"):
    """A map agreeing with a continuous map on the space is continuous."""
    given(h=continuous_map(top, top2, f), e=all(implies(x in topspace(top), f(x) == g(x)) for x in points))
    show(continuous_map(top, top2, g))
    for x in points:
        if x in topspace(top):
            fx: f(x) in topspace(top2) = L.continuous_map_in_topspace
            q: f(x) == g(x) = e(x)
            m: g(x) in topspace(top2) = by(q, fx)
    for u in bsubsets:
        if open_in(top2, u):
            V = {x for x in points if x in topspace(top) and f(x) in u}
            W = {x for x in points if x in topspace(top) and g(x) in u}
            o: open_in(top, V) = L.continuous_map_open_preimage
            for x in points:
                mv: (x in V) == (x in topspace(top) and f(x) in u) = L.member_collect
                mw: (x in W) == (x in topspace(top) and g(x) in u) = L.member_collect
                if x in topspace(top):
                    q: f(x) == g(x) = e(x)
                    qq: (f(x) in u) == (g(x) in u) = by(q)
                iff: (x in W) == (x in V) = auto
            eq: W == V = L.member_ext
            oW: open_in(top, W) = by(eq, o)
    return L.continuous_map_intro


@theorem(theory="spaces")
def continuous_map_compose(top: "'a topology", top2: "'b topology", top3: "'c topology", f: "'a ⇒ 'b", g: "'b ⇒ 'c"):
    """A composition of continuous maps is continuous."""
    given(hf=continuous_map(top, top2, f), hg=continuous_map(top2, top3, g))
    show(continuous_map(top, top3, lambda x: g(f(x))))
    h = Fn[a, "'c"](lambda x: g(f(x)))
    for x in points:
        if x in topspace(top):
            fx: f(x) in topspace(top2) = L.continuous_map_in_topspace
            gx: g(f(x)) in topspace(top3) = L.continuous_map_in_topspace
            e: h(x) == g(f(x)) = auto
            m: h(x) in topspace(top3) = by(e, gx)
    for u in csubsets:
        if open_in(top3, u):
            V = {y for y in bpoints if y in topspace(top2) and g(y) in u}
            oV: open_in(top2, V) = L.continuous_map_open_preimage
            W = {x for x in points if x in topspace(top) and f(x) in V}
            oW: open_in(top, W) = L.continuous_map_open_preimage
            Z = {x for x in points if x in topspace(top) and h(x) in u}
            for x in points:
                mz: (x in Z) == (x in topspace(top) and h(x) in u) = L.member_collect
                mw: (x in W) == (x in topspace(top) and f(x) in V) = L.member_collect
                mv: (f(x) in V) == (f(x) in topspace(top2) and g(f(x)) in u) = L.member_collect
                if x in topspace(top):
                    fx: f(x) in topspace(top2) = L.continuous_map_in_topspace
                    e: h(x) == g(f(x)) = auto
                    q: (h(x) in u) == (g(f(x)) in u) = by(e)
                    p1: (f(x) in V) == (g(f(x)) in u) = auto
                    p2: (x in Z) == (x in W) = auto
                if ~(x in topspace(top)):
                    n1: ~(x in Z) = auto
                    n2: ~(x in W) = auto
                iff: (x in Z) == (x in W) = auto
            eq: Z == W = L.member_ext
            oZ: open_in(top, Z) = by(eq, oW)
    r: continuous_map(top, top3, h) = L.continuous_map_intro
    return auto


@theorem(theory="spaces")
def continuous_map_closed_preimage(top: "'a topology", top2: "'b topology", f: "'a ⇒ 'b"):
    """A map is continuous iff preimages of closed sets are closed."""
    show(continuous_map(top, top2, f) == (all(implies(x in topspace(top), f(x) in topspace(top2)) for x in points) and all(implies(closed_in(top2, c), closed_in(top, {x for x in points if x in topspace(top) and f(x) in c})) for c in bsubsets)))
    if continuous_map(top, top2, f):
        h: continuous_map(top, top2, f) = auto
        for x in points:
            if x in topspace(top):
                fx: f(x) in topspace(top2) = L.continuous_map_in_topspace
        for c in bsubsets:
            if closed_in(top2, c):
                cd: c <= topspace(top2) and open_in(top2, diff(topspace(top2), c)) = by(L.closed_in_def, auto)
                od: open_in(top2, diff(topspace(top2), c)) = auto
                V = {x for x in points if x in topspace(top) and f(x) in diff(topspace(top2), c)}
                oV: open_in(top, V) = L.continuous_map_open_preimage
                P = {x for x in points if x in topspace(top) and f(x) in c}
                for x in points:
                    mv: (x in V) == (x in topspace(top) and f(x) in diff(topspace(top2), c)) = L.member_collect
                    mp: (x in P) == (x in topspace(top) and f(x) in c) = L.member_collect
                    md: (f(x) in diff(topspace(top2), c)) == (f(x) in topspace(top2) and ~(f(x) in c)) = L.member_diff
                    md2: (x in diff(topspace(top), P)) == (x in topspace(top) and ~(x in P)) = L.member_diff
                    if x in topspace(top):
                        fx: f(x) in topspace(top2) = L.continuous_map_in_topspace
                    iff: (x in diff(topspace(top), P)) == (x in V) = auto
                eq: diff(topspace(top), P) == V = L.member_ext
                o: open_in(top, diff(topspace(top), P)) = by(eq, oV)
                for x in points:
                    if x in P:
                        mp: (x in P) == (x in topspace(top) and f(x) in c) = L.member_collect
                        xt: x in topspace(top) = auto
                sub: P <= topspace(top) = L.subset_def
                both: P <= topspace(top) and open_in(top, diff(topspace(top), P)) = auto
                cP: closed_in(top, P) = by(L.closed_in_def, both)
        r: all(implies(x in topspace(top), f(x) in topspace(top2)) for x in points) and all(implies(closed_in(top2, c), closed_in(top, {x for x in points if x in topspace(top) and f(x) in c})) for c in bsubsets) = auto
    if all(implies(x in topspace(top), f(x) in topspace(top2)) for x in points) and all(implies(closed_in(top2, c), closed_in(top, {x for x in points if x in topspace(top) and f(x) in c})) for c in bsubsets):
        m1: all(implies(x in topspace(top), f(x) in topspace(top2)) for x in points) = auto
        m2: all(implies(closed_in(top2, c), closed_in(top, {x for x in points if x in topspace(top) and f(x) in c})) for c in bsubsets) = auto
        for u in bsubsets:
            if open_in(top2, u):
                us: u <= topspace(top2) = L.open_in_subset
                C = diff(topspace(top2), u)
                ou: u <= topspace(top2) and closed_in(top2, C) = by(L.open_in_closed_in_eq, auto)
                cC: closed_in(top2, C) = auto
                P = {x for x in points if x in topspace(top) and f(x) in C}
                cP: closed_in(top, P) = m2(C)
                cd: P <= topspace(top) and open_in(top, diff(topspace(top), P)) = by(L.closed_in_def, cP)
                oP: open_in(top, diff(topspace(top), P)) = auto
                V = {x for x in points if x in topspace(top) and f(x) in u}
                for x in points:
                    mv: (x in V) == (x in topspace(top) and f(x) in u) = L.member_collect
                    mp: (x in P) == (x in topspace(top) and f(x) in C) = L.member_collect
                    md: (f(x) in C) == (f(x) in topspace(top2) and ~(f(x) in u)) = L.member_diff
                    md2: (x in diff(topspace(top), P)) == (x in topspace(top) and ~(x in P)) = L.member_diff
                    if x in topspace(top):
                        fx: f(x) in topspace(top2) = m1(x)
                    iff: (x in V) == (x in diff(topspace(top), P)) = auto
                eq: V == diff(topspace(top), P) = L.member_ext
                oV: open_in(top, V) = by(eq, oP)
        r2: continuous_map(top, top2, f) = L.continuous_map_intro
    return auto


@theorem(theory="spaces")
def continuous_map_from_subtopology(top: "'a topology", top2: "'b topology", f: "'a ⇒ 'b", s: Set[a]):
    """A continuous map stays continuous on a subspace."""
    given(h=continuous_map(top, top2, f))
    show(continuous_map(subtopology(top, s), top2, f))
    S = subtopology(top, s)
    ts: topspace(S) == topspace(top) & s = L.topspace_subtopology
    for x in points:
        if x in topspace(S):
            mi: (x in topspace(top) & s) == (x in topspace(top) and x in s) = L.member_inter_iff
            xS: x in topspace(S) = auto
            x2: x in topspace(top) & s = by(ts, xS)
            xt: x in topspace(top) = auto
            fx: f(x) in topspace(top2) = L.continuous_map_in_topspace
    for u in bsubsets:
        if open_in(top2, u):
            V = {x for x in points if x in topspace(top) and f(x) in u}
            oV: open_in(top, V) = L.continuous_map_open_preimage
            W = {x for x in points if x in topspace(S) and f(x) in u}
            for x in points:
                mw: (x in W) == (x in topspace(S) and f(x) in u) = L.member_collect
                mv: (x in V) == (x in topspace(top) and f(x) in u) = L.member_collect
                mi: (x in topspace(top) & s) == (x in topspace(top) and x in s) = L.member_inter_iff
                mt: (x in topspace(S)) == (x in topspace(top) & s) = by(ts)
                mi2: (x in V & s) == (x in V and x in s) = L.member_inter_iff
                iff: (x in W) == (x in V & s) = auto
            eq: W == V & s = L.member_ext
            oW2: open_in(S, V & s) = L.open_in_subtopology_inter
            oW: open_in(S, W) = by(eq, oW2)
    return L.continuous_map_intro


@theorem(theory="spaces")
def continuous_map_into_subtopology(top: "'a topology", top2: "'b topology", f: "'a ⇒ 'b", s: Set[b]):
    """A continuous map with values in a set is continuous into that subspace."""
    show(continuous_map(top, subtopology(top2, s), f) == (continuous_map(top, top2, f) and all(implies(x in topspace(top), f(x) in s) for x in points)))
    S = subtopology(top2, s)
    ts: topspace(S) == topspace(top2) & s = L.topspace_subtopology
    if continuous_map(top, S, f):
        h: continuous_map(top, S, f) = auto
        for x in points:
            if x in topspace(top):
                fx: f(x) in topspace(S) = L.continuous_map_in_topspace
                mt: (f(x) in topspace(S)) == (f(x) in topspace(top2) & s) = by(ts)
                mi: (f(x) in topspace(top2) & s) == (f(x) in topspace(top2) and f(x) in s) = L.member_inter_iff
                q1: f(x) in topspace(top2) = auto
                q2: f(x) in s = auto
        for x in points:
            if x in topspace(top):
                fx2: f(x) in topspace(S) = L.continuous_map_in_topspace
                mt2: (f(x) in topspace(S)) == (f(x) in topspace(top2) & s) = by(ts)
                mi2: (f(x) in topspace(top2) & s) == (f(x) in topspace(top2) and f(x) in s) = L.member_inter_iff
                q3: f(x) in topspace(top2) = auto
        for u in bsubsets:
            if open_in(top2, u):
                oS: open_in(S, u & s) = L.open_in_subtopology_inter
                V = {x for x in points if x in topspace(top) and f(x) in u & s}
                oV: open_in(top, V) = L.continuous_map_open_preimage
                W = {x for x in points if x in topspace(top) and f(x) in u}
                for x in points:
                    mw: (x in W) == (x in topspace(top) and f(x) in u) = L.member_collect
                    mv: (x in V) == (x in topspace(top) and f(x) in u & s) = L.member_collect
                    mi: (f(x) in u & s) == (f(x) in u and f(x) in s) = L.member_inter_iff
                    if x in topspace(top):
                        fs: f(x) in s = auto
                    iff: (x in W) == (x in V) = auto
                eq: W == V = L.member_ext
                oW: open_in(top, W) = by(eq, oV)
        r1: continuous_map(top, top2, f) = L.continuous_map_intro
        r: continuous_map(top, top2, f) and all(implies(x in topspace(top), f(x) in s) for x in points) = auto
    if continuous_map(top, top2, f) and all(implies(x in topspace(top), f(x) in s) for x in points):
        h2: continuous_map(top, top2, f) = auto
        hs: all(implies(x in topspace(top), f(x) in s) for x in points) = auto
        for x in points:
            if x in topspace(top):
                fx: f(x) in topspace(top2) = L.continuous_map_in_topspace
                fs: f(x) in s = hs(x)
                mi: (f(x) in topspace(top2) & s) == (f(x) in topspace(top2) and f(x) in s) = L.member_inter_iff
                m2: f(x) in topspace(top2) & s = auto
                m: f(x) in topspace(S) = by(ts, m2)
        for u in bsubsets:
            if open_in(S, u):
                ex: any(open_in(top2, t) and u == t & s for t in bsubsets) = by(L.open_in_subtopology, auto)
                t, ht = choose(ex)
                ot: open_in(top2, t) = auto
                ue: u == t & s = auto
                V = {x for x in points if x in topspace(top) and f(x) in t}
                oV: open_in(top, V) = L.continuous_map_open_preimage
                W = {x for x in points if x in topspace(top) and f(x) in u}
                for x in points:
                    mw: (x in W) == (x in topspace(top) and f(x) in u) = L.member_collect
                    mv: (x in V) == (x in topspace(top) and f(x) in t) = L.member_collect
                    mi: (f(x) in t & s) == (f(x) in t and f(x) in s) = L.member_inter_iff
                    mu: (f(x) in u) == (f(x) in t & s) = by(ue)
                    if x in topspace(top):
                        fs: f(x) in s = hs(x)
                    iff: (x in W) == (x in V) = auto
                eq: W == V = L.member_ext
                oW: open_in(top, W) = by(eq, oV)
        r3: continuous_map(top, S, f) = L.continuous_map_intro
    return auto


@theorem(theory="spaces")
def continuous_map_limit(top: "'a topology", top2: "'b topology", f: "'a ⇒ 'b", g: "'c ⇒ 'a", l: a, net: "'c net"):
    """A continuous map preserves limits of nets."""
    given(hf=continuous_map(top, top2, f), hg=limitin(top, g, l, net))
    show(limitin(top2, lambda x: f(g(x)), f(l), net))
    k = Fn["'c", b](lambda x: f(g(x)))
    d: l in topspace(top) and all(implies(open_in(top, u) and l in u, eventually(lambda x: g(x) in u, net)) for u in subsets) = by(L.limitin_def, hg)
    lt: l in topspace(top) = auto
    al: all(implies(open_in(top, u) and l in u, eventually(lambda x: g(x) in u, net)) for u in subsets) = auto
    fl: f(l) in topspace(top2) = L.continuous_map_in_topspace
    for u in bsubsets:
        if open_in(top2, u) and f(l) in u:
            ou: open_in(top2, u) = auto
            flu: f(l) in u = auto
            V = {x for x in points if x in topspace(top) and f(x) in u}
            oV: open_in(top, V) = L.continuous_map_open_preimage
            ml: (l in V) == (l in topspace(top) and f(l) in u) = L.member_collect
            lV: l in V = auto
            pr: open_in(top, V) and l in V = auto
            ev: eventually(lambda x: g(x) in V, net) = al(V)
            for x in cpoints:
                if g(x) in V:
                    m: (g(x) in V) == (g(x) in topspace(top) and f(g(x)) in u) = L.member_collect
                    e: k(x) == f(g(x)) = auto
                    q: f(g(x)) in u = auto
                    r: k(x) in u = by(e, q)
            r2: eventually(lambda x: k(x) in u, net) = L.eventually_mono
    both: f(l) in topspace(top2) and all(implies(open_in(top2, u) and f(l) in u, eventually(lambda x: k(x) in u, net)) for u in bsubsets) = auto
    r3: limitin(top2, k, f(l), net) = by(L.limitin_def, both)
    return auto


@theorem(theory="spaces")
def continuous_map_fst(top: "'a topology", top2: "'b topology"):
    """The first projection is continuous."""
    show(continuous_map(prod_topology(top, top2), top, lambda p: pair_fst(p)))
    P = prod_topology(top, top2)
    g = Fn["('a, 'b) prod", a](lambda p: pair_fst(p))
    tp: topspace(P) == {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)} = L.topspace_prod_topology
    for p in pair_points:
        mt: (p in {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)}) == (pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)) = L.member_collect
    for p in pair_points:
        if p in topspace(P):
            mt: (p in {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)}) == (pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)) = L.member_collect
            mm: (p in topspace(P)) == (pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)) = by(tp, mt)
            f1: pair_fst(p) in topspace(top) = auto
            e: g(p) == pair_fst(p) = auto
            m: g(p) in topspace(top) = by(e, f1)
    for u in subsets:
        if open_in(top, u):
            ou: open_in(top, u) = auto
            us: u <= topspace(top) = L.open_in_subset
            o2: open_in(top2, topspace(top2)) = L.open_in_topspace
            R = {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in topspace(top2)}
            oR: open_in(P, R) = L.open_in_prod_rectangle
            V = {p for p in pair_points if p in topspace(P) and g(p) in u}
            for p in pair_points:
                mr: (p in R) == (pair_fst(p) in u and pair_snd(p) in topspace(top2)) = L.member_collect
                mv: (p in V) == (p in topspace(P) and g(p) in u) = L.member_collect
                mt: (p in {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)}) == (pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)) = L.member_collect
                mp: (p in topspace(P)) == (pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)) = by(tp, mt)
                e: g(p) == pair_fst(p) = auto
                q: (g(p) in u) == (pair_fst(p) in u) = by(e)
                if pair_fst(p) in u:
                    u1: pair_fst(p) in u = auto
                    f1: pair_fst(p) in topspace(top) = by(L.subsetE, us, u1)
                iff: (p in V) == (p in R) = auto
            eq: V == R = L.member_ext
            oV: open_in(P, V) = by(eq, oR)
    r: continuous_map(P, top, g) = L.continuous_map_intro
    return auto


@theorem(theory="spaces")
def continuous_map_snd(top: "'a topology", top2: "'b topology"):
    """The second projection is continuous."""
    show(continuous_map(prod_topology(top, top2), top2, lambda p: pair_snd(p)))
    P = prod_topology(top, top2)
    g = Fn["('a, 'b) prod", b](lambda p: pair_snd(p))
    tp: topspace(P) == {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)} = L.topspace_prod_topology
    for p in pair_points:
        if p in topspace(P):
            mt: (p in {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)}) == (pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)) = L.member_collect
            mm: (p in topspace(P)) == (pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)) = by(tp, mt)
            f2: pair_snd(p) in topspace(top2) = auto
            e: g(p) == pair_snd(p) = auto
            m: g(p) in topspace(top2) = by(e, f2)
    for u in bsubsets:
        if open_in(top2, u):
            ou: open_in(top2, u) = auto
            us: u <= topspace(top2) = L.open_in_subset
            o1: open_in(top, topspace(top)) = L.open_in_topspace
            R = {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in u}
            oR: open_in(P, R) = L.open_in_prod_rectangle
            V = {p for p in pair_points if p in topspace(P) and g(p) in u}
            for p in pair_points:
                mr: (p in R) == (pair_fst(p) in topspace(top) and pair_snd(p) in u) = L.member_collect
                mv: (p in V) == (p in topspace(P) and g(p) in u) = L.member_collect
                mt: (p in {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)}) == (pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)) = L.member_collect
                mp: (p in topspace(P)) == (pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)) = by(tp, mt)
                e: g(p) == pair_snd(p) = auto
                q: (g(p) in u) == (pair_snd(p) in u) = by(e)
                if pair_snd(p) in u:
                    u2: pair_snd(p) in u = auto
                    f2: pair_snd(p) in topspace(top2) = by(L.subsetE, us, u2)
                iff: (p in V) == (p in R) = auto
            eq: V == R = L.member_ext
            oV: open_in(P, V) = by(eq, oR)
    r: continuous_map(P, top2, g) = L.continuous_map_intro
    return auto


@theorem(theory="spaces")
def continuous_map_pair(top: "'a topology", top2: "'b topology", top3: "'c topology", f: "'a ⇒ 'b", g: "'a ⇒ 'c"):
    """A map into a product is continuous iff both components are."""
    show(continuous_map(top, prod_topology(top2, top3), lambda x: Pair(f(x), g(x))) == (continuous_map(top, top2, f) and continuous_map(top, top3, g)))
    P = prod_topology(top2, top3)
    k = Fn[a, "('b, 'c) prod"](lambda x: Pair(f(x), g(x)))
    tp: topspace(P) == {p for p in bc_points if pair_fst(p) in topspace(top2) and pair_snd(p) in topspace(top3)} = L.topspace_prod_topology
    for x in points:
        ke: k(x) == Pair(f(x), g(x)) = auto
        k10: pair_fst(Pair(f(x), g(x))) == f(x) = L.pair_fst_def_1
        k1: pair_fst(k(x)) == f(x) = by(ke, k10)
        k20: pair_snd(Pair(f(x), g(x))) == g(x) = L.pair_snd_def_1
        k2: pair_snd(k(x)) == g(x) = by(ke, k20)
        mt: (k(x) in {p for p in bc_points if pair_fst(p) in topspace(top2) and pair_snd(p) in topspace(top3)}) == (pair_fst(k(x)) in topspace(top2) and pair_snd(k(x)) in topspace(top3)) = L.member_collect
        mk: (k(x) in topspace(P)) == (f(x) in topspace(top2) and g(x) in topspace(top3)) = by(tp, mt, k1, k2)
    if continuous_map(top, P, k):
        hk: continuous_map(top, P, k) = auto
        cd: all(implies(x in topspace(top), k(x) in topspace(P)) for x in points) and all(implies(open_in(P, w), open_in(top, {x for x in points if x in topspace(top) and k(x) in w})) for w in bc_sets) = by(L.continuous_map_def, hk)
        kin: all(implies(x in topspace(top), k(x) in topspace(P)) for x in points) = auto
        kop: all(implies(open_in(P, w), open_in(top, {x for x in points if x in topspace(top) and k(x) in w})) for w in bc_sets) = auto
        for x in points:
            if x in topspace(top):
                kx0: k(x) in topspace(P) = kin(x)
                mk0: (k(x) in topspace(P)) == (f(x) in topspace(top2) and g(x) in topspace(top3)) = auto
                both0: f(x) in topspace(top2) and g(x) in topspace(top3) = auto
        for x in points:
            if x in topspace(top):
                kx: k(x) in topspace(P) = kin(x)
                mk1: (k(x) in topspace(P)) == (f(x) in topspace(top2) and g(x) in topspace(top3)) = auto
                in1: f(x) in topspace(top2) = auto
        for u in bsubsets:
            if open_in(top2, u):
                ou: open_in(top2, u) = auto
                o2: open_in(top3, topspace(top3)) = L.open_in_topspace
                R = {p for p in bc_points if pair_fst(p) in u and pair_snd(p) in topspace(top3)}
                oR: open_in(P, R) = L.open_in_prod_rectangle
                W = {x for x in points if x in topspace(top) and k(x) in R}
                oW: open_in(top, W) = kop(R)
                V = {x for x in points if x in topspace(top) and f(x) in u}
                for x in points:
                    mv: (x in V) == (x in topspace(top) and f(x) in u) = L.member_collect
                    mw: (x in W) == (x in topspace(top) and k(x) in R) = L.member_collect
                    mr: (k(x) in R) == (pair_fst(k(x)) in u and pair_snd(k(x)) in topspace(top3)) = L.member_collect
                    k1: pair_fst(k(x)) == f(x) = auto
                    k2: pair_snd(k(x)) == g(x) = auto
                    q1: (pair_fst(k(x)) in u) == (f(x) in u) = by(k1)
                    q2: (pair_snd(k(x)) in topspace(top3)) == (g(x) in topspace(top3)) = by(k2)
                    q: (k(x) in R) == (f(x) in u and g(x) in topspace(top3)) = by(blast, mr, q1, q2)
                    if x in topspace(top):
                        b0: f(x) in topspace(top2) and g(x) in topspace(top3) = both0(x)
                        o: g(x) in topspace(top3) = auto
                    iff: (x in V) == (x in W) = by(blast, mv, mw, q, both0)
                eq: V == W = L.member_ext
                oV: open_in(top, V) = by(eq, oW)
        r1: continuous_map(top, top2, f) = L.continuous_map_intro
        for x in points:
            if x in topspace(top):
                kx: k(x) in topspace(P) = kin(x)
                mk2: (k(x) in topspace(P)) == (f(x) in topspace(top2) and g(x) in topspace(top3)) = auto
                in2: g(x) in topspace(top3) = auto
        for u in csubsets:
            if open_in(top3, u):
                ou: open_in(top3, u) = auto
                o2: open_in(top2, topspace(top2)) = L.open_in_topspace
                R = {p for p in bc_points if pair_fst(p) in topspace(top2) and pair_snd(p) in u}
                oR: open_in(P, R) = L.open_in_prod_rectangle
                W = {x for x in points if x in topspace(top) and k(x) in R}
                oW: open_in(top, W) = kop(R)
                V = {x for x in points if x in topspace(top) and g(x) in u}
                for x in points:
                    mv: (x in V) == (x in topspace(top) and g(x) in u) = L.member_collect
                    mw: (x in W) == (x in topspace(top) and k(x) in R) = L.member_collect
                    mr: (k(x) in R) == (pair_fst(k(x)) in topspace(top2) and pair_snd(k(x)) in u) = L.member_collect
                    k1: pair_fst(k(x)) == f(x) = auto
                    k2: pair_snd(k(x)) == g(x) = auto
                    q1: (pair_fst(k(x)) in topspace(top2)) == (f(x) in topspace(top2)) = by(k1)
                    q2: (pair_snd(k(x)) in u) == (g(x) in u) = by(k2)
                    q: (k(x) in R) == (f(x) in topspace(top2) and g(x) in u) = by(blast, mr, q1, q2)
                    if x in topspace(top):
                        b0: f(x) in topspace(top2) and g(x) in topspace(top3) = both0(x)
                        o: f(x) in topspace(top2) = auto
                    iff: (x in V) == (x in W) = by(blast, mv, mw, q, both0)
                eq: V == W = L.member_ext
                oV: open_in(top, V) = by(eq, oW)
        r2: continuous_map(top, top3, g) = L.continuous_map_intro
        r: continuous_map(top, top2, f) and continuous_map(top, top3, g) = auto
    if continuous_map(top, top2, f) and continuous_map(top, top3, g):
        hf: continuous_map(top, top2, f) = auto
        hg: continuous_map(top, top3, g) = auto
        for x in points:
            if x in topspace(top):
                fx: f(x) in topspace(top2) = L.continuous_map_in_topspace
                gx: g(x) in topspace(top3) = L.continuous_map_in_topspace
                mk: (k(x) in topspace(P)) == (f(x) in topspace(top2) and g(x) in topspace(top3)) = auto
                m: k(x) in topspace(P) = auto
        for w in bc_sets:
            if open_in(P, w):
                ow: open_in(P, w) = auto
                al: all(implies(p in w, any(any(open_in(top2, u) and open_in(top3, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) for q in bc_points) for v in csubsets) for u in bsubsets)) for p in bc_points) = by(L.open_in_prod_topology, ow)
                V = {x for x in points if x in topspace(top) and k(x) in w}
                for x in points:
                    if x in V:
                        mv: (x in V) == (x in topspace(top) and k(x) in w) = L.member_collect
                        xt: x in topspace(top) = auto
                        kw: k(x) in w = auto
                        e1: any(any(open_in(top2, u) and open_in(top3, v) and pair_fst(k(x)) in u and pair_snd(k(x)) in v and all(implies(pair_fst(q) in u, implies(pair_snd(q) in v, q in w)) for q in bc_points) for v in csubsets) for u in bsubsets) = al(k(x))
                        u1, hu = choose(e1)
                        v1, hv = choose(hu)
                        ou1: open_in(top2, u1) = auto
                        ov1: open_in(top3, v1) = auto
                        a1: pair_fst(k(x)) in u1 = auto
                        a2: pair_snd(k(x)) in v1 = auto
                        sq: all(implies(pair_fst(q) in u1, implies(pair_snd(q) in v1, q in w)) for q in bc_points) = auto
                        W1 = {x for x in points if x in topspace(top) and f(x) in u1}
                        W2 = {x for x in points if x in topspace(top) and g(x) in v1}
                        o1: open_in(top, W1) = L.continuous_map_open_preimage
                        o2: open_in(top, W2) = L.continuous_map_open_preimage
                        oW: open_in(top, W1 & W2) = L.open_in_inter
                        m1: (x in W1) == (x in topspace(top) and f(x) in u1) = L.member_collect
                        m2: (x in W2) == (x in topspace(top) and g(x) in v1) = L.member_collect
                        mi: (x in W1 & W2) == (x in W1 and x in W2) = L.member_inter_iff
                        k1: pair_fst(k(x)) == f(x) = auto
                        k2: pair_snd(k(x)) == g(x) = auto
                        b1: f(x) in u1 = by(k1, a1)
                        b2: g(x) in v1 = by(k2, a2)
                        x1: x in W1 = by(blast, m1, xt, b1)
                        x2: x in W2 = by(blast, m2, xt, b2)
                        xW: x in W1 & W2 = by(blast, mi, x1, x2)
                        for z in points:
                            if z in W1 & W2:
                                mi3: (z in W1 & W2) == (z in W1 and z in W2) = L.member_inter_iff
                                mz1: (z in W1) == (z in topspace(top) and f(z) in u1) = L.member_collect
                                mz2: (z in W2) == (z in topspace(top) and g(z) in v1) = L.member_collect
                                zin: z in W1 & W2 = auto
                                z1: z in W1 = by(blast, mi3, zin)
                                z2: z in W2 = by(blast, mi3, zin)
                                zt: z in topspace(top) = by(blast, mz1, z1)
                                fz: f(z) in u1 = by(blast, mz1, z1)
                                gz: g(z) in v1 = by(blast, mz2, z2)
                                kz1: pair_fst(k(z)) == f(z) = auto
                                kz2: pair_snd(k(z)) == g(z) = auto
                                c1: pair_fst(k(z)) in u1 = by(kz1, fz)
                                c2: pair_snd(k(z)) in v1 = by(kz2, gz)
                                kzw: k(z) in w = sq(k(z))
                                mz: (z in V) == (z in topspace(top) and k(z) in w) = L.member_collect
                                zV: z in V = auto
                        sub: W1 & W2 <= V = L.subset_def
                        pr: open_in(top, W1 & W2) and x in W1 & W2 and W1 & W2 <= V = auto
                        ex: any(open_in(top, t) and x in t and t <= V for t in subsets) = by(witness=W1 & W2)
                al3: all(implies(x in V, any(open_in(top, t) and x in t and t <= V for t in subsets)) for x in points) = auto
                oV: open_in(top, V) = by(L.open_in_subopen, al3)
        in1: all(implies(x in topspace(top), k(x) in topspace(P)) for x in points) = auto
        r3: continuous_map(top, P, k) = L.continuous_map_intro
    return auto


@theorem(theory="spaces")
def closed_in_closed_subtopology(top: "'a topology", c: Set[a], d: Set[a]):
    """The closed sets of a closed subspace are the closed sets inside it."""
    given(hc=closed_in(top, c), hd=closed_in(subtopology(top, c), d))
    show(closed_in(top, d))
    ex: any(closed_in(top, e) and d == e & c for e in subsets) = by(L.closed_in_subtopology, hd)
    e, he = choose(ex)
    ce: closed_in(top, e) = auto
    de: d == e & c = auto
    ci: closed_in(top, e & c) = L.closed_in_inter
    return by(de, ci)


@theorem(theory="spaces")
def continuous_map_pasting_closed(top: "'a topology", top2: "'b topology", f: "'a ⇒ 'b", c1: Set[a], c2: Set[a]):
    """Maps continuous on two closed sets covering the space, and agreeing on both, give a continuous map."""
    given(h1=closed_in(top, c1), h2=closed_in(top, c2), cov=topspace(top) <= c1 | c2, f1=continuous_map(subtopology(top, c1), top2, f), f2=continuous_map(subtopology(top, c2), top2, f))
    show(continuous_map(top, top2, f))
    S1 = subtopology(top, c1)
    S2 = subtopology(top, c2)
    t1: topspace(S1) == topspace(top) & c1 = L.topspace_subtopology
    t2: topspace(S2) == topspace(top) & c2 = L.topspace_subtopology
    p1: all(implies(x in topspace(S1), f(x) in topspace(top2)) for x in points) and all(implies(closed_in(top2, c), closed_in(S1, {x for x in points if x in topspace(S1) and f(x) in c})) for c in bsubsets) = by(L.continuous_map_closed_preimage, f1)
    p2: all(implies(x in topspace(S2), f(x) in topspace(top2)) for x in points) and all(implies(closed_in(top2, c), closed_in(S2, {x for x in points if x in topspace(S2) and f(x) in c})) for c in bsubsets) = by(L.continuous_map_closed_preimage, f2)
    a1: all(implies(x in topspace(S1), f(x) in topspace(top2)) for x in points) = auto
    a2: all(implies(x in topspace(S2), f(x) in topspace(top2)) for x in points) = auto
    b1: all(implies(closed_in(top2, c), closed_in(S1, {x for x in points if x in topspace(S1) and f(x) in c})) for c in bsubsets) = auto
    b2: all(implies(closed_in(top2, c), closed_in(S2, {x for x in points if x in topspace(S2) and f(x) in c})) for c in bsubsets) = auto
    for x in points:
        if x in topspace(top):
            xc: x in c1 | c2 = by(L.subsetE, cov)
            either: x in c1 or x in c2 = by(L.member_union_iff, xc)
            m1: (x in topspace(top) & c1) == (x in topspace(top) and x in c1) = L.member_inter_iff
            m2: (x in topspace(top) & c2) == (x in topspace(top) and x in c2) = L.member_inter_iff
            if x in c1:
                y1: x in topspace(top) & c1 = auto
                z1: x in topspace(S1) = by(t1, y1)
                q1: f(x) in topspace(top2) = a1(x)
            if x in c2:
                y2: x in topspace(top) & c2 = auto
                z2: x in topspace(S2) = by(t2, y2)
                q2: f(x) in topspace(top2) = a2(x)
            r: f(x) in topspace(top2) = auto
    for c in bsubsets:
        if closed_in(top2, c):
            cc: closed_in(top2, c) = auto
            A = {x for x in points if x in topspace(S1) and f(x) in c}
            B = {x for x in points if x in topspace(S2) and f(x) in c}
            cA: closed_in(S1, A) = b1(c)
            cB: closed_in(S2, B) = b2(c)
            cA2: closed_in(top, A) = L.closed_in_closed_subtopology
            cB2: closed_in(top, B) = L.closed_in_closed_subtopology
            cu: closed_in(top, A | B) = L.closed_in_union
            P = {x for x in points if x in topspace(top) and f(x) in c}
            for x in points:
                mp: (x in P) == (x in topspace(top) and f(x) in c) = L.member_collect
                mA: (x in A) == (x in topspace(S1) and f(x) in c) = L.member_collect
                mB: (x in B) == (x in topspace(S2) and f(x) in c) = L.member_collect
                mu: (x in A | B) == (x in A or x in B) = L.member_union_iff
                i1: (x in topspace(S1)) == (x in topspace(top) & c1) = by(t1)
                i2: (x in topspace(S2)) == (x in topspace(top) & c2) = by(t2)
                m1: (x in topspace(top) & c1) == (x in topspace(top) and x in c1) = L.member_inter_iff
                m2: (x in topspace(top) & c2) == (x in topspace(top) and x in c2) = L.member_inter_iff
                if x in P:
                    inP: x in P = auto
                    xP: x in topspace(top) and f(x) in c = by(blast, mp, inP)
                    xt: x in topspace(top) = auto
                    fc: f(x) in c = auto
                    xc: x in c1 | c2 = by(L.subsetE, cov, xt)
                    either: x in c1 or x in c2 = by(L.member_union_iff, xc)
                    if x in c1:
                        xin1: x in c1 = auto
                        y1: x in topspace(top) & c1 = by(blast, m1, xt, xin1)
                        z1: x in topspace(S1) = by(blast, i1, y1)
                        w1: x in A = by(blast, mA, z1, fc)
                        g1: x in A or x in B = auto
                    if x in c2:
                        xin2: x in c2 = auto
                        y2: x in topspace(top) & c2 = by(blast, m2, xt, xin2)
                        z2: x in topspace(S2) = by(blast, i2, y2)
                        w2: x in B = by(blast, mB, z2, fc)
                        g2: x in A or x in B = auto
                    g: x in A or x in B = auto
                    fwd: x in A | B = by(blast, mu, g)
                if x in A | B:
                    inU: x in A | B = auto
                    either2: x in A or x in B = by(blast, mu, inU)
                    if x in A:
                        inA: x in A = auto
                        z3: x in topspace(S1) and f(x) in c = by(blast, mA, inA)
                        y3: x in topspace(top) & c1 = by(blast, i1, z3)
                        t3: x in topspace(top) = by(blast, m1, y3)
                        h3: x in P = by(blast, mp, t3, z3)
                    if x in B:
                        inB: x in B = auto
                        z4: x in topspace(S2) and f(x) in c = by(blast, mB, inB)
                        y4: x in topspace(top) & c2 = by(blast, i2, z4)
                        t4: x in topspace(top) = by(blast, m2, y4)
                        h4: x in P = by(blast, mp, t4, z4)
                    back: x in P = auto
                iff: (x in P) == (x in A | B) = by(blast, fwd, back)
            eq: P == A | B = L.member_ext
            cP: closed_in(top, P) = by(eq, cu)
    in1: all(implies(x in topspace(top), f(x) in topspace(top2)) for x in points) = auto
    cl: all(implies(closed_in(top2, c), closed_in(top, {x for x in points if x in topspace(top) and f(x) in c})) for c in bsubsets) = auto
    both: all(implies(x in topspace(top), f(x) in topspace(top2)) for x in points) and all(implies(closed_in(top2, c), closed_in(top, {x for x in points if x in topspace(top) and f(x) in c})) for c in bsubsets) = auto
    return by(L.continuous_map_closed_preimage, both)


@register_domain("bc_points")
def _bc_points(_compiler, _node):
    """``p in bc_points``: the pairs of ``'b`` and ``'c``."""
    return Domain(TConst("prod", TVar("b"), TVar("c")))


@register_domain("bc_sets")
def _bc_sets(_compiler, _node):
    """``w in bc_sets``: the sets of pairs of ``'b`` and ``'c``."""
    return Domain(setT(TConst("prod", TVar("b"), TVar("c"))))


# Continuity of real functions.

@theorem(theory="spaces")
def continuous_map_euclideanreal(top: "'a topology", f: "'a ⇒ real"):
    """Continuity of a real function in terms of epsilon and neighbourhoods."""
    show(continuous_map(top, euclideanreal, f) == all(implies(x in topspace(top), all(implies(0 < e, any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets)) for e in real)) for x in points))
    te: topspace(euclideanreal) == Set[real].univ = L.topspace_euclideanreal
    cp: continuous_map(top, euclideanreal, f) == all(implies(x in topspace(top), f(x) in topspace(euclideanreal) and all(implies(open_in(euclideanreal, u), implies(f(x) in u, any(open_in(top, v) and x in v and all(implies(z in v, f(z) in u) for z in points) for v in subsets))) for u in rsubsets)) for x in points) = L.continuous_map_pointwise
    if continuous_map(top, euclideanreal, f):
        h: continuous_map(top, euclideanreal, f) = auto
        al: all(implies(x in topspace(top), f(x) in topspace(euclideanreal) and all(implies(open_in(euclideanreal, u), implies(f(x) in u, any(open_in(top, v) and x in v and all(implies(z in v, f(z) in u) for z in points) for v in subsets))) for u in rsubsets)) for x in points) = by(cp, h)
        for x in points:
            if x in topspace(top):
                q: f(x) in topspace(euclideanreal) and all(implies(open_in(euclideanreal, u), implies(f(x) in u, any(open_in(top, v) and x in v and all(implies(z in v, f(z) in u) for z in points) for v in subsets))) for u in rsubsets) = al(x)
                qa: all(implies(open_in(euclideanreal, u), implies(f(x) in u, any(open_in(top, v) and x in v and all(implies(z in v, f(z) in u) for z in points) for v in subsets))) for u in rsubsets) = auto
                for e in real:
                    if 0 < e:
                        B = real_open_interval(f(x) - e, f(x) + e)
                        ob: real_open(B) = L.real_open_real_interval
                        oE: open_in(euclideanreal, B) = by(L.open_in_euclideanreal, ob)
                        bd: B == {p for p in real if f(x) - e < p and p < f(x) + e} = L.real_open_interval_def
                        mb: (f(x) in {p for p in real if f(x) - e < p and p < f(x) + e}) == (f(x) - e < f(x) and f(x) < f(x) + e) = L.member_collect
                        l1: f(x) - e < f(x) = linarith
                        l2: f(x) < f(x) + e = linarith
                        cj: f(x) - e < f(x) and f(x) < f(x) + e = auto
                        s1: f(x) in {p for p in real if f(x) - e < p and p < f(x) + e} = by(mb, cj)
                        fin: f(x) in B = by(bd, s1)
                        ex: any(open_in(top, v) and x in v and all(implies(z in v, f(z) in B) for z in points) for v in subsets) = qa(B)
                        v, hv = choose(ex)
                        ov: open_in(top, v) = auto
                        xv: x in v = auto
                        av: all(implies(z in v, f(z) in B) for z in points) = auto
                        for z in points:
                            if z in v:
                                zb: f(z) in B = av(z)
                                mz: (f(z) in {p for p in real if f(x) - e < p and p < f(x) + e}) == (f(x) - e < f(z) and f(z) < f(x) + e) = L.member_collect
                                s2: f(z) in {p for p in real if f(x) - e < p and p < f(x) + e} = by(bd, zb)
                                zb2: f(x) - e < f(z) and f(z) < f(x) + e = by(mz, s2)
                                z1: f(x) - e < f(z) = auto
                                z2: f(z) < f(x) + e = auto
                                d1: f(z) - f(x) < e = linarith
                                d2: -e < f(z) - f(x) = linarith
                                both_: -e < f(z) - f(x) and f(z) - f(x) < e = auto
                                r: abs(f(z) - f(x)) < e = by(L.real_abs_lt, both_)
                        pr: open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) = auto
                        r2: any(open_in(top, w) and x in w and all(implies(z in w, abs(f(z) - f(x)) < e) for z in points) for w in subsets) = by(witness=v)
        r3: all(implies(x in topspace(top), all(implies(0 < e, any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets)) for e in real)) for x in points) = auto
    if all(implies(x in topspace(top), all(implies(0 < e, any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets)) for e in real)) for x in points):
        h2: all(implies(x in topspace(top), all(implies(0 < e, any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets)) for e in real)) for x in points) = auto
        for x in points:
            if x in topspace(top):
                u1: f(x) in Set[real].univ = L.member_univ
                fe: f(x) in topspace(euclideanreal) = by(te, u1)
                for u in rsubsets:
                    if open_in(euclideanreal, u):
                        if f(x) in u:
                            ro: real_open(u) = by(L.open_in_euclideanreal, auto)
                            ro2: all(implies(y in u, any(0 < e and all(implies(abs(w - y) < e, w in u) for w in real) for e in real)) for y in real) = by(L.real_open_def, ro)
                            fu: f(x) in u = auto
                            ex: any(0 < e and all(implies(abs(w - f(x)) < e, w in u) for w in real) for e in real) = ro2(f(x))
                            e, he = choose(ex)
                            ep: 0 < e = auto
                            bl: all(implies(abs(w - f(x)) < e, w in u) for w in real) = auto
                            qx: all(implies(0 < d, any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < d) for z in points) for v in subsets)) for d in real) = h2(x)
                            ex2: any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets) = qx(e)
                            v, hv = choose(ex2)
                            ov: open_in(top, v) = auto
                            xv: x in v = auto
                            av: all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) = auto
                            for z in points:
                                if z in v:
                                    c1: abs(f(z) - f(x)) < e = av(z)
                                    r: f(z) in u = bl(f(z))
                            pr: open_in(top, v) and x in v and all(implies(z in v, f(z) in u) for z in points) = auto
                            r4: any(open_in(top, w) and x in w and all(implies(z in w, f(z) in u) for z in points) for w in subsets) = by(witness=v)
                al: f(x) in topspace(euclideanreal) and all(implies(open_in(euclideanreal, u), implies(f(x) in u, any(open_in(top, v) and x in v and all(implies(z in v, f(z) in u) for z in points) for v in subsets))) for u in rsubsets) = auto
        al2: all(implies(x in topspace(top), f(x) in topspace(euclideanreal) and all(implies(open_in(euclideanreal, u), implies(f(x) in u, any(open_in(top, v) and x in v and all(implies(z in v, f(z) in u) for z in points) for v in subsets))) for u in rsubsets)) for x in points) = auto
        r5: continuous_map(top, euclideanreal, f) = by(cp, al2)
    return auto


@register_domain("rsubsets")
def _rsubsets(_compiler, _node):
    """``u in rsubsets``: the sets of reals."""
    return Domain(setT(RealType))


@theorem(theory="spaces")
def continuous_map_real_at(top: "'a topology", f: "'a ⇒ real"):
    """A real function is continuous iff it is continuous at every point, in the sense of nets."""
    show(continuous_map(top, euclideanreal, f) == all(implies(x in topspace(top), real_continuous(f, atpointof(top, x))) for x in points))
    ce: continuous_map(top, euclideanreal, f) == all(implies(x in topspace(top), all(implies(0 < e, any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets)) for e in real)) for x in points) = L.continuous_map_euclideanreal
    for x in points:
        if x in topspace(top):
            xt: x in topspace(top) = auto
            nl: netlimit(atpointof(top, x)) == x = L.netlimit_atpointof
            rc: real_continuous(f, atpointof(top, x)) == tendsto_real(f, f(netlimit(atpointof(top, x))), atpointof(top, x)) = L.real_continuous_def
            td: tendsto_real(f, f(x), atpointof(top, x)) == all(implies(0 < e, eventually(lambda z: abs(f(z) - f(x)) < e, atpointof(top, x))) for e in real) = L.tendsto_real_def
            rc2: real_continuous(f, atpointof(top, x)) == all(implies(0 < e, eventually(lambda z: abs(f(z) - f(x)) < e, atpointof(top, x))) for e in real) = by(rc, nl, td)
            for e in real:
                if 0 < e:
                    ep: 0 < e = auto
                    A = any(open_in(top, u) and x in u and all(implies(z in u, implies(~(z == x), abs(f(z) - f(x)) < e)) for z in points) for u in subsets)
                    B = any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets)
                    ev: eventually(lambda z: abs(f(z) - f(x)) < e, atpointof(top, x)) == implies(x in topspace(top), A) = L.eventually_atpointof
                    if A:
                        h: A = auto
                        u, hu = choose(h)
                        ou: open_in(top, u) = auto
                        xu: x in u = auto
                        au: all(implies(z in u, implies(~(z == x), abs(f(z) - f(x)) < e)) for z in points) = auto
                        for z in points:
                            if z in u:
                                if z == x:
                                    e1: f(z) == f(x) = auto
                                    zx: f(z) - f(x) == 0 = by(linarith, e1)
                                    az: (abs(f(z) - f(x)) == 0) == (f(z) - f(x) == 0) = L.real_abs_zero
                                    a0: abs(f(z) - f(x)) == 0 = by(az, zx)
                                    r1: abs(f(z) - f(x)) < e = linarith
                                if ~(z == x):
                                    r2: abs(f(z) - f(x)) < e = au(z)
                                r: abs(f(z) - f(x)) < e = auto
                        pr: open_in(top, u) and x in u and all(implies(z in u, abs(f(z) - f(x)) < e) for z in points) = auto
                        rb: B = by(witness=u)
                    if B:
                        h2: B = auto
                        v, hv = choose(h2)
                        ov: open_in(top, v) = auto
                        xv: x in v = auto
                        av: all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) = auto
                        for z in points:
                            if z in v:
                                if ~(z == x):
                                    r3: abs(f(z) - f(x)) < e = av(z)
                        pr2: open_in(top, v) and x in v and all(implies(z in v, implies(~(z == x), abs(f(z) - f(x)) < e)) for z in points) = auto
                        ra: A = by(witness=v)
                    final: eventually(lambda z: abs(f(z) - f(x)) < e, atpointof(top, x)) == B = by(blast, ev, xt, ra, rb)
            fin: all(implies(0 < e, eventually(lambda z: abs(f(z) - f(x)) < e, atpointof(top, x)) == any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets)) for e in real) = auto
            if real_continuous(f, atpointof(top, x)):
                hrc: real_continuous(f, atpointof(top, x)) = auto
                ev1: all(implies(0 < e, eventually(lambda z: abs(f(z) - f(x)) < e, atpointof(top, x))) for e in real) = by(rc2, hrc)
                for e in real:
                    if 0 < e:
                        i1: eventually(lambda z: abs(f(z) - f(x)) < e, atpointof(top, x)) == any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets) = fin(e)
                        i2: eventually(lambda z: abs(f(z) - f(x)) < e, atpointof(top, x)) = ev1(e)
                        i3: any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets) = by(i1, i2)
                rB: all(implies(0 < e, any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets)) for e in real) = auto
            if all(implies(0 < e, any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets)) for e in real):
                al: all(implies(0 < e, any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets)) for e in real) = auto
                for e in real:
                    if 0 < e:
                        j1: eventually(lambda z: abs(f(z) - f(x)) < e, atpointof(top, x)) == any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets) = fin(e)
                        j2: any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets) = al(e)
                        j3: eventually(lambda z: abs(f(z) - f(x)) < e, atpointof(top, x)) = by(j1, j2)
                ev2: all(implies(0 < e, eventually(lambda z: abs(f(z) - f(x)) < e, atpointof(top, x))) for e in real) = auto
                rC: real_continuous(f, atpointof(top, x)) = by(rc2, ev2)
            eq: real_continuous(f, atpointof(top, x)) == all(implies(0 < e, any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets)) for e in real) = auto
    eqs: all(implies(x in topspace(top), real_continuous(f, atpointof(top, x)) == all(implies(0 < e, any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets)) for e in real)) for x in points) = auto
    if continuous_map(top, euclideanreal, f):
        c1: continuous_map(top, euclideanreal, f) = auto
        c2: all(implies(x in topspace(top), all(implies(0 < e, any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets)) for e in real)) for x in points) = by(ce, c1)
        for x in points:
            if x in topspace(top):
                k1: real_continuous(f, atpointof(top, x)) == all(implies(0 < e, any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets)) for e in real) = eqs(x)
                k2: all(implies(0 < e, any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets)) for e in real) = c2(x)
                k3: real_continuous(f, atpointof(top, x)) = by(k1, k2)
        cr: all(implies(x in topspace(top), real_continuous(f, atpointof(top, x))) for x in points) = auto
    if all(implies(x in topspace(top), real_continuous(f, atpointof(top, x))) for x in points):
        d1: all(implies(x in topspace(top), real_continuous(f, atpointof(top, x))) for x in points) = auto
        for x in points:
            if x in topspace(top):
                m1: real_continuous(f, atpointof(top, x)) == all(implies(0 < e, any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets)) for e in real) = eqs(x)
                m2: real_continuous(f, atpointof(top, x)) = d1(x)
                m3: all(implies(0 < e, any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets)) for e in real) = by(m1, m2)
        d2: all(implies(x in topspace(top), all(implies(0 < e, any(open_in(top, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in points) for v in subsets)) for e in real)) for x in points) = auto
        rc3: continuous_map(top, euclideanreal, f) = by(ce, d2)
    return auto


@theorem(theory="spaces")
def continuous_map_real_const(top: "'a topology", c: real):
    """A constant real function is continuous."""
    show(continuous_map(top, euclideanreal, lambda x: c))
    te: topspace(euclideanreal) == Set[real].univ = L.topspace_euclideanreal
    u1: c in Set[real].univ = L.member_univ
    ct: c in topspace(euclideanreal) = by(te, u1)
    return L.continuous_map_const


@theorem(theory="spaces")
def continuous_map_real_add(top: "'a topology", f: "'a ⇒ real", g: "'a ⇒ real"):
    """A sum of continuous real functions is continuous."""
    given(hf=continuous_map(top, euclideanreal, f), hg=continuous_map(top, euclideanreal, g))
    show(continuous_map(top, euclideanreal, lambda x: f(x) + g(x)))
    h = Fn[a, real](lambda x: f(x) + g(x))
    cf: all(implies(x in topspace(top), real_continuous(f, atpointof(top, x))) for x in points) = by(L.continuous_map_real_at, hf)
    cg: all(implies(x in topspace(top), real_continuous(g, atpointof(top, x))) for x in points) = by(L.continuous_map_real_at, hg)
    for x in points:
        if x in topspace(top):
            rf: real_continuous(f, atpointof(top, x)) = cf(x)
            rg: real_continuous(g, atpointof(top, x)) = cg(x)
            rh: real_continuous(h, atpointof(top, x)) = L.real_continuous_add
    al: all(implies(x in topspace(top), real_continuous(h, atpointof(top, x))) for x in points) = auto
    r: continuous_map(top, euclideanreal, h) = by(L.continuous_map_real_at, al)
    return auto


@theorem(theory="spaces")
def continuous_map_real_mul(top: "'a topology", f: "'a ⇒ real", g: "'a ⇒ real"):
    """A product of continuous real functions is continuous."""
    given(hf=continuous_map(top, euclideanreal, f), hg=continuous_map(top, euclideanreal, g))
    show(continuous_map(top, euclideanreal, lambda x: f(x) * g(x)))
    h = Fn[a, real](lambda x: f(x) * g(x))
    cf: all(implies(x in topspace(top), real_continuous(f, atpointof(top, x))) for x in points) = by(L.continuous_map_real_at, hf)
    cg: all(implies(x in topspace(top), real_continuous(g, atpointof(top, x))) for x in points) = by(L.continuous_map_real_at, hg)
    for x in points:
        if x in topspace(top):
            rf: real_continuous(f, atpointof(top, x)) = cf(x)
            rg: real_continuous(g, atpointof(top, x)) = cg(x)
            rh: real_continuous(h, atpointof(top, x)) = L.real_continuous_mul
    al: all(implies(x in topspace(top), real_continuous(h, atpointof(top, x))) for x in points) = auto
    r: continuous_map(top, euclideanreal, h) = by(L.continuous_map_real_at, al)
    return auto


@theorem(theory="spaces")
def continuous_map_real_max(top: "'a topology", f: "'a ⇒ real", g: "'a ⇒ real"):
    """The maximum of two continuous real functions is continuous."""
    given(hf=continuous_map(top, euclideanreal, f), hg=continuous_map(top, euclideanreal, g))
    show(continuous_map(top, euclideanreal, lambda x: max(f(x), g(x))))
    h = Fn[a, real](lambda x: max(f(x), g(x)))
    cf: all(implies(x in topspace(top), real_continuous(f, atpointof(top, x))) for x in points) = by(L.continuous_map_real_at, hf)
    cg: all(implies(x in topspace(top), real_continuous(g, atpointof(top, x))) for x in points) = by(L.continuous_map_real_at, hg)
    for x in points:
        if x in topspace(top):
            rf: real_continuous(f, atpointof(top, x)) = cf(x)
            rg: real_continuous(g, atpointof(top, x)) = cg(x)
            rh: real_continuous(h, atpointof(top, x)) = L.real_continuous_max
    al: all(implies(x in topspace(top), real_continuous(h, atpointof(top, x))) for x in points) = auto
    r: continuous_map(top, euclideanreal, h) = by(L.continuous_map_real_at, al)
    return auto


@theorem(theory="spaces")
def continuous_map_real_line(f: "real ⇒ real"):
    """On the real line, continuity is the usual continuity of real analysis."""
    show(continuous_map(euclideanreal, euclideanreal, f) == real_continuous_on(f, Set[real].univ))
    te: topspace(euclideanreal) == Set[real].univ = L.topspace_euclideanreal
    ce: continuous_map(euclideanreal, euclideanreal, f) == all(implies(x in topspace(euclideanreal), all(implies(0 < e, any(open_in(euclideanreal, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in real) for v in rsubsets)) for e in real)) for x in real) = L.continuous_map_euclideanreal
    co: real_continuous_on(f, Set[real].univ) == all(implies(x in Set[real].univ, all(implies(0 < e, any(0 < d and all(implies(x1 in Set[real].univ and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real)) for e in real)) for x in real) = L.real_continuous_on_def
    if continuous_map(euclideanreal, euclideanreal, f):
        h: continuous_map(euclideanreal, euclideanreal, f) = auto
        h1: all(implies(x in topspace(euclideanreal), all(implies(0 < e, any(open_in(euclideanreal, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in real) for v in rsubsets)) for e in real)) for x in real) = by(ce, h)
        for x in real:
            if x in Set[real].univ:
                xt: x in topspace(euclideanreal) = by(te, L.member_univ)
                q: all(implies(0 < e, any(open_in(euclideanreal, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in real) for v in rsubsets)) for e in real) = h1(x)
                for e in real:
                    if 0 < e:
                        ex: any(open_in(euclideanreal, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in real) for v in rsubsets) = q(e)
                        v, hv = choose(ex)
                        ov: open_in(euclideanreal, v) = auto
                        ro: real_open(v) = by(L.open_in_euclideanreal, ov)
                        ro2: all(implies(y in v, any(0 < d and all(implies(abs(w - y) < d, w in v) for w in real) for d in real)) for y in real) = by(L.real_open_def, ro)
                        xv: x in v = auto
                        av: all(implies(z in v, abs(f(z) - f(x)) < e) for z in real) = auto
                        ex2: any(0 < d and all(implies(abs(w - x) < d, w in v) for w in real) for d in real) = ro2(x)
                        d, hd = choose(ex2)
                        dp: 0 < d = auto
                        bl: all(implies(abs(w - x) < d, w in v) for w in real) = auto
                        for x1 in real:
                            if x1 in Set[real].univ and abs(x1 - x) < d:
                                a1: abs(x1 - x) < d = auto
                                m: x1 in v = bl(x1)
                                r: abs(f(x1) - f(x)) < e = av(x1)
                        pr: 0 < d and all(implies(x1 in Set[real].univ and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) = auto
                        r2: any(0 < d and all(implies(x1 in Set[real].univ and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real) = by(witness=d)
        r3: all(implies(x in Set[real].univ, all(implies(0 < e, any(0 < d and all(implies(x1 in Set[real].univ and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real)) for e in real)) for x in real) = auto
        r4: real_continuous_on(f, Set[real].univ) = by(co, r3)
    if real_continuous_on(f, Set[real].univ):
        g: real_continuous_on(f, Set[real].univ) = auto
        g1: all(implies(x in Set[real].univ, all(implies(0 < e, any(0 < d and all(implies(x1 in Set[real].univ and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real)) for e in real)) for x in real) = by(co, g)
        for x in real:
            if x in topspace(euclideanreal):
                xu: x in Set[real].univ = L.member_univ
                q2: all(implies(0 < e, any(0 < d and all(implies(x1 in Set[real].univ and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real)) for e in real) = g1(x)
                for e in real:
                    if 0 < e:
                        ex3: any(0 < d and all(implies(x1 in Set[real].univ and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real) = q2(e)
                        d, hd = choose(ex3)
                        dp: 0 < d = auto
                        aa: all(implies(x1 in Set[real].univ and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) = auto
                        B = real_open_interval(x - d, x + d)
                        ob: real_open(B) = L.real_open_real_interval
                        oB: open_in(euclideanreal, B) = by(L.open_in_euclideanreal, ob)
                        bd: B == {p for p in real if x - d < p and p < x + d} = L.real_open_interval_def
                        mx: (x in {p for p in real if x - d < p and p < x + d}) == (x - d < x and x < x + d) = L.member_collect
                        l1: x - d < x = linarith
                        l2: x < x + d = linarith
                        cj: x - d < x and x < x + d = auto
                        s1: x in {p for p in real if x - d < p and p < x + d} = by(mx, cj)
                        xB: x in B = by(bd, s1)
                        for z in real:
                            if z in B:
                                mz: (z in {p for p in real if x - d < p and p < x + d}) == (x - d < z and z < x + d) = L.member_collect
                                zin: z in B = auto
                                s2: z in {p for p in real if x - d < p and p < x + d} = by(bd, zin)
                                z0: x - d < z and z < x + d = by(mz, s2)
                                z1: x - d < z = auto
                                z2: z < x + d = auto
                                d1: z - x < d = linarith
                                d2: -d < z - x = linarith
                                both_: -d < z - x and z - x < d = auto
                                ab: abs(z - x) < d = by(L.real_abs_lt, both_)
                                zu: z in Set[real].univ = L.member_univ
                                pz: z in Set[real].univ and abs(z - x) < d = auto
                                r: abs(f(z) - f(x)) < e = aa(z)
                        pr3: open_in(euclideanreal, B) and x in B and all(implies(z in B, abs(f(z) - f(x)) < e) for z in real) = auto
                        r5: any(open_in(euclideanreal, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in real) for v in rsubsets) = by(witness=B)
        g2: all(implies(x in topspace(euclideanreal), all(implies(0 < e, any(open_in(euclideanreal, v) and x in v and all(implies(z in v, abs(f(z) - f(x)) < e) for z in real) for v in rsubsets)) for e in real)) for x in real) = auto
        g3: continuous_map(euclideanreal, euclideanreal, f) = by(ce, g2)
    return auto


# Hausdorff spaces.

@theorem(theory="spaces")
def hausdorff_space_separate(top: "'a topology", x: a, y: a):
    """Distinct points of a Hausdorff space have disjoint open neighbourhoods."""
    given(h=hausdorff_space(top), hx=x in topspace(top), hy=y in topspace(top), ne=~(x == y))
    show(any(any(open_in(top, u) and open_in(top, v) and x in u and y in v and u & v == Set[a]() for v in subsets) for u in subsets))
    d: all(all(implies(p in topspace(top), implies(q in topspace(top), implies(~(p == q), any(any(open_in(top, u) and open_in(top, v) and p in u and q in v and u & v == Set[a]() for v in subsets) for u in subsets)))) for q in points) for p in points) = by(L.hausdorff_space_def, h)
    return by(d, hx, hy, ne)


@theorem(theory="spaces")
def limitin_hausdorff_unique(top: "'a topology", f: "'b ⇒ 'a", k: a, l: a, net: "'b net"):
    """Limits in a Hausdorff space are unique."""
    given(h=hausdorff_space(top), nt=~(trivial_limit(net)), hk=limitin(top, f, k, net), hl=limitin(top, f, l, net))
    show(k == l)
    dk: k in topspace(top) and all(implies(open_in(top, u) and k in u, eventually(lambda x: f(x) in u, net)) for u in subsets) = by(L.limitin_def, hk)
    dl: l in topspace(top) and all(implies(open_in(top, u) and l in u, eventually(lambda x: f(x) in u, net)) for u in subsets) = by(L.limitin_def, hl)
    kt: k in topspace(top) = auto
    lt: l in topspace(top) = auto
    ak: all(implies(open_in(top, u) and k in u, eventually(lambda x: f(x) in u, net)) for u in subsets) = auto
    al: all(implies(open_in(top, u) and l in u, eventually(lambda x: f(x) in u, net)) for u in subsets) = auto
    if ~(k == l):
        sep: any(any(open_in(top, u) and open_in(top, v) and k in u and l in v and u & v == Set[a]() for v in subsets) for u in subsets) = L.hausdorff_space_separate
        u, hu = choose(sep)
        v, hv = choose(hu)
        ou: open_in(top, u) and k in u = auto
        ov: open_in(top, v) and l in v = auto
        dj: u & v == Set[a]() = auto
        eu: eventually(lambda x: f(x) in u, net) = ak(u)
        ev: eventually(lambda x: f(x) in v, net) = al(v)
        pair: eventually(lambda x: f(x) in u, net) and eventually(lambda x: f(x) in v, net) = auto
        both: eventually(lambda x: (f(x) in u) & (f(x) in v), net) = by(L.eventually_and, pair)
        hap: trivial_limit(net) or any((f(x) in u) & (f(x) in v) for x in bpoints) = L.eventually_happens
        ex: any((f(x) in u) & (f(x) in v) for x in bpoints) = by(blast, hap, nt)
        x, hx = choose(ex)
        xu: f(x) in u = auto
        xv: f(x) in v = auto
        mi: (f(x) in u & v) == (f(x) in u and f(x) in v) = L.member_inter_iff
        xuv: f(x) in u & v = auto
        em: f(x) in Set[a]() = by(dj, xuv)
        no: ~(f(x) in Set[a]()) = L.member_empty
        fls: False = auto
    return auto


@theorem(theory="spaces")
def hausdorff_space_mtopology(m: "'a metric"):
    """A metric space is Hausdorff."""
    show(hausdorff_space(mtopology(m)))
    T = mtopology(m)
    ts: topspace(T) == mspace(m) = L.topspace_mtopology
    for x in points:
        for y in points:
            if x in topspace(T):
                if y in topspace(T):
                    if ~(x == y):
                        ix: x in topspace(T) = auto
                        iy: y in topspace(T) = auto
                        ne: ~(x == y) = auto
                        xm: x in mspace(m) = by(ts, ix)
                        ym: y in mspace(m) = by(ts, iy)
                        nn: 0 <= mdist(m, Pair(x, y)) = L.mdist_pos_le
                        eq0: (mdist(m, Pair(x, y)) == 0) == (x == y) = L.mdist_eq_0
                        nz: ~(mdist(m, Pair(x, y)) == 0) = by(blast, eq0, ne)
                        r = mdist(m, Pair(x, y)) / 2
                        rp: 0 < r = linarith
                        U = mball(m, Pair(x, r))
                        V = mball(m, Pair(y, r))
                        oU: open_in(T, U) = L.open_in_mball
                        oV: open_in(T, V) = L.open_in_mball
                        iu: (x in U) == (x in mspace(m) and x in mspace(m) and mdist(m, Pair(x, x)) < r) = L.in_mball
                        iv: (y in V) == (y in mspace(m) and y in mspace(m) and mdist(m, Pair(y, y)) < r) = L.in_mball
                        zx: (mdist(m, Pair(x, x)) == 0) == (x == x) = L.mdist_eq_0
                        zy: (mdist(m, Pair(y, y)) == 0) == (y == y) = L.mdist_eq_0
                        dxx: mdist(m, Pair(x, x)) == 0 = by(zx, auto)
                        dyy: mdist(m, Pair(y, y)) == 0 = by(zy, auto)
                        lx: mdist(m, Pair(x, x)) < r = linarith
                        ly: mdist(m, Pair(y, y)) < r = linarith
                        xU: x in U = by(blast, iu, xm, lx)
                        yV: y in V = by(blast, iv, ym, ly)
                        for z in points:
                            if z in U & V:
                                mi: (z in U & V) == (z in U and z in V) = L.member_inter_iff
                                i1: (z in U) == (x in mspace(m) and z in mspace(m) and mdist(m, Pair(x, z)) < r) = L.in_mball
                                i2: (z in V) == (y in mspace(m) and z in mspace(m) and mdist(m, Pair(y, z)) < r) = L.in_mball
                                zin: z in U & V = auto
                                zz: z in U and z in V = by(blast, mi, zin)
                                q1: z in mspace(m) and mdist(m, Pair(x, z)) < r = by(blast, i1, zz)
                                q2: z in mspace(m) and mdist(m, Pair(y, z)) < r = by(blast, i2, zz)
                                zm: z in mspace(m) = auto
                                d1: mdist(m, Pair(x, z)) < r = auto
                                d2: mdist(m, Pair(y, z)) < r = auto
                                sym: mdist(m, Pair(z, y)) == mdist(m, Pair(y, z)) = L.mdist_sym
                                tri: mdist(m, Pair(x, y)) <= mdist(m, Pair(x, z)) + mdist(m, Pair(z, y)) = L.mdist_triangle
                                fls: False = linarith
                            nz2: ~(z in U & V) = auto
                        emp: all(~(z in U & V) for z in points) = auto
                        for z in points:
                            n0: ~(z in Set[a]()) = L.member_empty
                            iff: (z in U & V) == (z in Set[a]()) = by(blast, emp, n0)
                        dj: U & V == Set[a]() = L.member_ext
                        pr: open_in(T, U) and open_in(T, V) and x in U and y in V and U & V == Set[a]() = auto
                        ev: any(open_in(T, U) and open_in(T, v) and x in U and y in v and U & v == Set[a]() for v in subsets) = by(witness=V)
                        eu: any(any(open_in(T, u) and open_in(T, v) and x in u and y in v and u & v == Set[a]() for v in subsets) for u in subsets) = by(witness=U)
    al: all(all(implies(x in topspace(T), implies(y in topspace(T), implies(~(x == y), any(any(open_in(T, u) and open_in(T, v) and x in u and y in v and u & v == Set[a]() for v in subsets) for u in subsets)))) for y in points) for x in points) = auto
    return by(L.hausdorff_space_def, al)


@theorem(theory="spaces")
def hausdorff_space_subtopology(top: "'a topology", s: Set[a]):
    """A subspace of a Hausdorff space is Hausdorff."""
    given(h=hausdorff_space(top))
    show(hausdorff_space(subtopology(top, s)))
    S = subtopology(top, s)
    ts: topspace(S) == topspace(top) & s = L.topspace_subtopology
    for x in points:
        for y in points:
            if x in topspace(S):
                if y in topspace(S):
                    if ~(x == y):
                        ix: x in topspace(S) = auto
                        iy: y in topspace(S) = auto
                        mx: (x in topspace(top) & s) == (x in topspace(top) and x in s) = L.member_inter_iff
                        my: (y in topspace(top) & s) == (y in topspace(top) and y in s) = L.member_inter_iff
                        xi: x in topspace(top) & s = by(ts, ix)
                        yi: y in topspace(top) & s = by(ts, iy)
                        xt: x in topspace(top) and x in s = by(blast, mx, xi)
                        yt: y in topspace(top) and y in s = by(blast, my, yi)
                        x1: x in topspace(top) = auto
                        y1: y in topspace(top) = auto
                        sep: any(any(open_in(top, u) and open_in(top, v) and x in u and y in v and u & v == Set[a]() for v in subsets) for u in subsets) = L.hausdorff_space_separate
                        u, hu = choose(sep)
                        v, hv = choose(hu)
                        ou: open_in(top, u) = auto
                        ov: open_in(top, v) = auto
                        xu: x in u = auto
                        yv: y in v = auto
                        dj: u & v == Set[a]() = auto
                        o1: open_in(S, u & s) = L.open_in_subtopology_inter
                        o2: open_in(S, v & s) = L.open_in_subtopology_inter
                        x2: x in u & s = by(blast, xu, xt)
                        y2: y in v & s = by(blast, yv, yt)
                        d2: (u & s) & (v & s) == Set[a]() = by(blast, dj)
                        pr: open_in(S, u & s) and open_in(S, v & s) and x in u & s and y in v & s and (u & s) & (v & s) == Set[a]() = auto
                        ev: any(open_in(S, u & s) and open_in(S, w) and x in u & s and y in w and (u & s) & w == Set[a]() for w in subsets) = by(witness=v & s)
                        eu: any(any(open_in(S, c) and open_in(S, w) and x in c and y in w and c & w == Set[a]() for w in subsets) for c in subsets) = by(witness=u & s)
    al: all(all(implies(x in topspace(S), implies(y in topspace(S), implies(~(x == y), any(any(open_in(S, u) and open_in(S, v) and x in u and y in v and u & v == Set[a]() for v in subsets) for u in subsets)))) for y in points) for x in points) = auto
    return by(L.hausdorff_space_def, al)


@theorem(theory="spaces")
def hausdorff_space_prod(top: "'a topology", top2: "'b topology"):
    """A product of two Hausdorff spaces is Hausdorff."""
    given(h1=hausdorff_space(top), h2=hausdorff_space(top2))
    show(hausdorff_space(prod_topology(top, top2)))
    P = prod_topology(top, top2)
    tp: topspace(P) == {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)} = L.topspace_prod_topology
    for x in pair_points:
        for y in pair_points:
            if x in topspace(P):
                if y in topspace(P):
                    if ~(x == y):
                        ix: x in topspace(P) = auto
                        iy: y in topspace(P) = auto
                        mx: (x in {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)}) == (pair_fst(x) in topspace(top) and pair_snd(x) in topspace(top2)) = L.member_collect
                        my: (y in {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)}) == (pair_fst(y) in topspace(top) and pair_snd(y) in topspace(top2)) = L.member_collect
                        xr: x in {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)} = by(tp, ix)
                        yr: y in {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)} = by(tp, iy)
                        xt: pair_fst(x) in topspace(top) and pair_snd(x) in topspace(top2) = by(blast, mx, xr)
                        yt: pair_fst(y) in topspace(top) and pair_snd(y) in topspace(top2) = by(blast, my, yr)
                        xf: pair_fst(x) in topspace(top) = auto
                        yf: pair_fst(y) in topspace(top) = auto
                        xs: pair_snd(x) in topspace(top2) = auto
                        ys: pair_snd(y) in topspace(top2) = auto
                        ex: x == Pair(pair_fst(x), pair_snd(x)) = by(L.pair_eta)
                        ey: y == Pair(pair_fst(y), pair_snd(y)) = by(L.pair_eta)
                        ne: ~(x == y) = auto
                        if (pair_fst(x) == pair_fst(y)) and (pair_snd(x) == pair_snd(y)):
                            e1: pair_fst(x) == pair_fst(y) = auto
                            e2: pair_snd(x) == pair_snd(y) = auto
                            xy: x == y = chain((x == Pair(pair_fst(x), pair_snd(x)), ex), (... == Pair(pair_fst(y), pair_snd(y)), (e1, e2)), (... == y, L.pair_eta))
                            fl: False = auto
                        either: ~(pair_fst(x) == pair_fst(y)) or ~(pair_snd(x) == pair_snd(y)) = auto
                        if ~(pair_fst(x) == pair_fst(y)):
                            sep: any(any(open_in(top, u) and open_in(top, v) and pair_fst(x) in u and pair_fst(y) in v and u & v == Set[a]() for v in subsets) for u in subsets) = L.hausdorff_space_separate
                            u, hu = choose(sep)
                            v, hv = choose(hu)
                            ou: open_in(top, u) = auto
                            ov: open_in(top, v) = auto
                            xu: pair_fst(x) in u = auto
                            yv: pair_fst(y) in v = auto
                            dj: u & v == Set[a]() = auto
                            ot: open_in(top2, topspace(top2)) = L.open_in_topspace
                            U = {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in topspace(top2)}
                            V = {p for p in pair_points if pair_fst(p) in v and pair_snd(p) in topspace(top2)}
                            o1: open_in(P, U) = L.open_in_prod_rectangle
                            o2: open_in(P, V) = L.open_in_prod_rectangle
                            iu: (x in U) == (pair_fst(x) in u and pair_snd(x) in topspace(top2)) = L.member_collect
                            iv: (y in V) == (pair_fst(y) in v and pair_snd(y) in topspace(top2)) = L.member_collect
                            x2: x in U = by(blast, iu, xu, xs)
                            y2: y in V = by(blast, iv, yv, ys)
                            for p in pair_points:
                                mi: (p in U & V) == (p in U and p in V) = L.member_inter_iff
                                m1: (p in U) == (pair_fst(p) in u and pair_snd(p) in topspace(top2)) = L.member_collect
                                m2: (p in V) == (pair_fst(p) in v and pair_snd(p) in topspace(top2)) = L.member_collect
                                muv: (pair_fst(p) in u & v) == (pair_fst(p) in u and pair_fst(p) in v) = L.member_inter_iff
                                euv: (pair_fst(p) in u & v) == (pair_fst(p) in Set[a]()) = by(dj)
                                n1: ~(pair_fst(p) in Set[a]()) = L.member_empty
                                n2: ~(p in Set["('a, 'b) prod"]()) = L.member_empty
                                iff: (p in U & V) == (p in Set["('a, 'b) prod"]()) = by(blast, mi, m1, m2, muv, euv, n1, n2)
                            d0: U & V == Set["('a, 'b) prod"]() = L.member_ext
                            pr: open_in(P, U) and open_in(P, V) and x in U and y in V and U & V == Set["('a, 'b) prod"]() = auto
                            ev: any(open_in(P, U) and open_in(P, w) and x in U and y in w and U & w == Set["('a, 'b) prod"]() for w in pair_sets) = by(witness=V)
                            r1: any(any(open_in(P, c) and open_in(P, w) and x in c and y in w and c & w == Set["('a, 'b) prod"]() for w in pair_sets) for c in pair_sets) = by(witness=U)
                        elif ~(pair_snd(x) == pair_snd(y)):
                            sep2: any(any(open_in(top2, u) and open_in(top2, v) and pair_snd(x) in u and pair_snd(y) in v and u & v == Set[b]() for v in bsubsets) for u in bsubsets) = L.hausdorff_space_separate
                            u, hu = choose(sep2)
                            v, hv = choose(hu)
                            ou: open_in(top2, u) = auto
                            ov: open_in(top2, v) = auto
                            xu: pair_snd(x) in u = auto
                            yv: pair_snd(y) in v = auto
                            dj: u & v == Set[b]() = auto
                            ot: open_in(top, topspace(top)) = L.open_in_topspace
                            U = {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in u}
                            V = {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in v}
                            o1: open_in(P, U) = L.open_in_prod_rectangle
                            o2: open_in(P, V) = L.open_in_prod_rectangle
                            iu: (x in U) == (pair_fst(x) in topspace(top) and pair_snd(x) in u) = L.member_collect
                            iv: (y in V) == (pair_fst(y) in topspace(top) and pair_snd(y) in v) = L.member_collect
                            x2: x in U = by(blast, iu, xu, xf)
                            y2: y in V = by(blast, iv, yv, yf)
                            for p in pair_points:
                                mi: (p in U & V) == (p in U and p in V) = L.member_inter_iff
                                m1: (p in U) == (pair_fst(p) in topspace(top) and pair_snd(p) in u) = L.member_collect
                                m2: (p in V) == (pair_fst(p) in topspace(top) and pair_snd(p) in v) = L.member_collect
                                muv: (pair_snd(p) in u & v) == (pair_snd(p) in u and pair_snd(p) in v) = L.member_inter_iff
                                euv: (pair_snd(p) in u & v) == (pair_snd(p) in Set[b]()) = by(dj)
                                n1: ~(pair_snd(p) in Set[b]()) = L.member_empty
                                n2: ~(p in Set["('a, 'b) prod"]()) = L.member_empty
                                iff: (p in U & V) == (p in Set["('a, 'b) prod"]()) = by(blast, mi, m1, m2, muv, euv, n1, n2)
                            d0: U & V == Set["('a, 'b) prod"]() = L.member_ext
                            pr: open_in(P, U) and open_in(P, V) and x in U and y in V and U & V == Set["('a, 'b) prod"]() = auto
                            ev: any(open_in(P, U) and open_in(P, w) and x in U and y in w and U & w == Set["('a, 'b) prod"]() for w in pair_sets) = by(witness=V)
                            r2: any(any(open_in(P, c) and open_in(P, w) and x in c and y in w and c & w == Set["('a, 'b) prod"]() for w in pair_sets) for c in pair_sets) = by(witness=U)
    al: all(all(implies(x in topspace(P), implies(y in topspace(P), implies(~(x == y), any(any(open_in(P, u) and open_in(P, v) and x in u and y in v and u & v == Set["('a, 'b) prod"]() for v in pair_sets) for u in pair_sets)))) for y in pair_points) for x in pair_points) = auto
    return by(L.hausdorff_space_def, al)


@theorem(theory="spaces")
def closed_in_hausdorff_singleton(top: "'a topology", x: a):
    """Points of a Hausdorff space are closed."""
    given(h=hausdorff_space(top), hx=x in topspace(top))
    show(closed_in(top, {x}))
    D = diff(topspace(top), {x})
    for y in points:
        if y in D:
            yD: y in D = auto
            md: (y in D) == (y in topspace(top) and ~(y in {x})) = L.member_diff
            ms: (y in {x}) == (y == x) = L.member_singleton
            yy: y in topspace(top) and ~(y == x) = by(blast, md, ms, yD)
            yt: y in topspace(top) = auto
            ne: ~(y == x) = auto
            sep: any(any(open_in(top, u) and open_in(top, v) and y in u and x in v and u & v == Set[a]() for v in subsets) for u in subsets) = L.hausdorff_space_separate
            u, hu = choose(sep)
            v, hv = choose(hu)
            ou: open_in(top, u) = auto
            yu: y in u = auto
            xv: x in v = auto
            dj: u & v == Set[a]() = auto
            us: u <= topspace(top) = L.open_in_subset
            for z in points:
                if z in u:
                    zu: z in u = auto
                    zt: z in topspace(top) = by(L.subsetE, us, zu)
                    mz: (z in {x}) == (z == x) = L.member_singleton
                    if z == x:
                        ze: z == x = auto
                        zv: z in v = by(ze, xv)
                        mi: (z in u & v) == (z in u and z in v) = L.member_inter_iff
                        zuv: z in u & v = by(blast, mi, zu, zv)
                        em: z in Set[a]() = by(dj, zuv)
                        no: ~(z in Set[a]()) = L.member_empty
                        fls: False = auto
                    md2: (z in D) == (z in topspace(top) and ~(z in {x})) = L.member_diff
                    zD: z in D = auto
            sub: u <= D = L.subset_def
            pr: open_in(top, u) and y in u and u <= D = auto
            ex: any(open_in(top, t) and y in t and t <= D for t in subsets) = by(witness=u)
    al: all(implies(y in D, any(open_in(top, t) and y in t and t <= D for t in subsets)) for y in points) = auto
    oD: open_in(top, D) = by(L.open_in_subopen, al)
    for y in points:
        if y in {x}:
            ms: (y in {x}) == (y == x) = L.member_singleton
            yin: y in {x} = auto
            e: y == x = by(blast, ms, yin)
            yt: y in topspace(top) = by(e, hx)
    sub2: {x} <= topspace(top) = L.subset_def
    both: {x} <= topspace(top) and open_in(top, diff(topspace(top), {x})) = auto
    return by(L.closed_in_def, both)


@theorem(theory="spaces")
def closed_in_equalizer(top: "'a topology", top2: "'b topology", f: "'a ⇒ 'b", g: "'a ⇒ 'b"):
    """Two continuous maps into a Hausdorff space agree on a closed set."""
    given(h=hausdorff_space(top2), hf=continuous_map(top, top2, f), hg=continuous_map(top, top2, g))
    show(closed_in(top, {x for x in points if x in topspace(top) and f(x) == g(x)}))
    E = {x for x in points if x in topspace(top) and f(x) == g(x)}
    D = diff(topspace(top), E)
    for x in points:
        if x in D:
            xD: x in D = auto
            md: (x in D) == (x in topspace(top) and ~(x in E)) = L.member_diff
            me: (x in E) == (x in topspace(top) and f(x) == g(x)) = L.member_collect
            xx: x in topspace(top) and ~(f(x) == g(x)) = by(blast, md, me, xD)
            xt: x in topspace(top) = auto
            ne: ~(f(x) == g(x)) = auto
            fx: f(x) in topspace(top2) = L.continuous_map_in_topspace
            gx: g(x) in topspace(top2) = L.continuous_map_in_topspace
            sep: any(any(open_in(top2, u) and open_in(top2, v) and f(x) in u and g(x) in v and u & v == Set[b]() for v in bsubsets) for u in bsubsets) = L.hausdorff_space_separate
            u, hu = choose(sep)
            v, hv = choose(hu)
            ou: open_in(top2, u) = auto
            ov: open_in(top2, v) = auto
            fu: f(x) in u = auto
            gv: g(x) in v = auto
            dj: u & v == Set[b]() = auto
            U = {z for z in points if z in topspace(top) and f(z) in u}
            V = {z for z in points if z in topspace(top) and g(z) in v}
            o1: open_in(top, U) = L.continuous_map_open_preimage
            o2: open_in(top, V) = L.continuous_map_open_preimage
            W = U & V
            oW: open_in(top, W) = L.open_in_inter
            m1: (x in U) == (x in topspace(top) and f(x) in u) = L.member_collect
            m2: (x in V) == (x in topspace(top) and g(x) in v) = L.member_collect
            mw: (x in W) == (x in U and x in V) = L.member_inter_iff
            x1: x in U = by(blast, m1, xt, fu)
            x2: x in V = by(blast, m2, xt, gv)
            xW: x in W = by(blast, mw, x1, x2)
            for z in points:
                if z in W:
                    zin: z in W = auto
                    mi: (z in W) == (z in U and z in V) = L.member_inter_iff
                    zz: z in U and z in V = by(blast, mi, zin)
                    n1: (z in U) == (z in topspace(top) and f(z) in u) = L.member_collect
                    n2: (z in V) == (z in topspace(top) and g(z) in v) = L.member_collect
                    q1: z in topspace(top) and f(z) in u = by(blast, n1, zz)
                    q2: z in topspace(top) and g(z) in v = by(blast, n2, zz)
                    zt: z in topspace(top) = auto
                    fz: f(z) in u = auto
                    gz: g(z) in v = auto
                    if f(z) == g(z):
                        eq: f(z) == g(z) = auto
                        fv: f(z) in v = by(eq, gz)
                        muv: (f(z) in u & v) == (f(z) in u and f(z) in v) = L.member_inter_iff
                        both: f(z) in u & v = by(blast, muv, fz, fv)
                        em: f(z) in Set[b]() = by(dj, both)
                        no: ~(f(z) in Set[b]()) = L.member_empty
                        fls: False = auto
                    ne2: ~(f(z) == g(z)) = auto
                    md2: (z in D) == (z in topspace(top) and ~(z in E)) = L.member_diff
                    me2: (z in E) == (z in topspace(top) and f(z) == g(z)) = L.member_collect
                    zD: z in D = by(blast, md2, me2, zt, ne2)
            sub: W <= D = L.subset_def
            pr: open_in(top, W) and x in W and W <= D = auto
            ex: any(open_in(top, t) and x in t and t <= D for t in subsets) = by(witness=W)
    al: all(implies(x in D, any(open_in(top, t) and x in t and t <= D for t in subsets)) for x in points) = auto
    oD: open_in(top, D) = by(L.open_in_subopen, al)
    for x in points:
        if x in E:
            me: (x in E) == (x in topspace(top) and f(x) == g(x)) = L.member_collect
            xt: x in topspace(top) = auto
    sub2: E <= topspace(top) = L.subset_def
    both2: E <= topspace(top) and open_in(top, D) = auto
    return by(L.closed_in_def, both2)


# Compact sets.

@register_domain("cindex")
def _cindex(_compiler, _node):
    """``J in cindex``: ``J`` ranges over the sets of indices of type ``'b``."""
    return Domain(setT(TVar("b")))


@theorem(theory="spaces")
def spaces_finite_subset_image(g: "'b ⇒ 'a", I: Set[b], V: Set[a]):
    """A finite subset of an image comes from a finite subset of the domain."""
    given(fv=finite(V), h=V <= image(g, I))
    show(any(finite(J) and J <= I and V <= image(g, J) for J in cindex))
    if Set[a]() <= image(g, I):
        f0: finite(Set[b]()) = L.finite_empty
        s0: Set[b]() <= I = L.subset_empty
        s1: Set[a]() <= image(g, Set[b]()) = L.subset_empty
        p0: finite(Set[b]()) and Set[b]() <= I and Set[a]() <= image(g, Set[b]()) = auto
        base: any(finite(J) and J <= I and Set[a]() <= image(g, J) for J in cindex) = by(witness=Set[b]())
    for y in points:
        for r in subsets:
            if implies(r <= image(g, I), any(finite(J) and J <= I and r <= image(g, J) for J in cindex)):
                if insert(y, r) <= image(g, I):
                    iy: insert(y, r) <= image(g, I) = auto
                    yin: (y in insert(y, r)) == (y == y or y in r) = L.member_insert
                    y1: y in insert(y, r) = auto
                    y2: y in image(g, I) = by(L.subsetE, iy, y1)
                    ey: any(y == g(i) and i in I for i in bpoints) = by(L.in_image, y2)
                    i, hi = choose(ey)
                    yg: y == g(i) = auto
                    iI: i in I = auto
                    for z in points:
                        if z in r:
                            zr: (z in insert(y, r)) == (z == y or z in r) = L.member_insert
                            z1: z in insert(y, r) = auto
                            z2: z in image(g, I) = by(L.subsetE, iy, z1)
                    rs: r <= image(g, I) = L.subset_def
                    ex: any(finite(J) and J <= I and r <= image(g, J) for J in cindex) = auto
                    J, hJ = choose(ex)
                    fJ: finite(J) = auto
                    JI: J <= I = auto
                    rJ: r <= image(g, J) = auto
                    K = insert(i, J)
                    fK: finite(K) = L.finite_insert
                    for j in bpoints:
                        if j in K:
                            mk: (j in K) == (j == i or j in J) = L.member_insert
                            either: j == i or j in J = auto
                            if j == i:
                                e: j == i = auto
                                q1: j in I = by(e, iI)
                            if j in J:
                                q2: j in I = by(L.subsetE, JI)
                            q: j in I = auto
                    KI: K <= I = L.subset_def
                    for z in points:
                        if z in insert(y, r):
                            mz: (z in insert(y, r)) == (z == y or z in r) = L.member_insert
                            either2: z == y or z in r = auto
                            if z == y:
                                ik: (i in K) == (i == i or i in J) = L.member_insert
                                i1: i in K = auto
                                ze: z == y = auto
                                zg: z == g(i) = by((ze, yg))
                                pr: z == g(i) and i in K = auto
                                w1: any(z == g(j) and j in K for j in bpoints) = by(witness=i)
                                r1: z in image(g, K) = L.in_image
                            if z in r:
                                zr2: z in r = auto
                                z3: z in image(g, J) = by(L.subsetE, rJ, zr2)
                                ez: any(z == g(j) and j in J for j in bpoints) = by(L.in_image, z3)
                                j, hj = choose(ez)
                                zj: z == g(j) = auto
                                jJ: j in J = auto
                                jk: (j in K) == (j == i or j in J) = L.member_insert
                                j1: j in K = auto
                                pr2: z == g(j) and j in K = auto
                                w2: any(z == g(n) and n in K for n in bpoints) = by(witness=j)
                                r2: z in image(g, K) = L.in_image
                            r3: z in image(g, K) = auto
                    yK: insert(y, r) <= image(g, K) = L.subset_def
                    p1: finite(K) and K <= I and insert(y, r) <= image(g, K) = auto
                    goal: any(finite(J) and J <= I and insert(y, r) <= image(g, J) for J in cindex) = by(witness=K)
    res: implies(V <= image(g, I), any(finite(J) and J <= I and V <= image(g, J) for J in cindex)) = induct(L.finite_induct, V)
    return auto


@theorem(theory="spaces")
def compact_in_subset_topspace(top: "'a topology", s: Set[a]):
    """A compact set lies in the space."""
    given(h=compact_in(top, s))
    show(s <= topspace(top))
    d = L.compact_in_def(h)
    return auto


@theorem(theory="spaces")
def compact_in_subcover(top: "'a topology", s: Set[a], U: Set[Set[a]]):
    """An open cover of a compact set has a finite subcover."""
    given(h=compact_in(top, s), ho=all(implies(u in U, open_in(top, u)) for u in subsets), hc=s <= Union(U))
    show(any(finite(V) and V <= U and s <= Union(V) for V in families))
    d: s <= topspace(top) and all(implies(all(implies(u in W, open_in(top, u)) for u in subsets), implies(s <= Union(W), any(finite(V) and V <= W and s <= Union(V) for V in families))) for W in families) = by(L.compact_in_def, h)
    al: all(implies(all(implies(u in W, open_in(top, u)) for u in subsets), implies(s <= Union(W), any(finite(V) and V <= W and s <= Union(V) for V in families))) for W in families) = auto
    return by(al, ho, hc)


@theorem(theory="spaces")
def compact_in_intro(top: "'a topology", s: Set[a]):
    """A set in the space all of whose open covers have finite subcovers is compact."""
    given(hs=s <= topspace(top), h=all(implies(all(implies(u in W, open_in(top, u)) for u in subsets), implies(s <= Union(W), any(finite(V) and V <= W and s <= Union(V) for V in families))) for W in families))
    show(compact_in(top, s))
    both: s <= topspace(top) and all(implies(all(implies(u in W, open_in(top, u)) for u in subsets), implies(s <= Union(W), any(finite(V) and V <= W and s <= Union(V) for V in families))) for W in families) = auto
    return by(L.compact_in_def, both)


@theorem(theory="spaces")
def compact_in_indexed_cover(top: "'a topology", s: Set[a], I: Set[b], g: "'b ⇒ 'a set"):
    """An indexed open cover of a compact set has a finite subcover."""
    given(h=compact_in(top, s), ho=all(implies(i in I, open_in(top, g(i))) for i in bpoints), hc=all(implies(x in s, any(i in I and x in g(i) for i in bpoints)) for x in points))
    show(any(finite(J) and J <= I and all(implies(x in s, any(i in J and x in g(i) for i in bpoints)) for x in points) for J in cindex))
    U = image(g, I)
    for u in subsets:
        if u in U:
            e: any(u == g(i) and i in I for i in bpoints) = by(L.in_image, auto)
            i, hi = choose(e)
            ue: u == g(i) = auto
            iI: i in I = auto
            o1: open_in(top, g(i)) = ho(i)
            o: open_in(top, u) = by(ue, o1)
    for x in points:
        if x in s:
            ex: any(i in I and x in g(i) for i in bpoints) = hc(x)
            i, hi = choose(ex)
            iI: i in I = auto
            xg: x in g(i) = auto
            pr: g(i) == g(i) and i in I = auto
            w1: any(g(i) == g(j) and j in I for j in bpoints) = by(witness=i)
            gU: g(i) in U = L.in_image
            pr2: x in g(i) and g(i) in U = auto
            w2: any(x in c and c in U for c in subsets) = by(witness=g(i))
            xU: x in Union(U) = L.member_Union
    cov: s <= Union(U) = L.subset_def
    oU: all(implies(u in U, open_in(top, u)) for u in subsets) = auto
    fin: any(finite(V) and V <= U and s <= Union(V) for V in families) = L.compact_in_subcover
    V, hV = choose(fin)
    fV: finite(V) = auto
    VU: V <= U = auto
    sV: s <= Union(V) = auto
    ex2: any(finite(J) and J <= I and V <= image(g, J) for J in cindex) = L.spaces_finite_subset_image(fV, VU)
    J, hJ = choose(ex2)
    fJ: finite(J) = auto
    JI: J <= I = auto
    VJ: V <= image(g, J) = auto
    for x in points:
        if x in s:
            xs: x in s = auto
            xV: x in Union(V) = by(L.subsetE, sV, xs)
            ec: any(x in c and c in V for c in subsets) = by(L.member_Union, xV)
            c, hc2 = choose(ec)
            xc: x in c = auto
            cV: c in V = auto
            c2: c in image(g, J) = by(L.subsetE, VJ, cV)
            ei: any(c == g(i) and i in J for i in bpoints) = by(L.in_image, c2)
            i, hi = choose(ei)
            ce: c == g(i) = auto
            iJ: i in J = auto
            xg: x in g(i) = by(ce, xc)
            pr: i in J and x in g(i) = auto
            w: any(i in J and x in g(i) for i in bpoints) = by(witness=i)
    all_: all(implies(x in s, any(i in J and x in g(i) for i in bpoints)) for x in points) = auto
    pr3: finite(J) and J <= I and all(implies(x in s, any(i in J and x in g(i) for i in bpoints)) for x in points) = auto
    return by(witness=J)


@theorem(theory="spaces")
def compact_in_empty(top: "'a topology"):
    """The empty set is compact."""
    show(compact_in(top, Set[a]()))
    sub: Set[a]() <= topspace(top) = L.subset_empty
    for W in families:
        if all(implies(u in W, open_in(top, u)) for u in subsets):
            if Set[a]() <= Union(W):
                f0: finite(Set[Set[a]]()) = L.finite_empty
                s0: Set[Set[a]]() <= W = L.subset_empty
                s1: Set[a]() <= Union(Set[Set[a]]()) = L.subset_empty
                pr: finite(Set[Set[a]]()) and Set[Set[a]]() <= W and Set[a]() <= Union(Set[Set[a]]()) = auto
                ex: any(finite(V) and V <= W and Set[a]() <= Union(V) for V in families) = by(witness=Set[Set[a]]())
    al: all(implies(all(implies(u in W, open_in(top, u)) for u in subsets), implies(Set[a]() <= Union(W), any(finite(V) and V <= W and Set[a]() <= Union(V) for V in families))) for W in families) = auto
    return L.compact_in_intro


@theorem(theory="spaces")
def compact_in_sing(top: "'a topology", x: a):
    """A point is compact."""
    given(h=x in topspace(top))
    show(compact_in(top, {x}))
    for y in points:
        if y in {x}:
            ms: (y in {x}) == (y == x) = L.member_singleton
            yin: y in {x} = auto
            e: y == x = by(blast, ms, yin)
            yt: y in topspace(top) = by(e, h)
    sub: {x} <= topspace(top) = L.subset_def
    for W in families:
        if all(implies(u in W, open_in(top, u)) for u in subsets):
            if {x} <= Union(W):
                cv: {x} <= Union(W) = auto
                mx: (x in {x}) == (x == x) = L.member_singleton
                x1: x in {x} = auto
                xu: x in Union(W) = by(L.subsetE, cv, x1)
                ex: any(x in c and c in W for c in subsets) = by(L.member_Union, xu)
                c, hc = choose(ex)
                xc: x in c = auto
                cW: c in W = auto
                f1: finite({c}) = L.finite_sing
                for d in subsets:
                    if d in {c}:
                        md: (d in {c}) == (d == c) = L.member_singleton
                        din: d in {c} = auto
                        de: d == c = by(blast, md, din)
                        dW: d in W = by(de, cW)
                sW: {c} <= W = L.subset_def
                for y in points:
                    if y in {x}:
                        ms2: (y in {x}) == (y == x) = L.member_singleton
                        yin2: y in {x} = auto
                        e2: y == x = by(blast, ms2, yin2)
                        yc: y in c = by(e2, xc)
                        mc: (c in {c}) == (c == c) = L.member_singleton
                        cc: c in {c} = auto
                        pr: y in c and c in {c} = auto
                        w: any(y in d and d in {c} for d in subsets) = by(witness=c)
                        yu: y in Union({c}) = L.member_Union
                sc: {x} <= Union({c}) = L.subset_def
                pr2: finite({c}) and {c} <= W and {x} <= Union({c}) = auto
                ex2: any(finite(V) and V <= W and {x} <= Union(V) for V in families) = by(witness={c})
    al: all(implies(all(implies(u in W, open_in(top, u)) for u in subsets), implies({x} <= Union(W), any(finite(V) and V <= W and {x} <= Union(V) for V in families))) for W in families) = auto
    return L.compact_in_intro


@theorem(theory="spaces")
def compact_in_union(top: "'a topology", s: Set[a], t: Set[a]):
    """The union of two compact sets is compact."""
    given(hs=compact_in(top, s), ht=compact_in(top, t))
    show(compact_in(top, s | t))
    s1: s <= topspace(top) = L.compact_in_subset_topspace
    t1: t <= topspace(top) = L.compact_in_subset_topspace
    for x in points:
        if x in s | t:
            mu: (x in s | t) == (x in s or x in t) = L.member_union_iff
            xin: x in s | t = auto
            either: x in s or x in t = by(blast, mu, xin)
            if x in s:
                q1: x in topspace(top) = by(L.subsetE, s1)
            if x in t:
                q2: x in topspace(top) = by(L.subsetE, t1)
            q: x in topspace(top) = auto
    sub: s | t <= topspace(top) = L.subset_def
    for W in families:
        if all(implies(u in W, open_in(top, u)) for u in subsets):
            if s | t <= Union(W):
                wo: all(implies(u in W, open_in(top, u)) for u in subsets) = auto
                cv: s | t <= Union(W) = auto
                for x in points:
                    mu: (x in s | t) == (x in s or x in t) = L.member_union_iff
                    if x in s:
                        xs: x in s = auto
                        a1: x in s | t = by(blast, mu, xs)
                        r1: x in Union(W) = by(L.subsetE, cv, a1)
                for x in points:
                    mu: (x in s | t) == (x in s or x in t) = L.member_union_iff
                    if x in t:
                        xt: x in t = auto
                        a2: x in s | t = by(blast, mu, xt)
                        r2: x in Union(W) = by(L.subsetE, cv, a2)
                cs: s <= Union(W) = L.subset_def
                ct: t <= Union(W) = L.subset_def
                e1: any(finite(V) and V <= W and s <= Union(V) for V in families) = L.compact_in_subcover(hs, wo, cs)
                e2: any(finite(V) and V <= W and t <= Union(V) for V in families) = L.compact_in_subcover(ht, wo, ct)
                V1, h1 = choose(e1)
                V2, h2 = choose(e2)
                f1: finite(V1) = auto
                f2: finite(V2) = auto
                fu: finite(V1 | V2) = L.finite_union_imp
                for c in subsets:
                    if c in V1 | V2:
                        mv: (c in V1 | V2) == (c in V1 or c in V2) = L.member_union_iff
                        cin: c in V1 | V2 = auto
                        either: c in V1 or c in V2 = by(blast, mv, cin)
                        w1: V1 <= W = auto
                        w2: V2 <= W = auto
                        if c in V1:
                            p1: c in W = by(L.subsetE, w1)
                        if c in V2:
                            p2: c in W = by(L.subsetE, w2)
                        p: c in W = auto
                VW: V1 | V2 <= W = L.subset_def
                for x in points:
                    if x in s | t:
                        mu2: (x in s | t) == (x in s or x in t) = L.member_union_iff
                        xin: x in s | t = auto
                        either2: x in s or x in t = by(blast, mu2, xin)
                        c1: s <= Union(V1) = auto
                        c2: t <= Union(V2) = auto
                        if x in s:
                            u1: x in Union(V1) = by(L.subsetE, c1)
                            g1: any(x in c and c in V1 for c in subsets) = by(L.member_Union, u1)
                            c, hc = choose(g1)
                            mv: (c in V1 | V2) == (c in V1 or c in V2) = L.member_union_iff
                            cV: c in V1 | V2 = by(blast, mv, hc)
                            pr: x in c and c in V1 | V2 = auto
                            w1: any(x in d and d in V1 | V2 for d in subsets) = by(witness=c)
                            y1: x in Union(V1 | V2) = L.member_Union
                        if x in t:
                            u2: x in Union(V2) = by(L.subsetE, c2)
                            g2: any(x in c and c in V2 for c in subsets) = by(L.member_Union, u2)
                            c, hc = choose(g2)
                            mv: (c in V1 | V2) == (c in V1 or c in V2) = L.member_union_iff
                            cV: c in V1 | V2 = by(blast, mv, hc)
                            pr: x in c and c in V1 | V2 = auto
                            w2: any(x in d and d in V1 | V2 for d in subsets) = by(witness=c)
                            y2: x in Union(V1 | V2) = L.member_Union
                        y: x in Union(V1 | V2) = auto
                sc: s | t <= Union(V1 | V2) = L.subset_def
                pr3: finite(V1 | V2) and V1 | V2 <= W and s | t <= Union(V1 | V2) = auto
                ex: any(finite(V) and V <= W and s | t <= Union(V) for V in families) = by(witness=V1 | V2)
    al: all(implies(all(implies(u in W, open_in(top, u)) for u in subsets), implies(s | t <= Union(W), any(finite(V) and V <= W and s | t <= Union(V) for V in families))) for W in families) = auto
    return L.compact_in_intro


@theorem(theory="spaces")
def compact_in_finite(top: "'a topology", s: Set[a]):
    """A finite set in the space is compact."""
    given(fs=finite(s), h=s <= topspace(top))
    show(compact_in(top, s))
    if Set[a]() <= topspace(top):
        b0: compact_in(top, Set[a]()) = L.compact_in_empty
    for y in points:
        for r in subsets:
            if implies(r <= topspace(top), compact_in(top, r)):
                if insert(y, r) <= topspace(top):
                    iy: insert(y, r) <= topspace(top) = auto
                    m: (y in insert(y, r)) == (y == y or y in r) = L.member_insert
                    y1: y in insert(y, r) = auto
                    yt: y in topspace(top) = by(L.subsetE, iy, y1)
                    for z in points:
                        if z in r:
                            mz: (z in insert(y, r)) == (z == y or z in r) = L.member_insert
                            z1: z in insert(y, r) = auto
                            zt: z in topspace(top) = by(L.subsetE, iy, z1)
                    rs: r <= topspace(top) = L.subset_def
                    cr: compact_in(top, r) = auto
                    cy: compact_in(top, {y}) = L.compact_in_sing
                    cu: compact_in(top, {y} | r) = L.compact_in_union
                    for z in points:
                        mz: (z in insert(y, r)) == (z == y or z in r) = L.member_insert
                        ms: (z in {y}) == (z == y) = L.member_singleton
                        mu: (z in {y} | r) == (z in {y} or z in r) = L.member_union_iff
                        iff: (z in insert(y, r)) == (z in {y} | r) = by(blast, mz, ms, mu)
                    eq: insert(y, r) == {y} | r = L.member_ext
                    goal: compact_in(top, insert(y, r)) = by(eq, cu)
    res: implies(s <= topspace(top), compact_in(top, s)) = induct(L.finite_induct, s)
    return auto


@theorem(theory="spaces")
def compact_in_closed_subset(top: "'a topology", s: Set[a], c: Set[a]):
    """A closed subset of a compact set is compact."""
    given(hs=compact_in(top, s), hc=closed_in(top, c), cs=c <= s)
    show(compact_in(top, c))
    sub: c <= topspace(top) = L.closed_in_subset
    D = diff(topspace(top), c)
    cd: c <= topspace(top) and open_in(top, diff(topspace(top), c)) = by(L.closed_in_def, hc)
    oD: open_in(top, D) = auto
    s1: s <= topspace(top) = L.compact_in_subset_topspace
    for W in families:
        if all(implies(u in W, open_in(top, u)) for u in subsets):
            if c <= Union(W):
                wo: all(implies(u in W, open_in(top, u)) for u in subsets) = auto
                cw: c <= Union(W) = auto
                W2 = insert(D, W)
                for u in subsets:
                    if u in W2:
                        mi: (u in insert(D, W)) == (u == D or u in W) = L.member_insert
                        uin: u in W2 = auto
                        either: u == D or u in W = by(blast, mi, uin)
                        if u == D:
                            ue: u == D = auto
                            o1: open_in(top, u) = by(ue, oD)
                        if u in W:
                            o2: open_in(top, u) = wo(u)
                        o: open_in(top, u) = auto
                o2: all(implies(u in W2, open_in(top, u)) for u in subsets) = auto
                for x in points:
                    if x in s:
                        xs: x in s = auto
                        xt: x in topspace(top) = by(L.subsetE, s1, xs)
                        if x in c:
                            xc: x in c = auto
                            xu: x in Union(W) = by(L.subsetE, cw, xc)
                            ex: any(x in v and v in W for v in subsets) = by(L.member_Union, xu)
                            v, hv = choose(ex)
                            mi: (v in insert(D, W)) == (v == D or v in W) = L.member_insert
                            v2: v in W2 = by(blast, mi, hv)
                            pr: x in v and v in W2 = auto
                            w: any(x in d and d in W2 for d in subsets) = by(witness=v)
                            r1: x in Union(W2) = L.member_Union
                        else:
                            md: (x in D) == (x in topspace(top) and ~(x in c)) = L.member_diff
                            xD: x in D = auto
                            mi: (D in insert(D, W)) == (D == D or D in W) = L.member_insert
                            dW: D in W2 = auto
                            pr2: x in D and D in W2 = auto
                            w2: any(x in d and d in W2 for d in subsets) = by(witness=D)
                            r2: x in Union(W2) = L.member_Union
                        r: x in Union(W2) = auto
                sW: s <= Union(W2) = L.subset_def
                fin: any(finite(V) and V <= W2 and s <= Union(V) for V in families) = L.compact_in_subcover(hs, o2, sW)
                V, hV = choose(fin)
                fV: finite(V) = auto
                VW: V <= W2 = auto
                sV: s <= Union(V) = auto
                V2 = delete(V, D)
                f2: finite(V2) = L.finite_delete_imp
                for u in subsets:
                    if u in V2:
                        md: (u in delete(V, D)) == (~(u == D) and u in V) = L.member_delete
                        uin: u in V2 = auto
                        q: ~(u == D) and u in V = by(blast, md, uin)
                        uV: u in V = auto
                        uW2: u in W2 = by(L.subsetE, VW, uV)
                        mi: (u in insert(D, W)) == (u == D or u in W) = L.member_insert
                        uW: u in W = by(blast, mi, uW2, q)
                V2W: V2 <= W = L.subset_def
                for x in points:
                    if x in c:
                        xc: x in c = auto
                        xs: x in s = by(L.subsetE, cs, xc)
                        xu: x in Union(V) = by(L.subsetE, sV, xs)
                        ex: any(x in v and v in V for v in subsets) = by(L.member_Union, xu)
                        v, hv = choose(ex)
                        xv: x in v = auto
                        md: (x in D) == (x in topspace(top) and ~(x in c)) = L.member_diff
                        ne: ~(v == D) = by(auto, md, xv, xc)
                        md2: (v in delete(V, D)) == (~(v == D) and v in V) = L.member_delete
                        vV2: v in V2 = by(blast, md2, ne, hv)
                        pr: x in v and v in V2 = auto
                        w: any(x in d and d in V2 for d in subsets) = by(witness=v)
                        r: x in Union(V2) = L.member_Union
                cV2: c <= Union(V2) = L.subset_def
                pr3: finite(V2) and V2 <= W and c <= Union(V2) = auto
                ex4: any(finite(V) and V <= W and c <= Union(V) for V in families) = by(witness=V2)
    al: all(implies(all(implies(u in W, open_in(top, u)) for u in subsets), implies(c <= Union(W), any(finite(V) and V <= W and c <= Union(V) for V in families))) for W in families) = auto
    return L.compact_in_intro


@theorem(theory="spaces")
def compact_in_image(top: "'a topology", top2: "'b topology", f: "'a ⇒ 'b", s: Set[a]):
    """The continuous image of a compact set is compact."""
    given(hf=continuous_map(top, top2, f), hs=compact_in(top, s))
    show(compact_in(top2, image(f, s)))
    s1: s <= topspace(top) = L.compact_in_subset_topspace
    for y in bpoints:
        if y in image(f, s):
            ex: any(y == f(x) and x in s for x in points) = by(L.in_image, auto)
            x, hx = choose(ex)
            ye: y == f(x) = auto
            xs: x in s = auto
            xt: x in topspace(top) = by(L.subsetE, s1, xs)
            fx: f(x) in topspace(top2) = L.continuous_map_in_topspace
            yt: y in topspace(top2) = by(ye, fx)
    sub: image(f, s) <= topspace(top2) = L.subset_def
    for W in bfamilies:
        if all(implies(u in W, open_in(top2, u)) for u in bsubsets):
            if image(f, s) <= Union(W):
                wo: all(implies(u in W, open_in(top2, u)) for u in bsubsets) = auto
                cw: image(f, s) <= Union(W) = auto
                G = Fn["'b set", "'a set"](lambda u: {x for x in points if x in topspace(top) and f(x) in u})
                for u in bsubsets:
                    if u in W:
                        ou: open_in(top2, u) = wo(u)
                        o1: open_in(top, {x for x in points if x in topspace(top) and f(x) in u}) = L.continuous_map_open_preimage
                        e: G(u) == {x for x in points if x in topspace(top) and f(x) in u} = auto
                        o2: open_in(top, G(u)) = by(e, o1)
                o3: all(implies(u in W, open_in(top, G(u))) for u in bsubsets) = auto
                for x in points:
                    if x in s:
                        xs: x in s = auto
                        xt: x in topspace(top) = by(L.subsetE, s1, xs)
                        pr: f(x) == f(x) and x in s = auto
                        w0: any(f(x) == f(z) and z in s for z in points) = by(witness=x)
                        fi: f(x) in image(f, s) = L.in_image
                        fu: f(x) in Union(W) = by(L.subsetE, cw, fi)
                        ex: any(f(x) in u and u in W for u in bsubsets) = by(L.member_Union, fu)
                        u, hu = choose(ex)
                        uW: u in W = auto
                        fxu: f(x) in u = auto
                        m: (x in {z for z in points if z in topspace(top) and f(z) in u}) == (x in topspace(top) and f(x) in u) = L.member_collect
                        e: G(u) == {z for z in points if z in topspace(top) and f(z) in u} = auto
                        xg0: x in {z for z in points if z in topspace(top) and f(z) in u} = by(blast, m, xt, fxu)
                        xg: x in G(u) = by(e, xg0)
                        pr2: u in W and x in G(u) = auto
                        w: any(v in W and x in G(v) for v in bsubsets) = by(witness=u)
                cov: all(implies(x in s, any(v in W and x in G(v) for v in bsubsets)) for x in points) = auto
                fin: any(finite(J) and J <= W and all(implies(x in s, any(v in J and x in G(v) for v in bsubsets)) for x in points) for J in bfamilies) = L.compact_in_indexed_cover(hs, o3, cov)
                J, hJ = choose(fin)
                fJ: finite(J) = auto
                JW: J <= W = auto
                cJ: all(implies(x in s, any(v in J and x in G(v) for v in bsubsets)) for x in points) = auto
                for y in bpoints:
                    if y in image(f, s):
                        ex: any(y == f(x) and x in s for x in points) = by(L.in_image, auto)
                        x, hx = choose(ex)
                        ye: y == f(x) = auto
                        xs: x in s = auto
                        e1: any(v in J and x in G(v) for v in bsubsets) = cJ(x)
                        v, hv = choose(e1)
                        vJ: v in J = auto
                        xg: x in G(v) = auto
                        e: G(v) == {z for z in points if z in topspace(top) and f(z) in v} = auto
                        xg0: x in {z for z in points if z in topspace(top) and f(z) in v} = by(e, xg)
                        m: (x in {z for z in points if z in topspace(top) and f(z) in v}) == (x in topspace(top) and f(x) in v) = L.member_collect
                        q: x in topspace(top) and f(x) in v = by(blast, m, xg0)
                        fv: f(x) in v = auto
                        yv: y in v = by(ye, fv)
                        pr: y in v and v in J = auto
                        w: any(y in d and d in J for d in bsubsets) = by(witness=v)
                        r: y in Union(J) = L.member_Union
                sJ: image(f, s) <= Union(J) = L.subset_def
                pr3: finite(J) and J <= W and image(f, s) <= Union(J) = auto
                ex4: any(finite(V) and V <= W and image(f, s) <= Union(V) for V in bfamilies) = by(witness=J)
    al: all(implies(all(implies(u in W, open_in(top2, u)) for u in bsubsets), implies(image(f, s) <= Union(W), any(finite(V) and V <= W and image(f, s) <= Union(V) for V in bfamilies))) for W in bfamilies) = auto
    return L.compact_in_intro


@register_domain("bfamilies")
def _bfamilies(_compiler, _node):
    """``k in bfamilies``: ``k`` ranges over the sets of subsets of ``'b``."""
    return Domain(setT(setT(TVar("b"))))


@theorem(theory="spaces")
def spaces_separate_finitely(top: "'a topology", x: a, J: Set[Set[a]]):
    """A point outside a compact set in a Hausdorff space has a neighbourhood disjoint from an open set containing the set."""
    given(fJ=finite(J), hx=x in topspace(top), h=all(implies(u in J, any(open_in(top, v) and x in v and u & v == Set[a]() for v in subsets)) for u in subsets))
    show(any(open_in(top, v) and x in v and all(implies(u in J, u & v == Set[a]()) for u in subsets) for v in subsets))
    if all(implies(u in Set[Set[a]](), any(open_in(top, v) and x in v and u & v == Set[a]() for v in subsets)) for u in subsets):
        o0: open_in(top, topspace(top)) = L.open_in_topspace
        for u in subsets:
            if u in Set[Set[a]]():
                no: ~(u in Set[Set[a]]()) = L.member_empty
                z: u & topspace(top) == Set[a]() = auto
        a0: all(implies(u in Set[Set[a]](), u & topspace(top) == Set[a]()) for u in subsets) = auto
        pr: open_in(top, topspace(top)) and x in topspace(top) and all(implies(u in Set[Set[a]](), u & topspace(top) == Set[a]()) for u in subsets) = auto
        base: any(open_in(top, v) and x in v and all(implies(u in Set[Set[a]](), u & v == Set[a]()) for u in subsets) for v in subsets) = by(witness=topspace(top))
    for y in subsets:
        for r in families:
            if implies(all(implies(u in r, any(open_in(top, v) and x in v and u & v == Set[a]() for v in subsets)) for u in subsets), any(open_in(top, v) and x in v and all(implies(u in r, u & v == Set[a]()) for u in subsets) for v in subsets)):
                if all(implies(u in insert(y, r), any(open_in(top, v) and x in v and u & v == Set[a]() for v in subsets)) for u in subsets):
                    hi: all(implies(u in insert(y, r), any(open_in(top, v) and x in v and u & v == Set[a]() for v in subsets)) for u in subsets) = auto
                    my: (y in insert(y, r)) == (y == y or y in r) = L.member_insert
                    y1: y in insert(y, r) = auto
                    ey: any(open_in(top, v) and x in v and y & v == Set[a]() for v in subsets) = hi(y)
                    for u in subsets:
                        if u in r:
                            mu: (u in insert(y, r)) == (u == y or u in r) = L.member_insert
                            u1: u in insert(y, r) = auto
                            e: any(open_in(top, v) and x in v and u & v == Set[a]() for v in subsets) = hi(u)
                    rr: all(implies(u in r, any(open_in(top, v) and x in v and u & v == Set[a]() for v in subsets)) for u in subsets) = auto
                    er: any(open_in(top, v) and x in v and all(implies(u in r, u & v == Set[a]()) for u in subsets) for v in subsets) = auto
                    v1, h1 = choose(ey)
                    v2, h2 = choose(er)
                    o1: open_in(top, v1) = auto
                    o2: open_in(top, v2) = auto
                    o: open_in(top, v1 & v2) = L.open_in_inter
                    mi: (x in v1 & v2) == (x in v1 and x in v2) = L.member_inter_iff
                    xv: x in v1 & v2 = by(blast, mi, h1, h2)
                    d1: y & v1 == Set[a]() = auto
                    d2: all(implies(u in r, u & v2 == Set[a]()) for u in subsets) = auto
                    for u in subsets:
                        if u in insert(y, r):
                            mu: (u in insert(y, r)) == (u == y or u in r) = L.member_insert
                            uin: u in insert(y, r) = auto
                            either: u == y or u in r = by(blast, mu, uin)
                            if u == y:
                                ue: u == y = auto
                                q1: u & (v1 & v2) == Set[a]() = by(blast, ue, d1)
                            if u in r:
                                q2a: u & v2 == Set[a]() = d2(u)
                                q2: u & (v1 & v2) == Set[a]() = by(blast, q2a)
                            q: u & (v1 & v2) == Set[a]() = auto
                    a2: all(implies(u in insert(y, r), u & (v1 & v2) == Set[a]()) for u in subsets) = auto
                    pr2: open_in(top, v1 & v2) and x in v1 & v2 and all(implies(u in insert(y, r), u & (v1 & v2) == Set[a]()) for u in subsets) = auto
                    goal: any(open_in(top, v) and x in v and all(implies(u in insert(y, r), u & v == Set[a]()) for u in subsets) for v in subsets) = by(witness=v1 & v2)
    res: implies(all(implies(u in J, any(open_in(top, v) and x in v and u & v == Set[a]() for v in subsets)) for u in subsets), any(open_in(top, v) and x in v and all(implies(u in J, u & v == Set[a]()) for u in subsets) for v in subsets)) = induct(L.finite_induct, J)
    return auto


@theorem(theory="spaces")
def closed_in_compact(top: "'a topology", k: Set[a]):
    """A compact set in a Hausdorff space is closed."""
    given(h=hausdorff_space(top), hk=compact_in(top, k))
    show(closed_in(top, k))
    k1: k <= topspace(top) = L.compact_in_subset_topspace
    D = diff(topspace(top), k)
    for x in points:
        if x in D:
            md: (x in D) == (x in topspace(top) and ~(x in k)) = L.member_diff
            xD: x in D = auto
            xx: x in topspace(top) and ~(x in k) = by(blast, md, xD)
            xt: x in topspace(top) = auto
            nk: ~(x in k) = auto
            I = {u for u in subsets if open_in(top, u) and any(open_in(top, v) and x in v and u & v == Set[a]() for v in subsets)}
            for u in subsets:
                mI: (u in I) == (open_in(top, u) and any(open_in(top, v) and x in v and u & v == Set[a]() for v in subsets)) = L.member_collect
                o: implies(u in I, open_in(top, u)) = by(blast, mI)
            oI: all(implies(u in I, open_in(top, u)) for u in subsets) = auto
            for y in points:
                if y in k:
                    yk: y in k = auto
                    yt: y in topspace(top) = by(L.subsetE, k1, yk)
                    ne: ~(y == x) = by(auto, yk, nk)
                    sep: any(any(open_in(top, u) and open_in(top, v) and y in u and x in v and u & v == Set[a]() for v in subsets) for u in subsets) = L.hausdorff_space_separate
                    u, hu = choose(sep)
                    v, hv = choose(hu)
                    ou: open_in(top, u) = auto
                    yu: y in u = auto
                    pv: open_in(top, v) and x in v and u & v == Set[a]() = auto
                    ev: any(open_in(top, w) and x in w and u & w == Set[a]() for w in subsets) = by(witness=v)
                    mI: (u in I) == (open_in(top, u) and any(open_in(top, w) and x in w and u & w == Set[a]() for w in subsets)) = L.member_collect
                    uI: u in I = by(blast, mI, ou, ev)
                    pr: y in u and u in I = auto
                    w: any(y in c and c in I for c in subsets) = by(witness=u)
                    yU: y in Union(I) = L.member_Union
            cov: k <= Union(I) = L.subset_def
            fin: any(finite(J) and J <= I and k <= Union(J) for J in families) = L.compact_in_subcover(hk, oI, cov)
            J, hJ = choose(fin)
            fJ: finite(J) = auto
            JI: J <= I = auto
            kJ: k <= Union(J) = auto
            for u in subsets:
                if u in J:
                    uJ: u in J = auto
                    uI: u in I = by(L.subsetE, JI, uJ)
                    mI: (u in I) == (open_in(top, u) and any(open_in(top, v) and x in v and u & v == Set[a]() for v in subsets)) = L.member_collect
                    q: open_in(top, u) and any(open_in(top, v) and x in v and u & v == Set[a]() for v in subsets) = by(blast, mI, uI)
                    e: any(open_in(top, v) and x in v and u & v == Set[a]() for v in subsets) = auto
            sepJ: all(implies(u in J, any(open_in(top, v) and x in v and u & v == Set[a]() for v in subsets)) for u in subsets) = auto
            fv: any(open_in(top, v) and x in v and all(implies(u in J, u & v == Set[a]()) for u in subsets) for v in subsets) = L.spaces_separate_finitely(fJ, xt, sepJ)
            V, hV = choose(fv)
            oV: open_in(top, V) = auto
            xV: x in V = auto
            dj: all(implies(u in J, u & V == Set[a]()) for u in subsets) = auto
            vs: V <= topspace(top) = L.open_in_subset
            for z in points:
                if z in V:
                    zV: z in V = auto
                    zt: z in topspace(top) = by(L.subsetE, vs, zV)
                    if z in k:
                        zk: z in k = auto
                        zu: z in Union(J) = by(L.subsetE, kJ, zk)
                        ex: any(z in u and u in J for u in subsets) = by(L.member_Union, zu)
                        u, hu = choose(ex)
                        zu2: z in u = auto
                        uJ: u in J = auto
                        d0: u & V == Set[a]() = dj(u)
                        mi: (z in u & V) == (z in u and z in V) = L.member_inter_iff
                        zuv: z in u & V = by(blast, mi, zu2, zV)
                        em: z in Set[a]() = by(d0, zuv)
                        no: ~(z in Set[a]()) = L.member_empty
                        fls: False = auto
                    nzk: ~(z in k) = auto
                    md2: (z in D) == (z in topspace(top) and ~(z in k)) = L.member_diff
                    zD: z in D = by(blast, md2, zt, nzk)
            sub: V <= D = L.subset_def
            pr: open_in(top, V) and x in V and V <= D = auto
            ex: any(open_in(top, t) and x in t and t <= D for t in subsets) = by(witness=V)
    al: all(implies(x in D, any(open_in(top, t) and x in t and t <= D for t in subsets)) for x in points) = auto
    oD: open_in(top, D) = by(L.open_in_subopen, al)
    both: k <= topspace(top) and open_in(top, D) = auto
    return by(L.closed_in_def, both)


@theorem(theory="spaces")
def compact_in_subtopology(top: "'a topology", t: Set[a], s: Set[a]):
    """A set is compact in a subspace iff it lies in it and is compact in the whole space."""
    show(compact_in(subtopology(top, t), s) == (compact_in(top, s) and s <= t))
    S = subtopology(top, t)
    ts: topspace(S) == topspace(top) & t = L.topspace_subtopology
    if compact_in(S, s):
        h: compact_in(S, s) = auto
        s1: s <= topspace(S) = L.compact_in_subset_topspace
        for x in points:
            if x in s:
                xs: x in s = auto
                x1: x in topspace(S) = by(L.subsetE, s1, xs)
                x2: x in topspace(top) & t = by(ts, x1)
                mi: (x in topspace(top) & t) == (x in topspace(top) and x in t) = L.member_inter_iff
                q: x in topspace(top) and x in t = by(blast, mi, x2)
                xt: x in topspace(top) = auto
        stp: s <= topspace(top) = L.subset_def
        for x in points:
            if x in s:
                xs: x in s = auto
                x1: x in topspace(S) = by(L.subsetE, s1, xs)
                x2: x in topspace(top) & t = by(ts, x1)
                mi: (x in topspace(top) & t) == (x in topspace(top) and x in t) = L.member_inter_iff
                q: x in topspace(top) and x in t = by(blast, mi, x2)
                xt2: x in t = auto
        st: s <= t = L.subset_def
        idm: continuous_map(top, top, lambda x: x) = L.continuous_map_id
        inc: continuous_map(S, top, lambda x: x) = L.continuous_map_from_subtopology
        g = Fn[a, a](lambda x: x)
        ic: compact_in(top, image(g, s)) = L.compact_in_image
        for y in points:
            mi: (y in image(g, s)) == any(y == g(x) and x in s for x in points) = L.in_image
            if y in s:
                ys: y in s = auto
                e: y == g(y) = auto
                pr: y == g(y) and y in s = auto
                w: any(y == g(x) and x in s for x in points) = by(witness=y)
                r1: y in image(g, s) = by(mi, w)
            if y in image(g, s):
                yi: y in image(g, s) = auto
                ex: any(y == g(x) and x in s for x in points) = by(mi, yi)
                x, hx = choose(ex)
                ye: y == g(x) = auto
                e2: g(x) == x = auto
                yx: y == x = by((ye, e2))
                xs: x in s = auto
                r2: y in s = by(yx, xs)
            iff: (y in image(g, s)) == (y in s) = auto
        im: image(g, s) == s = L.member_ext
        c2: compact_in(top, s) = by(im, ic)
        r: compact_in(top, s) and s <= t = auto
    if compact_in(top, s) and s <= t:
        h2: compact_in(top, s) = auto
        st: s <= t = auto
        s1: s <= topspace(top) = L.compact_in_subset_topspace
        for x in points:
            if x in s:
                xs: x in s = auto
                xt: x in topspace(top) = by(L.subsetE, s1, xs)
                xt2: x in t = by(L.subsetE, st, xs)
                mi: (x in topspace(top) & t) == (x in topspace(top) and x in t) = L.member_inter_iff
                x2: x in topspace(top) & t = by(blast, mi, xt, xt2)
                x3: x in topspace(S) = by(ts, x2)
        sS: s <= topspace(S) = L.subset_def
        for W in families:
            if all(implies(u in W, open_in(S, u)) for u in subsets):
                if s <= Union(W):
                    wo: all(implies(u in W, open_in(S, u)) for u in subsets) = auto
                    cw: s <= Union(W) = auto
                    I = {p for p in subsets if open_in(top, p) and any(w in W and w == p & t for w in subsets)}
                    for p in subsets:
                        mI: (p in I) == (open_in(top, p) and any(w in W and w == p & t for w in subsets)) = L.member_collect
                        o: implies(p in I, open_in(top, p)) = by(blast, mI)
                    oI: all(implies(p in I, open_in(top, p)) for p in subsets) = auto
                    for x in points:
                        if x in s:
                            xs: x in s = auto
                            xu: x in Union(W) = by(L.subsetE, cw, xs)
                            ex: any(x in w and w in W for w in subsets) = by(L.member_Union, xu)
                            w, hw = choose(ex)
                            wW: w in W = auto
                            xw: x in w = auto
                            ow: open_in(S, w) = wo(w)
                            ex2: any(open_in(top, p) and w == p & t for p in subsets) = by(L.open_in_subtopology, ow)
                            p, hp = choose(ex2)
                            op: open_in(top, p) = auto
                            we: w == p & t = auto
                            pr: w in W and w == p & t = auto
                            e3: any(v in W and v == p & t for v in subsets) = by(witness=w)
                            mI: (p in I) == (open_in(top, p) and any(v in W and v == p & t for v in subsets)) = L.member_collect
                            pI: p in I = by(blast, mI, op, e3)
                            xp0: x in p & t = by(we, xw)
                            mi: (x in p & t) == (x in p and x in t) = L.member_inter_iff
                            q: x in p and x in t = by(blast, mi, xp0)
                            pr2: x in p and p in I = auto
                            w3: any(x in c and c in I for c in subsets) = by(witness=p)
                            xI: x in Union(I) = L.member_Union
                    cI: s <= Union(I) = L.subset_def
                    fin: any(finite(J) and J <= I and s <= Union(J) for J in families) = L.compact_in_subcover(h2, oI, cI)
                    J, hJ = choose(fin)
                    fJ: finite(J) = auto
                    JI: J <= I = auto
                    sJ: s <= Union(J) = auto
                    tr = Fn["'a set", "'a set"](lambda p: p & t)
                    V = image(tr, J)
                    fV: finite(V) = L.finite_image
                    for w in subsets:
                        if w in V:
                            ex: any(w == tr(p) and p in J for p in subsets) = by(L.in_image, auto)
                            p, hp = choose(ex)
                            we: w == tr(p) = auto
                            pJ: p in J = auto
                            pI: p in I = by(L.subsetE, JI, pJ)
                            mI: (p in I) == (open_in(top, p) and any(v in W and v == p & t for v in subsets)) = L.member_collect
                            q: open_in(top, p) and any(v in W and v == p & t for v in subsets) = by(blast, mI, pI)
                            e4: any(v in W and v == p & t for v in subsets) = auto
                            v, hv = choose(e4)
                            tre: tr(p) == p & t = auto
                            vW: v in W = auto
                            ve: v == p & t = auto
                            wv: w == v = by((we, tre, ve))
                            wW: w in W = by(wv, vW)
                    VW: V <= W = L.subset_def
                    for x in points:
                        if x in s:
                            xs: x in s = auto
                            xu: x in Union(J) = by(L.subsetE, sJ, xs)
                            ex: any(x in p and p in J for p in subsets) = by(L.member_Union, xu)
                            p, hp = choose(ex)
                            pJ: p in J = auto
                            xp: x in p = auto
                            xt: x in t = by(L.subsetE, st, xs)
                            mi: (x in p & t) == (x in p and x in t) = L.member_inter_iff
                            xpt: x in p & t = by(blast, mi, xp, xt)
                            tre: tr(p) == p & t = auto
                            xtr: x in tr(p) = by(tre, xpt)
                            pr: tr(p) == tr(p) and p in J = auto
                            e5: any(tr(p) == tr(q) and q in J for q in subsets) = by(witness=p)
                            trV: tr(p) in V = L.in_image
                            pr2: x in tr(p) and tr(p) in V = auto
                            e6: any(x in c and c in V for c in subsets) = by(witness=tr(p))
                            xV: x in Union(V) = L.member_Union
                    sV: s <= Union(V) = L.subset_def
                    pr3: finite(V) and V <= W and s <= Union(V) = auto
                    ex7: any(finite(C) and C <= W and s <= Union(C) for C in families) = by(witness=V)
        al: all(implies(all(implies(u in W, open_in(S, u)) for u in subsets), implies(s <= Union(W), any(finite(V) and V <= W and s <= Union(V) for V in families))) for W in families) = auto
        r3: compact_in(S, s) = L.compact_in_intro(sS, al)
    return auto


@theorem(theory="spaces")
def compact_in_absolute(top: "'a topology", s: Set[a]):
    """A set is compact iff it lies in the space and is a compact space in its own right."""
    show(compact_in(top, s) == (s <= topspace(top) and compact_space(subtopology(top, s))))
    S = subtopology(top, s)
    ts: topspace(S) == topspace(top) & s = L.topspace_subtopology
    cs: compact_space(S) == compact_in(S, topspace(S)) = L.compact_space_def
    cst: compact_in(S, topspace(S)) == (compact_in(top, topspace(S)) and topspace(S) <= s) = L.compact_in_subtopology
    if compact_in(top, s):
        h: compact_in(top, s) = auto
        s1: s <= topspace(top) = L.compact_in_subset_topspace
        e: topspace(S) == s = by(blast, ts, s1)
        sr: s <= s = L.subset_refl
        c1: compact_in(top, topspace(S)) = by(e, h)
        c2: topspace(S) <= s = by(e, sr)
        both: compact_in(top, topspace(S)) and topspace(S) <= s = auto
        c3: compact_in(S, topspace(S)) = by(cst, both)
        c4: compact_space(S) = by(cs, c3)
        r: s <= topspace(top) and compact_space(S) = auto
    if s <= topspace(top) and compact_space(S):
        s1: s <= topspace(top) = auto
        cp: compact_space(S) = auto
        e: topspace(S) == s = by(blast, ts, s1)
        c3: compact_in(S, topspace(S)) = by(cs, cp)
        both: compact_in(top, topspace(S)) and topspace(S) <= s = by(cst, c3)
        c5: compact_in(top, topspace(S)) = auto
        r2: compact_in(top, s) = by(e, c5)
    return auto


@register_domain("nsets")
def _nsets(_compiler, _node):
    """``J in nsets``: the sets of natural numbers."""
    return Domain(setT(NatType))


@theorem(theory="spaces")
def compact_space_fip(top: "'a topology"):
    """A space is compact iff closed sets with the finite intersection property have a common point."""
    show(compact_space(top) == all(implies(all(implies(c in U, closed_in(top, c)) for c in subsets), implies(all(implies(finite(V) and V <= U, any(x in topspace(top) and all(implies(c in V, x in c) for c in subsets) for x in points)) for V in families), any(x in topspace(top) and all(implies(c in U, x in c) for c in subsets) for x in points))) for U in families))
    cs: compact_space(top) == compact_in(top, topspace(top)) = L.compact_space_def
    G = Fn["'a set", "'a set"](lambda c: diff(topspace(top), c))
    if compact_space(top):
        h: compact_in(top, topspace(top)) = by(cs, auto)
        for U in families:
            if all(implies(c in U, closed_in(top, c)) for c in subsets):
                if all(implies(finite(V) and V <= U, any(x in topspace(top) and all(implies(c in V, x in c) for c in subsets) for x in points)) for V in families):
                    cl: all(implies(c in U, closed_in(top, c)) for c in subsets) = auto
                    fip: all(implies(finite(V) and V <= U, any(x in topspace(top) and all(implies(c in V, x in c) for c in subsets) for x in points)) for V in families) = auto
                    if ~any(x in topspace(top) and all(implies(c in U, x in c) for c in subsets) for x in points):
                        no: ~any(x in topspace(top) and all(implies(c in U, x in c) for c in subsets) for x in points) = auto
                        for c in subsets:
                            if c in U:
                                cc: closed_in(top, c) = cl(c)
                                cd: c <= topspace(top) and open_in(top, diff(topspace(top), c)) = by(L.closed_in_def, cc)
                                o: open_in(top, diff(topspace(top), c)) = auto
                                e: G(c) == diff(topspace(top), c) = auto
                                o2: open_in(top, G(c)) = by(e, o)
                        oG: all(implies(c in U, open_in(top, G(c))) for c in subsets) = auto
                        for x in points:
                            if x in topspace(top):
                                xt: x in topspace(top) = auto
                                ex: any(c in U and ~(x in c) for c in subsets) = by(blast, no, xt)
                                c, hc = choose(ex)
                                cU: c in U = auto
                                nx: ~(x in c) = auto
                                md: (x in diff(topspace(top), c)) == (x in topspace(top) and ~(x in c)) = L.member_diff
                                e: G(c) == diff(topspace(top), c) = auto
                                xg0: x in diff(topspace(top), c) = by(blast, md, xt, nx)
                                xg: x in G(c) = by(e, xg0)
                                pr: c in U and x in G(c) = auto
                                w: any(d in U and x in G(d) for d in subsets) = by(witness=c)
                        cov: all(implies(x in topspace(top), any(d in U and x in G(d) for d in subsets)) for x in points) = auto
                        fin: any(finite(J) and J <= U and all(implies(x in topspace(top), any(d in J and x in G(d) for d in subsets)) for x in points) for J in families) = L.compact_in_indexed_cover(h, oG, cov)
                        J, hJ = choose(fin)
                        fJ: finite(J) and J <= U = auto
                        cJ: all(implies(x in topspace(top), any(d in J and x in G(d) for d in subsets)) for x in points) = auto
                        ex2: any(x in topspace(top) and all(implies(c in J, x in c) for c in subsets) for x in points) = fip(J)
                        x, hx = choose(ex2)
                        xt: x in topspace(top) = auto
                        xa: all(implies(c in J, x in c) for c in subsets) = auto
                        e1: any(d in J and x in G(d) for d in subsets) = cJ(x)
                        d, hd = choose(e1)
                        dJ: d in J = auto
                        xg: x in G(d) = auto
                        xd: x in d = xa(d)
                        e: G(d) == diff(topspace(top), d) = auto
                        xg0: x in diff(topspace(top), d) = by(e, xg)
                        md: (x in diff(topspace(top), d)) == (x in topspace(top) and ~(x in d)) = L.member_diff
                        fls: False = by(blast, md, xg0, xd)
                    goal: any(x in topspace(top) and all(implies(c in U, x in c) for c in subsets) for x in points) = auto
        fwd: all(implies(all(implies(c in U, closed_in(top, c)) for c in subsets), implies(all(implies(finite(V) and V <= U, any(x in topspace(top) and all(implies(c in V, x in c) for c in subsets) for x in points)) for V in families), any(x in topspace(top) and all(implies(c in U, x in c) for c in subsets) for x in points))) for U in families) = auto
    if all(implies(all(implies(c in U, closed_in(top, c)) for c in subsets), implies(all(implies(finite(V) and V <= U, any(x in topspace(top) and all(implies(c in V, x in c) for c in subsets) for x in points)) for V in families), any(x in topspace(top) and all(implies(c in U, x in c) for c in subsets) for x in points))) for U in families):
        h2: all(implies(all(implies(c in U, closed_in(top, c)) for c in subsets), implies(all(implies(finite(V) and V <= U, any(x in topspace(top) and all(implies(c in V, x in c) for c in subsets) for x in points)) for V in families), any(x in topspace(top) and all(implies(c in U, x in c) for c in subsets) for x in points))) for U in families) = auto
        sr: topspace(top) <= topspace(top) = L.subset_refl
        for W in families:
            if all(implies(u in W, open_in(top, u)) for u in subsets):
                if topspace(top) <= Union(W):
                    wo: all(implies(u in W, open_in(top, u)) for u in subsets) = auto
                    cv: topspace(top) <= Union(W) = auto
                    if ~any(finite(V) and V <= W and topspace(top) <= Union(V) for V in families):
                        no: ~any(finite(V) and V <= W and topspace(top) <= Union(V) for V in families) = auto
                        U = image(G, W)
                        for c in subsets:
                            if c in U:
                                cin: c in U = auto
                                ex: any(c == G(w) and w in W for w in subsets) = by(L.in_image, cin)
                                w, hw = choose(ex)
                                ce: c == G(w) = auto
                                wW: w in W = auto
                                ow: open_in(top, w) = wo(w)
                                ct: closed_in(top, topspace(top)) = L.closed_in_topspace
                                cd: closed_in(top, diff(topspace(top), w)) = L.closed_in_diff
                                e: G(w) == diff(topspace(top), w) = auto
                                c1: closed_in(top, G(w)) = by(e, cd)
                                c2: closed_in(top, c) = by(ce, c1)
                        cU: all(implies(c in U, closed_in(top, c)) for c in subsets) = auto
                        for V in families:
                            if finite(V) and V <= U:
                                fV: finite(V) = auto
                                VU: V <= U = auto
                                ex2: any(finite(J) and J <= W and V <= image(G, J) for J in families) = L.spaces_finite_subset_image(fV, VU)
                                J, hJ = choose(ex2)
                                fJ: finite(J) = auto
                                JW: J <= W = auto
                                VJ: V <= image(G, J) = auto
                                if ~any(x in topspace(top) and all(implies(c in V, x in c) for c in subsets) for x in points):
                                    nx: ~any(x in topspace(top) and all(implies(c in V, x in c) for c in subsets) for x in points) = auto
                                    for x in points:
                                        if x in topspace(top):
                                            xt: x in topspace(top) = auto
                                            ex3: any(c in V and ~(x in c) for c in subsets) = by(blast, nx, xt)
                                            c, hc = choose(ex3)
                                            cV: c in V = auto
                                            nxc: ~(x in c) = auto
                                            cJ2: c in image(G, J) = by(L.subsetE, VJ, cV)
                                            ex4: any(c == G(j) and j in J for j in subsets) = by(L.in_image, cJ2)
                                            j, hj = choose(ex4)
                                            ce: c == G(j) = auto
                                            jJ: j in J = auto
                                            e: G(j) == diff(topspace(top), j) = auto
                                            md: (x in diff(topspace(top), j)) == (x in topspace(top) and ~(x in j)) = L.member_diff
                                            nx2: ~(x in G(j)) = by(ce, nxc)
                                            nx3: ~(x in diff(topspace(top), j)) = by(e, nx2)
                                            xj: x in j = by(blast, md, nx3, xt)
                                            pr: x in j and j in J = auto
                                            w5: any(x in d and d in J for d in subsets) = by(witness=j)
                                            xU: x in Union(J) = L.member_Union
                                    cJ3: topspace(top) <= Union(J) = L.subset_def
                                    pr2: finite(J) and J <= W and topspace(top) <= Union(J) = auto
                                    ex5: any(finite(C) and C <= W and topspace(top) <= Union(C) for C in families) = by(witness=J)
                                    fl: False = auto
                                q: any(x in topspace(top) and all(implies(c in V, x in c) for c in subsets) for x in points) = auto
                        fipU: all(implies(finite(V) and V <= U, any(x in topspace(top) and all(implies(c in V, x in c) for c in subsets) for x in points)) for V in families) = auto
                        ex6: any(x in topspace(top) and all(implies(c in U, x in c) for c in subsets) for x in points) = by(h2, cU, fipU)
                        x, hx = choose(ex6)
                        xt: x in topspace(top) = auto
                        xa: all(implies(c in U, x in c) for c in subsets) = auto
                        xu: x in Union(W) = by(L.subsetE, cv, xt)
                        ex7: any(x in w and w in W for w in subsets) = by(L.member_Union, xu)
                        w, hw = choose(ex7)
                        xw: x in w = auto
                        wW: w in W = auto
                        pr3: G(w) == G(w) and w in W = auto
                        w8: any(G(w) == G(v) and v in W for v in subsets) = by(witness=w)
                        gU: G(w) in U = L.in_image
                        xg: x in G(w) = xa(G(w))
                        e: G(w) == diff(topspace(top), w) = auto
                        xg0: x in diff(topspace(top), w) = by(e, xg)
                        md: (x in diff(topspace(top), w)) == (x in topspace(top) and ~(x in w)) = L.member_diff
                        fls: False = by(blast, md, xg0, xw)
                    goal: any(finite(V) and V <= W and topspace(top) <= Union(V) for V in families) = auto
        al: all(implies(all(implies(u in W, open_in(top, u)) for u in subsets), implies(topspace(top) <= Union(W), any(finite(V) and V <= W and topspace(top) <= Union(V) for V in families))) for W in families) = auto
        ci: compact_in(top, topspace(top)) = L.compact_in_intro(sr, al)
        bwd: compact_space(top) = by(cs, ci)
    return auto


@theorem(theory="spaces")
def spaces_decreasing(c: Fn[nat, Set[a]], n: nat, m: nat):
    """A decreasing sequence of sets is decreasing between any two indices."""
    given(h=all(c(k + 1) <= c(k) for k in nat), le=n <= m)
    show(c(m) <= c(n))
    z: n + 0 == n = auto
    base: c(n + 0) <= c(n) = by(z, L.subset_refl)
    for k in nat:
        if c(n + k) <= c(n):
            ih: c(n + k) <= c(n) = auto
            s1: c(n + k + 1) <= c(n + k) = h(n + k)
            s2: c(n + k + 1) <= c(n) = L.subset_trans
            e: n + Suc(k) == n + k + 1 = by(linarith)
            s3: c(n + Suc(k)) <= c(n) = by(e, s2)
    ind: c(n + (m - n)) <= c(n) = L.nat_induct(base, P=lambda k: c(n + k) <= c(n))
    back: n + (m - n) == m = by(linarith, le)
    return by(back, ind)


@theorem(theory="spaces")
def compact_space_nested(top: "'a topology", c: Fn[nat, Set[a]]):
    """A decreasing sequence of nonempty closed sets in a compact space has a common point."""
    given(h=compact_space(top), hc=all(closed_in(top, c(n)) and ~(c(n) == Set[a]()) and c(n + 1) <= c(n) for n in nat))
    show(any(x in topspace(top) and all(x in c(n) for n in nat) for x in points))
    cl: all(closed_in(top, c(n)) for n in nat) = by(blast, hc)
    ne: all(~(c(n) == Set[a]()) for n in nat) = by(blast, hc)
    dec: all(c(n + 1) <= c(n) for n in nat) = by(blast, hc)
    fip: compact_space(top) == all(implies(all(implies(d in U, closed_in(top, d)) for d in subsets), implies(all(implies(finite(V) and V <= U, any(x in topspace(top) and all(implies(d in V, x in d) for d in subsets) for x in points)) for V in families), any(x in topspace(top) and all(implies(d in U, x in d) for d in subsets) for x in points))) for U in families) = L.compact_space_fip
    hf: all(implies(all(implies(d in U, closed_in(top, d)) for d in subsets), implies(all(implies(finite(V) and V <= U, any(x in topspace(top) and all(implies(d in V, x in d) for d in subsets) for x in points)) for V in families), any(x in topspace(top) and all(implies(d in U, x in d) for d in subsets) for x in points))) for U in families) = by(fip, h)
    U = image(c, Set[nat].univ)
    for d in subsets:
        if d in U:
            ex: any(d == c(n) and n in Set[nat].univ for n in nat) = by(L.in_image, auto)
            n, hn = choose(ex)
            de: d == c(n) = auto
            cn: closed_in(top, c(n)) = cl(n)
            q: closed_in(top, d) = by(de, cn)
    cU: all(implies(d in U, closed_in(top, d)) for d in subsets) = auto
    for V in families:
        if finite(V) and V <= U:
            fV: finite(V) = auto
            VU: V <= U = auto
            ex2: any(finite(J) and J <= Set[nat].univ and V <= image(c, J) for J in nsets) = L.spaces_finite_subset_image(fV, VU)
            J, hJ = choose(ex2)
            fJ: finite(J) = auto
            VJ: V <= image(c, J) = auto
            bnd: any(all(implies(j in J, j <= N) for j in nat) for N in nat) = by(L.nat_finite, fJ)
            N, hN = choose(bnd)
            nz: ~(c(N) == Set[a]()) = ne(N)
            if ~any(x in c(N) for x in points):
                nn: ~any(x in c(N) for x in points) = auto
                for x in points:
                    n1: ~(x in c(N)) = by(blast, nn)
                    n2: ~(x in Set[a]()) = L.member_empty
                    iff: (x in c(N)) == (x in Set[a]()) = by(blast, n1, n2)
                ce: c(N) == Set[a]() = L.member_ext
                fl: False = auto
            some: any(x in c(N) for x in points) = auto
            x, hx = choose(some)
            cn: closed_in(top, c(N)) = cl(N)
            cs: c(N) <= topspace(top) = L.closed_in_subset
            xt: x in topspace(top) = by(L.subsetE, cs, hx)
            for d in subsets:
                if d in V:
                    dV: d in V = auto
                    dJ: d in image(c, J) = by(L.subsetE, VJ, dV)
                    ex3: any(d == c(j) and j in J for j in nat) = by(L.in_image, dJ)
                    j, hj = choose(ex3)
                    de: d == c(j) = auto
                    jJ: j in J = auto
                    le: j <= N = hN(j)
                    sub: c(N) <= c(j) = L.spaces_decreasing
                    xj: x in c(j) = by(L.subsetE, sub, hx)
                    xd: x in d = by(de, xj)
            aV: all(implies(d in V, x in d) for d in subsets) = auto
            pr: x in topspace(top) and all(implies(d in V, x in d) for d in subsets) = auto
            w: any(y in topspace(top) and all(implies(d in V, y in d) for d in subsets) for y in points) = by(witness=x)
    fin: all(implies(finite(V) and V <= U, any(x in topspace(top) and all(implies(d in V, x in d) for d in subsets) for x in points)) for V in families) = auto
    ex4: any(x in topspace(top) and all(implies(d in U, x in d) for d in subsets) for x in points) = by(hf, cU, fin)
    x, hx = choose(ex4)
    xt: x in topspace(top) = auto
    xa: all(implies(d in U, x in d) for d in subsets) = auto
    for n in nat:
        u1: n in Set[nat].univ = L.member_univ
        pr: c(n) == c(n) and n in Set[nat].univ = auto
        w1: any(c(n) == c(m) and m in Set[nat].univ for m in nat) = by(witness=n)
        cnU: c(n) in U = L.in_image
        r: x in c(n) = xa(c(n))
    al: all(x in c(n) for n in nat) = auto
    pr2: x in topspace(top) and all(x in c(n) for n in nat) = auto
    return by(witness=x)


@theorem(theory="spaces")
def compact_in_nested(top: "'a topology", c: Fn[nat, Set[a]]):
    """A decreasing sequence of nonempty closed sets inside a compact set has a common point."""
    given(h=hausdorff_space(top), hc=all(compact_in(top, c(n)) and ~(c(n) == Set[a]()) and c(n + 1) <= c(n) for n in nat))
    show(any(all(x in c(n) for n in nat) for x in points))
    cp: all(compact_in(top, c(n)) for n in nat) = by(blast, hc)
    ne: all(~(c(n) == Set[a]()) for n in nat) = by(blast, hc)
    dec: all(c(n + 1) <= c(n) for n in nat) = by(blast, hc)
    S = subtopology(top, c(0))
    c0: compact_in(top, c(0)) = cp(0)
    ab: compact_in(top, c(0)) == (c(0) <= topspace(top) and compact_space(subtopology(top, c(0)))) = L.compact_in_absolute
    both: c(0) <= topspace(top) and compact_space(S) = by(ab, c0)
    cS: compact_space(S) = auto
    for n in nat:
        cn: compact_in(top, c(n)) = cp(n)
        cl: closed_in(top, c(n)) = L.closed_in_compact
        z: 0 <= n = auto
        sub: c(n) <= c(0) = L.spaces_decreasing
        e: c(n) == c(n) & c(0) = by(blast, sub)
        pr: closed_in(top, c(n)) and c(n) == c(n) & c(0) = auto
        ex: any(closed_in(top, d) and c(n) == d & c(0) for d in subsets) = by(witness=c(n))
        r: closed_in(S, c(n)) = by(L.closed_in_subtopology, ex)
    al: all(closed_in(S, c(n)) and ~(c(n) == Set[a]()) and c(n + 1) <= c(n) for n in nat) = by(blast, r, ne, dec)
    ex2: any(x in topspace(S) and all(x in c(n) for n in nat) for x in points) = L.compact_space_nested(cS, al)
    x, hx = choose(ex2)
    q: all(x in c(n) for n in nat) = auto
    return by(witness=x)


@theorem(theory="spaces")
def hausdorff_space_euclideanreal():
    """The real line is Hausdorff."""
    show(hausdorff_space(euclideanreal))
    h: hausdorff_space(mtopology(real_euclidean_metric)) = L.hausdorff_space_mtopology
    e: mtopology(real_euclidean_metric) == euclideanreal = L.mtopology_real_euclidean_metric
    return by(e, h)


@theorem(theory="spaces")
def compact_in_euclideanreal_interval(u: real, v: real):
    """A closed bounded interval is compact."""
    show(compact_in(euclideanreal, {p for p in real if u <= p and p <= v}))
    K = {p for p in real if u <= p and p <= v}
    te: topspace(euclideanreal) == Set[real].univ = L.topspace_euclideanreal
    for y in real:
        if y in K:
            uu: y in Set[real].univ = L.member_univ
            r: y in topspace(euclideanreal) = by(te, uu)
    sub: K <= topspace(euclideanreal) = L.subset_def
    for W in rfamilies:
        if all(implies(w in W, open_in(euclideanreal, w)) for w in rsubsets):
            if K <= Union(W):
                wo: all(implies(w in W, open_in(euclideanreal, w)) for w in rsubsets) = auto
                cv: K <= Union(W) = auto
                if ~any(finite(V) and V <= W and K <= Union(V) for V in rfamilies):
                    no: ~any(finite(V) and V <= W and K <= Union(V) for V in rfamilies) = auto
                    if ~(u <= v):
                        f0: finite(Set[Set[real]]()) = L.finite_empty
                        s0: Set[Set[real]]() <= W = L.subset_empty
                        for y in real:
                            if y in K:
                                mk: (y in K) == (u <= y and y <= v) = L.member_collect
                                yin: y in K = auto
                                yy: u <= y and y <= v = by(blast, mk, yin)
                                a1: u <= y = auto
                                a2: y <= v = auto
                                nv0: ~(u <= v) = auto
                                fl: False = by(linarith, a1, a2, nv0)
                                yu0: y in Union(Set[Set[real]]()) = auto
                        s1: K <= Union(Set[Set[real]]()) = L.subset_def
                        pr: finite(Set[Set[real]]()) and Set[Set[real]]() <= W and K <= Union(Set[Set[real]]()) = auto
                        w0: any(finite(V) and V <= W and K <= Union(V) for V in rfamilies) = by(witness=Set[Set[real]]())
                        fl: False = auto
                    uv: u <= v = auto
                    G = {x for x in real if u <= x and x <= v and any(finite(V) and V <= W and {p for p in real if u <= p and p <= x} <= Union(V) for V in rfamilies)}
                    for x in real:
                        mg: (x in G) == (u <= x and x <= v and any(finite(V) and V <= W and {p for p in real if u <= p and p <= x} <= Union(V) for V in rfamilies)) = L.member_collect
                    # the step: from a point of G near s and an open set of W around s
                    for t in real:
                        if u <= t and t <= v:
                            for g in real:
                                if g in G:
                                    for U in rsubsets:
                                        if U in W:
                                            if all(implies(g <= y and y <= t, y in U) for y in real):
                                                mg: (g in G) == (u <= g and g <= v and any(finite(V) and V <= W and {p for p in real if u <= p and p <= g} <= Union(V) for V in rfamilies)) = L.member_collect
                                                gg: g in G = auto
                                                q: u <= g and g <= v and any(finite(V) and V <= W and {p for p in real if u <= p and p <= g} <= Union(V) for V in rfamilies) = by(blast, mg, gg)
                                                ug: u <= g = auto
                                                ex: any(finite(V) and V <= W and {p for p in real if u <= p and p <= g} <= Union(V) for V in rfamilies) = auto
                                                V, hV = choose(ex)
                                                fV: finite(V) = auto
                                                VW: V <= W = auto
                                                cg: {p for p in real if u <= p and p <= g} <= Union(V) = auto
                                                V2 = insert(U, V)
                                                f2: finite(V2) = L.finite_insert
                                                uW: U in W = auto
                                                for w in rsubsets:
                                                    if w in V2:
                                                        mi: (w in insert(U, V)) == (w == U or w in V) = L.member_insert
                                                        win: w in V2 = auto
                                                        either: w == U or w in V = by(blast, mi, win)
                                                        if w == U:
                                                            we: w == U = auto
                                                            p1: w in W = by(we, uW)
                                                        if w in V:
                                                            p2: w in W = by(L.subsetE, VW)
                                                        p: w in W = auto
                                                V2W: V2 <= W = L.subset_def
                                                near: all(implies(g <= y and y <= t, y in U) for y in real) = auto
                                                for y in real:
                                                    if y in {p for p in real if u <= p and p <= t}:
                                                        my: (y in {p for p in real if u <= p and p <= t}) == (u <= y and y <= t) = L.member_collect
                                                        yin: y in {p for p in real if u <= p and p <= t} = auto
                                                        yy: u <= y and y <= t = by(blast, my, yin)
                                                        uy: u <= y = auto
                                                        yt: y <= t = auto
                                                        if y <= g:
                                                            yg: y <= g = auto
                                                            mz: (y in {p for p in real if u <= p and p <= g}) == (u <= y and y <= g) = L.member_collect
                                                            y1: y in {p for p in real if u <= p and p <= g} = by(blast, mz, uy, yg)
                                                            y2: y in Union(V) = by(L.subsetE, cg, y1)
                                                            ex2: any(y in c and c in V for c in rsubsets) = by(L.member_Union, y2)
                                                            c, hc = choose(ex2)
                                                            mi: (c in insert(U, V)) == (c == U or c in V) = L.member_insert
                                                            cv2: c in V2 = by(blast, mi, hc)
                                                            pr: y in c and c in V2 = auto
                                                            w1: any(y in d and d in V2 for d in rsubsets) = by(witness=c)
                                                            r1: y in Union(V2) = L.member_Union
                                                        if ~(y <= g):
                                                            gy: g <= y = linarith
                                                            both: g <= y and y <= t = auto
                                                            yU: y in U = near(y)
                                                            mi: (U in insert(U, V)) == (U == U or U in V) = L.member_insert
                                                            uV2: U in V2 = auto
                                                            pr2: y in U and U in V2 = auto
                                                            w2: any(y in d and d in V2 for d in rsubsets) = by(witness=U)
                                                            r2: y in Union(V2) = L.member_Union
                                                        r: y in Union(V2) = auto
                                                c2: {p for p in real if u <= p and p <= t} <= Union(V2) = L.subset_def
                                                pr3: finite(V2) and V2 <= W and {p for p in real if u <= p and p <= t} <= Union(V2) = auto
                                                w3: any(finite(C) and C <= W and {p for p in real if u <= p and p <= t} <= Union(C) for C in rfamilies) = by(witness=V2)
                                                mt: (t in G) == (u <= t and t <= v and any(finite(C) and C <= W and {p for p in real if u <= p and p <= t} <= Union(C) for C in rfamilies)) = L.member_collect
                                                pr4: u <= t and t <= v and any(finite(C) and C <= W and {p for p in real if u <= p and p <= t} <= Union(C) for C in rfamilies) = auto
                                                tG: t in G = by(blast, mt, pr4)
                    step: all(implies(u <= t and t <= v, all(implies(g in G, all(implies(U in W, implies(all(implies(g <= y and y <= t, y in U) for y in real), t in G)) for U in rsubsets)) for g in real)) for t in real) = auto
                    mk_u: (u in K) == (u <= u and u <= v) = L.member_collect
                    uu0: u <= u = linarith
                    uk: u in K = by(blast, mk_u, uv, uu0)
                    uU: u in Union(W) = by(L.subsetE, cv, uk)
                    exu: any(u in w and w in W for w in rsubsets) = by(L.member_Union, uU)
                    U0, hU0 = choose(exu)
                    emptyV: finite(Set[Set[real]]()) = L.finite_empty
                    f0: finite(Set[Set[real]]()) = L.finite_empty
                    f1: finite(insert(U0, Set[Set[real]]())) = L.finite_insert
                    for w in rsubsets:
                        if w in insert(U0, Set[Set[real]]()):
                            mi: (w in insert(U0, Set[Set[real]]())) == (w == U0 or w in Set[Set[real]]()) = L.member_insert
                            ne0: ~(w in Set[Set[real]]()) = L.member_empty
                            win: w in insert(U0, Set[Set[real]]()) = auto
                            we: w == U0 = by(blast, mi, ne0, win)
                            u0W: U0 in W = auto
                            p: w in W = by(we, u0W)
                    s1: insert(U0, Set[Set[real]]()) <= W = L.subset_def
                    for y in real:
                        if y in {p for p in real if u <= p and p <= u}:
                            my: (y in {p for p in real if u <= p and p <= u}) == (u <= y and y <= u) = L.member_collect
                            yin: y in {p for p in real if u <= p and p <= u} = auto
                            yy: u <= y and y <= u = by(blast, my, yin)
                            a1: u <= y = auto
                            a2: y <= u = auto
                            ye: y == u = linarith
                            u0: u in U0 = auto
                            y0: y in U0 = by(ye, u0)
                            mi: (U0 in insert(U0, Set[Set[real]]())) == (U0 == U0 or U0 in Set[Set[real]]()) = L.member_insert
                            in0: U0 in insert(U0, Set[Set[real]]()) = auto
                            pr: y in U0 and U0 in insert(U0, Set[Set[real]]()) = auto
                            w1: any(y in d and d in insert(U0, Set[Set[real]]()) for d in rsubsets) = by(witness=U0)
                            r: y in Union(insert(U0, Set[Set[real]]())) = L.member_Union
                    c0: {p for p in real if u <= p and p <= u} <= Union(insert(U0, Set[Set[real]]())) = L.subset_def
                    pr5: finite(insert(U0, Set[Set[real]]())) and insert(U0, Set[Set[real]]()) <= W and {p for p in real if u <= p and p <= u} <= Union(insert(U0, Set[Set[real]]())) = auto
                    w4: any(finite(C) and C <= W and {p for p in real if u <= p and p <= u} <= Union(C) for C in rfamilies) = by(witness=insert(U0, Set[Set[real]]()))
                    mu: (u in G) == (u <= u and u <= v and any(finite(C) and C <= W and {p for p in real if u <= p and p <= u} <= Union(C) for C in rfamilies)) = L.member_collect
                    uu: u <= u = linarith
                    uG: u in G = by(blast, mu, uu, uv, w4)
                    if G == Set[real]():
                        ge: G == Set[real]() = auto
                        ue0: u in Set[real]() = by(ge, uG)
                        no0: ~(u in Set[real]()) = L.member_empty
                        fl: False = auto
                    gne: ~(G == Set[real]()) = auto
                    for x in real:
                        if x in G:
                            mg: (x in G) == (u <= x and x <= v and any(finite(C) and C <= W and {p for p in real if u <= p and p <= x} <= Union(C) for C in rfamilies)) = L.member_collect
                            xin: x in G = auto
                            q: x <= v = by(blast, mg, xin)
                    ub: all(implies(x in G, x <= v) for x in real) = auto
                    bdd: any(all(implies(x in G, x <= b) for x in real) for b in real) = by(witness=v)
                    sp: all(implies(x in G, x <= sup(G)) for x in real) and all(implies(all(implies(x in G, x <= b) for x in real), sup(G) <= b) for b in real) = L.sup
                    s_ub: all(implies(x in G, x <= sup(G)) for x in real) = auto
                    s_least: all(implies(all(implies(x in G, x <= b) for x in real), sup(G) <= b) for b in real) = auto
                    s = sup(G)
                    su: u <= s = s_ub(u)
                    sv: s <= v = s_least(v)
                    mks: (s in K) == (u <= s and s <= v) = L.member_collect
                    sk: s in K = by(blast, mks, su, sv)
                    sU: s in Union(W) = by(L.subsetE, cv, sk)
                    exs: any(s in w and w in W for w in rsubsets) = by(L.member_Union, sU)
                    U, hU = choose(exs)
                    sinU: s in U = auto
                    uW: U in W = auto
                    ou: open_in(euclideanreal, U) = wo(U)
                    ro: real_open(U) = by(L.open_in_euclideanreal, ou)
                    ro2: all(implies(y in U, any(0 < e and all(implies(abs(z - y) < e, z in U) for z in real) for e in real)) for y in real) = by(L.real_open_def, ro)
                    exe: any(0 < e and all(implies(abs(z - s) < e, z in U) for z in real) for e in real) = ro2(s)
                    e, he = choose(exe)
                    ep: 0 < e = auto
                    ball: all(implies(abs(z - s) < e, z in U) for z in real) = auto
                    lt: s - e < s = linarith
                    app: any(x in G and s - e < x for x in real) = L.sup_approach
                    g, hg = choose(app)
                    gG: g in G = auto
                    gl: s - e < g = auto
                    t = min(v, s + e / 2)
                    vv: v <= v = linarith
                    mv1: (min(v, s + e / 2) <= v) == (v <= v or s + e / 2 <= v) = L.real_min_le
                    tv: t <= v = by(blast, mv1, vv)
                    mn: (u <= min(v, s + e / 2)) == (u <= v and u <= s + e / 2) = L.real_le_min
                    ue: u <= s + e / 2 = linarith
                    bb: u <= v and u <= s + e / 2 = auto
                    ut: u <= t = by(mn, bb)
                    hh: s + e / 2 <= s + e / 2 = linarith
                    mv2: (min(v, s + e / 2) <= s + e / 2) == (v <= s + e / 2 or s + e / 2 <= s + e / 2) = L.real_min_le
                    t2: t <= s + e / 2 = by(blast, mv2, hh)
                    for y in real:
                        if g <= y and y <= t:
                            y1: g <= y = auto
                            y2: y <= t = auto
                            d1: y - s < e = linarith
                            d2: -e < y - s = linarith
                            both: -e < y - s and y - s < e = auto
                            ab: abs(y - s) < e = by(L.real_abs_lt, both)
                            r: y in U = ball(y)
                    nr: all(implies(g <= y and y <= t, y in U) for y in real) = auto
                    utv: u <= t and t <= v = auto
                    st1: all(implies(g2 in G, all(implies(U2 in W, implies(all(implies(g2 <= y and y <= t, y in U2) for y in real), t in G)) for U2 in rsubsets)) for g2 in real) = by(step, utv)
                    st2: all(implies(U2 in W, implies(all(implies(g <= y and y <= t, y in U2) for y in real), t in G)) for U2 in rsubsets) = by(st1, gG)
                    tG: t in G = by(st2, uW, nr)
                    ts: t <= s = s_ub(t)
                    if t == v:
                        te2: t == v = auto
                        vG: v in G = by(te2, tG)
                        mv: (v in G) == (u <= v and v <= v and any(finite(C) and C <= W and {p for p in real if u <= p and p <= v} <= Union(C) for C in rfamilies)) = L.member_collect
                        q: any(finite(C) and C <= W and K <= Union(C) for C in rfamilies) = by(blast, mv, vG)
                        fl: False = by(blast, no, q)
                    if ~(t == v):
                        tne: ~(t == v) = auto
                        if v <= s + e / 2:
                            vle: v <= s + e / 2 = auto
                            mn2: (v <= min(v, s + e / 2)) == (v <= v and v <= s + e / 2) = L.real_le_min
                            b2: v <= v and v <= s + e / 2 = auto
                            vt: v <= t = by(mn2, b2)
                            te4: t == v = by(linarith, vt, tv)
                            fl: False = auto
                        nv: ~(v <= s + e / 2) = auto
                        hv: s + e / 2 <= v = by(linarith, nv)
                        hh2: s + e / 2 <= s + e / 2 = linarith
                        mn3: (s + e / 2 <= min(v, s + e / 2)) == (s + e / 2 <= v and s + e / 2 <= s + e / 2) = L.real_le_min
                        b3: s + e / 2 <= v and s + e / 2 <= s + e / 2 = auto
                        low: s + e / 2 <= t = by(mn3, b3)
                        fl2: False = by(linarith, low, ts, ep)
                    fl3: False = auto
                goal: any(finite(V) and V <= W and K <= Union(V) for V in rfamilies) = auto
    al: all(implies(all(implies(w in W, open_in(euclideanreal, w)) for w in rsubsets), implies(K <= Union(W), any(finite(V) and V <= W and K <= Union(V) for V in rfamilies))) for W in rfamilies) = auto
    return L.compact_in_intro


@register_domain("rfamilies")
def _rfamilies(_compiler, _node):
    """``k in rfamilies``: the sets of sets of reals."""
    return Domain(setT(setT(RealType)))


# Compactness: attained bounds, the compact subsets of the line, products.

@theorem(theory="spaces")
def spaces_finite_attains(f: "'a ⇒ real", J: Set[a]):
    """A real function attains its maximum on a finite nonempty set."""
    given(fj=finite(J), ne=~(J == Set[a]()))
    show(any(m in J and all(implies(j in J, f(j) <= f(m)) for j in points) for m in points))
    A = image(f, J)
    fa: finite(A) = L.finite_image
    if ~any(x in J for x in points):
        nn: ~any(x in J for x in points) = auto
        for x in points:
            n1: ~(x in J) = by(blast, nn)
            n2: ~(x in Set[a]()) = L.member_empty
            iff: (x in J) == (x in Set[a]()) = by(blast, n1, n2)
        ce: J == Set[a]() = L.member_ext
        fl: False = auto
    ex: any(x in J for x in points) = auto
    x, hx = choose(ex)
    mx0: (f(x) in A) == any(f(x) == f(w) and w in J for w in points) = L.in_image
    wx: any(f(x) == f(w) and w in J for w in points) = by(blast, hx)
    fx: f(x) in A = by(mx0, wx)
    if A == Set[real]():
        ae: A == Set[real]() = auto
        e1: f(x) in Set[real]() = by(ae, fx)
        e2: ~(f(x) in Set[real]()) = L.member_empty
        fl: False = auto
    ane: ~(A == Set[real]()) = auto
    sp: sup(A) in A and all(implies(y in A, y <= sup(A)) for y in real) = by(L.sup_finite, fa, ane)
    sa: sup(A) in A = auto
    ub: all(implies(y in A, y <= sup(A)) for y in real) = auto
    em: any(sup(A) == f(m) and m in J for m in points) = by(L.in_image, sa)
    m, hm = choose(em)
    se: sup(A) == f(m) = auto
    mJ: m in J = auto
    for j in points:
        if j in J:
            jj: j in J = auto
            mj0: (f(j) in A) == any(f(j) == f(w) and w in J for w in points) = L.in_image
            wj: any(f(j) == f(w) and w in J for w in points) = by(blast, jj)
            fj2: f(j) in A = by(mj0, wj)
            l1: f(j) <= sup(A) = ub(f(j))
            l2: f(j) <= f(m) = by(se, l1)
    r: all(implies(j in J, f(j) <= f(m)) for j in points) = auto
    return by(blast, mJ, r)


@theorem(theory="spaces")
def compact_in_attains_sup(top: "'a topology", f: "'a ⇒ real", s: Set[a]):
    """A continuous real function attains its supremum on a nonempty compact set."""
    given(hf=continuous_map(top, euclideanreal, f), hs=compact_in(top, s), ne=~(s == Set[a]()))
    show(any(x in s and all(implies(y in s, f(y) <= f(x)) for y in points) for x in points))
    s1: s <= topspace(top) = L.compact_in_subset_topspace
    if ~any(x in s and all(implies(y in s, f(y) <= f(x)) for y in points) for x in points):
        no: ~any(x in s and all(implies(y in s, f(y) <= f(x)) for y in points) for x in points) = auto
        g = Fn[a, "'a set"](lambda x: {z for z in points if z in topspace(top) and f(z) < f(x)})
        for x in points:
            if x in s:
                U = {y for y in real if y < f(x)}
                oU: open_in(euclideanreal, U) = by(L.open_in_euclideanreal, L.real_open_halfspace_lt)
                op: open_in(top, {z for z in points if z in topspace(top) and f(z) in U}) = by(L.continuous_map_open_preimage, hf, oU)
                for z in points:
                    m1: (z in {z for z in points if z in topspace(top) and f(z) in U}) == (z in topspace(top) and f(z) in U) = L.member_collect
                    m2: (f(z) in U) == (f(z) < f(x)) = L.member_collect
                    m3: (z in g(x)) == (z in topspace(top) and f(z) < f(x)) = L.member_collect
                    iff: (z in g(x)) == (z in {z for z in points if z in topspace(top) and f(z) in U}) = by(blast, m1, m2, m3)
                eq: g(x) == {z for z in points if z in topspace(top) and f(z) in U} = L.member_ext
                og: open_in(top, g(x)) = by(eq, op)
        ho: all(implies(x in s, open_in(top, g(x))) for x in points) = auto
        for z in points:
            if z in s:
                zs: z in s = auto
                zt: z in topspace(top) = by(L.subsetE, s1, zs)
                nz: ~all(implies(y in s, f(y) <= f(z)) for y in points) = by(blast, no, zs)
                ey: any(y in s and ~(f(y) <= f(z)) for y in points) = by(blast, nz)
                y, hy = choose(ey)
                ys: y in s = auto
                nl: ~(f(y) <= f(z)) = auto
                lt: f(z) < f(y) = by(linarith, nl)
                m3: (z in g(y)) == (z in topspace(top) and f(z) < f(y)) = L.member_collect
                zg: z in g(y) = by(blast, m3, zt, lt)
                c1: any(i in s and z in g(i) for i in points) = by(blast, ys, zg)
        hc: all(implies(x in s, any(i in s and x in g(i) for i in points)) for x in points) = auto
        fin: any(finite(J) and J <= s and all(implies(x in s, any(i in J and x in g(i) for i in points)) for x in points) for J in subsets) = by(L.compact_in_indexed_cover, hs, ho, hc)
        J, hJ = choose(fin)
        fJ: finite(J) = auto
        Js: J <= s = auto
        cov: all(implies(x in s, any(i in J and x in g(i) for i in points)) for x in points) = auto
        if J == Set[a]():
            je: J == Set[a]() = auto
            if ~any(x in s for x in points):
                nn: ~any(x in s for x in points) = auto
                for x in points:
                    n1: ~(x in s) = by(blast, nn)
                    n2: ~(x in Set[a]()) = L.member_empty
                    iff: (x in s) == (x in Set[a]()) = by(blast, n1, n2)
                ce: s == Set[a]() = L.member_ext
                fl: False = auto
            ex: any(x in s for x in points) = auto
            x, hx = choose(ex)
            cx: any(i in J and x in g(i) for i in points) = by(cov, hx)
            i, hi = choose(cx)
            iJ: i in J = auto
            ie: i in Set[a]() = by(je, iJ)
            no2: ~(i in Set[a]()) = L.member_empty
            fl: False = auto
        jne: ~(J == Set[a]()) = auto
        mx: any(m in J and all(implies(j in J, f(j) <= f(m)) for j in points) for m in points) = by(L.spaces_finite_attains, fJ, jne)
        m, hm = choose(mx)
        mJ: m in J = auto
        top2: all(implies(j in J, f(j) <= f(m)) for j in points) = auto
        ms: m in s = by(L.subsetE, Js, mJ)
        cm: any(i in J and m in g(i) for i in points) = by(cov, ms)
        i, hi = choose(cm)
        iJ: i in J = auto
        mg: m in g(i) = auto
        mm: (m in g(i)) == (m in topspace(top) and f(m) < f(i)) = L.member_collect
        both: m in topspace(top) and f(m) < f(i) = by(blast, mm, mg)
        lt: f(m) < f(i) = auto
        le: f(i) <= f(m) = by(top2, iJ)
        fl: False = by(linarith, lt, le)
    return auto


@theorem(theory="spaces")
def compact_in_attains_inf(top: "'a topology", f: "'a ⇒ real", s: Set[a]):
    """A continuous real function attains its infimum on a nonempty compact set."""
    given(hf=continuous_map(top, euclideanreal, f), hs=compact_in(top, s), ne=~(s == Set[a]()))
    show(any(x in s and all(implies(y in s, f(x) <= f(y)) for y in points) for x in points))
    k = Fn[a, real](lambda x: real(-1))
    h = Fn[a, real](lambda x: k(x) * f(x))
    c1: continuous_map(top, euclideanreal, k) = by(L.continuous_map_real_const)
    hh: continuous_map(top, euclideanreal, h) = by(L.continuous_map_real_mul, c1, hf)
    ex: any(x in s and all(implies(y in s, h(y) <= h(x)) for y in points) for x in points) = by(L.compact_in_attains_sup, hh, hs, ne)
    x, hx = choose(ex)
    xs: x in s = auto
    al: all(implies(y in s, h(y) <= h(x)) for y in points) = auto
    for y in points:
        if y in s:
            l1: h(y) <= h(x) = al(y)
            e1: h(y) == real(-1) * f(y) = auto
            e2: h(x) == real(-1) * f(x) = auto
            l2: f(x) <= f(y) = by(linarith, l1, e1, e2)
    r: all(implies(y in s, f(x) <= f(y)) for y in points) = auto
    return by(blast, xs, r)


@theorem(theory="spaces")
def compact_in_euclideanreal(s: Set[real]):
    """The compact subsets of the real line are the closed bounded ones (Heine-Borel)."""
    show(compact_in(euclideanreal, s) == real_compact(s))
    te: topspace(euclideanreal) == Set[real].univ = L.topspace_euclideanreal
    cd: real_compact(s) == (real_bounded(s) and real_closed(s)) = L.real_compact_def
    for y in real:
        if y in s:
            uu: y in Set[real].univ = L.member_univ
            r: y in topspace(euclideanreal) = by(te, uu)
    sub: s <= topspace(euclideanreal) = L.subset_def
    D = diff(Set[real].univ, s)
    d1: diff(topspace(euclideanreal), s) == D = by(te)
    cl: real_closed(s) == real_open(diff(Set[real].univ, s)) = L.real_closed_def
    ci: closed_in(euclideanreal, s) == (s <= topspace(euclideanreal) and open_in(euclideanreal, diff(topspace(euclideanreal), s))) = L.closed_in_def
    oe: open_in(euclideanreal, D) == real_open(D) = L.open_in_euclideanreal
    bd: real_bounded(s) == any(all(implies(x in s, abs(x) <= B) for x in real) for B in real) = L.real_bounded_def
    if compact_in(euclideanreal, s):
        hc: compact_in(euclideanreal, s) = auto
        hh: hausdorff_space(euclideanreal) = L.hausdorff_space_euclideanreal
        c1: closed_in(euclideanreal, s) = by(L.closed_in_compact, hh, hc)
        c2: s <= topspace(euclideanreal) and open_in(euclideanreal, diff(topspace(euclideanreal), s)) = by(ci, c1)
        c3: open_in(euclideanreal, D) = by(c2, d1)
        c4: real_open(D) = by(oe, c3)
        rc: real_closed(s) = by(cl, c4)
        if s == Set[real]():
            se: s == Set[real]() = auto
            for x in real:
                if x in s:
                    xs: x in s = auto
                    e1: x in Set[real]() = by(se, xs)
                    e2: ~(x in Set[real]()) = L.member_empty
                    l: abs(x) <= 0 = auto
            al: all(implies(x in s, abs(x) <= 0) for x in real) = auto
            bb: any(all(implies(x in s, abs(x) <= B) for x in real) for B in real) = by(witness=real(0))
            b0: real_bounded(s) = by(bd, bb)
        if ~(s == Set[real]()):
            ne: ~(s == Set[real]()) = auto
            idf: continuous_map(euclideanreal, euclideanreal, lambda x: x) = L.continuous_map_id
            sup1: any(x in s and all(implies(y in s, y <= x) for y in real) for x in real) = by(L.compact_in_attains_sup, idf, hc, ne)
            inf1: any(x in s and all(implies(y in s, x <= y) for y in real) for x in real) = by(L.compact_in_attains_inf, idf, hc, ne)
            M, hM = choose(sup1)
            m, hm = choose(inf1)
            up: all(implies(y in s, y <= M) for y in real) = auto
            lo: all(implies(y in s, m <= y) for y in real) = auto
            B = abs(M) + abs(m)
            for x in real:
                if x in s:
                    u1: x <= M = up(x)
                    l1: m <= x = lo(x)
                    pM: 0 <= abs(M) = L.real_abs_pos
                    pm: 0 <= abs(m) = L.real_abs_pos
                    bM: (abs(M) <= abs(M)) == (-abs(M) <= M and M <= abs(M)) = L.real_abs_bounds
                    bm: (abs(m) <= abs(m)) == (-abs(m) <= m and m <= abs(m)) = L.real_abs_bounds
                    rM: abs(M) <= abs(M) = linarith
                    rm: abs(m) <= abs(m) = linarith
                    qM: -abs(M) <= M and M <= abs(M) = by(bM, rM)
                    qm: -abs(m) <= m and m <= abs(m) = by(bm, rm)
                    a1: M <= abs(M) = auto
                    a2: -abs(m) <= m = auto
                    g1: -B <= x = by(linarith, l1, a2, pM)
                    g2: x <= B = by(linarith, u1, a1, pm)
                    g: -B <= x and x <= B = auto
                    bx: (abs(x) <= B) == (-B <= x and x <= B) = L.real_abs_bounds
                    r: abs(x) <= B = by(bx, g)
            al2: all(implies(x in s, abs(x) <= B) for x in real) = auto
            bb2: any(all(implies(x in s, abs(x) <= C) for x in real) for C in real) = by(witness=B)
            b1: real_bounded(s) = by(bd, bb2)
        rb: real_bounded(s) = auto
        fwd: real_compact(s) = by(blast, cd, rb, rc)
    one: implies(compact_in(euclideanreal, s), real_compact(s)) = auto
    if real_compact(s):
        hk: real_compact(s) = auto
        both: real_bounded(s) and real_closed(s) = by(cd, hk)
        rb0: real_bounded(s) = auto
        rc0: real_closed(s) = auto
        ab: any(any(s <= real_closed_interval(a0, b0) for b0 in real) for a0 in real) = by(L.real_bounded_subset_closed_interval, rb0)
        a, ha = choose(ab)
        hb: any(s <= real_closed_interval(a, b0) for b0 in real) = auto
        b, hbb = choose(hb)
        sI: s <= real_closed_interval(a, b) = auto
        K = {p for p in real if a <= p and p <= b}
        ie: real_closed_interval(a, b) == K = L.real_closed_interval_def
        sK: s <= K = by(ie, sI)
        ck: compact_in(euclideanreal, K) = L.compact_in_euclideanreal_interval
        o1: real_open(D) = by(cl, rc0)
        o2: open_in(euclideanreal, D) = by(oe, o1)
        o3: open_in(euclideanreal, diff(topspace(euclideanreal), s)) = by(d1, o2)
        c5: closed_in(euclideanreal, s) = by(blast, ci, sub, o3)
        bwd: compact_in(euclideanreal, s) = by(L.compact_in_closed_subset, ck, c5, sK)
    two: implies(real_compact(s), compact_in(euclideanreal, s)) = auto
    return by(blast, one, two)


# Products of compact sets: the tube lemma.

@register_domain("ab_points")
def _ab_points(_compiler, _node):
    return Domain(TConst("prod", TVar("a"), TVar("b")))


@theorem(theory="spaces")
def spaces_tube(top: "'a topology", top2: "'b topology", t: Set[b], W: Set["('a, 'b) prod set"], a9: a):
    """The tube lemma: a finite cover of a slice of a product covers a whole tube around it."""
    given(ht=compact_in(top2, t), hx=a9 in topspace(top), wo=all(implies(w in W, open_in(prod_topology(top, top2), w)) for w in pair_sets), cv={p for p in pair_points if pair_fst(p) == a9 and pair_snd(p) in t} <= Union(W))
    show(any(open_in(top, u) and a9 in u and any(finite(V) and V <= W and {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(V) for V in pair_families) for u in subsets))
    P = prod_topology(top, top2)
    S = {p for p in pair_points if pair_fst(p) == a9 and pair_snd(p) in t}
    c1: continuous_map(top2, top, lambda y: a9) = by(L.continuous_map_const, hx)
    c2: continuous_map(top2, top2, lambda y: y) = L.continuous_map_id
    j = Fn[b, "('a, 'b) prod"](lambda y: Pair(a9, y))
    cj0: continuous_map(top2, P, lambda y: Pair(a9, y)) == (continuous_map(top2, top, lambda y: a9) and continuous_map(top2, top2, lambda y: y)) = L.continuous_map_pair
    cj: continuous_map(top2, P, j) = by(blast, cj0, c1, c2)
    K = image(j, t)
    ck: compact_in(P, K) = by(L.compact_in_image, cj, ht)
    for p in pair_points:
        if p in K:
            mk: (p in image(j, t)) == any(p == j(y) and y in t for y in bpoints) = L.in_image
            pk: p in K = auto
            ex: any(p == j(y) and y in t for y in bpoints) = by(blast, mk, pk)
            y, hy = choose(ex)
            pe: p == j(y) = auto
            yt: y in t = auto
            je: j(y) == Pair(a9, y) = auto
            pe2: p == Pair(a9, y) = by(pe, je)
            g1: pair_fst(Pair(a9, y)) == a9 = L.pair_fst_def_1
            g2: pair_snd(Pair(a9, y)) == y = L.pair_snd_def_1
            f1: pair_fst(p) == a9 = by(pe2, g1)
            f2: pair_snd(p) == y = by(pe2, g2)
            ms: (p in S) == (pair_fst(p) == a9 and pair_snd(p) in t) = L.member_collect
            st: pair_snd(p) in t = by(f2, yt)
            r: p in S = by(blast, ms, f1, st)
    KS: K <= S = L.subset_def
    KW: K <= Union(W) = L.subset_trans
    fin: any(finite(V) and V <= W and K <= Union(V) for V in pair_families) = by(L.compact_in_subcover, ck, wo, KW)
    V, hV = choose(fin)
    fV: finite(V) = auto
    VW: V <= W = auto
    KV: K <= Union(V) = auto
    for w in pair_sets:
        if w in V:
            wW: w in W = by(L.subsetE, VW)
            r: open_in(P, w) = wo(w)
    vo: all(implies(w in V, open_in(P, w)) for w in pair_sets) = auto
    N = Union(V)
    oN: open_in(P, N) = by(L.open_in_Union, vo)
    rect: all(implies(p in N, any(any(open_in(top, a0) and open_in(top2, b0) and pair_fst(p) in a0 and pair_snd(p) in b0 and all(implies(pair_fst(q) in a0, implies(pair_snd(q) in b0, q in N)) for q in pair_points) for b0 in bsubsets) for a0 in subsets)) for p in pair_points) = by(L.open_in_prod_topology, oN)
    B = {b0 for b0 in bsubsets if open_in(top2, b0) and any(open_in(top, a0) and a9 in a0 and all(implies(pair_fst(q) in a0, implies(pair_snd(q) in b0, q in N)) for q in pair_points) for a0 in subsets)}
    for b0 in bsubsets:
        if b0 in B:
            mb: (b0 in B) == (open_in(top2, b0) and any(open_in(top, a0) and a9 in a0 and all(implies(pair_fst(q) in a0, implies(pair_snd(q) in b0, q in N)) for q in pair_points) for a0 in subsets)) = L.member_collect
            b1: b0 in B = auto
            r: open_in(top2, b0) = by(blast, mb, b1)
    Bo: all(implies(b0 in B, open_in(top2, b0)) for b0 in bsubsets) = auto
    for y in bpoints:
        if y in t:
            yt: y in t = auto
            mi: (j(y) in image(j, t)) == any(j(y) == j(z) and z in t for z in bpoints) = L.in_image
            wi: any(j(y) == j(z) and z in t for z in bpoints) = by(blast, yt)
            jK: j(y) in K = by(mi, wi)
            jN: j(y) in N = by(L.subsetE, KV, jK)
            je: j(y) == Pair(a9, y) = auto
            pN: Pair(a9, y) in N = by(je, jN)
            rr: implies(Pair(a9, y) in N, any(any(open_in(top, a0) and open_in(top2, b0) and pair_fst(Pair(a9, y)) in a0 and pair_snd(Pair(a9, y)) in b0 and all(implies(pair_fst(q) in a0, implies(pair_snd(q) in b0, q in N)) for q in pair_points) for b0 in bsubsets) for a0 in subsets)) = rect(Pair(a9, y))
            ea: any(any(open_in(top, a0) and open_in(top2, b0) and pair_fst(Pair(a9, y)) in a0 and pair_snd(Pair(a9, y)) in b0 and all(implies(pair_fst(q) in a0, implies(pair_snd(q) in b0, q in N)) for q in pair_points) for b0 in bsubsets) for a0 in subsets) = by(rr, pN)
            a0, ha = choose(ea)
            eb: any(open_in(top, a0) and open_in(top2, b0) and pair_fst(Pair(a9, y)) in a0 and pair_snd(Pair(a9, y)) in b0 and all(implies(pair_fst(q) in a0, implies(pair_snd(q) in b0, q in N)) for q in pair_points) for b0 in bsubsets) = auto
            b0, hb = choose(eb)
            o1: open_in(top, a0) = auto
            o2: open_in(top2, b0) = auto
            g1: pair_fst(Pair(a9, y)) == a9 = L.pair_fst_def_1
            g2: pair_snd(Pair(a9, y)) == y = L.pair_snd_def_1
            m1: pair_fst(Pair(a9, y)) in a0 = auto
            m2: pair_snd(Pair(a9, y)) in b0 = auto
            xa: a9 in a0 = by(g1, m1)
            yb: y in b0 = by(g2, m2)
            rc: all(implies(pair_fst(q) in a0, implies(pair_snd(q) in b0, q in N)) for q in pair_points) = auto
            mb: (b0 in B) == (open_in(top2, b0) and any(open_in(top, a1) and a9 in a1 and all(implies(pair_fst(q) in a1, implies(pair_snd(q) in b0, q in N)) for q in pair_points) for a1 in subsets)) = L.member_collect
            wa: any(open_in(top, a1) and a9 in a1 and all(implies(pair_fst(q) in a1, implies(pair_snd(q) in b0, q in N)) for q in pair_points) for a1 in subsets) = by(blast, o1, xa, rc)
            bB: b0 in B = by(blast, mb, o2, wa)
            mu: (y in Union(B)) == any(y in A and A in B for A in bsubsets) = L.member_Union
            wu: any(y in A and A in B for A in bsubsets) = by(blast, yb, bB)
            r: y in Union(B) = by(mu, wu)
    tB: t <= Union(B) = L.subset_def
    finb: any(finite(H) and H <= B and t <= Union(H) for H in bfamilies) = by(L.compact_in_subcover, ht, Bo, tB)
    H, hH = choose(finb)
    fH: finite(H) = auto
    HB: H <= B = auto
    tH: t <= Union(H) = auto
    if Set[Set[b]]() <= B:
        o0: open_in(top, topspace(top)) = L.open_in_topspace
        for b0 in bsubsets:
            if b0 in Set[Set[b]]():
                e1: b0 in Set[Set[b]]() = auto
                e2: ~(b0 in Set[Set[b]]()) = L.member_empty
                fl: False = auto
                r: all(implies(pair_fst(q) in topspace(top), implies(pair_snd(q) in b0, q in N)) for q in pair_points) = auto
        al: all(implies(b0 in Set[Set[b]](), all(implies(pair_fst(q) in topspace(top), implies(pair_snd(q) in b0, q in N)) for q in pair_points)) for b0 in bsubsets) = auto
        r: any(open_in(top, a0) and a9 in a0 and all(implies(b0 in Set[Set[b]](), all(implies(pair_fst(q) in a0, implies(pair_snd(q) in b0, q in N)) for q in pair_points)) for b0 in bsubsets) for a0 in subsets) = by(blast, o0, hx, al)
    for y in bsubsets:
        for r in bfamilies:
            if implies(r <= B, any(open_in(top, a0) and a9 in a0 and all(implies(b0 in r, all(implies(pair_fst(q) in a0, implies(pair_snd(q) in b0, q in N)) for q in pair_points)) for b0 in bsubsets) for a0 in subsets)):
                if insert(y, r) <= B:
                    iy: insert(y, r) <= B = auto
                    my: (y in insert(y, r)) == (y == y or y in r) = L.member_insert
                    y1: y in insert(y, r) = auto
                    yB: y in B = by(L.subsetE, iy, y1)
                    for z in bsubsets:
                        if z in r:
                            mz: (z in insert(y, r)) == (z == y or z in r) = L.member_insert
                            z1: z in insert(y, r) = auto
                            s: z in B = by(L.subsetE, iy, z1)
                    rB: r <= B = L.subset_def
                    ex: any(open_in(top, a0) and a9 in a0 and all(implies(b0 in r, all(implies(pair_fst(q) in a0, implies(pair_snd(q) in b0, q in N)) for q in pair_points)) for b0 in bsubsets) for a0 in subsets) = auto
                    a1, h1 = choose(ex)
                    mb: (y in B) == (open_in(top2, y) and any(open_in(top, a0) and a9 in a0 and all(implies(pair_fst(q) in a0, implies(pair_snd(q) in y, q in N)) for q in pair_points) for a0 in subsets)) = L.member_collect
                    ey: any(open_in(top, a0) and a9 in a0 and all(implies(pair_fst(q) in a0, implies(pair_snd(q) in y, q in N)) for q in pair_points) for a0 in subsets) = by(blast, mb, yB)
                    a2, h2 = choose(ey)
                    a3 = a1 & a2
                    o1: open_in(top, a1) = auto
                    o2: open_in(top, a2) = auto
                    o3: open_in(top, a3) = by(L.open_in_inter, o1, o2)
                    x1: a9 in a1 = auto
                    x2: a9 in a2 = auto
                    mx: (a9 in a1 & a2) == (a9 in a1 and a9 in a2) = L.member_inter_iff
                    x3: a9 in a3 = by(blast, mx, x1, x2)
                    c1h: all(implies(b0 in r, all(implies(pair_fst(q) in a1, implies(pair_snd(q) in b0, q in N)) for q in pair_points)) for b0 in bsubsets) = auto
                    c2h: all(implies(pair_fst(q) in a2, implies(pair_snd(q) in y, q in N)) for q in pair_points) = auto
                    for b0 in bsubsets:
                        if b0 in insert(y, r):
                            mb0: (b0 in insert(y, r)) == (b0 == y or b0 in r) = L.member_insert
                            either: b0 == y or b0 in r = auto
                            for q in pair_points:
                                if pair_fst(q) in a3:
                                    mq: (pair_fst(q) in a1 & a2) == (pair_fst(q) in a1 and pair_fst(q) in a2) = L.member_inter_iff
                                    qa: pair_fst(q) in a3 = auto
                                    qb: pair_fst(q) in a1 and pair_fst(q) in a2 = by(blast, mq, qa)
                                    q1: pair_fst(q) in a1 = auto
                                    q2: pair_fst(q) in a2 = auto
                                    if pair_snd(q) in b0:
                                        sb: pair_snd(q) in b0 = auto
                                        if b0 == y:
                                            e: b0 == y = auto
                                            sy: pair_snd(q) in y = by(e, sb)
                                            u1: implies(pair_fst(q) in a2, implies(pair_snd(q) in y, q in N)) = c2h(q)
                                            g: q in N = by(blast, u1, q2, sy)
                                        if ~(b0 == y):
                                            ne: ~(b0 == y) = auto
                                            br: b0 in r = by(blast, either, ne)
                                            v0: implies(b0 in r, all(implies(pair_fst(q) in a1, implies(pair_snd(q) in b0, q in N)) for q in pair_points)) = c1h(b0)
                                            v1: all(implies(pair_fst(q) in a1, implies(pair_snd(q) in b0, q in N)) for q in pair_points) = by(v0, br)
                                            v2: implies(pair_fst(q) in a1, implies(pair_snd(q) in b0, q in N)) = v1(q)
                                            g2: q in N = by(blast, v2, q1, sb)
                                        r2: q in N = auto
                            z: all(implies(pair_fst(q) in a3, implies(pair_snd(q) in b0, q in N)) for q in pair_points) = auto
                    al: all(implies(b0 in insert(y, r), all(implies(pair_fst(q) in a3, implies(pair_snd(q) in b0, q in N)) for q in pair_points)) for b0 in bsubsets) = auto
                    p9: open_in(top, a3) and a9 in a3 and all(implies(b0 in insert(y, r), all(implies(pair_fst(q) in a3, implies(pair_snd(q) in b0, q in N)) for q in pair_points)) for b0 in bsubsets) = auto
                    g: any(open_in(top, a0) and a9 in a0 and all(implies(b0 in insert(y, r), all(implies(pair_fst(q) in a0, implies(pair_snd(q) in b0, q in N)) for q in pair_points)) for b0 in bsubsets) for a0 in subsets) = by(witness=a3)
    res: implies(H <= B, any(open_in(top, a0) and a9 in a0 and all(implies(b0 in H, all(implies(pair_fst(q) in a0, implies(pair_snd(q) in b0, q in N)) for q in pair_points)) for b0 in bsubsets) for a0 in subsets)) = induct(L.finite_induct, H)
    ea: any(open_in(top, a0) and a9 in a0 and all(implies(b0 in H, all(implies(pair_fst(q) in a0, implies(pair_snd(q) in b0, q in N)) for q in pair_points)) for b0 in bsubsets) for a0 in subsets) = by(res, HB)
    u, hu = choose(ea)
    uo: open_in(top, u) = auto
    xu: a9 in u = auto
    uc: all(implies(b0 in H, all(implies(pair_fst(q) in u, implies(pair_snd(q) in b0, q in N)) for q in pair_points)) for b0 in bsubsets) = auto
    T = {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t}
    for q in pair_points:
        if q in T:
            mt: (q in T) == (pair_fst(q) in u and pair_snd(q) in t) = L.member_collect
            qT: q in T = auto
            qq: pair_fst(q) in u and pair_snd(q) in t = by(blast, mt, qT)
            q1: pair_fst(q) in u = auto
            q2: pair_snd(q) in t = auto
            q3: pair_snd(q) in Union(H) = by(L.subsetE, tH, q2)
            mu: (pair_snd(q) in Union(H)) == any(pair_snd(q) in A and A in H for A in bsubsets) = L.member_Union
            eA: any(pair_snd(q) in A and A in H for A in bsubsets) = by(mu, q3)
            A, hA = choose(eA)
            sA: pair_snd(q) in A = auto
            AH: A in H = auto
            v0: implies(A in H, all(implies(pair_fst(q) in u, implies(pair_snd(q) in A, q in N)) for q in pair_points)) = uc(A)
            v1: all(implies(pair_fst(q) in u, implies(pair_snd(q) in A, q in N)) for q in pair_points) = by(v0, AH)
            v2: implies(pair_fst(q) in u, implies(pair_snd(q) in A, q in N)) = v1(q)
            r: q in N = by(blast, v2, q1, sA)
    TN: T <= Union(V) = L.subset_def
    ev: any(finite(V0) and V0 <= W and T <= Union(V0) for V0 in pair_families) = by(blast, fV, VW, TN)
    return by(blast, uo, xu, ev)


@theorem(theory="spaces")
def compact_in_prod(top: "'a topology", top2: "'b topology", s: Set[a], t: Set[b]):
    """A product of two compact sets is compact."""
    given(hs=compact_in(top, s), ht=compact_in(top2, t))
    show(compact_in(prod_topology(top, top2), {p for p in pair_points if pair_fst(p) in s and pair_snd(p) in t}))
    P = prod_topology(top, top2)
    R = {p for p in pair_points if pair_fst(p) in s and pair_snd(p) in t}
    s1: s <= topspace(top) = L.compact_in_subset_topspace
    t1: t <= topspace(top2) = L.compact_in_subset_topspace
    tp: topspace(P) == {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)} = L.topspace_prod_topology
    for p in pair_points:
        if p in R:
            mr: (p in R) == (pair_fst(p) in s and pair_snd(p) in t) = L.member_collect
            pr: p in R = auto
            both: pair_fst(p) in s and pair_snd(p) in t = by(blast, mr, pr)
            a1: pair_fst(p) in s = auto
            a2: pair_snd(p) in t = auto
            b1: pair_fst(p) in topspace(top) = by(L.subsetE, s1, a1)
            b2: pair_snd(p) in topspace(top2) = by(L.subsetE, t1, a2)
            mt: (p in {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)}) == (pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)) = L.member_collect
            m1: p in {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)} = by(blast, mt, b1, b2)
            r: p in topspace(P) = by(tp, m1)
    sub: R <= topspace(P) = L.subset_def
    for W in pair_families:
        if all(implies(w in W, open_in(P, w)) for w in pair_sets):
            if R <= Union(W):
                wo: all(implies(w in W, open_in(P, w)) for w in pair_sets) = auto
                cv: R <= Union(W) = auto
                G = {u for u in subsets if open_in(top, u) and any(finite(V) and V <= W and {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(V) for V in pair_families)}
                for u in subsets:
                    if u in G:
                        mg: (u in G) == (open_in(top, u) and any(finite(V) and V <= W and {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(V) for V in pair_families)) = L.member_collect
                        u1: u in G = auto
                        r: open_in(top, u) = by(blast, mg, u1)
                Go: all(implies(u in G, open_in(top, u)) for u in subsets) = auto
                for x in points:
                    if x in s:
                        xs: x in s = auto
                        xt: x in topspace(top) = by(L.subsetE, s1, xs)
                        S = {p for p in pair_points if pair_fst(p) == x and pair_snd(p) in t}
                        for p in pair_points:
                            if p in S:
                                ms: (p in S) == (pair_fst(p) == x and pair_snd(p) in t) = L.member_collect
                                ps: p in S = auto
                                pp: pair_fst(p) == x and pair_snd(p) in t = by(blast, ms, ps)
                                p1: pair_fst(p) == x = auto
                                p2: pair_snd(p) in t = auto
                                p3: pair_fst(p) in s = by(p1, xs)
                                mr: (p in R) == (pair_fst(p) in s and pair_snd(p) in t) = L.member_collect
                                r: p in R = by(blast, mr, p3, p2)
                        SR: S <= R = L.subset_def
                        SW: S <= Union(W) = L.subset_trans
                        tube: any(open_in(top, u) and x in u and any(finite(V) and V <= W and {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(V) for V in pair_families) for u in subsets) = by(L.spaces_tube, ht, xt, wo, SW)
                        u, hu = choose(tube)
                        uo: open_in(top, u) = auto
                        xu: x in u = auto
                        uv: any(finite(V) and V <= W and {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(V) for V in pair_families) = auto
                        mg: (u in G) == (open_in(top, u) and any(finite(V) and V <= W and {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(V) for V in pair_families)) = L.member_collect
                        uG: u in G = by(blast, mg, uo, uv)
                        mu: (x in Union(G)) == any(x in A and A in G for A in subsets) = L.member_Union
                        wu: any(x in A and A in G for A in subsets) = by(blast, xu, uG)
                        r: x in Union(G) = by(mu, wu)
                sG: s <= Union(G) = L.subset_def
                fing: any(finite(H) and H <= G and s <= Union(H) for H in families) = by(L.compact_in_subcover, hs, Go, sG)
                H, hH = choose(fing)
                fH: finite(H) = auto
                HG: H <= G = auto
                sH: s <= Union(H) = auto
                if Set[Set[a]]() <= G:
                    f0: finite(Set["('a, 'b) prod set"]()) = L.finite_empty
                    s0: Set["('a, 'b) prod set"]() <= W = L.subset_empty
                    for u in subsets:
                        if u in Set[Set[a]]():
                            e1: u in Set[Set[a]]() = auto
                            e2: ~(u in Set[Set[a]]()) = L.member_empty
                            fl: False = auto
                            r: {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(Set["('a, 'b) prod set"]()) = auto
                    al: all(implies(u in Set[Set[a]](), {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(Set["('a, 'b) prod set"]())) for u in subsets) = auto
                    p8: finite(Set["('a, 'b) prod set"]()) and Set["('a, 'b) prod set"]() <= W and all(implies(u in Set[Set[a]](), {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(Set["('a, 'b) prod set"]())) for u in subsets) = auto
                    base: any(finite(V) and V <= W and all(implies(u in Set[Set[a]](), {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(V)) for u in subsets) for V in pair_families) = by(witness=Set["('a, 'b) prod set"]())
                for y in subsets:
                    for r in families:
                        if implies(r <= G, any(finite(V) and V <= W and all(implies(u in r, {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(V)) for u in subsets) for V in pair_families)):
                            if insert(y, r) <= G:
                                iy: insert(y, r) <= G = auto
                                my: (y in insert(y, r)) == (y == y or y in r) = L.member_insert
                                y1: y in insert(y, r) = auto
                                yG: y in G = by(L.subsetE, iy, y1)
                                for z in subsets:
                                    if z in r:
                                        mz: (z in insert(y, r)) == (z == y or z in r) = L.member_insert
                                        z1: z in insert(y, r) = auto
                                        s2: z in G = by(L.subsetE, iy, z1)
                                rG: r <= G = L.subset_def
                                ex: any(finite(V) and V <= W and all(implies(u in r, {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(V)) for u in subsets) for V in pair_families) = auto
                                V1, h1 = choose(ex)
                                mg: (y in G) == (open_in(top, y) and any(finite(V) and V <= W and {p for p in pair_points if pair_fst(p) in y and pair_snd(p) in t} <= Union(V) for V in pair_families)) = L.member_collect
                                ey: any(finite(V) and V <= W and {p for p in pair_points if pair_fst(p) in y and pair_snd(p) in t} <= Union(V) for V in pair_families) = by(blast, mg, yG)
                                V2, h2 = choose(ey)
                                V3 = V1 | V2
                                f1: finite(V1) = auto
                                f2: finite(V2) = auto
                                fu: finite(V1 | V2) == (finite(V1) and finite(V2)) = L.finite_union
                                f3: finite(V3) = by(blast, fu, f1, f2)
                                w1: V1 <= W = auto
                                w2: V2 <= W = auto
                                for w in pair_sets:
                                    if w in V3:
                                        mw: (w in V1 | V2) == (w in V1 or w in V2) = L.member_union_iff
                                        wv: w in V3 = auto
                                        eo: w in V1 or w in V2 = by(blast, mw, wv)
                                        if w in V1:
                                            g1: w in W = by(L.subsetE, w1)
                                        if w in V2:
                                            g2: w in W = by(L.subsetE, w2)
                                        g: w in W = auto
                                w3: V3 <= W = L.subset_def
                                uu: Union(V1 | V2) == Union(V1) | Union(V2) = L.Union_union
                                c1h: all(implies(u in r, {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(V1)) for u in subsets) = auto
                                c2h: {p for p in pair_points if pair_fst(p) in y and pair_snd(p) in t} <= Union(V2) = auto
                                for u in subsets:
                                    if u in insert(y, r):
                                        mu0: (u in insert(y, r)) == (u == y or u in r) = L.member_insert
                                        either: u == y or u in r = auto
                                        for q in pair_points:
                                            if q in {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t}:
                                                qq: q in {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} = auto
                                                um: (q in Union(V1) | Union(V2)) == (q in Union(V1) or q in Union(V2)) = L.member_union_iff
                                                if u == y:
                                                    e: u == y = auto
                                                    qy: q in {p for p in pair_points if pair_fst(p) in y and pair_snd(p) in t} = by(e, qq)
                                                    q2v: q in Union(V2) = by(L.subsetE, c2h, qy)
                                                    r1: q in Union(V1) | Union(V2) = by(blast, um, q2v)
                                                if ~(u == y):
                                                    ne: ~(u == y) = auto
                                                    ur: u in r = by(blast, either, ne)
                                                    cu0: implies(u in r, {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(V1)) = c1h(u)
                                                    cu: {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(V1) = by(cu0, ur)
                                                    q1v: q in Union(V1) = by(L.subsetE, cu, qq)
                                                    r2: q in Union(V1) | Union(V2) = by(blast, um, q1v)
                                                r3: q in Union(V1) | Union(V2) = auto
                                                r4: q in Union(V3) = by(uu, r3)
                                        g: {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(V3) = L.subset_def
                                al: all(implies(u in insert(y, r), {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(V3)) for u in subsets) = auto
                                p9: finite(V3) and V3 <= W and all(implies(u in insert(y, r), {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(V3)) for u in subsets) = auto
                                goal: any(finite(V) and V <= W and all(implies(u in insert(y, r), {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(V)) for u in subsets) for V in pair_families) = by(witness=V3)
                res: implies(H <= G, any(finite(V) and V <= W and all(implies(u in H, {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(V)) for u in subsets) for V in pair_families)) = induct(L.finite_induct, H)
                ev: any(finite(V) and V <= W and all(implies(u in H, {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(V)) for u in subsets) for V in pair_families) = by(res, HG)
                V, hV = choose(ev)
                fV: finite(V) = auto
                VW: V <= W = auto
                Vc: all(implies(u in H, {p for p in pair_points if pair_fst(p) in u and pair_snd(p) in t} <= Union(V)) for u in subsets) = auto
                for p in pair_points:
                    if p in R:
                        mr: (p in R) == (pair_fst(p) in s and pair_snd(p) in t) = L.member_collect
                        pr: p in R = auto
                        both: pair_fst(p) in s and pair_snd(p) in t = by(blast, mr, pr)
                        a1: pair_fst(p) in s = auto
                        a2: pair_snd(p) in t = auto
                        a3: pair_fst(p) in Union(H) = by(L.subsetE, sH, a1)
                        mu: (pair_fst(p) in Union(H)) == any(pair_fst(p) in A and A in H for A in subsets) = L.member_Union
                        eA: any(pair_fst(p) in A and A in H for A in subsets) = by(mu, a3)
                        A, hA = choose(eA)
                        pA: pair_fst(p) in A = auto
                        AH: A in H = auto
                        cA0: implies(A in H, {p for p in pair_points if pair_fst(p) in A and pair_snd(p) in t} <= Union(V)) = Vc(A)
                        cA: {p for p in pair_points if pair_fst(p) in A and pair_snd(p) in t} <= Union(V) = by(cA0, AH)
                        mc: (p in {p for p in pair_points if pair_fst(p) in A and pair_snd(p) in t}) == (pair_fst(p) in A and pair_snd(p) in t) = L.member_collect
                        pc: p in {p for p in pair_points if pair_fst(p) in A and pair_snd(p) in t} = by(blast, mc, pA, a2)
                        r: p in Union(V) = by(L.subsetE, cA, pc)
                RV: R <= Union(V) = L.subset_def
                goal: any(finite(V0) and V0 <= W and R <= Union(V0) for V0 in pair_families) = by(blast, fV, VW, RV)
    al: all(implies(all(implies(w in W, open_in(P, w)) for w in pair_sets), implies(R <= Union(W), any(finite(V) and V <= W and R <= Union(V) for V in pair_families))) for W in pair_families) = auto
    return by(L.compact_in_intro, sub, al)


@theorem(theory="spaces")
def compact_space_homeomorphism(top: "'a topology", top2: "'b topology", f: "'a ⇒ 'b", g: "'b ⇒ 'a"):
    """A continuous bijection from a compact space to a Hausdorff space has a continuous inverse."""
    given(hk=compact_space(top), hh=hausdorff_space(top2), hf=continuous_map(top, top2, f), gm=all(implies(y in topspace(top2), g(y) in topspace(top)) for y in bpoints), gf=all(implies(x in topspace(top), g(f(x)) == x) for x in points), fg=all(implies(y in topspace(top2), f(g(y)) == y) for y in bpoints))
    show(homeomorphic_maps(top, top2, f, g))
    ct: compact_in(top, topspace(top)) = by(L.compact_space_def, hk)
    for c in subsets:
        if closed_in(top, c):
            cc: closed_in(top, c) = auto
            sub: c <= topspace(top) = L.closed_in_subset
            k1: compact_in(top, c) = by(L.compact_in_closed_subset, ct, cc, sub)
            k2: compact_in(top2, image(f, c)) = by(L.compact_in_image, hf, k1)
            k3: closed_in(top2, image(f, c)) = by(L.closed_in_compact, hh, k2)
            E = {y for y in bpoints if y in topspace(top2) and g(y) in c}
            for y in bpoints:
                me: (y in E) == (y in topspace(top2) and g(y) in c) = L.member_collect
                mi: (y in image(f, c)) == any(y == f(x) and x in c for x in points) = L.in_image
                if y in E:
                    yE: y in E = auto
                    b: y in topspace(top2) and g(y) in c = by(blast, me, yE)
                    b1: y in topspace(top2) = auto
                    b2: g(y) in c = auto
                    e1: f(g(y)) == y = by(fg, b1)
                    w: any(y == f(x) and x in c for x in points) = by(blast, e1, b2)
                    r: y in image(f, c) = by(mi, w)
                if y in image(f, c):
                    yi: y in image(f, c) = auto
                    ex: any(y == f(x) and x in c for x in points) = by(mi, yi)
                    x, hx = choose(ex)
                    ye: y == f(x) = auto
                    xc: x in c = auto
                    xt: x in topspace(top) = by(L.subsetE, sub, xc)
                    fx: f(x) in topspace(top2) = by(L.continuous_map_in_topspace, hf, xt)
                    yt: y in topspace(top2) = by(ye, fx)
                    g1: g(f(x)) == x = by(gf, xt)
                    g2: g(y) == x = by(ye, g1)
                    gc: g(y) in c = by(g2, xc)
                    r2: y in E = by(blast, me, yt, gc)
                iff: (y in E) == (y in image(f, c)) = auto
            eq: E == image(f, c) = L.member_ext
            r: closed_in(top2, E) = by(eq, k3)
    cl: all(implies(closed_in(top, c), closed_in(top2, {y for y in bpoints if y in topspace(top2) and g(y) in c})) for c in subsets) = auto
    cg0: continuous_map(top2, top, g) == (all(implies(y in topspace(top2), g(y) in topspace(top)) for y in bpoints) and all(implies(closed_in(top, c), closed_in(top2, {y for y in bpoints if y in topspace(top2) and g(y) in c})) for c in subsets)) = L.continuous_map_closed_preimage
    cg: continuous_map(top2, top, g) = by(blast, cg0, gm, cl)
    d: homeomorphic_maps(top, top2, f, g) == (continuous_map(top, top2, f) and continuous_map(top2, top, g) and all(implies(x in topspace(top), g(f(x)) == x) for x in points) and all(implies(y in topspace(top2), f(g(y)) == y) for y in bpoints)) = L.homeomorphic_maps_def
    return by(blast, d, hf, cg, gf, fg)


# Countability: pairs of countable sets, the rationals.

@register_domain("npairs")
def _npairs(_compiler, _node):
    return Domain(TConst("prod", NatType, NatType))


@register_domain("afuns")
def _afuns(_compiler, _node):
    return Domain(TFun(NatType, TVar("a")))


@register_domain("bfuns")
def _bfuns(_compiler, _node):
    return Domain(TFun(NatType, TVar("b")))


@register_domain("rpairs")
def _rpairs(_compiler, _node):
    return Domain(TConst("prod", RealType, RealType))


@theorem(theory="spaces")
def spaces_code_less(i: nat, j: nat, k: nat, l: nat):
    """The pair code grows with the sum of the pair."""
    given(h=i + j < k + l)
    show((i + j) * (i + j) + j < (k + l) * (k + l) + l)
    s = i + j
    t = k + l
    a: s + 1 <= t = by(linarith, h)
    b: (s + 1) * (s + 1) <= t * t = by(L.le_mult2, a, a)
    c: (s + 1) * (s + 1) == s * s + 2 * s + 1 = auto
    d: j <= s = linarith
    r: s * s + j < t * t + l = by(linarith, b, c, d)


@theorem(theory="spaces")
def spaces_code_inj(i: nat, j: nat, k: nat, l: nat):
    """(i, j) |-> (i + j)^2 + j is injective on pairs of naturals."""
    given(h=(i + j) * (i + j) + j == (k + l) * (k + l) + l)
    show(i == k and j == l)
    if i + j < k + l:
        a: (i + j) * (i + j) + j < (k + l) * (k + l) + l = L.spaces_code_less
        fl: False = by(linarith, a, h)
    if k + l < i + j:
        a2: (k + l) * (k + l) + l < (i + j) * (i + j) + j = L.spaces_code_less
        fl: False = by(linarith, a2, h)
    n1: ~(i + j < k + l) = auto
    n2: ~(k + l < i + j) = auto
    e: i + j == k + l = by(linarith, n1, n2)
    sq: (i + j) * (i + j) == (k + l) * (k + l) = by(e)
    je: j == l = by(linarith, h, sq)
    ie: i == k = by(linarith, e, je)
    return by(blast, ie, je)


@theorem(theory="spaces")
def spaces_countable_pairs(s: Set[a], t: Set[b]):
    """Pairs from two countable sets form a countable set."""
    given(hs=countable(s), ht=countable(t))
    show(countable({p for p in pair_points if pair_fst(p) in s and pair_snd(p) in t}))
    R = {p for p in pair_points if pair_fst(p) in s and pair_snd(p) in t}
    ds: countable(s) == any(all(implies(y in s, any(f(n) == y for n in nat)) for y in points) for f in afuns) = L.countable_def
    dt: countable(t) == any(all(implies(y in t, any(g(n) == y for n in nat)) for y in bpoints) for g in bfuns) = L.countable_def
    es: any(all(implies(y in s, any(f(n) == y for n in nat)) for y in points) for f in afuns) = by(blast, ds, hs)
    et: any(all(implies(y in t, any(g(n) == y for n in nat)) for y in bpoints) for g in bfuns) = by(blast, dt, ht)
    f, hf = choose(es)
    g, hg = choose(et)
    for n in nat:
        if any((pair_fst(p) + pair_snd(p)) * (pair_fst(p) + pair_snd(p)) + pair_snd(p) == n for p in npairs):
            e: any((pair_fst(p) + pair_snd(p)) * (pair_fst(p) + pair_snd(p)) + pair_snd(p) == n for p in npairs) = auto
    sk0: all(implies(any((pair_fst(p) + pair_snd(p)) * (pair_fst(p) + pair_snd(p)) + pair_snd(p) == n for p in npairs), any((pair_fst(p) + pair_snd(p)) * (pair_fst(p) + pair_snd(p)) + pair_snd(p) == n for p in npairs)) for n in nat) = auto
    sk: any(all(implies(any((pair_fst(p) + pair_snd(p)) * (pair_fst(p) + pair_snd(p)) + pair_snd(p) == n for p in npairs), (pair_fst(h(n)) + pair_snd(h(n))) * (pair_fst(h(n)) + pair_snd(h(n))) + pair_snd(h(n)) == n) for n in nat) for h in Fn[nat, "(nat, nat) prod"]) = by(L.skolem_thm_gen, sk0)
    h, hh = choose(sk)
    F = Fn[nat, "('a, 'b) prod"](lambda n: Pair(f(pair_fst(h(n))), g(pair_snd(h(n)))))
    for q in pair_points:
        if q in R:
            mr: (q in R) == (pair_fst(q) in s and pair_snd(q) in t) = L.member_collect
            qr: q in R = auto
            both: pair_fst(q) in s and pair_snd(q) in t = by(blast, mr, qr)
            q1: pair_fst(q) in s = auto
            q2: pair_snd(q) in t = auto
            x1: any(f(n) == pair_fst(q) for n in nat) = by(blast, hf, q1)
            x2: any(g(n) == pair_snd(q) for n in nat) = by(blast, hg, q2)
            i, hi = choose(x1)
            j, hj = choose(x2)
            n = (i + j) * (i + j) + j
            c1: pair_fst(Pair(i, j)) == i = L.pair_fst_def_1
            c2: pair_snd(Pair(i, j)) == j = L.pair_snd_def_1
            c3: (pair_fst(Pair(i, j)) + pair_snd(Pair(i, j))) * (pair_fst(Pair(i, j)) + pair_snd(Pair(i, j))) + pair_snd(Pair(i, j)) == n = by(c1, c2)
            w: any((pair_fst(p) + pair_snd(p)) * (pair_fst(p) + pair_snd(p)) + pair_snd(p) == n for p in npairs) = by(witness=Pair(i, j))
            v: (pair_fst(h(n)) + pair_snd(h(n))) * (pair_fst(h(n)) + pair_snd(h(n))) + pair_snd(h(n)) == n = by(blast, hh, w)
            v2: (pair_fst(h(n)) + pair_snd(h(n))) * (pair_fst(h(n)) + pair_snd(h(n))) + pair_snd(h(n)) == (i + j) * (i + j) + j = auto
            inj: pair_fst(h(n)) == i and pair_snd(h(n)) == j = by(L.spaces_code_inj, v2)
            i1: pair_fst(h(n)) == i = auto
            i2: pair_snd(h(n)) == j = auto
            Fn0: F(n) == Pair(f(pair_fst(h(n))), g(pair_snd(h(n)))) = auto
            a1: f(i) == pair_fst(q) = auto
            a2: g(j) == pair_snd(q) = auto
            Fn1: F(n) == Pair(pair_fst(q), pair_snd(q)) = by(Fn0, i1, i2, a1, a2)
            pe: Pair(pair_fst(q), pair_snd(q)) == q = L.pair_eta
            Fn2: F(n) == q = by(Fn1, pe)
            r: any(F(m) == q for m in nat) = by(witness=n)
    al: all(implies(q in R, any(F(m) == q for m in nat)) for q in pair_points) = auto
    ex: any(all(implies(q in R, any(G(m) == q for m in nat)) for q in pair_points) for G in Fn[nat, "('a, 'b) prod"]) = by(witness=F)
    dr: countable(R) == any(all(implies(q in R, any(G(m) == q for m in nat)) for q in pair_points) for G in Fn[nat, "('a, 'b) prod"]) = L.countable_def
    return by(blast, dr, ex)


@theorem(theory="spaces")
def spaces_countable_rational():
    """The rational numbers are countable."""
    show(countable({x for x in real if rational(x)}))
    Q = {x for x in real if rational(x)}
    cn: countable(Set[nat].univ) = L.countable_subset_nat
    P = image(Fn[nat, real](lambda n: real(n)), Set[nat].univ)
    N = image(Fn[nat, real](lambda n: -real(n)), Set[nat].univ)
    cP: countable(P) = by(L.countable_image, cn)
    cN: countable(N) = by(L.countable_image, cn)
    Z = P | N
    cZ: countable(Z) = by(L.countable_union_imp, cP, cN)
    for x in real:
        if integer(x):
            ic: any(x == real(n) for n in nat) or any(x == -real(n) for n in nat) = by(L.integer_cases, auto)
            mu: (x in P | N) == (x in P or x in N) = L.member_union_iff
            if any(x == real(n) for n in nat):
                e1: any(x == real(n) for n in nat) = auto
                n, hn = choose(e1)
                u: n in Set[nat].univ = L.member_univ
                mi: (x in P) == any(x == real(k) and k in Set[nat].univ for k in nat) = L.in_image
                w: any(x == real(k) and k in Set[nat].univ for k in nat) = by(blast, hn, u)
                r1: x in P = by(mi, w)
            if any(x == -real(n) for n in nat):
                e2: any(x == -real(n) for n in nat) = auto
                m, hm = choose(e2)
                u2: m in Set[nat].univ = L.member_univ
                mj: (x in N) == any(x == -real(k) and k in Set[nat].univ for k in nat) = L.in_image
                w2: any(x == -real(k) and k in Set[nat].univ for k in nat) = by(blast, hm, u2)
                r2: x in N = by(mj, w2)
            s1: implies(any(x == real(n) for n in nat), x in P) = auto
            s2: implies(any(x == -real(n) for n in nat), x in N) = auto
            r: x in Z = by(blast, mu, ic, s1, s2)
    zin: all(implies(integer(x), x in Z) for x in real) = auto
    C = {p for p in rpairs if pair_fst(p) in Z and pair_snd(p) in Z}
    cC: countable(C) = by(L.spaces_countable_pairs, cZ, cZ)
    d = Fn["(real, real) prod", real](lambda p: pair_fst(p) / pair_snd(p))
    D = image(d, C)
    cD: countable(D) = by(L.countable_image, cC)
    for x in real:
        if x in Q:
            mq: (x in Q) == rational(x) = L.member_collect
            xq: x in Q = auto
            rx: rational(x) = by(blast, mq, xq)
            rd: rational(x) == any(any(integer(m) and integer(k) and ~(k == 0) and x == m / k for k in real) for m in real) = L.rational_def
            ex: any(any(integer(m) and integer(k) and ~(k == 0) and x == m / k for k in real) for m in real) = by(blast, rd, rx)
            m, hm = choose(ex)
            hm2: any(integer(m) and integer(k) and ~(k == 0) and x == m / k for k in real) = auto
            k, hk = choose(hm2)
            im: integer(m) = auto
            ik: integer(k) = auto
            xe: x == m / k = auto
            mz: m in Z = by(zin, im)
            kz: k in Z = by(zin, ik)
            c1: pair_fst(Pair(m, k)) == m = L.pair_fst_def_1
            c2: pair_snd(Pair(m, k)) == k = L.pair_snd_def_1
            fz: pair_fst(Pair(m, k)) in Z = by(c1, mz)
            sz: pair_snd(Pair(m, k)) in Z = by(c2, kz)
            mc: (Pair(m, k) in C) == (pair_fst(Pair(m, k)) in Z and pair_snd(Pair(m, k)) in Z) = L.member_collect
            pc: Pair(m, k) in C = by(blast, mc, fz, sz)
            dv: d(Pair(m, k)) == m / k = by(c1, c2)
            xd: x == d(Pair(m, k)) = by(xe, dv)
            md: (x in image(d, C)) == any(x == d(q) and q in C for q in rpairs) = L.in_image
            w: any(x == d(q) and q in C for q in rpairs) = by(blast, xd, pc)
            r: x in D = by(md, w)
    QD: Q <= D = L.subset_def
    return by(L.countable_subset, cD, QD)


@theorem(theory="spaces")
def spaces_rational_between(a: real, b: real):
    """There is a rational number between any two real numbers."""
    given(h=a < b)
    show(any(rational(q) and a < q and q < b for q in real))
    e: 0 < b - a = by(linarith, h)
    ar: (0 < b - a) == any(~(n == 0) and 0 < real_inverse(of_nat(n)) and real_inverse(of_nat(n)) < b - a for n in nat) = L.real_arch_inv
    ex: any(~(n == 0) and 0 < real_inverse(of_nat(n)) and real_inverse(of_nat(n)) < b - a for n in nat) = by(blast, ar, e)
    n, hn = choose(ex)
    nz: ~(n == 0) = auto
    ip: 0 < real_inverse(of_nat(n)) = auto
    il: real_inverse(of_nat(n)) < b - a = auto
    N = real(n)
    nz2: ~(N == 0) = by(L.real_zero_def, auto, L.real_of_nat_eq)
    u = real_inverse(N)
    up: 0 < u = auto
    ul: u < b - a = auto
    un: u * N == 1 = by(L.real_mul_linv, nz2)
    m = floor(a * N + 1)
    fl: integer(floor(a * N + 1)) and floor(a * N + 1) <= a * N + 1 and a * N + 1 < floor(a * N + 1) + 1 = L.floor
    fi: integer(m) = auto
    f1: m <= a * N + 1 = auto
    f2: a * N + 1 < m + 1 = auto
    q = m * u
    i2: integer(N) = L.integer_of_nat
    qe: q == m / N = by(L.real_divide_def)
    rd: rational(q) == any(any(integer(m0) and integer(k) and ~(k == 0) and q == m0 / k for k in real) for m0 in real) = L.rational_def
    p1: integer(m) and integer(N) and ~(N == 0) and q == m / N = by(blast, fi, i2, nz2, qe)
    w1: any(integer(m) and integer(k) and ~(k == 0) and q == m / k for k in real) = by(witness=N)
    w: any(any(integer(m0) and integer(k) and ~(k == 0) and q == m0 / k for k in real) for m0 in real) = by(witness=m)
    rq: rational(q) = by(blast, rd, w)
    d1: 0 < m - a * N = by(linarith, f2)
    g1: 0 < u * (m - a * N) = by(L.real_lt_mul, up, d1)
    e1: u * (m - a * N) == q - a * (u * N) = auto
    r1: a * 1 == a = by(L.real_mul_rid)
    one2: a * (u * N) == a = by(un, r1)
    low: a < q = by(linarith, g1, e1, one2)
    d2: 0 <= a * N + 1 - m = by(linarith, f1)
    ule: 0 <= u = by(linarith, up)
    g2: 0 <= u * (a * N + 1 - m) = by(L.real_le_mul, ule, d2)
    e2: u * (a * N + 1 - m) == a * (u * N) + u - m * u = auto
    high: q < b = by(linarith, g2, e2, one2, ul)
    r0: rational(q) and a < q and q < b = by(blast, rq, low, high)
    return by(witness=q)


# Countability of spaces.

@theorem(theory="spaces")
def second_countable_imp_separable(top: "'a topology"):
    """A second countable space is separable."""
    given(h=second_countable(top))
    show(separable_space(top))
    dd: second_countable(top) == any(countable(B) and all(implies(v in B, open_in(top, v)) for v in subsets) and all(all(implies(open_in(top, u), implies(x in u, any(v in B and x in v and v <= u for v in subsets))) for x in points) for u in subsets) for B in families) = L.second_countable_def
    ex: any(countable(B) and all(implies(v in B, open_in(top, v)) for v in subsets) and all(all(implies(open_in(top, u), implies(x in u, any(v in B and x in v and v <= u for v in subsets))) for x in points) for u in subsets) for B in families) = by(blast, dd, h)
    B, hB = choose(ex)
    cB: countable(B) = auto
    Bo: all(implies(v in B, open_in(top, v)) for v in subsets) = auto
    Bb: all(all(implies(open_in(top, u), implies(x in u, any(v in B and x in v and v <= u for v in subsets))) for x in points) for u in subsets) = auto
    N = {v for v in subsets if v in B and any(x in v for x in points)}
    for v in subsets:
        if v in N:
            mn: (v in N) == (v in B and any(x in v for x in points)) = L.member_collect
            vN: v in N = auto
            both: v in B and any(x in v for x in points) = by(blast, mn, vN)
            r: any(x in v for x in points) = auto
    ne: all(implies(v in N, any(x in v for x in points)) for v in subsets) = auto
    sk: any(all(implies(v in N, c(v) in v) for v in subsets) for c in Fn["'a set", a]) = by(L.skolem_thm_gen, ne)
    c, hc = choose(sk)
    C = image(c, N)
    for v in subsets:
        if v in N:
            mn: (v in N) == (v in B and any(x in v for x in points)) = L.member_collect
            vN: v in N = auto
            both: v in B and any(x in v for x in points) = by(blast, mn, vN)
            r: v in B = auto
    NB: N <= B = L.subset_def
    cN: countable(N) = by(L.countable_subset, cB, NB)
    cC: countable(C) = by(L.countable_image, cN)
    for y in points:
        if y in C:
            mi: (y in image(c, N)) == any(y == c(v) and v in N for v in subsets) = L.in_image
            yC: y in C = auto
            e: any(y == c(v) and v in N for v in subsets) = by(blast, mi, yC)
            v, hv = choose(e)
            vN: v in N = auto
            ye: y == c(v) = auto
            cv: c(v) in v = by(blast, hc, vN)
            yv: y in v = by(ye, cv)
            mn: (v in N) == (v in B and any(x in v for x in points)) = L.member_collect
            both: v in B and any(x in v for x in points) = by(blast, mn, vN)
            vB: v in B = auto
            ov: open_in(top, v) = by(blast, Bo, vB)
            sv: v <= topspace(top) = by(L.open_in_subset, ov)
            r: y in topspace(top) = by(L.subsetE, sv, yv)
    CT: C <= topspace(top) = L.subset_def
    cl: closure_of(top, C) <= topspace(top) = L.closure_of_subset_topspace
    for x in points:
        if x in topspace(top):
            xt: x in topspace(top) = auto
            for t in subsets:
                if open_in(top, t):
                    if x in t:
                        ot: open_in(top, t) = auto
                        xT: x in t = auto
                        bb: all(implies(y in t, any(v in B and y in v and v <= t for v in subsets)) for y in points) = by(blast, Bb, ot)
                        ev: any(v in B and x in v and v <= t for v in subsets) = by(blast, bb, xT)
                        v, hv = choose(ev)
                        vB: v in B = auto
                        xv: x in v = auto
                        vt: v <= t = auto
                        mn: (v in N) == (v in B and any(z in v for z in points)) = L.member_collect
                        wz: any(z in v for z in points) = by(blast, xv)
                        vN: v in N = by(blast, mn, vB, wz)
                        cv: c(v) in v = by(blast, hc, vN)
                        mi: (c(v) in image(c, N)) == any(c(v) == c(w) and w in N for w in subsets) = L.in_image
                        wi: any(c(v) == c(w) and w in N for w in subsets) = by(blast, vN)
                        cC2: c(v) in C = by(mi, wi)
                        ct: c(v) in t = by(L.subsetE, vt, cv)
                        r: any(y in C and y in t for y in points) = by(blast, cC2, ct)
            al: all(implies(open_in(top, t), implies(x in t, any(y in C and y in t for y in points))) for t in subsets) = auto
            ic: (x in closure_of(top, C)) == (x in topspace(top) and all(implies(open_in(top, t), implies(x in t, any(y in C and y in t for y in points))) for t in subsets)) = L.in_closure_of
            r: x in closure_of(top, C) = by(blast, ic, xt, al)
    tc: topspace(top) <= closure_of(top, C) = L.subset_def
    eq: closure_of(top, C) == topspace(top) = by(L.subset_antisym, cl, tc)
    sd: separable_space(top) == any(countable(c0) and c0 <= topspace(top) and closure_of(top, c0) == topspace(top) for c0 in subsets) = L.separable_space_def
    w: any(countable(c0) and c0 <= topspace(top) and closure_of(top, c0) == topspace(top) for c0 in subsets) = by(blast, cC, CT, eq)
    return by(blast, sd, w)


@theorem(theory="spaces")
def second_countable_lindelof(top: "'a topology", W: Set[Set[a]]):
    """In a second countable space every open cover has a countable subcover (Lindelöf)."""
    given(h=second_countable(top), wo=all(implies(u in W, open_in(top, u)) for u in subsets), cv=topspace(top) <= Union(W))
    show(any(countable(H) and H <= W and topspace(top) <= Union(H) for H in families))
    dd: second_countable(top) == any(countable(B) and all(implies(v in B, open_in(top, v)) for v in subsets) and all(all(implies(open_in(top, u), implies(x in u, any(v in B and x in v and v <= u for v in subsets))) for x in points) for u in subsets) for B in families) = L.second_countable_def
    ex: any(countable(B) and all(implies(v in B, open_in(top, v)) for v in subsets) and all(all(implies(open_in(top, u), implies(x in u, any(v in B and x in v and v <= u for v in subsets))) for x in points) for u in subsets) for B in families) = by(blast, dd, h)
    B, hB = choose(ex)
    cB: countable(B) = auto
    Bb: all(all(implies(open_in(top, u), implies(x in u, any(v in B and x in v and v <= u for v in subsets))) for x in points) for u in subsets) = auto
    N = {v for v in subsets if v in B and any(u in W and v <= u for u in subsets)}
    for v in subsets:
        if v in N:
            mn: (v in N) == (v in B and any(u in W and v <= u for u in subsets)) = L.member_collect
            vN: v in N = auto
            both: v in B and any(u in W and v <= u for u in subsets) = by(blast, mn, vN)
            r: any(u in W and v <= u for u in subsets) = auto
    ne: all(implies(v in N, any(u in W and v <= u for u in subsets)) for v in subsets) = auto
    sk: any(all(implies(v in N, k(v) in W and v <= k(v)) for v in subsets) for k in Fn["'a set", "'a set"]) = by(L.skolem_thm_gen, ne)
    k, hk = choose(sk)
    H = image(k, N)
    for v in subsets:
        if v in N:
            mn: (v in N) == (v in B and any(u in W and v <= u for u in subsets)) = L.member_collect
            vN: v in N = auto
            both: v in B and any(u in W and v <= u for u in subsets) = by(blast, mn, vN)
            r: v in B = auto
    NB: N <= B = L.subset_def
    cN: countable(N) = by(L.countable_subset, cB, NB)
    cH: countable(H) = by(L.countable_image, cN)
    for u in subsets:
        if u in H:
            mi: (u in image(k, N)) == any(u == k(v) and v in N for v in subsets) = L.in_image
            uH: u in H = auto
            e: any(u == k(v) and v in N for v in subsets) = by(blast, mi, uH)
            v, hv = choose(e)
            vN: v in N = auto
            ue: u == k(v) = auto
            kv: k(v) in W and v <= k(v) = by(blast, hk, vN)
            kW: k(v) in W = auto
            r: u in W = by(ue, kW)
    HW: H <= W = L.subset_def
    for x in points:
        if x in topspace(top):
            xt: x in topspace(top) = auto
            xU: x in Union(W) = by(L.subsetE, cv, xt)
            mu: (x in Union(W)) == any(x in u and u in W for u in subsets) = L.member_Union
            eu: any(x in u and u in W for u in subsets) = by(mu, xU)
            u, hu = choose(eu)
            xu: x in u = auto
            uW: u in W = auto
            ou: open_in(top, u) = by(blast, wo, uW)
            bb: all(implies(y in u, any(v in B and y in v and v <= u for v in subsets)) for y in points) = by(blast, Bb, ou)
            ev: any(v in B and x in v and v <= u for v in subsets) = by(blast, bb, xu)
            v, hv = choose(ev)
            vB: v in B = auto
            xv: x in v = auto
            vu: v <= u = auto
            mn: (v in N) == (v in B and any(u0 in W and v <= u0 for u0 in subsets)) = L.member_collect
            wu: any(u0 in W and v <= u0 for u0 in subsets) = by(blast, uW, vu)
            vN: v in N = by(blast, mn, vB, wu)
            kv: k(v) in W and v <= k(v) = by(blast, hk, vN)
            vk: v <= k(v) = auto
            xk: x in k(v) = by(L.subsetE, vk, xv)
            mi: (k(v) in image(k, N)) == any(k(v) == k(w) and w in N for w in subsets) = L.in_image
            wi: any(k(v) == k(w) and w in N for w in subsets) = by(blast, vN)
            kH: k(v) in H = by(mi, wi)
            mu2: (x in Union(H)) == any(x in A and A in H for A in subsets) = L.member_Union
            w2: any(x in A and A in H for A in subsets) = by(blast, xk, kH)
            r: x in Union(H) = by(mu2, w2)
    TH: topspace(top) <= Union(H) = L.subset_def
    return by(blast, cH, HW, TH)


@theorem(theory="spaces")
def second_countable_subtopology(top: "'a topology", s: Set[a]):
    """A subspace of a second countable space is second countable."""
    given(h=second_countable(top))
    show(second_countable(subtopology(top, s)))
    S = subtopology(top, s)
    dd: second_countable(top) == any(countable(B) and all(implies(v in B, open_in(top, v)) for v in subsets) and all(all(implies(open_in(top, u), implies(x in u, any(v in B and x in v and v <= u for v in subsets))) for x in points) for u in subsets) for B in families) = L.second_countable_def
    ex: any(countable(B) and all(implies(v in B, open_in(top, v)) for v in subsets) and all(all(implies(open_in(top, u), implies(x in u, any(v in B and x in v and v <= u for v in subsets))) for x in points) for u in subsets) for B in families) = by(blast, dd, h)
    B, hB = choose(ex)
    cB: countable(B) = auto
    Bo: all(implies(v in B, open_in(top, v)) for v in subsets) = auto
    Bb: all(all(implies(open_in(top, u), implies(x in u, any(v in B and x in v and v <= u for v in subsets))) for x in points) for u in subsets) = auto
    k = Fn["'a set", "'a set"](lambda v: v & s)
    C = image(k, B)
    cC: countable(C) = by(L.countable_image, cB)
    for v in subsets:
        if v in C:
            mi: (v in image(k, B)) == any(v == k(w) and w in B for w in subsets) = L.in_image
            vC: v in C = auto
            e: any(v == k(w) and w in B for w in subsets) = by(blast, mi, vC)
            w, hw = choose(e)
            wB: w in B = auto
            ve: v == k(w) = auto
            ke: k(w) == w & s = auto
            ve2: v == w & s = by(ve, ke)
            ow: open_in(top, w) = by(blast, Bo, wB)
            os: open_in(S, v) == any(open_in(top, t) and v == t & s for t in subsets) = L.open_in_subtopology
            r: open_in(S, v) = by(blast, os, ow, ve2)
    Co: all(implies(v in C, open_in(S, v)) for v in subsets) = auto
    for u in subsets:
        if open_in(S, u):
            for x in points:
                if x in u:
                    ou: open_in(S, u) = auto
                    xu: x in u = auto
                    os: open_in(S, u) == any(open_in(top, t) and u == t & s for t in subsets) = L.open_in_subtopology
                    et: any(open_in(top, t) and u == t & s for t in subsets) = by(blast, os, ou)
                    t, ht = choose(et)
                    ot: open_in(top, t) = auto
                    ue: u == t & s = auto
                    xts: x in t & s = by(ue, xu)
                    mi0: (x in t & s) == (x in t and x in s) = L.member_inter_iff
                    both: x in t and x in s = by(blast, mi0, xts)
                    xt: x in t = auto
                    xs: x in s = auto
                    bb: all(implies(y in t, any(v in B and y in v and v <= t for v in subsets)) for y in points) = by(blast, Bb, ot)
                    ev: any(v in B and x in v and v <= t for v in subsets) = by(blast, bb, xt)
                    v, hv = choose(ev)
                    vB: v in B = auto
                    xv: x in v = auto
                    vt: v <= t = auto
                    kv: k(v) == v & s = auto
                    mi1: (k(v) in image(k, B)) == any(k(v) == k(w) and w in B for w in subsets) = L.in_image
                    wi: any(k(v) == k(w) and w in B for w in subsets) = by(blast, vB)
                    kC: k(v) in C = by(mi1, wi)
                    mi2: (x in v & s) == (x in v and x in s) = L.member_inter_iff
                    x2: x in v & s = by(blast, mi2, xv, xs)
                    x3: x in k(v) = by(kv, x2)
                    for y in points:
                        if y in k(v):
                            yk: y in k(v) = auto
                            y2: y in v & s = by(kv, yk)
                            m3: (y in v & s) == (y in v and y in s) = L.member_inter_iff
                            y3: y in v and y in s = by(blast, m3, y2)
                            yv: y in v = auto
                            ys: y in s = auto
                            yt: y in t = by(L.subsetE, vt, yv)
                            m4: (y in t & s) == (y in t and y in s) = L.member_inter_iff
                            y4: y in t & s = by(blast, m4, yt, ys)
                            r: y in u = by(ue, y4)
                    ku: k(v) <= u = L.subset_def
                    p7: k(v) in C and x in k(v) and k(v) <= u = by(blast, kC, x3, ku)
                    r: any(v0 in C and x in v0 and v0 <= u for v0 in subsets) = by(witness=k(v))
    Cb: all(all(implies(open_in(S, u), implies(x in u, any(v in C and x in v and v <= u for v in subsets))) for x in points) for u in subsets) = auto
    ds: second_countable(S) == any(countable(B0) and all(implies(v in B0, open_in(S, v)) for v in subsets) and all(all(implies(open_in(S, u), implies(x in u, any(v in B0 and x in v and v <= u for v in subsets))) for x in points) for u in subsets) for B0 in families) = L.second_countable_def
    w: any(countable(B0) and all(implies(v in B0, open_in(S, v)) for v in subsets) and all(all(implies(open_in(S, u), implies(x in u, any(v in B0 and x in v and v <= u for v in subsets))) for x in points) for u in subsets) for B0 in families) = by(blast, cC, Co, Cb)
    return by(blast, ds, w)


@theorem(theory="spaces")
def second_countable_open_image(top: "'a topology", top2: "'b topology", f: "'a ⇒ 'b"):
    """The image of a second countable space under a continuous open surjection is second countable."""
    given(h=second_countable(top), hf=continuous_map(top, top2, f), ho=all(implies(open_in(top, u), open_in(top2, image(f, u))) for u in subsets), hs=image(f, topspace(top)) == topspace(top2))
    show(second_countable(top2))
    dd: second_countable(top) == any(countable(B) and all(implies(v in B, open_in(top, v)) for v in subsets) and all(all(implies(open_in(top, u), implies(x in u, any(v in B and x in v and v <= u for v in subsets))) for x in points) for u in subsets) for B in families) = L.second_countable_def
    ex: any(countable(B) and all(implies(v in B, open_in(top, v)) for v in subsets) and all(all(implies(open_in(top, u), implies(x in u, any(v in B and x in v and v <= u for v in subsets))) for x in points) for u in subsets) for B in families) = by(blast, dd, h)
    B, hB = choose(ex)
    cB: countable(B) = auto
    Bo: all(implies(v in B, open_in(top, v)) for v in subsets) = auto
    Bb: all(all(implies(open_in(top, u), implies(x in u, any(v in B and x in v and v <= u for v in subsets))) for x in points) for u in subsets) = auto
    k = Fn["'a set", "'b set"](lambda v: image(f, v))
    C = image(k, B)
    cC: countable(C) = by(L.countable_image, cB)
    for v in bsubsets:
        if v in C:
            mi: (v in image(k, B)) == any(v == k(w) and w in B for w in subsets) = L.in_image
            vC: v in C = auto
            e: any(v == k(w) and w in B for w in subsets) = by(blast, mi, vC)
            w, hw = choose(e)
            wB: w in B = auto
            ve: v == k(w) = auto
            ke: k(w) == image(f, w) = auto
            ve2: v == image(f, w) = by(ve, ke)
            ow: open_in(top, w) = by(blast, Bo, wB)
            oi: open_in(top2, image(f, w)) = by(blast, ho, ow)
            r: open_in(top2, v) = by(ve2, oi)
    Co: all(implies(v in C, open_in(top2, v)) for v in bsubsets) = auto
    for u in bsubsets:
        for y in bpoints:
            if open_in(top2, u):
                if y in u:
                    ou: open_in(top2, u) = auto
                    yu: y in u = auto
                    us: u <= topspace(top2) = by(L.open_in_subset, ou)
                    yt: y in topspace(top2) = by(L.subsetE, us, yu)
                    yi: y in image(f, topspace(top)) = by(hs, yt)
                    mi: (y in image(f, topspace(top))) == any(y == f(x) and x in topspace(top) for x in points) = L.in_image
                    ex2: any(y == f(x) and x in topspace(top) for x in points) = by(blast, mi, yi)
                    x, hx = choose(ex2)
                    ye: y == f(x) = auto
                    xt: x in topspace(top) = auto
                    P = {z for z in points if z in topspace(top) and f(z) in u}
                    oP: open_in(top, P) = by(L.continuous_map_open_preimage, hf, ou)
                    fxu: f(x) in u = by(ye, yu)
                    mp: (x in P) == (x in topspace(top) and f(x) in u) = L.member_collect
                    xP: x in P = by(blast, mp, xt, fxu)
                    bb0: all(implies(open_in(top, P), implies(z in P, any(v in B and z in v and v <= P for v in subsets))) for z in points) = Bb(P)
                    bb: implies(open_in(top, P), implies(x in P, any(v in B and x in v and v <= P for v in subsets))) = bb0(x)
                    ev: any(v in B and x in v and v <= P for v in subsets) = by(bb, oP, xP)
                    v, hv = choose(ev)
                    vB: v in B = auto
                    xv: x in v = auto
                    vP: v <= P = auto
                    kv: k(v) == image(f, v) = auto
                    mi1: (k(v) in image(k, B)) == any(k(v) == k(w) and w in B for w in subsets) = L.in_image
                    wi: any(k(v) == k(w) and w in B for w in subsets) = by(blast, vB)
                    kC: k(v) in C = by(mi1, wi)
                    mi2: (y in image(f, v)) == any(y == f(z) and z in v for z in points) = L.in_image
                    wi2: any(y == f(z) and z in v for z in points) = by(blast, ye, xv)
                    y2: y in image(f, v) = by(mi2, wi2)
                    y3: y in k(v) = by(kv, y2)
                    for b9 in bpoints:
                        if b9 in k(v):
                            bk: b9 in k(v) = auto
                            b2: b9 in image(f, v) = by(kv, bk)
                            m3: (b9 in image(f, v)) == any(b9 == f(z) and z in v for z in points) = L.in_image
                            e3: any(b9 == f(z) and z in v for z in points) = by(blast, m3, b2)
                            z, hz = choose(e3)
                            be: b9 == f(z) = auto
                            zv: z in v = auto
                            zP: z in P = by(L.subsetE, vP, zv)
                            m4: (z in P) == (z in topspace(top) and f(z) in u) = L.member_collect
                            fz: z in topspace(top) and f(z) in u = by(blast, m4, zP)
                            fzu: f(z) in u = auto
                            r: b9 in u = by(be, fzu)
                    ku: k(v) <= u = L.subset_def
                    p7: k(v) in C and y in k(v) and k(v) <= u = by(blast, kC, y3, ku)
                    r: any(v0 in C and y in v0 and v0 <= u for v0 in bsubsets) = by(witness=k(v))
    Cb: all(all(implies(open_in(top2, u), implies(y in u, any(v in C and y in v and v <= u for v in bsubsets))) for y in bpoints) for u in bsubsets) = auto
    ds: second_countable(top2) == any(countable(B0) and all(implies(v in B0, open_in(top2, v)) for v in bsubsets) and all(all(implies(open_in(top2, u), implies(y in u, any(v in B0 and y in v and v <= u for v in bsubsets))) for y in bpoints) for u in bsubsets) for B0 in bfamilies) = L.second_countable_def
    w: any(countable(B0) and all(implies(v in B0, open_in(top2, v)) for v in bsubsets) and all(all(implies(open_in(top2, u), implies(y in u, any(v in B0 and y in v and v <= u for v in bsubsets))) for y in bpoints) for u in bsubsets) for B0 in bfamilies) = by(blast, cC, Co, Cb)
    return by(blast, ds, w)


@theorem(theory="spaces")
def separable_space_image(top: "'a topology", top2: "'b topology", f: "'a ⇒ 'b"):
    """The image of a separable space under a continuous surjection is separable."""
    given(h=separable_space(top), hf=continuous_map(top, top2, f), hs=image(f, topspace(top)) == topspace(top2))
    show(separable_space(top2))
    sd: separable_space(top) == any(countable(c) and c <= topspace(top) and closure_of(top, c) == topspace(top) for c in subsets) = L.separable_space_def
    ex: any(countable(c) and c <= topspace(top) and closure_of(top, c) == topspace(top) for c in subsets) = by(blast, sd, h)
    c, hc = choose(ex)
    cc: countable(c) = auto
    ct: c <= topspace(top) = auto
    ce: closure_of(top, c) == topspace(top) = auto
    D = image(f, c)
    cD: countable(D) = by(L.countable_image, cc)
    for y in bpoints:
        if y in D:
            mi: (y in image(f, c)) == any(y == f(x) and x in c for x in points) = L.in_image
            yD: y in D = auto
            e: any(y == f(x) and x in c for x in points) = by(blast, mi, yD)
            x, hx = choose(e)
            ye: y == f(x) = auto
            xc: x in c = auto
            xt: x in topspace(top) = by(L.subsetE, ct, xc)
            fx: f(x) in topspace(top2) = by(L.continuous_map_in_topspace, hf, xt)
            r: y in topspace(top2) = by(ye, fx)
    DT: D <= topspace(top2) = L.subset_def
    cl: closure_of(top2, D) <= topspace(top2) = L.closure_of_subset_topspace
    for y in bpoints:
        if y in topspace(top2):
            yt: y in topspace(top2) = auto
            for t in bsubsets:
                if open_in(top2, t):
                    if y in t:
                        ot: open_in(top2, t) = auto
                        yT: y in t = auto
                        yi: y in image(f, topspace(top)) = by(hs, yt)
                        mi: (y in image(f, topspace(top))) == any(y == f(x) and x in topspace(top) for x in points) = L.in_image
                        ex2: any(y == f(x) and x in topspace(top) for x in points) = by(blast, mi, yi)
                        x, hx = choose(ex2)
                        ye: y == f(x) = auto
                        xt: x in topspace(top) = auto
                        P = {z for z in points if z in topspace(top) and f(z) in t}
                        oP: open_in(top, P) = by(L.continuous_map_open_preimage, hf, ot)
                        fxt: f(x) in t = by(ye, yT)
                        mp: (x in P) == (x in topspace(top) and f(x) in t) = L.member_collect
                        xP: x in P = by(blast, mp, xt, fxt)
                        xc: x in closure_of(top, c) = by(ce, xt)
                        ic: (x in closure_of(top, c)) == (x in topspace(top) and all(implies(open_in(top, s), implies(x in s, any(z in c and z in s for z in points))) for s in subsets)) = L.in_closure_of
                        both: x in topspace(top) and all(implies(open_in(top, s), implies(x in s, any(z in c and z in s for z in points))) for s in subsets) = by(blast, ic, xc)
                        al0: all(implies(open_in(top, s), implies(x in s, any(z in c and z in s for z in points))) for s in subsets) = auto
                        bb: implies(open_in(top, P), implies(x in P, any(z in c and z in P for z in points))) = al0(P)
                        ez: any(z in c and z in P for z in points) = by(bb, oP, xP)
                        z, hz = choose(ez)
                        zc: z in c = auto
                        zP: z in P = auto
                        m4: (z in P) == (z in topspace(top) and f(z) in t) = L.member_collect
                        fz: z in topspace(top) and f(z) in t = by(blast, m4, zP)
                        fzt: f(z) in t = auto
                        mi2: (f(z) in image(f, c)) == any(f(z) == f(w) and w in c for w in points) = L.in_image
                        wi2: any(f(z) == f(w) and w in c for w in points) = by(blast, zc)
                        fD: f(z) in D = by(mi2, wi2)
                        r: any(w in D and w in t for w in bpoints) = by(blast, fD, fzt)
            al: all(implies(open_in(top2, t), implies(y in t, any(w in D and w in t for w in bpoints))) for t in bsubsets) = auto
            ic2: (y in closure_of(top2, D)) == (y in topspace(top2) and all(implies(open_in(top2, t), implies(y in t, any(w in D and w in t for w in bpoints))) for t in bsubsets)) = L.in_closure_of
            r: y in closure_of(top2, D) = by(blast, ic2, yt, al)
    tc: topspace(top2) <= closure_of(top2, D) = L.subset_def
    eq: closure_of(top2, D) == topspace(top2) = by(L.subset_antisym, cl, tc)
    sd2: separable_space(top2) == any(countable(c0) and c0 <= topspace(top2) and closure_of(top2, c0) == topspace(top2) for c0 in bsubsets) = L.separable_space_def
    w: any(countable(c0) and c0 <= topspace(top2) and closure_of(top2, c0) == topspace(top2) for c0 in bsubsets) = by(blast, cD, DT, eq)
    return by(blast, sd2, w)


@theorem(theory="spaces")
def separable_space_prod(top: "'a topology", top2: "'b topology"):
    """A product of two separable spaces is separable."""
    given(h=separable_space(top), h2=separable_space(top2))
    show(separable_space(prod_topology(top, top2)))
    P = prod_topology(top, top2)
    sd: separable_space(top) == any(countable(c) and c <= topspace(top) and closure_of(top, c) == topspace(top) for c in subsets) = L.separable_space_def
    sd2: separable_space(top2) == any(countable(c) and c <= topspace(top2) and closure_of(top2, c) == topspace(top2) for c in bsubsets) = L.separable_space_def
    ex: any(countable(c) and c <= topspace(top) and closure_of(top, c) == topspace(top) for c in subsets) = by(blast, sd, h)
    ex2: any(countable(c) and c <= topspace(top2) and closure_of(top2, c) == topspace(top2) for c in bsubsets) = by(blast, sd2, h2)
    c, hc = choose(ex)
    d, hd = choose(ex2)
    cc: countable(c) = auto
    ct: c <= topspace(top) = auto
    ce: closure_of(top, c) == topspace(top) = auto
    dc: countable(d) = auto
    dt: d <= topspace(top2) = auto
    de: closure_of(top2, d) == topspace(top2) = auto
    D = {p for p in pair_points if pair_fst(p) in c and pair_snd(p) in d}
    cD: countable(D) = by(L.spaces_countable_pairs, cc, dc)
    tp: topspace(P) == {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)} = L.topspace_prod_topology
    for p in pair_points:
        if p in D:
            md: (p in D) == (pair_fst(p) in c and pair_snd(p) in d) = L.member_collect
            pd: p in D = auto
            both: pair_fst(p) in c and pair_snd(p) in d = by(blast, md, pd)
            a1: pair_fst(p) in c = auto
            a2: pair_snd(p) in d = auto
            b1: pair_fst(p) in topspace(top) = by(L.subsetE, ct, a1)
            b2: pair_snd(p) in topspace(top2) = by(L.subsetE, dt, a2)
            mt: (p in {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)}) == (pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)) = L.member_collect
            m1: p in {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)} = by(blast, mt, b1, b2)
            r: p in topspace(P) = by(tp, m1)
    DT: D <= topspace(P) = L.subset_def
    cl: closure_of(P, D) <= topspace(P) = L.closure_of_subset_topspace
    for p in pair_points:
        if p in topspace(P):
            pt: p in topspace(P) = auto
            m1: p in {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)} = by(tp, pt)
            mt: (p in {p for p in pair_points if pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)}) == (pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2)) = L.member_collect
            both: pair_fst(p) in topspace(top) and pair_snd(p) in topspace(top2) = by(blast, mt, m1)
            b1: pair_fst(p) in topspace(top) = auto
            b2: pair_snd(p) in topspace(top2) = auto
            for w in pair_sets:
                if open_in(P, w):
                    if p in w:
                        ow: open_in(P, w) = auto
                        pw: p in w = auto
                        rect: all(implies(q in w, any(any(open_in(top, u) and open_in(top2, v) and pair_fst(q) in u and pair_snd(q) in v and all(implies(pair_fst(z) in u, implies(pair_snd(z) in v, z in w)) for z in pair_points) for v in bsubsets) for u in subsets)) for q in pair_points) = by(L.open_in_prod_topology, ow)
                        eu: any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(z) in u, implies(pair_snd(z) in v, z in w)) for z in pair_points) for v in bsubsets) for u in subsets) = by(blast, rect, pw)
                        u, hu = choose(eu)
                        ev: any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(z) in u, implies(pair_snd(z) in v, z in w)) for z in pair_points) for v in bsubsets) = auto
                        v, hv = choose(ev)
                        ou: open_in(top, u) = auto
                        ov: open_in(top2, v) = auto
                        pu: pair_fst(p) in u = auto
                        pv: pair_snd(p) in v = auto
                        rc: all(implies(pair_fst(z) in u, implies(pair_snd(z) in v, z in w)) for z in pair_points) = auto
                        x1: pair_fst(p) in closure_of(top, c) = by(ce, b1)
                        x2: pair_snd(p) in closure_of(top2, d) = by(de, b2)
                        ic: (pair_fst(p) in closure_of(top, c)) == (pair_fst(p) in topspace(top) and all(implies(open_in(top, s), implies(pair_fst(p) in s, any(z in c and z in s for z in points))) for s in subsets)) = L.in_closure_of
                        k1: pair_fst(p) in topspace(top) and all(implies(open_in(top, s), implies(pair_fst(p) in s, any(z in c and z in s for z in points))) for s in subsets) = by(blast, ic, x1)
                        al1: all(implies(open_in(top, s), implies(pair_fst(p) in s, any(z in c and z in s for z in points))) for s in subsets) = auto
                        ic2: (pair_snd(p) in closure_of(top2, d)) == (pair_snd(p) in topspace(top2) and all(implies(open_in(top2, s), implies(pair_snd(p) in s, any(z in d and z in s for z in bpoints))) for s in bsubsets)) = L.in_closure_of
                        k2: pair_snd(p) in topspace(top2) and all(implies(open_in(top2, s), implies(pair_snd(p) in s, any(z in d and z in s for z in bpoints))) for s in bsubsets) = by(blast, ic2, x2)
                        al2: all(implies(open_in(top2, s), implies(pair_snd(p) in s, any(z in d and z in s for z in bpoints))) for s in bsubsets) = auto
                        ea: any(z in c and z in u for z in points) = by(blast, al1, ou, pu)
                        eb: any(z in d and z in v for z in bpoints) = by(blast, al2, ov, pv)
                        a, ha = choose(ea)
                        b, hb = choose(eb)
                        q = Pair(a, b)
                        g1: pair_fst(Pair(a, b)) == a = L.pair_fst_def_1
                        g2: pair_snd(Pair(a, b)) == b = L.pair_snd_def_1
                        ac: a in c = auto
                        au: a in u = auto
                        bd: b in d = auto
                        bv: b in v = auto
                        f1: pair_fst(q) in c = by(g1, ac)
                        f2: pair_snd(q) in d = by(g2, bd)
                        f3: pair_fst(q) in u = by(g1, au)
                        f4: pair_snd(q) in v = by(g2, bv)
                        md: (q in D) == (pair_fst(q) in c and pair_snd(q) in d) = L.member_collect
                        qD: q in D = by(blast, md, f1, f2)
                        qw: q in w = by(blast, rc, f3, f4)
                        r: any(z in D and z in w for z in pair_points) = by(blast, qD, qw)
            al: all(implies(open_in(P, w), implies(p in w, any(z in D and z in w for z in pair_points))) for w in pair_sets) = auto
            icP: (p in closure_of(P, D)) == (p in topspace(P) and all(implies(open_in(P, w), implies(p in w, any(z in D and z in w for z in pair_points))) for w in pair_sets)) = L.in_closure_of
            r: p in closure_of(P, D) = by(blast, icP, pt, al)
    tc: topspace(P) <= closure_of(P, D) = L.subset_def
    eq: closure_of(P, D) == topspace(P) = by(L.subset_antisym, cl, tc)
    sdP: separable_space(P) == any(countable(c0) and c0 <= topspace(P) and closure_of(P, c0) == topspace(P) for c0 in pair_sets) = L.separable_space_def
    p7: countable(D) and D <= topspace(P) and closure_of(P, D) == topspace(P) = by(blast, cD, DT, eq)
    w: any(countable(c0) and c0 <= topspace(P) and closure_of(P, c0) == topspace(P) for c0 in pair_sets) = by(witness=D)
    return by(blast, sdP, w)


@register_domain("setpairs")
def _setpairs(_compiler, _node):
    return Domain(TConst("prod", setT(TVar("a")), setT(TVar("b"))))


@theorem(theory="spaces")
def second_countable_prod(top: "'a topology", top2: "'b topology"):
    """A product of two second countable spaces is second countable."""
    given(h=second_countable(top), h2=second_countable(top2))
    show(second_countable(prod_topology(top, top2)))
    P = prod_topology(top, top2)
    dd: second_countable(top) == any(countable(B) and all(implies(v in B, open_in(top, v)) for v in subsets) and all(all(implies(open_in(top, u), implies(x in u, any(v in B and x in v and v <= u for v in subsets))) for x in points) for u in subsets) for B in families) = L.second_countable_def
    ex: any(countable(B) and all(implies(v in B, open_in(top, v)) for v in subsets) and all(all(implies(open_in(top, u), implies(x in u, any(v in B and x in v and v <= u for v in subsets))) for x in points) for u in subsets) for B in families) = by(blast, dd, h)
    B, hB = choose(ex)
    dd2: second_countable(top2) == any(countable(C) and all(implies(v in C, open_in(top2, v)) for v in bsubsets) and all(all(implies(open_in(top2, u), implies(y in u, any(v in C and y in v and v <= u for v in bsubsets))) for y in bpoints) for u in bsubsets) for C in bfamilies) = L.second_countable_def
    ex2: any(countable(C) and all(implies(v in C, open_in(top2, v)) for v in bsubsets) and all(all(implies(open_in(top2, u), implies(y in u, any(v in C and y in v and v <= u for v in bsubsets))) for y in bpoints) for u in bsubsets) for C in bfamilies) = by(blast, dd2, h2)
    C, hC = choose(ex2)
    cB: countable(B) = auto
    Bo: all(implies(v in B, open_in(top, v)) for v in subsets) = auto
    Bb: all(all(implies(open_in(top, u), implies(x in u, any(v in B and x in v and v <= u for v in subsets))) for x in points) for u in subsets) = auto
    cC: countable(C) = auto
    Co: all(implies(v in C, open_in(top2, v)) for v in bsubsets) = auto
    Cb: all(all(implies(open_in(top2, u), implies(y in u, any(v in C and y in v and v <= u for v in bsubsets))) for y in bpoints) for u in bsubsets) = auto
    K = {q for q in setpairs if pair_fst(q) in B and pair_snd(q) in C}
    cK: countable(K) = by(L.spaces_countable_pairs, cB, cC)
    r = Fn["('a set, 'b set) prod", "('a, 'b) prod set"](lambda q: {p for p in pair_points if pair_fst(p) in pair_fst(q) and pair_snd(p) in pair_snd(q)})
    D = image(r, K)
    cD: countable(D) = by(L.countable_image, cK)
    for w in pair_sets:
        if w in D:
            mi: (w in image(r, K)) == any(w == r(q) and q in K for q in setpairs) = L.in_image
            wD: w in D = auto
            e: any(w == r(q) and q in K for q in setpairs) = by(blast, mi, wD)
            q, hq = choose(e)
            qK: q in K = auto
            we: w == r(q) = auto
            mk: (q in K) == (pair_fst(q) in B and pair_snd(q) in C) = L.member_collect
            both: pair_fst(q) in B and pair_snd(q) in C = by(blast, mk, qK)
            q1: pair_fst(q) in B = auto
            q2: pair_snd(q) in C = auto
            o1: open_in(top, pair_fst(q)) = by(blast, Bo, q1)
            o2: open_in(top2, pair_snd(q)) = by(blast, Co, q2)
            o3: open_in(P, {p for p in pair_points if pair_fst(p) in pair_fst(q) and pair_snd(p) in pair_snd(q)}) = by(L.open_in_prod_rectangle, o1, o2)
            re: r(q) == {p for p in pair_points if pair_fst(p) in pair_fst(q) and pair_snd(p) in pair_snd(q)} = auto
            r9: open_in(P, w) = by(we, re, o3)
    Do: all(implies(w in D, open_in(P, w)) for w in pair_sets) = auto
    for w in pair_sets:
        for p in pair_points:
            if open_in(P, w):
                if p in w:
                    ow: open_in(P, w) = auto
                    pw: p in w = auto
                    rect: all(implies(q in w, any(any(open_in(top, u) and open_in(top2, v) and pair_fst(q) in u and pair_snd(q) in v and all(implies(pair_fst(z) in u, implies(pair_snd(z) in v, z in w)) for z in pair_points) for v in bsubsets) for u in subsets)) for q in pair_points) = by(L.open_in_prod_topology, ow)
                    eu: any(any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(z) in u, implies(pair_snd(z) in v, z in w)) for z in pair_points) for v in bsubsets) for u in subsets) = by(blast, rect, pw)
                    u, hu = choose(eu)
                    ev: any(open_in(top, u) and open_in(top2, v) and pair_fst(p) in u and pair_snd(p) in v and all(implies(pair_fst(z) in u, implies(pair_snd(z) in v, z in w)) for z in pair_points) for v in bsubsets) = auto
                    v, hv = choose(ev)
                    ou: open_in(top, u) = auto
                    ov: open_in(top2, v) = auto
                    pu: pair_fst(p) in u = auto
                    pv: pair_snd(p) in v = auto
                    rc: all(implies(pair_fst(z) in u, implies(pair_snd(z) in v, z in w)) for z in pair_points) = auto
                    bb0: all(implies(open_in(top, u), implies(x in u, any(v0 in B and x in v0 and v0 <= u for v0 in subsets))) for x in points) = Bb(u)
                    bb1: implies(open_in(top, u), implies(pair_fst(p) in u, any(v0 in B and pair_fst(p) in v0 and v0 <= u for v0 in subsets))) = bb0(pair_fst(p))
                    ea: any(v0 in B and pair_fst(p) in v0 and v0 <= u for v0 in subsets) = by(bb1, ou, pu)
                    a, ha = choose(ea)
                    cc0: all(implies(open_in(top2, v), implies(y in v, any(v0 in C and y in v0 and v0 <= v for v0 in bsubsets))) for y in bpoints) = Cb(v)
                    cc1: implies(open_in(top2, v), implies(pair_snd(p) in v, any(v0 in C and pair_snd(p) in v0 and v0 <= v for v0 in bsubsets))) = cc0(pair_snd(p))
                    eb: any(v0 in C and pair_snd(p) in v0 and v0 <= v for v0 in bsubsets) = by(cc1, ov, pv)
                    b, hb = choose(eb)
                    aB: a in B = auto
                    pa: pair_fst(p) in a = auto
                    au: a <= u = auto
                    bC: b in C = auto
                    pb: pair_snd(p) in b = auto
                    bv: b <= v = auto
                    q = Pair(a, b)
                    g1: pair_fst(Pair(a, b)) == a = L.pair_fst_def_1
                    g2: pair_snd(Pair(a, b)) == b = L.pair_snd_def_1
                    f1: pair_fst(q) in B = by(g1, aB)
                    f2: pair_snd(q) in C = by(g2, bC)
                    mk: (q in K) == (pair_fst(q) in B and pair_snd(q) in C) = L.member_collect
                    qK: q in K = by(blast, mk, f1, f2)
                    mi: (r(q) in image(r, K)) == any(r(q) == r(q0) and q0 in K for q0 in setpairs) = L.in_image
                    wi: any(r(q) == r(q0) and q0 in K for q0 in setpairs) = by(blast, qK)
                    rD: r(q) in D = by(mi, wi)
                    re: r(q) == {z for z in pair_points if pair_fst(z) in pair_fst(q) and pair_snd(z) in pair_snd(q)} = auto
                    mp: (p in {z for z in pair_points if pair_fst(z) in pair_fst(q) and pair_snd(z) in pair_snd(q)}) == (pair_fst(p) in pair_fst(q) and pair_snd(p) in pair_snd(q)) = L.member_collect
                    h1: pair_fst(p) in pair_fst(q) = by(g1, pa)
                    h9: pair_snd(p) in pair_snd(q) = by(g2, pb)
                    pr0: p in {z for z in pair_points if pair_fst(z) in pair_fst(q) and pair_snd(z) in pair_snd(q)} = by(blast, mp, h1, h9)
                    pr: p in r(q) = by(re, pr0)
                    for z in pair_points:
                        if z in r(q):
                            zr: z in r(q) = auto
                            z0: z in {z9 for z9 in pair_points if pair_fst(z9) in pair_fst(q) and pair_snd(z9) in pair_snd(q)} = by(re, zr)
                            mz: (z in {z9 for z9 in pair_points if pair_fst(z9) in pair_fst(q) and pair_snd(z9) in pair_snd(q)}) == (pair_fst(z) in pair_fst(q) and pair_snd(z) in pair_snd(q)) = L.member_collect
                            zz: pair_fst(z) in pair_fst(q) and pair_snd(z) in pair_snd(q) = by(blast, mz, z0)
                            z1: pair_fst(z) in pair_fst(q) = auto
                            z2: pair_snd(z) in pair_snd(q) = auto
                            z3: pair_fst(z) in a = by(g1, z1)
                            z4: pair_snd(z) in b = by(g2, z2)
                            z5: pair_fst(z) in u = by(L.subsetE, au, z3)
                            z6: pair_snd(z) in v = by(L.subsetE, bv, z4)
                            r9: z in w = by(blast, rc, z5, z6)
                    rw: r(q) <= w = L.subset_def
                    p7: r(q) in D and p in r(q) and r(q) <= w = by(blast, rD, pr, rw)
                    g: any(v0 in D and p in v0 and v0 <= w for v0 in pair_sets) = by(witness=r(q))
    Db: all(all(implies(open_in(P, w), implies(p in w, any(v in D and p in v and v <= w for v in pair_sets))) for p in pair_points) for w in pair_sets) = auto
    ds: second_countable(P) == any(countable(B0) and all(implies(v in B0, open_in(P, v)) for v in pair_sets) and all(all(implies(open_in(P, u), implies(x in u, any(v in B0 and x in v and v <= u for v in pair_sets))) for x in pair_points) for u in pair_sets) for B0 in pair_families) = L.second_countable_def
    p9: countable(D) and all(implies(v in D, open_in(P, v)) for v in pair_sets) and all(all(implies(open_in(P, u), implies(x in u, any(v in D and x in v and v <= u for v in pair_sets))) for x in pair_points) for u in pair_sets) = by(blast, cD, Do, Db)
    w9: any(countable(B0) and all(implies(v in B0, open_in(P, v)) for v in pair_sets) and all(all(implies(open_in(P, u), implies(x in u, any(v in B0 and x in v and v <= u for v in pair_sets))) for x in pair_points) for u in pair_sets) for B0 in pair_families) = by(witness=D)
    return by(blast, ds, w9)


@theorem(theory="spaces")
def second_countable_euclideanreal():
    """The real line is second countable: the intervals with rational ends form a basis."""
    show(second_countable(euclideanreal))
    Q = {x for x in real if rational(x)}
    cQ: countable(Q) = L.spaces_countable_rational
    K = {q for q in rpairs if pair_fst(q) in Q and pair_snd(q) in Q}
    cK: countable(K) = by(L.spaces_countable_pairs, cQ, cQ)
    r = Fn["(real, real) prod", "real set"](lambda q: {y for y in real if pair_fst(q) < y and y < pair_snd(q)})
    D = image(r, K)
    cD: countable(D) = by(L.countable_image, cK)
    for w in rsubsets:
        if w in D:
            mi: (w in image(r, K)) == any(w == r(q) and q in K for q in rpairs) = L.in_image
            wD: w in D = auto
            e: any(w == r(q) and q in K for q in rpairs) = by(blast, mi, wD)
            q, hq = choose(e)
            we: w == r(q) = auto
            o0: real_open(real_open_interval(pair_fst(q), pair_snd(q))) = L.real_open_real_interval
            ie: real_open_interval(pair_fst(q), pair_snd(q)) == {y for y in real if pair_fst(q) < y and y < pair_snd(q)} = L.real_open_interval_def
            re: r(q) == {y for y in real if pair_fst(q) < y and y < pair_snd(q)} = auto
            o1: real_open(w) = by(we, re, ie, o0)
            r9: open_in(euclideanreal, w) = by(L.open_in_euclideanreal, o1)
    Do: all(implies(w in D, open_in(euclideanreal, w)) for w in rsubsets) = auto
    for u in rsubsets:
        for x in real:
            if open_in(euclideanreal, u):
                if x in u:
                    ou: open_in(euclideanreal, u) = auto
                    xu: x in u = auto
                    ro: real_open(u) = by(L.open_in_euclideanreal, ou)
                    rd: real_open(u) == all(implies(y in u, any(0 < e and all(implies(abs(z - y) < e, z in u) for z in real) for e in real)) for y in real) = L.real_open_def
                    al: all(implies(y in u, any(0 < e and all(implies(abs(z - y) < e, z in u) for z in real) for e in real)) for y in real) = by(blast, rd, ro)
                    ee: any(0 < e and all(implies(abs(z - x) < e, z in u) for z in real) for e in real) = by(blast, al, xu)
                    e, he = choose(ee)
                    ep: 0 < e = auto
                    ball: all(implies(abs(z - x) < e, z in u) for z in real) = auto
                    l1: x - e < x = by(linarith, ep)
                    l2: x < x + e = by(linarith, ep)
                    q1: any(rational(a) and x - e < a and a < x for a in real) = by(L.spaces_rational_between, l1)
                    q2: any(rational(b) and x < b and b < x + e for b in real) = by(L.spaces_rational_between, l2)
                    a, ha = choose(q1)
                    b, hb = choose(q2)
                    ra: rational(a) = auto
                    rb: rational(b) = auto
                    a1: x - e < a = auto
                    a2: a < x = auto
                    b1: x < b = auto
                    b2: b < x + e = auto
                    q = Pair(a, b)
                    g1: pair_fst(Pair(a, b)) == a = L.pair_fst_def_1
                    g2: pair_snd(Pair(a, b)) == b = L.pair_snd_def_1
                    ma: (a in Q) == rational(a) = L.member_collect
                    mb: (b in Q) == rational(b) = L.member_collect
                    aQ: a in Q = by(blast, ma, ra)
                    bQ: b in Q = by(blast, mb, rb)
                    f1: pair_fst(q) in Q = by(g1, aQ)
                    f2: pair_snd(q) in Q = by(g2, bQ)
                    mk: (q in K) == (pair_fst(q) in Q and pair_snd(q) in Q) = L.member_collect
                    qK: q in K = by(blast, mk, f1, f2)
                    mi: (r(q) in image(r, K)) == any(r(q) == r(q0) and q0 in K for q0 in rpairs) = L.in_image
                    wi: any(r(q) == r(q0) and q0 in K for q0 in rpairs) = by(blast, qK)
                    rD: r(q) in D = by(mi, wi)
                    re: r(q) == {y for y in real if pair_fst(q) < y and y < pair_snd(q)} = auto
                    mx: (x in {y for y in real if pair_fst(q) < y and y < pair_snd(q)}) == (pair_fst(q) < x and x < pair_snd(q)) = L.member_collect
                    h1: pair_fst(q) < x = by(g1, a2)
                    h9: x < pair_snd(q) = by(g2, b1)
                    x0: x in {y for y in real if pair_fst(q) < y and y < pair_snd(q)} = by(blast, mx, h1, h9)
                    xr: x in r(q) = by(re, x0)
                    for z in real:
                        if z in r(q):
                            zr: z in r(q) = auto
                            z0: z in {y for y in real if pair_fst(q) < y and y < pair_snd(q)} = by(re, zr)
                            mz: (z in {y for y in real if pair_fst(q) < y and y < pair_snd(q)}) == (pair_fst(q) < z and z < pair_snd(q)) = L.member_collect
                            zz: pair_fst(q) < z and z < pair_snd(q) = by(blast, mz, z0)
                            z1: pair_fst(q) < z = auto
                            z2: z < pair_snd(q) = auto
                            z3: a < z = by(g1, z1)
                            z4: z < b = by(g2, z2)
                            lo: -e < z - x = by(linarith, a1, z3)
                            hi: z - x < e = by(linarith, b2, z4)
                            both: -e < z - x and z - x < e = auto
                            ab: abs(z - x) < e = by(L.real_abs_lt, both)
                            r9: z in u = by(blast, ball, ab)
                    ru: r(q) <= u = L.subset_def
                    p7: r(q) in D and x in r(q) and r(q) <= u = by(blast, rD, xr, ru)
                    g: any(v0 in D and x in v0 and v0 <= u for v0 in rsubsets) = by(witness=r(q))
    Db: all(all(implies(open_in(euclideanreal, u), implies(x in u, any(v in D and x in v and v <= u for v in rsubsets))) for x in real) for u in rsubsets) = auto
    ds: second_countable(euclideanreal) == any(countable(B0) and all(implies(v in B0, open_in(euclideanreal, v)) for v in rsubsets) and all(all(implies(open_in(euclideanreal, u), implies(x in u, any(v in B0 and x in v and v <= u for v in rsubsets))) for x in real) for u in rsubsets) for B0 in rfamilies) = L.second_countable_def
    p9: countable(D) and all(implies(v in D, open_in(euclideanreal, v)) for v in rsubsets) and all(all(implies(open_in(euclideanreal, u), implies(x in u, any(v in D and x in v and v <= u for v in rsubsets))) for x in real) for u in rsubsets) = by(blast, cD, Do, Db)
    w9: any(countable(B0) and all(implies(v in B0, open_in(euclideanreal, v)) for v in rsubsets) and all(all(implies(open_in(euclideanreal, u), implies(x in u, any(v in B0 and x in v and v <= u for v in rsubsets))) for x in real) for u in rsubsets) for B0 in rfamilies) = by(witness=D)
    return by(blast, ds, w9)


@theorem(theory="spaces")
def compact_in_closed_inter(top: "'a topology", c: Set[a], s: Set[a]):
    """The intersection of a compact set with a closed set is compact."""
    given(hc=compact_in(top, c), hs=closed_in(top, s))
    show(compact_in(top, c & s))
    ct: c <= topspace(top) = L.compact_in_subset_topspace
    for y in points:
        if y in c & s:
            m0: (y in c & s) == (y in c and y in s) = L.member_inter_iff
            yC: y in c & s = auto
            yy: y in c and y in s = by(blast, m0, yC)
            r1: y in c = auto
    Cc: c & s <= c = L.subset_def
    od: closed_in(top, s) == (s <= topspace(top) and open_in(top, diff(topspace(top), s))) = L.closed_in_def
    T = subtopology(top, c)
    k1: compact_in(T, c) == (compact_in(top, c) and c <= c) = L.compact_in_subtopology
    su: c <= c = L.subset_refl
    k2: compact_in(T, c) = by(blast, k1, hc, su)
    cl: closed_in(T, c & s) == any(closed_in(top, t) and c & s == t & c for t in subsets) = L.closed_in_subtopology
    ie: c & s == s & c = by(L.inter_comm)
    w: any(closed_in(top, t) and c & s == t & c for t in subsets) = by(blast, hs, ie)
    cT: closed_in(T, c & s) = by(blast, cl, w)
    k3: compact_in(T, c & s) = by(L.compact_in_closed_subset, k2, cT, Cc)
    k4: compact_in(T, c & s) == (compact_in(top, c & s) and c & s <= c) = L.compact_in_subtopology
    return by(blast, k4, k3)


# Local compactness.

@theorem(theory="spaces")
def compact_imp_locally_compact_space(top: "'a topology"):
    """A compact space is locally compact."""
    given(h=compact_space(top))
    show(locally_compact_space(top))
    cd: compact_space(top) == compact_in(top, topspace(top)) = L.compact_space_def
    k: compact_in(top, topspace(top)) = by(blast, cd, h)
    o: open_in(top, topspace(top)) = L.open_in_topspace
    for x in points:
        if x in topspace(top):
            xt: x in topspace(top) = auto
            su: topspace(top) <= topspace(top) = L.subset_refl
            p: open_in(top, topspace(top)) and compact_in(top, topspace(top)) and x in topspace(top) and topspace(top) <= topspace(top) = by(blast, o, k, xt, su)
            w: any(compact_in(top, c) and x in topspace(top) and topspace(top) <= c and open_in(top, topspace(top)) for c in subsets) = by(witness=topspace(top))
            g: any(any(open_in(top, u) and compact_in(top, c) and x in u and u <= c for c in subsets) for u in subsets) = by(blast, p)
    al: all(implies(x in topspace(top), any(any(open_in(top, u) and compact_in(top, c) and x in u and u <= c for c in subsets) for u in subsets)) for x in points) = auto
    ld: locally_compact_space(top) == all(implies(x in topspace(top), any(any(open_in(top, u) and compact_in(top, c) and x in u and u <= c for c in subsets) for u in subsets)) for x in points) = L.locally_compact_space_def
    return by(blast, ld, al)


@theorem(theory="spaces")
def locally_compact_space_euclideanreal():
    """The real line is locally compact."""
    show(locally_compact_space(euclideanreal))
    te: topspace(euclideanreal) == Set[real].univ = L.topspace_euclideanreal
    for x in real:
        if x in topspace(euclideanreal):
            U = {y for y in real if x - 1 < y and y < x + 1}
            C = {y for y in real if x - 1 <= y and y <= x + 1}
            o0: real_open(real_open_interval(x - 1, x + 1)) = L.real_open_real_interval
            ie: real_open_interval(x - 1, x + 1) == U = L.real_open_interval_def
            o1: real_open(U) = by(ie, o0)
            o2: open_in(euclideanreal, U) = by(L.open_in_euclideanreal, o1)
            k: compact_in(euclideanreal, C) = L.compact_in_euclideanreal_interval
            mx: (x in U) == (x - 1 < x and x < x + 1) = L.member_collect
            a: x - 1 < x = linarith
            b: x < x + 1 = linarith
            xU: x in U = by(blast, mx, a, b)
            for y in real:
                if y in U:
                    m1: (y in U) == (x - 1 < y and y < x + 1) = L.member_collect
                    yu: y in U = auto
                    bb: x - 1 < y and y < x + 1 = by(blast, m1, yu)
                    b1: x - 1 < y = auto
                    b2: y < x + 1 = auto
                    c1: x - 1 <= y = by(linarith, b1)
                    c2: y <= x + 1 = by(linarith, b2)
                    m2: (y in C) == (x - 1 <= y and y <= x + 1) = L.member_collect
                    r: y in C = by(blast, m2, c1, c2)
            su: U <= C = L.subset_def
            p: open_in(euclideanreal, U) and compact_in(euclideanreal, C) and x in U and U <= C = by(blast, o2, k, xU, su)
            w: any(open_in(euclideanreal, U) and compact_in(euclideanreal, c) and x in U and U <= c for c in rsubsets) = by(witness=C)
            g: any(any(open_in(euclideanreal, u) and compact_in(euclideanreal, c) and x in u and u <= c for c in rsubsets) for u in rsubsets) = by(witness=U)
    al: all(implies(x in topspace(euclideanreal), any(any(open_in(euclideanreal, u) and compact_in(euclideanreal, c) and x in u and u <= c for c in rsubsets) for u in rsubsets)) for x in real) = auto
    ld: locally_compact_space(euclideanreal) == all(implies(x in topspace(euclideanreal), any(any(open_in(euclideanreal, u) and compact_in(euclideanreal, c) and x in u and u <= c for c in rsubsets) for u in rsubsets)) for x in real) = L.locally_compact_space_def
    return by(blast, ld, al)


@theorem(theory="spaces")
def locally_compact_space_closed_subtopology(top: "'a topology", s: Set[a]):
    """A closed subspace of a locally compact space is locally compact."""
    given(h=locally_compact_space(top), hs=closed_in(top, s))
    show(locally_compact_space(subtopology(top, s)))
    S = subtopology(top, s)
    ld: locally_compact_space(top) == all(implies(x in topspace(top), any(any(open_in(top, u) and compact_in(top, c) and x in u and u <= c for c in subsets) for u in subsets)) for x in points) = L.locally_compact_space_def
    al: all(implies(x in topspace(top), any(any(open_in(top, u) and compact_in(top, c) and x in u and u <= c for c in subsets) for u in subsets)) for x in points) = by(blast, ld, h)
    ts: topspace(S) == topspace(top) & s = L.topspace_subtopology
    for x in points:
        if x in topspace(S):
            xS: x in topspace(S) = auto
            x0: x in topspace(top) & s = by(ts, xS)
            mi: (x in topspace(top) & s) == (x in topspace(top) and x in s) = L.member_inter_iff
            both: x in topspace(top) and x in s = by(blast, mi, x0)
            xt: x in topspace(top) = auto
            xs: x in s = auto
            eu: any(any(open_in(top, u) and compact_in(top, c) and x in u and u <= c for c in subsets) for u in subsets) = by(blast, al, xt)
            u, hu = choose(eu)
            ec: any(open_in(top, u) and compact_in(top, c) and x in u and u <= c for c in subsets) = auto
            c, hc = choose(ec)
            ou: open_in(top, u) = auto
            kc: compact_in(top, c) = auto
            xu: x in u = auto
            uc: u <= c = auto
            U = u & s
            C = c & s
            od: open_in(S, U) == any(open_in(top, t) and U == t & s for t in subsets) = L.open_in_subtopology
            ue: U == u & s = auto
            wo: any(open_in(top, t) and U == t & s for t in subsets) = by(blast, ou, ue)
            oU: open_in(S, U) = by(blast, od, wo)
            ct: c <= topspace(top) = L.compact_in_subset_topspace
            for y in points:
                if y in C:
                    m0: (y in c & s) == (y in c and y in s) = L.member_inter_iff
                    yC: y in c & s = auto
                    yy: y in c and y in s = by(blast, m0, yC)
                    r1: y in c = auto
            Cc: C <= c = L.subset_def
            for y in points:
                if y in C:
                    m0: (y in c & s) == (y in c and y in s) = L.member_inter_iff
                    yC: y in c & s = auto
                    yy: y in c and y in s = by(blast, m0, yC)
                    r2: y in s = auto
            Cs: C <= s = L.subset_def
            k1: compact_in(top, C) = by(L.compact_in_closed_inter, kc, hs)
            sd: compact_in(S, C) == (compact_in(top, C) and C <= s) = L.compact_in_subtopology
            kS: compact_in(S, C) = by(blast, sd, k1, Cs)
            m1: (x in u & s) == (x in u and x in s) = L.member_inter_iff
            xU: x in U = by(blast, m1, xu, xs)
            for y in points:
                if y in U:
                    yU: y in u & s = auto
                    m2: (y in u & s) == (y in u and y in s) = L.member_inter_iff
                    yy: y in u and y in s = by(blast, m2, yU)
                    y1: y in u = auto
                    y2: y in s = auto
                    y3: y in c = by(L.subsetE, uc, y1)
                    m3: (y in c & s) == (y in c and y in s) = L.member_inter_iff
                    r: y in C = by(blast, m3, y3, y2)
            su: U <= C = L.subset_def
            p: open_in(S, U) and compact_in(S, C) and x in U and U <= C = by(blast, oU, kS, xU, su)
            w: any(open_in(S, U) and compact_in(S, d) and x in U and U <= d for d in subsets) = by(witness=C)
            g: any(any(open_in(S, v) and compact_in(S, d) and x in v and v <= d for d in subsets) for v in subsets) = by(witness=U)
    al2: all(implies(x in topspace(S), any(any(open_in(S, v) and compact_in(S, d) and x in v and v <= d for d in subsets) for v in subsets)) for x in points) = auto
    ld2: locally_compact_space(S) == all(implies(x in topspace(S), any(any(open_in(S, v) and compact_in(S, d) and x in v and v <= d for d in subsets) for v in subsets)) for x in points) = L.locally_compact_space_def
    return by(blast, ld2, al2)


# Statements of the theorems above (generated).
NEW += [
    ('prod_topology', {'name': 'open_in_subopen', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'open_in top s ⟷ (∀x. x ∈ s ⟶ (∃t. open_in top t ∧ x ∈ t ∧ t ⊆ s))'}),
    ('open_in_subopen', {'name': 'closed_in_subset', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'closed_in top s ⟶ s ⊆ topspace top'}),
    ('closed_in_subset', {'name': 'closed_in_empty', 'ty': 'thm', 'vars': {'top': "'a topology"}, 'prop': 'closed_in top ∅'}),
    ('closed_in_empty', {'name': 'closed_in_topspace', 'ty': 'thm', 'vars': {'top': "'a topology"}, 'prop': 'closed_in top (topspace top)'}),
    ('closed_in_topspace', {'name': 'closed_in_union', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set", 't': "'a set"}, 'prop': 'closed_in top s ⟶ closed_in top t ⟶ closed_in top (s ∪ t)'}),
    ('closed_in_union', {'name': 'closed_in_Inter', 'ty': 'thm', 'vars': {'top': "'a topology", 'k': "'a set set"}, 'prop': '¬(k = ∅) ⟶ (∀s. s ∈ k ⟶ closed_in top s) ⟶ closed_in top (⋂k)'}),
    ('closed_in_Inter', {'name': 'closed_in_inter', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set", 't': "'a set"}, 'prop': 'closed_in top s ⟶ closed_in top t ⟶ closed_in top (s ∩ t)'}),
    ('closed_in_inter', {'name': 'open_in_closed_in_eq', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'open_in top s ⟷ s ⊆ topspace top ∧ closed_in top (diff (topspace top) s)'}),
    ('open_in_closed_in_eq', {'name': 'open_in_diff', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set", 't': "'a set"}, 'prop': 'open_in top s ⟶ closed_in top t ⟶ open_in top (diff s t)'}),
    ('open_in_diff', {'name': 'closed_in_diff', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set", 't': "'a set"}, 'prop': 'closed_in top s ⟶ open_in top t ⟶ closed_in top (diff s t)'}),
    ('closed_in_diff', {'name': 'closed_in_Union', 'ty': 'thm', 'vars': {'top': "'a topology", 'k': "'a set set"}, 'prop': 'finite k ⟶ (∀s. s ∈ k ⟶ closed_in top s) ⟶ closed_in top (⋃k)'}),
    ('closed_in_Union', {'name': 'istopology_subtopology', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'istopology ({u. ∃t. open_in top t ∧ u = t ∩ s})'}),
    ('istopology_subtopology', {'name': 'open_in_subtopology', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set", 'u': "'a set"}, 'prop': 'open_in (subtopology top s) u ⟷ (∃t. open_in top t ∧ u = t ∩ s)'}),
    ('open_in_subtopology', {'name': 'topspace_subtopology', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'topspace (subtopology top s) = topspace top ∩ s'}),
    ('topspace_subtopology', {'name': 'closed_in_subtopology', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set", 'u': "'a set"}, 'prop': 'closed_in (subtopology top s) u ⟷ (∃c. closed_in top c ∧ u = c ∩ s)'}),
    ('closed_in_subtopology', {'name': 'open_in_subtopology_inter', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set", 't': "'a set"}, 'prop': 'open_in top t ⟶ open_in (subtopology top s) (t ∩ s)'}),
    ('open_in_subtopology_inter', {'name': 'subtopology_subtopology', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set", 't': "'a set"}, 'prop': 'subtopology (subtopology top s) t = subtopology top (s ∩ t)'}),
    ('subtopology_subtopology', {'name': 'subtopology_superset', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'topspace top ⊆ s ⟶ subtopology top s = top'}),
    ('subtopology_superset', {'name': 'subtopology_topspace', 'ty': 'thm', 'vars': {'top': "'a topology"}, 'prop': 'subtopology top (topspace top) = top'}),
    ('subtopology_topspace', {'name': 'in_closure_of', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set", 'x': "'a"}, 'prop': 'x ∈ closure_of top s ⟷ x ∈ topspace top ∧ (∀t. open_in top t ⟶ x ∈ t ⟶ (∃y. y ∈ s ∧ y ∈ t))'}),
    ('in_closure_of', {'name': 'closure_of_subset_topspace', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'closure_of top s ⊆ topspace top'}),
    ('closure_of_subset_topspace', {'name': 'closure_of_subset', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 's ⊆ topspace top ⟶ s ⊆ closure_of top s'}),
    ('closure_of_subset', {'name': 'closed_in_closure_of', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'closed_in top (closure_of top s)'}),
    ('closed_in_closure_of', {'name': 'closure_of_minimal', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set", 'c': "'a set"}, 'prop': 's ⊆ c ⟶ closed_in top c ⟶ closure_of top s ⊆ c'}),
    ('closure_of_minimal', {'name': 'closure_of_mono', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set", 't': "'a set"}, 'prop': 's ⊆ t ⟶ closure_of top s ⊆ closure_of top t'}),
    ('closure_of_mono', {'name': 'closure_of_eq', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'closure_of top s = s ⟷ closed_in top s'}),
    ('closure_of_eq', {'name': 'in_interior_of', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set", 'x': "'a"}, 'prop': 'x ∈ interior_of top s ⟷ (∃t. open_in top t ∧ x ∈ t ∧ t ⊆ s)'}),
    ('in_interior_of', {'name': 'interior_of_subset', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'interior_of top s ⊆ s'}),
    ('interior_of_subset', {'name': 'interior_of_maximal', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set", 't': "'a set"}, 'prop': 't ⊆ s ⟶ open_in top t ⟶ t ⊆ interior_of top s'}),
    ('interior_of_maximal', {'name': 'open_in_interior_of', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'open_in top (interior_of top s)'}),
    ('open_in_interior_of', {'name': 'interior_of_subset_topspace', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'interior_of top s ⊆ topspace top'}),
    ('interior_of_subset_topspace', {'name': 'interior_of_mono', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set", 't': "'a set"}, 'prop': 's ⊆ t ⟶ interior_of top s ⊆ interior_of top t'}),
    ('interior_of_mono', {'name': 'interior_of_eq', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'interior_of top s = s ⟷ open_in top s'}),
    ('interior_of_eq', {'name': 'istopology_prod_topology', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology"}, 'prop': 'istopology ({w. ∀p. p ∈ w ⟶ (∃u. ∃v. open_in top u ∧ open_in top2 v ∧ pair_fst p ∈ u ∧ pair_snd p ∈ v ∧ (∀q. pair_fst q ∈ u ⟶ pair_snd q ∈ v ⟶ q ∈ w))})'}),
    ('istopology_prod_topology', {'name': 'open_in_prod_topology', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'w': "('a, 'b) prod set"}, 'prop': 'open_in (prod_topology top top2) w ⟷ (∀p. p ∈ w ⟶ (∃u. ∃v. open_in top u ∧ open_in top2 v ∧ pair_fst p ∈ u ∧ pair_snd p ∈ v ∧ (∀q. pair_fst q ∈ u ⟶ pair_snd q ∈ v ⟶ q ∈ w)))'}),
    ('open_in_prod_topology', {'name': 'open_in_prod_rectangle', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'u': "'a set", 'v': "'b set"}, 'prop': 'open_in top u ⟶ open_in top2 v ⟶ open_in (prod_topology top top2) ({p. pair_fst p ∈ u ∧ pair_snd p ∈ v})'}),
    ('open_in_prod_rectangle', {'name': 'topspace_prod_topology', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology"}, 'prop': 'topspace (prod_topology top top2) = {p. pair_fst p ∈ topspace top ∧ pair_snd p ∈ topspace top2}'}),
    ('topspace_prod_topology', {'name': 'continuous_map_in_topspace', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'f': "'a ⇒ 'b", 'x': "'a"}, 'prop': 'continuous_map top top2 f ⟶ x ∈ topspace top ⟶ f x ∈ topspace top2'}),
    ('continuous_map_in_topspace', {'name': 'continuous_map_open_preimage', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'f': "'a ⇒ 'b", 'u': "'b set"}, 'prop': 'continuous_map top top2 f ⟶ open_in top2 u ⟶ open_in top ({x. x ∈ topspace top ∧ f x ∈ u})'}),
    ('continuous_map_open_preimage', {'name': 'continuous_map_intro', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'f': "'a ⇒ 'b"}, 'prop': '(∀x. x ∈ topspace top ⟶ f x ∈ topspace top2) ⟶ (∀u. open_in top2 u ⟶ open_in top ({x. x ∈ topspace top ∧ f x ∈ u})) ⟶ continuous_map top top2 f'}),
    ('continuous_map_intro', {'name': 'continuous_map_pointwise', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'f': "'a ⇒ 'b"}, 'prop': 'continuous_map top top2 f ⟷ (∀x. x ∈ topspace top ⟶ f x ∈ topspace top2 ∧ (∀u. open_in top2 u ⟶ f x ∈ u ⟶ (∃v. open_in top v ∧ x ∈ v ∧ (∀z. z ∈ v ⟶ f z ∈ u))))'}),
    ('continuous_map_pointwise', {'name': 'continuous_map_id', 'ty': 'thm', 'vars': {'top': "'a topology"}, 'prop': 'continuous_map top top (λx. x)'}),
    ('continuous_map_id', {'name': 'continuous_map_const', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'c': "'b"}, 'prop': 'c ∈ topspace top2 ⟶ continuous_map top top2 (λx. c)'}),
    ('continuous_map_const', {'name': 'continuous_map_eq', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'f': "'a ⇒ 'b", 'g': "'a ⇒ 'b"}, 'prop': 'continuous_map top top2 f ⟶ (∀x. x ∈ topspace top ⟶ f x = g x) ⟶ continuous_map top top2 g'}),
    ('continuous_map_eq', {'name': 'continuous_map_compose', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'top3': "'c topology", 'f': "'a ⇒ 'b", 'g': "'b ⇒ 'c"}, 'prop': 'continuous_map top top2 f ⟶ continuous_map top2 top3 g ⟶ continuous_map top top3 (λx. g (f x))'}),
    ('continuous_map_compose', {'name': 'continuous_map_closed_preimage', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'f': "'a ⇒ 'b"}, 'prop': 'continuous_map top top2 f ⟷ (∀x. x ∈ topspace top ⟶ f x ∈ topspace top2) ∧ (∀c. closed_in top2 c ⟶ closed_in top ({x. x ∈ topspace top ∧ f x ∈ c}))'}),
    ('continuous_map_closed_preimage', {'name': 'continuous_map_from_subtopology', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'f': "'a ⇒ 'b", 's': "'a set"}, 'prop': 'continuous_map top top2 f ⟶ continuous_map (subtopology top s) top2 f'}),
    ('continuous_map_from_subtopology', {'name': 'continuous_map_into_subtopology', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'f': "'a ⇒ 'b", 's': "'b set"}, 'prop': 'continuous_map top (subtopology top2 s) f ⟷ continuous_map top top2 f ∧ (∀x. x ∈ topspace top ⟶ f x ∈ s)'}),
    ('continuous_map_into_subtopology', {'name': 'continuous_map_limit', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'f': "'a ⇒ 'b", 'g': "'c ⇒ 'a", 'l': "'a", 'net': "'c net"}, 'prop': 'continuous_map top top2 f ⟶ limitin top g l net ⟶ limitin top2 (λx. f (g x)) (f l) net'}),
    ('continuous_map_limit', {'name': 'continuous_map_fst', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology"}, 'prop': 'continuous_map (prod_topology top top2) top (λp. pair_fst p)'}),
    ('continuous_map_fst', {'name': 'continuous_map_snd', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology"}, 'prop': 'continuous_map (prod_topology top top2) top2 (λp. pair_snd p)'}),
    ('continuous_map_snd', {'name': 'continuous_map_pair', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'top3': "'c topology", 'f': "'a ⇒ 'b", 'g': "'a ⇒ 'c"}, 'prop': 'continuous_map top (prod_topology top2 top3) (λx. Pair (f x) (g x)) ⟷ continuous_map top top2 f ∧ continuous_map top top3 g'}),
    ('continuous_map_pair', {'name': 'closed_in_closed_subtopology', 'ty': 'thm', 'vars': {'top': "'a topology", 'c': "'a set", 'd': "'a set"}, 'prop': 'closed_in top c ⟶ closed_in (subtopology top c) d ⟶ closed_in top d'}),
    ('closed_in_closed_subtopology', {'name': 'continuous_map_pasting_closed', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'f': "'a ⇒ 'b", 'c1': "'a set", 'c2': "'a set"}, 'prop': 'closed_in top c1 ⟶ closed_in top c2 ⟶ topspace top ⊆ c1 ∪ c2 ⟶ continuous_map (subtopology top c1) top2 f ⟶ continuous_map (subtopology top c2) top2 f ⟶ continuous_map top top2 f'}),
    ('continuous_map_pasting_closed', {'name': 'continuous_map_euclideanreal', 'ty': 'thm', 'vars': {'top': "'a topology", 'f': "'a ⇒ real"}, 'prop': 'continuous_map top euclideanreal f ⟷ (∀x. x ∈ topspace top ⟶ (∀e. 0 < e ⟶ (∃v. open_in top v ∧ x ∈ v ∧ (∀z. z ∈ v ⟶ abs (f z - f x) < e))))'}),
    ('continuous_map_euclideanreal', {'name': 'continuous_map_real_at', 'ty': 'thm', 'vars': {'top': "'a topology", 'f': "'a ⇒ real"}, 'prop': 'continuous_map top euclideanreal f ⟷ (∀x. x ∈ topspace top ⟶ real_continuous f (atpointof top x))'}),
    ('continuous_map_real_at', {'name': 'continuous_map_real_const', 'ty': 'thm', 'vars': {'top': "'a topology", 'c': 'real'}, 'prop': 'continuous_map top euclideanreal (λx. c)'}),
    ('continuous_map_real_const', {'name': 'continuous_map_real_add', 'ty': 'thm', 'vars': {'top': "'a topology", 'f': "'a ⇒ real", 'g': "'a ⇒ real"}, 'prop': 'continuous_map top euclideanreal f ⟶ continuous_map top euclideanreal g ⟶ continuous_map top euclideanreal (λx. f x + g x)'}),
    ('continuous_map_real_add', {'name': 'continuous_map_real_mul', 'ty': 'thm', 'vars': {'top': "'a topology", 'f': "'a ⇒ real", 'g': "'a ⇒ real"}, 'prop': 'continuous_map top euclideanreal f ⟶ continuous_map top euclideanreal g ⟶ continuous_map top euclideanreal (λx. f x * g x)'}),
    ('continuous_map_real_mul', {'name': 'continuous_map_real_max', 'ty': 'thm', 'vars': {'top': "'a topology", 'f': "'a ⇒ real", 'g': "'a ⇒ real"}, 'prop': 'continuous_map top euclideanreal f ⟶ continuous_map top euclideanreal g ⟶ continuous_map top euclideanreal (λx. max (f x) (g x))'}),
    ('continuous_map_real_max', {'name': 'continuous_map_real_line', 'ty': 'thm', 'vars': {'f': 'real ⇒ real'}, 'prop': 'continuous_map euclideanreal euclideanreal f ⟷ real_continuous_on f univ'}),
    ('continuous_map_real_line', {'name': 'hausdorff_space_separate', 'ty': 'thm', 'vars': {'top': "'a topology", 'x': "'a", 'y': "'a"}, 'prop': 'hausdorff_space top ⟶ x ∈ topspace top ⟶ y ∈ topspace top ⟶ ¬(x = y) ⟶ (∃u. ∃v. open_in top u ∧ open_in top v ∧ x ∈ u ∧ y ∈ v ∧ u ∩ v = ∅)'}),
    ('hausdorff_space_separate', {'name': 'limitin_hausdorff_unique', 'ty': 'thm', 'vars': {'top': "'a topology", 'f': "'b ⇒ 'a", 'k': "'a", 'l': "'a", 'net': "'b net"}, 'prop': 'hausdorff_space top ⟶ ¬(trivial_limit net) ⟶ limitin top f k net ⟶ limitin top f l net ⟶ k = l'}),
    ('limitin_hausdorff_unique', {'name': 'hausdorff_space_mtopology', 'ty': 'thm', 'vars': {'m': "'a metric"}, 'prop': 'hausdorff_space (mtopology m)'}),
    ('hausdorff_space_mtopology', {'name': 'hausdorff_space_subtopology', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'hausdorff_space top ⟶ hausdorff_space (subtopology top s)'}),
    ('hausdorff_space_subtopology', {'name': 'hausdorff_space_prod', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology"}, 'prop': 'hausdorff_space top ⟶ hausdorff_space top2 ⟶ hausdorff_space (prod_topology top top2)'}),
    ('hausdorff_space_prod', {'name': 'closed_in_hausdorff_singleton', 'ty': 'thm', 'vars': {'top': "'a topology", 'x': "'a"}, 'prop': 'hausdorff_space top ⟶ x ∈ topspace top ⟶ closed_in top ({x})'}),
    ('closed_in_hausdorff_singleton', {'name': 'closed_in_equalizer', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'f': "'a ⇒ 'b", 'g': "'a ⇒ 'b"}, 'prop': 'hausdorff_space top2 ⟶ continuous_map top top2 f ⟶ continuous_map top top2 g ⟶ closed_in top ({x. x ∈ topspace top ∧ f x = g x})'}),
    ('closed_in_equalizer', {'name': 'spaces_finite_subset_image', 'ty': 'thm', 'vars': {'g': "'b ⇒ 'a", 'I': "'b set", 'V': "'a set"}, 'prop': 'finite V ⟶ V ⊆ image g I ⟶ (∃J. finite J ∧ J ⊆ I ∧ V ⊆ image g J)'}),
    ('spaces_finite_subset_image', {'name': 'compact_in_subset_topspace', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'compact_in top s ⟶ s ⊆ topspace top'}),
    ('compact_in_subset_topspace', {'name': 'compact_in_subcover', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set", 'U': "'a set set"}, 'prop': 'compact_in top s ⟶ (∀u. u ∈ U ⟶ open_in top u) ⟶ s ⊆ ⋃U ⟶ (∃V. finite V ∧ V ⊆ U ∧ s ⊆ ⋃V)'}),
    ('compact_in_subcover', {'name': 'compact_in_intro', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 's ⊆ topspace top ⟶ (∀W. (∀u. u ∈ W ⟶ open_in top u) ⟶ s ⊆ ⋃W ⟶ (∃V. finite V ∧ V ⊆ W ∧ s ⊆ ⋃V)) ⟶ compact_in top s'}),
    ('compact_in_intro', {'name': 'compact_in_indexed_cover', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set", 'I': "'b set", 'g': "'b ⇒ 'a set"}, 'prop': 'compact_in top s ⟶ (∀i. i ∈ I ⟶ open_in top (g i)) ⟶ (∀x. x ∈ s ⟶ (∃i. i ∈ I ∧ x ∈ g i)) ⟶ (∃J. finite J ∧ J ⊆ I ∧ (∀x. x ∈ s ⟶ (∃i. i ∈ J ∧ x ∈ g i)))'}),
    ('compact_in_indexed_cover', {'name': 'compact_in_empty', 'ty': 'thm', 'vars': {'top': "'a topology"}, 'prop': 'compact_in top ∅'}),
    ('compact_in_empty', {'name': 'compact_in_sing', 'ty': 'thm', 'vars': {'top': "'a topology", 'x': "'a"}, 'prop': 'x ∈ topspace top ⟶ compact_in top ({x})'}),
    ('compact_in_sing', {'name': 'compact_in_union', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set", 't': "'a set"}, 'prop': 'compact_in top s ⟶ compact_in top t ⟶ compact_in top (s ∪ t)'}),
    ('compact_in_union', {'name': 'compact_in_finite', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'finite s ⟶ s ⊆ topspace top ⟶ compact_in top s'}),
    ('compact_in_finite', {'name': 'compact_in_closed_subset', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set", 'c': "'a set"}, 'prop': 'compact_in top s ⟶ closed_in top c ⟶ c ⊆ s ⟶ compact_in top c'}),
    ('compact_in_closed_subset', {'name': 'compact_in_image', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'f': "'a ⇒ 'b", 's': "'a set"}, 'prop': 'continuous_map top top2 f ⟶ compact_in top s ⟶ compact_in top2 (image f s)'}),
    ('compact_in_image', {'name': 'spaces_separate_finitely', 'ty': 'thm', 'vars': {'top': "'a topology", 'x': "'a", 'J': "'a set set"}, 'prop': 'finite J ⟶ x ∈ topspace top ⟶ (∀u. u ∈ J ⟶ (∃v. open_in top v ∧ x ∈ v ∧ u ∩ v = ∅)) ⟶ (∃v. open_in top v ∧ x ∈ v ∧ (∀u. u ∈ J ⟶ u ∩ v = ∅))'}),
    ('spaces_separate_finitely', {'name': 'closed_in_compact', 'ty': 'thm', 'vars': {'top': "'a topology", 'k': "'a set"}, 'prop': 'hausdorff_space top ⟶ compact_in top k ⟶ closed_in top k'}),
    ('closed_in_compact', {'name': 'compact_in_subtopology', 'ty': 'thm', 'vars': {'top': "'a topology", 't': "'a set", 's': "'a set"}, 'prop': 'compact_in (subtopology top t) s ⟷ compact_in top s ∧ s ⊆ t'}),
    ('compact_in_subtopology', {'name': 'compact_in_absolute', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'compact_in top s ⟷ s ⊆ topspace top ∧ compact_space (subtopology top s)'}),
    ('compact_in_absolute', {'name': 'compact_space_fip', 'ty': 'thm', 'vars': {'top': "'a topology"}, 'prop': 'compact_space top ⟷ (∀U. (∀c. c ∈ U ⟶ closed_in top c) ⟶ (∀V. finite V ∧ V ⊆ U ⟶ (∃x. x ∈ topspace top ∧ (∀c. c ∈ V ⟶ x ∈ c))) ⟶ (∃x. x ∈ topspace top ∧ (∀c. c ∈ U ⟶ x ∈ c)))'}),
    ('compact_space_fip', {'name': 'spaces_decreasing', 'ty': 'thm', 'vars': {'c': "nat ⇒ 'a set", 'n': 'nat', 'm': 'nat'}, 'prop': '(∀k. c (k + 1) ⊆ c k) ⟶ n ≤ m ⟶ c m ⊆ c n'}),
    ('spaces_decreasing', {'name': 'compact_space_nested', 'ty': 'thm', 'vars': {'top': "'a topology", 'c': "nat ⇒ 'a set"}, 'prop': 'compact_space top ⟶ (∀n. closed_in top (c n) ∧ ¬(c n = ∅) ∧ c (n + 1) ⊆ c n) ⟶ (∃x. x ∈ topspace top ∧ (∀n. x ∈ c n))'}),
    ('compact_space_nested', {'name': 'compact_in_nested', 'ty': 'thm', 'vars': {'top': "'a topology", 'c': "nat ⇒ 'a set"}, 'prop': 'hausdorff_space top ⟶ (∀n. compact_in top (c n) ∧ ¬(c n = ∅) ∧ c (n + 1) ⊆ c n) ⟶ (∃x. ∀n. x ∈ c n)'}),
    ('compact_in_nested', {'name': 'hausdorff_space_euclideanreal', 'ty': 'thm', 'vars': {}, 'prop': 'hausdorff_space euclideanreal'}),
    ('hausdorff_space_euclideanreal', {'name': 'compact_in_euclideanreal_interval', 'ty': 'thm', 'vars': {'u': 'real', 'v': 'real'}, 'prop': 'compact_in euclideanreal ({p. u ≤ p ∧ p ≤ v})'}),
    ('compact_in_euclideanreal_interval', {'name': 'spaces_finite_attains', 'ty': 'thm', 'vars': {'f': "'a ⇒ real", 'J': "'a set"}, 'prop': 'finite J ⟶ ¬(J = ∅) ⟶ (∃m. m ∈ J ∧ (∀j. j ∈ J ⟶ f j ≤ f m))'}),
    ('spaces_finite_attains', {'name': 'compact_in_attains_sup', 'ty': 'thm', 'vars': {'top': "'a topology", 'f': "'a ⇒ real", 's': "'a set"}, 'prop': 'continuous_map top euclideanreal f ⟶ compact_in top s ⟶ ¬(s = ∅) ⟶ (∃x. x ∈ s ∧ (∀y. y ∈ s ⟶ f y ≤ f x))'}),
    ('compact_in_attains_sup', {'name': 'compact_in_attains_inf', 'ty': 'thm', 'vars': {'top': "'a topology", 'f': "'a ⇒ real", 's': "'a set"}, 'prop': 'continuous_map top euclideanreal f ⟶ compact_in top s ⟶ ¬(s = ∅) ⟶ (∃x. x ∈ s ∧ (∀y. y ∈ s ⟶ f x ≤ f y))'}),
    ('compact_in_attains_inf', {'name': 'compact_in_euclideanreal', 'ty': 'thm', 'vars': {'s': 'real set'}, 'prop': 'compact_in euclideanreal s ⟷ real_compact s'}),
    ('compact_in_euclideanreal', {'name': 'spaces_tube', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 't': "'b set", 'W': "('a, 'b) prod set set", 'a9': "'a"}, 'prop': 'compact_in top2 t ⟶ a9 ∈ topspace top ⟶ (∀w. w ∈ W ⟶ open_in (prod_topology top top2) w) ⟶ {p. pair_fst p = a9 ∧ pair_snd p ∈ t} ⊆ ⋃W ⟶ (∃u. open_in top u ∧ a9 ∈ u ∧ (∃V. finite V ∧ V ⊆ W ∧ {p. pair_fst p ∈ u ∧ pair_snd p ∈ t} ⊆ ⋃V))'}),
    ('spaces_tube', {'name': 'compact_in_prod', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 's': "'a set", 't': "'b set"}, 'prop': 'compact_in top s ⟶ compact_in top2 t ⟶ compact_in (prod_topology top top2) ({p. pair_fst p ∈ s ∧ pair_snd p ∈ t})'}),
    ('compact_in_prod', {'name': 'compact_space_homeomorphism', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'f': "'a ⇒ 'b", 'g': "'b ⇒ 'a"}, 'prop': 'compact_space top ⟶ hausdorff_space top2 ⟶ continuous_map top top2 f ⟶ (∀y. y ∈ topspace top2 ⟶ g y ∈ topspace top) ⟶ (∀x. x ∈ topspace top ⟶ g (f x) = x) ⟶ (∀y. y ∈ topspace top2 ⟶ f (g y) = y) ⟶ homeomorphic_maps top top2 f g'}),
    ('compact_space_homeomorphism', {'name': 'spaces_code_less', 'ty': 'thm', 'vars': {'i': 'nat', 'j': 'nat', 'k': 'nat', 'l': 'nat'}, 'prop': 'i + j < k + l ⟶ (i + j) * (i + j) + j < (k + l) * (k + l) + l'}),
    ('spaces_code_less', {'name': 'spaces_code_inj', 'ty': 'thm', 'vars': {'i': 'nat', 'j': 'nat', 'k': 'nat', 'l': 'nat'}, 'prop': '(i + j) * (i + j) + j = (k + l) * (k + l) + l ⟶ i = k ∧ j = l'}),
    ('spaces_code_inj', {'name': 'spaces_countable_pairs', 'ty': 'thm', 'vars': {'s': "'a set", 't': "'b set"}, 'prop': 'countable s ⟶ countable t ⟶ countable ({p. pair_fst p ∈ s ∧ pair_snd p ∈ t})'}),
    ('spaces_countable_pairs', {'name': 'spaces_countable_rational', 'ty': 'thm', 'vars': {}, 'prop': 'countable ({x. rational x})'}),
    ('spaces_countable_rational', {'name': 'spaces_rational_between', 'ty': 'thm', 'vars': {'a': 'real', 'b': 'real'}, 'prop': 'a < b ⟶ (∃q. rational q ∧ a < q ∧ q < b)'}),
    ('spaces_rational_between', {'name': 'second_countable_imp_separable', 'ty': 'thm', 'vars': {'top': "'a topology"}, 'prop': 'second_countable top ⟶ separable_space top'}),
    ('second_countable_imp_separable', {'name': 'second_countable_lindelof', 'ty': 'thm', 'vars': {'top': "'a topology", 'W': "'a set set"}, 'prop': 'second_countable top ⟶ (∀u. u ∈ W ⟶ open_in top u) ⟶ topspace top ⊆ ⋃W ⟶ (∃H. countable H ∧ H ⊆ W ∧ topspace top ⊆ ⋃H)'}),
    ('second_countable_lindelof', {'name': 'second_countable_subtopology', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'second_countable top ⟶ second_countable (subtopology top s)'}),
    ('second_countable_subtopology', {'name': 'second_countable_open_image', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'f': "'a ⇒ 'b"}, 'prop': 'second_countable top ⟶ continuous_map top top2 f ⟶ (∀u. open_in top u ⟶ open_in top2 (image f u)) ⟶ image f (topspace top) = topspace top2 ⟶ second_countable top2'}),
    ('second_countable_open_image', {'name': 'separable_space_image', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology", 'f': "'a ⇒ 'b"}, 'prop': 'separable_space top ⟶ continuous_map top top2 f ⟶ image f (topspace top) = topspace top2 ⟶ separable_space top2'}),
    ('separable_space_image', {'name': 'separable_space_prod', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology"}, 'prop': 'separable_space top ⟶ separable_space top2 ⟶ separable_space (prod_topology top top2)'}),
    ('separable_space_prod', {'name': 'second_countable_prod', 'ty': 'thm', 'vars': {'top': "'a topology", 'top2': "'b topology"}, 'prop': 'second_countable top ⟶ second_countable top2 ⟶ second_countable (prod_topology top top2)'}),
    ('second_countable_prod', {'name': 'second_countable_euclideanreal', 'ty': 'thm', 'vars': {}, 'prop': 'second_countable euclideanreal'}),
    ('second_countable_euclideanreal', {'name': 'compact_in_closed_inter', 'ty': 'thm', 'vars': {'top': "'a topology", 'c': "'a set", 's': "'a set"}, 'prop': 'compact_in top c ⟶ closed_in top s ⟶ compact_in top (c ∩ s)'}),
    ('compact_in_closed_inter', {'name': 'compact_imp_locally_compact_space', 'ty': 'thm', 'vars': {'top': "'a topology"}, 'prop': 'compact_space top ⟶ locally_compact_space top'}),
    ('compact_imp_locally_compact_space', {'name': 'locally_compact_space_euclideanreal', 'ty': 'thm', 'vars': {}, 'prop': 'locally_compact_space euclideanreal'}),
    ('locally_compact_space_euclideanreal', {'name': 'locally_compact_space_closed_subtopology', 'ty': 'thm', 'vars': {'top': "'a topology", 's': "'a set"}, 'prop': 'locally_compact_space top ⟶ closed_in top s ⟶ locally_compact_space (subtopology top s)'}),
]
