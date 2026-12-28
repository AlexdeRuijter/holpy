# ruff: noqa: F722, F821, F841
"""Proofs of ``topology`` theorems."""

from __future__ import annotations

from typing import TypeVar

from holpy.kernel.type import BoolType, TFun, TVar
from holpy.data.set import setT
from holpy.pyproof import Domain, L, auto, blast, by, chain, given, register_domain, show, theorem

a = TypeVar("a")


@register_domain("subsets")
def _subsets(_compiler, _node):
    """``s in subsets``: ``s`` ranges over the sets of elements of ``'a``."""
    return Domain(setT(TVar("a")))


@register_domain("families")
def _families(_compiler, _node):
    """``k in families``: ``k`` ranges over the sets of subsets of ``'a``."""
    return Domain(setT(setT(TVar("a"))))


@register_domain("set_predicates")
def _set_predicates(_compiler, _node):
    """``P in set_predicates``: ``P`` ranges over ``'a set ⇒ bool``."""
    return Domain(TFun(setT(TVar("a")), BoolType))


# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []


@theorem(theory="topology")
def istopology_exists():
    show(any(istopology(collect(F)) for F in set_predicates))
    # every set is open: the discrete topology
    for s in subsets:
        o: s in collect(Pred[Set[a]](lambda s: True)) = by(L.member_collect, L.trueI)
    laws: Set[a]() in collect(Pred[Set[a]](lambda s: True)) and all(all(implies(s in collect(Pred[Set[a]](lambda s: True)) and t in collect(Pred[Set[a]](lambda s: True)), s & t in collect(Pred[Set[a]](lambda s: True))) for t in subsets) for s in subsets) and all(implies(k <= collect(Pred[Set[a]](lambda s: True)), Union(k) in collect(Pred[Set[a]](lambda s: True))) for k in families) = by(blast, o)
    t: istopology(collect(Pred[Set[a]](lambda s: True))) = L.istopology_def
    return by(witness=Pred[Set[a]](lambda s: True))


@theorem(theory="topology")
def istopology_empty(F: Set[Set[a]]):
    given(h=istopology(F))
    show(Set[a]() in F)
    laws = L.istopology_def(h)
    return auto


@theorem(theory="topology")
def istopology_open_in(top: "'a topology"):
    show(istopology(collect(open_in(top))))
    back: mk_topology(open_in(top)) == top = L.topology_abs_rep
    e: open_in(mk_topology(open_in(top))) == open_in(top) = back
    return by(L.topology_rep_abs, e)


@theorem(theory="topology")
def topology_eq(top1: "'a topology", top2: "'a topology"):
    given(h=all(open_in(top1, s) == open_in(top2, s) for s in subsets))
    show(top1 == top2)
    e: open_in(top1) == open_in(top2) = L.extension
    return chain((top1 == mk_topology(open_in(top1)), L.topology_abs_rep), (... == mk_topology(open_in(top2)), e),
                 (... == top2, L.topology_abs_rep))


@theorem(theory="topology")
def open_in_empty(top: "'a topology"):
    show(open_in(top, Set[a]()))
    t: istopology(collect(open_in(top))) = L.istopology_open_in
    laws = L.istopology_def(t)
    m: Set[a]() in collect(open_in(top)) = auto
    return by(L.member_collect, m)


@theorem(theory="topology")
def open_in_inter(top: "'a topology", s: Set[a], t: Set[a]):
    given(hs=open_in(top, s), ht=open_in(top, t))
    show(open_in(top, s & t))
    i: istopology(collect(open_in(top))) = L.istopology_open_in
    laws = L.istopology_def(i)
    ms: s in collect(open_in(top)) = by(L.member_collect, hs)
    mt: t in collect(open_in(top)) = by(L.member_collect, ht)
    m: s & t in collect(open_in(top)) = by(blast, laws, ms, mt)
    return by(L.member_collect, m)


@theorem(theory="topology")
def open_in_Union(top: "'a topology", k: Set[Set[a]]):
    given(h=all(implies(s in k, open_in(top, s)) for s in subsets))
    show(open_in(top, Union(k)))
    i: istopology(collect(open_in(top))) = L.istopology_open_in
    laws = L.istopology_def(i)
    sub: k <= collect(open_in(top)) = by(blast, h)
    m: Union(k) in collect(open_in(top)) = by(auto, laws, sub)
    return by(L.member_collect, m)


@theorem(theory="topology")
def open_in_union(top: "'a topology", s: Set[a], t: Set[a]):
    given(hs=open_in(top, s), ht=open_in(top, t))
    show(open_in(top, s | t))
    for u in subsets:
        if u in {s, t}:
            c: u == s or u == t = by(blast)
            o: open_in(top, u) = auto
    w: open_in(top, Union({s, t})) = L.open_in_Union
    for x in a:
        m: (x in Union({s, t})) == any(x in u and u in {s, t} for u in subsets) = L.member_Union
        e: (x in Union({s, t})) == (x in s | t) = by(blast, m)
    q: Union({s, t}) == s | t = L.member_ext
    return by(q, w)


@theorem(theory="topology")
def open_in_topspace(top: "'a topology"):
    show(open_in(top, topspace(top)))
    for s in subsets:
        i: (s in {s for s in subsets if open_in(top, s)}) == open_in(top, s) = L.member_collect
        o: implies(s in {s for s in subsets if open_in(top, s)}, open_in(top, s)) = by(blast, i)
    w: open_in(top, Union({s for s in subsets if open_in(top, s)})) = L.open_in_Union
    return by(L.topspace_def, w)


@theorem(theory="topology")
def open_in_subset(top: "'a topology", s: Set[a]):
    given(h=open_in(top, s))
    show(s <= topspace(top))
    m: s in {s for s in subsets if open_in(top, s)} = L.member_collect
    for x in a:
        if x in s:
            ex: any(x in t and t in {s for s in subsets if open_in(top, s)} for t in subsets) = by(witness=s)
            u: x in Union({s for s in subsets if open_in(top, s)}) = L.member_Union
            v: x in topspace(top) = by(L.topspace_def, u)
    return L.subset_def
