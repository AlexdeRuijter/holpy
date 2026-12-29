# ruff: noqa: F722, F821, F841
"""Proofs of ``metric`` theorems.

A net is a pair of a family of sets closed under intersection and a set of points left out,
as in HOL Light. The first part unfolds that; from ``eventually_and`` on the proofs use only
the facts about ``eventually``."""

from __future__ import annotations

from typing import TypeVar

from holpy.data.set import setT
from holpy.kernel.type import NatType, RealType, TConst, TFun, TVar
from holpy.pyproof import (
    Domain, L, auto, blast, by, chain, choose, given, implies, induct, linarith, register_domain, show, theorem)

a = TypeVar("a")
b = TypeVar("b")


@register_domain("subsets")
def _subsets(_compiler, _node):
    """``s in subsets``: ``s`` ranges over the sets of elements of ``'a``."""
    return Domain(setT(TVar("a")))


@register_domain("points")
def _points(_compiler, _node):
    """``x in points``: ``x`` ranges over ``'a``, where no variable of the theorem has it."""
    return Domain(TVar("a"))


@register_domain("target_sets")
def _target_sets(_compiler, _node):
    """``s in target_sets``: ``s`` ranges over the sets of elements of ``'b``, the space
    that a limit is taken in."""
    return Domain(setT(TVar("b")))


@register_domain("families")
def _families(_compiler, _node):
    """``k in families``: ``k`` ranges over the sets of subsets of ``'a``."""
    return Domain(setT(setT(TVar("a"))))


@register_domain("real_families")
def _real_families(_compiler, _node):
    """``k in real_families``: ``k`` ranges over the sets of sets of reals."""
    return Domain(setT(setT(RealType)))


@register_domain("distances")
def _distances(_compiler, _node):
    """``d in distances``: ``d`` ranges over the real functions on pairs of points."""
    return Domain(TFun(TConst("prod", TVar("a"), TVar("a")), RealType))


@register_domain("nat_sets")
def _nat_sets(_compiler, _node):
    """``s in nat_sets``: ``s`` ranges over the sets of natural numbers."""
    return Domain(setT(NatType))


@register_domain("real_sets")
def _real_sets(_compiler, _node):
    """``s in real_sets``: ``s`` ranges over the sets of reals."""
    return Domain(setT(RealType))


@register_domain("metric_pairs")
def _metric_pairs(_compiler, _node):
    """``m in metric_pairs``: the pairs that metrics are cut out of."""
    return Domain(TConst("prod", setT(TVar("a")), TFun(TConst("prod", TVar("a"), TVar("a")), RealType)))


@register_domain("net_pairs")
def _net_pairs(_compiler, _node):
    """``g in net_pairs``: the pairs that nets are cut out of."""
    return Domain(TConst("prod", setT(setT(TVar("a"))), setT(TVar("a"))))


# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []


@theorem(theory="metric")
def net_exists():
    show(any(all(all(implies(s in pair_fst(g) and t in pair_fst(g), s & t in pair_fst(g)) for t in subsets) for s in subsets) for g in net_pairs))
    whole = Pair(Set[Set[a]].univ, Set[a]())
    f: pair_fst(whole) == Set[Set[a]].univ = L.pair_fst_def_1
    for s in subsets:
        for t in subsets:
            if s in pair_fst(whole) and t in pair_fst(whole):
                u: s & t in Set[Set[a]].univ = L.member_univ
                m: s & t in pair_fst(whole) = by(f, u)
    return by(witness=whole)


@theorem(theory="metric")
def netfilter_inter(n: "'a net", s: Set[a], t: Set[a]):
    given(hs=s in netfilter(n), ht=t in netfilter(n))
    show(s & t in netfilter(n))
    back: mk_net(dest_net(n)) == n = L.net_abs_rep
    e: dest_net(mk_net(dest_net(n))) == dest_net(n) = back
    law: all(all(implies(s in pair_fst(dest_net(n)) and t in pair_fst(dest_net(n)), s & t in pair_fst(dest_net(n))) for t in subsets) for s in subsets) = by(L.net_rep_abs, e)
    d: netfilter(n) == pair_fst(dest_net(n)) = L.netfilter_def
    hs2: s in pair_fst(dest_net(n)) = by(d, hs)
    ht2: t in pair_fst(dest_net(n)) = by(d, ht)
    m: s & t in pair_fst(dest_net(n)) = auto
    return by(d, m)


@theorem(theory="metric")
def dest_mk_net(F: Set[Set[a]], l: Set[a]):
    given(h=all(all(implies(s in F, implies(t in F, s & t in F)) for t in subsets) for s in subsets))
    show(dest_net(mk_net(Pair(F, l))) == Pair(F, l))
    f: pair_fst(Pair(F, l)) == F = L.pair_fst_def_1
    for s in subsets:
        for t in subsets:
            if s in pair_fst(Pair(F, l)) and t in pair_fst(Pair(F, l)):
                hs: s in pair_fst(Pair(F, l)) = auto
                ht: t in pair_fst(Pair(F, l)) = auto
                hs2: s in F = by(f, hs)
                ht2: t in F = by(f, ht)
                m: s & t in F = by(h, hs2, ht2)
                m2: s & t in pair_fst(Pair(F, l)) = by(f, m)
    return L.net_rep_abs


@theorem(theory="metric")
def netfilter_mk_net(F: Set[Set[a]], l: Set[a]):
    given(h=all(all(implies(s in F, implies(t in F, s & t in F)) for t in subsets) for s in subsets))
    show(netfilter(mk_net(Pair(F, l))) == F)
    d: dest_net(mk_net(Pair(F, l))) == Pair(F, l) = L.dest_mk_net
    return chain((netfilter(mk_net(Pair(F, l))) == pair_fst(dest_net(mk_net(Pair(F, l)))), L.netfilter_def), (... == pair_fst(Pair(F, l)), d), (... == F, L.pair_fst_def_1))


@theorem(theory="metric")
def netlimits_mk_net(F: Set[Set[a]], l: Set[a]):
    given(h=all(all(implies(s in F, implies(t in F, s & t in F)) for t in subsets) for s in subsets))
    show(netlimits(mk_net(Pair(F, l))) == l)
    d: dest_net(mk_net(Pair(F, l))) == Pair(F, l) = L.dest_mk_net
    return chain((netlimits(mk_net(Pair(F, l))) == pair_snd(dest_net(mk_net(Pair(F, l)))), L.netlimits_def), (... == pair_snd(Pair(F, l)), d), (... == l, L.pair_snd_def_1))


@theorem(theory="metric")
def net_eq(m: "'a net", n: "'a net"):
    given(hf=netfilter(m) == netfilter(n), hl=netlimits(m) == netlimits(n))
    show(m == n)
    f: pair_fst(dest_net(m)) == pair_fst(dest_net(n)) = chain((pair_fst(dest_net(m)) == netfilter(m), L.netfilter_def), (... == netfilter(n), hf), (... == pair_fst(dest_net(n)), L.netfilter_def))
    s: pair_snd(dest_net(m)) == pair_snd(dest_net(n)) = chain((pair_snd(dest_net(m)) == netlimits(m), L.netlimits_def), (... == netlimits(n), hl), (... == pair_snd(dest_net(n)), L.netlimits_def))
    d: dest_net(m) == dest_net(n) = chain((dest_net(m) == Pair(pair_fst(dest_net(m)), pair_snd(dest_net(m))), L.pair_eta), (... == Pair(pair_fst(dest_net(n)), pair_snd(dest_net(n))), (f, s)), (... == dest_net(n), L.pair_eta))
    return chain((m == mk_net(dest_net(m)), L.net_abs_rep), (... == mk_net(dest_net(n)), d), (... == n, L.net_abs_rep))


@theorem(theory="metric")
def within_net_closed(net: "'a net", s: Set[a], t: Set[a], u: Set[a]):
    given(ht=t in image(lambda v: s & v, netfilter(net)), hu=u in image(lambda v: s & v, netfilter(net)))
    show(t & u in image(lambda v: s & v, netfilter(net)))
    et: any(t == s & v and v in netfilter(net) for v in subsets) = L.in_image
    eu: any(u == s & v and v in netfilter(net) for v in subsets) = L.in_image
    v, hv = choose(et)
    w, hw = choose(eu)
    vF: v in netfilter(net) = auto
    wF: w in netfilter(net) = auto
    tv: t == s & v = auto
    uw: u == s & w = auto
    m: v & w in netfilter(net) = L.netfilter_inter
    e: t & u == s & (v & w) = by(blast, tv, uw)
    both: t & u == s & (v & w) and v & w in netfilter(net) = auto
    ex: any(t & u == s & v and v in netfilter(net) for v in subsets) = by(witness=v & w)
    return L.in_image


@theorem(theory="metric")
def netfilter_within(net: "'a net", s: Set[a]):
    show(netfilter(within(net, s)) == image(lambda u: s & u, netfilter(net)))
    for t in subsets:
        for u in subsets:
            if t in image(lambda v: s & v, netfilter(net)):
                if u in image(lambda v: s & v, netfilter(net)):
                    m: t & u in image(lambda v: s & v, netfilter(net)) = L.within_net_closed
    return chain((netfilter(within(net, s)) == netfilter(mk_net(Pair(image(lambda u: s & u, netfilter(net)), netlimits(net)))), L.within_def), (... == image(lambda u: s & u, netfilter(net)), L.netfilter_mk_net))


@theorem(theory="metric")
def netlimits_within(net: "'a net", s: Set[a]):
    show(netlimits(within(net, s)) == netlimits(net))
    for t in subsets:
        for u in subsets:
            if t in image(lambda v: s & v, netfilter(net)):
                if u in image(lambda v: s & v, netfilter(net)):
                    m: t & u in image(lambda v: s & v, netfilter(net)) = L.within_net_closed
    return chain((netlimits(within(net, s)) == netlimits(mk_net(Pair(image(lambda u: s & u, netfilter(net)), netlimits(net)))), L.within_def), (... == netlimits(net), L.netlimits_mk_net))


@theorem(theory="metric")
def in_netfilter_within(net: "'a net", s: Set[a], t: Set[a]):
    show((t in netfilter(within(net, s))) == any(u in netfilter(net) and s & u == t for u in subsets))
    f: netfilter(within(net, s)) == image(lambda u: s & u, netfilter(net)) = L.netfilter_within
    i: (t in image(lambda u: s & u, netfilter(net))) == any(t == s & u and u in netfilter(net) for u in subsets) = L.in_image
    k: (t in netfilter(within(net, s))) == any(t == s & u and u in netfilter(net) for u in subsets) = by(f, i)
    q: any(t == s & u and u in netfilter(net) for u in subsets) == any(u in netfilter(net) and s & u == t for u in subsets) = by(blast)
    return by(k, q)


@theorem(theory="metric")
def net_within_univ(net: "'a net"):
    show(within(net, Set[a].univ) == net)
    for t in subsets:
        e: Set[a].univ & t == t = by(blast)
    for t in subsets:
        if t in image(lambda u: Set[a].univ & u, netfilter(net)):
            ex: any(t == Set[a].univ & u and u in netfilter(net) for u in subsets) = L.in_image
            u, hu = choose(ex)
            tu: t == Set[a].univ & u = auto
            eu: Set[a].univ & u == u = auto
            q: t == u = by(tu, eu)
            uF: u in netfilter(net) = auto
            r: t in netfilter(net) = by(q, uF)
        if t in netfilter(net):
            et: Set[a].univ & t == t = auto
            both: t == Set[a].univ & t and t in netfilter(net) = auto
            ex2: any(t == Set[a].univ & u and u in netfilter(net) for u in subsets) = by(witness=t)
            r2: t in image(lambda u: Set[a].univ & u, netfilter(net)) = L.in_image
        iff: (t in image(lambda u: Set[a].univ & u, netfilter(net))) == (t in netfilter(net)) = auto
    same: image(lambda u: Set[a].univ & u, netfilter(net)) == netfilter(net) = L.member_ext
    f: netfilter(within(net, Set[a].univ)) == netfilter(net) = by((L.netfilter_within, same))
    l: netlimits(within(net, Set[a].univ)) == netlimits(net) = L.netlimits_within
    return L.net_eq


@theorem(theory="metric")
def within_within(net: "'a net", s: Set[a], t: Set[a]):
    show(within(within(net, s), t) == within(net, s & t))
    for u in subsets:
        e: t & (s & u) == s & t & u = by(blast)
    for v in subsets:
        if v in image(lambda u: t & u, image(lambda u: s & u, netfilter(net))):
            ex: any(v == t & w and w in image(lambda u: s & u, netfilter(net)) for w in subsets) = L.in_image
            w, hw = choose(ex)
            wi: w in image(lambda u: s & u, netfilter(net)) = auto
            ex2: any(w == s & u and u in netfilter(net) for u in subsets) = L.in_image
            u, hu = choose(ex2)
            vw: v == t & w = auto
            wu: w == s & u = auto
            uF: u in netfilter(net) = auto
            eu: t & (s & u) == s & t & u = auto
            q: v == s & t & u = by((vw, wu, eu))
            both: v == s & t & u and u in netfilter(net) = auto
            ex3: any(v == s & t & u and u in netfilter(net) for u in subsets) = by(witness=u)
            r: v in image(lambda u: s & t & u, netfilter(net)) = L.in_image
        if v in image(lambda u: s & t & u, netfilter(net)):
            ex4: any(v == s & t & u and u in netfilter(net) for u in subsets) = L.in_image
            u, hu = choose(ex4)
            uF: u in netfilter(net) = auto
            vu: v == s & t & u = auto
            eu: t & (s & u) == s & t & u = auto
            same: s & u == s & u = auto
            both: s & u == s & u and u in netfilter(net) = auto
            ex5: any(s & u == s & w and w in netfilter(net) for w in subsets) = by(witness=u)
            i: s & u in image(lambda u: s & u, netfilter(net)) = L.in_image
            q: v == t & (s & u) = by(vu, eu)
            both2: v == t & (s & u) and s & u in image(lambda u: s & u, netfilter(net)) = auto
            ex6: any(v == t & w and w in image(lambda u: s & u, netfilter(net)) for w in subsets) = by(witness=s & u)
            r2: v in image(lambda u: t & u, image(lambda u: s & u, netfilter(net))) = L.in_image
        iff: (v in image(lambda u: t & u, image(lambda u: s & u, netfilter(net)))) == (v in image(lambda u: s & t & u, netfilter(net))) = auto
    img: image(lambda u: t & u, image(lambda u: s & u, netfilter(net))) == image(lambda u: s & t & u, netfilter(net)) = L.member_ext
    f: netfilter(within(within(net, s), t)) == netfilter(within(net, s & t)) = chain(
        (netfilter(within(within(net, s), t)) == image(lambda u: t & u, netfilter(within(net, s))), L.netfilter_within),
        (... == image(lambda u: t & u, image(lambda u: s & u, netfilter(net))), L.netfilter_within),
        (... == image(lambda u: s & t & u, netfilter(net)), img), (... == netfilter(within(net, s & t)), L.netfilter_within))
    l: netlimits(within(within(net, s), t)) == netlimits(within(net, s & t)) = chain(
        (netlimits(within(within(net, s), t)) == netlimits(within(net, s)), L.netlimits_within),
        (... == netlimits(net), L.netlimits_within), (... == netlimits(within(net, s & t)), L.netlimits_within))
    return L.net_eq


@theorem(theory="metric")
def eventually_mp(P: Pred[a], Q: Pred[a], net: "'a net"):
    given(hpq=eventually(lambda x: implies(P(x), Q(x)), net), hp=eventually(P, net))
    show(eventually(Q, net))
    pair: eventually(lambda x: implies(P(x), Q(x)), net) & eventually(P, net) = L.conjI
    both: eventually(lambda x: implies(P(x), Q(x)) & P(x), net) = L.eventually_and
    for x in a:
        if implies(P(x), Q(x)) & P(x):
            q: Q(x) = auto
    mono: all(implies(implies(P(x), Q(x)) & P(x), Q(x)) for x in a) & eventually(lambda x: implies(P(x), Q(x)) & P(x), net) = L.conjI
    return L.eventually_mono_conj


@theorem(theory="metric")
def eventually_true(net: "'a net"):
    show(eventually(lambda x: True, net) == True)
    t: True = L.trueI
    ev: eventually(lambda x: True, net) = L.always_eventually
    return auto


@theorem(theory="metric")
def real_bounded_shrink(s: Set[real]):
    show(real_bounded({x / (1 + abs(x)) for x in s}))
    for y in {x / (1 + abs(x)) for x in s}:
        ex: any((y == x / (1 + abs(x))) & (x in s) for x in real) = L.in_image
        x = choose(ex)
        yx: y == x / (1 + abs(x)) = L.conjD1
        nonneg: 0 <= abs(x) = L.real_abs_pos
        pos: 0 < 1 + abs(x) = linarith
        small: abs(x) <= 1 * (1 + abs(x)) = linarith
        quot: abs(x) / (1 + abs(x)) <= 1 = L.real_le_ldiv_eq
        den: abs(1 + abs(x)) == 1 + abs(x) = linarith
        eq: abs(y) == abs(x / (1 + abs(x))) == abs(x) / abs(1 + abs(x)) == abs(x) / (1 + abs(x)) = by(yx, L.real_abs_div, den)
        bound: abs(y) <= 1 = linarith
    exB: any(all(abs(y) <= B for y in {x / (1 + abs(x)) for x in s}) for B in real) = by(witness=1)
    return L.real_bounded_def


@theorem(theory="metric")
def eventually_forall(P: Fn[b, a, bool], net: "'a net", s: Set[b]):
    given(h=finite(s), hs=~(s == set()))
    show(eventually(lambda x: all(implies(c in s, P(c, x)) for c in b), net) == all(implies(c in s, eventually(P(c), net)) for c in b))
    if eventually(lambda x: all(implies(c in s, P(c, x)) for c in b), net):
        for c in b:
            if c in s:
                for x in a:
                    if all(implies(d in s, P(d, x)) for d in b):
                        p: P(c, x) = auto
                e: eventually(P(c), net) = L.eventually_mono
    if all(implies(c in Set[b](), eventually(P(c), net)) for c in b):
        for x in a:
            for c in b:
                if c in Set[b]():
                    f: P(c, x) = by(auto, L.member_empty_simp)
        b0: eventually(lambda x: all(implies(c in Set[b](), P(c, x)) for c in b), net) = L.always_eventually
    for y in b:
        for r in type(s):
            if implies(all(implies(c in r, eventually(P(c), net)) for c in b), eventually(lambda x: all(implies(c in r, P(c, x)) for c in b), net)):
                if all(implies(c in insert(y, r), eventually(P(c), net)) for c in b):
                    yin: y in insert(y, r) = auto
                    ey: eventually(P(y), net) = auto
                    for c in b:
                        if c in r:
                            either: c == y or c in r = auto
                            cin: c in insert(y, r) = L.member_insert
                            ec: eventually(P(c), net) = auto
                    er: eventually(lambda x: all(implies(c in r, P(c, x)) for c in b), net) = auto
                    pair: eventually(P(y), net) and eventually(lambda x: all(implies(c in r, P(c, x)) for c in b), net) = auto
                    both: eventually(lambda x: P(y, x) and all(implies(c in r, P(c, x)) for c in b), net) = L.eventually_and
                    for x in a:
                        if P(y, x) and all(implies(c in r, P(c, x)) for c in b):
                            for c in b:
                                if c in insert(y, r):
                                    either: c == y or c in r = L.member_insert
                                    q: P(c, x) = auto
                    goal: eventually(lambda x: all(implies(c in insert(y, r), P(c, x)) for c in b), net) = L.eventually_mono
    back: implies(all(implies(c in s, eventually(P(c), net)) for c in b), eventually(lambda x: all(implies(c in s, P(c, x)) for c in b), net)) = induct(L.finite_induct, s)
    return auto


# ``eventually_imp_within`` is stored after ``eventually_mono``, which its proof needs.


@theorem(theory="metric")
def eventually_imp_within(P: Pred[a], net: "'a net", s: Set[a]):
    given(h=eventually(P, net))
    show(eventually(P, within(net, s)))
    for x in a:
        if P(x):
            q: implies(x in s, P(x)) = auto
    e: eventually(lambda x: implies(x in s, P(x)), net) = L.eventually_mono
    return by(L.eventually_within_imp, e)


# The facts on ``eventually`` that HOL Light proves from the definition.


@theorem(theory="metric")
def eventually_intro(P: Pred[a], net: "'a net", u: Set[a]):
    given(hu=u in netfilter(net), h=all(implies(x in u, implies(~(x in netlimits(net)), P(x))) for x in a))
    show(eventually(P, net))
    for x in a:
        if x in diff(u, netlimits(net)):
            both: x in u and ~(x in netlimits(net)) = L.member_diff
            p: P(x) = auto
    pr: u in netfilter(net) and all(implies(x in diff(u, netlimits(net)), P(x)) for x in a) = L.conjI
    ex: any(u in netfilter(net) and all(implies(x in diff(u, netlimits(net)), P(x)) for x in a) for u in subsets) = by(witness=u)
    g: netfilter(net) == Set[Set[a]]() or any(u in netfilter(net) and all(implies(x in diff(u, netlimits(net)), P(x)) for x in a) for u in subsets) = auto
    return by(L.eventually_def, g)


@theorem(theory="metric")
def eventually_elim(P: Pred[a], net: "'a net", v: Set[a]):
    given(h=eventually(P, net), hv=v in netfilter(net))
    show(any(u in netfilter(net) and all(implies(x in u, implies(~(x in netlimits(net)), P(x))) for x in a) for u in subsets))
    e: netfilter(net) == Set[Set[a]]() or any(u in netfilter(net) and all(implies(x in diff(u, netlimits(net)), P(x)) for x in a) for u in subsets) = by(L.eventually_def, h)
    if netfilter(net) == Set[Set[a]]():
        z: netfilter(net) == Set[Set[a]]() = auto
        bad: v in Set[Set[a]]() = by(z, hv)
        f: any(u in netfilter(net) and all(implies(x in diff(u, netlimits(net)), P(x)) for x in a) for u in subsets) = by(auto, L.member_empty_simp)
    e2: any(u in netfilter(net) and all(implies(x in diff(u, netlimits(net)), P(x)) for x in a) for u in subsets) = auto
    u, hu = choose(e2)
    uF: u in netfilter(net) = auto
    ua: all(implies(x in diff(u, netlimits(net)), P(x)) for x in a) = auto
    for x in a:
        if x in u:
            if ~(x in netlimits(net)):
                both: x in u and ~(x in netlimits(net)) = auto
                d: x in diff(u, netlimits(net)) = L.member_diff
                p: P(x) = auto
    pr: u in netfilter(net) and all(implies(x in u, implies(~(x in netlimits(net)), P(x))) for x in a) = L.conjI
    return by(witness=u)


@theorem(theory="metric")
def eventually_empty(P: Pred[a], net: "'a net"):
    given(h=all(~(u in netfilter(net)) for u in subsets))
    show(eventually(P, net))
    for u in subsets:
        n: ~(u in netfilter(net)) = auto
        n2: (u in netfilter(net)) == (u in Set[Set[a]]()) = by(auto, L.member_empty_simp)
    z: netfilter(net) == Set[Set[a]]() = L.member_ext
    g: netfilter(net) == Set[Set[a]]() or any(u in netfilter(net) and all(implies(x in diff(u, netlimits(net)), P(x)) for x in a) for u in subsets) = auto
    return by(L.eventually_def, g)


@theorem(theory="metric")
def eventually_image(P: Pred[a], net: "'a net", F: "'b ⇒ 'a set"):
    given(hf=netfilter(net) == image(F, Set[b].univ), hl=netlimits(net) == Set[a]())
    show(eventually(P, net) == any(all(implies(x in F(k), P(x)) for x in a) for k in b))
    for k in b:
        r: F(k) == F(k) = auto
        un: k in Set[b].univ = L.member_univ
        pr: F(k) == F(k) and k in Set[b].univ = auto
        w: any(F(k) == F(j) and j in Set[b].univ for j in b) = by(witness=k)
        m: F(k) in image(F, Set[b].univ) = L.in_image
        mem: F(k) in netfilter(net) = by(hf, m)
    if eventually(P, net):
        some: any(implies(k == k, all(j == j for j in b)) for k in b) = L.drinker
        k0, _ = choose(some)
        m0: F(k0) in netfilter(net) = mem(k0)
        ex: any(u in netfilter(net) and all(implies(x in u, implies(~(x in netlimits(net)), P(x))) for x in a) for u in subsets) = L.eventually_elim
        u, hu = choose(ex)
        uF: u in netfilter(net) = auto
        uF2: u in image(F, Set[b].univ) = by(hf, uF)
        ek: any(u == F(j) and j in Set[b].univ for j in b) = L.in_image
        k, hk = choose(ek)
        uk: u == F(k) = auto
        for x in a:
            if x in F(k):
                xu: x in u = by(uk)
                ne: ~(x in Set[a]()) = by(auto, L.member_empty_simp)
                nl: ~(x in netlimits(net)) = by(hl, ne)
                p: P(x) = auto
        r1: any(all(implies(x in F(k), P(x)) for x in a) for k in b) = by(witness=k)
    if any(all(implies(x in F(k), P(x)) for x in a) for k in b):
        h: any(all(implies(x in F(k), P(x)) for x in a) for k in b) = auto
        k, hk = choose(h)
        mk: F(k) in netfilter(net) = mem(k)
        for x in a:
            if x in F(k):
                if ~(x in netlimits(net)):
                    p: P(x) = auto
        r2: eventually(P, net) = L.eventually_intro
    return auto


@theorem(theory="metric")
def eventually_mono_conj(P: Pred[a], Q: Pred[a], net: "'a net"):
    given(h=all(implies(P(x), Q(x)) for x in a) & eventually(P, net))
    show(eventually(Q, net))
    imp: all(implies(P(x), Q(x)) for x in a) = auto
    ev: eventually(P, net) = auto
    e: netfilter(net) == Set[Set[a]]() or any(u in netfilter(net) and all(implies(x in diff(u, netlimits(net)), P(x)) for x in a) for u in subsets) = by(L.eventually_def, ev)
    g: netfilter(net) == Set[Set[a]]() or any(u in netfilter(net) and all(implies(x in diff(u, netlimits(net)), Q(x)) for x in a) for u in subsets) = by(blast, e, imp)
    return by(L.eventually_def, g)


@theorem(theory="metric")
def always_eventually(P: Pred[a], net: "'a net"):
    given(h=all(P(x) for x in a))
    show(eventually(P, net))
    g: netfilter(net) == Set[Set[a]]() or any(u in netfilter(net) and all(implies(x in diff(u, netlimits(net)), P(x)) for x in a) for u in subsets) = by(blast, h)
    return by(L.eventually_def, g)


@theorem(theory="metric")
def eventually_happens(P: Pred[a], net: "'a net"):
    given(h=eventually(P, net))
    show(trivial_limit(net) or any(P(x) for x in a))
    if any(P(x) for x in a):
        r: trivial_limit(net) or any(P(x) for x in a) = auto
    else:
        for x in a:
            if P(x):
                ex: any(P(x) for x in a) = by(witness=x)
                f: False = auto
        pr: all(implies(P(x), False) for x in a) & eventually(P, net) = auto
        ev: eventually(lambda x: False, net) = L.eventually_mono_conj
        t: trivial_limit(net) = by(L.trivial_limit_def, ev)
        r: trivial_limit(net) or any(P(x) for x in a) = auto
    return auto


@theorem(theory="metric")
def eventually_and(P: Pred[a], Q: Pred[a], net: "'a net"):
    show(eventually(lambda x: P(x) & Q(x), net) == (eventually(P, net) & eventually(Q, net)))
    if eventually(lambda x: P(x) & Q(x), net):
        h: eventually(lambda x: P(x) & Q(x), net) = auto
        for x in a:
            if P(x) & Q(x):
                p: P(x) = auto
        pr: all(implies(P(x) & Q(x), P(x)) for x in a) & eventually(lambda x: P(x) & Q(x), net) = L.conjI
        p1: eventually(P, net) = L.eventually_mono_conj
        for x in a:
            if P(x) & Q(x):
                q: Q(x) = auto
        qr: all(implies(P(x) & Q(x), Q(x)) for x in a) & eventually(lambda x: P(x) & Q(x), net) = L.conjI
        q1: eventually(Q, net) = L.eventually_mono_conj
        both: eventually(P, net) & eventually(Q, net) = auto
    if eventually(P, net) & eventually(Q, net):
        hp: eventually(P, net) = auto
        hq: eventually(Q, net) = auto
        if any(v in netfilter(net) for v in subsets):
            hv: any(v in netfilter(net) for v in subsets) = auto
            v, vF = choose(hv)
            ep: any(u in netfilter(net) and all(implies(x in u, implies(~(x in netlimits(net)), P(x))) for x in a) for u in subsets) = L.eventually_elim
            eq: any(u in netfilter(net) and all(implies(x in u, implies(~(x in netlimits(net)), Q(x))) for x in a) for u in subsets) = L.eventually_elim
            s, hs = choose(ep)
            t, ht = choose(eq)
            sF: s in netfilter(net) = auto
            tF: t in netfilter(net) = auto
            st: s & t in netfilter(net) = L.netfilter_inter
            for x in a:
                if x in s & t:
                    if ~(x in netlimits(net)):
                        xx: x in s and x in t = L.member_inter_iff
                        xs: x in s = auto
                        xt: x in t = auto
                        px: P(x) = auto
                        qx: Q(x) = auto
                        pq: P(x) & Q(x) = auto
            r: eventually(lambda x: P(x) & Q(x), net) = L.eventually_intro
        else:
            for v in subsets:
                if v in netfilter(net):
                    w: any(v in netfilter(net) for v in subsets) = by(witness=v)
                    no: False = auto
                n: ~(v in netfilter(net)) = auto
            r: eventually(lambda x: P(x) & Q(x), net) = L.eventually_empty
    return auto


@theorem(theory="metric")
def eventually_within_imp(P: Pred[a], net: "'a net", s: Set[a]):
    show(eventually(P, within(net, s)) == eventually(lambda x: implies(x in s, P(x)), net))
    f: netfilter(within(net, s)) == image(lambda u: s & u, netfilter(net)) = L.netfilter_within
    l: netlimits(within(net, s)) == netlimits(net) = L.netlimits_within
    for u in subsets:
        if u in netfilter(net):
            r: s & u == s & u = auto
            pr: s & u == s & u and u in netfilter(net) = auto
            w: any(s & u == s & v and v in netfilter(net) for v in subsets) = by(witness=u)
            i: s & u in image(lambda u: s & u, netfilter(net)) = L.in_image
            m: s & u in netfilter(within(net, s)) = by(f, i)
    if any(v in netfilter(net) for v in subsets):
        hv: any(v in netfilter(net) for v in subsets) = auto
        v, vF = choose(hv)
        vW: s & v in netfilter(within(net, s)) = m(v)
        if eventually(P, within(net, s)):
            ex: any(u in netfilter(within(net, s)) and all(implies(x in u, implies(~(x in netlimits(within(net, s))), P(x))) for x in a) for u in subsets) = L.eventually_elim
            t, ht = choose(ex)
            tW: t in netfilter(within(net, s)) = auto
            ti: t in image(lambda u: s & u, netfilter(net)) = by(f, tW)
            eu: any(t == s & u and u in netfilter(net) for u in subsets) = L.in_image
            u, hu = choose(eu)
            tu: t == s & u = auto
            uF: u in netfilter(net) = auto
            for x in a:
                if x in u:
                    if ~(x in netlimits(net)):
                        if x in s:
                            xu: x in u = auto
                            xs: x in s = auto
                            xx: x in s & u = by(blast, xs, xu)
                            xt: x in t = by(tu, xx)
                            nl: ~(x in netlimits(within(net, s))) = by(l)
                            p: P(x) = auto
            r1: eventually(lambda x: implies(x in s, P(x)), net) = L.eventually_intro
        if eventually(lambda x: implies(x in s, P(x)), net):
            ex2: any(u in netfilter(net) and all(implies(x in u, implies(~(x in netlimits(net)), implies(x in s, P(x)))) for x in a) for u in subsets) = L.eventually_elim
            u, hu = choose(ex2)
            uF: u in netfilter(net) = auto
            uW: s & u in netfilter(within(net, s)) = m(u)
            for x in a:
                if x in s & u:
                    if ~(x in netlimits(within(net, s))):
                        xx: x in s and x in u = L.member_inter_iff
                        xs: x in s = auto
                        xu: x in u = auto
                        nl0: ~(x in netlimits(within(net, s))) = auto
                        nl: ~(x in netlimits(net)) = by(l, nl0)
                        p: P(x) = auto
            r2: eventually(P, within(net, s)) = L.eventually_intro
        goal: eventually(P, within(net, s)) == eventually(lambda x: implies(x in s, P(x)), net) = auto
    else:
        for v in subsets:
            if v in netfilter(net):
                w2: any(v in netfilter(net) for v in subsets) = by(witness=v)
                bad: False = auto
            n: ~(v in netfilter(net)) = auto
        e1: eventually(lambda x: implies(x in s, P(x)), net) = L.eventually_empty
        for t in subsets:
            if t in netfilter(within(net, s)):
                tW: t in netfilter(within(net, s)) = auto
                ti: t in image(lambda u: s & u, netfilter(net)) = by(f, tW)
                eu: any(t == s & u and u in netfilter(net) for u in subsets) = L.in_image
                u, hu = choose(eu)
                uF: u in netfilter(net) = auto
                nu: ~(u in netfilter(net)) = n(u)
                bad2: False = auto
            nt: ~(t in netfilter(within(net, s))) = auto
        e2: eventually(P, within(net, s)) = L.eventually_empty
        goal: eventually(P, within(net, s)) == eventually(lambda x: implies(x in s, P(x)), net) = auto
    return auto


# The nets of sequences and of the two ends of the real line: images of a family of sets.


@theorem(theory="metric")
def from_inter_from(m: nat, n: nat):
    show(from_(m) & from_(n) == from_(max(m, n)))
    for x in nat:
        i1: (x in from_(m)) == (m <= x) = L.in_from
        i2: (x in from_(n)) == (n <= x) = L.in_from
        i3: (x in from_(max(m, n))) == (max(m, n) <= x) = L.in_from
        e: (x in from_(m) & from_(n)) == (x in from_(max(m, n))) = by(blast, i1, i2, i3)
    return L.member_ext


@theorem(theory="metric")
def image_from_closed(s: Set[nat], t: Set[nat]):
    given(hs=s in image(from_, Set[nat].univ), ht=t in image(from_, Set[nat].univ))
    show(s & t in image(from_, Set[nat].univ))
    es: any(s == from_(k) and k in Set[nat].univ for k in nat) = L.in_image
    et: any(t == from_(k) and k in Set[nat].univ for k in nat) = L.in_image
    m, hm = choose(es)
    n, hn = choose(et)
    sm: s == from_(m) = auto
    tn: t == from_(n) = auto
    c: from_(m) & from_(n) == from_(max(m, n)) = L.from_inter_from
    e: s & t == from_(max(m, n)) = by((sm, tn, c))
    u: max(m, n) in Set[nat].univ = L.member_univ
    both: s & t == from_(max(m, n)) and max(m, n) in Set[nat].univ = auto
    ex: any(s & t == from_(k) and k in Set[nat].univ for k in nat) = by(witness=max(m, n))
    return L.in_image


@theorem(theory="metric")
def netfilter_sequentially():
    show(netfilter(sequentially) == image(from_, Set[nat].univ))
    for s in nat_sets:
        for t in nat_sets:
            if s in image(from_, Set[nat].univ):
                if t in image(from_, Set[nat].univ):
                    m: s & t in image(from_, Set[nat].univ) = L.image_from_closed
    return by((L.sequentially_def, L.netfilter_mk_net))


@theorem(theory="metric")
def netlimits_sequentially():
    show(netlimits(sequentially) == Set[nat]())
    for s in nat_sets:
        for t in nat_sets:
            if s in image(from_, Set[nat].univ):
                if t in image(from_, Set[nat].univ):
                    m: s & t in image(from_, Set[nat].univ) = L.image_from_closed
    return by((L.sequentially_def, L.netlimits_mk_net))


@theorem(theory="metric")
def eventually_sequentially(P: Pred[nat]):
    show(eventually(P, sequentially) == any(all(implies(N <= n, P(n)) for n in nat) for N in nat))
    f: netfilter(sequentially) == image(from_, Set[nat].univ) = L.netfilter_sequentially
    l: netlimits(sequentially) == Set[nat]() = L.netlimits_sequentially
    e: eventually(P, sequentially) == any(all(implies(n in from_(N), P(n)) for n in nat) for N in nat) = L.eventually_image
    for N in nat:
        for n in nat:
            i: (n in from_(N)) == (N <= n) = L.in_from
    q: any(all(implies(n in from_(N), P(n)) for n in nat) for N in nat) == any(all(implies(N <= n, P(n)) for n in nat) for N in nat) = by(blast, i)
    return by(e, q)


# The three nets at the ends of the real line.


@theorem(theory="metric")
def at_infinity_closed(s: Set[real], t: Set[real]):
    given(hs=s in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= abs(x)}), Set[real].univ), ht=t in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= abs(x)}), Set[real].univ))
    show(s & t in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= abs(x)}), Set[real].univ))
    es: any(s == {x for x in real if k <= abs(x)} and k in Set[real].univ for k in real) = L.in_image
    et: any(t == {x for x in real if k <= abs(x)} and k in Set[real].univ for k in real) = L.in_image
    m, hm = choose(es)
    n, hn = choose(et)
    sm: s == {x for x in real if m <= abs(x)} = auto
    tn: t == {x for x in real if n <= abs(x)} = auto
    c: {x for x in real if m <= abs(x)} & {x for x in real if n <= abs(x)} == {x for x in real if max(m, n) <= abs(x)} = by(blast)
    e: s & t == {x for x in real if max(m, n) <= abs(x)} = by((sm, tn, c))
    u: max(m, n) in Set[real].univ = L.member_univ
    both: s & t == {x for x in real if max(m, n) <= abs(x)} and max(m, n) in Set[real].univ = auto
    ex: any(s & t == {x for x in real if k <= abs(x)} and k in Set[real].univ for k in real) = by(witness=max(m, n))
    return L.in_image


@theorem(theory="metric")
def netfilter_at_infinity():
    show(netfilter(at_infinity) == image(Fn[real, Set[real]](lambda b: {x for x in real if b <= abs(x)}), Set[real].univ))
    for s in real_sets:
        for t in real_sets:
            if s in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= abs(x)}), Set[real].univ):
                if t in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= abs(x)}), Set[real].univ):
                    m: s & t in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= abs(x)}), Set[real].univ) = L.at_infinity_closed
    return by((L.at_infinity_def, L.netfilter_mk_net))


@theorem(theory="metric")
def netlimits_at_infinity():
    show(netlimits(at_infinity) == Set[real]())
    for s in real_sets:
        for t in real_sets:
            if s in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= abs(x)}), Set[real].univ):
                if t in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= abs(x)}), Set[real].univ):
                    m: s & t in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= abs(x)}), Set[real].univ) = L.at_infinity_closed
    return by((L.at_infinity_def, L.netlimits_mk_net))


@theorem(theory="metric")
def eventually_at_infinity(P: Pred[real]):
    show(eventually(P, at_infinity) == any(all(implies(b <= abs(x), P(x)) for x in real) for b in real))
    f: netfilter(at_infinity) == image(Fn[real, Set[real]](lambda b: {x for x in real if b <= abs(x)}), Set[real].univ) = L.netfilter_at_infinity
    l: netlimits(at_infinity) == Set[real]() = L.netlimits_at_infinity
    e: eventually(P, at_infinity) == any(all(implies(x in {x for x in real if b <= abs(x)}, P(x)) for x in real) for b in real) = L.eventually_image
    q: any(all(implies(x in {x for x in real if b <= abs(x)}, P(x)) for x in real) for b in real) == any(all(implies(b <= abs(x), P(x)) for x in real) for b in real) = by(blast)
    return by(e, q)


@theorem(theory="metric")
def trivial_limit_at_infinity():
    show(~trivial_limit(at_infinity))
    if trivial_limit(at_infinity):
        t: trivial_limit(at_infinity) = auto
        e: eventually(lambda x: False, at_infinity) = by(L.trivial_limit_def, t)
        ex: any(all(implies(b <= abs(x), False) for x in real) for b in real) = by(L.eventually_at_infinity, e)
        b, hb = choose(ex)
        g: b <= abs(abs(b)) = by(blast)
        i: implies(b <= abs(abs(b)), False) = hb(abs(b))
        z: False = auto
    return auto


@theorem(theory="metric")
def at_posinfinity_closed(s: Set[real], t: Set[real]):
    given(hs=s in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= x}), Set[real].univ), ht=t in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= x}), Set[real].univ))
    show(s & t in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= x}), Set[real].univ))
    es: any(s == {x for x in real if k <= x} and k in Set[real].univ for k in real) = L.in_image
    et: any(t == {x for x in real if k <= x} and k in Set[real].univ for k in real) = L.in_image
    m, hm = choose(es)
    n, hn = choose(et)
    sm: s == {x for x in real if m <= x} = auto
    tn: t == {x for x in real if n <= x} = auto
    c: {x for x in real if m <= x} & {x for x in real if n <= x} == {x for x in real if max(m, n) <= x} = by(blast)
    e: s & t == {x for x in real if max(m, n) <= x} = by((sm, tn, c))
    u: max(m, n) in Set[real].univ = L.member_univ
    both: s & t == {x for x in real if max(m, n) <= x} and max(m, n) in Set[real].univ = auto
    ex: any(s & t == {x for x in real if k <= x} and k in Set[real].univ for k in real) = by(witness=max(m, n))
    return L.in_image


@theorem(theory="metric")
def netfilter_at_posinfinity():
    show(netfilter(at_posinfinity) == image(Fn[real, Set[real]](lambda b: {x for x in real if b <= x}), Set[real].univ))
    for s in real_sets:
        for t in real_sets:
            if s in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= x}), Set[real].univ):
                if t in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= x}), Set[real].univ):
                    m: s & t in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= x}), Set[real].univ) = L.at_posinfinity_closed
    return by((L.at_posinfinity_def, L.netfilter_mk_net))


@theorem(theory="metric")
def netlimits_at_posinfinity():
    show(netlimits(at_posinfinity) == Set[real]())
    for s in real_sets:
        for t in real_sets:
            if s in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= x}), Set[real].univ):
                if t in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= x}), Set[real].univ):
                    m: s & t in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= x}), Set[real].univ) = L.at_posinfinity_closed
    return by((L.at_posinfinity_def, L.netlimits_mk_net))


@theorem(theory="metric")
def at_posinfinity_gspec():
    # HOL Light's definition as it stands, which writes the family with GSPEC and SETSPEC.
    show(at_posinfinity == mk_net(Pair(gspec(Pred[Set[real]](lambda v: any(setspec(v, b in Set[real].univ, {x for x in real if b <= x}) for b in real))), Set[real]())))
    g: gspec(Pred[Set[real]](lambda v: any(setspec(v, b in Set[real].univ, {x for x in real if b <= x}) for b in real))) == {y for y in real_sets if any(y == {x for x in real if b <= x} for b in real)} = L.gspec_setspec_univ
    for y in real_sets:
        i: (y in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= x}), Set[real].univ)) == any(y == {x for x in real if b <= x} and b in Set[real].univ for b in real) = L.in_image
        j: (y in {y for y in real_sets if any(y == {x for x in real if b <= x} for b in real)}) == any(y == {x for x in real if b <= x} for b in real) = L.member_collect
        e: (y in image(Fn[real, Set[real]](lambda b: {x for x in real if b <= x}), Set[real].univ)) == (y in {y for y in real_sets if any(y == {x for x in real if b <= x} for b in real)}) = by(blast, i, j)
    q: image(Fn[real, Set[real]](lambda b: {x for x in real if b <= x}), Set[real].univ) == {y for y in real_sets if any(y == {x for x in real if b <= x} for b in real)} = L.member_ext
    return by((L.at_posinfinity_def, q, g))


@theorem(theory="metric")
def eventually_at_posinfinity(P: Pred[real]):
    show(eventually(P, at_posinfinity) == any(all(implies(b <= x, P(x)) for x in real) for b in real))
    f: netfilter(at_posinfinity) == image(Fn[real, Set[real]](lambda b: {x for x in real if b <= x}), Set[real].univ) = L.netfilter_at_posinfinity
    l: netlimits(at_posinfinity) == Set[real]() = L.netlimits_at_posinfinity
    e: eventually(P, at_posinfinity) == any(all(implies(x in {x for x in real if b <= x}, P(x)) for x in real) for b in real) = L.eventually_image
    q: any(all(implies(x in {x for x in real if b <= x}, P(x)) for x in real) for b in real) == any(all(implies(b <= x, P(x)) for x in real) for b in real) = by(blast)
    return by(e, q)


@theorem(theory="metric")
def trivial_limit_at_posinfinity():
    show(~trivial_limit(at_posinfinity))
    if trivial_limit(at_posinfinity):
        t: trivial_limit(at_posinfinity) = auto
        e: eventually(lambda x: False, at_posinfinity) = by(L.trivial_limit_def, t)
        ex: any(all(implies(b <= x, False) for x in real) for b in real) = by(L.eventually_at_posinfinity, e)
        b, hb = choose(ex)
        g: b <= b = linarith
        i: implies(b <= b, False) = hb(b)
        z: False = auto
    return auto


@theorem(theory="metric")
def at_neginfinity_closed(s: Set[real], t: Set[real]):
    given(hs=s in image(Fn[real, Set[real]](lambda b: {x for x in real if x <= b}), Set[real].univ), ht=t in image(Fn[real, Set[real]](lambda b: {x for x in real if x <= b}), Set[real].univ))
    show(s & t in image(Fn[real, Set[real]](lambda b: {x for x in real if x <= b}), Set[real].univ))
    es: any(s == {x for x in real if x <= k} and k in Set[real].univ for k in real) = L.in_image
    et: any(t == {x for x in real if x <= k} and k in Set[real].univ for k in real) = L.in_image
    m, hm = choose(es)
    n, hn = choose(et)
    sm: s == {x for x in real if x <= m} = auto
    tn: t == {x for x in real if x <= n} = auto
    c: {x for x in real if x <= m} & {x for x in real if x <= n} == {x for x in real if x <= min(m, n)} = by(blast)
    e: s & t == {x for x in real if x <= min(m, n)} = by((sm, tn, c))
    u: min(m, n) in Set[real].univ = L.member_univ
    both: s & t == {x for x in real if x <= min(m, n)} and min(m, n) in Set[real].univ = auto
    ex: any(s & t == {x for x in real if x <= k} and k in Set[real].univ for k in real) = by(witness=min(m, n))
    return L.in_image


@theorem(theory="metric")
def netfilter_at_neginfinity():
    show(netfilter(at_neginfinity) == image(Fn[real, Set[real]](lambda b: {x for x in real if x <= b}), Set[real].univ))
    for s in real_sets:
        for t in real_sets:
            if s in image(Fn[real, Set[real]](lambda b: {x for x in real if x <= b}), Set[real].univ):
                if t in image(Fn[real, Set[real]](lambda b: {x for x in real if x <= b}), Set[real].univ):
                    m: s & t in image(Fn[real, Set[real]](lambda b: {x for x in real if x <= b}), Set[real].univ) = L.at_neginfinity_closed
    return by((L.at_neginfinity_def, L.netfilter_mk_net))


@theorem(theory="metric")
def netlimits_at_neginfinity():
    show(netlimits(at_neginfinity) == Set[real]())
    for s in real_sets:
        for t in real_sets:
            if s in image(Fn[real, Set[real]](lambda b: {x for x in real if x <= b}), Set[real].univ):
                if t in image(Fn[real, Set[real]](lambda b: {x for x in real if x <= b}), Set[real].univ):
                    m: s & t in image(Fn[real, Set[real]](lambda b: {x for x in real if x <= b}), Set[real].univ) = L.at_neginfinity_closed
    return by((L.at_neginfinity_def, L.netlimits_mk_net))


@theorem(theory="metric")
def at_neginfinity_gspec():
    # HOL Light's definition as it stands, which writes the family with GSPEC and SETSPEC.
    show(at_neginfinity == mk_net(Pair(gspec(Pred[Set[real]](lambda v: any(setspec(v, b in Set[real].univ, {x for x in real if x <= b}) for b in real))), Set[real]())))
    g: gspec(Pred[Set[real]](lambda v: any(setspec(v, b in Set[real].univ, {x for x in real if x <= b}) for b in real))) == {y for y in real_sets if any(y == {x for x in real if x <= b} for b in real)} = L.gspec_setspec_univ
    for y in real_sets:
        i: (y in image(Fn[real, Set[real]](lambda b: {x for x in real if x <= b}), Set[real].univ)) == any(y == {x for x in real if x <= b} and b in Set[real].univ for b in real) = L.in_image
        j: (y in {y for y in real_sets if any(y == {x for x in real if x <= b} for b in real)}) == any(y == {x for x in real if x <= b} for b in real) = L.member_collect
        e: (y in image(Fn[real, Set[real]](lambda b: {x for x in real if x <= b}), Set[real].univ)) == (y in {y for y in real_sets if any(y == {x for x in real if x <= b} for b in real)}) = by(blast, i, j)
    q: image(Fn[real, Set[real]](lambda b: {x for x in real if x <= b}), Set[real].univ) == {y for y in real_sets if any(y == {x for x in real if x <= b} for b in real)} = L.member_ext
    return by((L.at_neginfinity_def, q, g))


@theorem(theory="metric")
def eventually_at_neginfinity(P: Pred[real]):
    show(eventually(P, at_neginfinity) == any(all(implies(x <= b, P(x)) for x in real) for b in real))
    f: netfilter(at_neginfinity) == image(Fn[real, Set[real]](lambda b: {x for x in real if x <= b}), Set[real].univ) = L.netfilter_at_neginfinity
    l: netlimits(at_neginfinity) == Set[real]() = L.netlimits_at_neginfinity
    e: eventually(P, at_neginfinity) == any(all(implies(x in {x for x in real if x <= b}, P(x)) for x in real) for b in real) = L.eventually_image
    q: any(all(implies(x in {x for x in real if x <= b}, P(x)) for x in real) for b in real) == any(all(implies(x <= b, P(x)) for x in real) for b in real) = by(blast)
    return by(e, q)


@theorem(theory="metric")
def trivial_limit_at_neginfinity():
    show(~trivial_limit(at_neginfinity))
    if trivial_limit(at_neginfinity):
        t: trivial_limit(at_neginfinity) = auto
        e: eventually(lambda x: False, at_neginfinity) = by(L.trivial_limit_def, t)
        ex: any(all(implies(x <= b, False) for x in real) for b in real) = by(L.eventually_at_neginfinity, e)
        b, hb = choose(ex)
        g: b <= b = linarith
        i: implies(b <= b, False) = hb(b)
        z: False = auto
    return auto


# The net at a point of a topological space, and limits in such a space.


@theorem(theory="metric")
def neighbourhoods_closed(top: "'a topology", x: a, s: Set[a], t: Set[a]):
    given(hs=s in {u for u in subsets if open_in(top, u) and x in u}, ht=t in {u for u in subsets if open_in(top, u) and x in u})
    show(s & t in {u for u in subsets if open_in(top, u) and x in u})
    os: open_in(top, s) = by(blast, hs)
    ot: open_in(top, t) = by(blast, ht)
    xs: x in s = by(blast, hs)
    xt: x in t = by(blast, ht)
    o: open_in(top, s & t) = L.open_in_inter
    i: x in s & t = by(blast, xs, xt)
    both: open_in(top, s & t) and x in s & t = auto
    return L.member_collect


@theorem(theory="metric")
def netfilter_atpointof(top: "'a topology", x: a):
    show(netfilter(atpointof(top, x)) == {u for u in subsets if open_in(top, u) and x in u})
    for s in subsets:
        for t in subsets:
            if s in {u for u in subsets if open_in(top, u) and x in u}:
                if t in {u for u in subsets if open_in(top, u) and x in u}:
                    m: s & t in {u for u in subsets if open_in(top, u) and x in u} = L.neighbourhoods_closed
    return by((L.atpointof_def, L.netfilter_mk_net))


@theorem(theory="metric")
def netlimits_atpointof(top: "'a topology", x: a):
    show(netlimits(atpointof(top, x)) == {x})
    for s in subsets:
        for t in subsets:
            if s in {u for u in subsets if open_in(top, u) and x in u}:
                if t in {u for u in subsets if open_in(top, u) and x in u}:
                    m: s & t in {u for u in subsets if open_in(top, u) and x in u} = L.neighbourhoods_closed
    return by((L.atpointof_def, L.netlimits_mk_net))


@theorem(theory="metric")
def netlimit_unique(net: "'a net", x: a):
    given(h=netlimits(net) == {x})
    show(netlimit(net) == x)
    for y in a:
        i: (y in {x}) == (y == x) = by(blast)
        m: (y in netlimits(net)) == (y == x) = by(h, i)
    s: Some(Pred[a](lambda y: y in netlimits(net))) == x = L.some_unique
    return by((L.netlimit_def, s))


@theorem(theory="metric")
def netlimit_atpointof(top: "'a topology", x: a):
    show(netlimit(atpointof(top, x)) == x)
    l: netlimits(atpointof(top, x)) == {x} = L.netlimits_atpointof
    return L.netlimit_unique


@theorem(theory="metric")
def netlimit_atpointof_within(top: "'a topology", x: a, s: Set[a]):
    show(netlimit(within(atpointof(top, x), s)) == x)
    l: netlimits(within(atpointof(top, x), s)) == {x} = by((L.netlimits_within, L.netlimits_atpointof))
    return L.netlimit_unique


@theorem(theory="metric")
def eventually_atpointof(P: Pred[a], top: "'a topology", x: a):
    show(eventually(P, atpointof(top, x)) == implies(x in topspace(top), any(open_in(top, u) and x in u and all(implies(y in u, implies(~(y == x), P(y))) for y in a) for u in subsets)))
    f: netfilter(atpointof(top, x)) == {u for u in subsets if open_in(top, u) and x in u} = L.netfilter_atpointof
    l: netlimits(atpointof(top, x)) == {x} = L.netlimits_atpointof
    for y in a:
        i: (y in {x}) == (y == x) = by(blast)
        nl: (y in netlimits(atpointof(top, x))) == (y == x) = by(l, i)
    for u in subsets:
        j: (u in {u for u in subsets if open_in(top, u) and x in u}) == (open_in(top, u) and x in u) = L.member_collect
        fl: (u in netfilter(atpointof(top, x))) == (open_in(top, u) and x in u) = by(f, j)
    if eventually(P, atpointof(top, x)):
        if x in topspace(top):
            xt: x in topspace(top) = auto
            o: open_in(top, topspace(top)) = L.open_in_topspace
            m: topspace(top) in netfilter(atpointof(top, x)) = by(blast, fl, o, xt)
            ex: any(u in netfilter(atpointof(top, x)) and all(implies(y in u, implies(~(y in netlimits(atpointof(top, x))), P(y))) for y in a) for u in subsets) = L.eventually_elim
            r1: any(open_in(top, u) and x in u and all(implies(y in u, implies(~(y == x), P(y))) for y in a) for u in subsets) = by(blast, ex, fl, nl)
    if implies(x in topspace(top), any(open_in(top, u) and x in u and all(implies(y in u, implies(~(y == x), P(y))) for y in a) for u in subsets)):
        if x in topspace(top):
            ex2: any(open_in(top, u) and x in u and all(implies(y in u, implies(~(y == x), P(y))) for y in a) for u in subsets) = auto
            u, hu = choose(ex2)
            m2: u in netfilter(atpointof(top, x)) = by(blast, fl, hu)
            k: all(implies(y in u, implies(~(y in netlimits(atpointof(top, x))), P(y))) for y in a) = by(blast, hu, nl)
            r2: eventually(P, atpointof(top, x)) = L.eventually_intro
        else:
            for u in subsets:
                if u in netfilter(atpointof(top, x)):
                    uF: u in netfilter(atpointof(top, x)) = auto
                    nx: ~(x in topspace(top)) = auto
                    ou: open_in(top, u) = by(blast, fl, uF)
                    xu: x in u = by(blast, fl, uF)
                    sub: u <= topspace(top) = L.open_in_subset
                    no: False = by(blast, sub, xu, nx)
                n: ~(u in netfilter(atpointof(top, x))) = auto
            r2: eventually(P, atpointof(top, x)) = L.eventually_empty
    return auto


@theorem(theory="metric")
def limitin_const(top: "'b topology", l: b, net: "'a net"):
    given(hl=l in topspace(top))
    show(limitin(top, lambda x: l, l, net))
    for u in target_sets:
        if open_in(top, u) and l in u:
            for x in points:
                m: l in u = auto
            e: eventually(lambda x: l in u, net) = L.always_eventually
    both: l in topspace(top) and all(implies(open_in(top, u) and l in u, eventually(lambda x: l in u, net)) for u in target_sets) = L.conjI
    return L.limitin_def


@theorem(theory="metric")
def limitin_within(top: "'b topology", f: Fn[a, b], l: b, net: "'a net", s: Set[a]):
    given(h=limitin(top, f, l, net))
    show(limitin(top, f, l, within(net, s)))
    d: l in topspace(top) and all(implies(open_in(top, u) and l in u, eventually(lambda x: f(x) in u, net)) for u in target_sets) = by(L.limitin_def, h)
    dl: l in topspace(top) = auto
    da: all(implies(open_in(top, u) and l in u, eventually(lambda x: f(x) in u, net)) for u in target_sets) = auto
    for u in target_sets:
        if open_in(top, u) and l in u:
            e: eventually(lambda x: f(x) in u, net) = da(u)
            for x in a:
                if f(x) in u:
                    q: implies(x in s, f(x) in u) = auto
            pr: all(implies(f(x) in u, implies(x in s, f(x) in u)) for x in a) & eventually(lambda x: f(x) in u, net) = L.conjI
            e2: eventually(lambda x: implies(x in s, f(x) in u), net) = L.eventually_mono_conj
            r: eventually(lambda x: f(x) in u, within(net, s)) = by(L.eventually_within_imp, e2)
    both: l in topspace(top) and all(implies(open_in(top, u) and l in u, eventually(lambda x: f(x) in u, within(net, s))) for u in target_sets) = L.conjI
    return L.limitin_def


@theorem(theory="metric")
def limitin_transform_eventually(top: "'b topology", f: Fn[a, b], g: Fn[a, b], l: b, net: "'a net"):
    given(hfg=eventually(lambda x: f(x) == g(x), net), h=limitin(top, f, l, net))
    show(limitin(top, g, l, net))
    d: l in topspace(top) and all(implies(open_in(top, u) and l in u, eventually(lambda x: f(x) in u, net)) for u in target_sets) = by(L.limitin_def, h)
    dl: l in topspace(top) = auto
    da: all(implies(open_in(top, u) and l in u, eventually(lambda x: f(x) in u, net)) for u in target_sets) = auto
    for u in target_sets:
        if open_in(top, u) and l in u:
            e: eventually(lambda x: f(x) in u, net) = da(u)
            for x in a:
                if f(x) == g(x):
                    i1: f(x) == g(x) = auto
                    if f(x) in u:
                        i2: f(x) in u = auto
                        q: g(x) in u = by(i1, i2)
            e2: eventually(lambda x: implies(f(x) in u, g(x) in u), net) = L.eventually_mono
            r: eventually(lambda x: g(x) in u, net) = L.eventually_mp
    both: l in topspace(top) and all(implies(open_in(top, u) and l in u, eventually(lambda x: g(x) in u, net)) for u in target_sets) = L.conjI
    return L.limitin_def


@theorem(theory="metric")
def limitin_trivial(top: "'b topology", f: Fn[a, b], l: b, net: "'a net"):
    given(h=trivial_limit(net), hl=l in topspace(top))
    show(limitin(top, f, l, net))
    for u in target_sets:
        if open_in(top, u) and l in u:
            r: eventually(lambda x: f(x) in u, net) = L.eventually_trivial
    both: l in topspace(top) and all(implies(open_in(top, u) and l in u, eventually(lambda x: f(x) in u, net)) for u in target_sets) = L.conjI
    return L.limitin_def


# Metric spaces, their topology, and limits by the distance.


@theorem(theory="metric")
def is_metric_space_empty(d: "('a, 'a) prod ⇒ real"):
    show(is_metric_space(Pair(Set[a](), d)))
    p1: all(all(implies(x in Set[a]() and y in Set[a](), 0 <= d(Pair(x, y))) for y in points) for x in points) = by(blast)
    p2: all(all(implies(x in Set[a]() and y in Set[a](), (d(Pair(x, y)) == 0) == (x == y)) for y in points) for x in points) = by(blast)
    p3: all(all(implies(x in Set[a]() and y in Set[a](), d(Pair(x, y)) == d(Pair(y, x))) for y in points) for x in points) = by(blast)
    p4: all(all(all(implies(x in Set[a]() and y in Set[a]() and z in Set[a](), d(Pair(x, z)) <= d(Pair(x, y)) + d(Pair(y, z))) for z in points) for y in points) for x in points) = by(blast)
    return by(L.is_metric_space_def_1, p1, p2, p3, p4)


@theorem(theory="metric")
def metric_exists():
    show(any(is_metric_space(m) for m in metric_pairs))
    some: any(implies(is_metric_space(Pair(Set[a](), d)), all(is_metric_space(Pair(Set[a](), e)) for e in distances)) for d in distances) = L.drinker
    d, _ = choose(some)
    m: is_metric_space(Pair(Set[a](), d)) = L.is_metric_space_empty
    return by(witness=Pair(Set[a](), d))


@theorem(theory="metric")
def is_metric_space_mspace(m: "'a metric"):
    show(is_metric_space(Pair(mspace(m), mdist(m))))
    back: mk_metric(dest_metric(m)) == m = L.metric_abs_rep
    e: dest_metric(mk_metric(dest_metric(m))) == dest_metric(m) = back
    law: is_metric_space(dest_metric(m)) = by(L.metric_rep_abs, e)
    d: Pair(mspace(m), mdist(m)) == dest_metric(m) = by((L.mspace_def, L.mdist_def, L.pair_eta))
    return by(d, law)


@theorem(theory="metric")
def mspace_mk_metric(s: Set[a], d: "('a, 'a) prod ⇒ real"):
    given(h=is_metric_space(Pair(s, d)))
    show(mspace(mk_metric(Pair(s, d))) == s)
    e: dest_metric(mk_metric(Pair(s, d))) == Pair(s, d) = L.metric_rep_abs
    return chain((mspace(mk_metric(Pair(s, d))) == pair_fst(dest_metric(mk_metric(Pair(s, d)))), L.mspace_def), (... == pair_fst(Pair(s, d)), e), (... == s, L.pair_fst_def_1))


@theorem(theory="metric")
def mdist_mk_metric(s: Set[a], d: "('a, 'a) prod ⇒ real"):
    given(h=is_metric_space(Pair(s, d)))
    show(mdist(mk_metric(Pair(s, d))) == d)
    e: dest_metric(mk_metric(Pair(s, d))) == Pair(s, d) = L.metric_rep_abs
    return chain((mdist(mk_metric(Pair(s, d))) == pair_snd(dest_metric(mk_metric(Pair(s, d)))), L.mdist_def), (... == pair_snd(Pair(s, d)), e), (... == d, L.pair_snd_def_1))


@theorem(theory="metric")
def mdist_pos_le(m: "'a metric", x: a, y: a):
    given(hx=x in mspace(m), hy=y in mspace(m))
    show(0 <= mdist(m, Pair(x, y)))
    i: is_metric_space(Pair(mspace(m), mdist(m))) = L.is_metric_space_mspace
    laws = L.is_metric_space_def_1(i)
    law: all(all(implies(x in mspace(m) and y in mspace(m), 0 <= mdist(m, Pair(x, y))) for y in a) for x in a) = auto
    return by(blast, law, hx, hy)


@theorem(theory="metric")
def mdist_eq_0(m: "'a metric", x: a, y: a):
    given(hx=x in mspace(m), hy=y in mspace(m))
    show((mdist(m, Pair(x, y)) == 0) == (x == y))
    i: is_metric_space(Pair(mspace(m), mdist(m))) = L.is_metric_space_mspace
    laws = L.is_metric_space_def_1(i)
    law: all(all(implies(x in mspace(m) and y in mspace(m), (mdist(m, Pair(x, y)) == 0) == (x == y)) for y in a) for x in a) = auto
    both: x in mspace(m) and y in mspace(m) = auto
    return by(law, both)


@theorem(theory="metric")
def mdist_sym(m: "'a metric", x: a, y: a):
    given(hx=x in mspace(m), hy=y in mspace(m))
    show(mdist(m, Pair(x, y)) == mdist(m, Pair(y, x)))
    i: is_metric_space(Pair(mspace(m), mdist(m))) = L.is_metric_space_mspace
    laws = L.is_metric_space_def_1(i)
    law: all(all(implies(x in mspace(m) and y in mspace(m), mdist(m, Pair(x, y)) == mdist(m, Pair(y, x))) for y in a) for x in a) = auto
    both: x in mspace(m) and y in mspace(m) = auto
    return by(law, both)


@theorem(theory="metric")
def mdist_triangle(m: "'a metric", x: a, y: a, z: a):
    given(hx=x in mspace(m), hy=y in mspace(m), hz=z in mspace(m))
    show(mdist(m, Pair(x, z)) <= mdist(m, Pair(x, y)) + mdist(m, Pair(y, z)))
    i: is_metric_space(Pair(mspace(m), mdist(m))) = L.is_metric_space_mspace
    laws = L.is_metric_space_def_1(i)
    law: all(all(all(implies(x in mspace(m) and y in mspace(m) and z in mspace(m), mdist(m, Pair(x, z)) <= mdist(m, Pair(x, y)) + mdist(m, Pair(y, z))) for z in a) for y in a) for x in a) = auto
    both: x in mspace(m) and y in mspace(m) and z in mspace(m) = auto
    return by(law, both)


@theorem(theory="metric")
def in_mball(m: "'a metric", x: a, y: a, r: real):
    show((y in mball(m, Pair(x, r))) == (x in mspace(m) and y in mspace(m) and mdist(m, Pair(x, y)) < r))
    return by((L.mball_def_1, L.member_collect))


@theorem(theory="metric")
def mball_mono(m: "'a metric", x: a, p: real, q: real):
    given(h=p <= q)
    show(mball(m, Pair(x, p)) <= mball(m, Pair(x, q)))
    for y in a:
        if y in mball(m, Pair(x, p)):
            i: x in mspace(m) and y in mspace(m) and mdist(m, Pair(x, y)) < p = L.in_mball
            d: mdist(m, Pair(x, y)) < p = auto
            d2: mdist(m, Pair(x, y)) < q = by(linarith, d, h)
            j: x in mspace(m) and y in mspace(m) and mdist(m, Pair(x, y)) < q = auto
            r: y in mball(m, Pair(x, q)) = L.in_mball
    return L.subset_def


@theorem(theory="metric")
def istopology_mtopology(m: "'a metric"):
    show(istopology({u for u in subsets if u <= mspace(m) and all(implies(x in u, any(0 < r and mball(m, Pair(x, r)) <= u for r in real)) for x in points)}))
    F = {u for u in subsets if u <= mspace(m) and all(implies(x in u, any(0 < r and mball(m, Pair(x, r)) <= u for r in real)) for x in points)}
    for v in subsets:
        mem: (v in F) == (v <= mspace(m) and all(implies(x in v, any(0 < r and mball(m, Pair(x, r)) <= v for r in real)) for x in points)) = L.member_collect
    e0: Set[a]() <= mspace(m) and all(implies(x in Set[a](), any(0 < r and mball(m, Pair(x, r)) <= Set[a]() for r in real)) for x in points) = by(blast)
    e: Set[a]() in F = by(mem, e0)
    for s in subsets:
        for t in subsets:
            if s in F and t in F:
                ms: s in F = auto
                mt: t in F = auto
                os: s <= mspace(m) and all(implies(x in s, any(0 < r and mball(m, Pair(x, r)) <= s for r in real)) for x in points) = by(mem, ms)
                ot: t <= mspace(m) and all(implies(x in t, any(0 < r and mball(m, Pair(x, r)) <= t for r in real)) for x in points) = by(mem, mt)
                s1: s <= mspace(m) = auto
                s2: all(implies(x in s, any(0 < r and mball(m, Pair(x, r)) <= s for r in real)) for x in points) = auto
                t2: all(implies(x in t, any(0 < r and mball(m, Pair(x, r)) <= t for r in real)) for x in points) = auto
                sub: s & t <= mspace(m) = by(blast, s1)
                for x in points:
                    if x in s & t:
                        xst: x in s & t = auto
                        xs: x in s = by(blast, xst)
                        xt: x in t = by(blast, xst)
                        rs: any(0 < r and mball(m, Pair(x, r)) <= s for r in real) = s2(x)
                        rt: any(0 < r and mball(m, Pair(x, r)) <= t for r in real) = t2(x)
                        p, hp = choose(rs)
                        q, hq = choose(rt)
                        p0: 0 < p = auto
                        q0: 0 < q = auto
                        bp: mball(m, Pair(x, p)) <= s = auto
                        bq: mball(m, Pair(x, q)) <= t = auto
                        pos: 0 < min(p, q) = by(linarith, p0, q0)
                        lp: min(p, q) <= p = linarith
                        lq: min(p, q) <= q = linarith
                        c1: mball(m, Pair(x, min(p, q))) <= mball(m, Pair(x, p)) = L.mball_mono
                        c2: mball(m, Pair(x, min(p, q))) <= mball(m, Pair(x, q)) = L.mball_mono
                        c: mball(m, Pair(x, min(p, q))) <= s & t = by(blast, c1, c2, bp, bq)
                        both: 0 < min(p, q) and mball(m, Pair(x, min(p, q))) <= s & t = auto
                        g: any(0 < r and mball(m, Pair(x, r)) <= s & t for r in real) = by(witness=min(p, q))
                o: s & t <= mspace(m) and all(implies(x in s & t, any(0 < r and mball(m, Pair(x, r)) <= s & t for r in real)) for x in points) = L.conjI
                r1: s & t in F = by(mem, o)
    for k in families:
        if k <= F:
            hk: k <= F = auto
            hk2: all(implies(u in k, u in F) for u in subsets) = by(L.subset_def, hk)
            for x in points:
                if x in Union(k):
                    ex: any(x in A and A in k for A in subsets) = L.member_Union
                    A, hA = choose(ex)
                    xA: x in A = auto
                    Ak: A in k = auto
                    AF: A in F = hk2(A)
                    oA: A <= mspace(m) and all(implies(x in A, any(0 < r and mball(m, Pair(x, r)) <= A for r in real)) for x in points) = by(mem, AF)
                    A1: A <= mspace(m) = auto
                    A2: all(implies(x in A, any(0 < r and mball(m, Pair(x, r)) <= A for r in real)) for x in points) = auto
                    ms: x in mspace(m) = by(blast, A1, xA)
                    rA: any(0 < r and mball(m, Pair(x, r)) <= A for r in real) = A2(x)
                    r, hr = choose(rA)
                    r0: 0 < r = auto
                    rb: mball(m, Pair(x, r)) <= A = auto
                    for y in points:
                        if y in mball(m, Pair(x, r)):
                            yb: y in mball(m, Pair(x, r)) = auto
                            yA: y in A = by(blast, rb, yb)
                            pr: y in A and A in k = auto
                            w: any(y in A and A in k for A in subsets) = by(witness=A)
                            yU: y in Union(k) = L.member_Union
                    bU: mball(m, Pair(x, r)) <= Union(k) = L.subset_def
                    both: 0 < r and mball(m, Pair(x, r)) <= Union(k) = auto
                    g: any(0 < r and mball(m, Pair(x, r)) <= Union(k) for r in real) = by(witness=r)
                    res: x in mspace(m) and any(0 < r and mball(m, Pair(x, r)) <= Union(k) for r in real) = L.conjI
            for x in points:
                if x in Union(k):
                    h1: x in mspace(m) and any(0 < r and mball(m, Pair(x, r)) <= Union(k) for r in real) = auto
                    u1: x in mspace(m) = auto
            U1: Union(k) <= mspace(m) = L.subset_def
            for x in points:
                if x in Union(k):
                    h2: x in mspace(m) and any(0 < r and mball(m, Pair(x, r)) <= Union(k) for r in real) = auto
                    u2: any(0 < r and mball(m, Pair(x, r)) <= Union(k) for r in real) = auto
            U: Union(k) <= mspace(m) and all(implies(x in Union(k), any(0 < r and mball(m, Pair(x, r)) <= Union(k) for r in real)) for x in points) = L.conjI
            r2: Union(k) in F = by(mem, U)
    laws2: all(all(implies(s in F and t in F, s & t in F) for t in subsets) for s in subsets) and all(implies(k <= F, Union(k) in F) for k in families) = L.conjI
    laws: Set[a]() in F and (all(all(implies(s in F and t in F, s & t in F) for t in subsets) for s in subsets) and all(implies(k <= F, Union(k) in F) for k in families)) = L.conjI
    return L.istopology_def


@theorem(theory="metric")
def open_in_mtopology(m: "'a metric", u: Set[a]):
    show(open_in(mtopology(m), u) == (u <= mspace(m) and all(implies(x in u, any(0 < r and mball(m, Pair(x, r)) <= u for r in real)) for x in a)))
    F = Pred[Set[a]](lambda u: u <= mspace(m) and all(implies(x in u, any(0 < r and mball(m, Pair(x, r)) <= u for r in real)) for x in a))
    laws: istopology(collect(F)) = L.istopology_mtopology
    d: open_in(mk_topology(F)) == F = L.topology_rep_abs
    e: open_in(mtopology(m)) == F = by((L.mtopology_def, d))
    return by(auto, e)


@theorem(theory="metric")
def open_in_mball(m: "'a metric", x: a, r: real):
    show(open_in(mtopology(m), mball(m, Pair(x, r))))
    for y in a:
        if y in mball(m, Pair(x, r)):
            i: x in mspace(m) and y in mspace(m) and mdist(m, Pair(x, y)) < r = L.in_mball
            ys: y in mspace(m) = auto
    sub: mball(m, Pair(x, r)) <= mspace(m) = L.subset_def
    for y in a:
        if y in mball(m, Pair(x, r)):
            i: x in mspace(m) and y in mspace(m) and mdist(m, Pair(x, y)) < r = L.in_mball
            xs: x in mspace(m) = auto
            ys: y in mspace(m) = auto
            d: mdist(m, Pair(x, y)) < r = auto
            for z in a:
                if z in mball(m, Pair(y, r - mdist(m, Pair(x, y)))):
                    j: y in mspace(m) and z in mspace(m) and mdist(m, Pair(y, z)) < r - mdist(m, Pair(x, y)) = L.in_mball
                    zs: z in mspace(m) = auto
                    dz: mdist(m, Pair(y, z)) < r - mdist(m, Pair(x, y)) = auto
                    tr: mdist(m, Pair(x, z)) <= mdist(m, Pair(x, y)) + mdist(m, Pair(y, z)) = L.mdist_triangle
                    lt: mdist(m, Pair(x, z)) < r = by(linarith, dz, tr)
                    k: x in mspace(m) and z in mspace(m) and mdist(m, Pair(x, z)) < r = auto
                    g: z in mball(m, Pair(x, r)) = L.in_mball
            s2: mball(m, Pair(y, r - mdist(m, Pair(x, y)))) <= mball(m, Pair(x, r)) = L.subset_def
            pos: 0 < r - mdist(m, Pair(x, y)) = by(linarith, d)
            both: 0 < r - mdist(m, Pair(x, y)) and mball(m, Pair(y, r - mdist(m, Pair(x, y)))) <= mball(m, Pair(x, r)) = auto
            w: any(0 < q and mball(m, Pair(y, q)) <= mball(m, Pair(x, r)) for q in real) = by(witness=r - mdist(m, Pair(x, y)))
    o: mball(m, Pair(x, r)) <= mspace(m) and all(implies(y in mball(m, Pair(x, r)), any(0 < q and mball(m, Pair(y, q)) <= mball(m, Pair(x, r)) for q in real)) for y in a) = L.conjI
    return by(L.open_in_mtopology, o)


@theorem(theory="metric")
def topspace_mtopology(m: "'a metric"):
    show(topspace(mtopology(m)) == mspace(m))
    for x in points:
        if x in mspace(m):
            xs: x in mspace(m) = auto
            for y in points:
                if y in mball(m, Pair(x, real(1))):
                    i: x in mspace(m) and y in mspace(m) and mdist(m, Pair(x, y)) < real(1) = L.in_mball
                    ys: y in mspace(m) = auto
            s: mball(m, Pair(x, real(1))) <= mspace(m) = L.subset_def
            one: 0 < real(1) = linarith
            both: 0 < real(1) and mball(m, Pair(x, real(1))) <= mspace(m) = auto
            w: any(0 < r and mball(m, Pair(x, r)) <= mspace(m) for r in real) = by(witness=real(1))
    refl: mspace(m) <= mspace(m) = by(blast)
    o: mspace(m) <= mspace(m) and all(implies(x in mspace(m), any(0 < r and mball(m, Pair(x, r)) <= mspace(m) for r in real)) for x in points) = L.conjI
    op: open_in(mtopology(m), mspace(m)) = by(L.open_in_mtopology, o)
    s1: mspace(m) <= topspace(mtopology(m)) = L.open_in_subset
    ot: open_in(mtopology(m), topspace(mtopology(m))) = L.open_in_topspace
    ot2: topspace(mtopology(m)) <= mspace(m) and all(implies(x in topspace(mtopology(m)), any(0 < r and mball(m, Pair(x, r)) <= topspace(mtopology(m)) for r in real)) for x in points) = by(L.open_in_mtopology, ot)
    s2: topspace(mtopology(m)) <= mspace(m) = auto
    return by(blast, s1, s2)


@theorem(theory="metric")
def limitin_metric(m: "'b metric", f: Fn[a, b], l: b, net: "'a net"):
    show(limitin(mtopology(m), f, l, net) == (l in mspace(m) and all(implies(0 < e, eventually(lambda x: f(x) in mspace(m) and mdist(m, Pair(f(x), l)) < e, net)) for e in real)))
    tp: topspace(mtopology(m)) == mspace(m) = L.topspace_mtopology
    if limitin(mtopology(m), f, l, net):
        h: limitin(mtopology(m), f, l, net) = auto
        d: l in topspace(mtopology(m)) and all(implies(open_in(mtopology(m), u) and l in u, eventually(lambda x: f(x) in u, net)) for u in target_sets) = by(L.limitin_def, h)
        l1: l in topspace(mtopology(m)) = auto
        ls: l in mspace(m) = by(tp, l1)
        da: all(implies(open_in(mtopology(m), u) and l in u, eventually(lambda x: f(x) in u, net)) for u in target_sets) = auto
        for e in real:
            if 0 < e:
                e0: 0 < e = auto
                o: open_in(mtopology(m), mball(m, Pair(l, e))) = L.open_in_mball
                rf: l == l = auto
                z: (mdist(m, Pair(l, l)) == 0) == (l == l) = L.mdist_eq_0
                z0: mdist(m, Pair(l, l)) == 0 = auto
                lt: mdist(m, Pair(l, l)) < e = by(linarith, z0, e0)
                t: l in mspace(m) and l in mspace(m) and mdist(m, Pair(l, l)) < e = auto
                lb: l in mball(m, Pair(l, e)) = L.in_mball
                both: open_in(mtopology(m), mball(m, Pair(l, e))) and l in mball(m, Pair(l, e)) = auto
                ev: eventually(lambda x: f(x) in mball(m, Pair(l, e)), net) = da(mball(m, Pair(l, e)))
                for x in a:
                    if f(x) in mball(m, Pair(l, e)):
                        i: l in mspace(m) and f(x) in mspace(m) and mdist(m, Pair(l, f(x))) < e = L.in_mball
                        fs: f(x) in mspace(m) = auto
                        dl: mdist(m, Pair(l, f(x))) < e = auto
                        sy: mdist(m, Pair(f(x), l)) == mdist(m, Pair(l, f(x))) = L.mdist_sym
                        dr: mdist(m, Pair(f(x), l)) < e = by(linarith, sy, dl)
                        r: f(x) in mspace(m) and mdist(m, Pair(f(x), l)) < e = auto
                q: eventually(lambda x: f(x) in mspace(m) and mdist(m, Pair(f(x), l)) < e, net) = L.eventually_mono
        g: l in mspace(m) and all(implies(0 < e, eventually(lambda x: f(x) in mspace(m) and mdist(m, Pair(f(x), l)) < e, net)) for e in real) = L.conjI
    if l in mspace(m) and all(implies(0 < e, eventually(lambda x: f(x) in mspace(m) and mdist(m, Pair(f(x), l)) < e, net)) for e in real):
        ls: l in mspace(m) = auto
        l1: l in topspace(mtopology(m)) = by(tp, ls)
        da: all(implies(0 < e, eventually(lambda x: f(x) in mspace(m) and mdist(m, Pair(f(x), l)) < e, net)) for e in real) = auto
        for u in target_sets:
            if open_in(mtopology(m), u) and l in u:
                ou: open_in(mtopology(m), u) = auto
                lu: l in u = auto
                o2: u <= mspace(m) and all(implies(x in u, any(0 < r and mball(m, Pair(x, r)) <= u for r in real)) for x in b) = by(L.open_in_mtopology, ou)
                o3: all(implies(x in u, any(0 < r and mball(m, Pair(x, r)) <= u for r in real)) for x in b) = auto
                ex: any(0 < r and mball(m, Pair(l, r)) <= u for r in real) = o3(l)
                r, hr = choose(ex)
                r0: 0 < r = auto
                bu: mball(m, Pair(l, r)) <= u = auto
                ev: eventually(lambda x: f(x) in mspace(m) and mdist(m, Pair(f(x), l)) < r, net) = da(r)
                for x in a:
                    if f(x) in mspace(m) and mdist(m, Pair(f(x), l)) < r:
                        fs: f(x) in mspace(m) = auto
                        dl: mdist(m, Pair(f(x), l)) < r = auto
                        sy: mdist(m, Pair(l, f(x))) == mdist(m, Pair(f(x), l)) = L.mdist_sym
                        dr: mdist(m, Pair(l, f(x))) < r = by(linarith, sy, dl)
                        i: l in mspace(m) and f(x) in mspace(m) and mdist(m, Pair(l, f(x))) < r = auto
                        ib: f(x) in mball(m, Pair(l, r)) = L.in_mball
                        fu: f(x) in u = by(blast, bu, ib)
                q: eventually(lambda x: f(x) in u, net) = L.eventually_mono
        d: l in topspace(mtopology(m)) and all(implies(open_in(mtopology(m), u) and l in u, eventually(lambda x: f(x) in u, net)) for u in target_sets) = L.conjI
        g2: limitin(mtopology(m), f, l, net) = L.limitin_def
    return auto


@theorem(theory="metric")
def limitin_metric_unique(m: "'b metric", f: Fn[a, b], k: b, l: b, net: "'a net"):
    given(nt=~trivial_limit(net), hk=limitin(mtopology(m), f, k, net), hl=limitin(mtopology(m), f, l, net))
    show(k == l)
    dk: k in mspace(m) and all(implies(0 < e, eventually(lambda x: f(x) in mspace(m) and mdist(m, Pair(f(x), k)) < e, net)) for e in real) = by(L.limitin_metric, hk)
    dl: l in mspace(m) and all(implies(0 < e, eventually(lambda x: f(x) in mspace(m) and mdist(m, Pair(f(x), l)) < e, net)) for e in real) = by(L.limitin_metric, hl)
    ks: k in mspace(m) = auto
    ls: l in mspace(m) = auto
    ka: all(implies(0 < e, eventually(lambda x: f(x) in mspace(m) and mdist(m, Pair(f(x), k)) < e, net)) for e in real) = auto
    la: all(implies(0 < e, eventually(lambda x: f(x) in mspace(m) and mdist(m, Pair(f(x), l)) < e, net)) for e in real) = auto
    if k == l:
        r: k == l = auto
    else:
        z: (mdist(m, Pair(k, l)) == 0) == (k == l) = L.mdist_eq_0
        nz: ~(mdist(m, Pair(k, l)) == 0) = auto
        ge: 0 <= mdist(m, Pair(k, l)) = L.mdist_pos_le
        pos: 0 < mdist(m, Pair(k, l)) / 2 = by(blast, nz, ge)
        ek: eventually(lambda x: f(x) in mspace(m) and mdist(m, Pair(f(x), k)) < mdist(m, Pair(k, l)) / 2, net) = ka(mdist(m, Pair(k, l)) / 2)
        el: eventually(lambda x: f(x) in mspace(m) and mdist(m, Pair(f(x), l)) < mdist(m, Pair(k, l)) / 2, net) = la(mdist(m, Pair(k, l)) / 2)
        pr: eventually(lambda x: f(x) in mspace(m) and mdist(m, Pair(f(x), k)) < mdist(m, Pair(k, l)) / 2, net) & eventually(lambda x: f(x) in mspace(m) and mdist(m, Pair(f(x), l)) < mdist(m, Pair(k, l)) / 2, net) = L.conjI
        both: eventually(lambda x: (f(x) in mspace(m) and mdist(m, Pair(f(x), k)) < mdist(m, Pair(k, l)) / 2) & (f(x) in mspace(m) and mdist(m, Pair(f(x), l)) < mdist(m, Pair(k, l)) / 2), net) = L.eventually_and
        ex: trivial_limit(net) or any((f(x) in mspace(m) and mdist(m, Pair(f(x), k)) < mdist(m, Pair(k, l)) / 2) & (f(x) in mspace(m) and mdist(m, Pair(f(x), l)) < mdist(m, Pair(k, l)) / 2) for x in a) = L.eventually_happens
        ex2: any((f(x) in mspace(m) and mdist(m, Pair(f(x), k)) < mdist(m, Pair(k, l)) / 2) & (f(x) in mspace(m) and mdist(m, Pair(f(x), l)) < mdist(m, Pair(k, l)) / 2) for x in a) = auto
        x, hx = choose(ex2)
        fs: f(x) in mspace(m) = auto
        d1: mdist(m, Pair(f(x), k)) < mdist(m, Pair(k, l)) / 2 = auto
        d2: mdist(m, Pair(f(x), l)) < mdist(m, Pair(k, l)) / 2 = auto
        sy: mdist(m, Pair(k, f(x))) == mdist(m, Pair(f(x), k)) = L.mdist_sym
        tr: mdist(m, Pair(k, l)) <= mdist(m, Pair(k, f(x))) + mdist(m, Pair(f(x), l)) = L.mdist_triangle
        no: False = by(linarith, d1, d2, sy, tr)
        r: k == l = auto
    return auto


# The real line: its topology, its metric, and limits of real functions.


@theorem(theory="metric")
def real_open_Union(k: Set[Set[real]]):
    given(h=all(implies(s in k, real_open(s)) for s in real_sets))
    show(real_open(Union(k)))
    for x in real:
        if x in Union(k):
            ex: any(x in A and A in k for A in real_sets) = L.member_Union
            A, hA = choose(ex)
            xA: x in A = auto
            Ak: A in k = auto
            oA: real_open(A) = h(A)
            dA: all(implies(x in A, any(0 < e and all(implies(abs(y - x) < e, y in A) for y in real) for e in real)) for x in real) = by(L.real_open_def, oA)
            eA: any(0 < e and all(implies(abs(y - x) < e, y in A) for y in real) for e in real) = dA(x)
            e, he = choose(eA)
            e0: 0 < e = auto
            near: all(implies(abs(y - x) < e, y in A) for y in real) = auto
            for y in real:
                if abs(y - x) < e:
                    yA: y in A = near(y)
                    pr: y in A and A in k = auto
                    w: any(y in A and A in k for A in real_sets) = by(witness=A)
                    yU: y in Union(k) = L.member_Union
            both: 0 < e and all(implies(abs(y - x) < e, y in Union(k)) for y in real) = L.conjI
            r: any(0 < e and all(implies(abs(y - x) < e, y in Union(k)) for y in real) for e in real) = by(witness=e)
    return L.real_open_def


@theorem(theory="metric")
def open_in_euclideanreal(s: Set[real]):
    show(open_in(euclideanreal, s) == real_open(s))
    for u in real_sets:
        mem: (u in collect(real_open)) == real_open(u) = L.member_collect
    o0: real_open(Set[real]()) = L.real_open_empty
    e: Set[real]() in collect(real_open) = by(mem, o0)
    for u in real_sets:
        for v in real_sets:
            if u in collect(real_open) and v in collect(real_open):
                mu: u in collect(real_open) = auto
                mv: v in collect(real_open) = auto
                ou: real_open(u) = by(mem, mu)
                ov: real_open(v) = by(mem, mv)
                o: real_open(u & v) = L.real_open_inter
                r1: u & v in collect(real_open) = by(mem, o)
    for k in real_families:
        if k <= collect(real_open):
            hk: k <= collect(real_open) = auto
            hk2: all(implies(u in k, u in collect(real_open)) for u in real_sets) = by(L.subset_def, hk)
            for u in real_sets:
                if u in k:
                    uF: u in collect(real_open) = hk2(u)
                    uo: real_open(u) = by(mem, uF)
            oU: real_open(Union(k)) = L.real_open_Union
            r2: Union(k) in collect(real_open) = by(mem, oU)
    laws2: all(all(implies(s in collect(real_open) and t in collect(real_open), s & t in collect(real_open)) for t in real_sets) for s in real_sets) and all(implies(k <= collect(real_open), Union(k) in collect(real_open)) for k in real_families) = L.conjI
    laws: Set[real]() in collect(real_open) and (all(all(implies(s in collect(real_open) and t in collect(real_open), s & t in collect(real_open)) for t in real_sets) for s in real_sets) and all(implies(k <= collect(real_open), Union(k) in collect(real_open)) for k in real_families)) = L.conjI
    ist: istopology(collect(real_open)) = L.istopology_def
    d: open_in(mk_topology(real_open)) == real_open = L.topology_rep_abs
    f: open_in(euclideanreal) == real_open = by((L.euclideanreal_def, d))
    return by(f)


@theorem(theory="metric")
def topspace_euclideanreal():
    show(topspace(euclideanreal) == Set[real].univ)
    o: real_open(Set[real].univ) = L.real_open_univ
    i: open_in(euclideanreal, Set[real].univ) = by(L.open_in_euclideanreal, o)
    s: Set[real].univ <= topspace(euclideanreal) = L.open_in_subset
    return by(blast, s)


@theorem(theory="metric")
def is_metric_space_real():
    show(is_metric_space(Pair(Set[real].univ, Fn["(real, real) prod", real](lambda p: abs(pair_snd(p) - pair_fst(p))))))
    for x in real:
        for y in real:
            v: abs(pair_snd(Pair(x, y)) - pair_fst(Pair(x, y))) == abs(y - x) = by((L.pair_snd_def_1, L.pair_fst_def_1))
    for x in real:
        for y in real:
            if x in Set[real].univ and y in Set[real].univ:
                vv: abs(pair_snd(Pair(x, y)) - pair_fst(Pair(x, y))) == abs(y - x) = v(x, y)
                p: 0 <= abs(pair_snd(Pair(x, y)) - pair_fst(Pair(x, y))) = by(linarith, vv)
    for x in real:
        for y in real:
            if x in Set[real].univ and y in Set[real].univ:
                vv: abs(pair_snd(Pair(x, y)) - pair_fst(Pair(x, y))) == abs(y - x) = v(x, y)
                z: (abs(y - x) == 0) == (x == y) = by(blast)
                p: (abs(pair_snd(Pair(x, y)) - pair_fst(Pair(x, y))) == 0) == (x == y) = by(vv, z)
    for x in real:
        for y in real:
            if x in Set[real].univ and y in Set[real].univ:
                vv: abs(pair_snd(Pair(x, y)) - pair_fst(Pair(x, y))) == abs(y - x) = v(x, y)
                vw: abs(pair_snd(Pair(y, x)) - pair_fst(Pair(y, x))) == abs(x - y) = v(y, x)
                s: abs(y - x) == abs(x - y) = linarith
                p: abs(pair_snd(Pair(x, y)) - pair_fst(Pair(x, y))) == abs(pair_snd(Pair(y, x)) - pair_fst(Pair(y, x))) = by((vv, s, vw))
    for x in real:
        for y in real:
            for z in real:
                if x in Set[real].univ and y in Set[real].univ and z in Set[real].univ:
                    v1: abs(pair_snd(Pair(x, z)) - pair_fst(Pair(x, z))) == abs(z - x) = v(x, z)
                    v2: abs(pair_snd(Pair(x, y)) - pair_fst(Pair(x, y))) == abs(y - x) = v(x, y)
                    v3: abs(pair_snd(Pair(y, z)) - pair_fst(Pair(y, z))) == abs(z - y) = v(y, z)
                    t: abs(z - x) <= abs(y - x) + abs(z - y) = linarith
                    p: abs(pair_snd(Pair(x, z)) - pair_fst(Pair(x, z))) <= abs(pair_snd(Pair(x, y)) - pair_fst(Pair(x, y))) + abs(pair_snd(Pair(y, z)) - pair_fst(Pair(y, z))) = by(linarith, v1, v2, v3, t)
    return by(auto, L.is_metric_space_def_1)


@theorem(theory="metric")
def mspace_real_euclidean_metric():
    show(mspace(real_euclidean_metric) == Set[real].univ)
    m: is_metric_space(Pair(Set[real].univ, Fn["(real, real) prod", real](lambda p: abs(pair_snd(p) - pair_fst(p))))) = L.is_metric_space_real
    return by((L.real_euclidean_metric_def, L.mspace_mk_metric))


@theorem(theory="metric")
def mdist_real_euclidean_metric(x: real, y: real):
    show(mdist(real_euclidean_metric, Pair(x, y)) == abs(y - x))
    m: is_metric_space(Pair(Set[real].univ, Fn["(real, real) prod", real](lambda p: abs(pair_snd(p) - pair_fst(p))))) = L.is_metric_space_real
    e: mdist(real_euclidean_metric) == Fn["(real, real) prod", real](lambda p: abs(pair_snd(p) - pair_fst(p))) = by((L.real_euclidean_metric_def, L.mdist_mk_metric))
    c: mdist(real_euclidean_metric, Pair(x, y)) == Fn["(real, real) prod", real](lambda p: abs(pair_snd(p) - pair_fst(p)))(Pair(x, y)) = e
    v: abs(pair_snd(Pair(x, y)) - pair_fst(Pair(x, y))) == abs(y - x) = by((L.pair_snd_def_1, L.pair_fst_def_1))
    return by(c, v)


@theorem(theory="metric")
def mtopology_real_euclidean_metric():
    show(mtopology(real_euclidean_metric) == euclideanreal)
    ms: mspace(real_euclidean_metric) == Set[real].univ = L.mspace_real_euclidean_metric
    for x in real:
        for r in real:
            for y in real:
                u1: x in Set[real].univ = L.member_univ
                u2: y in Set[real].univ = L.member_univ
                x1: x in mspace(real_euclidean_metric) = by(ms, u1)
                y1: y in mspace(real_euclidean_metric) = by(ms, u2)
                dd: mdist(real_euclidean_metric, Pair(x, y)) == abs(y - x) = L.mdist_real_euclidean_metric
                ib: (y in mball(real_euclidean_metric, Pair(x, r))) == (x in mspace(real_euclidean_metric) and y in mspace(real_euclidean_metric) and mdist(real_euclidean_metric, Pair(x, y)) < r) = L.in_mball
                ball: (y in mball(real_euclidean_metric, Pair(x, r))) == (abs(y - x) < r) = by(blast, ib, x1, y1, dd)
    for s in real_sets:
        o: open_in(mtopology(real_euclidean_metric), s) == (s <= mspace(real_euclidean_metric) and all(implies(x in s, any(0 < r and mball(real_euclidean_metric, Pair(x, r)) <= s for r in real)) for x in real)) = L.open_in_mtopology
        o2: open_in(euclideanreal, s) == real_open(s) = L.open_in_euclideanreal
        o3: real_open(s) == all(implies(x in s, any(0 < e and all(implies(abs(y - x) < e, y in s) for y in real) for e in real)) for x in real) = L.real_open_def
        for x in real:
            for r in real:
                sb: (mball(real_euclidean_metric, Pair(x, r)) <= s) == all(implies(abs(y - x) < r, y in s) for y in real) = by(blast, ball)
        sm: s <= mspace(real_euclidean_metric) = by(blast, ms)
        q: open_in(mtopology(real_euclidean_metric), s) == open_in(euclideanreal, s) = by(blast, o, o2, o3, sb, sm)
    return L.topology_eq


@theorem(theory="metric")
def limitin_euclideanreal(f: Fn[a, real], l: real, net: "'a net"):
    show(limitin(euclideanreal, f, l, net) == all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, net)) for e in real))
    t: mtopology(real_euclidean_metric) == euclideanreal = L.mtopology_real_euclidean_metric
    ms: mspace(real_euclidean_metric) == Set[real].univ = L.mspace_real_euclidean_metric
    m: limitin(mtopology(real_euclidean_metric), f, l, net) == (l in mspace(real_euclidean_metric) and all(implies(0 < e, eventually(lambda x: f(x) in mspace(real_euclidean_metric) and mdist(real_euclidean_metric, Pair(f(x), l)) < e, net)) for e in real)) = L.limitin_metric
    for y in real:
        u: y in Set[real].univ = L.member_univ
        ym: y in mspace(real_euclidean_metric) = by(ms, u)
    lm: l in mspace(real_euclidean_metric) = ym(l)
    for e in real:
        for x in a:
            fm: f(x) in mspace(real_euclidean_metric) = ym(f(x))
            dd: mdist(real_euclidean_metric, Pair(f(x), l)) == abs(l - f(x)) = L.mdist_real_euclidean_metric
            sy: abs(l - f(x)) == abs(f(x) - l) = linarith
            q: (f(x) in mspace(real_euclidean_metric) and mdist(real_euclidean_metric, Pair(f(x), l)) < e) == (abs(f(x) - l) < e) = by(blast, fm, dd, sy)
        fe: (lambda x: f(x) in mspace(real_euclidean_metric) and mdist(real_euclidean_metric, Pair(f(x), l)) < e) == Pred[a](lambda x: abs(f(x) - l) < e) = L.extension
        ev: eventually(lambda x: f(x) in mspace(real_euclidean_metric) and mdist(real_euclidean_metric, Pair(f(x), l)) < e, net) == eventually(lambda x: abs(f(x) - l) < e, net) = fe
    m2: (l in mspace(real_euclidean_metric) and all(implies(0 < e, eventually(lambda x: f(x) in mspace(real_euclidean_metric) and mdist(real_euclidean_metric, Pair(f(x), l)) < e, net)) for e in real)) == all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, net)) for e in real) = by(blast, ev, lm)
    m3: limitin(mtopology(real_euclidean_metric), f, l, net) == all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, net)) for e in real) = auto
    return by(t, m3)


@theorem(theory="metric")
def real_compact_interval(a: real, b: real):
    show(real_compact(real_closed_interval(a, b)))
    bd: real_bounded(real_closed_interval(a, b)) = L.real_bounded_real_closed_interval
    iv: real_closed_interval(a, b) == {p for p in real if a <= p and p <= b} = L.real_closed_interval_def
    for y in real:
        if y in diff(Set[real].univ, real_closed_interval(a, b)):
            md: y in Set[real].univ and ~(y in real_closed_interval(a, b)) = by(L.member_diff, y in diff(Set[real].univ, real_closed_interval(a, b)))
            no: ~(y in real_closed_interval(a, b)) = L.conjD2(md)
            mc: (y in {p for p in real if a <= p and p <= b}) == (a <= y and y <= b) = L.member_collect
            my: (y in real_closed_interval(a, b)) == (a <= y and y <= b) = by(iv, mc)
            out: ~(a <= y and y <= b) = by(taut, my, no)
            if y < a:
                p1: 0 < a - y = by(arith, y < a)
                for z in real:
                    if abs(z - y) < a - y:
                        lt: z < a = by(arith, abs(z - y) < a - y)
                        m1: (z in {p for p in real if a <= p and p <= b}) == (a <= z and z <= b) = L.member_collect
                        k1: ~(a <= z and z <= b) = by(arith, lt)
                        mz1: (z in real_closed_interval(a, b)) == (a <= z and z <= b) = by(iv, m1)
                        n1: ~(z in real_closed_interval(a, b)) = by(taut, mz1, k1)
                        u1: z in Set[real].univ = L.member_univ
                        r1: z in diff(Set[real].univ, real_closed_interval(a, b)) = by(L.member_diff, u1, n1)
                al1: all(implies(abs(z - y) < a - y, z in diff(Set[real].univ, real_closed_interval(a, b))) for z in real) = auto
                cj1: 0 < a - y and all(implies(abs(z - y) < a - y, z in diff(Set[real].univ, real_closed_interval(a, b))) for z in real) = L.conjI(p1, al1)
                w1: any(0 < e and all(implies(abs(z - y) < e, z in diff(Set[real].univ, real_closed_interval(a, b))) for z in real) for e in real) = by(witness=a - y)
            if ~(y < a):
                gt: b < y = by(arith, out, ~(y < a))
                p2: 0 < y - b = by(arith, gt)
                for z in real:
                    if abs(z - y) < y - b:
                        lt2: b < z = by(arith, abs(z - y) < y - b)
                        m2: (z in {p for p in real if a <= p and p <= b}) == (a <= z and z <= b) = L.member_collect
                        k2: ~(a <= z and z <= b) = by(arith, lt2)
                        mz2: (z in real_closed_interval(a, b)) == (a <= z and z <= b) = by(iv, m2)
                        n2: ~(z in real_closed_interval(a, b)) = by(taut, mz2, k2)
                        u2: z in Set[real].univ = L.member_univ
                        r2: z in diff(Set[real].univ, real_closed_interval(a, b)) = by(L.member_diff, u2, n2)
                al2: all(implies(abs(z - y) < y - b, z in diff(Set[real].univ, real_closed_interval(a, b))) for z in real) = auto
                cj2: 0 < y - b and all(implies(abs(z - y) < y - b, z in diff(Set[real].univ, real_closed_interval(a, b))) for z in real) = L.conjI(p2, al2)
                w2: any(0 < e and all(implies(abs(z - y) < e, z in diff(Set[real].univ, real_closed_interval(a, b))) for z in real) for e in real) = by(witness=y - b)
            res: any(0 < e and all(implies(abs(z - y) < e, z in diff(Set[real].univ, real_closed_interval(a, b))) for z in real) for e in real) = by(taut, w1, w2)
    al: all(implies(y in diff(Set[real].univ, real_closed_interval(a, b)), any(0 < e and all(implies(abs(z - y) < e, z in diff(Set[real].univ, real_closed_interval(a, b))) for z in real) for e in real)) for y in real) = auto
    op: real_open(diff(Set[real].univ, real_closed_interval(a, b))) = by(L.real_open_def, al)
    cl: real_closed(real_closed_interval(a, b)) = by(L.real_closed_def, op)
    both: real_bounded(real_closed_interval(a, b)) and real_closed(real_closed_interval(a, b)) = L.conjI(bd, cl)
    return by(L.real_compact_def, both)
