# ruff: noqa: F821, F841, F842  (F841, F842: a step that only states a fact is a local name in pyproof)
"""Proofs of ``product_probability``: the pi-lambda theorem, measurable slices, the product of two
probabilities, and expectations of products of independent variables."""

from __future__ import annotations

from typing import TypeVar

from holpy.kernel.type import BoolType, NatType, RealType, TConst, TFun, TVar
from holpy.pyproof import (Domain, Fn, L, arith, auto, by, choose, given, linarith, nat, real,
                           register_domain, ring, show, theorem)
from holpy.pyproof.library import (expect_pos, event_of, has_expect, indep, joint_event, joint_prob, lambda_class,
                                   lambda_least, pprod, prob_space, psum, random_var, seq_lim, sigma_algebra)

a = TypeVar("a")
b = TypeVar("b")

_REL = TFun(TVar("a"), TVar("b"), BoolType)


NEW = [
    ("expect_prod", {"name": "joint_min", "ty": "thm",
      "vars": {"M": "'a set set", "N": "'b set set", "F": "'a ⇒ 'b ⇒ real", "c": "real"},
      "prop": "(∀r. joint_event M N (λx. λy. F x y ≤ r)) ⟶ (∀r. joint_event M N (λx. λy. min (F x y) c ≤ r))"}),
    ("joint_min", {"name": "joint_const", "ty": "thm",
      "vars": {"M": "'a set set", "N": "'b set set", "p": "bool"},
      "prop": "sigma_algebra M ⟶ sigma_algebra N ⟶ joint_event M N (λx. λy. p)"}),
    ("joint_const", {"name": "joint_lt", "ty": "thm",
      "vars": {"M": "'a set set", "N": "'b set set", "f": "'a ⇒ 'b ⇒ real", "c": "real"},
      "prop": "(∀r. joint_event M N (λx. λy. f x y ≤ r)) ⟶ joint_event M N (λx. λy. f x y < c)"}),
    ("joint_lt", {"name": "joint_parts", "ty": "thm",
      "vars": {"M": "'a set set", "N": "'b set set", "f": "'a ⇒ 'b ⇒ real"},
      "prop": "(∀r. joint_event M N (λx. λy. f x y ≤ r)) ⟶ (∀r. joint_event M N (λx. λy. max (f x y) 0 ≤ r) ∧ joint_event M N (λx. λy. max (-(f x y)) 0 ≤ r))"}),
    ("joint_parts", {"name": "min_facts", "ty": "thm",
      "vars": {"x": "real", "n": "nat"},
      "prop": "0 ≤ x ⟶ 0 ≤ min x (of_nat n) ∧ min x (of_nat n) ≤ x ∧ min x (of_nat n) ≤ of_nat n ∧ min x (of_nat n) ≤ min x (of_nat (Suc n))"}),
    ("min_facts", {"name": "truncated_limit", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "p": "real", "q": "nat ⇒ real"},
      "prop": "has_expect M P X p ⟶ (∀w. 0 ≤ X w) ⟶ (∀n. has_expect M P (λw. min (X w) (of_nat n)) (q n)) ⟶ seq_lim q p"}),
    ("truncated_limit", {"name": "parts_expect", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "'a ⇒ real", "p": "real"},
      "prop": "has_expect M P X p ⟶ (∃u. ∃v. has_expect M P (λw. max (X w) 0) u ∧ has_expect M P (λw. max (-(X w)) 0) v ∧ p = u - v)"}),
    ("parts_expect", {"name": "fubini_nonneg", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "N": "'b set set", "Q": "'b set ⇒ real", "F": "'a ⇒ 'b ⇒ real", "A": "'a ⇒ real", "B": "'b ⇒ real", "g": "'a ⇒ real", "c": "real"},
      "prop": "prob_space M P ⟶ prob_space N Q ⟶ (∀r. joint_event M N (λx. λy. F x y ≤ r)) ⟶ (∀x. ∀y. 0 ≤ F x y) ⟶ (∀x. has_expect N Q (F x) (A x)) ⟶ (∀y. has_expect M P (λx. F x y) (B y)) ⟶ has_expect M P g c ⟶ (∀x. A x ≤ g x) ⟶ (∃z. has_expect M P A z ∧ has_expect N Q B z)"}),
]


@register_domain("relations")
def _relations(_compiler, _node):
    """``R in relations``: ``R`` ranges over the relations between ``'a`` and ``'b``."""
    return Domain(_REL)


@register_domain("relation_sequences")
def _relation_sequences(_compiler, _node):
    """``S in relation_sequences``: ``S`` ranges over the sequences of such relations."""
    return Domain(TFun(NatType, _REL))


@register_domain("relation_classes")
def _relation_classes(_compiler, _node):
    """``K in relation_classes``: ``K`` ranges over the classes of such relations."""
    return Domain(TFun(_REL, BoolType))


@register_domain("coefficients")
def _coefficients(_compiler, _node):
    """``c in coefficients``: ``c`` ranges over the sequences of reals."""
    return Domain(TFun(NatType, RealType))


@register_domain("variables")
def _variables(_compiler, _node):
    """``X in variables``: ``X`` ranges over the real functions on ``'a``."""
    return Domain(TFun(TVar("a"), RealType))


@register_domain("left_sets")
def _left_sets(_compiler, _node):
    """``A in left_sets``: ``A`` ranges over the sets of ``'a``."""
    return Domain(TConst("set", TVar("a")))


@register_domain("right_sets")
def _right_sets(_compiler, _node):
    """``B in right_sets``: ``B`` ranges over the sets of ``'b``."""
    return Domain(TConst("set", TVar("b")))


_FLIP = TFun(TVar("b"), TVar("a"), BoolType)


@register_domain("flipped_relations")
def _flipped_relations(_compiler, _node):
    """``R in flipped_relations``: ``R`` ranges over the relations between ``'b`` and ``'a``."""
    return Domain(_FLIP)


@register_domain("flipped_sequences")
def _flipped_sequences(_compiler, _node):
    """``S in flipped_sequences``: ``S`` ranges over the sequences of such relations."""
    return Domain(TFun(NatType, _FLIP))


@register_domain("flipped_classes")
def _flipped_classes(_compiler, _node):
    """``K in flipped_classes``: ``K`` ranges over the classes of such relations."""
    return Domain(TFun(_FLIP, BoolType))


@register_domain("indices")
def _indices(_compiler, _node):
    """``n in indices``: ``n`` ranges over the sequences of natural numbers."""
    return Domain(TFun(NatType, NatType))


@register_domain("right_variables")
def _right_variables(_compiler, _node):
    """``Y in right_variables``: ``Y`` ranges over the real functions on ``'b``."""
    return Domain(TFun(TVar("b"), RealType))


@register_domain("event_sequences")
def _event_sequences(_compiler, _node):
    """``A in event_sequences``: ``A`` ranges over the sequences of sets of ``'a``."""
    return Domain(TFun(NatType, TConst("set", TVar("a"))))


@register_domain("set_classes")
def _set_classes(_compiler, _node):
    """``C in set_classes``: ``C`` ranges over the classes of sets of ``'a``."""
    return Domain(TConst("set", TConst("set", TVar("a"))))

_SELF = TFun(TVar("a"), TVar("a"), BoolType)


@register_domain("self_relations")
def _self_relations(_compiler, _node):
    """``R in self_relations``: ``R`` ranges over the relations on ``'a``."""
    return Domain(_SELF)


@register_domain("self_sequences")
def _self_sequences(_compiler, _node):
    """``S in self_sequences``: ``S`` ranges over the sequences of relations on ``'a``."""
    return Domain(TFun(NatType, _SELF))


@register_domain("self_classes")
def _self_classes(_compiler, _node):
    """``K in self_classes``: ``K`` ranges over the classes of relations on ``'a``."""
    return Domain(TFun(_SELF, BoolType))


@register_domain("variable_sequences")
def _variable_sequences(_compiler, _node):
    """``V in variable_sequences``: ``V`` ranges over the sequences of real functions on ``'a``."""
    return Domain(TFun(NatType, TVar("a"), RealType))


# The pi-lambda theorem, for relations between two types.


@register_domain("variable_sequences")
def _variable_sequences(_compiler, _node):
    """``G in variable_sequences``: ``G`` ranges over the sequences of real functions on ``'a``."""
    return Domain(TFun(NatType, TFun(TVar("a"), RealType)))


@register_domain("right_variable_sequences")
def _right_variable_sequences(_compiler, _node):
    """``H in right_variable_sequences``: ``H`` ranges over the sequences of real functions on ``'b``."""
    return Domain(TFun(NatType, TFun(TVar("b"), RealType)))


@theorem(theory="product_probability")
def class_same(K: Fn[Fn[a, b, bool], bool], S: Fn[a, b, bool], T: Fn[a, b, bool]):
    k, e = given(K(S), all(all(S(x, y) == T(x, y) for y in b) for x in a))
    show(K(T))
    for x in a:
        for y in b:
            ex: S(x, y) == T(x, y) = e
        r: S(x) == T(x) = L.extension(ex)
    q: S == T = L.extension(r)
    return by(q, k)


@theorem(theory="product_probability")
def lambda_least_class(G: Fn[Fn[a, b, bool], bool]):
    show(lambda_class(G, lambda R: lambda_least(G, R)))
    for S in relations:
        if G(S):
            g: G(S)
            for K in relation_classes:
                if lambda_class(G, K):
                    k: lambda_class(G, K)
                    k1 = L.conjD1(L.lambda_class_def(k))
                    r: K(S) = by(k1, g)
            one: lambda_least(G, S) = L.lambda_least_def
    for S in relations:
        if lambda_least(G, S):
            g: lambda_least(G, S)
            g0: all(implies(lambda_class(G, K), K(S)) for K in relation_classes) = L.lambda_least_def(g)
            for K in relation_classes:
                if lambda_class(G, K):
                    k: lambda_class(G, K)
                    k2 = L.conjD1(L.conjD2(L.conjD2(L.lambda_class_def(k))))
                    s: K(S) = by(g0, k)
                    r: K(lambda x, y: ~S(x, y)) = by(k2, s)
            two: lambda_least(G, lambda x, y: ~S(x, y)) = L.lambda_least_def
    for S in relation_sequences:
        if all(lambda_least(G, S(n)) for n in nat) and all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat):
            g: all(lambda_least(G, S(n)) for n in nat) and all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat)
            g1 = L.conjD1(g)
            g2 = L.conjD2(g)
            for K in relation_classes:
                if lambda_class(G, K):
                    k: lambda_class(G, K)
                    k3 = L.conjD2(L.conjD2(L.conjD2(L.lambda_class_def(k))))
                    for n in nat:
                        gn: lambda_least(G, S(n)) = g1
                        g0: all(implies(lambda_class(G, K), K(S(n))) for K in relation_classes) = L.lambda_least_def(gn)
                        s: K(S(n)) = by(g0, k)
                    t = L.conjI(s, g2)
                    r: K(lambda x, y: any(S(n, x, y) for n in nat)) = by(k3, t)
            three: lambda_least(G, lambda x, y: any(S(n, x, y) for n in nat)) = L.lambda_least_def
    for K in relation_classes:
        if lambda_class(G, K):
            k: lambda_class(G, K)
            r: K(lambda x, y: False) = L.conjD1(L.conjD2(L.lambda_class_def(k)))
    zero: lambda_least(G, lambda x, y: False) = L.lambda_least_def
    c = L.conjI(one, L.conjI(zero, L.conjI(two, three)))
    return by(L.lambda_class_def, c)


@theorem(theory="product_probability")
def lambda_least_in(G: Fn[Fn[a, b, bool], bool], K: Fn[Fn[a, b, bool], bool], R: Fn[a, b, bool]):
    r, k = given(lambda_least(G, R), lambda_class(G, K))
    show(K(R))
    r0: all(implies(lambda_class(G, K), K(R)) for K in relation_classes) = L.lambda_least_def(r)
    return by(r0, k)


@theorem(theory="product_probability")
def lambda_not(G: Fn[Fn[a, b, bool], bool], K: Fn[Fn[a, b, bool], bool], S: Fn[a, b, bool]):
    k, s = given(lambda_class(G, K), K(S))
    show(K(lambda x, y: ~S(x, y)))
    k2 = L.conjD1(L.conjD2(L.conjD2(L.lambda_class_def(k))))
    return by(k2, s)


@theorem(theory="product_probability")
def lambda_union(G: Fn[Fn[a, b, bool], bool], K: Fn[Fn[a, b, bool], bool], S: Fn[nat, a, b, bool]):
    k, s, d = given(lambda_class(G, K), all(K(S(n)) for n in nat),
                    all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat))
    show(K(lambda x, y: any(S(n, x, y) for n in nat)))
    k3 = L.conjD2(L.conjD2(L.conjD2(L.lambda_class_def(k))))
    t = L.conjI(s, d)
    return by(k3, t)


@theorem(theory="product_probability")
def lambda_or(G: Fn[Fn[a, b, bool], bool], K: Fn[Fn[a, b, bool], bool], S: Fn[a, b, bool], T: Fn[a, b, bool]):
    "The union of two disjoint members."
    k, s, t, d = given(lambda_class(G, K), K(S), K(T), all(all(~(S(x, y) and T(x, y)) for y in b) for x in a))
    show(K(lambda x, y: S(x, y) or T(x, y)))
    zero: K(lambda x, y: False) = L.conjD1(L.conjD2(L.lambda_class_def(k)))

    def U(n: nat, x: a, y: b):
        return (n == 0 and S(x, y)) or (n == 1 and T(x, y))

    for n in nat:
        if n == 0:
            e: n == 0
            for x in a:
                for y in b:
                    if n == 1:
                        no: n == 1
                        bad: False = linarith(no, e)
                    e1: ~(n == 1) = auto
                    i: S(x, y) == U(n, x, y) = by(auto, e, e1)
            r: K(lambda x, y: U(n, x, y)) = class_same(s, i)
        else:
            e: ~(n == 0)
            if n == 1:
                f: n == 1
                for x in a:
                    for y in b:
                        i: T(x, y) == U(n, x, y) = by(auto, e, f)
                r: K(lambda x, y: U(n, x, y)) = class_same(t, i)
            else:
                f: ~(n == 1)
                for x in a:
                    for y in b:
                        i: False == U(n, x, y) = by(auto, e, f)
                r: K(lambda x, y: U(n, x, y)) = class_same(zero, i)
            r: K(lambda x, y: U(n, x, y)) = auto
        m: K(lambda x, y: U(n, x, y)) = auto
    for m1 in nat:
        for n in nat:
            for x in a:
                for y in b:
                    if U(m1, x, y) and U(n, x, y):
                        u: U(m1, x, y) and U(n, x, y)
                        dn: ~(S(x, y) and T(x, y)) = d
                        if ~(m1 == n):
                            ne: ~(m1 == n)
                            if m1 == 0:
                                p: m1 == 0
                                if m1 == 1:
                                    no: m1 == 1
                                    bad: False = linarith(no, p)
                                p1: ~(m1 == 1) = auto
                                if n == 0:
                                    no: n == 0
                                    q: m1 == n = linarith(p, no)
                                    bad: False = auto
                                p2: ~(n == 0) = auto
                                bad: False = by(auto, u, dn, p, p1, p2)
                            else:
                                p: ~(m1 == 0)
                                if m1 == 1:
                                    p1: m1 == 1
                                    if n == 1:
                                        no: n == 1
                                        q: m1 == n = linarith(p1, no)
                                        bad: False = auto
                                    p2: ~(n == 1) = auto
                                    bad: False = by(auto, u, dn, p, p1, p2)
                                else:
                                    p1: ~(m1 == 1)
                                    bad: False = by(auto, u, p, p1)
                                bad: False = auto
                            bad: False = auto
                        eq: m1 == n = auto
    r: K(lambda x, y: any(U(n, x, y) for n in nat)) = lambda_union(k, m, eq, S=lambda n, x, y: U(n, x, y))
    for x in a:
        for y in b:
            z: nat(0) == nat(0) = L.eq_refl
            o: nat(1) == nat(1) = L.eq_refl
            if S(x, y):
                h: S(x, y)
                h1: U(0, x, y) = by(auto, z, h)
                h2: any(U(n, x, y) for n in nat) = by(h1, witness=0)
            if T(x, y):
                h: T(x, y)
                h1: U(1, x, y) = by(auto, o, h)
                h3: any(U(n, x, y) for n in nat) = by(h1, witness=1)
            if any(U(n, x, y) for n in nat):
                h: any(U(n, x, y) for n in nat)
                n, hn = choose(h)
                h4: S(x, y) or T(x, y) = by(auto, hn)
            i: any(U(n, x, y) for n in nat) == (S(x, y) or T(x, y)) = by(auto, h2, h3, h4)
    return class_same(r, i)


@theorem(theory="product_probability")
def lambda_minus(G: Fn[Fn[a, b, bool], bool], K: Fn[Fn[a, b, bool], bool], S: Fn[a, b, bool], T: Fn[a, b, bool]):
    k, s, t = given(lambda_class(G, K), K(S), K(lambda x, y: S(x, y) and T(x, y)))
    show(K(lambda x, y: S(x, y) and ~T(x, y)))
    n: K(lambda x, y: ~S(x, y)) = lambda_not(k, s)
    for x in a:
        for y in b:
            d: ~(~S(x, y) and (S(x, y) and T(x, y))) = auto
    u: K(lambda x, y: ~S(x, y) or (S(x, y) and T(x, y))) = lambda_or(k, n, t, d)
    v: K(lambda x, y: ~(~S(x, y) or (S(x, y) and T(x, y)))) = lambda_not(k, u)
    for x in a:
        for y in b:
            i: ~(~S(x, y) or (S(x, y) and T(x, y))) == (S(x, y) and ~T(x, y)) = auto
    return class_same(v, i)


@theorem(theory="product_probability")
def lambda_and_from(G: Fn[Fn[a, b, bool], bool], S: Fn[a, b, bool], T: Fn[a, b, bool]):
    "If the intersections of ``S`` with the generators are in the least class, so are those with all its members."
    s, g, t = given(lambda_least(G, S), all(implies(G(T), lambda_least(G, lambda x, y: S(x, y) and T(x, y))) for T in relations), lambda_least(G, T))
    show(lambda_least(G, lambda x, y: S(x, y) and T(x, y)))
    def D(R: Fn[a, b, bool]):
        return lambda_least(G, R)

    k: lambda_class(G, lambda R: lambda_least(G, R)) = lambda_least_class
    zero: lambda_least(G, lambda x, y: False) = L.conjD1(L.conjD2(L.lambda_class_def(k)))
    for x in a:
        for y in b:
            i0: False == (S(x, y) and False) = auto
    c0: lambda_least(G, lambda x, y: S(x, y) and False) = class_same(zero, i0, K=D)
    for U in relations:
        if lambda_least(G, lambda x, y: S(x, y) and U(x, y)):
            u: lambda_least(G, lambda x, y: S(x, y) and U(x, y))
            c1: lambda_least(G, lambda x, y: S(x, y) and ~U(x, y)) = lambda_minus(k, s, u, K=D)
    for V in relation_sequences:
        if all(lambda_least(G, lambda x, y: S(x, y) and V(n, x, y)) for n in nat) and all(all(all(all(implies(V(m, x, y) and V(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat):
            h: all(lambda_least(G, lambda x, y: S(x, y) and V(n, x, y)) for n in nat) and all(all(all(all(implies(V(m, x, y) and V(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat)
            h1 = L.conjD1(h)
            h2 = L.conjD2(h)
            for m in nat:
                for n in nat:
                    for x in a:
                        for y in b:
                            if (S(x, y) and V(m, x, y)) and (S(x, y) and V(n, x, y)):
                                p: (S(x, y) and V(m, x, y)) and (S(x, y) and V(n, x, y))
                                p1: V(m, x, y) and V(n, x, y) = by(auto, p)
                                q: m == n = by(h2, p1)
            r: lambda_least(G, lambda x, y: any(S(x, y) and V(n, x, y) for n in nat)) = lambda_union(k, h1, q, K=D, S=lambda n, x, y: S(x, y) and V(n, x, y))
            for x in a:
                for y in b:
                    if any(S(x, y) and V(n, x, y) for n in nat):
                        e: any(S(x, y) and V(n, x, y) for n in nat)
                        n, e1 = choose(e)
                        e2 = L.conjD1(e1)
                        e3 = L.conjD2(e1)
                        e4: any(V(n, x, y) for n in nat) = by(e3, witness=n)
                        e5 = L.conjI(e2, e4)
                    if S(x, y) and any(V(n, x, y) for n in nat):
                        f: S(x, y) and any(V(n, x, y) for n in nat)
                        f1 = L.conjD1(f)
                        n, f2 = choose(L.conjD2(f))
                        f3 = L.conjI(f1, f2)
                        f4: any(S(x, y) and V(n, x, y) for n in nat) = by(f3, witness=n)
                    i1: any(S(x, y) and V(n, x, y) for n in nat) == (S(x, y) and any(V(n, x, y) for n in nat)) = L.iffI
            c2: lambda_least(G, lambda x, y: S(x, y) and any(V(n, x, y) for n in nat)) = class_same(r, i1, K=D)
    c = L.conjI(g, L.conjI(c0, L.conjI(c1, c2)))

    def E(T: Fn[a, b, bool]):
        return lambda_least(G, lambda x, y: S(x, y) and T(x, y))

    kk: lambda_class(G, lambda T: E(T)) = by(L.lambda_class_def, c)
    return lambda_least_in(t, kk, K=E)


@theorem(theory="product_probability")
def lambda_and(G: Fn[Fn[a, b, bool], bool], S: Fn[a, b, bool], T: Fn[a, b, bool]):
    "The least class over generators closed under intersection is closed under intersection."
    g, s, t = given(all(all(implies(G(S) and G(T), G(lambda x, y: S(x, y) and T(x, y))) for T in relations) for S in relations),
                    lambda_least(G, S), lambda_least(G, T))
    show(lambda_least(G, lambda x, y: S(x, y) and T(x, y)))
    def D(R: Fn[a, b, bool]):
        return lambda_least(G, R)

    k: lambda_class(G, lambda R: lambda_least(G, R)) = lambda_least_class
    base = L.conjD1(L.lambda_class_def(k))
    for U in relations:
        if G(U):
            u: G(U)
            u1: lambda_least(G, U) = by(base, u)
            for V in relations:
                if G(V):
                    v: G(V)
                    uv = L.conjI(u, v)
                    w: G(lambda x, y: U(x, y) and V(x, y)) = by(g, uv)
                    w1: lambda_least(G, lambda x, y: U(x, y) and V(x, y)) = by(base, w)
            r: lambda_least(G, lambda x, y: U(x, y) and S(x, y)) = lambda_and_from(u1, w1, s)
            for x in a:
                for y in b:
                    i: (U(x, y) and S(x, y)) == (S(x, y) and U(x, y)) = auto
            r1: lambda_least(G, lambda x, y: S(x, y) and U(x, y)) = class_same(r, i, K=D)
    return lambda_and_from(s, r1, t)


@theorem(theory="product_probability")
def lambda_before(G: Fn[Fn[a, b, bool], bool], S: Fn[nat, a, b, bool], n: nat):
    g, s = given(all(all(implies(G(S) and G(T), G(lambda x, y: S(x, y) and T(x, y))) for T in relations) for S in relations),
                 all(lambda_least(G, S(k)) for k in nat))
    show(lambda_least(G, lambda x, y: any(k < n and S(k, x, y) for k in nat)))
    match n:
        case 0:
            def D(R: Fn[a, b, bool]):
                return lambda_least(G, R)

            k0: lambda_class(G, lambda R: lambda_least(G, R)) = lambda_least_class
            zero: lambda_least(G, lambda x, y: False) = L.conjD1(L.conjD2(L.lambda_class_def(k0)))
            for x in a:
                for y in b:
                    if any(k < 0 and S(k, x, y) for k in nat):
                        h: any(k < 0 and S(k, x, y) for k in nat)
                        k, hk = choose(h)
                        h1 = L.conjD1(hk)
                        bad: False = linarith(h1)
                    i: False == any(k < 0 and S(k, x, y) for k in nat) = auto
            r: lambda_least(G, lambda x, y: any(k < 0 and S(k, x, y) for k in nat)) = class_same(zero, i, K=D)
        case Suc(m):
            ih: lambda_least(G, lambda x, y: any(k < m and S(k, x, y) for k in nat)) = lambda_before(G, S, m)

            def D(R: Fn[a, b, bool]):
                return lambda_least(G, R)

            def B(x: a, y: b):
                return any(k < m and S(k, x, y) for k in nat)

            k0: lambda_class(G, lambda R: lambda_least(G, R)) = lambda_least_class
            sm: lambda_least(G, S(m)) = s
            c: lambda_least(G, lambda x, y: S(m, x, y) and B(x, y)) = lambda_and(g, sm, ih)
            d: lambda_least(G, lambda x, y: S(m, x, y) and ~B(x, y)) = lambda_minus(k0, sm, c, K=D)
            for x in a:
                for y in b:
                    e: ~(B(x, y) and (S(m, x, y) and ~B(x, y))) = auto
            u: lambda_least(G, lambda x, y: B(x, y) or (S(m, x, y) and ~B(x, y))) = lambda_or(k0, ih, d, e, K=D)
            for x in a:
                for y in b:
                    if B(x, y):
                        h: B(x, y)
                        k, hk = choose(h)
                        h1 = L.conjD1(hk)
                        h2 = L.conjD2(hk)
                        h3: k < Suc(m) = linarith(h1)
                        h4 = L.conjI(h3, h2)
                        one: any(k < Suc(m) and S(k, x, y) for k in nat) = by(h4, witness=k)
                    if S(m, x, y):
                        h: S(m, x, y)
                        h3: m < Suc(m) = linarith
                        h4 = L.conjI(h3, h)
                        two: any(k < Suc(m) and S(k, x, y) for k in nat) = by(h4, witness=m)
                    if any(k < Suc(m) and S(k, x, y) for k in nat):
                        h: any(k < Suc(m) and S(k, x, y) for k in nat)
                        k, hk = choose(h)
                        h1 = L.conjD1(hk)
                        h2 = L.conjD2(hk)
                        if k == m:
                            q: k == m
                            h5: S(m, x, y) = by(q, h2)
                            three: B(x, y) or S(m, x, y) = auto
                        else:
                            q: ~(k == m)
                            if m <= k:
                                o: m <= k
                                o1: k == m = linarith(o, h1)
                                bad: False = auto
                            o2: ~(m <= k) = auto
                            h5: k < m = by(L.not_le, o2)
                            h6 = L.conjI(h5, h2)
                            h7: B(x, y) = by(h6, witness=k)
                            three: B(x, y) or S(m, x, y) = auto
                        three: B(x, y) or S(m, x, y) = auto
                    i: (B(x, y) or (S(m, x, y) and ~B(x, y))) == any(k < Suc(m) and S(k, x, y) for k in nat) = by(auto, one, two, three)
            r: lambda_least(G, lambda x, y: any(k < Suc(m) and S(k, x, y) for k in nat)) = class_same(u, i, K=D)


@theorem(theory="product_probability")
def lambda_least_union(G: Fn[Fn[a, b, bool], bool], S: Fn[nat, a, b, bool]):
    g, s = given(all(all(implies(G(S) and G(T), G(lambda x, y: S(x, y) and T(x, y))) for T in relations) for S in relations),
                 all(lambda_least(G, S(k)) for k in nat))
    show(lambda_least(G, lambda x, y: any(S(n, x, y) for n in nat)))

    def D(R: Fn[a, b, bool]):
        return lambda_least(G, R)

    def B(n: nat, x: a, y: b):
        return any(k < n and S(k, x, y) for k in nat)

    k0: lambda_class(G, lambda R: lambda_least(G, R)) = lambda_least_class
    for n in nat:
        sn: lambda_least(G, S(n)) = s
        bn: lambda_least(G, lambda x, y: B(n, x, y)) = lambda_before(g, s)
        c: lambda_least(G, lambda x, y: S(n, x, y) and B(n, x, y)) = lambda_and(g, sn, bn)
        d: lambda_least(G, lambda x, y: S(n, x, y) and ~B(n, x, y)) = lambda_minus(k0, sn, c, K=D)
    for m in nat:
        for n in nat:
            for x in a:
                for y in b:
                    if (S(m, x, y) and ~B(m, x, y)) and (S(n, x, y) and ~B(n, x, y)):
                        h: (S(m, x, y) and ~B(m, x, y)) and (S(n, x, y) and ~B(n, x, y))
                        h1: S(m, x, y) = by(auto, h)
                        h2: S(n, x, y) = by(auto, h)
                        if m < n:
                            l: m < n
                            l1 = L.conjI(l, h1)
                            l2: B(n, x, y) = by(l1, witness=m)
                            bad: False = by(auto, h, l2)
                        no1: ~(m < n) = auto
                        if n < m:
                            l: n < m
                            l1 = L.conjI(l, h2)
                            l2: B(m, x, y) = by(l1, witness=n)
                            bad: False = by(auto, h, l2)
                        no2: ~(n < m) = auto
                        le1: n <= m = by(L.not_lt, no1)
                        le2: m <= n = by(L.not_lt, no2)
                        eq: m == n = linarith(le1, le2)
    r: lambda_least(G, lambda x, y: any(S(n, x, y) and ~B(n, x, y) for n in nat)) = lambda_union(k0, d, eq, K=D, S=lambda n, x, y: S(n, x, y) and ~B(n, x, y))
    for x in a:
        for y in b:
            if any(S(n, x, y) for n in nat):
                h: any(S(n, x, y) for n in nat)
                n, hn = choose(h)
                k, hk = choose(L.first_index(hn, Q=lambda n: S(n, x, y)))
                one: any(S(n, x, y) and ~B(n, x, y) for n in nat) = by(hk, witness=k)
            if any(S(n, x, y) and ~B(n, x, y) for n in nat):
                h: any(S(n, x, y) and ~B(n, x, y) for n in nat)
                n, hn = choose(h)
                h1 = L.conjD1(hn)
                two: any(S(n, x, y) for n in nat) = by(h1, witness=n)
            i: any(S(n, x, y) and ~B(n, x, y) for n in nat) == any(S(n, x, y) for n in nat) = by(auto, one, two)
    return class_same(r, i, K=D)


@theorem(theory="product_probability")
def pi_lambda(G: Fn[Fn[a, b, bool], bool], K: Fn[Fn[a, b, bool], bool], R: Fn[a, b, bool]):
    """The pi-lambda theorem: a class that contains ``G`` and is closed under complements and
    disjoint countable unions contains all that ``G`` generates, if ``G`` is closed under
    intersection."""
    g, k, r = given(all(all(implies(G(S) and G(T), G(lambda x, y: S(x, y) and T(x, y))) for T in relations) for S in relations), lambda_class(G, K),
                    all(implies(all(implies(G(S), C(S)) for S in relations), implies(all(implies(C(S), C(lambda x, y: ~S(x, y))) for S in relations),
                                implies(all(implies(all(C(S(n)) for n in nat), C(lambda x, y: any(S(n, x, y) for n in nat))) for S in relation_sequences), C(R))))
                        for C in relation_classes))
    show(K(R))

    def D(R: Fn[a, b, bool]):
        return lambda_least(G, R)

    k0: lambda_class(G, lambda R: lambda_least(G, R)) = lambda_least_class
    base = L.conjD1(L.lambda_class_def(k0))
    for S in relations:
        if lambda_least(G, S):
            h: lambda_least(G, S)
            n: lambda_least(G, lambda x, y: ~S(x, y)) = lambda_not(k0, h, K=D)
    for S in relation_sequences:
        if all(lambda_least(G, S(n)) for n in nat):
            h: all(lambda_least(G, S(n)) for n in nat)
            u: lambda_least(G, lambda x, y: any(S(n, x, y) for n in nat)) = lambda_least_union(g, h)
    f = r(D)
    q: lambda_least(G, R) = by(f, base, n, u)
    return lambda_least_in(q, k)


# Measurable sets of the product.

@theorem(theory="product_probability")
def joint_induct(M: Set[Set[a]], N: Set[Set[b]], K: Fn[Fn[a, b, bool], bool], R: Fn[a, b, bool]):
    "A property of all rectangles that passes to complements and disjoint countable unions holds for all sets of the product."
    j, g, c, u = given(joint_event(M, N, R), all(all(implies(A in M, implies(B in N, K(lambda x, y: x in A and y in B))) for B in right_sets) for A in left_sets),
                       all(implies(K(S), K(lambda x, y: ~S(x, y))) for S in relations),
                       all(implies(all(K(S(n)) for n in nat) and all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat),
                                   K(lambda x, y: any(S(n, x, y) for n in nat))) for S in relation_sequences))
    show(K(R))
    j0 = L.joint_event_def(j)
    sm = L.conjD1(j0)
    sn = L.conjD1(L.conjD2(j0))
    jj = L.conjD2(L.conjD2(j0))

    def G(S: Fn[a, b, bool]):
        return any(any(A in M and (B in N and all(all(S(x, y) == (x in A and y in B) for y in b) for x in a)) for B in right_sets) for A in left_sets)

    for S in relations:
        for T in relations:
            if G(S) and G(T):
                h: G(S) and G(T)
                A, h1 = choose(L.conjD1(h))
                B, h2 = choose(h1)
                A2, h3 = choose(L.conjD2(h))
                B2, h4 = choose(h3)
                a1 = L.conjD1(h2)
                b1 = L.conjD1(L.conjD2(h2))
                e1 = L.conjD2(L.conjD2(h2))
                a2 = L.conjD1(h4)
                b2 = L.conjD1(L.conjD2(h4))
                e2 = L.conjD2(L.conjD2(h4))
                m1: {x for x in a if x in A and x in A2} in M = L.event_and(sm, L.event_member(a1), L.event_member(a2))
                m2: {y for y in b if y in B and y in B2} in N = L.event_and(sn, L.event_member(b1), L.event_member(b2))
                for x in a:
                    for y in b:
                        i1: S(x, y) == (x in A and y in B) = e1
                        i2: T(x, y) == (x in A2 and y in B2) = e2
                        i3: (x in {x for x in a if x in A and x in A2}) == (x in A and x in A2) = L.member_collect
                        i4: (y in {y for y in b if y in B and y in B2}) == (y in B and y in B2) = L.member_collect
                        i: (S(x, y) and T(x, y)) == (x in {x for x in a if x in A and x in A2} and y in {y for y in b if y in B and y in B2}) = by(auto, i1, i2, i3, i4)
                c1 = L.conjI(m1, L.conjI(m2, i))
                c2: any({x for x in a if x in A and x in A2} in M and (B in N and all(all((S(x, y) and T(x, y)) == (x in {x for x in a if x in A and x in A2} and y in B) for y in b) for x in a)) for B in right_sets) = by(c1, witness={y for y in b if y in B and y in B2})
                pi: G(lambda x, y: S(x, y) and T(x, y)) = by(c2, witness={x for x in a if x in A and x in A2})
    for S in relations:
        if G(S):
            h: G(S)
            A, h1 = choose(h)
            B, h2 = choose(h1)
            a1 = L.conjD1(h2)
            b1 = L.conjD1(L.conjD2(h2))
            e1 = L.conjD2(L.conjD2(h2))
            r: K(lambda x, y: x in A and y in B) = by(g, a1, b1)
            for x in a:
                for y in b:
                    i1: S(x, y) == (x in A and y in B) = e1
                    i: (x in A and y in B) == S(x, y) = by(auto, i1)
            base: K(S) = class_same(r, i)
    f1: {x for x in a if False} in M = L.event_const(sm)
    f2: {y for y in b if False} in N = L.event_const(sn)
    z: K(lambda x, y: x in {x for x in a if False} and y in {y for y in b if False}) = by(g, f1, f2)
    for x in a:
        for y in b:
            i1: (x in {x for x in a if False}) == False = L.member_collect
            i: (x in {x for x in a if False} and y in {y for y in b if False}) == False = by(auto, i1)
    zero: K(lambda x, y: False) = class_same(z, i)
    k0 = L.conjI(base, L.conjI(zero, L.conjI(c, u)))
    k1: lambda_class(G, K) = by(L.lambda_class_def, k0)
    for C in relation_classes:
        if all(implies(G(S), C(S)) for S in relations):
            q1: all(implies(G(S), C(S)) for S in relations)
            if all(implies(C(S), C(lambda x, y: ~S(x, y))) for S in relations):
                q2: all(implies(C(S), C(lambda x, y: ~S(x, y))) for S in relations)
                if all(implies(all(C(S(n)) for n in nat), C(lambda x, y: any(S(n, x, y) for n in nat))) for S in relation_sequences):
                    q3: all(implies(all(C(S(n)) for n in nat), C(lambda x, y: any(S(n, x, y) for n in nat))) for S in relation_sequences)
                    for A in left_sets:
                        for B in right_sets:
                            if A in M:
                                a1: A in M
                                if B in N:
                                    b1: B in N
                                    for x in a:
                                        for y in b:
                                            i: (x in A and y in B) == (x in A and y in B) = L.eq_refl
                                    c1 = L.conjI(a1, L.conjI(b1, i))
                                    c2: any(A in M and (V in N and all(all((x in A and y in B) == (x in A and y in V) for y in b) for x in a)) for V in right_sets) = by(c1, witness=B)
                                    c3: G(lambda x, y: x in A and y in B) = by(c2, witness=A)
                                    q4: C(lambda x, y: x in A and y in B) = by(q1, c3)
                            q4: implies(A in M, implies(B in N, C(lambda x, y: x in A and y in B))) = auto
                    jc = jj(C)
                    q5: C(R) = by(jc, q4, q2, q3)
    return pi_lambda(pi, k1)


@theorem(theory="product_probability")
def joint_spaces(M: Set[Set[a]], N: Set[Set[b]], R: Fn[a, b, bool]):
    j = given(joint_event(M, N, R))
    show(sigma_algebra(M) and sigma_algebra(N))
    j0 = L.joint_event_def(j)
    return L.conjI(L.conjD1(j0), L.conjD1(L.conjD2(j0)))


@theorem(theory="product_probability")
def slices_union(N: Set[Set[b]], Q: Fn[Set[b], real], S: Fn[nat, a, b, bool], x: a):
    h, e, d = given(prob_space(N, Q), all({y for y in b if S(n, x, y)} in N for n in nat),
                    all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for n in nat) for m in nat))
    show(seq_lim(psum(lambda n: Q({y for y in b if S(n, x, y)})), Q({y for y in b if any(S(n, x, y) for n in nat)})))
    for m in nat:
        for n in nat:
            for y in b:
                m1: (y in {y for y in b if S(m, x, y)}) == S(m, x, y) = L.member_collect
                m2: (y in {y for y in b if S(n, x, y)}) == S(n, x, y) = L.member_collect
                if y in {y for y in b if S(m, x, y)}:
                    p1: y in {y for y in b if S(m, x, y)}
                    if y in {y for y in b if S(n, x, y)}:
                        p2: y in {y for y in b if S(n, x, y)}
                        p3: S(m, x, y) and S(n, x, y) = by(auto, m1, m2, p1, p2)
                        p: m == n = by(d, p3)
                p: implies(y in {y for y in b if S(m, x, y)}, implies(y in {y for y in b if S(n, x, y)}, m == n)) = auto
    for y in b:
        c1: (y in {y for y in b if any(S(n, x, y) for n in nat)}) == any(S(n, x, y) for n in nat) = L.member_collect
        for n in nat:
            c2: (y in {y for y in b if S(n, x, y)}) == S(n, x, y) = L.member_collect
        if any(S(n, x, y) for n in nat):
            g: any(S(n, x, y) for n in nat)
            n, hn = choose(g)
            g1: y in {y for y in b if S(n, x, y)} = by(auto, c2(n), hn)
            g2: any(y in {y for y in b if S(n, x, y)} for n in nat) = by(g1, witness=n)
        if any(y in {y for y in b if S(n, x, y)} for n in nat):
            g: any(y in {y for y in b if S(n, x, y)} for n in nat)
            n, hn = choose(g)
            g3: S(n, x, y) = by(auto, c2(n), hn)
            g4: any(S(n, x, y) for n in nat) = by(g3, witness=n)
        c3: any(S(n, x, y) for n in nat) == any(y in {y for y in b if S(n, x, y)} for n in nat) = L.iffI
        c: (y in {y for y in b if any(S(n, x, y) for n in nat)}) == any(y in {y for y in b if S(n, x, y)} for n in nat) = by(auto, c1, c3)
    return L.prob_countable(h, e, p, c)


@theorem(theory="product_probability")
def slice_rectangle(N: Set[Set[b]], Q: Fn[Set[b], real], A: Set[a], B: Set[b], x: a):
    h = given(prob_space(N, Q))
    show(Q(B) * (real(1) if x in A else real(0)) == Q({y for y in b if x in A and y in B}))
    for y in b:
        my: (y in {y for y in b if x in A and y in B}) == (x in A and y in B) = L.member_collect
    if x in A:
        y0: x in A
        for y in b:
            i: (y in {y for y in b if x in A and y in B}) == (y in B) = by(auto, my(y), y0)
        v: (real(1) if x in A else real(0)) == 1 = L.if_P(y0)
        v1: Q({y for y in b if x in A and y in B}) == Q(B) = L.prob_same(i)
        v2: Q(B) * (real(1) if x in A else real(0)) == Q(B) * 1 == Q(B) = by(v, ring)
        q: Q(B) * (real(1) if x in A else real(0)) == Q({y for y in b if x in A and y in B}) = linarith(v1, v2)
    else:
        y0: ~(x in A)
        for y in b:
            i: ~(y in {y for y in b if x in A and y in B}) = by(auto, my(y), y0)
        v: (real(1) if x in A else real(0)) == 0 = L.if_not_P(y0)
        v1: Q({y for y in b if x in A and y in B}) == 0 = L.prob_none(h, i)
        v2: Q(B) * (real(1) if x in A else real(0)) == Q(B) * 0 == 0 = by(v, ring)
        q: Q(B) * (real(1) if x in A else real(0)) == Q({y for y in b if x in A and y in B}) = linarith(v1, v2)
    return auto


@theorem(theory="product_probability")
def tonelli_event(M: Set[Set[a]], N: Set[Set[b]], Q: Fn[Set[b], real], R: Fn[a, b, bool]):
    "The slices of a set of the product are events, and their probability is a random variable."
    h, j = given(prob_space(N, Q), joint_event(M, N, R))
    show(all({y for y in b if R(x, y)} in N for x in a) and random_var(M, lambda x: Q({y for y in b if R(x, y)})))
    js = joint_spaces(j)
    sm = L.conjD1(js)
    sn = L.conjD2(js)

    def K(R: Fn[a, b, bool]):
        return all({y for y in b if R(x, y)} in N for x in a) and random_var(M, lambda x: Q({y for y in b if R(x, y)}))

    for A in left_sets:
        for B in right_sets:
            if A in M:
                am: A in M
                if B in N:
                    bn: B in N
                    for x in a:
                        for y in b:
                            my: (y in {y for y in b if x in A and y in B}) == (x in A and y in B) = L.member_collect
                        e1: {y for y in b if x in A} in N = L.event_const(sn)
                        s1: {y for y in b if x in A and y in B} in N = L.event_and(sn, e1, L.event_member(bn))
                        if x in A:
                            y0: x in A
                            for y in b:
                                i: (y in {y for y in b if x in A and y in B}) == (y in B) = by(auto, my(y), y0)
                            v: (Q(B) if x in A else real(0)) == Q(B) = L.if_P(y0)
                            v1: Q({y for y in b if x in A and y in B}) == Q(B) = L.prob_same(i)
                            q: (Q(B) if x in A else real(0)) == Q({y for y in b if x in A and y in B}) = linarith(v, v1)
                        else:
                            y0: ~(x in A)
                            for y in b:
                                i: ~(y in {y for y in b if x in A and y in B}) = by(auto, my(y), y0)
                            v: (Q(B) if x in A else real(0)) == 0 = L.if_not_P(y0)
                            v1: Q({y for y in b if x in A and y in B}) == 0 = L.prob_none(h, i)
                            q: (Q(B) if x in A else real(0)) == Q({y for y in b if x in A and y in B}) = linarith(v, v1)
                        q1: (Q(B) if x in A else real(0)) == Q({y for y in b if x in A and y in B}) = auto
                    for x in a:
                        e1: {y for y in b if x in A} in N = L.event_const(sn)
                        s1: {y for y in b if x in A and y in B} in N = L.event_and(sn, e1, L.event_member(bn))
                    r0: random_var(M, lambda x: Q(B) if x in A else real(0)) = L.rv_case(sm, am)
                    r1: random_var(M, lambda x: Q({y for y in b if x in A and y in B})) = L.rv_same(r0, q1)
                    kk = L.conjI(s1, r1)
                    rect: K(lambda x, y: x in A and y in B) = by(auto, kk)
            rect: implies(A in M, implies(B in N, K(lambda x, y: x in A and y in B))) = auto
    for S in relations:
        if K(S):
            k: K(S)
            k1 = L.conjD1(k)
            k2 = L.conjD2(k)
            for x in a:
                e: {y for y in b if S(x, y)} in N = k1
                c: Q({y for y in b if ~S(x, y)}) == 1 - Q({y for y in b if S(x, y)}) = L.prob_one_not(h, e)
                c1: 1 - Q({y for y in b if S(x, y)}) == Q({y for y in b if ~S(x, y)}) = linarith(c)
            r0: random_var(M, lambda x: real(1) - Q({y for y in b if S(x, y)})) = L.rv_sub(sm, L.rv_const(sm, c=real(1)), k2)
            r1: random_var(M, lambda x: Q({y for y in b if ~S(x, y)})) = L.rv_same(r0, c1)
            for x in a:
                e: {y for y in b if S(x, y)} in N = k1
                s1: {y for y in b if ~S(x, y)} in N = L.event_not(sn, e)
            kk = L.conjI(s1, r1)
            two: K(lambda x, y: ~S(x, y)) = by(auto, kk)
    for S in relation_sequences:
        if all(K(S(n)) for n in nat) and all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat):
            k: all(K(S(n)) for n in nat) and all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat)
            ka = L.conjD1(k)
            kd = L.conjD2(k)
            for n in nat:
                kn: K(S(n)) = ka
                k2: random_var(M, lambda x: Q({y for y in b if S(n, x, y)})) = L.conjD2(kn)
            for u in a:
                for n in nat:
                    kn: K(S(n)) = ka
                    k1 = L.conjD1(kn)
                    e: {y for y in b if S(n, u, y)} in N = k1
                for m in nat:
                    for n in nat:
                        for y in b:
                            if S(m, u, y) and S(n, u, y):
                                p3: S(m, u, y) and S(n, u, y)
                                du: m == n = by(kd, p3)
                t0: seq_lim(psum(lambda n: Q({y for y in b if S(n, u, y)})), Q({y for y in b if any(S(n, u, y) for n in nat)})) = slices_union(h, e, du)
                for k in nat:
                    ty: psum(lambda i: Q({y for y in b if S(i, u, y)}), k) == psum(lambda i: Q({y for y in b if S(i, u, y)}), k) = L.eq_refl
                t: seq_lim(lambda k: psum(lambda i: Q({y for y in b if S(i, u, y)}), k), Q({y for y in b if any(S(n, u, y) for n in nat)})) = L.seq_lim_same(t0, ty)
            for n in nat:
                ps: random_var(M, lambda x: psum(lambda i: Q({y for y in b if S(i, x, y)}), n)) = L.rv_psum(sm, k2)
            r1: random_var(M, lambda x: Q({y for y in b if any(S(n, x, y) for n in nat)})) = L.rv_limit(sm, ps, t, X=lambda n, x: psum(lambda i: Q({y for y in b if S(i, x, y)}), n))
            for x in a:
                for n in nat:
                    kn: K(S(n)) = ka
                    k1 = L.conjD1(kn)
                    e: {y for y in b if S(n, x, y)} in N = k1
                s1: {y for y in b if any(S(n, x, y) for n in nat)} in N = L.event_ex(sn, e)
            kk = L.conjI(s1, r1)
            three: K(lambda x, y: any(S(n, x, y) for n in nat)) = by(auto, kk)
    return joint_induct(j, rect, two, three, K=K)


# The product of two probabilities.

@theorem(theory="product_probability")
def expect_slices_union(M: Set[Set[a]], P: Fn[Set[a], real], N: Set[Set[b]], Q: Fn[Set[b], real], S: Fn[nat, a, b, bool], r: Fn[nat, real]):
    hp, h, e, x, d = given(prob_space(M, P), prob_space(N, Q), all(all({y for y in b if S(n, x, y)} in N for x in a) for n in nat),
                           all(has_expect(M, P, lambda x: Q({y for y in b if S(n, x, y)}), r(n)) for n in nat),
                           all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat))
    show(any(has_expect(M, P, lambda x: Q({y for y in b if any(S(n, x, y) for n in nat)}), z) and seq_lim(psum(r), z) for z in real))
    sn = L.prob_space_sigma(h)
    for n in nat:
        f: has_expect(M, P, lambda x: psum(lambda i: Q({y for y in b if S(i, x, y)}), n), psum(r, n)) = L.expect_psum(hp, x, X=lambda i, x: Q({y for y in b if S(i, x, y)}))
    for u in a:
        for n in nat:
            eu: {y for y in b if S(n, u, y)} in N = e
        for m in nat:
            for n in nat:
                for y in b:
                    if S(m, u, y) and S(n, u, y):
                        d0: S(m, u, y) and S(n, u, y)
                        du: m == n = by(d, d0)
        t0: seq_lim(psum(lambda n: Q({y for y in b if S(n, u, y)})), Q({y for y in b if any(S(n, u, y) for n in nat)})) = slices_union(h, eu, du)
        for k in nat:
            ty: psum(lambda i: Q({y for y in b if S(i, u, y)}), k) == psum(lambda i: Q({y for y in b if S(i, u, y)}), k) = L.eq_refl
        t: seq_lim(lambda k: psum(lambda i: Q({y for y in b if S(i, u, y)}), k), Q({y for y in b if any(S(n, u, y) for n in nat)})) = L.seq_lim_same(t0, ty)
    for n in nat:
        for u in a:
            for i in nat:
                eu: {y for y in b if S(i, u, y)} in N = e
                g0: 0 <= Q({y for y in b if S(i, u, y)}) = L.prob_nonneg(h, eu)
            for k in nat:
                g1: 0 <= Q({y for y in b if S(k, u, y)}) = g0
                g2: psum(lambda i: Q({y for y in b if S(i, u, y)}), Suc(k)) == psum(lambda i: Q({y for y in b if S(i, u, y)}), k) + Q({y for y in b if S(k, u, y)}) = L.psum_def_2
                g3: psum(lambda i: Q({y for y in b if S(i, u, y)}), k) <= psum(lambda i: Q({y for y in b if S(i, u, y)}), Suc(k)) = linarith(g1, g2)
            tu: seq_lim(lambda k: psum(lambda i: Q({y for y in b if S(i, u, y)}), k), Q({y for y in b if any(S(n, u, y) for n in nat)})) = t
            for i in nat:
                eu: {y for y in b if S(i, u, y)} in N = e
            um: {y for y in b if any(S(n, u, y) for n in nat)} in N = L.event_ex(sn, eu)
            u1: psum(lambda i: Q({y for y in b if S(i, u, y)}), n) <= Q({y for y in b if any(S(n, u, y) for n in nat)}) = L.increasing_le_limit(tu, g3, u=lambda k: psum(lambda i: Q({y for y in b if S(i, u, y)}), k))
            u2: Q({y for y in b if any(S(n, u, y) for n in nat)}) <= 1 = L.prob_le_1(h, um)
            u3: 0 <= psum(lambda i: Q({y for y in b if S(i, u, y)}), n) = L.psum_nonneg(g0)
            bd: abs(psum(lambda i: Q({y for y in b if S(i, u, y)}), n)) <= 1 = by(arith, u1, u2, u3)
    one: has_expect(M, P, lambda x: real(1), 1) = L.expect_const(hp)
    return L.dominated_convergence(f, one, bd, t, X=lambda n, x: psum(lambda i: Q({y for y in b if S(i, x, y)}), n))


@theorem(theory="product_probability")
def joint_flip(M: Set[Set[a]], N: Set[Set[b]], R: Fn[a, b, bool]):
    j = given(joint_event(M, N, R))
    show(joint_event(N, M, lambda y, x: R(x, y)))
    js = joint_spaces(j)
    jj = L.conjD2(L.conjD2(L.joint_event_def(j)))
    for C in flipped_classes:
        if all(all(implies(B in N, implies(A in M, C(lambda y, x: y in B and x in A))) for A in left_sets) for B in right_sets):
            q1: all(all(implies(B in N, implies(A in M, C(lambda y, x: y in B and x in A))) for A in left_sets) for B in right_sets)
            if all(implies(C(S), C(lambda y, x: ~S(y, x))) for S in flipped_relations):
                q2: all(implies(C(S), C(lambda y, x: ~S(y, x))) for S in flipped_relations)
                if all(implies(all(C(S(n)) for n in nat), C(lambda y, x: any(S(n, y, x) for n in nat))) for S in flipped_sequences):
                    q3: all(implies(all(C(S(n)) for n in nat), C(lambda y, x: any(S(n, y, x) for n in nat))) for S in flipped_sequences)

                    def D(T: Fn[a, b, bool]):
                        return C(lambda y, x: T(x, y))

                    for A in left_sets:
                        for B in right_sets:
                            if A in M and B in N:
                                ab: A in M and B in N
                                a1 = L.conjD1(ab)
                                b1 = L.conjD2(ab)
                                r: C(lambda y, x: y in B and x in A) = by(q1, b1, a1)
                                for y in b:
                                    for x in a:
                                        i: (y in B and x in A) == (x in A and y in B) = auto
                                r0: C(lambda y, x: x in A and y in B) = class_same(r, i)
                                r1: C(lambda y, x: x in A and y in B) = by(auto, r0)
                            r1: implies(A in M, implies(B in N, C(lambda y, x: x in A and y in B))) = by(auto, r1)
                    for T in relations:
                        if C(lambda y, x: T(x, y)):
                            t: C(lambda y, x: T(x, y))

                            def F(y: b, x: a):
                                return T(x, y)

                            f2 = q2(F)
                            r2: C(lambda y, x: ~T(x, y)) = by(auto, f2)
                    for S in relation_sequences:
                        if all(C(lambda y, x: S(n, x, y)) for n in nat):
                            t: all(C(lambda y, x: S(n, x, y)) for n in nat)

                            def H(n: nat, y: b, x: a):
                                return S(n, x, y)

                            f3 = q3(H)
                            r3: C(lambda y, x: any(S(n, x, y) for n in nat)) = by(auto, f3)
                    jc = jj(D)
                    q5: C(lambda y, x: R(x, y)) = by(jc, r1, r2, r3)
        q5: implies(all(all(implies(B in N, implies(A in M, C(lambda y, x: y in B and x in A))) for A in left_sets) for B in right_sets), implies(all(implies(C(S), C(lambda y, x: ~S(y, x))) for S in flipped_relations), implies(all(implies(all(C(S(n)) for n in nat), C(lambda y, x: any(S(n, y, x) for n in nat))) for S in flipped_sequences), C(lambda y, x: R(x, y))))) = auto
    c = L.conjI(L.conjD2(js), L.conjI(L.conjD1(js), q5))
    return by(L.joint_event_def, c)


@theorem(theory="product_probability")
def joint_prob_swap(M: Set[Set[a]], P: Fn[Set[a], real], N: Set[Set[b]], Q: Fn[Set[b], real], R: Fn[a, b, bool]):
    "The two orders of integration agree for the sets of the product."
    hp, hq, j = given(prob_space(M, P), prob_space(N, Q), joint_event(M, N, R))
    show(any(has_expect(M, P, lambda x: Q({y for y in b if R(x, y)}), r) and has_expect(N, Q, lambda y: P({x for x in a if R(x, y)}), r) for r in real))
    sm = L.prob_space_sigma(hp)
    sn = L.prob_space_sigma(hq)

    def E(R: Fn[a, b, bool], r: real):
        return has_expect(M, P, lambda x: Q({y for y in b if R(x, y)}), r) and has_expect(N, Q, lambda y: P({x for x in a if R(x, y)}), r)

    def K(R: Fn[a, b, bool]):
        return all({y for y in b if R(x, y)} in N for x in a) and (all({x for x in a if R(x, y)} in M for y in b) and any(E(R, r) for r in real))

    for A in left_sets:
        for B in right_sets:
            if A in M and B in N:
                ab: A in M and B in N
                am = L.conjD1(ab)
                bn = L.conjD2(ab)
                for x in a:
                    e1: {y for y in b if x in A} in N = L.event_const(sn)
                    s1: {y for y in b if x in A and y in B} in N = L.event_and(sn, e1, L.event_member(bn))
                for y in b:
                    e2: {x for x in a if y in B} in M = L.event_const(sm)
                    s2: {x for x in a if x in A and y in B} in M = L.event_and(sm, L.event_member(am), e2)
                i1: has_expect(M, P, lambda x: real(1) if x in A else real(0), P(A)) = L.expect_indicator(hp, am)
                i2: has_expect(M, P, lambda x: Q(B) * (real(1) if x in A else real(0)), Q(B) * P(A)) = L.expect_scale(i1)
                for x in a:
                    q1: Q(B) * (real(1) if x in A else real(0)) == Q({y for y in b if x in A and y in B}) = slice_rectangle(hq)
                i3: has_expect(M, P, lambda x: Q({y for y in b if x in A and y in B}), Q(B) * P(A)) = L.expect_same(i2, q1, L.eq_refl(x=Q(B) * P(A)))
                k1: has_expect(N, Q, lambda y: real(1) if y in B else real(0), Q(B)) = L.expect_indicator(hq, bn)
                k2: has_expect(N, Q, lambda y: P(A) * (real(1) if y in B else real(0)), P(A) * Q(B)) = L.expect_scale(k1)
                for y in b:
                    q2: P(A) * (real(1) if y in B else real(0)) == P({x for x in a if y in B and x in A}) = slice_rectangle(hp)
                    for x in a:
                        m1: (x in {x for x in a if y in B and x in A}) == (y in B and x in A) = L.member_collect
                        m2: (x in {x for x in a if x in A and y in B}) == (x in A and y in B) = L.member_collect
                        m: (x in {x for x in a if y in B and x in A}) == (x in {x for x in a if x in A and y in B}) = by(auto, m1, m2)
                    q3: P({x for x in a if y in B and x in A}) == P({x for x in a if x in A and y in B}) = L.prob_same(m)
                    q4: P(A) * (real(1) if y in B else real(0)) == P({x for x in a if x in A and y in B}) = linarith(q2, q3)
                co: P(A) * Q(B) == Q(B) * P(A) = ring
                k3: has_expect(N, Q, lambda y: P({x for x in a if x in A and y in B}), Q(B) * P(A)) = L.expect_same(k2, q4, co)
                c1 = L.conjI(i3, k3)
                c2: any(E(lambda x, y: x in A and y in B, r) for r in real) = by(c1, witness=Q(B) * P(A))
                c3 = L.conjI(s1, L.conjI(s2, c2))
                rect: K(lambda x, y: x in A and y in B) = by(auto, c3)
            rect: implies(A in M, implies(B in N, K(lambda x, y: x in A and y in B))) = by(auto, rect)
    for S in relations:
        if K(S):
            k: K(S)
            k1 = L.conjD1(k)
            k2 = L.conjD1(L.conjD2(k))
            r, hr = choose(L.conjD2(L.conjD2(k)))
            h1 = L.conjD1(hr)
            h2 = L.conjD2(hr)
            for x in a:
                e: {y for y in b if S(x, y)} in N = k1
                s1: {y for y in b if ~S(x, y)} in N = L.event_not(sn, e)
            for y in b:
                e: {x for x in a if S(x, y)} in M = k2
                s2: {x for x in a if ~S(x, y)} in M = L.event_not(sm, e)
            for x in a:
                e: {y for y in b if S(x, y)} in N = k1
                c0: Q({y for y in b if ~S(x, y)}) == 1 - Q({y for y in b if S(x, y)}) = L.prob_one_not(hq, e)
                c1: 1 - Q({y for y in b if S(x, y)}) == Q({y for y in b if ~S(x, y)}) = linarith(c0)
            for y in b:
                e: {x for x in a if S(x, y)} in M = k2
                d0: P({x for x in a if ~S(x, y)}) == 1 - P({x for x in a if S(x, y)}) = L.prob_one_not(hp, e)
                d1: 1 - P({x for x in a if S(x, y)}) == P({x for x in a if ~S(x, y)}) = linarith(d0)
            o1: has_expect(M, P, lambda x: real(1), 1) = L.expect_const(hp)
            o2: has_expect(N, Q, lambda y: real(1), 1) = L.expect_const(hq)
            u1: has_expect(M, P, lambda x: real(1) - Q({y for y in b if S(x, y)}), 1 - r) = L.expect_sub(o1, h1)
            u2: has_expect(N, Q, lambda y: real(1) - P({x for x in a if S(x, y)}), 1 - r) = L.expect_sub(o2, h2)
            v1: has_expect(M, P, lambda x: Q({y for y in b if ~S(x, y)}), 1 - r) = L.expect_same(u1, c1, L.eq_refl(x=1 - r))
            v2: has_expect(N, Q, lambda y: P({x for x in a if ~S(x, y)}), 1 - r) = L.expect_same(u2, d1, L.eq_refl(x=1 - r))
            w1 = L.conjI(v1, v2)
            w2: any(E(lambda x, y: ~S(x, y), r) for r in real) = by(w1, witness=1 - r)
            w3 = L.conjI(s1, L.conjI(s2, w2))
            two: K(lambda x, y: ~S(x, y)) = by(auto, w3)
    for S in relation_sequences:
        if all(K(S(n)) for n in nat) and all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat):
            k: all(K(S(n)) for n in nat) and all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat)
            ka = L.conjD1(k)
            kd = L.conjD2(k)
            for n in nat:
                kn: K(S(n)) = ka
                for x in a:
                    k1 = L.conjD1(kn)
                    e1: {y for y in b if S(n, x, y)} in N = k1
            for n in nat:
                kn: K(S(n)) = ka
                for y in b:
                    k2 = L.conjD1(L.conjD2(kn))
                    e2: {x for x in a if S(n, x, y)} in M = k2
            for n in nat:
                kn: K(S(n)) = ka
                k3: any(E(S(n), r) for r in real) = L.conjD2(L.conjD2(kn))
            rs: any(all(E(S(n), r(n)) for n in nat) for r in coefficients) = by(L.skolem_thm, k3)
            r, hr = choose(rs)
            for n in nat:
                h0: E(S(n), r(n)) = hr
                h1 = L.conjD1(h0)
            for n in nat:
                h0: E(S(n), r(n)) = hr
                h2 = L.conjD2(h0)
            z1, t1 = choose(expect_slices_union(hp, hq, e1, h1, kd))
            for m in nat:
                for n in nat:
                    for y in b:
                        for x in a:
                            if S(m, x, y) and S(n, x, y):
                                d0: S(m, x, y) and S(n, x, y)
                                dd: m == n = by(kd, d0)
            for n in nat:
                for y in b:
                    e3: {x for x in a if S(n, x, y)} in M = e2
            z2, t2 = choose(expect_slices_union(hq, hp, e3, h2, dd, S=lambda n, y, x: S(n, x, y)))
            t3 = L.conjD1(t2)
            q: z2 == z1 = L.seq_lim_unique(L.conjD2(t2), L.conjD2(t1))
            v1 = L.conjD1(t1)
            v2: has_expect(N, Q, lambda y: P({x for x in a if any(S(n, x, y) for n in nat)}), z1) = by(q, t3)
            for x in a:
                for n in nat:
                    e4: {y for y in b if S(n, x, y)} in N = e1
                s1: {y for y in b if any(S(n, x, y) for n in nat)} in N = L.event_ex(sn, e4)
            for y in b:
                for n in nat:
                    e4: {x for x in a if S(n, x, y)} in M = e2
                s2: {x for x in a if any(S(n, x, y) for n in nat)} in M = L.event_ex(sm, e4)
            w1 = L.conjI(v1, v2)
            w2: any(E(lambda x, y: any(S(n, x, y) for n in nat), r) for r in real) = by(w1, witness=z1)
            w3 = L.conjI(s1, L.conjI(s2, w2))
            three: K(lambda x, y: any(S(n, x, y) for n in nat)) = by(auto, w3)
    f: K(R) = joint_induct(j, rect, two, three, K=K)
    return L.conjD2(L.conjD2(f))


@theorem(theory="product_probability")
def joint_probI(M: Set[Set[a]], P: Fn[Set[a], real], N: Set[Set[b]], Q: Fn[Set[b], real], R: Fn[a, b, bool], r: real):
    h1, h2, h3, h4 = given(prob_space(M, P), prob_space(N, Q), joint_event(M, N, R), has_expect(M, P, lambda x: Q({y for y in b if R(x, y)}), r))
    show(joint_prob(M, P, N, Q, R, r))
    c = L.conjI(h1, L.conjI(h2, L.conjI(h3, h4)))
    return by(L.joint_prob_def, c)


@theorem(theory="product_probability")
def joint_prob_exists(M: Set[Set[a]], P: Fn[Set[a], real], N: Set[Set[b]], Q: Fn[Set[b], real], R: Fn[a, b, bool]):
    h1, h2, h3 = given(prob_space(M, P), prob_space(N, Q), joint_event(M, N, R))
    show(any(joint_prob(M, P, N, Q, R, r) for r in real))
    r, hr = choose(joint_prob_swap(h1, h2, h3))
    c = joint_probI(h1, h2, h3, L.conjD1(hr))
    return by(c, witness=r)


@theorem(theory="product_probability")
def joint_prob_unique(M: Set[Set[a]], P: Fn[Set[a], real], N: Set[Set[b]], Q: Fn[Set[b], real], R: Fn[a, b, bool], r: real, s: real):
    h, k = given(joint_prob(M, P, N, Q, R, r), joint_prob(M, P, N, Q, R, s))
    show(r == s)
    h1 = L.conjD2(L.conjD2(L.conjD2(L.joint_prob_def(h))))
    k1 = L.conjD2(L.conjD2(L.conjD2(L.joint_prob_def(k))))
    return L.expect_unique(h1, k1)


@theorem(theory="product_probability")
def joint_prob_bounds(M: Set[Set[a]], P: Fn[Set[a], real], N: Set[Set[b]], Q: Fn[Set[b], real], R: Fn[a, b, bool], r: real):
    h = given(joint_prob(M, P, N, Q, R, r))
    show(0 <= r and r <= 1)
    h0 = L.joint_prob_def(h)
    hp = L.conjD1(h0)
    hq = L.conjD1(L.conjD2(h0))
    j = L.conjD1(L.conjD2(L.conjD2(h0)))
    e = L.conjD2(L.conjD2(L.conjD2(h0)))
    t = tonelli_event(hq, j)
    t1 = L.conjD1(t)
    for x in a:
        s: {y for y in b if R(x, y)} in N = t1
        z: 0 <= Q({y for y in b if R(x, y)}) = L.prob_nonneg(hq, s)
    for x in a:
        s: {y for y in b if R(x, y)} in N = t1
        o: Q({y for y in b if R(x, y)}) <= 1 = L.prob_le_1(hq, s)
    one: has_expect(M, P, lambda x: real(1), 1) = L.expect_const(hp)
    c1: 0 <= r = L.expect_nonneg(e, z)
    c2: r <= 1 = L.expect_mono(e, one, o)
    return L.conjI(c1, c2)


@theorem(theory="product_probability")
def joint_event_rectangle(M: Set[Set[a]], N: Set[Set[b]], A: Set[a], B: Set[b]):
    s, t, am, bn = given(sigma_algebra(M), sigma_algebra(N), A in M, B in N)
    show(joint_event(M, N, lambda x, y: x in A and y in B))
    for C in relation_classes:
        if all(all(implies(A in M, implies(B in N, C(lambda x, y: x in A and y in B))) for B in right_sets) for A in left_sets):
            q1: all(all(implies(A in M, implies(B in N, C(lambda x, y: x in A and y in B))) for B in right_sets) for A in left_sets)
            r: C(lambda x, y: x in A and y in B) = by(q1, am, bn)
        r: implies(all(all(implies(A in M, implies(B in N, C(lambda x, y: x in A and y in B))) for B in right_sets) for A in left_sets), implies(all(implies(C(S), C(lambda x, y: ~S(x, y))) for S in relations), implies(all(implies(all(C(S(n)) for n in nat), C(lambda x, y: any(S(n, x, y) for n in nat))) for S in relation_sequences), C(lambda x, y: x in A and y in B)))) = auto
    c = L.conjI(s, L.conjI(t, r))
    return by(L.joint_event_def, c)


@theorem(theory="product_probability")
def joint_event_not(M: Set[Set[a]], N: Set[Set[b]], R: Fn[a, b, bool]):
    j = given(joint_event(M, N, R))
    show(joint_event(M, N, lambda x, y: ~R(x, y)))
    js = joint_spaces(j)
    jj = L.conjD2(L.conjD2(L.joint_event_def(j)))
    for C in relation_classes:
        if all(all(implies(A in M, implies(B in N, C(lambda x, y: x in A and y in B))) for B in right_sets) for A in left_sets):
            q1: all(all(implies(A in M, implies(B in N, C(lambda x, y: x in A and y in B))) for B in right_sets) for A in left_sets)
            if all(implies(C(S), C(lambda x, y: ~S(x, y))) for S in relations):
                q2: all(implies(C(S), C(lambda x, y: ~S(x, y))) for S in relations)
                if all(implies(all(C(S(n)) for n in nat), C(lambda x, y: any(S(n, x, y) for n in nat))) for S in relation_sequences):
                    q3: all(implies(all(C(S(n)) for n in nat), C(lambda x, y: any(S(n, x, y) for n in nat))) for S in relation_sequences)
                    jc = jj(C)
                    q4: C(R) = by(jc, q1, q2, q3)
                    r: C(lambda x, y: ~R(x, y)) = by(q2, q4)
        r: implies(all(all(implies(A in M, implies(B in N, C(lambda x, y: x in A and y in B))) for B in right_sets) for A in left_sets), implies(all(implies(C(S), C(lambda x, y: ~S(x, y))) for S in relations), implies(all(implies(all(C(S(n)) for n in nat), C(lambda x, y: any(S(n, x, y) for n in nat))) for S in relation_sequences), C(lambda x, y: ~R(x, y))))) = auto
    c = L.conjI(L.conjD1(js), L.conjI(L.conjD2(js), r))
    return by(L.joint_event_def, c)


@theorem(theory="product_probability")
def joint_event_union(M: Set[Set[a]], N: Set[Set[b]], S: Fn[nat, a, b, bool]):
    j = given(all(joint_event(M, N, S(n)) for n in nat))
    show(joint_event(M, N, lambda x, y: any(S(n, x, y) for n in nat)))
    j0: joint_event(M, N, S(0)) = j
    js = joint_spaces(j0)
    for C in relation_classes:
        if all(all(implies(A in M, implies(B in N, C(lambda x, y: x in A and y in B))) for B in right_sets) for A in left_sets):
            q1: all(all(implies(A in M, implies(B in N, C(lambda x, y: x in A and y in B))) for B in right_sets) for A in left_sets)
            if all(implies(C(S), C(lambda x, y: ~S(x, y))) for S in relations):
                q2: all(implies(C(S), C(lambda x, y: ~S(x, y))) for S in relations)
                if all(implies(all(C(S(n)) for n in nat), C(lambda x, y: any(S(n, x, y) for n in nat))) for S in relation_sequences):
                    q3: all(implies(all(C(S(n)) for n in nat), C(lambda x, y: any(S(n, x, y) for n in nat))) for S in relation_sequences)
                    for n in nat:
                        jn: joint_event(M, N, S(n)) = j
                        jj = L.conjD2(L.conjD2(L.joint_event_def(jn)))
                        jc = jj(C)
                        q4: C(S(n)) = by(jc, q1, q2, q3)
                    r: C(lambda x, y: any(S(n, x, y) for n in nat)) = by(q3, q4)
        r: implies(all(all(implies(A in M, implies(B in N, C(lambda x, y: x in A and y in B))) for B in right_sets) for A in left_sets), implies(all(implies(C(T), C(lambda x, y: ~T(x, y))) for T in relations), implies(all(implies(all(C(T(n)) for n in nat), C(lambda x, y: any(T(n, x, y) for n in nat))) for T in relation_sequences), C(lambda x, y: any(S(n, x, y) for n in nat))))) = auto
    c = L.conjI(L.conjD1(js), L.conjI(L.conjD2(js), r))
    return by(L.joint_event_def, c)


@theorem(theory="product_probability")
def joint_prob_rectangle(M: Set[Set[a]], P: Fn[Set[a], real], N: Set[Set[b]], Q: Fn[Set[b], real], A: Set[a], B: Set[b]):
    hp, hq, am, bn = given(prob_space(M, P), prob_space(N, Q), A in M, B in N)
    show(joint_prob(M, P, N, Q, lambda x, y: x in A and y in B, P(A) * Q(B)))
    j: joint_event(M, N, lambda x, y: x in A and y in B) = joint_event_rectangle(L.prob_space_sigma(hp), L.prob_space_sigma(hq), am, bn)
    i1: has_expect(M, P, lambda x: real(1) if x in A else real(0), P(A)) = L.expect_indicator(hp, am)
    i2: has_expect(M, P, lambda x: Q(B) * (real(1) if x in A else real(0)), Q(B) * P(A)) = L.expect_scale(i1)
    for x in a:
        q1: Q(B) * (real(1) if x in A else real(0)) == Q({y for y in b if x in A and y in B}) = slice_rectangle(hq)
    co: Q(B) * P(A) == P(A) * Q(B) = ring
    i3: has_expect(M, P, lambda x: Q({y for y in b if x in A and y in B}), P(A) * Q(B)) = L.expect_same(i2, q1, co)
    return joint_probI(hp, hq, j, i3)


@theorem(theory="product_probability")
def joint_prob_not(M: Set[Set[a]], P: Fn[Set[a], real], N: Set[Set[b]], Q: Fn[Set[b], real], R: Fn[a, b, bool], r: real):
    h = given(joint_prob(M, P, N, Q, R, r))
    show(joint_prob(M, P, N, Q, lambda x, y: ~R(x, y), 1 - r))
    h0 = L.joint_prob_def(h)
    hp = L.conjD1(h0)
    hq = L.conjD1(L.conjD2(h0))
    j = L.conjD1(L.conjD2(L.conjD2(h0)))
    e = L.conjD2(L.conjD2(L.conjD2(h0)))
    t1 = L.conjD1(tonelli_event(hq, j))
    for x in a:
        s: {y for y in b if R(x, y)} in N = t1
        c0: Q({y for y in b if ~R(x, y)}) == 1 - Q({y for y in b if R(x, y)}) = L.prob_one_not(hq, s)
        c1: 1 - Q({y for y in b if R(x, y)}) == Q({y for y in b if ~R(x, y)}) = linarith(c0)
    one: has_expect(M, P, lambda x: real(1), 1) = L.expect_const(hp)
    u: has_expect(M, P, lambda x: real(1) - Q({y for y in b if R(x, y)}), 1 - r) = L.expect_sub(one, e)
    v: has_expect(M, P, lambda x: Q({y for y in b if ~R(x, y)}), 1 - r) = L.expect_same(u, c1, L.eq_refl(x=1 - r))
    return joint_probI(hp, hq, joint_event_not(j), v)


@theorem(theory="product_probability")
def joint_prob_union(M: Set[Set[a]], P: Fn[Set[a], real], N: Set[Set[b]], Q: Fn[Set[b], real], S: Fn[nat, a, b, bool], r: Fn[nat, real]):
    "The product probability is countably additive."
    h, d = given(all(joint_prob(M, P, N, Q, S(n), r(n)) for n in nat), all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat))
    show(any(joint_prob(M, P, N, Q, lambda x, y: any(S(n, x, y) for n in nat), z) and seq_lim(psum(r), z) for z in real))
    h0: joint_prob(M, P, N, Q, S(0), r(0)) = h
    h1 = L.joint_prob_def(h0)
    hp = L.conjD1(h1)
    hq = L.conjD1(L.conjD2(h1))
    for n in nat:
        hn: joint_prob(M, P, N, Q, S(n), r(n)) = h
        j: joint_event(M, N, S(n)) = L.conjD1(L.conjD2(L.conjD2(L.joint_prob_def(hn))))
    for n in nat:
        hn: joint_prob(M, P, N, Q, S(n), r(n)) = h
        e = L.conjD2(L.conjD2(L.conjD2(L.joint_prob_def(hn))))
    for n in nat:
        jn: joint_event(M, N, S(n)) = j
        t1 = L.conjD1(tonelli_event(hq, jn))
        for x in a:
            s: {y for y in b if S(n, x, y)} in N = t1
    z, hz = choose(expect_slices_union(hp, hq, s, e, d))
    u: joint_event(M, N, lambda x, y: any(S(n, x, y) for n in nat)) = joint_event_union(j)
    v = joint_probI(hp, hq, u, L.conjD1(hz))
    c = L.conjI(v, L.conjD2(hz))
    return by(c, witness=z)


@theorem(theory="product_probability")
def joint_prob_only(M: Set[Set[a]], P: Fn[Set[a], real], N: Set[Set[b]], Q: Fn[Set[b], real], V: Fn[Fn[a, b, bool], real], R: Fn[a, b, bool], r: real):
    "Only the product probability has the value ``P A * Q B`` on every rectangle."
    h, g, c, u = given(joint_prob(M, P, N, Q, R, r), all(all(implies(A in M, implies(B in N, V(lambda x, y: x in A and y in B) == P(A) * Q(B))) for B in right_sets) for A in left_sets),
                       all(implies(joint_event(M, N, S), V(lambda x, y: ~S(x, y)) == 1 - V(S)) for S in relations),
                       all(implies(all(joint_event(M, N, S(n)) for n in nat) and all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat),
                                   seq_lim(psum(lambda n: V(S(n))), V(lambda x, y: any(S(n, x, y) for n in nat)))) for S in relation_sequences))
    show(V(R) == r)
    h0 = L.joint_prob_def(h)
    hp = L.conjD1(h0)
    hq = L.conjD1(L.conjD2(h0))
    j = L.conjD1(L.conjD2(L.conjD2(h0)))

    def K(R: Fn[a, b, bool]):
        return joint_prob(M, P, N, Q, R, V(R))

    for A in left_sets:
        for B in right_sets:
            if A in M and B in N:
                ab: A in M and B in N
                am = L.conjD1(ab)
                bn = L.conjD2(ab)
                p1: joint_prob(M, P, N, Q, lambda x, y: x in A and y in B, P(A) * Q(B)) = joint_prob_rectangle(hp, hq, am, bn)
                v: V(lambda x, y: x in A and y in B) == P(A) * Q(B) = by(g, am, bn)
                rect: joint_prob(M, P, N, Q, lambda x, y: x in A and y in B, V(lambda x, y: x in A and y in B)) = by(v, p1)
            rect: implies(A in M, implies(B in N, K(lambda x, y: x in A and y in B))) = by(auto, rect)
    for S in relations:
        if K(S):
            k: joint_prob(M, P, N, Q, S, V(S))
            js: joint_event(M, N, S) = L.conjD1(L.conjD2(L.conjD2(L.joint_prob_def(k))))
            v: V(lambda x, y: ~S(x, y)) == 1 - V(S) = by(c, js)
            p1: joint_prob(M, P, N, Q, lambda x, y: ~S(x, y), 1 - V(S)) = joint_prob_not(k)
            p2: joint_prob(M, P, N, Q, lambda x, y: ~S(x, y), V(lambda x, y: ~S(x, y))) = by(v, p1)
            two: K(lambda x, y: ~S(x, y)) = by(auto, p2)
    for S in relation_sequences:
        if all(K(S(n)) for n in nat) and all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat):
            k: all(K(S(n)) for n in nat) and all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat)
            ka: all(joint_prob(M, P, N, Q, S(n), V(S(n))) for n in nat) = L.conjD1(k)
            kd = L.conjD2(k)
            for n in nat:
                kn: joint_prob(M, P, N, Q, S(n), V(S(n))) = ka
                js: joint_event(M, N, S(n)) = L.conjD1(L.conjD2(L.conjD2(L.joint_prob_def(kn))))
            q0 = L.conjI(js, kd)
            q1: seq_lim(psum(lambda n: V(S(n))), V(lambda x, y: any(S(n, x, y) for n in nat))) = by(u, q0)
            z, hz = choose(joint_prob_union(ka, kd, r=lambda n: V(S(n))))
            q2 = L.conjD2(hz)
            v: z == V(lambda x, y: any(S(n, x, y) for n in nat)) = L.seq_lim_unique(q2, q1)
            p1 = L.conjD1(hz)
            p2: joint_prob(M, P, N, Q, lambda x, y: any(S(n, x, y) for n in nat), V(lambda x, y: any(S(n, x, y) for n in nat))) = by(v, p1)
            three: K(lambda x, y: any(S(n, x, y) for n in nat)) = by(auto, p2)
    f: K(R) = joint_induct(j, rect, two, three, K=K)
    f1: joint_prob(M, P, N, Q, R, V(R)) = by(auto, f)
    return joint_prob_unique(f1, h)


# Approximation by layers, and integrals of functions of two variables.

@theorem(theory="product_probability")
def step_sum(y: real, d: real, N: nat):
    "The steps of height ``d`` below ``y`` add up to ``y``, up to ``d``."
    h, p = given(0 <= y, 0 < d)
    show((implies(real(N) * d < y, psum(lambda i: d if real(i) * d < y else 0, N) == real(N) * d))
         and implies(y <= real(N) * d, y <= psum(lambda i: d if real(i) * d < y else 0, N) and psum(lambda i: d if real(i) * d < y else 0, N) <= y + d))
    match N:
        case 0:
            z: psum(lambda i: d if real(i) * d < y else 0, 0) == 0 = L.psum_def_1
            z1: real(nat(0)) * d == 0 * d == 0 = by(L.real_zero_def, ring)
            one: psum(lambda i: d if real(i) * d < y else 0, 0) == real(nat(0)) * d = linarith(z, z1)
            o1: implies(real(nat(0)) * d < y, psum(lambda i: d if real(i) * d < y else 0, 0) == real(nat(0)) * d) = by(auto, one)
            if y <= real(nat(0)) * d:
                u: y <= real(nat(0)) * d
                a1: y <= psum(lambda i: d if real(i) * d < y else 0, 0) = linarith(u, z, z1)
                a2: psum(lambda i: d if real(i) * d < y else 0, 0) <= y + d = linarith(z, h, p)
                o2 = L.conjI(a1, a2)
            r = L.conjI(o1, o2)
        case Suc(k):
            ih: (implies(real(k) * d < y, psum(lambda i: d if real(i) * d < y else 0, k) == real(k) * d)) and implies(y <= real(k) * d, y <= psum(lambda i: d if real(i) * d < y else 0, k) and psum(lambda i: d if real(i) * d < y else 0, k) <= y + d) = step_sum(y, d, k)
            i1 = L.conjD1(ih)
            i2 = L.conjD2(ih)
            sk: Suc(k) == k + 1 = linarith
            rk: real(Suc(k)) * d == real(k + 1) * d == (real(k) + real(nat(1))) * d == (real(k) + 1) * d == real(k) * d + d = by(sk, L.real_of_nat_add, L.real_one_def, ring)
            s: psum(lambda i: d if real(i) * d < y else 0, Suc(k)) == psum(lambda i: d if real(i) * d < y else 0, k) + (d if real(k) * d < y else 0) = L.psum_def_2
            if real(k) * d < y:
                c: real(k) * d < y
                v: (d if real(k) * d < y else real(0)) == d = L.if_P(c)
                e: psum(lambda i: d if real(i) * d < y else 0, k) == real(k) * d = by(i1, c)
                t: psum(lambda i: d if real(i) * d < y else 0, Suc(k)) == real(Suc(k)) * d = linarith(s, v, e, rk)
                o1: implies(real(Suc(k)) * d < y, psum(lambda i: d if real(i) * d < y else 0, Suc(k)) == real(Suc(k)) * d) = by(auto, t)
                if y <= real(Suc(k)) * d:
                    u: y <= real(Suc(k)) * d
                    a1: y <= psum(lambda i: d if real(i) * d < y else 0, Suc(k)) = linarith(u, t)
                    a2: psum(lambda i: d if real(i) * d < y else 0, Suc(k)) <= y + d = linarith(t, rk, c)
                    o2 = L.conjI(a1, a2)
                r = L.conjI(o1, o2)
            else:
                c: ~(real(k) * d < y)
                c1: y <= real(k) * d = arith(c)
                v: (d if real(k) * d < y else real(0)) == 0 = L.if_not_P(c)
                e: y <= psum(lambda i: d if real(i) * d < y else 0, k) and psum(lambda i: d if real(i) * d < y else 0, k) <= y + d = by(i2, c1)
                e1 = L.conjD1(e)
                e2 = L.conjD2(e)
                a1: y <= psum(lambda i: d if real(i) * d < y else 0, Suc(k)) = linarith(e1, s, v)
                a2: psum(lambda i: d if real(i) * d < y else 0, Suc(k)) <= y + d = linarith(e2, s, v)
                a3 = L.conjI(a1, a2)
                o2: implies(y <= real(Suc(k)) * d, y <= psum(lambda i: d if real(i) * d < y else 0, Suc(k)) and psum(lambda i: d if real(i) * d < y else 0, Suc(k)) <= y + d) = by(auto, a3)
                if real(Suc(k)) * d < y:
                    u: real(Suc(k)) * d < y
                    bad: False = linarith(u, rk, c1, p)
                    o1: psum(lambda i: d if real(i) * d < y else 0, Suc(k)) == real(Suc(k)) * d = auto
                r = L.conjI(o1, o2)
            r: (implies(real(Suc(k)) * d < y, psum(lambda i: d if real(i) * d < y else 0, Suc(k)) == real(Suc(k)) * d)) and implies(y <= real(Suc(k)) * d, y <= psum(lambda i: d if real(i) * d < y else 0, Suc(k)) and psum(lambda i: d if real(i) * d < y else 0, Suc(k)) <= y + d) = auto


@theorem(theory="product_probability")
def step_expect(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], d: real, n: nat):
    hp, x = given(prob_space(M, P), random_var(M, X))
    show(has_expect(M, P, lambda w: psum(lambda i: d if real(i) * d < X(w) else 0, n), psum(lambda i: d * P({w for w in a if real(i) * d < X(w)}), n)))
    sg = L.prob_space_sigma(hp)
    for i in nat:
        m: {w for w in a if real(i) * d < X(w)} in M = L.rv_gt(sg, x)
        e: has_expect(M, P, lambda w: real(1) if w in {w for w in a if real(i) * d < X(w)} else real(0), P({w for w in a if real(i) * d < X(w)})) = L.expect_indicator(hp, m)
        s: has_expect(M, P, lambda w: d * (real(1) if w in {w for w in a if real(i) * d < X(w)} else real(0)), d * P({w for w in a if real(i) * d < X(w)})) = L.expect_scale(e)
        for w in a:
            mw: (w in {w for w in a if real(i) * d < X(w)}) == (real(i) * d < X(w)) = L.member_collect
            if real(i) * d < X(w):
                c: real(i) * d < X(w)
                c1: w in {w for w in a if real(i) * d < X(w)} = by(auto, mw, c)
                v: (real(1) if w in {w for w in a if real(i) * d < X(w)} else real(0)) == 1 = L.if_P(c1)
                v1: (d if real(i) * d < X(w) else real(0)) == d = L.if_P(c)
                v2: d * (real(1) if w in {w for w in a if real(i) * d < X(w)} else real(0)) == d * 1 == d = by(v, ring)
                q: d * (real(1) if w in {w for w in a if real(i) * d < X(w)} else real(0)) == (d if real(i) * d < X(w) else 0) = linarith(v1, v2)
            else:
                c: ~(real(i) * d < X(w))
                c1: ~(w in {w for w in a if real(i) * d < X(w)}) = by(auto, mw, c)
                v: (real(1) if w in {w for w in a if real(i) * d < X(w)} else real(0)) == 0 = L.if_not_P(c1)
                v1: (d if real(i) * d < X(w) else real(0)) == 0 = L.if_not_P(c)
                v2: d * (real(1) if w in {w for w in a if real(i) * d < X(w)} else real(0)) == d * 0 == 0 = by(v, ring)
                q: d * (real(1) if w in {w for w in a if real(i) * d < X(w)} else real(0)) == (d if real(i) * d < X(w) else 0) = linarith(v1, v2)
            q1: d * (real(1) if w in {w for w in a if real(i) * d < X(w)} else real(0)) == (d if real(i) * d < X(w) else 0) = auto
        t: has_expect(M, P, lambda w: d if real(i) * d < X(w) else 0, d * P({w for w in a if real(i) * d < X(w)})) = L.expect_same(s, q1, L.eq_refl(x=d * P({w for w in a if real(i) * d < X(w)})))

    def Y(i: nat, w: a):
        return d if real(i) * d < X(w) else real(0)

    def r(i: nat):
        return d * P({w for w in a if real(i) * d < X(w)})

    return L.expect_psum(hp, t, X=Y, p=r)


@theorem(theory="product_probability")
def layer_cake(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], p: real, d: real, n: nat):
    "The expectation is the sum of the probabilities of the layers, up to the height of a layer."
    x, x0, xn, dp = given(has_expect(M, P, X, p), all(0 <= X(w) for w in a), all(X(w) <= real(n) * d for w in a), 0 < d)
    show(p <= psum(lambda i: d * P({w for w in a if real(i) * d < X(w)}), n) and psum(lambda i: d * P({w for w in a if real(i) * d < X(w)}), n) <= p + d)
    hp = L.expect_space(x)
    e: has_expect(M, P, lambda w: psum(lambda i: d if real(i) * d < X(w) else 0, n), psum(lambda i: d * P({w for w in a if real(i) * d < X(w)}), n)) = step_expect(hp, L.expect_rv(x))
    for w in a:
        x1: 0 <= X(w) = x0
        x2: X(w) <= real(n) * d = xn
        s: (implies(real(n) * d < X(w), psum(lambda i: d if real(i) * d < X(w) else 0, n) == real(n) * d)) and implies(X(w) <= real(n) * d, X(w) <= psum(lambda i: d if real(i) * d < X(w) else 0, n) and psum(lambda i: d if real(i) * d < X(w) else 0, n) <= X(w) + d) = step_sum(x1, dp)
        s2 = L.conjD2(s)
        t: X(w) <= psum(lambda i: d if real(i) * d < X(w) else 0, n) and psum(lambda i: d if real(i) * d < X(w) else 0, n) <= X(w) + d = by(s2, x2)
    for w in a:
        tw: X(w) <= psum(lambda i: d if real(i) * d < X(w) else 0, n) and psum(lambda i: d if real(i) * d < X(w) else 0, n) <= X(w) + d = t
        t1: X(w) <= psum(lambda i: d if real(i) * d < X(w) else 0, n) = L.conjD1(tw)
    for w in a:
        tw: X(w) <= psum(lambda i: d if real(i) * d < X(w) else 0, n) and psum(lambda i: d if real(i) * d < X(w) else 0, n) <= X(w) + d = t
        t2: psum(lambda i: d if real(i) * d < X(w) else 0, n) <= X(w) + d = L.conjD2(tw)
    c: has_expect(M, P, lambda w: d, d) = L.expect_const(hp)
    f: has_expect(M, P, lambda w: X(w) + d, p + d) = L.expect_add(x, c)
    r1: p <= psum(lambda i: d * P({w for w in a if real(i) * d < X(w)}), n) = L.expect_mono(x, e, t1)
    r2: psum(lambda i: d * P({w for w in a if real(i) * d < X(w)}), n) <= p + d = L.expect_mono(e, f, t2)
    return L.conjI(r1, r2)


@theorem(theory="product_probability")
def grid(B: real, k: nat):
    "A multiple of ``1 / (k + 1)`` above ``B``."
    show(any(B <= real(n) * (real(1) / (real(k) + 1)) for n in nat))
    m, hm = choose(L.real_arch_simple(x=B))
    k0: 0 <= real(k) = L.real_pos
    nz: ~(real(k) + 1 == 0) = by(arith, k0)
    q: real(1) / (real(k) + 1) * (real(k) + 1) == 1 = L.real_div_rmul(nz)
    e1: real(m * (k + 1)) == real(m) * real(k + 1) = L.real_of_nat_mul
    e2: real(k + 1) == real(k) + real(nat(1)) == real(k) + 1 = by(L.real_of_nat_add, L.real_one_def)
    e3: real(m * (k + 1)) == real(m) * real(k + 1) == real(m) * (real(k) + 1) = by(e1, e2)
    e4: real(m) * (real(k) + 1) * (real(1) / (real(k) + 1)) == real(m) * (real(1) / (real(k) + 1) * (real(k) + 1)) = ring
    e5: real(m) * (real(1) / (real(k) + 1) * (real(k) + 1)) == real(m) * 1 == real(m) = by(q, ring)
    e6: real(m) * (real(k) + 1) * (real(1) / (real(k) + 1)) == real(m) = linarith(e4, e5)
    e: real(m * (k + 1)) * (real(1) / (real(k) + 1)) == real(m) * (real(k) + 1) * (real(1) / (real(k) + 1)) == real(m) = by(e3, e6)
    r: B <= real(m * (k + 1)) * (real(1) / (real(k) + 1)) = linarith(e, hm)
    return by(r, witness=m * (k + 1))


@theorem(theory="product_probability")
def joint_level(M: Set[Set[a]], N: Set[Set[b]], f: Fn[a, b, real], c: real):
    j = given(all(joint_event(M, N, lambda x, y: f(x, y) <= r) for r in real))
    show(joint_event(M, N, lambda x, y: c < f(x, y)))
    j1: joint_event(M, N, lambda x, y: f(x, y) <= c) = j
    j2: joint_event(M, N, lambda x, y: ~(f(x, y) <= c)) = joint_event_not(j1)
    for x in a:
        for y in b:
            i: ~(f(x, y) <= c) == (c < f(x, y)) = by(auto, L.real_not_leq(x=f(x, y), y=c))

    def J(R: Fn[a, b, bool]):
        return joint_event(M, N, R)

    return class_same(j2, i, K=J)


@theorem(theory="product_probability")
def slices_rv(N: Set[Set[b]], Q: Fn[Set[b], real], M: Set[Set[a]], f: Fn[a, b, real], x: a):
    h, j = given(prob_space(N, Q), all(joint_event(M, N, lambda x, y: f(x, y) <= r) for r in real))
    show(random_var(N, f(x)))
    for r in real:
        jr: joint_event(M, N, lambda x, y: f(x, y) <= r) = j
        t = L.conjD1(tonelli_event(h, jr))
        m: {y for y in b if f(x, y) <= r} in N = t
    return L.random_var_def


@theorem(theory="product_probability")
def layer_limit(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], p: real, n: Fn[nat, nat], K: real):
    "The expectation as a limit of sums over layers of height ``1 / (k + 1)``."
    x, x0, xk, g = given(has_expect(M, P, X, p), all(0 <= X(w) for w in a), all(X(w) <= K for w in a), all(K <= real(n(k)) * (real(1) / (real(k) + 1)) for k in nat))
    show(seq_lim(lambda k: psum(lambda i: real(1) / (real(k) + 1) * P({w for w in a if real(i) * (real(1) / (real(k) + 1)) < X(w)}), n(k)), p))
    for k in nat:
        d: 0 < real(1) / (real(k) + 1) = L.small_inverse_pos
        gk: K <= real(n(k)) * (real(1) / (real(k) + 1)) = g
        for w in a:
            u1: X(w) <= K = xk
            u: X(w) <= real(n(k)) * (real(1) / (real(k) + 1)) = linarith(u1, gk)
        lc: p <= psum(lambda i: real(1) / (real(k) + 1) * P({w for w in a if real(i) * (real(1) / (real(k) + 1)) < X(w)}), n(k)) and psum(lambda i: real(1) / (real(k) + 1) * P({w for w in a if real(i) * (real(1) / (real(k) + 1)) < X(w)}), n(k)) <= p + real(1) / (real(k) + 1) = layer_cake(x, x0, u, d)
    for e in real:
        if 0 < e:
            pos: 0 < e
            N, sm = choose(L.small_inverse(pos))
            for k in nat:
                if N <= k:
                    s1: real(1) / (real(k) + 1) < e = sm
                    l: p <= psum(lambda i: real(1) / (real(k) + 1) * P({w for w in a if real(i) * (real(1) / (real(k) + 1)) < X(w)}), n(k)) and psum(lambda i: real(1) / (real(k) + 1) * P({w for w in a if real(i) * (real(1) / (real(k) + 1)) < X(w)}), n(k)) <= p + real(1) / (real(k) + 1) = lc
                    l1 = L.conjD1(l)
                    l2 = L.conjD2(l)
                    r: abs(psum(lambda i: real(1) / (real(k) + 1) * P({w for w in a if real(i) * (real(1) / (real(k) + 1)) < X(w)}), n(k)) - p) < e = by(arith, s1, l1, l2)
            _: any(all(implies(N <= k, abs(psum(lambda i: real(1) / (real(k) + 1) * P({w for w in a if real(i) * (real(1) / (real(k) + 1)) < X(w)}), n(k)) - p) < e) for k in nat) for N in nat) = by(r, witness=N)
    return L.seq_lim_def


@theorem(theory="product_probability")
def tonelli_bounded(M: Set[Set[a]], P: Fn[Set[a], real], N: Set[Set[b]], Q: Fn[Set[b], real], f: Fn[a, b, real], K: real):
    "A bounded nonnegative function that is measurable on the product: its slices have expectations, and these are a random variable."
    hq, s, j, f0, fk = given(prob_space(N, Q), sigma_algebra(M), all(joint_event(M, N, lambda x, y: f(x, y) <= r) for r in real),
                             all(all(0 <= f(x, y) for y in b) for x in a), all(all(f(x, y) <= K for y in b) for x in a))
    show(any(random_var(M, G) and all(has_expect(N, Q, f(x), G(x)) for x in a) for G in variables))
    for x in a:
        r1: random_var(N, f(x)) = slices_rv(hq, j)
        for y in b:
            f1: 0 <= f(x, y) = f0
            f2: f(x, y) <= K = fk
            f3: -K <= f(x, y) = linarith(f1, f2)
        ex: any(has_expect(N, Q, f(x), z) for z in real) = L.expect_bounded(hq, r1, f3, f2)
    gs: any(all(has_expect(N, Q, f(x), G(x)) for x in a) for G in variables) = by(L.skolem_thm, ex)
    G, hg = choose(gs)
    for k in nat:
        gr: any(K <= real(n) * (real(1) / (real(k) + 1)) for n in nat) = grid
    ns: any(all(K <= real(n(k)) * (real(1) / (real(k) + 1)) for k in nat) for n in indices) = by(L.skolem_thm, gr)
    n, hn = choose(ns)
    for k in nat:
        for i in nat:
            jl: joint_event(M, N, lambda x, y: real(i) * (real(1) / (real(k) + 1)) < f(x, y)) = joint_level(j)
            t = L.conjD2(tonelli_event(hq, jl))
            t1: random_var(M, lambda x: real(1) / (real(k) + 1) * Q({y for y in b if real(i) * (real(1) / (real(k) + 1)) < f(x, y)})) = L.rv_scale(s, t)
        t2: random_var(M, lambda x: psum(lambda i: real(1) / (real(k) + 1) * Q({y for y in b if real(i) * (real(1) / (real(k) + 1)) < f(x, y)}), n(k))) = L.rv_psum(s, t1)
    for x in a:
        e: has_expect(N, Q, f(x), G(x)) = hg
        for y in b:
            f1: 0 <= f(x, y) = f0
        for y in b:
            f2: f(x, y) <= K = fk
        l: seq_lim(lambda k: psum(lambda i: real(1) / (real(k) + 1) * Q({y for y in b if real(i) * (real(1) / (real(k) + 1)) < f(x, y)}), n(k)), G(x)) = layer_limit(e, f1, f2, hn)

    def H(k: nat, x: a):
        return psum(lambda i: real(1) / (real(k) + 1) * Q({y for y in b if real(i) * (real(1) / (real(k) + 1)) < f(x, y)}), n(k))

    gm: random_var(M, G) = L.rv_limit(s, t2, l, X=H)
    c = L.conjI(gm, hg)
    return by(c, witness=G)


@theorem(theory="product_probability")
def tonelli_layers(M: Set[Set[a]], P: Fn[Set[a], real], N: Set[Set[b]], Q: Fn[Set[b], real], f: Fn[a, b, real], G: Fn[a, real], g: real, d: real, n: nat, r: Fn[nat, real]):
    "The iterated expectation is within ``d`` of a sum of product probabilities."
    e, eg, f0, fn, dp, jr = given(all(has_expect(N, Q, f(x), G(x)) for x in a), has_expect(M, P, G, g), all(all(0 <= f(x, y) for y in b) for x in a),
                                  all(all(f(x, y) <= real(n) * d for y in b) for x in a), 0 < d, all(has_expect(M, P, lambda x: Q({y for y in b if real(i) * d < f(x, y)}), r(i)) for i in nat))
    show(g <= psum(lambda i: d * r(i), n) and psum(lambda i: d * r(i), n) <= g + d)
    hp = L.expect_space(eg)
    for i in nat:
        ji: has_expect(M, P, lambda x: Q({y for y in b if real(i) * d < f(x, y)}), r(i)) = jr
        s: has_expect(M, P, lambda x: d * Q({y for y in b if real(i) * d < f(x, y)}), d * r(i)) = L.expect_scale(ji)

    def Y(i: nat, x: a):
        return d * Q({y for y in b if real(i) * d < f(x, y)})

    def q(i: nat):
        return d * r(i)

    t: has_expect(M, P, lambda x: psum(lambda i: d * Q({y for y in b if real(i) * d < f(x, y)}), n), psum(lambda i: d * r(i), n)) = L.expect_psum(hp, s, X=Y, p=q)
    for x in a:
        ex: has_expect(N, Q, f(x), G(x)) = e
        for y in b:
            f1: 0 <= f(x, y) = f0
        for y in b:
            f2: f(x, y) <= real(n) * d = fn
        lc = layer_cake(ex, f1, f2, dp)
        l1: G(x) <= psum(lambda i: d * Q({y for y in b if real(i) * d < f(x, y)}), n) = L.conjD1(lc)
    for x in a:
        ex: has_expect(N, Q, f(x), G(x)) = e
        for y in b:
            f1: 0 <= f(x, y) = f0
        for y in b:
            f2: f(x, y) <= real(n) * d = fn
        lc = layer_cake(ex, f1, f2, dp)
        l2: psum(lambda i: d * Q({y for y in b if real(i) * d < f(x, y)}), n) <= G(x) + d = L.conjD2(lc)
    c: has_expect(M, P, lambda x: d, d) = L.expect_const(hp)
    u: has_expect(M, P, lambda x: G(x) + d, g + d) = L.expect_add(eg, c)
    r1: g <= psum(lambda i: d * r(i), n) = L.expect_mono(eg, t, l1)
    r2: psum(lambda i: d * r(i), n) <= g + d = L.expect_mono(t, u, l2)
    return L.conjI(r1, r2)


@theorem(theory="product_probability")
def fubini_bounded(M: Set[Set[a]], P: Fn[Set[a], real], N: Set[Set[b]], Q: Fn[Set[b], real], f: Fn[a, b, real], K: real):
    "Fubini for bounded nonnegative functions, with the existence of all the expectations."
    hp, hq, j, f0, fk = given(prob_space(M, P), prob_space(N, Q), all(joint_event(M, N, lambda x, y: f(x, y) <= r) for r in real),
                              all(all(0 <= f(x, y) for y in b) for x in a), all(all(f(x, y) <= K for y in b) for x in a))
    show(any(any(any(all(has_expect(N, Q, f(x), G(x)) for x in a) and (all(has_expect(M, P, lambda x: f(x, y), H(y)) for y in b)
             and (has_expect(M, P, G, g) and has_expect(N, Q, H, g))) for g in real) for H in right_variables) for G in variables))
    sm = L.prob_space_sigma(hp)
    sn = L.prob_space_sigma(hq)
    for r in real:
        jr: joint_event(M, N, lambda x, y: f(x, y) <= r) = j
        jf: joint_event(N, M, lambda y, x: f(x, y) <= r) = joint_flip(jr)
    for y in b:
        for x in a:
            f3: 0 <= f(x, y) = f0
    for y in b:
        for x in a:
            f4: f(x, y) <= K = fk
    G, hg = choose(tonelli_bounded(hq, sm, j, f0, fk))
    H, hh = choose(tonelli_bounded(hp, sn, jf, f3, f4, f=lambda y, x: f(x, y)))
    g1 = L.conjD1(hg)
    g2 = L.conjD2(hg)
    h1 = L.conjD1(hh)
    h2: all(has_expect(M, P, lambda x: f(x, y), H(y)) for y in b) = L.conjD2(hh)
    kq: has_expect(N, Q, lambda y: K, K) = L.expect_const(hq)
    kp: has_expect(M, P, lambda x: K, K) = L.expect_const(hp)
    for x in a:
        e: has_expect(N, Q, f(x), G(x)) = g2
        for y in b:
            f1: 0 <= f(x, y) = f0
        for y in b:
            f2: f(x, y) <= K = fk
        u1: 0 <= G(x) = L.expect_nonneg(e, f1)
        u2: G(x) <= K = L.expect_mono(e, kq, f2)
        u3: -K <= G(x) = linarith(u1, u2)
        u4 = L.conjI(u2, u3)
    for x in a:
        u5: G(x) <= K and -K <= G(x) = u4
        u6: G(x) <= K = L.conjD1(u5)
    for x in a:
        u5: G(x) <= K and -K <= G(x) = u4
        u7: -K <= G(x) = L.conjD2(u5)
    for y in b:
        e: has_expect(M, P, lambda x: f(x, y), H(y)) = h2
        for x in a:
            f1: 0 <= f(x, y) = f0
        for x in a:
            f2: f(x, y) <= K = fk
        v1: 0 <= H(y) = L.expect_nonneg(e, f1)
        v2: H(y) <= K = L.expect_mono(e, kp, f2)
        v3: -K <= H(y) = linarith(v1, v2)
        v4 = L.conjI(v2, v3)
    for y in b:
        v5: H(y) <= K and -K <= H(y) = v4
        v6: H(y) <= K = L.conjD1(v5)
    for y in b:
        v5: H(y) <= K and -K <= H(y) = v4
        v7: -K <= H(y) = L.conjD2(v5)
    g, eg = choose(L.expect_bounded(hp, g1, u7, u6))
    h, eh = choose(L.expect_bounded(hq, h1, v7, v6))
    for k in nat:
        d = real(1) / (real(k) + 1)
        dp: 0 < real(1) / (real(k) + 1) = L.small_inverse_pos
        n, hn = choose(grid(B=K, k=k))
        for i in nat:
            jl: joint_event(M, N, lambda x, y: real(i) * (real(1) / (real(k) + 1)) < f(x, y)) = joint_level(j)
            sw: any(has_expect(M, P, lambda x: Q({y for y in b if real(i) * (real(1) / (real(k) + 1)) < f(x, y)}), z) and has_expect(N, Q, lambda y: P({x for x in a if real(i) * (real(1) / (real(k) + 1)) < f(x, y)}), z) for z in real) = joint_prob_swap(hp, hq, jl)
        rs: any(all(has_expect(M, P, lambda x: Q({y for y in b if real(i) * (real(1) / (real(k) + 1)) < f(x, y)}), r(i)) and has_expect(N, Q, lambda y: P({x for x in a if real(i) * (real(1) / (real(k) + 1)) < f(x, y)}), r(i)) for i in nat) for r in coefficients) = by(L.skolem_thm, sw)
        r, hr = choose(rs)
        for i in nat:
            ri: has_expect(M, P, lambda x: Q({y for y in b if real(i) * (real(1) / (real(k) + 1)) < f(x, y)}), r(i)) and has_expect(N, Q, lambda y: P({x for x in a if real(i) * (real(1) / (real(k) + 1)) < f(x, y)}), r(i)) = hr
            r1 = L.conjD1(ri)
        for i in nat:
            ri: has_expect(M, P, lambda x: Q({y for y in b if real(i) * (real(1) / (real(k) + 1)) < f(x, y)}), r(i)) and has_expect(N, Q, lambda y: P({x for x in a if real(i) * (real(1) / (real(k) + 1)) < f(x, y)}), r(i)) = hr
            r2 = L.conjD2(ri)
        for x in a:
            for y in b:
                f2: f(x, y) <= K = fk
                f5: f(x, y) <= real(n) * (real(1) / (real(k) + 1)) = linarith(f2, hn)
        for y in b:
            for x in a:
                f6: f(x, y) <= real(n) * (real(1) / (real(k) + 1)) = f5
        t1: g <= psum(lambda i: real(1) / (real(k) + 1) * r(i), n) and psum(lambda i: real(1) / (real(k) + 1) * r(i), n) <= g + real(1) / (real(k) + 1) = tonelli_layers(g2, eg, f0, f5, dp, r1)
        t2: h <= psum(lambda i: real(1) / (real(k) + 1) * r(i), n) and psum(lambda i: real(1) / (real(k) + 1) * r(i), n) <= h + real(1) / (real(k) + 1) = tonelli_layers(h2, eh, f3, f6, dp, r2, f=lambda y, x: f(x, y))
        a1 = L.conjD1(t1)
        a2 = L.conjD2(t1)
        a3 = L.conjD1(t2)
        a4 = L.conjD2(t2)
        near: abs(g - h) <= real(1) / (real(k) + 1) = by(arith, a1, a2, a3, a4)
    if 0 < abs(g - h):
        pos: 0 < abs(g - h)
        k, sm1 = choose(L.small_inverse(pos))
        s1: real(1) / (real(k) + 1) < abs(g - h) = sm1(k)
        s2: abs(g - h) <= real(1) / (real(k) + 1) = auto
        bad: False = linarith(s1, s2)
    no: ~(0 < abs(g - h)) = auto
    eq: h == g = by(arith, no)
    eh1: has_expect(N, Q, H, g) = by(eq, eh)
    c = L.conjI(g2, L.conjI(h2, L.conjI(eg, eh1)))
    c1: any(all(has_expect(N, Q, f(x), G(x)) for x in a) and (all(has_expect(M, P, lambda x: f(x, y), H(y)) for y in b) and (has_expect(M, P, G, g) and has_expect(N, Q, H, g))) for g in real) = by(c, witness=g)
    c2: any(any(all(has_expect(N, Q, f(x), G(x)) for x in a) and (all(has_expect(M, P, lambda x: f(x, y), H(y)) for y in b) and (has_expect(M, P, G, g) and has_expect(N, Q, H, g))) for g in real) for H in right_variables) = by(c1, witness=H)
    return by(c2, witness=G)


# Independent variables.


@theorem(theory="product_probability")
def event_of_in(X: Fn[a, real], A: Set[a], C: Set[Set[a]]):
    g, s, r = given(event_of(X, A), sigma_algebra(C), random_var(C, X))
    show(A in C)
    d: all(implies(sigma_algebra(C), implies(random_var(C, X), A in C)) for C in set_classes) = L.event_of_def(g)
    return by(d, s, r)


@theorem(theory="product_probability")
def event_of_le(X: Fn[a, real], c: real):
    show(event_of(X, {w for w in a if X(w) <= c}))
    for C in set_classes:
        if sigma_algebra(C):
            s: sigma_algebra(C)
            if random_var(C, X):
                r: random_var(C, X)
                m: {w for w in a if X(w) <= c} in C = L.rv_le(r)
        m: implies(sigma_algebra(C), implies(random_var(C, X), {w for w in a if X(w) <= c} in C)) = auto
    return L.event_of_def


@theorem(theory="product_probability")
def event_of_all(X: Fn[a, real]):
    show(event_of(X, {w for w in a if True}))
    for C in set_classes:
        if sigma_algebra(C):
            s: sigma_algebra(C)
            m: {w for w in a if True} in C = L.event_const(s)
        m: implies(sigma_algebra(C), implies(random_var(C, X), {w for w in a if True} in C)) = auto
    return L.event_of_def


@theorem(theory="product_probability")
def sigma_algebraI(C: Set[Set[a]]):
    u, n, v = given({w for w in a if True} in C, all(implies(A in C, {w for w in a if ~(w in A)} in C) for A in left_sets),
                    all(implies(all(S(n) in C for n in nat), {w for w in a if any(w in S(n) for n in nat)} in C) for S in event_sequences))
    show(sigma_algebra(C))
    for w in a:
        i: True == member(w, univ) = by(auto, L.member_univ(x=w))
    c0: {w for w in a if member(w, univ)} in C = L.event_same(u, i)
    c1 = L.event_set(c0)
    for A in left_sets:
        if A in C:
            h: A in C
            h1: {w for w in a if ~(w in A)} in C = by(n, h)
            for w in a:
                j1: (w in {w for w in a if ~(w in A)}) == ~(w in A) = L.member_collect
                j2: (w in diff(univ, A)) == (member(w, univ) and ~(w in A)) = L.member_diff
                j3: member(w, univ) = L.member_univ
                j: (w in {w for w in a if ~(w in A)}) == (w in diff(univ, A)) = by(auto, j1, j2, j3)
            c2: diff(univ, A) in C = L.event_eq(h1, j)
    c = L.conjI(c1, L.conjI(c2, v))
    return by(L.sigma_algebra_def, c)


@theorem(theory="product_probability")
def pi_lambda_step(G: Set[Set[a]], A: Set[a], G0: Set[a], C: Fn[Fn[a, a, bool], bool]):
    g0, g, q1, q2, q3 = given(G0 in G, all(implies(sigma_algebra(C), implies(all(implies(S in G, S in C) for S in left_sets), A in C)) for C in set_classes),
                              all(implies({x for x in a if S(x, x)} in G, C(S)) for S in self_relations), all(implies(C(S), C(lambda x, y: ~S(x, y))) for S in self_relations),
                              all(implies(all(C(S(k)) for k in nat), C(lambda x, y: any(S(k, x, y) for k in nat))) for S in self_sequences))
    show(C(lambda x, y: x in A))
    for B in left_sets:
        mb: (B in {B for B in left_sets if C(lambda x, y: x in B)}) == C(lambda x, y: x in B) = L.member_collect
    for S in left_sets:
        if S in G:
            h: S in G
            h1: {x for x in a if x in S} in G = L.event_member(h)
            q1s = q1(lambda x, y: x in S)
            h2: C(lambda x, y: x in S) = by(q1s, h1)
            sub: S in {B for B in left_sets if C(lambda x, y: x in B)} = by(auto, mb(S), h2)
    for S in left_sets:
        if S in {B for B in left_sets if C(lambda x, y: x in B)}:
            h: S in {B for B in left_sets if C(lambda x, y: x in B)}
            h1: C(lambda x, y: x in S) = by(auto, mb(S), h)
            q2s = q2(lambda x, y: x in S)
            h2: C(lambda x, y: ~(x in S)) = by(q2s, h1)
            for x in a:
                for y in a:
                    m1: (x in {w for w in a if ~(w in S)}) == ~(x in S) = L.member_collect
                    i: ~(x in S) == (x in {w for w in a if ~(w in S)}) = by(auto, m1)
            h3: C(lambda x, y: x in {w for w in a if ~(w in S)}) = class_same(h2, i)
            c2: {w for w in a if ~(w in S)} in {B for B in left_sets if C(lambda x, y: x in B)} = by(auto, mb({w for w in a if ~(w in S)}), h3)
    for S in event_sequences:
        if all(S(k) in {B for B in left_sets if C(lambda x, y: x in B)} for k in nat):
            h: all(S(k) in {B for B in left_sets if C(lambda x, y: x in B)} for k in nat)
            for k in nat:
                hk: S(k) in {B for B in left_sets if C(lambda x, y: x in B)} = h
                h1: C(lambda x, y: x in S(k)) = by(auto, mb(S(k)), hk)
            q3s = q3(lambda k, x, y: x in S(k))
            h2: C(lambda x, y: any(x in S(k) for k in nat)) = by(q3s, h1)
            for x in a:
                for y in a:
                    m1: (x in {w for w in a if any(w in S(k) for k in nat)}) == any(x in S(k) for k in nat) = L.member_collect
                    i: any(x in S(k) for k in nat) == (x in {w for w in a if any(w in S(k) for k in nat)}) = by(auto, m1)
            h3: C(lambda x, y: x in {w for w in a if any(w in S(k) for k in nat)}) = class_same(h2, i)
            c3: {w for w in a if any(w in S(k) for k in nat)} in {B for B in left_sets if C(lambda x, y: x in B)} = by(auto, mb({w for w in a if any(w in S(k) for k in nat)}), h3)
    s0: G0 in {B for B in left_sets if C(lambda x, y: x in B)} = by(sub, g0)
    s1: {w for w in a if ~(w in G0)} in {B for B in left_sets if C(lambda x, y: x in B)} = by(c2, s0)
    t0: C(lambda x, y: x in G0) = by(auto, mb(G0), s0)
    q2g = q2(lambda x, y: x in G0)
    t1: C(lambda x, y: ~(x in G0)) = by(q2g, t0)
    for k in nat:
        if k == 0:
            e: k == 0
            for x in a:
                for y in a:
                    i: (x in G0) == ((k == 0 and x in G0) or (~(k == 0) and ~(x in G0))) = by(auto, e)
            t2: C(lambda x, y: (k == 0 and x in G0) or (~(k == 0) and ~(x in G0))) = class_same(t0, i)
        else:
            e: ~(k == 0)
            for x in a:
                for y in a:
                    i: ~(x in G0) == ((k == 0 and x in G0) or (~(k == 0) and ~(x in G0))) = by(auto, e)
            t2: C(lambda x, y: (k == 0 and x in G0) or (~(k == 0) and ~(x in G0))) = class_same(t1, i)
        t3: C(lambda x, y: (k == 0 and x in G0) or (~(k == 0) and ~(x in G0))) = auto
    q3g = q3(lambda k, x, y: (k == 0 and x in G0) or (~(k == 0) and ~(x in G0)))
    t4: C(lambda x, y: any((k == 0 and x in G0) or (~(k == 0) and ~(x in G0)) for k in nat)) = by(q3g, t3)
    for x in a:
        for y in a:
            if x in G0:
                h: x in G0
                z0: nat(0) == nat(0) = L.eq_refl
                h1: (nat(0) == 0 and x in G0) or (~(nat(0) == 0) and ~(x in G0)) = by(auto, z0, h)
                h2: any((k == 0 and x in G0) or (~(k == 0) and ~(x in G0)) for k in nat) = by(h1, witness=0)
            else:
                h: ~(x in G0)
                z0: ~(nat(1) == 0) = L.one_nonzero
                h1: (nat(1) == 0 and x in G0) or (~(nat(1) == 0) and ~(x in G0)) = by(auto, z0, h)
                h2: any((k == 0 and x in G0) or (~(k == 0) and ~(x in G0)) for k in nat) = by(h1, witness=1)
            h3: any((k == 0 and x in G0) or (~(k == 0) and ~(x in G0)) for k in nat) = auto
            m1: (x in {w for w in a if True}) == True = L.member_collect
            i: any((k == 0 and x in G0) or (~(k == 0) and ~(x in G0)) for k in nat) == (x in {w for w in a if True}) = by(auto, m1, h3)
    t5: C(lambda x, y: x in {w for w in a if True}) = class_same(t4, i)
    c1: {w for w in a if True} in {B for B in left_sets if C(lambda x, y: x in B)} = by(auto, mb({w for w in a if True}), t5)
    sg: sigma_algebra({B for B in left_sets if C(lambda x, y: x in B)}) = sigma_algebraI(c1, c2, c3)
    fin: A in {B for B in left_sets if C(lambda x, y: x in B)} = by(g, sg, sub)
    return by(auto, mb(A), fin)


@theorem(theory="product_probability")
def pi_lambda_sets(G: Set[Set[a]], K: Set[Set[a]], A: Set[a], G0: Set[a]):
    "The pi-lambda theorem for sets."
    g0, gi, gk, z, n, u, g = given(G0 in G, all(all(implies(S in G and T in G, {w for w in a if w in S and w in T} in G) for T in left_sets) for S in left_sets),
                                   all(implies(S in G, S in K) for S in left_sets), {w for w in a if False} in K,
                                   all(implies(S in K, {w for w in a if ~(w in S)} in K) for S in left_sets),
                                   all(implies(all(S(n) in K for n in nat) and all(all(all(implies(w in S(m) and w in S(n), m == n) for w in a) for n in nat) for m in nat),
                                               {w for w in a if any(w in S(n) for n in nat)} in K) for S in event_sequences),
                                   all(implies(sigma_algebra(C), implies(all(implies(S in G, S in C) for S in left_sets), A in C)) for C in set_classes))
    show(A in K)

    def GR(R: Fn[a, a, bool]):
        return {x for x in a if R(x, x)} in G

    def KR(R: Fn[a, a, bool]):
        return {x for x in a if R(x, x)} in K

    for S in self_relations:
        for T in self_relations:
            if {x for x in a if S(x, x)} in G and {x for x in a if T(x, x)} in G:
                h: {x for x in a if S(x, x)} in G and {x for x in a if T(x, x)} in G
                h1: {w for w in a if w in {x for x in a if S(x, x)} and w in {x for x in a if T(x, x)}} in G = by(gi, h)
                for w in a:
                    m1: (w in {x for x in a if S(x, x)}) == S(w, w) = L.member_collect
                    m2: (w in {x for x in a if T(x, x)}) == T(w, w) = L.member_collect
                    m3: (w in {x for x in a if S(x, x)} and w in {x for x in a if T(x, x)}) == (S(w, w) and T(w, w)) = by(auto, m1, m2)
                p1: {x for x in a if S(x, x) and T(x, x)} in G = L.event_same(h1, m3)
    for S in self_relations:
        if {x for x in a if S(x, x)} in G:
            h: {x for x in a if S(x, x)} in G
            k1: {x for x in a if S(x, x)} in K = by(gk, h)
    for S in self_relations:
        if {x for x in a if S(x, x)} in K:
            h: {x for x in a if S(x, x)} in K
            h1: {w for w in a if ~(w in {x for x in a if S(x, x)})} in K = by(n, h)
            for w in a:
                m1: (w in {x for x in a if S(x, x)}) == S(w, w) = L.member_collect
                m3: ~(w in {x for x in a if S(x, x)}) == ~S(w, w) = by(auto, m1)
            k2: {x for x in a if ~S(x, x)} in K = L.event_same(h1, m3)
    for S in self_sequences:
        if all({x for x in a if S(k, x, x)} in K for k in nat) and all(all(all(all(implies(S(m, x, y) and S(k, x, y), m == k) for y in a) for x in a) for k in nat) for m in nat):
            h: all({x for x in a if S(k, x, x)} in K for k in nat) and all(all(all(all(implies(S(m, x, y) and S(k, x, y), m == k) for y in a) for x in a) for k in nat) for m in nat)
            h1 = L.conjD1(h)
            h2 = L.conjD2(h)
            for m in nat:
                for k in nat:
                    for w in a:
                        m1: (w in {x for x in a if S(m, x, x)}) == S(m, w, w) = L.member_collect
                        m2: (w in {x for x in a if S(k, x, x)}) == S(k, w, w) = L.member_collect
                        if w in {x for x in a if S(m, x, x)} and w in {x for x in a if S(k, x, x)}:
                            t: w in {x for x in a if S(m, x, x)} and w in {x for x in a if S(k, x, x)}
                            t1: S(m, w, w) and S(k, w, w) = by(auto, m1, m2, t)
                            t2: m == k = by(h2, t1)
            h3 = L.conjI(h1, t2)
            uu = u(lambda k: {x for x in a if S(k, x, x)})
            h4: {w for w in a if any(w in {x for x in a if S(k, x, x)} for k in nat)} in K = by(uu, h3)
            for w in a:
                for k in nat:
                    m2: (w in {x for x in a if S(k, x, x)}) == S(k, w, w) = L.member_collect
                if any(w in {x for x in a if S(k, x, x)} for k in nat):
                    e: any(w in {x for x in a if S(k, x, x)} for k in nat)
                    k, e1 = choose(e)
                    e2: S(k, w, w) = by(auto, m2(k), e1)
                    e3: any(S(k, w, w) for k in nat) = by(e2, witness=k)
                if any(S(k, w, w) for k in nat):
                    e: any(S(k, w, w) for k in nat)
                    k, e1 = choose(e)
                    e2: w in {x for x in a if S(k, x, x)} = by(auto, m2(k), e1)
                    e4: any(w in {x for x in a if S(k, x, x)} for k in nat) = by(e2, witness=k)
                m3: any(w in {x for x in a if S(k, x, x)} for k in nat) == any(S(k, w, w) for k in nat) = L.iffI
            k3: {x for x in a if any(S(k, x, x) for k in nat)} in K = L.event_same(h4, m3)
    c = L.conjI(k1, L.conjI(z, L.conjI(k2, k3)))
    lc: lambda_class(lambda R: GR(R), lambda R: KR(R)) = by(L.lambda_class_def, c)
    for C in self_classes:
        if all(implies({x for x in a if S(x, x)} in G, C(S)) for S in self_relations):
            q1: all(implies({x for x in a if S(x, x)} in G, C(S)) for S in self_relations)
            if all(implies(C(S), C(lambda x, y: ~S(x, y))) for S in self_relations):
                q2: all(implies(C(S), C(lambda x, y: ~S(x, y))) for S in self_relations)
                if all(implies(all(C(S(k)) for k in nat), C(lambda x, y: any(S(k, x, y) for k in nat))) for S in self_sequences):
                    q3: all(implies(all(C(S(k)) for k in nat), C(lambda x, y: any(S(k, x, y) for k in nat))) for S in self_sequences)
                    r: C(lambda x, y: x in A) = pi_lambda_step(g0, g, q1, q2, q3)
        r: implies(all(implies({x for x in a if S(x, x)} in G, C(S)) for S in self_relations), implies(all(implies(C(S), C(lambda x, y: ~S(x, y))) for S in self_relations), implies(all(implies(all(C(S(k)) for k in nat), C(lambda x, y: any(S(k, x, y) for k in nat))) for S in self_sequences), C(lambda x, y: x in A)))) = auto

    def member_of(x: a, y: a):
        return x in A

    f: {x for x in a if x in A} in K = pi_lambda(p1, lc, r, G=GR, K=KR, R=member_of)
    return L.event_set(f)


@theorem(theory="product_probability")
def indep_extend(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], W: Set[a], B: Set[a]):
    "If all events ``X <= c`` are independent of ``W``, so are all events that ``X`` generates."
    hp, x, wm, h, g = given(prob_space(M, P), random_var(M, X), W in M, all(P({w for w in a if X(w) <= c and w in W}) == P({w for w in a if X(w) <= c}) * P(W) for c in real), event_of(X, B))
    show(B in M and P({w for w in a if w in B and w in W}) == P(B) * P(W))
    sg = L.prob_space_sigma(hp)
    w0: {w for w in a if w in W} in M = L.event_member(wm)

    def GG(S: Set[a]):
        return any(all((w in S) == (X(w) <= c) for w in a) for c in real)

    def KK(S: Set[a]):
        return S in M and P({w for w in a if w in S and w in W}) == P(S) * P(W)

    for S in left_sets:
        gm: (S in {S for S in left_sets if GG(S)}) == GG(S) = L.member_collect
    for S in left_sets:
        km: (S in {S for S in left_sets if KK(S)}) == KK(S) = L.member_collect
    for c in real:
        for w in a:
            m1: (w in {w for w in a if X(w) <= c}) == (X(w) <= c) = L.member_collect
        g1: GG({w for w in a if X(w) <= c}) = by(m1, witness=c)
        g2: {w for w in a if X(w) <= c} in {S for S in left_sets if GG(S)} = by(auto, gm({w for w in a if X(w) <= c}), g1)
    for S in left_sets:
        for T in left_sets:
            if S in {S for S in left_sets if GG(S)} and T in {S for S in left_sets if GG(S)}:
                st: S in {S for S in left_sets if GG(S)} and T in {S for S in left_sets if GG(S)}
                s1: GG(S) = by(auto, gm(S), st)
                t1: GG(T) = by(auto, gm(T), st)
                c, hc = choose(s1)
                d, hd = choose(t1)
                if c <= d:
                    cd: c <= d
                    for w in a:
                        m1: (w in {w for w in a if w in S and w in T}) == (w in S and w in T) = L.member_collect
                        a1: (w in S) == (X(w) <= c) = hc
                        a2: (w in T) == (X(w) <= d) = hd
                        if X(w) <= c:
                            y: X(w) <= c
                            a3: X(w) <= d = linarith(y, cd)
                        i: (w in {w for w in a if w in S and w in T}) == (X(w) <= c) = by(auto, m1, a1, a2, a3)
                    r: GG({w for w in a if w in S and w in T}) = by(i, witness=c)
                else:
                    cd: ~(c <= d)
                    for w in a:
                        m1: (w in {w for w in a if w in S and w in T}) == (w in S and w in T) = L.member_collect
                        a1: (w in S) == (X(w) <= c) = hc
                        a2: (w in T) == (X(w) <= d) = hd
                        if X(w) <= d:
                            y: X(w) <= d
                            a3: X(w) <= c = linarith(y, cd)
                        i: (w in {w for w in a if w in S and w in T}) == (X(w) <= d) = by(auto, m1, a1, a2, a3)
                    r: GG({w for w in a if w in S and w in T}) = by(i, witness=d)
                r: GG({w for w in a if w in S and w in T}) = auto
                gi: {w for w in a if w in S and w in T} in {S for S in left_sets if GG(S)} = by(auto, gm({w for w in a if w in S and w in T}), r)
    for S in left_sets:
        if S in {S for S in left_sets if GG(S)}:
            s0: S in {S for S in left_sets if GG(S)}
            s1: GG(S) = by(auto, gm(S), s0)
            c, hc = choose(s1)
            x1: {w for w in a if X(w) <= c} in M = L.rv_le(x)
            for w in a:
                a1: (w in S) == (X(w) <= c) = hc
                m1: (w in {w for w in a if X(w) <= c}) == (X(w) <= c) = L.member_collect
                a2: (w in {w for w in a if X(w) <= c}) == (w in S) = by(auto, a1, m1)
                m2: (w in {w for w in a if X(w) <= c and w in W}) == (X(w) <= c and w in W) = L.member_collect
                m3: (w in {w for w in a if w in S and w in W}) == (w in S and w in W) = L.member_collect
                a3: (w in {w for w in a if X(w) <= c and w in W}) == (w in {w for w in a if w in S and w in W}) = by(auto, a1, m2, m3)
                a4 = L.conjI(a2, a3)
            for w in a:
                a5: ((w in {w for w in a if X(w) <= c}) == (w in S)) and ((w in {w for w in a if X(w) <= c and w in W}) == (w in {w for w in a if w in S and w in W})) = a4
                a6: (w in {w for w in a if X(w) <= c}) == (w in S) = L.conjD1(a5)
            sm: S in M = L.event_eq(x1, a6)
            p1: P({w for w in a if X(w) <= c}) == P(S) = L.prob_same(a6)
            for w in a:
                a5: ((w in {w for w in a if X(w) <= c}) == (w in S)) and ((w in {w for w in a if X(w) <= c and w in W}) == (w in {w for w in a if w in S and w in W})) = a4
                a7: (w in {w for w in a if X(w) <= c and w in W}) == (w in {w for w in a if w in S and w in W}) = L.conjD2(a5)
            p2: P({w for w in a if X(w) <= c and w in W}) == P({w for w in a if w in S and w in W}) = L.prob_same(a7)
            p3: P({w for w in a if X(w) <= c and w in W}) == P({w for w in a if X(w) <= c}) * P(W) = h
            p4: P({w for w in a if X(w) <= c}) * P(W) == P(S) * P(W) == P(S) * P(W) = by(p1, L.eq_refl)
            p5: P({w for w in a if w in S and w in W}) == P(S) * P(W) = linarith(p2, p3, p4)
            k = L.conjI(sm, p5)
            gk: S in {S for S in left_sets if KK(S)} = by(auto, km(S), k)
    f0: {w for w in a if False} in M = L.event_const(sg)
    for w in a:
        m1: (w in {w for w in a if False}) == False = L.member_collect
        n1: ~(w in {w for w in a if False}) = by(auto, m1)
    for w in a:
        m1: (w in {w for w in a if False}) == False = L.member_collect
        m2: (w in {w for w in a if w in {w for w in a if False} and w in W}) == (w in {w for w in a if False} and w in W) = L.member_collect
        n2: ~(w in {w for w in a if w in {w for w in a if False} and w in W}) = by(auto, m1, m2)
    z1: P({w for w in a if False}) == 0 = L.prob_none(hp, n1)
    z2: P({w for w in a if w in {w for w in a if False} and w in W}) == 0 = L.prob_none(hp, n2)
    z3: P({w for w in a if False}) * P(W) == 0 * P(W) == 0 = by(z1, ring)
    z4: P({w for w in a if w in {w for w in a if False} and w in W}) == P({w for w in a if False}) * P(W) = linarith(z2, z3)
    k = L.conjI(f0, z4)
    kz: {w for w in a if False} in {S for S in left_sets if KK(S)} = by(auto, km({w for w in a if False}), k)
    for S in left_sets:
        if S in {S for S in left_sets if KK(S)}:
            s0: S in {S for S in left_sets if KK(S)}
            s1: KK(S) = by(auto, km(S), s0)
            s2 = L.conjD1(s1)
            s3 = L.conjD2(s1)
            n1: {w for w in a if ~(w in S)} in M = L.event_not(sg, L.event_member(s2))
            q1: P({w for w in a if ~(w in S)}) == 1 - P(S) = L.prob_compl(hp, s2)
            q2: P(W) == P({w for w in a if w in W and w in S}) + P({w for w in a if w in W and ~(w in S)}) = L.prob_split(hp, wm, s2)
            for w in a:
                m1: (w in {w for w in a if w in W and w in S}) == (w in W and w in S) = L.member_collect
                m2: (w in {w for w in a if w in S and w in W}) == (w in S and w in W) = L.member_collect
                i1: (w in {w for w in a if w in W and w in S}) == (w in {w for w in a if w in S and w in W}) = by(auto, m1, m2)
            q3: P({w for w in a if w in W and w in S}) == P({w for w in a if w in S and w in W}) = L.prob_same(i1)
            for w in a:
                m1: (w in {w for w in a if w in W and ~(w in S)}) == (w in W and ~(w in S)) = L.member_collect
                m2: (w in {w for w in a if ~(w in S)}) == ~(w in S) = L.member_collect
                m3: (w in {w for w in a if w in {w for w in a if ~(w in S)} and w in W}) == (w in {w for w in a if ~(w in S)} and w in W) = L.member_collect
                i2: (w in {w for w in a if w in W and ~(w in S)}) == (w in {w for w in a if w in {w for w in a if ~(w in S)} and w in W}) = by(auto, m1, m2, m3)
            q4: P({w for w in a if w in W and ~(w in S)}) == P({w for w in a if w in {w for w in a if ~(w in S)} and w in W}) = L.prob_same(i2)
            q5: P({w for w in a if ~(w in S)}) * P(W) == (1 - P(S)) * P(W) == P(W) - P(S) * P(W) = by(q1, ring)
            q6: P({w for w in a if w in {w for w in a if ~(w in S)} and w in W}) == P({w for w in a if ~(w in S)}) * P(W) = linarith(q2, q3, q4, q5, s3)
            k = L.conjI(n1, q6)
            kn: {w for w in a if ~(w in S)} in {S for S in left_sets if KK(S)} = by(auto, km({w for w in a if ~(w in S)}), k)
    for S in event_sequences:
        if all(S(n) in {S for S in left_sets if KK(S)} for n in nat) and all(all(all(implies(w in S(m) and w in S(n), m == n) for w in a) for n in nat) for m in nat):
            u0: all(S(n) in {S for S in left_sets if KK(S)} for n in nat) and all(all(all(implies(w in S(m) and w in S(n), m == n) for w in a) for n in nat) for m in nat)
            u1 = L.conjD1(u0)
            u2 = L.conjD2(u0)
            for n in nat:
                s0: S(n) in {S for S in left_sets if KK(S)} = u1
                s1: KK(S(n)) = by(auto, km(S(n)), s0)
                s2: S(n) in M = L.conjD1(s1)
            for n in nat:
                s0: S(n) in {S for S in left_sets if KK(S)} = u1
                s1: KK(S(n)) = by(auto, km(S(n)), s0)
                s3: P({w for w in a if w in S(n) and w in W}) == P(S(n)) * P(W) = L.conjD2(s1)
            for n in nat:
                sn: S(n) in M = s2
                s4: {w for w in a if w in S(n) and w in W} in M = L.event_and(sg, L.event_member(sn), w0)
            for n in nat:
                sn: S(n) in M = s2
                s5: {w for w in a if w in S(n)} in M = L.event_member(sn)
            um: {w for w in a if any(w in S(n) for n in nat)} in M = L.event_ex(sg, s5)
            for m in nat:
                for n in nat:
                    for w in a:
                        if w in S(m):
                            y1: w in S(m)
                            if w in S(n):
                                y2: w in S(n)
                                y3 = L.conjI(y1, y2)
                                d1: m == n = by(u2, y3)
                        d1: implies(w in S(m), implies(w in S(n), m == n)) = auto
            for m in nat:
                for n in nat:
                    for w in a:
                        m1: (w in {w for w in a if w in S(m) and w in W}) == (w in S(m) and w in W) = L.member_collect
                        m2: (w in {w for w in a if w in S(n) and w in W}) == (w in S(n) and w in W) = L.member_collect
                        if w in {w for w in a if w in S(m) and w in W}:
                            y1: w in {w for w in a if w in S(m) and w in W}
                            if w in {w for w in a if w in S(n) and w in W}:
                                y2: w in {w for w in a if w in S(n) and w in W}
                                y3: w in S(m) and w in S(n) = by(auto, m1, m2, y1, y2)
                                d2: m == n = by(u2, y3)
                        d2: implies(w in {w for w in a if w in S(m) and w in W}, implies(w in {w for w in a if w in S(n) and w in W}, m == n)) = auto
            for w in a:
                c1: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = L.member_collect
            for w in a:
                c2: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = L.member_collect
                c3: (w in {w for w in a if w in {w for w in a if any(w in S(n) for n in nat)} and w in W}) == (w in {w for w in a if any(w in S(n) for n in nat)} and w in W) = L.member_collect
                for n in nat:
                    c4: (w in {w for w in a if w in S(n) and w in W}) == (w in S(n) and w in W) = L.member_collect
                if w in {w for w in a if w in {w for w in a if any(w in S(n) for n in nat)} and w in W}:
                    y: w in {w for w in a if w in {w for w in a if any(w in S(n) for n in nat)} and w in W}
                    y1: any(w in S(n) for n in nat) = by(auto, c2, c3, y)
                    y2: w in W = by(auto, c3, y)
                    n, y3 = choose(y1)
                    y4: w in {w for w in a if w in S(n) and w in W} = by(auto, c4(n), y3, y2)
                    y5: any(w in {w for w in a if w in S(n) and w in W} for n in nat) = by(y4, witness=n)
                if any(w in {w for w in a if w in S(n) and w in W} for n in nat):
                    y: any(w in {w for w in a if w in S(n) and w in W} for n in nat)
                    n, y1 = choose(y)
                    y2: w in S(n) = by(auto, c4(n), y1)
                    y3: w in W = by(auto, c4(n), y1)
                    y4: any(w in S(n) for n in nat) = by(y2, witness=n)
                    y6: w in {w for w in a if w in {w for w in a if any(w in S(n) for n in nat)} and w in W} = by(auto, c2, c3, y3, y4)
                c5: (w in {w for w in a if w in {w for w in a if any(w in S(n) for n in nat)} and w in W}) == any(w in {w for w in a if w in S(n) and w in W} for n in nat) = L.iffI
            l1: seq_lim(psum(lambda n: P(S(n))), P({w for w in a if any(w in S(n) for n in nat)})) = L.prob_countable(hp, s2, d1, c1)
            l2: seq_lim(psum(lambda n: P({w for w in a if w in S(n) and w in W})), P({w for w in a if w in {w for w in a if any(w in S(n) for n in nat)} and w in W})) = L.prob_countable(hp, s4, d2, c5)
            l3: seq_lim(lambda k: P(W) * psum(lambda n: P(S(n)), k), P(W) * P({w for w in a if any(w in S(n) for n in nat)})) = L.seq_lim_scale(l1)
            for k in nat:
                for n in nat:
                    if n < k:
                        s6: P({w for w in a if w in S(n) and w in W}) == P(S(n)) * P(W) = s3
                        s7: P(S(n)) * P(W) == P(W) * P(S(n)) = ring
                        s8: P(W) * P(S(n)) == P({w for w in a if w in S(n) and w in W}) = linarith(s6, s7)
                e1: psum(lambda n: P(W) * P(S(n)), k) == P(W) * psum(lambda n: P(S(n)), k) = L.psum_scale
                e2: psum(lambda n: P(W) * P(S(n)), k) == psum(lambda n: P({w for w in a if w in S(n) and w in W}), k) = L.psum_cong(s8)
                e3: P(W) * psum(lambda n: P(S(n)), k) == psum(lambda n: P({w for w in a if w in S(n) and w in W}), k) = linarith(e1, e2)
            l4: seq_lim(psum(lambda n: P({w for w in a if w in S(n) and w in W})), P(W) * P({w for w in a if any(w in S(n) for n in nat)})) = L.seq_lim_same(l3, e3)
            e4: P({w for w in a if w in {w for w in a if any(w in S(n) for n in nat)} and w in W}) == P(W) * P({w for w in a if any(w in S(n) for n in nat)}) = L.seq_lim_unique(l2, l4)
            e5: P(W) * P({w for w in a if any(w in S(n) for n in nat)}) == P({w for w in a if any(w in S(n) for n in nat)}) * P(W) = ring
            e6: P({w for w in a if w in {w for w in a if any(w in S(n) for n in nat)} and w in W}) == P({w for w in a if any(w in S(n) for n in nat)}) * P(W) = linarith(e4, e5)
            k = L.conjI(um, e6)
            ku: {w for w in a if any(w in S(n) for n in nat)} in {S for S in left_sets if KK(S)} = by(auto, km({w for w in a if any(w in S(n) for n in nat)}), k)
    for C in set_classes:
        if sigma_algebra(C):
            s0: sigma_algebra(C)
            if all(implies(S in {S for S in left_sets if GG(S)}, S in C) for S in left_sets):
                s1: all(implies(S in {S for S in left_sets if GG(S)}, S in C) for S in left_sets)
                for c in real:
                    s2: {w for w in a if X(w) <= c} in {S for S in left_sets if GG(S)} = g2
                    s3: {w for w in a if X(w) <= c} in C = by(s1, s2)
                s4: random_var(C, X) = L.random_var_def
                gb: B in C = event_of_in(g, s0, s4)
        gb: implies(sigma_algebra(C), implies(all(implies(S in {S for S in left_sets if GG(S)}, S in C) for S in left_sets), B in C)) = auto
    g3 = g2(real(0))
    fin: B in {S for S in left_sets if KK(S)} = pi_lambda_sets(g3, gi, gk, kz, kn, ku, gb)
    return by(auto, km(B), fin)


@theorem(theory="product_probability")
def pprod_cong(u: Fn[nat, real], v: Fn[nat, real], n: nat):
    e = given(all(implies(i < n, u(i) == v(i)) for i in nat))
    show(pprod(u, n) == pprod(v, n))
    match n:
        case 0:
            z1: pprod(u, 0) == 1 = L.pprod_def_1
            z2: pprod(v, 0) == 1 = L.pprod_def_1
            r: pprod(u, 0) == pprod(v, 0) = linarith(z1, z2)
        case Suc(k):
            ih: pprod(u, k) == pprod(v, k) = pprod_cong(u, v, k)
            o: k < Suc(k) = linarith
            ek: u(k) == v(k) = by(e, o)
            z1: pprod(u, Suc(k)) == pprod(u, k) * u(k) = L.pprod_def_2
            z2: pprod(v, Suc(k)) == pprod(v, k) * v(k) = L.pprod_def_2
            z3: pprod(u, k) * u(k) == pprod(v, k) * v(k) == pprod(v, k) * v(k) = by((ih, ek), L.eq_refl)
            r: pprod(u, Suc(k)) == pprod(v, Suc(k)) = linarith(z1, z2, z3)


@theorem(theory="product_probability")
def pprod_pull(u: Fn[nat, real], k: nat, n: nat):
    "One factor taken out of a product."
    h = given(k < n)
    show(pprod(u, n) == u(k) * pprod(lambda i: 1 if i == k else u(i), n))
    match n:
        case 0:
            bad: False = linarith(h)
            r: pprod(u, 0) == u(k) * pprod(lambda i: 1 if i == k else u(i), 0) = auto
        case Suc(m):
            z1: pprod(u, Suc(m)) == pprod(u, m) * u(m) = L.pprod_def_2
            z2: pprod(lambda i: 1 if i == k else u(i), Suc(m)) == pprod(lambda i: 1 if i == k else u(i), m) * (1 if m == k else u(m)) = L.pprod_def_2
            if m == k:
                e: m == k
                v: (real(1) if m == k else u(m)) == 1 = L.if_P(e)
                for i in nat:
                    if i < m:
                        l: i < m
                        if i == k:
                            y: i == k
                            bad: False = linarith(l, y, e)
                        no: ~(i == k) = auto
                        v1: (real(1) if i == k else u(i)) == u(i) = L.if_not_P(no)
                        v2: u(i) == (1 if i == k else u(i)) = linarith(v1)
                c: pprod(u, m) == pprod(lambda i: 1 if i == k else u(i), m) = pprod_cong(v2)
                um: u(m) == u(k) == u(k) = by(e, L.eq_refl)
                z3: pprod(u, m) * u(m) == pprod(lambda i: 1 if i == k else u(i), m) * u(k) == pprod(lambda i: 1 if i == k else u(i), m) * u(k) = by((c, um), L.eq_refl)
                z4: pprod(lambda i: 1 if i == k else u(i), m) * (1 if m == k else u(m)) == pprod(lambda i: 1 if i == k else u(i), m) * 1 == pprod(lambda i: 1 if i == k else u(i), m) = by(v, ring)
                z5: pprod(lambda i: 1 if i == k else u(i), Suc(m)) == pprod(lambda i: 1 if i == k else u(i), m) = linarith(z2, z4)
                z6: u(k) * pprod(lambda i: 1 if i == k else u(i), Suc(m)) == u(k) * pprod(lambda i: 1 if i == k else u(i), m) == pprod(lambda i: 1 if i == k else u(i), m) * u(k) = by(z5, ring)
                r: pprod(u, Suc(m)) == u(k) * pprod(lambda i: 1 if i == k else u(i), Suc(m)) = linarith(z1, z3, z6)
            else:
                e: ~(m == k)
                v: (real(1) if m == k else u(m)) == u(m) = L.if_not_P(e)
                if m <= k:
                    o: m <= k
                    o1: m == k = linarith(o, h)
                    bad: False = auto
                o2: ~(m <= k) = auto
                o3: k < m = by(L.not_le, o2)
                ih: pprod(u, m) == u(k) * pprod(lambda i: 1 if i == k else u(i), m) = pprod_pull(u, k, m)
                z3: pprod(u, m) * u(m) == u(k) * pprod(lambda i: 1 if i == k else u(i), m) * u(m) == u(k) * (pprod(lambda i: 1 if i == k else u(i), m) * u(m)) = by(ih, ring)
                z4: pprod(lambda i: 1 if i == k else u(i), m) * (1 if m == k else u(m)) == pprod(lambda i: 1 if i == k else u(i), m) * u(m) == pprod(lambda i: 1 if i == k else u(i), m) * u(m) = by(v, L.eq_refl)
                z5: pprod(lambda i: 1 if i == k else u(i), Suc(m)) == pprod(lambda i: 1 if i == k else u(i), m) * u(m) = linarith(z2, z4)
                z6: u(k) * pprod(lambda i: 1 if i == k else u(i), Suc(m)) == u(k) * (pprod(lambda i: 1 if i == k else u(i), m) * u(m)) == u(k) * (pprod(lambda i: 1 if i == k else u(i), m) * u(m)) = by(z5, L.eq_refl)
                r: pprod(u, Suc(m)) == u(k) * pprod(lambda i: 1 if i == k else u(i), Suc(m)) = linarith(z1, z3, z6)
            r: pprod(u, Suc(m)) == u(k) * pprod(lambda i: 1 if i == k else u(i), Suc(m)) = auto


@theorem(theory="product_probability")
def event_below(M: Set[Set[a]], A: Fn[nat, Set[a]], n: nat):
    s, h = given(sigma_algebra(M), all(A(i) in M for i in nat))
    show({w for w in a if all(implies(i < n, w in A(i)) for i in nat)} in M)
    for i in nat:
        ai: A(i) in M = h
        c: {w for w in a if ~(i < n)} in M = L.event_const(s)
        e: {w for w in a if ~(i < n) or w in A(i)} in M = L.event_or(s, c, L.event_member(ai))
        for w in a:
            j: (~(i < n) or w in A(i)) == implies(i < n, w in A(i)) = auto
        f: {w for w in a if implies(i < n, w in A(i))} in M = L.event_same(e, j)
    return L.event_all(s, f)


@theorem(theory="product_probability")
def event_of_base(X: Fn[a, real], S: Set[a]):
    h = given(any(all((w in S) == (X(w) <= c) for w in a) for c in real) or all(w in S for w in a))
    show(event_of(X, S))
    for C in set_classes:
        if sigma_algebra(C):
            s: sigma_algebra(C)
            if random_var(C, X):
                r: random_var(C, X)
                if any(all((w in S) == (X(w) <= c) for w in a) for c in real):
                    h1: any(all((w in S) == (X(w) <= c) for w in a) for c in real)
                    c, hc = choose(h1)
                    m: {w for w in a if X(w) <= c} in C = L.rv_le(r)
                    for w in a:
                        i1: (w in S) == (X(w) <= c) = hc
                        i2: (w in {w for w in a if X(w) <= c}) == (X(w) <= c) = L.member_collect
                        i: (w in {w for w in a if X(w) <= c}) == (w in S) = by(auto, i1, i2)
                    f: S in C = L.event_eq(m, i)
                else:
                    h1: ~any(all((w in S) == (X(w) <= c) for w in a) for c in real)
                    h2: all(w in S for w in a) = by(auto, h, h1)
                    m: {w for w in a if True} in C = L.event_const(s)
                    for w in a:
                        i1: w in S = h2
                        i2: (w in {w for w in a if True}) == True = L.member_collect
                        i: (w in {w for w in a if True}) == (w in S) = by(auto, i1, i2)
                    f: S in C = L.event_eq(m, i)
                f: S in C = auto
        f: implies(sigma_algebra(C), implies(random_var(C, X), S in C)) = auto
    return L.event_of_def


@theorem(theory="product_probability")
def indep_base(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], A: Fn[nat, Set[a]], n: nat):
    x, h = given(indep(M, P, X), all(any(all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) or all(w in A(i) for w in a) for i in nat))
    show(P({w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) == pprod(lambda i: P(A(i)), n))
    x0 = L.indep_def(x)
    hp = L.conjD1(x0)
    xi = L.conjD2(L.conjD2(x0))
    for i in nat:
        hi: any(all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) or all(w in A(i) for w in a) = h
        if all(w in A(i) for w in a):
            y: all(w in A(i) for w in a)
            y1: all(w in A(i) for w in a) or all((w in A(i)) == (X(i, w) <= real(0)) for w in a) = auto
            e: any(all(w in A(i) for w in a) or all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) = by(y1, witness=real(0))
        else:
            y: ~all(w in A(i) for w in a)
            y1: any(all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) = by(auto, hi, y)
            c, hc = choose(y1)
            y2: all(w in A(i) for w in a) or all((w in A(i)) == (X(i, w) <= c) for w in a) = auto
            e: any(all(w in A(i) for w in a) or all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) = by(y2, witness=c)
        e: any(all(w in A(i) for w in a) or all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) = auto
    cs: any(all(all(w in A(i) for w in a) or all((w in A(i)) == (X(i, w) <= c(i)) for w in a) for i in nat) for c in coefficients) = by(L.skolem_thm, e)
    c, hc = choose(cs)
    for i in nat:
        ms: (i in {i for i in nat if ~all(w in A(i) for w in a)}) == ~all(w in A(i) for w in a) = L.member_collect
    p: P({w for w in a if all(implies(i < n, implies(i in {i for i in nat if ~all(w in A(i) for w in a)}, X(i, w) <= c(i))) for i in nat)}) == pprod(lambda i: P({w for w in a if X(i, w) <= c(i)}) if i in {i for i in nat if ~all(w in A(i) for w in a)} else 1, n) = xi
    for w in a:
        m1: (w in {w for w in a if all(implies(i < n, implies(i in {i for i in nat if ~all(w in A(i) for w in a)}, X(i, w) <= c(i))) for i in nat)}) == all(implies(i < n, implies(i in {i for i in nat if ~all(w in A(i) for w in a)}, X(i, w) <= c(i))) for i in nat) = L.member_collect
        m2: (w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) == all(implies(i < n, w in A(i)) for i in nat) = L.member_collect
        for i in nat:
            c1: all(w in A(i) for w in a) or all((w in A(i)) == (X(i, w) <= c(i)) for w in a) = hc
            if all(w in A(i) for w in a):
                y: all(w in A(i) for w in a)
                y1: w in A(i) = y
                q: implies(i in {i for i in nat if ~all(w in A(i) for w in a)}, X(i, w) <= c(i)) == (w in A(i)) = by(auto, ms(i), y, y1)
            else:
                y: ~all(w in A(i) for w in a)
                y0: all((w in A(i)) == (X(i, w) <= c(i)) for w in a) = by(auto, c1, y)
                y1: (w in A(i)) == (X(i, w) <= c(i)) = y0
                q: implies(i in {i for i in nat if ~all(w in A(i) for w in a)}, X(i, w) <= c(i)) == (w in A(i)) = by(auto, ms(i), y, y1)
            q: implies(i in {i for i in nat if ~all(w in A(i) for w in a)}, X(i, w) <= c(i)) == (w in A(i)) = auto
        if all(implies(i < n, implies(i in {i for i in nat if ~all(w in A(i) for w in a)}, X(i, w) <= c(i))) for i in nat):
            y: all(implies(i < n, implies(i in {i for i in nat if ~all(w in A(i) for w in a)}, X(i, w) <= c(i))) for i in nat)
            for i in nat:
                yi: implies(i < n, implies(i in {i for i in nat if ~all(w in A(i) for w in a)}, X(i, w) <= c(i))) = y(i)
                f1: implies(i < n, w in A(i)) = by(auto, yi, q(i))
        if all(implies(i < n, w in A(i)) for i in nat):
            y: all(implies(i < n, w in A(i)) for i in nat)
            for i in nat:
                yi: implies(i < n, w in A(i)) = y(i)
                f2: implies(i < n, implies(i in {i for i in nat if ~all(w in A(i) for w in a)}, X(i, w) <= c(i))) = by(auto, yi, q(i))
        f: all(implies(i < n, implies(i in {i for i in nat if ~all(w in A(i) for w in a)}, X(i, w) <= c(i))) for i in nat) == all(implies(i < n, w in A(i)) for i in nat) = L.iffI
        s: (w in {w for w in a if all(implies(i < n, implies(i in {i for i in nat if ~all(w in A(i) for w in a)}, X(i, w) <= c(i))) for i in nat)}) == (w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) = by(auto, m1, m2, f)
    p1: P({w for w in a if all(implies(i < n, implies(i in {i for i in nat if ~all(w in A(i) for w in a)}, X(i, w) <= c(i))) for i in nat)}) == P({w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) = L.prob_same(s)
    for i in nat:
        c1: all(w in A(i) for w in a) or all((w in A(i)) == (X(i, w) <= c(i)) for w in a) = hc
        if all(w in A(i) for w in a):
            y: all(w in A(i) for w in a)
            y1: ~(i in {i for i in nat if ~all(w in A(i) for w in a)}) = by(auto, ms(i), y)
            v: (P({w for w in a if X(i, w) <= c(i)}) if i in {i for i in nat if ~all(w in A(i) for w in a)} else real(1)) == 1 = L.if_not_P(y1)
            v1: P(A(i)) == 1 = L.prob_all(hp, y)
            t: (P({w for w in a if X(i, w) <= c(i)}) if i in {i for i in nat if ~all(w in A(i) for w in a)} else 1) == P(A(i)) = linarith(v, v1)
        else:
            y: ~all(w in A(i) for w in a)
            y0: all((w in A(i)) == (X(i, w) <= c(i)) for w in a) = by(auto, c1, y)
            y1: i in {i for i in nat if ~all(w in A(i) for w in a)} = by(auto, ms(i), y)
            v: (P({w for w in a if X(i, w) <= c(i)}) if i in {i for i in nat if ~all(w in A(i) for w in a)} else real(1)) == P({w for w in a if X(i, w) <= c(i)}) = L.if_P(y1)
            for w in a:
                j1: (w in {w for w in a if X(i, w) <= c(i)}) == (X(i, w) <= c(i)) = L.member_collect
                j2: (w in A(i)) == (X(i, w) <= c(i)) = y0
                j: (w in {w for w in a if X(i, w) <= c(i)}) == (w in A(i)) = by(auto, j1, j2)
            v1: P({w for w in a if X(i, w) <= c(i)}) == P(A(i)) = L.prob_same(j)
            t: (P({w for w in a if X(i, w) <= c(i)}) if i in {i for i in nat if ~all(w in A(i) for w in a)} else 1) == P(A(i)) = linarith(v, v1)
        t: (P({w for w in a if X(i, w) <= c(i)}) if i in {i for i in nat if ~all(w in A(i) for w in a)} else 1) == P(A(i)) = auto
        t1: implies(i < n, (P({w for w in a if X(i, w) <= c(i)}) if i in {i for i in nat if ~all(w in A(i) for w in a)} else 1) == P(A(i))) = by(auto, t)
    p2: pprod(lambda i: P({w for w in a if X(i, w) <= c(i)}) if i in {i for i in nat if ~all(w in A(i) for w in a)} else 1, n) == pprod(lambda i: P(A(i)), n) = pprod_cong(t1)
    return linarith(p, p1, p2)


@theorem(theory="product_probability")
def indep_replace(M: Set[Set[a]], P: Fn[Set[a], real], A: Fn[nat, Set[a]], B: Set[a], k: nat, n: nat):
    "The probability that all events occur, with the event at ``k`` taken out."
    l, h = given(k < n, P({w for w in a if all(implies(i < n, w in (B if i == k else A(i))) for i in nat)}) == pprod(lambda i: P(B if i == k else A(i)), n))
    show(P({w for w in a if w in B and w in {w for w in a if all(implies(i < n, implies(~(i == k), w in A(i))) for i in nat)}}) == P(B) * pprod(lambda i: 1 if i == k else P(A(i)), n))
    for w in a:
        m1: (w in {w for w in a if all(implies(i < n, w in (B if i == k else A(i))) for i in nat)}) == all(implies(i < n, w in (B if i == k else A(i))) for i in nat) = L.member_collect
        m2: (w in {w for w in a if all(implies(i < n, implies(~(i == k), w in A(i))) for i in nat)}) == all(implies(i < n, implies(~(i == k), w in A(i))) for i in nat) = L.member_collect
        m3: (w in {w for w in a if w in B and w in {w for w in a if all(implies(i < n, implies(~(i == k), w in A(i))) for i in nat)}}) == (w in B and w in {w for w in a if all(implies(i < n, implies(~(i == k), w in A(i))) for i in nat)}) = L.member_collect
        kk: k == k = L.eq_refl
        vk: (B if k == k else A(k)) == B = L.if_P(kk)
        if all(implies(i < n, w in (B if i == k else A(i))) for i in nat):
            y: all(implies(i < n, w in (B if i == k else A(i))) for i in nat)
            y1: w in (B if k == k else A(k)) = by(y, l)
            y2: w in B = by(vk, y1)
            for i in nat:
                if i < n:
                    j: i < n
                    if ~(i == k):
                        no: ~(i == k)
                        v: (B if i == k else A(i)) == A(i) = L.if_not_P(no)
                        y3: w in (B if i == k else A(i)) = by(y, j)
                        y4: w in A(i) = by(v, y3)
                y4: implies(i < n, implies(~(i == k), w in A(i))) = auto
            one = L.conjI(y2, y4)
        if w in B and all(implies(i < n, implies(~(i == k), w in A(i))) for i in nat):
            y: w in B and all(implies(i < n, implies(~(i == k), w in A(i))) for i in nat)
            y1 = L.conjD1(y)
            y2 = L.conjD2(y)
            for i in nat:
                if i < n:
                    j: i < n
                    if i == k:
                        yes: i == k
                        v: (B if i == k else A(i)) == B = L.if_P(yes)
                        y3: w in (B if i == k else A(i)) = by(v, y1)
                    else:
                        no: ~(i == k)
                        v: (B if i == k else A(i)) == A(i) = L.if_not_P(no)
                        y5: w in A(i) = by(y2, j, no)
                        y3: w in (B if i == k else A(i)) = by(v, y5)
                    two: w in (B if i == k else A(i)) = auto
        f: all(implies(i < n, w in (B if i == k else A(i))) for i in nat) == (w in B and all(implies(i < n, implies(~(i == k), w in A(i))) for i in nat)) = L.iffI
        s: (w in {w for w in a if all(implies(i < n, w in (B if i == k else A(i))) for i in nat)}) == (w in {w for w in a if w in B and w in {w for w in a if all(implies(i < n, implies(~(i == k), w in A(i))) for i in nat)}}) = by(auto, m1, m2, m3, f)
    p1: P({w for w in a if all(implies(i < n, w in (B if i == k else A(i))) for i in nat)}) == P({w for w in a if w in B and w in {w for w in a if all(implies(i < n, implies(~(i == k), w in A(i))) for i in nat)}}) = L.prob_same(s)

    def u(i: nat):
        return P(B if i == k else A(i))

    p2: pprod(lambda i: P(B if i == k else A(i)), n) == P(B if k == k else A(k)) * pprod(lambda i: 1 if i == k else P(B if i == k else A(i)), n) = pprod_pull(l, u=u)
    kk: k == k = L.eq_refl
    vk: (B if k == k else A(k)) == B = L.if_P(kk)
    for i in nat:
        if i == k:
            yes: i == k
            v1: (real(1) if i == k else P(B if i == k else A(i))) == 1 = L.if_P(yes)
            v2: (real(1) if i == k else P(A(i))) == 1 = L.if_P(yes)
            t: (1 if i == k else P(B if i == k else A(i))) == (1 if i == k else P(A(i))) = linarith(v1, v2)
        else:
            no: ~(i == k)
            v1: (real(1) if i == k else P(B if i == k else A(i))) == P(B if i == k else A(i)) = L.if_not_P(no)
            v2: (real(1) if i == k else P(A(i))) == P(A(i)) = L.if_not_P(no)
            v3: (B if i == k else A(i)) == A(i) = L.if_not_P(no)
            v4: P(B if i == k else A(i)) == P(A(i)) == P(A(i)) = by(v3, L.eq_refl)
            t: (1 if i == k else P(B if i == k else A(i))) == (1 if i == k else P(A(i))) = linarith(v1, v2, v4)
        t: (1 if i == k else P(B if i == k else A(i))) == (1 if i == k else P(A(i))) = auto
        t1: implies(i < n, (1 if i == k else P(B if i == k else A(i))) == (1 if i == k else P(A(i)))) = by(auto, t)
    p3: pprod(lambda i: 1 if i == k else P(B if i == k else A(i)), n) == pprod(lambda i: 1 if i == k else P(A(i)), n) = pprod_cong(t1)
    p4: P(B if k == k else A(k)) * pprod(lambda i: 1 if i == k else P(B if i == k else A(i)), n) == P(B) * pprod(lambda i: 1 if i == k else P(A(i)), n) == P(B) * pprod(lambda i: 1 if i == k else P(A(i)), n) = by((vk, p3), L.eq_refl)
    return linarith(h, p1, p2, p4)


@theorem(theory="product_probability")
def base_same(X: Fn[a, real], Y: Fn[a, real], A: Set[a], B: Set[a]):
    h, s, t = given(any(all((w in A) == (X(w) <= c) for w in a) for c in real) or all(w in A for w in a), all((w in B) == (w in A) for w in a), all(Y(w) == X(w) for w in a))
    show(any(all((w in B) == (Y(w) <= c) for w in a) for c in real) or all(w in B for w in a))
    if any(all((w in A) == (X(w) <= c) for w in a) for c in real):
        hc: any(all((w in A) == (X(w) <= c) for w in a) for c in real)
        c, hd = choose(hc)
        for w in a:
            x1: (w in A) == (X(w) <= c) = hd
            x2: (w in B) == (w in A) = s
            x3: Y(w) == X(w) = t
            x4: (X(w) <= c) == (Y(w) <= c) = by(arith, x3)
            x5: (w in B) == (Y(w) <= c) = by(auto, x1, x2, x4)
        one: any(all((w in B) == (Y(w) <= c) for w in a) for c in real) = by(x5, witness=c)
    if all(w in A for w in a):
        ha: all(w in A for w in a)
        for w in a:
            y1: w in A = ha
            y2: (w in B) == (w in A) = s
            y3: w in B = by(auto, y1, y2)
        two: all(w in B for w in a) = y3
    return by(auto, h, one, two)


@theorem(theory="product_probability")
def indep_upto(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], n: nat, k: nat):
    x = given(indep(M, P, X))
    show(all(implies(all((i < k and event_of(X(i), A(i))) or (any(all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) or all(w in A(i) for w in a)) for i in nat),
                     P({w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) == pprod(lambda i: P(A(i)), n)) for A in event_sequences))
    match k:
        case 0:
            for A in event_sequences:
                if all((i < 0 and event_of(X(i), A(i))) or (any(all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) or all(w in A(i) for w in a)) for i in nat):
                    h: all((i < 0 and event_of(X(i), A(i))) or (any(all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) or all(w in A(i) for w in a)) for i in nat)
                    for i in nat:
                        hi: (i < 0 and event_of(X(i), A(i))) or (any(all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) or all(w in A(i) for w in a)) = h(i)
                        if i < 0:
                            y: i < 0
                            bad: False = linarith(y)
                        no: ~(i < 0) = auto
                        h1: any(all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) or all(w in A(i) for w in a) = by(auto, hi, no)
                    r: P({w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) == pprod(lambda i: P(A(i)), n) = indep_base(x, h1)
        case Suc(k):
            ih: all(implies(all((i < k and event_of(X(i), A(i))) or (any(all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) or all(w in A(i) for w in a)) for i in nat), P({w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) == pprod(lambda i: P(A(i)), n)) for A in event_sequences) = indep_upto(M, P, X, n, k)
            x0 = L.indep_def(x)
            hp = L.conjD1(x0)
            xr = L.conjD1(L.conjD2(x0))
            sg = L.prob_space_sigma(hp)
            for A in event_sequences:
                if all((i < Suc(k) and event_of(X(i), A(i))) or (any(all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) or all(w in A(i) for w in a)) for i in nat):
                    h: all((i < Suc(k) and event_of(X(i), A(i))) or (any(all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) or all(w in A(i) for w in a)) for i in nat)
                    for i in nat:
                        hi: (i < Suc(k) and event_of(X(i), A(i))) or (any(all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) or all(w in A(i) for w in a)) = h(i)
                        if any(all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) or all(w in A(i) for w in a):
                            y: any(all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) or all(w in A(i) for w in a)
                            y1: event_of(X(i), A(i)) = event_of_base(y)
                        g: event_of(X(i), A(i)) = by(auto, hi, y1)
                    for i in nat:
                        gi: event_of(X(i), A(i)) = g
                        ri: random_var(M, X(i)) = xr
                        am: A(i) in M = event_of_in(gi, sg, ri)
                    for B in left_sets:
                        if any(all((w in B) == (X(k, w) <= c) for w in a) for c in real) or all(w in B for w in a):
                            hb: any(all((w in B) == (X(k, w) <= c) for w in a) for c in real) or all(w in B for w in a)
                            for i in nat:
                                hi: (i < Suc(k) and event_of(X(i), A(i))) or (any(all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) or all(w in A(i) for w in a)) = h(i)
                                if i == k:
                                    e: i == k
                                    v: (B if i == k else A(i)) == B = L.if_P(e)
                                    ex: X(i) == X(k) == X(k) = by(e, L.eq_refl)
                                    for w in a:
                                        e5: X(i, w) == X(k, w) == X(k, w) = by(e, L.eq_refl)
                                        e6: (w in (B if i == k else A(i))) == (w in B) == (w in B) = by(v, L.eq_refl)
                                    z1: any(all((w in (B if i == k else A(i))) == (X(i, w) <= c) for w in a) for c in real) or all(w in (B if i == k else A(i)) for w in a) = base_same(hb, e6, e5)
                                    z: (i < k and event_of(X(i), B if i == k else A(i))) or (any(all((w in (B if i == k else A(i))) == (X(i, w) <= c) for w in a) for c in real) or all(w in (B if i == k else A(i)) for w in a)) = auto
                                else:
                                    e: ~(i == k)
                                    v: (B if i == k else A(i)) == A(i) = L.if_not_P(e)
                                    if i < Suc(k):
                                        y: i < Suc(k)
                                        if k <= i:
                                            o: k <= i
                                            o1: i == k = linarith(o, y)
                                            bad: False = auto
                                        o2: ~(k <= i) = auto
                                        o3: i < k = by(L.not_le, o2)
                                    z0: (i < k and event_of(X(i), A(i))) or (any(all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) or all(w in A(i) for w in a)) = by(auto, hi, o3)
                                    if any(all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) or all(w in A(i) for w in a):
                                        za: any(all((w in A(i)) == (X(i, w) <= c) for w in a) for c in real) or all(w in A(i) for w in a)
                                        for w in a:
                                            e5: X(i, w) == X(i, w) = L.eq_refl
                                            e6: (w in (B if i == k else A(i))) == (w in A(i)) == (w in A(i)) = by(v, L.eq_refl)
                                        zb: any(all((w in (B if i == k else A(i))) == (X(i, w) <= c) for w in a) for c in real) or all(w in (B if i == k else A(i)) for w in a) = base_same(za, e6, e5)
                                    if event_of(X(i), A(i)):
                                        zc: event_of(X(i), A(i))
                                        zd: event_of(X(i), B if i == k else A(i)) = by(v, zc)
                                    z: (i < k and event_of(X(i), B if i == k else A(i))) or (any(all((w in (B if i == k else A(i))) == (X(i, w) <= c) for w in a) for c in real) or all(w in (B if i == k else A(i)) for w in a)) = by(auto, z0, zb, zd)
                                z: (i < k and event_of(X(i), B if i == k else A(i))) or (any(all((w in (B if i == k else A(i))) == (X(i, w) <= c) for w in a) for c in real) or all(w in (B if i == k else A(i)) for w in a)) = auto
                            iha = ih(lambda i: B if i == k else A(i))
                            q: P({w for w in a if all(implies(i < n, w in (B if i == k else A(i))) for i in nat)}) == pprod(lambda i: P(B if i == k else A(i)), n) = by(iha, z)
                    for w in a:
                        m1: (w in {w for w in a if True}) == True = L.member_collect
                        ut: w in {w for w in a if True} = by(auto, m1)
                    ub: any(all((w in {w for w in a if True}) == (X(k, w) <= c) for w in a) for c in real) or all(w in {w for w in a if True} for w in a) = by(auto, ut)
                    qu: P({w for w in a if all(implies(i < n, w in ({w for w in a if True} if i == k else A(i))) for i in nat)}) == pprod(lambda i: P({w for w in a if True} if i == k else A(i)), n) = by(q, ub)
                    if k < n:
                        l: k < n
                        W = {w for w in a if all(implies(i < n, implies(~(i == k), w in A(i))) for i in nat)}
                        R = pprod(lambda i: 1 if i == k else P(A(i)), n)
                        r1: P({w for w in a if w in {w for w in a if True} and w in W}) == P({w for w in a if True}) * R = indep_replace(l, qu)
                        for w in a:
                            m1: (w in {w for w in a if w in {w for w in a if True} and w in W}) == (w in {w for w in a if True} and w in W) = L.member_collect
                            m2: w in {w for w in a if True} = ut
                            i1: (w in {w for w in a if w in {w for w in a if True} and w in W}) == (w in W) = by(auto, m1, m2)
                        r2: P({w for w in a if w in {w for w in a if True} and w in W}) == P(W) = L.prob_same(i1)
                        r3: P({w for w in a if True}) == 1 = L.prob_all(hp, ut)
                        r4: P({w for w in a if True}) * R == 1 * R == R = by(r3, ring)
                        pw: P(W) == R = linarith(r1, r2, r4)
                        for i in nat:
                            ai: A(i) in M = am
                            c1: {w for w in a if ~(i < n)} in M = L.event_const(sg)
                            c2: {w for w in a if ~(~(i == k))} in M = L.event_const(sg)
                            c3: {w for w in a if ~(i < n) or (~(~(i == k)) or w in A(i))} in M = L.event_or(sg, c1, L.event_or(sg, c2, L.event_member(ai)))
                            for w in a:
                                j: (~(i < n) or (~(~(i == k)) or w in A(i))) == implies(i < n, implies(~(i == k), w in A(i))) = auto
                            c4: {w for w in a if implies(i < n, implies(~(i == k), w in A(i)))} in M = L.event_same(c3, j)
                        wm: W in M = L.event_all(sg, c4)
                        for c in real:
                            for w in a:
                                m1: (w in {w for w in a if X(k, w) <= c}) == (X(k, w) <= c) = L.member_collect
                            b1: any(all((w in {w for w in a if X(k, w) <= c}) == (X(k, w) <= e) for w in a) for e in real) = by(m1, witness=c)
                            b2: any(all((w in {w for w in a if X(k, w) <= c}) == (X(k, w) <= e) for w in a) for e in real) or all(w in {w for w in a if X(k, w) <= c} for w in a) = by(auto, b1)
                            b3: P({w for w in a if all(implies(i < n, w in ({w for w in a if X(k, w) <= c} if i == k else A(i))) for i in nat)}) == pprod(lambda i: P({w for w in a if X(k, w) <= c} if i == k else A(i)), n) = by(q, b2)
                            b4: P({w for w in a if w in {w for w in a if X(k, w) <= c} and w in W}) == P({w for w in a if X(k, w) <= c}) * R = indep_replace(l, b3)
                            for w in a:
                                m1: (w in {w for w in a if X(k, w) <= c}) == (X(k, w) <= c) = L.member_collect
                                m2: (w in {w for w in a if w in {w for w in a if X(k, w) <= c} and w in W}) == (w in {w for w in a if X(k, w) <= c} and w in W) = L.member_collect
                                m3: (w in {w for w in a if X(k, w) <= c and w in W}) == (X(k, w) <= c and w in W) = L.member_collect
                                i2: (w in {w for w in a if w in {w for w in a if X(k, w) <= c} and w in W}) == (w in {w for w in a if X(k, w) <= c and w in W}) = by(auto, m1, m2, m3)
                            b5: P({w for w in a if w in {w for w in a if X(k, w) <= c} and w in W}) == P({w for w in a if X(k, w) <= c and w in W}) = L.prob_same(i2)
                            b6: P({w for w in a if X(k, w) <= c}) * P(W) == P({w for w in a if X(k, w) <= c}) * R == P({w for w in a if X(k, w) <= c}) * R = by(pw, L.eq_refl)
                            b7: P({w for w in a if X(k, w) <= c and w in W}) == P({w for w in a if X(k, w) <= c}) * P(W) = linarith(b4, b5, b6)
                        xk: random_var(M, X(k)) = xr
                        gk: event_of(X(k), A(k)) = g
                        t1 = L.conjD2(indep_extend(hp, xk, wm, b7, gk))
                        t2: P(A(k)) * P(W) == P(A(k)) * R == P(A(k)) * R = by(pw, L.eq_refl)

                        def u(i: nat):
                            return P(A(i))

                        t3: pprod(lambda i: P(A(i)), n) == P(A(k)) * R = pprod_pull(l, u=u)
                        for w in a:
                            m1: (w in {w for w in a if w in A(k) and w in W}) == (w in A(k) and w in W) = L.member_collect
                            m2: (w in W) == all(implies(i < n, implies(~(i == k), w in A(i))) for i in nat) = L.member_collect
                            m3: (w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) == all(implies(i < n, w in A(i)) for i in nat) = L.member_collect
                            if all(implies(i < n, w in A(i)) for i in nat):
                                y: all(implies(i < n, w in A(i)) for i in nat)
                                y1: w in A(k) = by(y, l)
                                for i in nat:
                                    yi: implies(i < n, w in A(i)) = y(i)
                                    y2: implies(i < n, implies(~(i == k), w in A(i))) = by(auto, yi)
                                one = L.conjI(y1, y2)
                            if w in A(k) and all(implies(i < n, implies(~(i == k), w in A(i))) for i in nat):
                                y: w in A(k) and all(implies(i < n, implies(~(i == k), w in A(i))) for i in nat)
                                y1 = L.conjD1(y)
                                y2 = L.conjD2(y)
                                for i in nat:
                                    if i < n:
                                        o: i < n
                                        if i == k:
                                            e: i == k
                                            y3: w in A(i) = by(e, y1)
                                        else:
                                            e: ~(i == k)
                                            y3: w in A(i) = by(y2, o, e)
                                        two: w in A(i) = auto
                            f: all(implies(i < n, w in A(i)) for i in nat) == (w in A(k) and all(implies(i < n, implies(~(i == k), w in A(i))) for i in nat)) = L.iffI
                            s: (w in {w for w in a if w in A(k) and w in W}) == (w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) = by(auto, m1, m2, m3, f)
                        t4: P({w for w in a if w in A(k) and w in W}) == P({w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) = L.prob_same(s)
                        r: P({w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) == pprod(lambda i: P(A(i)), n) = linarith(t1, t2, t3, t4)
                    else:
                        l: ~(k < n)
                        for i in nat:
                            if i < n:
                                o: i < n
                                if i == k:
                                    e: i == k
                                    o1: k < n = by(e, o)
                                    bad: False = auto
                                e: ~(i == k) = auto
                                v: ({w for w in a if True} if i == k else A(i)) == A(i) = L.if_not_P(e)
                        for w in a:
                            m1: (w in {w for w in a if all(implies(i < n, w in ({w for w in a if True} if i == k else A(i))) for i in nat)}) == all(implies(i < n, w in ({w for w in a if True} if i == k else A(i))) for i in nat) = L.member_collect
                            m2: (w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) == all(implies(i < n, w in A(i)) for i in nat) = L.member_collect
                            if all(implies(i < n, w in ({w for w in a if True} if i == k else A(i))) for i in nat):
                                y: all(implies(i < n, w in ({w for w in a if True} if i == k else A(i))) for i in nat)
                                for i in nat:
                                    if i < n:
                                        o: i < n
                                        v1: ({w for w in a if True} if i == k else A(i)) == A(i) = by(v, o)
                                        y1: w in ({w for w in a if True} if i == k else A(i)) = by(y, o)
                                        one: w in A(i) = by(v1, y1)
                            if all(implies(i < n, w in A(i)) for i in nat):
                                y: all(implies(i < n, w in A(i)) for i in nat)
                                for i in nat:
                                    if i < n:
                                        o: i < n
                                        v1: ({w for w in a if True} if i == k else A(i)) == A(i) = by(v, o)
                                        y1: w in A(i) = by(y, o)
                                        two: w in ({w for w in a if True} if i == k else A(i)) = by(v1, y1)
                            f: all(implies(i < n, w in ({w for w in a if True} if i == k else A(i))) for i in nat) == all(implies(i < n, w in A(i)) for i in nat) = L.iffI
                            s: (w in {w for w in a if all(implies(i < n, w in ({w for w in a if True} if i == k else A(i))) for i in nat)}) == (w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) = by(auto, m1, m2, f)
                        t1: P({w for w in a if all(implies(i < n, w in ({w for w in a if True} if i == k else A(i))) for i in nat)}) == P({w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) = L.prob_same(s)
                        for i in nat:
                            if i < n:
                                o: i < n
                                v1: ({w for w in a if True} if i == k else A(i)) == A(i) = by(v, o)
                                t2: P({w for w in a if True} if i == k else A(i)) == P(A(i)) == P(A(i)) = by(v1, L.eq_refl)
                        t3: pprod(lambda i: P({w for w in a if True} if i == k else A(i)), n) == pprod(lambda i: P(A(i)), n) = pprod_cong(t2)
                        r: P({w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) == pprod(lambda i: P(A(i)), n) = linarith(qu, t1, t3)
                    r: P({w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) == pprod(lambda i: P(A(i)), n) = auto


@theorem(theory="product_probability")
def indep_generated(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], A: Fn[nat, Set[a]], n: nat):
    "Independent variables generate independent events."
    x, g = given(indep(M, P, X), all(implies(i < n, event_of(X(i), A(i))) for i in nat))
    show(P({w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) == pprod(lambda i: P(A(i)), n))
    for w in a:
        m1: (w in {w for w in a if True}) == True = L.member_collect
        ut: w in {w for w in a if True} = by(auto, m1)
    for i in nat:
        if i < n:
            o: i < n
            v: (A(i) if i < n else {w for w in a if True}) == A(i) = L.if_P(o)
            g1: event_of(X(i), A(i)) = by(g, o)
            g2: event_of(X(i), A(i) if i < n else {w for w in a if True}) = by(v, g1)
            z: (i < n and event_of(X(i), A(i) if i < n else {w for w in a if True})) or (any(all((w in (A(i) if i < n else {w for w in a if True})) == (X(i, w) <= c) for w in a) for c in real) or all(w in (A(i) if i < n else {w for w in a if True}) for w in a)) = by(auto, o, g2)
        else:
            o: ~(i < n)
            v: (A(i) if i < n else {w for w in a if True}) == {w for w in a if True} = L.if_not_P(o)
            for w in a:
                u1: w in {w for w in a if True} = ut
                u2: w in (A(i) if i < n else {w for w in a if True}) = by(v, u1)
            z: (i < n and event_of(X(i), A(i) if i < n else {w for w in a if True})) or (any(all((w in (A(i) if i < n else {w for w in a if True})) == (X(i, w) <= c) for w in a) for c in real) or all(w in (A(i) if i < n else {w for w in a if True}) for w in a)) = by(auto, u2)
        zz: (i < n and event_of(X(i), A(i) if i < n else {w for w in a if True})) or (any(all((w in (A(i) if i < n else {w for w in a if True})) == (X(i, w) <= c) for w in a) for c in real) or all(w in (A(i) if i < n else {w for w in a if True}) for w in a)) = auto
    q = indep_upto(M, P, X, n, n, x)
    qa = q(lambda i: A(i) if i < n else {w for w in a if True})
    r: P({w for w in a if all(implies(i < n, w in (A(i) if i < n else {w for w in a if True})) for i in nat)}) == pprod(lambda i: P(A(i) if i < n else {w for w in a if True}), n) = by(qa, zz)
    for i in nat:
        if i < n:
            o: i < n
            v: (A(i) if i < n else {w for w in a if True}) == A(i) = L.if_P(o)
            t: P(A(i) if i < n else {w for w in a if True}) == P(A(i)) == P(A(i)) = by(v, L.eq_refl)
    c: pprod(lambda i: P(A(i) if i < n else {w for w in a if True}), n) == pprod(lambda i: P(A(i)), n) = pprod_cong(t)
    for w in a:
        m1: (w in {w for w in a if all(implies(i < n, w in (A(i) if i < n else {w for w in a if True})) for i in nat)}) == all(implies(i < n, w in (A(i) if i < n else {w for w in a if True})) for i in nat) = L.member_collect
        m2: (w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) == all(implies(i < n, w in A(i)) for i in nat) = L.member_collect
        for i in nat:
            if i < n:
                o: i < n
                v: (A(i) if i < n else {w for w in a if True}) == A(i) = L.if_P(o)
                e: (w in (A(i) if i < n else {w for w in a if True})) == (w in A(i)) == (w in A(i)) = by(v, L.eq_refl)
        if all(implies(i < n, w in (A(i) if i < n else {w for w in a if True})) for i in nat):
            y: all(implies(i < n, w in (A(i) if i < n else {w for w in a if True})) for i in nat)
            for i in nat:
                if i < n:
                    o: i < n
                    y1: w in (A(i) if i < n else {w for w in a if True}) = by(y, o)
                    y2: (w in (A(i) if i < n else {w for w in a if True})) == (w in A(i)) = by(e, o)
                    one: w in A(i) = by(auto, y1, y2)
        if all(implies(i < n, w in A(i)) for i in nat):
            y: all(implies(i < n, w in A(i)) for i in nat)
            for i in nat:
                if i < n:
                    o: i < n
                    y1: w in A(i) = by(y, o)
                    y2: (w in (A(i) if i < n else {w for w in a if True})) == (w in A(i)) = by(e, o)
                    two: w in (A(i) if i < n else {w for w in a if True}) = by(auto, y1, y2)
        f: all(implies(i < n, w in (A(i) if i < n else {w for w in a if True})) for i in nat) == all(implies(i < n, w in A(i)) for i in nat) = L.iffI
        s: (w in {w for w in a if all(implies(i < n, w in (A(i) if i < n else {w for w in a if True})) for i in nat)}) == (w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) = by(auto, m1, m2, f)
    p: P({w for w in a if all(implies(i < n, w in (A(i) if i < n else {w for w in a if True})) for i in nat)}) == P({w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) = L.prob_same(s)
    return linarith(r, c, p)


@theorem(theory="product_probability")
def weighted_layers(M: Set[Set[a]], P: Fn[Set[a], real], U: Fn[a, real], W: Fn[a, real], R: real, d: real, n: nat):
    hp, h = given(prob_space(M, P), all(has_expect(M, P, lambda w: W(w) if c < U(w) else 0, P({w for w in a if c < U(w)}) * R) for c in real))
    show(has_expect(M, P, lambda w: psum(lambda i: d if real(i) * d < U(w) else 0, n) * W(w), psum(lambda i: d * P({w for w in a if real(i) * d < U(w)}), n) * R))
    match n:
        case 0:
            c: has_expect(M, P, lambda w: real(0), real(0)) = L.expect_const(hp)
            for w in a:
                e: psum(lambda i: d if real(i) * d < U(w) else 0, 0) == 0 = L.psum_def_1
                e1: psum(lambda i: d if real(i) * d < U(w) else 0, 0) * W(w) == 0 * W(w) == 0 = by(e, ring)
                e2: 0 == psum(lambda i: d if real(i) * d < U(w) else 0, 0) * W(w) = linarith(e1)
            f: psum(lambda i: d * P({w for w in a if real(i) * d < U(w)}), 0) == 0 = L.psum_def_1
            f1: psum(lambda i: d * P({w for w in a if real(i) * d < U(w)}), 0) * R == 0 * R == 0 = by(f, ring)
            f2: 0 == psum(lambda i: d * P({w for w in a if real(i) * d < U(w)}), 0) * R = linarith(f1)
            r = L.expect_same(c, e2, f2)
        case Suc(k):
            ih: has_expect(M, P, lambda w: psum(lambda i: d if real(i) * d < U(w) else 0, k) * W(w), psum(lambda i: d * P({w for w in a if real(i) * d < U(w)}), k) * R) = weighted_layers(M, P, U, W, R, d, k)
            h1: has_expect(M, P, lambda w: W(w) if real(k) * d < U(w) else 0, P({w for w in a if real(k) * d < U(w)}) * R) = h
            h2: has_expect(M, P, lambda w: d * (W(w) if real(k) * d < U(w) else 0), d * (P({w for w in a if real(k) * d < U(w)}) * R)) = L.expect_scale(h1)
            h3: has_expect(M, P, lambda w: psum(lambda i: d if real(i) * d < U(w) else 0, k) * W(w) + d * (W(w) if real(k) * d < U(w) else 0), psum(lambda i: d * P({w for w in a if real(i) * d < U(w)}), k) * R + d * (P({w for w in a if real(k) * d < U(w)}) * R)) = L.expect_add(ih, h2)
            for w in a:
                s: psum(lambda i: d if real(i) * d < U(w) else 0, Suc(k)) == psum(lambda i: d if real(i) * d < U(w) else 0, k) + (d if real(k) * d < U(w) else 0) = L.psum_def_2
                if real(k) * d < U(w):
                    y: real(k) * d < U(w)
                    v1: (d if real(k) * d < U(w) else real(0)) == d = L.if_P(y)
                    v2: (W(w) if real(k) * d < U(w) else real(0)) == W(w) = L.if_P(y)
                    t: psum(lambda i: d if real(i) * d < U(w) else 0, Suc(k)) == psum(lambda i: d if real(i) * d < U(w) else 0, k) + d = linarith(s, v1)
                    t1: psum(lambda i: d if real(i) * d < U(w) else 0, Suc(k)) * W(w) == (psum(lambda i: d if real(i) * d < U(w) else 0, k) + d) * W(w) == psum(lambda i: d if real(i) * d < U(w) else 0, k) * W(w) + d * W(w) = by(t, ring)
                    t2: d * (W(w) if real(k) * d < U(w) else real(0)) == d * W(w) == d * W(w) = by(v2, L.eq_refl)
                    q: psum(lambda i: d if real(i) * d < U(w) else 0, k) * W(w) + d * (W(w) if real(k) * d < U(w) else 0) == psum(lambda i: d if real(i) * d < U(w) else 0, Suc(k)) * W(w) = linarith(t1, t2)
                else:
                    y: ~(real(k) * d < U(w))
                    v1: (d if real(k) * d < U(w) else real(0)) == 0 = L.if_not_P(y)
                    v2: (W(w) if real(k) * d < U(w) else real(0)) == 0 = L.if_not_P(y)
                    t: psum(lambda i: d if real(i) * d < U(w) else 0, Suc(k)) == psum(lambda i: d if real(i) * d < U(w) else 0, k) = linarith(s, v1)
                    t1: psum(lambda i: d if real(i) * d < U(w) else 0, Suc(k)) * W(w) == psum(lambda i: d if real(i) * d < U(w) else 0, k) * W(w) == psum(lambda i: d if real(i) * d < U(w) else 0, k) * W(w) = by(t, L.eq_refl)
                    t2: d * (W(w) if real(k) * d < U(w) else real(0)) == d * 0 == 0 = by(v2, ring)
                    q: psum(lambda i: d if real(i) * d < U(w) else 0, k) * W(w) + d * (W(w) if real(k) * d < U(w) else 0) == psum(lambda i: d if real(i) * d < U(w) else 0, Suc(k)) * W(w) = linarith(t1, t2)
                q: psum(lambda i: d if real(i) * d < U(w) else 0, k) * W(w) + d * (W(w) if real(k) * d < U(w) else 0) == psum(lambda i: d if real(i) * d < U(w) else 0, Suc(k)) * W(w) = auto
            s2: psum(lambda i: d * P({w for w in a if real(i) * d < U(w)}), Suc(k)) == psum(lambda i: d * P({w for w in a if real(i) * d < U(w)}), k) + d * P({w for w in a if real(k) * d < U(w)}) = L.psum_def_2
            s3: psum(lambda i: d * P({w for w in a if real(i) * d < U(w)}), Suc(k)) * R == (psum(lambda i: d * P({w for w in a if real(i) * d < U(w)}), k) + d * P({w for w in a if real(k) * d < U(w)})) * R == psum(lambda i: d * P({w for w in a if real(i) * d < U(w)}), k) * R + d * (P({w for w in a if real(k) * d < U(w)}) * R) = by(s2, ring)
            s4: psum(lambda i: d * P({w for w in a if real(i) * d < U(w)}), k) * R + d * (P({w for w in a if real(k) * d < U(w)}) * R) == psum(lambda i: d * P({w for w in a if real(i) * d < U(w)}), Suc(k)) * R = linarith(s3)
            r = L.expect_same(h3, q, s4)


@theorem(theory="product_probability")
def mul_right(x: real, y: real, z: real):
    h, p = given(x <= y, 0 <= z)
    show(x * z <= y * z)
    d: 0 <= y - x = linarith(h)
    e: 0 <= (y - x) * z = L.real_le_mul(d, p)
    r: (y - x) * z == y * z - x * z = ring
    return linarith(e, r)


@theorem(theory="product_probability")
def close_enough(x: real, y: real, R: real):
    r0, h = given(0 <= R, all(x <= y + real(1) / (real(k) + 1) * R and y <= x + real(1) / (real(k) + 1) * R for k in nat))
    show(x == y)
    if ~(x == y):
        ne: ~(x == y)
        p0: 0 < abs(x - y) = arith(ne)
        p1: 0 < R + 1 = arith(r0)
        pos: 0 < abs(x - y) / (R + 1) = L.real_lt_div(p0, p1)
        N, sm = choose(L.small_inverse(pos))
        rr: N <= N = linarith
        s1: real(1) / (real(N) + 1) < abs(x - y) / (R + 1) = by(sm, rr)
        nz: ~(R + 1 == 0) = by(arith, r0)
        q: abs(x - y) / (R + 1) * (R + 1) == abs(x - y) = L.real_div_rmul(nz)
        g0: 0 < abs(x - y) / (R + 1) - real(1) / (real(N) + 1) = linarith(s1)
        g1: 0 < (abs(x - y) / (R + 1) - real(1) / (real(N) + 1)) * (R + 1) = L.real_lt_mul(g0, p1)
        g2: (abs(x - y) / (R + 1) - real(1) / (real(N) + 1)) * (R + 1) == abs(x - y) / (R + 1) * (R + 1) - real(1) / (real(N) + 1) * (R + 1) = ring
        s2: real(1) / (real(N) + 1) * (R + 1) < abs(x - y) / (R + 1) * (R + 1) = linarith(g1, g2)
        s3: real(1) / (real(N) + 1) * (R + 1) == real(1) / (real(N) + 1) * R + real(1) / (real(N) + 1) = ring
        d0: 0 < real(1) / (real(N) + 1) = L.small_inverse_pos
        hn: x <= y + real(1) / (real(N) + 1) * R and y <= x + real(1) / (real(N) + 1) * R = h
        h1 = L.conjD1(hn)
        h2 = L.conjD2(hn)
        s4: real(1) / (real(N) + 1) * R < abs(x - y) = linarith(q, s2, s3, d0)
        bad: False = arith(s4, h1, h2)
    return auto


@theorem(theory="product_probability")
def weighted_bounded(M: Set[Set[a]], P: Fn[Set[a], real], U: Fn[a, real], W: Fn[a, real], p: real, R: real, K: real):
    u, u0, uk, w0, wr, h = given(has_expect(M, P, U, p), all(0 <= U(w) for w in a), all(U(w) <= K for w in a), all(0 <= W(w) for w in a), has_expect(M, P, W, R),
                                 all(has_expect(M, P, lambda w: W(w) if c < U(w) else 0, P({w for w in a if c < U(w)}) * R) for c in real))
    show(has_expect(M, P, lambda w: U(w) * W(w), p * R))
    hp = L.expect_space(u)
    sg = L.prob_space_sigma(hp)
    r0: 0 <= R = L.expect_nonneg(wr, w0)
    rm: random_var(M, lambda w: U(w) * W(w)) = L.rv_mult(sg, L.expect_rv(u), L.expect_rv(wr))
    kw: has_expect(M, P, lambda w: K * W(w), K * R) = L.expect_scale(wr)
    for w in a:
        a1: 0 <= U(w) = u0
        a2: U(w) <= K = uk
        a3: 0 <= W(w) = w0
        a4: 0 <= U(w) * W(w) = L.real_le_mul(a1, a3)
        a5: 0 <= K - U(w) = linarith(a2)
        a6: 0 <= (K - U(w)) * W(w) = L.real_le_mul(a5, a3)
        a7: (K - U(w)) * W(w) == K * W(w) - U(w) * W(w) = ring
        b1: U(w) * W(w) <= K * W(w) = linarith(a6, a7)
        b2: -(K * W(w)) <= U(w) * W(w) = linarith(a4, b1)
    z, hz = choose(L.expect_dominated(rm, kw, b2, b1))
    for k in nat:
        gr: any(K <= real(n) * (real(1) / (real(k) + 1)) for n in nat) = grid
    ns: any(all(K <= real(n(k)) * (real(1) / (real(k) + 1)) for k in nat) for n in indices) = by(L.skolem_thm, gr)
    n, hn = choose(ns)
    for k in nat:
        d0: 0 < real(1) / (real(k) + 1) = L.small_inverse_pos
        gn: K <= real(n(k)) * (real(1) / (real(k) + 1)) = hn
        for w in a:
            a2: U(w) <= K = uk
            a8: U(w) <= real(n(k)) * (real(1) / (real(k) + 1)) = linarith(a2, gn)
        lc: p <= psum(lambda i: real(1) / (real(k) + 1) * P({w for w in a if real(i) * (real(1) / (real(k) + 1)) < U(w)}), n(k)) and psum(lambda i: real(1) / (real(k) + 1) * P({w for w in a if real(i) * (real(1) / (real(k) + 1)) < U(w)}), n(k)) <= p + real(1) / (real(k) + 1) = layer_cake(u, u0, a8, d0)
        l1 = L.conjD1(lc)
        l2 = L.conjD2(lc)
        wl: has_expect(M, P, lambda w: psum(lambda i: real(1) / (real(k) + 1) if real(i) * (real(1) / (real(k) + 1)) < U(w) else 0, n(k)) * W(w), psum(lambda i: real(1) / (real(k) + 1) * P({w for w in a if real(i) * (real(1) / (real(k) + 1)) < U(w)}), n(k)) * R) = weighted_layers(hp, h)
        for w in a:
            a1: 0 <= U(w) = u0
            a3: 0 <= W(w) = w0
            a9: U(w) <= real(n(k)) * (real(1) / (real(k) + 1)) = a8
            st = L.conjD2(step_sum(U(w), real(1) / (real(k) + 1), n(k), a1, d0))
            s1: U(w) <= psum(lambda i: real(1) / (real(k) + 1) if real(i) * (real(1) / (real(k) + 1)) < U(w) else 0, n(k)) and psum(lambda i: real(1) / (real(k) + 1) if real(i) * (real(1) / (real(k) + 1)) < U(w) else 0, n(k)) <= U(w) + real(1) / (real(k) + 1) = by(st, a9)
            s2 = L.conjD1(s1)
            s3 = L.conjD2(s1)
            t1: U(w) * W(w) <= psum(lambda i: real(1) / (real(k) + 1) if real(i) * (real(1) / (real(k) + 1)) < U(w) else 0, n(k)) * W(w) = mul_right(s2, a3)
            t2: psum(lambda i: real(1) / (real(k) + 1) if real(i) * (real(1) / (real(k) + 1)) < U(w) else 0, n(k)) * W(w) <= (U(w) + real(1) / (real(k) + 1)) * W(w) = mul_right(s3, a3)
            t3: (U(w) + real(1) / (real(k) + 1)) * W(w) == U(w) * W(w) + real(1) / (real(k) + 1) * W(w) = ring
            t4: psum(lambda i: real(1) / (real(k) + 1) if real(i) * (real(1) / (real(k) + 1)) < U(w) else 0, n(k)) * W(w) <= U(w) * W(w) + real(1) / (real(k) + 1) * W(w) = linarith(t2, t3)
        sw: has_expect(M, P, lambda w: real(1) / (real(k) + 1) * W(w), real(1) / (real(k) + 1) * R) = L.expect_scale(wr)
        up: has_expect(M, P, lambda w: U(w) * W(w) + real(1) / (real(k) + 1) * W(w), z + real(1) / (real(k) + 1) * R) = L.expect_add(hz, sw)
        m1: z <= psum(lambda i: real(1) / (real(k) + 1) * P({w for w in a if real(i) * (real(1) / (real(k) + 1)) < U(w)}), n(k)) * R = L.expect_mono(hz, wl, t1)
        m2: psum(lambda i: real(1) / (real(k) + 1) * P({w for w in a if real(i) * (real(1) / (real(k) + 1)) < U(w)}), n(k)) * R <= z + real(1) / (real(k) + 1) * R = L.expect_mono(wl, up, t4)
        m3: p * R <= psum(lambda i: real(1) / (real(k) + 1) * P({w for w in a if real(i) * (real(1) / (real(k) + 1)) < U(w)}), n(k)) * R = mul_right(l1, r0)
        m4: psum(lambda i: real(1) / (real(k) + 1) * P({w for w in a if real(i) * (real(1) / (real(k) + 1)) < U(w)}), n(k)) * R <= (p + real(1) / (real(k) + 1)) * R = mul_right(l2, r0)
        m5: (p + real(1) / (real(k) + 1)) * R == p * R + real(1) / (real(k) + 1) * R = ring
        c1: z <= p * R + real(1) / (real(k) + 1) * R = linarith(m1, m4, m5)
        c2: p * R <= z + real(1) / (real(k) + 1) * R = linarith(m2, m3)
        c3 = L.conjI(c1, c2)
    eq: z == p * R = close_enough(r0, c3)
    for w in a:
        rf: U(w) * W(w) == U(w) * W(w) = L.eq_refl
    return L.expect_same(hz, rf, eq)


@theorem(theory="product_probability")
def if_same(p: bool, q: bool, x: real):
    h = given(p == q)
    show((x if p else 0) == (x if q else 0))
    if p:
        y: p
        y1: q = by(auto, h, y)
        v1: (x if p else real(0)) == x = L.if_P(y)
        v2: (x if q else real(0)) == x = L.if_P(y1)
        r: (x if p else 0) == (x if q else 0) = linarith(v1, v2)
    else:
        y: ~(p)
        y1: ~(q) = by(auto, h, y)
        v1: (x if p else real(0)) == 0 = L.if_not_P(y)
        v2: (x if q else real(0)) == 0 = L.if_not_P(y1)
        r: (x if p else 0) == (x if q else 0) = linarith(v1, v2)


@theorem(theory="product_probability")
def truncation_limit(x: real):
    show(seq_lim(lambda m: min(x, real(m)), x))
    N, hn = choose(L.real_arch_simple(x=x))
    for e in real:
        if 0 < e:
            pos: 0 < e
            for m in nat:
                if N <= m:
                    o: N <= m
                    o1: real(N) <= real(m) = by(L.real_of_nat_le, o)
                    o2: abs(min(x, real(m)) - x) < e = arith(pos, o1, hn)
            _: any(all(implies(N <= m, abs(min(x, real(m)) - x) < e) for m in nat) for N in nat) = by(o2, witness=N)
    return L.seq_lim_def


@theorem(theory="product_probability")
def weighted_product(M: Set[Set[a]], P: Fn[Set[a], real], U: Fn[a, real], W: Fn[a, real], p: real, R: real):
    "If every layer of ``U`` is uncorrelated with ``W``, so is ``U``."
    u, u0, w0, wr, h = given(has_expect(M, P, U, p), all(0 <= U(w) for w in a), all(0 <= W(w) for w in a), has_expect(M, P, W, R),
                             all(has_expect(M, P, lambda w: W(w) if c < U(w) else 0, P({w for w in a if c < U(w)}) * R) for c in real))
    show(has_expect(M, P, lambda w: U(w) * W(w), p * R))
    hp = L.expect_space(u)
    sg = L.prob_space_sigma(hp)
    ur = L.expect_rv(u)
    for m in nat:
        m0: 0 <= real(m) = L.real_pos
        cr: random_var(M, lambda w: real(m)) = L.rv_const(sg)
        t: random_var(M, lambda w: min(U(w), real(m))) = L.rv_min(sg, ur, cr)
        for w in a:
            u1: 0 <= U(w) = u0
            t1: -(U(w)) <= min(U(w), real(m)) = arith(u1, m0)
            t2: min(U(w), real(m)) <= U(w) = arith
        ex: any(has_expect(M, P, lambda w: min(U(w), real(m)), z) for z in real) = L.expect_dominated(t, u, t1, t2)
    qs: any(all(has_expect(M, P, lambda w: min(U(w), real(m)), q(m)) for m in nat) for q in coefficients) = by(L.skolem_thm, ex)
    q, hq = choose(qs)
    for m in nat:
        m0: 0 <= real(m) = L.real_pos
        sm: Suc(m) == m + 1 = linarith
        rm: real(Suc(m)) == real(m + 1) == real(m) + real(nat(1)) == real(m) + 1 = by(sm, L.real_of_nat_add, L.real_one_def)
        for w in a:
            g1: min(U(w), real(m)) <= min(U(w), real(Suc(m))) = arith(rm)
        e1: has_expect(M, P, lambda w: min(U(w), real(m)), q(m)) = hq
        e2: has_expect(M, P, lambda w: min(U(w), real(Suc(m))), q(Suc(m))) = hq
        qi: q(m) <= q(Suc(m)) = L.expect_mono(e1, e2, g1)
        for w in a:
            g2: min(U(w), real(m)) <= U(w) = arith
        qb: q(m) <= p = L.expect_mono(e1, u, g2)
    for w in a:
        lm: seq_lim(lambda m: min(U(w), real(m)), U(w)) = truncation_limit
    l, hl = choose(L.seq_lim_increasing(qi, qb))
    hl1 = L.conjD1(hl)
    ul: has_expect(M, P, U, l) = L.expect_monotone(hq, g1, lm, hl1)
    lp: l == p = L.expect_unique(ul, u)
    ql: seq_lim(q, p) = by(lp, hl1)
    r0: 0 <= R = L.expect_nonneg(wr, w0)
    for m in nat:
        m0: 0 <= real(m) = L.real_pos
        e1: has_expect(M, P, lambda w: min(U(w), real(m)), q(m)) = hq
        for w in a:
            u1: 0 <= U(w) = u0
            k1: 0 <= min(U(w), real(m)) = arith(u1, m0)
        for w in a:
            k2: min(U(w), real(m)) <= real(m) = arith
        for c in real:
            if c < real(m):
                y: c < real(m)
                hc: has_expect(M, P, lambda w: W(w) if c < U(w) else 0, P({w for w in a if c < U(w)}) * R) = h
                for w in a:
                    s1: (c < U(w)) == (c < min(U(w), real(m))) = arith(y)
                    s3: (W(w) if c < U(w) else 0) == (W(w) if c < min(U(w), real(m)) else 0) = if_same(s1)
                    n1: (w in {w for w in a if c < U(w)}) == (c < U(w)) = L.member_collect
                    n2: (w in {w for w in a if c < min(U(w), real(m))}) == (c < min(U(w), real(m))) = L.member_collect
                    s4: (w in {w for w in a if c < U(w)}) == (w in {w for w in a if c < min(U(w), real(m))}) = by(auto, n1, n2, s1)
                s5: P({w for w in a if c < U(w)}) == P({w for w in a if c < min(U(w), real(m))}) = L.prob_same(s4)
                s6: P({w for w in a if c < U(w)}) * R == P({w for w in a if c < min(U(w), real(m))}) * R == P({w for w in a if c < min(U(w), real(m))}) * R = by(s5, L.eq_refl)
                f: has_expect(M, P, lambda w: W(w) if c < min(U(w), real(m)) else 0, P({w for w in a if c < min(U(w), real(m))}) * R) = L.expect_same(hc, s3, s6)
            else:
                y: ~(c < real(m))
                z0: has_expect(M, P, lambda w: real(0), real(0)) = L.expect_const(hp)
                for w in a:
                    s1: ~(c < min(U(w), real(m))) = arith(y)
                    s2: (W(w) if c < min(U(w), real(m)) else real(0)) == 0 = L.if_not_P(s1)
                    s3: 0 == (W(w) if c < min(U(w), real(m)) else 0) = linarith(s2)
                    n2: (w in {w for w in a if c < min(U(w), real(m))}) == (c < min(U(w), real(m))) = L.member_collect
                    s4: ~(w in {w for w in a if c < min(U(w), real(m))}) = by(auto, n2, s1)
                s5: P({w for w in a if c < min(U(w), real(m))}) == 0 = L.prob_none(hp, s4)
                s6: P({w for w in a if c < min(U(w), real(m))}) * R == 0 * R == 0 = by(s5, ring)
                s7: 0 == P({w for w in a if c < min(U(w), real(m))}) * R = linarith(s6)
                f: has_expect(M, P, lambda w: W(w) if c < min(U(w), real(m)) else 0, P({w for w in a if c < min(U(w), real(m))}) * R) = L.expect_same(z0, s3, s7)
            f: has_expect(M, P, lambda w: W(w) if c < min(U(w), real(m)) else 0, P({w for w in a if c < min(U(w), real(m))}) * R) = auto
        b: has_expect(M, P, lambda w: min(U(w), real(m)) * W(w), q(m) * R) = weighted_bounded(e1, k1, k2, w0, wr, f)
    for m in nat:
        for w in a:
            j1: min(U(w), real(m)) <= min(U(w), real(Suc(m))) = g1
            j2: 0 <= W(w) = w0
            j3: min(U(w), real(m)) * W(w) <= min(U(w), real(Suc(m))) * W(w) = mul_right(j1, j2)
    for w in a:
        i1: seq_lim(lambda m: min(U(w), real(m)), U(w)) = lm
        i2: seq_lim(lambda m: W(w) * min(U(w), real(m)), W(w) * U(w)) = L.seq_lim_scale(i1)
        for m in nat:
            i3: W(w) * min(U(w), real(m)) == min(U(w), real(m)) * W(w) = ring
        i4: seq_lim(lambda m: min(U(w), real(m)) * W(w), W(w) * U(w)) = L.seq_lim_same(i2, i3)
        i5: W(w) * U(w) == U(w) * W(w) = ring
        i6: seq_lim(lambda m: min(U(w), real(m)) * W(w), U(w) * W(w)) = by(i5, i4)
    x2: seq_lim(lambda m: R * q(m), R * p) = L.seq_lim_scale(ql)
    for m in nat:
        x3: R * q(m) == q(m) * R = ring
    x4: seq_lim(lambda m: q(m) * R, R * p) = L.seq_lim_same(x2, x3)
    x5: R * p == p * R = ring
    x6: seq_lim(lambda m: q(m) * R, p * R) = by(x5, x4)
    return L.expect_monotone(b, j3, i6, x6)


@theorem(theory="product_probability")
def pprod_put(x: real, u: Fn[nat, real], k: nat, n: nat):
    l = given(k < n)
    show(pprod(lambda i: x if i == k else u(i), n) == x * pprod(lambda i: 1 if i == k else u(i), n))

    def g(i: nat):
        return x if i == k else u(i)

    p: pprod(lambda i: x if i == k else u(i), n) == (x if k == k else u(k)) * pprod(lambda i: 1 if i == k else (x if i == k else u(i)), n) = pprod_pull(l, u=g)
    kk: k == k = L.eq_refl
    v: (x if k == k else u(k)) == x = L.if_P(kk)
    for i in nat:
        if i == k:
            y: i == k
            v1: (real(1) if i == k else (x if i == k else u(i))) == 1 = L.if_P(y)
            v2: (real(1) if i == k else u(i)) == 1 = L.if_P(y)
            t: (1 if i == k else (x if i == k else u(i))) == (1 if i == k else u(i)) = linarith(v1, v2)
        else:
            y: ~(i == k)
            v1: (real(1) if i == k else (x if i == k else u(i))) == (x if i == k else u(i)) = L.if_not_P(y)
            v2: (real(1) if i == k else u(i)) == u(i) = L.if_not_P(y)
            v3: (x if i == k else u(i)) == u(i) = L.if_not_P(y)
            t: (1 if i == k else (x if i == k else u(i))) == (1 if i == k else u(i)) = linarith(v1, v2, v3)
        t: (1 if i == k else (x if i == k else u(i))) == (1 if i == k else u(i)) = auto
        t1: implies(i < n, (1 if i == k else (x if i == k else u(i))) == (1 if i == k else u(i))) = by(auto, t)
    c: pprod(lambda i: 1 if i == k else (x if i == k else u(i)), n) == pprod(lambda i: 1 if i == k else u(i), n) = pprod_cong(t1)
    q: (x if k == k else u(k)) * pprod(lambda i: 1 if i == k else (x if i == k else u(i)), n) == x * pprod(lambda i: 1 if i == k else u(i), n) == x * pprod(lambda i: 1 if i == k else u(i), n) = by((v, c), L.eq_refl)
    return linarith(p, q)


@theorem(theory="product_probability")
def pprod_out(x: real, u: Fn[nat, real], k: nat, n: nat):
    l = given(~(k < n))
    show(pprod(lambda i: x if i == k else u(i), n) == pprod(u, n))
    for i in nat:
        if i < n:
            o: i < n
            if i == k:
                e: i == k
                o1: k < n = by(e, o)
                bad: False = auto
            y: ~(i == k) = auto
            t: (x if i == k else u(i)) == u(i) = L.if_not_P(y)
    return pprod_cong(t)


@theorem(theory="product_probability")
def pprod_nonneg(u: Fn[nat, real], n: nat):
    h = given(all(0 <= u(i) for i in nat))
    show(0 <= pprod(u, n))
    match n:
        case 0:
            z: pprod(u, 0) == 1 = L.pprod_def_1
            r: 0 <= pprod(u, 0) = linarith(z)
        case Suc(k):
            ih: 0 <= pprod(u, k) = pprod_nonneg(u, k)
            z: pprod(u, Suc(k)) == pprod(u, k) * u(k) = L.pprod_def_2
            h1: 0 <= u(k) = h
            q: 0 <= pprod(u, k) * u(k) = L.real_le_mul(ih, h1)
            r: 0 <= pprod(u, Suc(k)) = linarith(z, q)


@theorem(theory="product_probability")
def event_of_indicator(X: Fn[a, real], A: Set[a], c: real):
    g = given(event_of(X, A))
    show(event_of(X, {w for w in a if c < (real(1) if w in A else real(0))}))
    for C in set_classes:
        if sigma_algebra(C):
            s: sigma_algebra(C)
            if random_var(C, X):
                r: random_var(C, X)
                m: A in C = event_of_in(g, s, r)
                i: random_var(C, lambda w: (real(1) if w in A else real(0))) = L.rv_indicator(s, m)
                t: {w for w in a if c < (real(1) if w in A else real(0))} in C = L.rv_gt(s, i)
        m: implies(sigma_algebra(C), implies(random_var(C, X), {w for w in a if c < (real(1) if w in A else real(0))} in C)) = auto
    return L.event_of_def


@theorem(theory="product_probability")
def pprod_one(n: nat):
    show(pprod(lambda i: real(1), n) == 1)
    match n:
        case 0:
            r: pprod(lambda i: real(1), 0) == 1 = L.pprod_def_1
        case Suc(k):
            ih: pprod(lambda i: real(1), k) == 1 = pprod_one(k)
            z: pprod(lambda i: real(1), Suc(k)) == pprod(lambda i: real(1), k) * 1 = L.pprod_def_2
            r: pprod(lambda i: real(1), Suc(k)) == 1 = linarith(z, ih)


@theorem(theory="product_probability")
def indicator_product(A: Fn[nat, Set[a]], w: a, n: nat):
    show((real(1) if w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)} else real(0)) == pprod(lambda i: (real(1) if w in A(i) else real(0)), n))
    m: (w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) == all(implies(i < n, w in A(i)) for i in nat) = L.member_collect
    if all(implies(i < n, w in A(i)) for i in nat):
        y: all(implies(i < n, w in A(i)) for i in nat)
        y1: w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)} = by(auto, m, y)
        v: (real(1) if w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)} else real(0)) == 1 = L.if_P(y1)
        for i in nat:
            if i < n:
                o: i < n
                y2: w in A(i) = by(y, o)
                t: (real(1) if w in A(i) else real(0)) == 1 = L.if_P(y2)
        q: pprod(lambda i: (real(1) if w in A(i) else real(0)), n) == pprod(lambda i: real(1), n) = pprod_cong(t)
        q1: pprod(lambda i: real(1), n) == 1 = pprod_one
        r: (real(1) if w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)} else real(0)) == pprod(lambda i: (real(1) if w in A(i) else real(0)), n) = linarith(v, q, q1)
    else:
        y: ~(all(implies(i < n, w in A(i)) for i in nat))
        y1: ~(w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) = by(auto, m, y)
        v: (real(1) if w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)} else real(0)) == 0 = L.if_not_P(y1)
        z: any(~(implies(i < n, w in A(i))) for i in nat) = by(L.not_all, y)
        k, hk = choose(z)
        k1: k < n = by(auto, hk)
        k2: ~(w in A(k)) = by(auto, hk)

        def g(i: nat):
            return (real(1) if w in A(i) else real(0))

        p: pprod(lambda i: (real(1) if w in A(i) else real(0)), n) == (real(1) if w in A(k) else real(0)) * pprod(lambda i: 1 if i == k else (real(1) if w in A(i) else real(0)), n) = pprod_pull(k1, u=g)
        p1: (real(1) if w in A(k) else real(0)) == 0 = L.if_not_P(k2)
        p2: (real(1) if w in A(k) else real(0)) * pprod(lambda i: 1 if i == k else (real(1) if w in A(i) else real(0)), n) == 0 * pprod(lambda i: 1 if i == k else (real(1) if w in A(i) else real(0)), n) == 0 = by(p1, ring)
        r: (real(1) if w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)} else real(0)) == pprod(lambda i: (real(1) if w in A(i) else real(0)), n) = linarith(v, p, p2)


@theorem(theory="product_probability")
def prod_indicators(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], A: Fn[nat, Set[a]], n: nat):
    x, g = given(indep(M, P, X), all(event_of(X(i), A(i)) for i in nat))
    show(has_expect(M, P, lambda w: pprod(lambda i: (real(1) if w in A(i) else real(0)), n), pprod(lambda i: P(A(i)), n)))
    x0 = L.indep_def(x)
    hp = L.conjD1(x0)
    xr = L.conjD1(L.conjD2(x0))
    sg = L.prob_space_sigma(hp)
    for i in nat:
        gi: event_of(X(i), A(i)) = g
        ri: random_var(M, X(i)) = xr
        am: A(i) in M = event_of_in(gi, sg, ri)
        gg: implies(i < n, event_of(X(i), A(i))) = by(auto, gi)
        c1: {w for w in a if ~(i < n)} in M = L.event_const(sg)
        c3: {w for w in a if ~(i < n) or w in A(i)} in M = L.event_or(sg, c1, L.event_member(am))
        for w in a:
            j: (~(i < n) or w in A(i)) == implies(i < n, w in A(i)) = auto
        c4: {w for w in a if implies(i < n, w in A(i))} in M = L.event_same(c3, j)
    ev: {w for w in a if all(implies(i < n, w in A(i)) for i in nat)} in M = L.event_all(sg, c4)
    e: has_expect(M, P, lambda w: (real(1) if w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)} else real(0)), P({w for w in a if all(implies(i < n, w in A(i)) for i in nat)})) = L.expect_indicator(hp, ev)
    for w in a:
        q: (real(1) if w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)} else real(0)) == pprod(lambda i: (real(1) if w in A(i) else real(0)), n) = indicator_product
    p = indep_generated(x, gg)
    return L.expect_same(e, q, p)


@theorem(theory="product_probability")
def prod_step(M: Set[Set[a]], P: Fn[Set[a], real], Y: Fn[a, real], V: Fn[nat, a, real], v: Fn[nat, real], k: nat, n: nat):
    l, e, v0, g, q = given(k < n, has_expect(M, P, V(k), v(k)), all(all(0 <= V(i, w) for w in a) for i in nat), all(event_of(Y, {w for w in a if c < V(k, w)}) for c in real),
                           all(implies(event_of(Y, A), has_expect(M, P, lambda w: pprod(lambda i: (real(1) if w in A else real(0)) if i == k else V(i, w), n), pprod(lambda i: P(A) if i == k else v(i), n))) for A in left_sets))
    show(has_expect(M, P, lambda w: pprod(lambda i: V(i, w), n), pprod(v, n)))
    ga: event_of(Y, {w for w in a if True}) = event_of_all
    q1: has_expect(M, P, lambda w: pprod(lambda i: (real(1) if w in {w for w in a if True} else real(0)) if i == k else V(i, w), n), pprod(lambda i: P({w for w in a if True}) if i == k else v(i), n)) = by(q, ga)
    hp = L.expect_space(e)
    for w in a:
        m1: (w in {w for w in a if True}) == True = L.member_collect
        ut: w in {w for w in a if True} = by(auto, m1)
        t1: (real(1) if w in {w for w in a if True} else real(0)) == 1 = L.if_P(ut)

        def u(i: nat):
            return V(i, w)

        t2: pprod(lambda i: (real(1) if w in {w for w in a if True} else real(0)) if i == k else V(i, w), n) == (real(1) if w in {w for w in a if True} else real(0)) * pprod(lambda i: 1 if i == k else V(i, w), n) = pprod_put(l, u=u)
        t3: (real(1) if w in {w for w in a if True} else real(0)) * pprod(lambda i: 1 if i == k else V(i, w), n) == 1 * pprod(lambda i: 1 if i == k else V(i, w), n) == pprod(lambda i: 1 if i == k else V(i, w), n) = by(t1, ring)
        t4: pprod(lambda i: (real(1) if w in {w for w in a if True} else real(0)) if i == k else V(i, w), n) == pprod(lambda i: 1 if i == k else V(i, w), n) = linarith(t2, t3)
    s1: P({w for w in a if True}) == 1 = L.prob_all(hp, ut)
    s2: pprod(lambda i: P({w for w in a if True}) if i == k else v(i), n) == P({w for w in a if True}) * pprod(lambda i: 1 if i == k else v(i), n) = pprod_put(l)
    s3: P({w for w in a if True}) * pprod(lambda i: 1 if i == k else v(i), n) == 1 * pprod(lambda i: 1 if i == k else v(i), n) == pprod(lambda i: 1 if i == k else v(i), n) = by(s1, ring)
    s4: pprod(lambda i: P({w for w in a if True}) if i == k else v(i), n) == pprod(lambda i: 1 if i == k else v(i), n) = linarith(s2, s3)
    wr: has_expect(M, P, lambda w: pprod(lambda i: 1 if i == k else V(i, w), n), pprod(lambda i: 1 if i == k else v(i), n)) = L.expect_same(q1, t4, s4)
    for w in a:
        for i in nat:
            vi: 0 <= V(i, w) = v0
            if i == k:
                y: i == k
                z1: (real(1) if i == k else V(i, w)) == 1 = L.if_P(y)
                z: 0 <= (1 if i == k else V(i, w)) = linarith(z1)
            else:
                y: ~(i == k)
                z1: (real(1) if i == k else V(i, w)) == V(i, w) = L.if_not_P(y)
                z: 0 <= (1 if i == k else V(i, w)) = linarith(z1, vi)
            z: 0 <= (1 if i == k else V(i, w)) = auto
        w0: 0 <= pprod(lambda i: 1 if i == k else V(i, w), n) = pprod_nonneg(z)
    for c in real:
        gc: event_of(Y, {w for w in a if c < V(k, w)}) = g
        q2: has_expect(M, P, lambda w: pprod(lambda i: (real(1) if w in {w for w in a if c < V(k, w)} else real(0)) if i == k else V(i, w), n), pprod(lambda i: P({w for w in a if c < V(k, w)}) if i == k else v(i), n)) = by(q, gc)
        for w in a:
            m1: (w in {w for w in a if c < V(k, w)}) == (c < V(k, w)) = L.member_collect

            def u(i: nat):
                return V(i, w)

            t2: pprod(lambda i: (real(1) if w in {w for w in a if c < V(k, w)} else real(0)) if i == k else V(i, w), n) == (real(1) if w in {w for w in a if c < V(k, w)} else real(0)) * pprod(lambda i: 1 if i == k else V(i, w), n) = pprod_put(l, u=u)
            if c < V(k, w):
                y: c < V(k, w)
                y1: w in {w for w in a if c < V(k, w)} = by(auto, m1, y)
                t1: (real(1) if w in {w for w in a if c < V(k, w)} else real(0)) == 1 = L.if_P(y1)
                t3: (real(1) if w in {w for w in a if c < V(k, w)} else real(0)) * pprod(lambda i: 1 if i == k else V(i, w), n) == 1 * pprod(lambda i: 1 if i == k else V(i, w), n) == pprod(lambda i: 1 if i == k else V(i, w), n) = by(t1, ring)
                t5: (pprod(lambda i: 1 if i == k else V(i, w), n) if c < V(k, w) else real(0)) == pprod(lambda i: 1 if i == k else V(i, w), n) = L.if_P(y)
                t4: pprod(lambda i: (real(1) if w in {w for w in a if c < V(k, w)} else real(0)) if i == k else V(i, w), n) == (pprod(lambda i: 1 if i == k else V(i, w), n) if c < V(k, w) else 0) = linarith(t2, t3, t5)
            else:
                y: ~(c < V(k, w))
                y1: ~(w in {w for w in a if c < V(k, w)}) = by(auto, m1, y)
                t1: (real(1) if w in {w for w in a if c < V(k, w)} else real(0)) == 0 = L.if_not_P(y1)
                t3: (real(1) if w in {w for w in a if c < V(k, w)} else real(0)) * pprod(lambda i: 1 if i == k else V(i, w), n) == 0 * pprod(lambda i: 1 if i == k else V(i, w), n) == 0 = by(t1, ring)
                t5: (pprod(lambda i: 1 if i == k else V(i, w), n) if c < V(k, w) else real(0)) == 0 = L.if_not_P(y)
                t4: pprod(lambda i: (real(1) if w in {w for w in a if c < V(k, w)} else real(0)) if i == k else V(i, w), n) == (pprod(lambda i: 1 if i == k else V(i, w), n) if c < V(k, w) else 0) = linarith(t2, t3, t5)
            t4: pprod(lambda i: (real(1) if w in {w for w in a if c < V(k, w)} else real(0)) if i == k else V(i, w), n) == (pprod(lambda i: 1 if i == k else V(i, w), n) if c < V(k, w) else 0) = auto
        s2: pprod(lambda i: P({w for w in a if c < V(k, w)}) if i == k else v(i), n) == P({w for w in a if c < V(k, w)}) * pprod(lambda i: 1 if i == k else v(i), n) = pprod_put(l)
        lay: has_expect(M, P, lambda w: pprod(lambda i: 1 if i == k else V(i, w), n) if c < V(k, w) else 0, P({w for w in a if c < V(k, w)}) * pprod(lambda i: 1 if i == k else v(i), n)) = L.expect_same(q2, t4, s2)
    for w in a:
        vk: 0 <= V(k, w) = v0
    f: has_expect(M, P, lambda w: V(k, w) * pprod(lambda i: 1 if i == k else V(i, w), n), v(k) * pprod(lambda i: 1 if i == k else v(i), n)) = weighted_product(e, vk, w0, wr, lay)
    for w in a:

        def u(i: nat):
            return V(i, w)

        t2: pprod(lambda i: V(i, w), n) == V(k, w) * pprod(lambda i: 1 if i == k else V(i, w), n) = pprod_pull(l, u=u)
        t3: V(k, w) * pprod(lambda i: 1 if i == k else V(i, w), n) == pprod(lambda i: V(i, w), n) = linarith(t2)
    s2: pprod(v, n) == v(k) * pprod(lambda i: 1 if i == k else v(i), n) = pprod_pull(l)
    s3: v(k) * pprod(lambda i: 1 if i == k else v(i), n) == pprod(v, n) = linarith(s2)
    return L.expect_same(f, t3, s3)


@theorem(theory="product_probability")
def prod_base(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], V: Fn[nat, a, real], v: Fn[nat, real], n: nat):
    x, h = given(indep(M, P, X), all(has_expect(M, P, V(i), v(i)) and all(0 <= V(i, w) for w in a) and all(event_of(X(i), {w for w in a if c < V(i, w)}) for c in real) and (i < 0 or any(event_of(X(i), A) and all(V(i, w) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)) for i in nat))
    show(has_expect(M, P, lambda w: pprod(lambda i: V(i, w), n), pprod(v, n)))
    x0 = L.indep_def(x)
    hp = L.conjD1(x0)
    xr = L.conjD1(L.conjD2(x0))
    sg = L.prob_space_sigma(hp)
    for i in nat:
        hi: has_expect(M, P, V(i), v(i)) and all(0 <= V(i, w) for w in a) and all(event_of(X(i), {w for w in a if c < V(i, w)}) for c in real) and (i < 0 or any(event_of(X(i), A) and all(V(i, w) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)) = h
        o = L.conjD2(L.conjD2(L.conjD2(hi)))
        if i < 0:
            y: i < 0
            bad: False = linarith(y)
        z: ~(i < 0) = auto
        ex: any(event_of(X(i), A) and all(V(i, w) == (real(1) if w in A else real(0)) for w in a) for A in left_sets) = by(auto, o, z)
    sk: any(all(event_of(X(i), A(i)) and all(V(i, w) == (real(1) if w in A(i) else real(0)) for w in a) for i in nat) for A in event_sequences) = by(L.skolem_thm, ex)
    A, ha = choose(sk)
    for i in nat:
        hi: event_of(X(i), A(i)) and all(V(i, w) == (real(1) if w in A(i) else real(0)) for w in a) = ha
        g = L.conjD1(hi)
        gi: event_of(X(i), A(i)) = g
    for i in nat:
        hi: event_of(X(i), A(i)) and all(V(i, w) == (real(1) if w in A(i) else real(0)) for w in a) = ha
        ri: random_var(M, X(i)) = xr
        g1 = L.conjD1(hi)
        g2 = L.conjD2(hi)
        am: A(i) in M = event_of_in(g1, sg, ri)
        e1: has_expect(M, P, lambda w: (real(1) if w in A(i) else real(0)), P(A(i))) = L.expect_indicator(hp, am)
        e2 = L.conjD1(h(i))
        for w in a:
            e30: V(i, w) == (real(1) if w in A(i) else real(0)) = g2
            e3: (real(1) if w in A(i) else real(0)) == V(i, w) = linarith(e30)
        rr: P(A(i)) == P(A(i)) = L.eq_refl
        e4: has_expect(M, P, V(i), P(A(i))) = L.expect_same(e1, e3, rr)
        e5: P(A(i)) == v(i) = L.expect_unique(e4, e2)
        e6: implies(i < n, P(A(i)) == v(i)) = by(auto, e5)
    r: has_expect(M, P, lambda w: pprod(lambda i: (real(1) if w in A(i) else real(0)), n), pprod(lambda i: P(A(i)), n)) = prod_indicators(x, gi)
    c: pprod(lambda i: P(A(i)), n) == pprod(v, n) = pprod_cong(e6)
    for w in a:
        for i in nat:
            hi: event_of(X(i), A(i)) and all(V(i, w) == (real(1) if w in A(i) else real(0)) for w in a) = ha
            g2 = L.conjD2(hi)
            e30: V(i, w) == (real(1) if w in A(i) else real(0)) = g2
            e3: (real(1) if w in A(i) else real(0)) == V(i, w) = linarith(e30)
            e4: implies(i < n, (real(1) if w in A(i) else real(0)) == V(i, w)) = by(auto, e3)
        c1: pprod(lambda i: (real(1) if w in A(i) else real(0)), n) == pprod(lambda i: V(i, w), n) = pprod_cong(e4)
    return L.expect_same(r, c1, c)


@theorem(theory="product_probability")
def event_of_same(X: Fn[a, real], A: Set[a], B: Set[a]):
    g, s = given(event_of(X, A), all((w in A) == (w in B) for w in a))
    show(event_of(X, B))
    for C in set_classes:
        if sigma_algebra(C):
            t: sigma_algebra(C)
            if random_var(C, X):
                r: random_var(C, X)
                m1: A in C = event_of_in(g, t, r)
                m: B in C = L.event_eq(m1, s)
        m: implies(sigma_algebra(C), implies(random_var(C, X), B in C)) = auto
    return L.event_of_def


@theorem(theory="product_probability")
def factor_same(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], V: Fn[a, real], U: Fn[a, real], v: real, u: real, q: bool, r: bool):
    "The conditions on one factor of a product, for an equal factor."
    h, s, t, o = given(has_expect(M, P, V, v) and all(0 <= V(w) for w in a) and all(event_of(X, {w for w in a if c < V(w)}) for c in real) and (q or any(event_of(X, A) and all(V(w) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)),
                       all(V(w) == U(w) for w in a), v == u, implies(q, r))
    show(has_expect(M, P, U, u) and all(0 <= U(w) for w in a) and all(event_of(X, {w for w in a if c < U(w)}) for c in real) and (r or any(event_of(X, A) and all(U(w) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)))
    h1 = L.conjD1(h)
    h2 = L.conjD1(L.conjD2(h))
    h3 = L.conjD1(L.conjD2(L.conjD2(h)))
    h4 = L.conjD2(L.conjD2(L.conjD2(h)))
    k1: has_expect(M, P, U, u) = L.expect_same(h1, s, t)
    for w in a:
        a1: 0 <= V(w) = h2
        a2: V(w) == U(w) = s
        k2: 0 <= U(w) = linarith(a1, a2)
    for c in real:
        for w in a:
            a2: V(w) == U(w) = s
            b1: (w in {w for w in a if c < V(w)}) == (c < V(w)) = L.member_collect
            b2: (w in {w for w in a if c < U(w)}) == (c < U(w)) = L.member_collect
            b3: (c < V(w)) == (c < U(w)) = arith(a2)
            b4: (w in {w for w in a if c < V(w)}) == (w in {w for w in a if c < U(w)}) = by(auto, b1, b2, b3)
        g: event_of(X, {w for w in a if c < V(w)}) = h3
        k3: event_of(X, {w for w in a if c < U(w)}) = event_of_same(g, b4)
    if any(event_of(X, A) and all(V(w) == (real(1) if w in A else real(0)) for w in a) for A in left_sets):
        y: any(event_of(X, A) and all(V(w) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)
        A, ha = choose(y)
        ha1 = L.conjD1(ha)
        ha2 = L.conjD2(ha)
        for w in a:
            a2: V(w) == U(w) = s
            a3: V(w) == (real(1) if w in A else real(0)) = ha2
            a4: U(w) == (real(1) if w in A else real(0)) = linarith(a2, a3)
        a5 = L.conjI(ha1, a4)
        k4: any(event_of(X, A) and all(U(w) == (real(1) if w in A else real(0)) for w in a) for A in left_sets) = by(a5, witness=A)
    k5: r or any(event_of(X, A) and all(U(w) == (real(1) if w in A else real(0)) for w in a) for A in left_sets) = by(auto, h4, o, k4)
    return L.conjI(k1, L.conjI(k2, L.conjI(k3, k5)))


@theorem(theory="product_probability")
def factor_indicator(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], B: Set[a], q: bool):
    hp, x, g = given(prob_space(M, P), random_var(M, X), event_of(X, B))
    show(has_expect(M, P, lambda w: (real(1) if w in B else real(0)), P(B)) and all(0 <= (real(1) if w in B else real(0)) for w in a) and all(event_of(X, {w for w in a if c < (real(1) if w in B else real(0))}) for c in real) and (q or any(event_of(X, A) and all((real(1) if w in B else real(0)) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)))
    sg = L.prob_space_sigma(hp)
    bm: B in M = event_of_in(g, sg, x)
    k1: has_expect(M, P, lambda w: (real(1) if w in B else real(0)), P(B)) = L.expect_indicator(hp, bm)
    for w in a:
        if w in B:
            y: w in B
            v: (real(1) if w in B else real(0)) == 1 = L.if_P(y)
            k2: 0 <= (real(1) if w in B else real(0)) = linarith(v)
        else:
            y: ~(w in B)
            v: (real(1) if w in B else real(0)) == 0 = L.if_not_P(y)
            k2: 0 <= (real(1) if w in B else real(0)) = linarith(v)
        k2: 0 <= (real(1) if w in B else real(0)) = auto
    for c in real:
        k3: event_of(X, {w for w in a if c < (real(1) if w in B else real(0))}) = event_of_indicator(g)
    for w in a:
        r: (real(1) if w in B else real(0)) == (real(1) if w in B else real(0)) = L.eq_refl
    r1 = L.conjI(g, r)
    r2: any(event_of(X, A) and all((real(1) if w in B else real(0)) == (real(1) if w in A else real(0)) for w in a) for A in left_sets) = by(r1, witness=B)
    k5: q or any(event_of(X, A) and all((real(1) if w in B else real(0)) == (real(1) if w in A else real(0)) for w in a) for A in left_sets) = by(auto, r2)
    return L.conjI(k1, L.conjI(k2, L.conjI(k3, k5)))


@theorem(theory="product_probability")
def prod_upto(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], n: nat, k: nat):
    x = given(indep(M, P, X))
    show(all(all(implies(all(has_expect(M, P, V(i), v(i)) and all(0 <= V(i, w) for w in a) and all(event_of(X(i), {w for w in a if c < V(i, w)}) for c in real) and (i < k or any(event_of(X(i), A) and all(V(i, w) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)) for i in nat), has_expect(M, P, lambda w: pprod(lambda i: V(i, w), n), pprod(v, n))) for v in coefficients) for V in variable_sequences))
    match k:
        case 0:
            for V in variable_sequences:
                for v in coefficients:
                    if all(has_expect(M, P, V(i), v(i)) and all(0 <= V(i, w) for w in a) and all(event_of(X(i), {w for w in a if c < V(i, w)}) for c in real) and (i < 0 or any(event_of(X(i), A) and all(V(i, w) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)) for i in nat):
                        h: all(has_expect(M, P, V(i), v(i)) and all(0 <= V(i, w) for w in a) and all(event_of(X(i), {w for w in a if c < V(i, w)}) for c in real) and (i < 0 or any(event_of(X(i), A) and all(V(i, w) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)) for i in nat)
                        r: has_expect(M, P, lambda w: pprod(lambda i: V(i, w), n), pprod(v, n)) = prod_base(x, h)
        case Suc(k):
            ih: all(all(implies(all(has_expect(M, P, V(i), v(i)) and all(0 <= V(i, w) for w in a) and all(event_of(X(i), {w for w in a if c < V(i, w)}) for c in real) and (i < k or any(event_of(X(i), A) and all(V(i, w) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)) for i in nat), has_expect(M, P, lambda w: pprod(lambda i: V(i, w), n), pprod(v, n))) for v in coefficients) for V in variable_sequences) = prod_upto(M, P, X, n, k)
            x0 = L.indep_def(x)
            hp = L.conjD1(x0)
            xr = L.conjD1(L.conjD2(x0))
            for V in variable_sequences:
                for v in coefficients:
                    if all(has_expect(M, P, V(i), v(i)) and all(0 <= V(i, w) for w in a) and all(event_of(X(i), {w for w in a if c < V(i, w)}) for c in real) and (i < Suc(k) or any(event_of(X(i), A) and all(V(i, w) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)) for i in nat):
                        h: all(has_expect(M, P, V(i), v(i)) and all(0 <= V(i, w) for w in a) and all(event_of(X(i), {w for w in a if c < V(i, w)}) for c in real) and (i < Suc(k) or any(event_of(X(i), A) and all(V(i, w) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)) for i in nat)
                        for B in left_sets:
                            if event_of(X(k), B):
                                gb: event_of(X(k), B)
                                for i in nat:
                                    hi: has_expect(M, P, V(i), v(i)) and all(0 <= V(i, w) for w in a) and all(event_of(X(i), {w for w in a if c < V(i, w)}) for c in real) and (i < Suc(k) or any(event_of(X(i), A) and all(V(i, w) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)) = h(i)
                                    if i == k:
                                        e: i == k
                                        ri: random_var(M, X(i)) = xr
                                        gi: event_of(X(i), B) = by(e, gb)
                                        f: has_expect(M, P, lambda w: (real(1) if w in B else real(0)), P(B)) and all(0 <= (real(1) if w in B else real(0)) for w in a) and all(event_of(X(i), {w for w in a if c < (real(1) if w in B else real(0))}) for c in real) and (i < k or any(event_of(X(i), A) and all((real(1) if w in B else real(0)) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)) = factor_indicator(hp, ri, gi)
                                        for w in a:
                                            s0: ((real(1) if w in B else real(0)) if i == k else V(i, w)) == (real(1) if w in B else real(0)) = L.if_P(e)
                                            s: (real(1) if w in B else real(0)) == ((real(1) if w in B else real(0)) if i == k else V(i, w)) = linarith(s0)
                                        t0: (P(B) if i == k else v(i)) == P(B) = L.if_P(e)
                                        t: P(B) == (P(B) if i == k else v(i)) = linarith(t0)
                                        o: implies(i < k, i < k) = auto
                                        z: has_expect(M, P, lambda w: ((real(1) if w in B else real(0)) if i == k else V(i, w)), (P(B) if i == k else v(i))) and all(0 <= ((real(1) if w in B else real(0)) if i == k else V(i, w)) for w in a) and all(event_of(X(i), {w for w in a if c < ((real(1) if w in B else real(0)) if i == k else V(i, w))}) for c in real) and (i < k or any(event_of(X(i), A) and all(((real(1) if w in B else real(0)) if i == k else V(i, w)) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)) = factor_same(f, s, t, o)
                                    else:
                                        e: ~(i == k)
                                        for w in a:
                                            s0: ((real(1) if w in B else real(0)) if i == k else V(i, w)) == V(i, w) = L.if_not_P(e)
                                            s: V(i, w) == ((real(1) if w in B else real(0)) if i == k else V(i, w)) = linarith(s0)
                                        t0: (P(B) if i == k else v(i)) == v(i) = L.if_not_P(e)
                                        t: v(i) == (P(B) if i == k else v(i)) = linarith(t0)
                                        if i < Suc(k):
                                            y: i < Suc(k)
                                            if k <= i:
                                                y1: k <= i
                                                y2: i == k = linarith(y, y1)
                                                bad: False = auto
                                            y3: ~(k <= i) = auto
                                            o: i < k = by(L.not_le, y3)
                                        z: has_expect(M, P, lambda w: ((real(1) if w in B else real(0)) if i == k else V(i, w)), (P(B) if i == k else v(i))) and all(0 <= ((real(1) if w in B else real(0)) if i == k else V(i, w)) for w in a) and all(event_of(X(i), {w for w in a if c < ((real(1) if w in B else real(0)) if i == k else V(i, w))}) for c in real) and (i < k or any(event_of(X(i), A) and all(((real(1) if w in B else real(0)) if i == k else V(i, w)) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)) = factor_same(hi, s, t, o)
                                    z: has_expect(M, P, lambda w: ((real(1) if w in B else real(0)) if i == k else V(i, w)), (P(B) if i == k else v(i))) and all(0 <= ((real(1) if w in B else real(0)) if i == k else V(i, w)) for w in a) and all(event_of(X(i), {w for w in a if c < ((real(1) if w in B else real(0)) if i == k else V(i, w))}) for c in real) and (i < k or any(event_of(X(i), A) and all(((real(1) if w in B else real(0)) if i == k else V(i, w)) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)) = auto
                                i1 = ih(lambda i, w: ((real(1) if w in B else real(0)) if i == k else V(i, w)))
                                i2 = i1(lambda i: (P(B) if i == k else v(i)))
                                q: has_expect(M, P, lambda w: pprod(lambda i: ((real(1) if w in B else real(0)) if i == k else V(i, w)), n), pprod(lambda i: (P(B) if i == k else v(i)), n)) = by(i2, z)
                        if k < n:
                            l: k < n
                            hk: has_expect(M, P, V(k), v(k)) and all(0 <= V(k, w) for w in a) and all(event_of(X(k), {w for w in a if c < V(k, w)}) for c in real) and (k < Suc(k) or any(event_of(X(k), A) and all(V(k, w) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)) = h(k)
                            e1 = L.conjD1(hk)
                            e3 = L.conjD1(L.conjD2(L.conjD2(hk)))
                            for i in nat:
                                hi: has_expect(M, P, V(i), v(i)) and all(0 <= V(i, w) for w in a) and all(event_of(X(i), {w for w in a if c < V(i, w)}) for c in real) and (i < Suc(k) or any(event_of(X(i), A) and all(V(i, w) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)) = h(i)
                                e2: all(0 <= V(i, w) for w in a) = L.conjD1(L.conjD2(hi))
                            r: has_expect(M, P, lambda w: pprod(lambda i: V(i, w), n), pprod(v, n)) = prod_step(l, e1, e2, e3, q)
                        else:
                            l: ~(k < n)
                            ga: event_of(X(k), {w for w in a if True}) = event_of_all
                            q1: has_expect(M, P, lambda w: pprod(lambda i: ((real(1) if w in {w for w in a if True} else real(0)) if i == k else V(i, w)), n), pprod(lambda i: (P({w for w in a if True}) if i == k else v(i)), n)) = by(q, ga)
                            for w in a:

                                def u(i: nat):
                                    return V(i, w)

                                q2: pprod(lambda i: ((real(1) if w in {w for w in a if True} else real(0)) if i == k else V(i, w)), n) == pprod(lambda i: V(i, w), n) = pprod_out(l, u=u)
                            q3: pprod(lambda i: (P({w for w in a if True}) if i == k else v(i)), n) == pprod(v, n) = pprod_out(l)
                            r: has_expect(M, P, lambda w: pprod(lambda i: V(i, w), n), pprod(v, n)) = L.expect_same(q1, q2, q3)
                        r: has_expect(M, P, lambda w: pprod(lambda i: V(i, w), n), pprod(v, n)) = auto


@theorem(theory="product_probability")
def event_of_level(X: Fn[a, real], U: Fn[a, real], c: real):
    "The layers of a variable that is measurable whenever ``X`` is."
    h = given(all(implies(sigma_algebra(C), implies(random_var(C, X), random_var(C, U))) for C in set_classes))
    show(event_of(X, {w for w in a if c < U(w)}))
    for C in set_classes:
        if sigma_algebra(C):
            s: sigma_algebra(C)
            if random_var(C, X):
                r: random_var(C, X)
                u: random_var(C, U) = by(h, s, r)
                m: {w for w in a if c < U(w)} in C = L.rv_gt(s, u)
        m: implies(sigma_algebra(C), implies(random_var(C, X), {w for w in a if c < U(w)} in C)) = auto
    return L.event_of_def


@theorem(theory="product_probability")
def expect_prod(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], U: Fn[nat, a, real], p: Fn[nat, real], n: nat):
    "The expectation of a product of nonnegative functions of independent variables."
    x, e, u0, g = given(indep(M, P, X), all(has_expect(M, P, U(i), p(i)) for i in nat), all(all(0 <= U(i, w) for w in a) for i in nat),
                        all(all(implies(sigma_algebra(C), implies(random_var(C, X(i)), random_var(C, U(i)))) for C in set_classes) for i in nat))
    show(has_expect(M, P, lambda w: pprod(lambda i: U(i, w), n), pprod(p, n)))
    x0 = L.indep_def(x)
    hp = L.conjD1(x0)
    xr = L.conjD1(L.conjD2(x0))
    for i in nat:
        if i < n:
            o: i < n
            for w in a:
                s0: (U(i, w) if i < n else real(1)) == U(i, w) = L.if_P(o)
                s: U(i, w) == (U(i, w) if i < n else real(1)) = linarith(s0)
            t0: (p(i) if i < n else real(1)) == p(i) = L.if_P(o)
            t: p(i) == (p(i) if i < n else real(1)) = linarith(t0)
            h1: has_expect(M, P, U(i), p(i)) = e
            for w in a:
                h2: 0 <= U(i, w) = u0
            for c in real:
                gi: all(implies(sigma_algebra(C), implies(random_var(C, X(i)), random_var(C, U(i)))) for C in set_classes) = g(i)
                h3: event_of(X(i), {w for w in a if c < U(i, w)}) = event_of_level(gi)
            h4: i < n or any(event_of(X(i), A) and all(U(i, w) == (real(1) if w in A else real(0)) for w in a) for A in left_sets) = by(auto, o)
            h5 = L.conjI(h1, L.conjI(h2, L.conjI(h3, h4)))
            oo: implies(i < n, i < n) = auto
            z: has_expect(M, P, lambda w: (U(i, w) if i < n else real(1)), (p(i) if i < n else real(1))) and all(0 <= (U(i, w) if i < n else real(1)) for w in a) and all(event_of(X(i), {w for w in a if c < (U(i, w) if i < n else real(1))}) for c in real) and (i < n or any(event_of(X(i), A) and all((U(i, w) if i < n else real(1)) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)) = factor_same(h5, s, t, oo)
        else:
            o: ~(i < n)
            for w in a:
                m1: (w in {w for w in a if True}) == True = L.member_collect
                ut: w in {w for w in a if True} = by(auto, m1)
                s0: (U(i, w) if i < n else real(1)) == 1 = L.if_not_P(o)
                s1: (real(1) if w in {w for w in a if True} else real(0)) == 1 = L.if_P(ut)
                s: (real(1) if w in {w for w in a if True} else real(0)) == (U(i, w) if i < n else real(1)) = linarith(s0, s1)
            t0: (p(i) if i < n else real(1)) == 1 = L.if_not_P(o)
            t1: P({w for w in a if True}) == 1 = L.prob_all(hp, ut)
            t: P({w for w in a if True}) == (p(i) if i < n else real(1)) = linarith(t0, t1)
            ri: random_var(M, X(i)) = xr
            ga: event_of(X(i), {w for w in a if True}) = event_of_all
            f: has_expect(M, P, lambda w: (real(1) if w in {w for w in a if True} else real(0)), P({w for w in a if True})) and all(0 <= (real(1) if w in {w for w in a if True} else real(0)) for w in a) and all(event_of(X(i), {w for w in a if c < (real(1) if w in {w for w in a if True} else real(0))}) for c in real) and (i < n or any(event_of(X(i), A) and all((real(1) if w in {w for w in a if True} else real(0)) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)) = factor_indicator(hp, ri, ga)
            oo: implies(i < n, i < n) = auto
            z: has_expect(M, P, lambda w: (U(i, w) if i < n else real(1)), (p(i) if i < n else real(1))) and all(0 <= (U(i, w) if i < n else real(1)) for w in a) and all(event_of(X(i), {w for w in a if c < (U(i, w) if i < n else real(1))}) for c in real) and (i < n or any(event_of(X(i), A) and all((U(i, w) if i < n else real(1)) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)) = factor_same(f, s, t, oo)
        z: has_expect(M, P, lambda w: (U(i, w) if i < n else real(1)), (p(i) if i < n else real(1))) and all(0 <= (U(i, w) if i < n else real(1)) for w in a) and all(event_of(X(i), {w for w in a if c < (U(i, w) if i < n else real(1))}) for c in real) and (i < n or any(event_of(X(i), A) and all((U(i, w) if i < n else real(1)) == (real(1) if w in A else real(0)) for w in a) for A in left_sets)) = auto
    q = prod_upto(M, P, X, n, n, x)
    q1 = q(lambda i, w: (U(i, w) if i < n else real(1)))
    q2 = q1(lambda i: (p(i) if i < n else real(1)))
    r: has_expect(M, P, lambda w: pprod(lambda i: (U(i, w) if i < n else real(1)), n), pprod(lambda i: (p(i) if i < n else real(1)), n)) = by(q2, z)
    for w in a:
        for i in nat:
            if i < n:
                o: i < n
                s0: (U(i, w) if i < n else real(1)) == U(i, w) = L.if_P(o)
        c1: pprod(lambda i: (U(i, w) if i < n else real(1)), n) == pprod(lambda i: U(i, w), n) = pprod_cong(s0)
    for i in nat:
        if i < n:
            o: i < n
            t0: (p(i) if i < n else real(1)) == p(i) = L.if_P(o)
    c2: pprod(lambda i: (p(i) if i < n else real(1)), n) == pprod(p, n) = pprod_cong(t0)
    return L.expect_same(r, c1, c2)


@theorem(theory="product_probability")
def joint_min(M: Set[Set[a]], N: Set[Set[b]], F: Fn[a, b, real], c: real):
    "The minimum of a measurable function and a constant is measurable."
    j = given(all(joint_event(M, N, lambda x, y: F(x, y) <= r) for r in real))
    show(all(joint_event(M, N, lambda x, y: min(F(x, y), c) <= r) for r in real))
    for r in real:
        jr: joint_event(M, N, lambda x, y: F(x, y) <= r) = j
        js = L.joint_spaces(jr)
        sm: sigma_algebra(M) = L.conjD1(js)
        sn: sigma_algebra(N) = L.conjD2(js)

        def J(R: Fn[a, b, bool]):
            return joint_event(M, N, R)

        if c <= r:
            le: c <= r
            um: {x for x in a if True} in M = L.event_const(sm)
            un: {y for y in b if True} in N = L.event_const(sn)
            u: joint_event(M, N, lambda x, y: x in {x1 for x1 in a if True} and y in {y1 for y1 in b if True}) = L.joint_event_rectangle(sm, sn, um, un)
            for x in a:
                for y in b:
                    m1: (x in {x1 for x1 in a if True}) == True = L.member_collect
                    m2: (y in {y1 for y1 in b if True}) == True = L.member_collect
                    k0: (min(F(x, y), c) <= r) == (F(x, y) <= r or c <= r) = L.real_min_le
                    k: min(F(x, y), c) <= r = by(auto, k0, le)
                    i: (x in {x1 for x1 in a if True} and y in {y1 for y1 in b if True}) == (min(F(x, y), c) <= r) = by(auto, m1, m2, k)
            res: joint_event(M, N, lambda x, y: min(F(x, y), c) <= r) = L.class_same(u, i, K=J)
        else:
            no: ~(c <= r)
            for x in a:
                for y in b:
                    k0: (min(F(x, y), c) <= r) == (F(x, y) <= r or c <= r) = L.real_min_le
                    i: (F(x, y) <= r) == (min(F(x, y), c) <= r) = by(auto, k0, no)
            res: joint_event(M, N, lambda x, y: min(F(x, y), c) <= r) = L.class_same(jr, i, K=J)
        fin: joint_event(M, N, lambda x, y: min(F(x, y), c) <= r) = auto
    return auto


@theorem(theory="product_probability")
def joint_const(M: Set[Set[a]], N: Set[Set[b]], p: bool):
    sm, sn = given(sigma_algebra(M), sigma_algebra(N))
    show(joint_event(M, N, lambda x, y: p))
    um: {x for x in a if True} in M = L.event_const(sm)
    un: {y for y in b if True} in N = L.event_const(sn)
    u: joint_event(M, N, lambda x, y: x in {x1 for x1 in a if True} and y in {y1 for y1 in b if True}) = L.joint_event_rectangle(sm, sn, um, un)

    def J(R: Fn[a, b, bool]):
        return joint_event(M, N, R)

    for x in a:
        for y in b:
            m1: (x in {x1 for x1 in a if True}) == True = L.member_collect
            m2: (y in {y1 for y1 in b if True}) == True = L.member_collect
            i: (x in {x1 for x1 in a if True} and y in {y1 for y1 in b if True}) == True = by(auto, m1, m2)
    t: joint_event(M, N, lambda x, y: True) = L.class_same(u, i, K=J)
    if p:
        yes: p
        for x in a:
            for y in b:
                i1: True == p = by(auto, yes)
        r: joint_event(M, N, lambda x, y: p) = L.class_same(t, i1, K=J)
    else:
        no: ~p
        f: joint_event(M, N, lambda x, y: ~True) = L.joint_event_not(t)
        for x in a:
            for y in b:
                i2: ~True == p = by(auto, no)
        r: joint_event(M, N, lambda x, y: p) = L.class_same(f, i2, K=J)
    return auto


@theorem(theory="product_probability")
def joint_lt(M: Set[Set[a]], N: Set[Set[b]], f: Fn[a, b, real], c: real):
    j = given(all(joint_event(M, N, lambda x, y: f(x, y) <= r) for r in real))
    show(joint_event(M, N, lambda x, y: f(x, y) < c))
    for n in nat:
        jn: joint_event(M, N, lambda x, y: f(x, y) <= c - real(1) / (real(n) + 1)) = j
    u: joint_event(M, N, lambda x, y: any(f(x, y) <= c - real(1) / (real(n) + 1) for n in nat)) = L.joint_event_union(jn, S=Fn[nat, a, b, bool](lambda n, x, y: f(x, y) <= c - real(1) / (real(n) + 1)))

    def J(R: Fn[a, b, bool]):
        return joint_event(M, N, R)

    for x in a:
        for y in b:
            if any(f(x, y) <= c - real(1) / (real(n) + 1) for n in nat):
                ex: any(f(x, y) <= c - real(1) / (real(n) + 1) for n in nat)
                n, hn = choose(ex)
                p: 0 < real(1) / (real(n) + 1) = L.small_inverse_pos
                lt: f(x, y) < c = linarith(hn, p)
            if f(x, y) < c:
                lt2: f(x, y) < c
                d: 0 < c - f(x, y) = linarith(lt2)
                N0, near = choose(L.small_inverse(d))
                s: 1 / (real(N0) + 1) < c - f(x, y) = near(N0)
                le: f(x, y) <= c - real(1) / (real(N0) + 1) = linarith(s)
                ex2: any(f(x, y) <= c - real(1) / (real(n) + 1) for n in nat) = by(le, witness=N0)
            i: any(f(x, y) <= c - real(1) / (real(n) + 1) for n in nat) == (f(x, y) < c) = L.iffI
    return L.class_same(u, i, K=J)


@theorem(theory="product_probability")
def joint_parts(M: Set[Set[a]], N: Set[Set[b]], f: Fn[a, b, real]):
    "The positive and negative parts of a measurable function are measurable."
    j = given(all(joint_event(M, N, lambda x, y: f(x, y) <= r) for r in real))
    show(all(joint_event(M, N, lambda x, y: max(f(x, y), 0) <= r) and joint_event(M, N, lambda x, y: max(-(f(x, y)), 0) <= r) for r in real))
    j0: joint_event(M, N, lambda x, y: f(x, y) <= 0) = j
    js = L.joint_spaces(j0)
    sm: sigma_algebra(M) = L.conjD1(js)
    sn: sigma_algebra(N) = L.conjD2(js)

    def J(R: Fn[a, b, bool]):
        return joint_event(M, N, R)

    for r in real:
        if 0 <= r:
            pos: 0 <= r
            jr: joint_event(M, N, lambda x, y: f(x, y) <= r) = j
            jl: joint_event(M, N, lambda x, y: f(x, y) < -r) = joint_lt(j)
            jn: joint_event(M, N, lambda x, y: ~(f(x, y) < -r)) = L.joint_event_not(jl)
            for x in a:
                for y in b:
                    k0: (max(f(x, y), 0) <= r) == (f(x, y) <= r and 0 <= r) = L.real_max_le
                    i1: (f(x, y) <= r) == (max(f(x, y), 0) <= r) = by(auto, k0, pos)
            for x in a:
                for y in b:
                    k1: (max(-(f(x, y)), 0) <= r) == (-(f(x, y)) <= r and 0 <= r) = L.real_max_le
                    k2: ~(f(x, y) < -r) == (-r <= f(x, y)) = by(auto, L.real_not_lt(x=f(x, y), y=-r))
                    k3: (-r <= f(x, y)) == (-(f(x, y)) <= r) = arith
                    i2: ~(f(x, y) < -r) == (max(-(f(x, y)), 0) <= r) = by(auto, k1, k2, k3, pos)
            a1: joint_event(M, N, lambda x, y: max(f(x, y), 0) <= r) = L.class_same(jr, i1, K=J)
            a2: joint_event(M, N, lambda x, y: max(-(f(x, y)), 0) <= r) = L.class_same(jn, i2, K=J)
            both: joint_event(M, N, lambda x, y: max(f(x, y), 0) <= r) and joint_event(M, N, lambda x, y: max(-(f(x, y)), 0) <= r) = L.conjI(a1, a2)
        else:
            neg: ~(0 <= r)
            fls: joint_event(M, N, lambda x, y: False) = joint_const(sm, sn)
            for x in a:
                for y in b:
                    k0: (max(f(x, y), 0) <= r) == (f(x, y) <= r and 0 <= r) = L.real_max_le
                    i1: False == (max(f(x, y), 0) <= r) = by(auto, k0, neg)
            for x in a:
                for y in b:
                    k1: (max(-(f(x, y)), 0) <= r) == (-(f(x, y)) <= r and 0 <= r) = L.real_max_le
                    i2: False == (max(-(f(x, y)), 0) <= r) = by(auto, k1, neg)
            a1: joint_event(M, N, lambda x, y: max(f(x, y), 0) <= r) = L.class_same(fls, i1, K=J)
            a2: joint_event(M, N, lambda x, y: max(-(f(x, y)), 0) <= r) = L.class_same(fls, i2, K=J)
            both: joint_event(M, N, lambda x, y: max(f(x, y), 0) <= r) and joint_event(M, N, lambda x, y: max(-(f(x, y)), 0) <= r) = L.conjI(a1, a2)
        res: joint_event(M, N, lambda x, y: max(f(x, y), 0) <= r) and joint_event(M, N, lambda x, y: max(-(f(x, y)), 0) <= r) = auto
    return auto


@theorem(theory="product_probability")
def min_facts(x: real, n: nat):
    h = given(0 <= x)
    show(0 <= min(x, real(n)) and min(x, real(n)) <= x and min(x, real(n)) <= real(n) and min(x, real(n)) <= min(x, real(Suc(n))))
    p: 0 <= real(n) = L.real_pos
    k0: (real(n) <= real(Suc(n))) == (n <= Suc(n)) = L.real_of_nat_le
    l0: n <= Suc(n) = linarith
    s: real(n) <= real(Suc(n)) = by(auto, k0, l0)
    a1: (0 <= min(x, real(n))) == (0 <= x and 0 <= real(n)) = L.real_le_min
    r1: 0 <= min(x, real(n)) = by(auto, a1, h, p)
    a2: (min(x, real(n)) <= min(x, real(n))) == (min(x, real(n)) <= x and min(x, real(n)) <= real(n)) = L.real_le_min
    q: min(x, real(n)) <= min(x, real(n)) = L.real_le_refl
    r2: min(x, real(n)) <= x and min(x, real(n)) <= real(n) = by(auto, a2, q)
    r3: min(x, real(n)) <= x = L.conjD1(r2)
    r4: min(x, real(n)) <= real(n) = L.conjD2(r2)
    r5: min(x, real(n)) <= real(Suc(n)) = linarith(r4, s)
    a3: (min(x, real(n)) <= min(x, real(Suc(n)))) == (min(x, real(n)) <= x and min(x, real(n)) <= real(Suc(n))) = L.real_le_min
    r6: min(x, real(n)) <= min(x, real(Suc(n))) = by(auto, a3, r3, r5)
    return L.conjI(r1, L.conjI(r3, L.conjI(r4, r6)))


@theorem(theory="product_probability")
def truncated_limit(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], p: real, q: Fn[nat, real]):
    "The expectations of the truncations converge to the expectation."
    e, x0, t = given(has_expect(M, P, X, p), all(0 <= X(w) for w in a), all(has_expect(M, P, lambda w: min(X(w), real(n)), q(n)) for n in nat))
    show(seq_lim(q, p))
    for n in nat:
        for w in a:
            h: 0 <= X(w) = x0
            k: 0 <= min(X(w), real(n)) and min(X(w), real(n)) <= X(w) and min(X(w), real(n)) <= real(n) and min(X(w), real(n)) <= min(X(w), real(Suc(n))) = min_facts(x=X(w), n=n)
            b1: 0 <= min(X(w), real(n)) = L.conjD1(k)
            b2: min(X(w), real(n)) <= X(w) = L.conjD1(L.conjD2(k))
            bd: abs(min(X(w), real(n))) <= X(w) = by(arith, b1, b2)
    for w in a:
        l: seq_lim(lambda n: min(X(w), real(n)), X(w)) = L.truncation_limit
    d: any(has_expect(M, P, X, z) and seq_lim(q, z) for z in real) = L.dominated_convergence(t, e, bd, l)
    z, hz = choose(d)
    u: z == p = L.expect_unique(L.conjD1(hz), e)
    s: seq_lim(q, z) = L.conjD2(hz)
    return by(u, s)


@theorem(theory="product_probability")
def parts_expect(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], p: real):
    "The positive and negative parts of an integrable variable are integrable."
    h = given(has_expect(M, P, X, p))
    show(any(any(has_expect(M, P, lambda w: max(X(w), 0), u) and has_expect(M, P, lambda w: max(-(X(w)), 0), v) and p == u - v for v in real) for u in real))
    sp = L.expect_space(h)
    sg = L.prob_space_sigma(sp)
    x = L.expect_rv(h)

    def U(w: a):
        return X(w) if 0 <= X(w) else real(0)

    def V(w: a):
        return real(0) if 0 <= X(w) else -(X(w))

    parts = L.expect_parts(h)
    u0, hu = choose(parts)
    v0, hv = choose(hu)
    pu: expect_pos(M, P, lambda w: X(w) if 0 <= X(w) else 0, u0) = L.conjD1(hv)
    pv: expect_pos(M, P, lambda w: 0 if 0 <= X(w) else -(X(w)), v0) = L.conjD1(L.conjD2(hv))
    pq: p == u0 - v0 = L.conjD2(L.conjD2(hv))
    ru: random_var(M, U) = L.rv_up(sg, x)
    rv: random_var(M, V) = L.rv_down(sg, x)
    for w in a:
        k = L.part_bounds(x=X(w))
        b0: 0 <= U(w) = L.conjD1(L.conjD1(k))
    for w in a:
        k = L.part_bounds(x=X(w))
        c0: 0 <= V(w) = L.conjD2(L.conjD1(k))
    eu: has_expect(M, P, U, u0) = L.expect_of_pos(sp, ru, b0, pu)
    ev: has_expect(M, P, V, v0) = L.expect_of_pos(sp, rv, c0, pv)
    for w in a:
        if 0 <= X(w):
            y: 0 <= X(w)
            i1: U(w) == X(w) = L.if_P1(y)
            i2: V(w) == 0 = L.if_P1(y)
            m0: max(X(w), 0) == max(0, X(w)) = L.real_max_comm
            m3: max(0, X(w)) == X(w) = L.real_max_eq_right(y)
            m1: max(X(w), 0) == X(w) = linarith(m0, m3)
            y2: -(X(w)) <= 0 = linarith(y)
            m2: max(-(X(w)), 0) == 0 = L.real_max_eq_right(y2)
            f1: U(w) == max(X(w), 0) = linarith(i1, m1)
        else:
            n: ~(0 <= X(w))
            y3: X(w) <= 0 = linarith(n)
            y4: 0 <= -(X(w)) = linarith(n)
            i1: U(w) == 0 = L.if_not_P(n)
            i2: V(w) == -(X(w)) = L.if_not_P(n)
            m1: max(X(w), 0) == 0 = L.real_max_eq_right(y3)
            m4: max(-(X(w)), 0) == max(0, -(X(w))) = L.real_max_comm
            m5: max(0, -(X(w))) == -(X(w)) = L.real_max_eq_right(y4)
            m2: max(-(X(w)), 0) == -(X(w)) = linarith(m4, m5)
            f1: U(w) == max(X(w), 0) = linarith(i1, m1)
        ff: U(w) == max(X(w), 0) = auto
    for w in a:
        if 0 <= X(w):
            y: 0 <= X(w)
            i2: V(w) == 0 = L.if_P1(y)
            y2: -(X(w)) <= 0 = linarith(y)
            m2: max(-(X(w)), 0) == 0 = L.real_max_eq_right(y2)
            g1: V(w) == max(-(X(w)), 0) = linarith(i2, m2)
        else:
            n: ~(0 <= X(w))
            y4: 0 <= -(X(w)) = linarith(n)
            i2: V(w) == -(X(w)) = L.if_not_P(n)
            m4: max(-(X(w)), 0) == max(0, -(X(w))) = L.real_max_comm
            m5: max(0, -(X(w))) == -(X(w)) = L.real_max_eq_right(y4)
            m2: max(-(X(w)), 0) == -(X(w)) = linarith(m4, m5)
            g1: V(w) == max(-(X(w)), 0) = linarith(i2, m2)
        gg: V(w) == max(-(X(w)), 0) = auto
    ru0: u0 == u0 = L.eq_refl
    rv0: v0 == v0 = L.eq_refl
    a1: has_expect(M, P, lambda w: max(X(w), 0), u0) = L.expect_same(eu, ff, ru0)
    a2: has_expect(M, P, lambda w: max(-(X(w)), 0), v0) = L.expect_same(ev, gg, rv0)
    r = L.conjI(a1, L.conjI(a2, pq))
    r2: any(has_expect(M, P, lambda w: max(X(w), 0), u0) and has_expect(M, P, lambda w: max(-(X(w)), 0), v) and p == u0 - v for v in real) = by(r, witness=v0)
    return by(r2, witness=u0)


@theorem(theory="product_probability")
def fubini_nonneg(M: Set[Set[a]], P: Fn[Set[a], real], N: Set[Set[b]], Q: Fn[Set[b], real], F: Fn[a, b, real], A: Fn[a, real], B: Fn[b, real], g: Fn[a, real], c: real):
    "Fubini for a nonnegative function whose iterated expectation is dominated."
    hp, hq, j, f0, ea, eb, eg, le = given(prob_space(M, P), prob_space(N, Q), all(joint_event(M, N, lambda x, y: F(x, y) <= r) for r in real),
        all(all(0 <= F(x, y) for y in b) for x in a), all(has_expect(N, Q, F(x), A(x)) for x in a),
        all(has_expect(M, P, lambda x: F(x, y), B(y)) for y in b), has_expect(M, P, g, c), all(A(x) <= g(x) for x in a))
    show(any(has_expect(M, P, A, z) and has_expect(N, Q, B, z) for z in real))
    for n in nat:
        jm: all(joint_event(M, N, lambda x, y: min(F(x, y), real(n)) <= r) for r in real) = joint_min(j, c=real(n))
        for y in b:
            for x in a:
                h0: 0 <= F(x, y) = f0
                k: 0 <= min(F(x, y), real(n)) and min(F(x, y), real(n)) <= F(x, y) and min(F(x, y), real(n)) <= real(n) and min(F(x, y), real(n)) <= min(F(x, y), real(Suc(n))) = min_facts(x=F(x, y), n=n)
                k1: 0 <= min(F(x, y), real(n)) = L.conjD1(k)
        for x in a:
            for y in b:
                k: 0 <= min(F(x, y), real(n)) and min(F(x, y), real(n)) <= F(x, y) and min(F(x, y), real(n)) <= real(n) and min(F(x, y), real(n)) <= min(F(x, y), real(Suc(n))) = min_facts(x=F(x, y), n=n)
                m0: 0 <= min(F(x, y), real(n)) = L.conjD1(k)
        for x in a:
            for y in b:
                k: 0 <= min(F(x, y), real(n)) and min(F(x, y), real(n)) <= F(x, y) and min(F(x, y), real(n)) <= real(n) and min(F(x, y), real(n)) <= min(F(x, y), real(Suc(n))) = min_facts(x=F(x, y), n=n)
                mn: min(F(x, y), real(n)) <= real(n) = L.conjD1(L.conjD2(L.conjD2(k)))
        fb: any(any(any(all(has_expect(N, Q, lambda y: min(F(x, y), real(n)), G(x)) for x in a) and (all(has_expect(M, P, lambda x: min(F(x, y), real(n)), H(y)) for y in b)
             and (has_expect(M, P, G, z) and has_expect(N, Q, H, z))) for z in real) for H in right_variables) for G in variables) = L.fubini_bounded(hp, hq, jm, m0, mn, f=Fn[a, b, real](lambda x, y: min(F(x, y), real(n))), K=real(n))
    gs: any(all(any(any(all(has_expect(N, Q, lambda y: min(F(x, y), real(n)), G(n, x)) for x in a) and (all(has_expect(M, P, lambda x: min(F(x, y), real(n)), H(y)) for y in b)
             and (has_expect(M, P, G(n), z) and has_expect(N, Q, H, z))) for z in real) for H in right_variables) for n in nat) for G in variable_sequences) = by(L.skolem_thm, fb)
    G, hG = choose(gs)
    hs: any(all(any(all(has_expect(N, Q, lambda y: min(F(x, y), real(n)), G(n, x)) for x in a) and (all(has_expect(M, P, lambda x: min(F(x, y), real(n)), H(n, y)) for y in b)
             and (has_expect(M, P, G(n), z) and has_expect(N, Q, H(n), z))) for z in real) for n in nat) for H in right_variable_sequences) = by(L.skolem_thm, hG)
    H, hH = choose(hs)
    ks: any(all(all(has_expect(N, Q, lambda y: min(F(x, y), real(n)), G(n, x)) for x in a) and (all(has_expect(M, P, lambda x: min(F(x, y), real(n)), H(n, y)) for y in b)
             and (has_expect(M, P, G(n), k(n)) and has_expect(N, Q, H(n), k(n)))) for n in nat) for k in coefficients) = by(L.skolem_thm, hH)
    k, hk = choose(ks)
    for n in nat:
        h: all(has_expect(N, Q, lambda y: min(F(x, y), real(n)), G(n, x)) for x in a) and (all(has_expect(M, P, lambda x: min(F(x, y), real(n)), H(n, y)) for y in b)
             and (has_expect(M, P, G(n), k(n)) and has_expect(N, Q, H(n), k(n)))) = hk
        eG: all(has_expect(N, Q, lambda y: min(F(x, y), real(n)), G(n, x)) for x in a) = L.conjD1(h)
    for n in nat:
        h: all(has_expect(N, Q, lambda y: min(F(x, y), real(n)), G(n, x)) for x in a) and (all(has_expect(M, P, lambda x: min(F(x, y), real(n)), H(n, y)) for y in b)
             and (has_expect(M, P, G(n), k(n)) and has_expect(N, Q, H(n), k(n)))) = hk
        h2: all(has_expect(M, P, lambda x: min(F(x, y), real(n)), H(n, y)) for y in b) and (has_expect(M, P, G(n), k(n)) and has_expect(N, Q, H(n), k(n))) = L.conjD2(h)
        eH: all(has_expect(M, P, lambda x: min(F(x, y), real(n)), H(n, y)) for y in b) = L.conjD1(h2)
    for n in nat:
        h: all(has_expect(N, Q, lambda y: min(F(x, y), real(n)), G(n, x)) for x in a) and (all(has_expect(M, P, lambda x: min(F(x, y), real(n)), H(n, y)) for y in b)
             and (has_expect(M, P, G(n), k(n)) and has_expect(N, Q, H(n), k(n)))) = hk
        h2: all(has_expect(M, P, lambda x: min(F(x, y), real(n)), H(n, y)) for y in b) and (has_expect(M, P, G(n), k(n)) and has_expect(N, Q, H(n), k(n))) = L.conjD2(h)
        h3: has_expect(M, P, G(n), k(n)) and has_expect(N, Q, H(n), k(n)) = L.conjD2(h2)
        eg1: has_expect(M, P, G(n), k(n)) = L.conjD1(h3)
    for n in nat:
        h: all(has_expect(N, Q, lambda y: min(F(x, y), real(n)), G(n, x)) for x in a) and (all(has_expect(M, P, lambda x: min(F(x, y), real(n)), H(n, y)) for y in b)
             and (has_expect(M, P, G(n), k(n)) and has_expect(N, Q, H(n), k(n)))) = hk
        h2: all(has_expect(M, P, lambda x: min(F(x, y), real(n)), H(n, y)) for y in b) and (has_expect(M, P, G(n), k(n)) and has_expect(N, Q, H(n), k(n))) = L.conjD2(h)
        h3: has_expect(M, P, G(n), k(n)) and has_expect(N, Q, H(n), k(n)) = L.conjD2(h2)
        eg2: has_expect(N, Q, H(n), k(n)) = L.conjD2(h3)
    for x in a:
        e: has_expect(N, Q, F(x), A(x)) = ea
        for y in b:
            q: 0 <= F(x, y) = f0
        for n in nat:
            t: has_expect(N, Q, lambda y: min(F(x, y), real(n)), G(n, x)) = eG
        gl: seq_lim(lambda n: G(n, x), A(x)) = truncated_limit(e, q, t)
    for y in b:
        e2: has_expect(M, P, lambda x: F(x, y), B(y)) = eb
        for x in a:
            q2: 0 <= F(x, y) = f0
        for n in nat:
            t2: has_expect(M, P, lambda x: min(F(x, y), real(n)), H(n, y)) = eH
        hl: seq_lim(lambda n: H(n, y), B(y)) = truncated_limit(e2, q2, t2)
    for n in nat:
        for x in a:
            t: has_expect(N, Q, lambda y: min(F(x, y), real(n)), G(n, x)) = eG
            e: has_expect(N, Q, F(x), A(x)) = ea
            al: A(x) <= g(x) = le
            for y in b:
                q: 0 <= F(x, y) = f0
                m: 0 <= min(F(x, y), real(n)) and min(F(x, y), real(n)) <= F(x, y) and min(F(x, y), real(n)) <= real(n) and min(F(x, y), real(n)) <= min(F(x, y), real(Suc(n))) = min_facts(x=F(x, y), n=n)
                m0: 0 <= min(F(x, y), real(n)) = L.conjD1(m)
            for y in b:
                q: 0 <= F(x, y) = f0
                m: 0 <= min(F(x, y), real(n)) and min(F(x, y), real(n)) <= F(x, y) and min(F(x, y), real(n)) <= real(n) and min(F(x, y), real(n)) <= min(F(x, y), real(Suc(n))) = min_facts(x=F(x, y), n=n)
                m1: min(F(x, y), real(n)) <= F(x, y) = L.conjD1(L.conjD2(m))
            u1: 0 <= G(n, x) = L.expect_nonneg(t, m0)
            u2: G(n, x) <= A(x) = L.expect_mono(t, e, m1)
            bd: abs(G(n, x)) <= g(x) = by(arith, u1, u2, al)
    for x in a:
        l: seq_lim(lambda n: G(n, x), A(x)) = gl
    d1: any(has_expect(M, P, A, z) and seq_lim(k, z) for z in real) = L.dominated_convergence(eg1, eg, bd, l, X=G, Y=g, Z=A)
    z, hz = choose(d1)
    for n in nat:
        for y in b:
            t2: has_expect(M, P, lambda x: min(F(x, y), real(n)), H(n, y)) = eH
            t3: has_expect(M, P, lambda x: min(F(x, y), real(Suc(n))), H(Suc(n), y)) = eH
            for x in a:
                m: 0 <= min(F(x, y), real(n)) and min(F(x, y), real(n)) <= F(x, y) and min(F(x, y), real(n)) <= real(n) and min(F(x, y), real(n)) <= min(F(x, y), real(Suc(n))) = min_facts(x=F(x, y), n=n)
                st: min(F(x, y), real(n)) <= min(F(x, y), real(Suc(n))) = L.conjD2(L.conjD2(L.conjD2(m)))
            up: H(n, y) <= H(Suc(n), y) = L.expect_mono(t2, t3, st)
    for y in b:
        l2: seq_lim(lambda n: H(n, y), B(y)) = hl
    kl: seq_lim(k, z) = L.conjD2(hz)
    en: has_expect(N, Q, B, z) = L.expect_monotone(eg2, up, l2, kl, X=H, Y=B)
    res = L.conjI(L.conjD1(hz), en)
    return by(res, witness=z)


@theorem(theory="product_probability")
def fubini(M: Set[Set[a]], P: Fn[Set[a], real], N: Set[Set[b]], Q: Fn[Set[b], real], f: Fn[a, b, real], g: Fn[a, real], c: real, G: Fn[a, real], H: Fn[b, real]):
    j, ea, eg, eG, eH = given(all(joint_event(M, N, lambda x, y: f(x, y) <= r) for r in real),
        all(has_expect(N, Q, lambda y: abs(f(x, y)), g(x)) for x in a), has_expect(M, P, g, c),
        all(has_expect(N, Q, lambda y: f(x, y), G(x)) for x in a), all(has_expect(M, P, lambda x: f(x, y), H(y)) for y in b))
    show(any(has_expect(M, P, G, r) and has_expect(N, Q, H, r) for r in real))
    x0, t0 = choose(L.drinker(lambda x: abs(g(x)) <= 0))
    hp = L.expect_space(eg)
    e0: has_expect(N, Q, lambda y: abs(f(x0, y)), g(x0)) = ea
    hq = L.expect_space(e0)
    sm = L.prob_space_sigma(hp)
    sn = L.prob_space_sigma(hq)
    parts: all(joint_event(M, N, lambda x, y: max(f(x, y), 0) <= r) and joint_event(M, N, lambda x, y: max(-(f(x, y)), 0) <= r) for r in real) = joint_parts(j)
    for r in real:
        p: joint_event(M, N, lambda x, y: max(f(x, y), 0) <= r) and joint_event(M, N, lambda x, y: max(-(f(x, y)), 0) <= r) = parts
        j1: joint_event(M, N, lambda x, y: max(f(x, y), 0) <= r) = L.conjD1(p)
    for r in real:
        p: joint_event(M, N, lambda x, y: max(f(x, y), 0) <= r) and joint_event(M, N, lambda x, y: max(-(f(x, y)), 0) <= r) = parts
        j2: joint_event(M, N, lambda x, y: max(-(f(x, y)), 0) <= r) = L.conjD2(p)
    for x in a:
        fx: has_expect(N, Q, lambda y: f(x, y), G(x)) = eG
        w: any(any(has_expect(N, Q, lambda y: max(f(x, y), 0), u) and has_expect(N, Q, lambda y: max(-(f(x, y)), 0), v) and G(x) == u - v for v in real) for u in real) = parts_expect(fx, X=Fn[b, real](lambda y: f(x, y)))
    A: any(all(any(has_expect(N, Q, lambda y: max(f(x, y), 0), A1(x)) and has_expect(N, Q, lambda y: max(-(f(x, y)), 0), v) and G(x) == A1(x) - v for v in real) for x in a) for A1 in variables) = by(L.skolem_thm, w)
    A1, h1 = choose(A)
    B: any(all(has_expect(N, Q, lambda y: max(f(x, y), 0), A1(x)) and has_expect(N, Q, lambda y: max(-(f(x, y)), 0), A2(x)) and G(x) == A1(x) - A2(x) for x in a) for A2 in variables) = by(L.skolem_thm, h1)
    A2, h2 = choose(B)
    for y in b:
        fy: has_expect(M, P, lambda x: f(x, y), H(y)) = eH
        w2: any(any(has_expect(M, P, lambda x: max(f(x, y), 0), u) and has_expect(M, P, lambda x: max(-(f(x, y)), 0), v) and H(y) == u - v for v in real) for u in real) = parts_expect(fy, X=Fn[a, real](lambda x: f(x, y)))
    C: any(all(any(has_expect(M, P, lambda x: max(f(x, y), 0), B1(y)) and has_expect(M, P, lambda x: max(-(f(x, y)), 0), v) and H(y) == B1(y) - v for v in real) for y in b) for B1 in right_variables) = by(L.skolem_thm, w2)
    B1, h3 = choose(C)
    D: any(all(has_expect(M, P, lambda x: max(f(x, y), 0), B1(y)) and has_expect(M, P, lambda x: max(-(f(x, y)), 0), B2(y)) and H(y) == B1(y) - B2(y) for y in b) for B2 in right_variables) = by(L.skolem_thm, h3)
    B2, h4 = choose(D)
    for x in a:
        k: has_expect(N, Q, lambda y: max(f(x, y), 0), A1(x)) and has_expect(N, Q, lambda y: max(-(f(x, y)), 0), A2(x)) and G(x) == A1(x) - A2(x) = h2
        a1: has_expect(N, Q, lambda y: max(f(x, y), 0), A1(x)) = L.conjD1(k)
    for x in a:
        k: has_expect(N, Q, lambda y: max(f(x, y), 0), A1(x)) and has_expect(N, Q, lambda y: max(-(f(x, y)), 0), A2(x)) and G(x) == A1(x) - A2(x) = h2
        k2: has_expect(N, Q, lambda y: max(-(f(x, y)), 0), A2(x)) and G(x) == A1(x) - A2(x) = L.conjD2(k)
        a2: has_expect(N, Q, lambda y: max(-(f(x, y)), 0), A2(x)) = L.conjD1(k2)
    for x in a:
        k: has_expect(N, Q, lambda y: max(f(x, y), 0), A1(x)) and has_expect(N, Q, lambda y: max(-(f(x, y)), 0), A2(x)) and G(x) == A1(x) - A2(x) = h2
        k2: has_expect(N, Q, lambda y: max(-(f(x, y)), 0), A2(x)) and G(x) == A1(x) - A2(x) = L.conjD2(k)
        a3: G(x) == A1(x) - A2(x) = L.conjD2(k2)
    for y in b:
        k: has_expect(M, P, lambda x: max(f(x, y), 0), B1(y)) and has_expect(M, P, lambda x: max(-(f(x, y)), 0), B2(y)) and H(y) == B1(y) - B2(y) = h4
        b1: has_expect(M, P, lambda x: max(f(x, y), 0), B1(y)) = L.conjD1(k)
    for y in b:
        k: has_expect(M, P, lambda x: max(f(x, y), 0), B1(y)) and has_expect(M, P, lambda x: max(-(f(x, y)), 0), B2(y)) and H(y) == B1(y) - B2(y) = h4
        k2: has_expect(M, P, lambda x: max(-(f(x, y)), 0), B2(y)) and H(y) == B1(y) - B2(y) = L.conjD2(k)
        b2: has_expect(M, P, lambda x: max(-(f(x, y)), 0), B2(y)) = L.conjD1(k2)
    for y in b:
        k: has_expect(M, P, lambda x: max(f(x, y), 0), B1(y)) and has_expect(M, P, lambda x: max(-(f(x, y)), 0), B2(y)) and H(y) == B1(y) - B2(y) = h4
        k2: has_expect(M, P, lambda x: max(-(f(x, y)), 0), B2(y)) and H(y) == B1(y) - B2(y) = L.conjD2(k)
        b3: H(y) == B1(y) - B2(y) = L.conjD2(k2)
    for x in a:
        for y in b:
            q: 0 <= max(f(x, y), 0) = arith
    for x in a:
        for y in b:
            r: 0 <= max(-(f(x, y)), 0) = arith
    for x in a:
        e: has_expect(N, Q, lambda y: abs(f(x, y)), g(x)) = ea
        u: has_expect(N, Q, lambda y: max(f(x, y), 0), A1(x)) = a1
        for y in b:
            m1: max(f(x, y), 0) <= abs(f(x, y)) = arith
        le1: A1(x) <= g(x) = L.expect_mono(u, e, m1)
    for x in a:
        e: has_expect(N, Q, lambda y: abs(f(x, y)), g(x)) = ea
        u: has_expect(N, Q, lambda y: max(-(f(x, y)), 0), A2(x)) = a2
        for y in b:
            m2: max(-(f(x, y)), 0) <= abs(f(x, y)) = arith
        le2: A2(x) <= g(x) = L.expect_mono(u, e, m2)
    z1: any(has_expect(M, P, A1, z) and has_expect(N, Q, B1, z) for z in real) = fubini_nonneg(hp, hq, j1, q, a1, b1, eg, le1, F=Fn[a, b, real](lambda x, y: max(f(x, y), 0)))
    s, hs = choose(z1)
    z2: any(has_expect(M, P, A2, z) and has_expect(N, Q, B2, z) for z in real) = fubini_nonneg(hp, hq, j2, r, a2, b2, eg, le2, F=Fn[a, b, real](lambda x, y: max(-(f(x, y)), 0)))
    t, ht = choose(z2)
    m: has_expect(M, P, lambda x: A1(x) - A2(x), s - t) = L.expect_sub(L.conjD1(hs), L.conjD1(ht))
    n: has_expect(N, Q, lambda y: B1(y) - B2(y), s - t) = L.expect_sub(L.conjD2(hs), L.conjD2(ht))
    for x in a:
        a4: G(x) == A1(x) - A2(x) = a3
        w: A1(x) - A2(x) == G(x) = linarith(a4)
    for y in b:
        b4: H(y) == B1(y) - B2(y) = b3
        v: B1(y) - B2(y) == H(y) = linarith(b4)
    rr: s - t == s - t = L.eq_refl
    mm: has_expect(M, P, G, s - t) = L.expect_same(m, w, rr)
    nn: has_expect(N, Q, H, s - t) = L.expect_same(n, v, rr)
    res = L.conjI(mm, nn)
    return by(res, witness=s - t)
