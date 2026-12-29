"""Proofs of the ``product_measures`` theorems. The product of two measures, Tonelli and Fubini."""
# ruff: noqa: F821, F722, F841, F842

from __future__ import annotations

from typing import TypeVar

from holpy.kernel.type import BoolType, NatType, RealType, TConst, TFun, TVar
from holpy.pyproof import *
from holpy.pyproof import Domain, register_domain
from holpy.pyproof.library import *

a = TypeVar("a")
b = TypeVar("b")

_REL = TFun(TVar("a"), TVar("b"), BoolType)
register_domain("prels")(lambda _c, _e: Domain(_REL))
register_domain("prelseqs")(lambda _c, _e: Domain(TFun(NatType, _REL)))
register_domain("prelclasses")(lambda _c, _e: Domain(TFun(_REL, BoolType)))
register_domain("psetsa")(lambda _c, _e: Domain(TConst("set", TVar("a"))))
register_domain("psetsb")(lambda _c, _e: Domain(TConst("set", TVar("b"))))
register_domain("pclasses")(lambda _c, _e: Domain(TConst("set", TConst("set", TVar("a")))))
register_domain("psetseqs")(lambda _c, _e: Domain(TFun(NatType, TConst("set", TVar("a")))))
register_domain("ppsets")(lambda _c, _e: Domain(TConst("set", TConst("prod", TVar("a"), TVar("b")))))

NEW = [
    ('prod_measure',
     {"name": "product_joint_mono", "ty": "thm", "vars": {"M": "'a set set", "N": "'b set set", "L1": "'b set set", "R": "'a ⇒ 'b ⇒ bool"}, "prop": "joint_event M N R ⟶ sigma_algebra L1 ⟶ (∀B. B ∈ N ⟶ B ∈ L1) ⟶ joint_event M L1 R"}),
    ('product_joint_mono',
     {"name": "product_slice_in", "ty": "thm", "vars": {"M": "'a set set", "N": "'b set set", "R": "'a ⇒ 'b ⇒ bool", "x": "'a"}, "prop": "joint_event M N R ⟶ {y. R x y} ∈ N"}),
    ('product_slice_in',
     {"name": "product_slice_rv", "ty": "thm", "vars": {"D": "'a set set", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "B": "'b set"}, "prop": ["is_measure E k ", "⟶ joint_event (measurable_sets D) (measurable_sets E) R ", "   ⟶ B ∈ E ⟶ random_var (measurable_sets D) (λx. k ({y. R x y} ∩ B))"]}),
    ('product_slice_rv',
     {"name": "product_inner", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "A": "'a set", "B": "'b set"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ joint_event (measurable_sets D) (measurable_sets E) R ", "      ⟶ A ∈ D ", "         ⟶ B ∈ E ", "            ⟶ (∃s. has_lebesgue_integral D m (λx. if x ∈ A then k ({y. R x y} ∩ B) else 0) s ∧ ", "                  0 ≤ s ∧ s ≤ k B * m A)"]}),
    ('product_inner',
     {"name": "product_le", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "A": "'a set", "B": "'b set", "r": "real", "s": "real"}, "prop": ["has_product D m E k R r ", "⟶ A ∈ D ", "   ⟶ B ∈ E ", "      ⟶ has_lebesgue_integral D m (λx. if x ∈ A then k ({y. R x y} ∩ B) else 0) s ", "         ⟶ s ≤ r"]}),
    ('product_le',
     {"name": "product_intro", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "c": "real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ joint_event (measurable_sets D) (measurable_sets E) R ", "      ⟶ (∀A. ∀B. ∀s. A ∈ D ", "                ⟶ B ∈ E ", "                   ⟶ has_lebesgue_integral D m (λx. if x ∈ A then k ({y. R x y} ∩ B) else 0) s ", "                      ⟶ s ≤ c) ", "         ⟶ (∃r. has_product D m E k R r ∧ r ≤ c)"]}),
    ('product_intro',
     {"name": "has_product_unique", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "r": "real", "s": "real"}, "prop": "has_product D m E k R r ⟶ has_product D m E k R s ⟶ r = s"}),
    ('has_product_unique',
     {"name": "prod_sets_in", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "S": "('a, 'b) prod set"}, "prop": "S ∈ prod_sets D m E k ⟷ (∃r. has_product D m E k (λx. λy. Pair x y ∈ S) r)"}),
    ('prod_sets_in',
     {"name": "prod_measure_value", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "S": "('a, 'b) prod set", "r": "real"}, "prop": ["has_product D m E k (λx. λy. Pair x y ∈ S) r ", "⟶ S ∈ prod_sets D m E k ∧ prod_measure D m E k S = r"]}),
    ('prod_measure_value',
     {"name": "prod_measure_has", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "S": "('a, 'b) prod set"}, "prop": ["S ∈ prod_sets D m E k ", "⟶ has_product D m E k (λx. λy. Pair x y ∈ S) (prod_measure D m E k S)"]}),
    ('prod_measure_has',
     {"name": "product_finite_rect", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "A": "'a set", "B": "'b set"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ joint_event (measurable_sets D) (measurable_sets E) R ", "      ⟶ A ∈ D ", "         ⟶ B ∈ E ", "            ⟶ (∀x. ∀y. R x y ⟶ x ∈ A ∧ y ∈ B) ⟶ (∃r. has_product D m E k R r ∧ r ≤ k B * m A)"]}),
    ('product_finite_rect',
     {"name": "product_inner_mono", "ty": "thm", "vars": {"E": "'b set set", "k": "'b set ⇒ real", "D": "'a set set", "m": "'a set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "T": "'a ⇒ 'b ⇒ bool", "A": "'a set", "B": "'b set", "s": "real", "t": "real"}, "prop": ["is_measure E k ", "⟶ joint_event (measurable_sets D) (measurable_sets E) R ", "   ⟶ joint_event (measurable_sets D) (measurable_sets E) T ", "      ⟶ B ∈ E ", "         ⟶ (∀x. ∀y. R x y ⟶ T x y) ", "            ⟶ has_lebesgue_integral D m (λx. if x ∈ A then k ({y. R x y} ∩ B) else 0) s ", "               ⟶ has_lebesgue_integral D m (λx. if x ∈ A then k ({y. T x y} ∩ B) else 0) t ", "                  ⟶ s ≤ t"]}),
    ('product_inner_mono',
     {"name": "product_below", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "T": "'a ⇒ 'b ⇒ bool", "r": "real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ joint_event (measurable_sets D) (measurable_sets E) R ", "      ⟶ has_product D m E k T r ", "         ⟶ (∀x. ∀y. R x y ⟶ T x y) ⟶ (∃s. has_product D m E k R s ∧ s ≤ r)"]}),
    ('product_below',
     {"name": "integral_finite_union", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "X": "'a ⇒ real", "S": "nat ⇒ 'a set", "p": "nat ⇒ real", "r": "real", "N": "nat"}, "prop": ["has_lebesgue_integral D m X r ", "⟶ (∀n. S n ∈ measurable_sets D) ", "   ⟶ (∀i. ∀j. ∀w. w ∈ S i ∧ w ∈ S j ⟶ i = j) ", "      ⟶ (∀n. has_lebesgue_integral D m (λw. if w ∈ S n then X w else 0) (p n)) ", "         ⟶ has_lebesgue_integral D m ", "              (λw. if w ∈ {w1. ∃i. i < N ∧ w1 ∈ S i} then X w else 0) ", "              (psum p N)"]}),
    ('integral_finite_union',
     {"name": "integral_disjoint_union", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "X": "'a ⇒ real", "S": "nat ⇒ 'a set", "p": "nat ⇒ real", "r": "real"}, "prop": ["has_lebesgue_integral D m X r ", "⟶ (∀n. S n ∈ measurable_sets D) ", "   ⟶ (∀i. ∀j. ∀w. w ∈ S i ∧ w ∈ S j ⟶ i = j) ", "      ⟶ (∀n. has_lebesgue_integral D m (λw. if w ∈ S n then X w else 0) (p n)) ", "         ⟶ (∃z. has_lebesgue_integral D m (λw. if ∃n. w ∈ S n then X w else 0) z ∧ ", "               seq_lim (psum p) z)"]}),
    ('integral_disjoint_union',
     {"name": "integral_eq_on_generated", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "X": "'a ⇒ real", "Y": "'a ⇒ real", "G": "'a set set", "A": "'a set", "r": "real", "s": "real"}, "prop": ["has_lebesgue_integral D m X r ", "⟶ has_lebesgue_integral D m Y s ", "   ⟶ (∀S. S ∈ G ⟶ S ∈ measurable_sets D) ", "      ⟶ (∀S. ∀T. S ∈ G ∧ T ∈ G ⟶ {w. w ∈ S ∧ w ∈ T} ∈ G) ", "         ⟶ univ ∈ G ", "            ⟶ (∀S. ∀t. S ∈ G ", "                    ⟶ has_lebesgue_integral D m (λw. if w ∈ S then X w else 0) t ", "                       ⟶ has_lebesgue_integral D m (λw. if w ∈ S then Y w else 0) t) ", "               ⟶ (∀C. sigma_algebra C ⟶ (∀S. S ∈ G ⟶ S ∈ C) ⟶ A ∈ C) ", "                  ⟶ A ∈ measurable_sets D ", "                     ⟶ (∀t. has_lebesgue_integral D m (λw. if w ∈ A then X w else 0) t ", "                           ⟶ has_lebesgue_integral D m (λw. if w ∈ A then Y w else 0) t)"]}),
    ('integral_eq_on_generated',
     {"name": "measure_unique_generated", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'a set set", "k": "'a set ⇒ real", "G": "'a set set", "A": "'a set"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ univ ∈ D ", "      ⟶ univ ∈ E ", "         ⟶ m univ = k univ ", "            ⟶ univ ∈ G ", "               ⟶ (∀S. ∀T. S ∈ G ∧ T ∈ G ⟶ {w. w ∈ S ∧ w ∈ T} ∈ G) ", "                  ⟶ (∀S. S ∈ G ⟶ S ∈ D ∧ S ∈ E ∧ m S = k S) ", "                     ⟶ (∀C. sigma_algebra C ⟶ (∀S. S ∈ G ⟶ S ∈ C) ⟶ A ∈ C) ⟶ A ∈ D ∧ A ∈ E ∧ m A = k A"]}),
]


@theorem(theory="product_measures")
def product_joint_mono(M: Set[Set[a]], N: Set[Set[b]], L1: Set[Set[b]], R: Fn[a, b, bool]):
    "A jointly measurable relation stays so when the second sigma-algebra is larger."
    j, sl, sub = given(joint_event(M, N, R), sigma_algebra(L1), all(implies(B in N, B in L1) for B in psetsb))
    show(joint_event(M, L1, R))
    sp = L.joint_spaces(j)
    sm = L.conjD1(sp)
    for A in psetsa:
        for B in psetsb:
            if A in M:
                am: A in M
                if B in N:
                    bn: B in N
                    bl: B in L1 = by(sub, bn)
                    r1: joint_event(M, L1, lambda x, y: (x in A) & (y in B)) = L.joint_event_rectangle(sm, sl, am, bl)
    for S in prels:
        if joint_event(M, L1, S):
            s: joint_event(M, L1, S)
            r2: joint_event(M, L1, lambda x, y: ~S(x, y)) = L.joint_event_not(s)
    for S in prelseqs:
        if all(joint_event(M, L1, S(n)) for n in nat) and all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat):
            g: all(joint_event(M, L1, S(n)) for n in nat) and all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat)
            g1 = L.conjD1(g)
            r3: joint_event(M, L1, lambda x, y: any(S(n, x, y) for n in nat)) = L.joint_event_union(g1)
    def K(T: Fn[a, b, bool]):
        return joint_event(M, L1, T)

    return L.joint_induct(j, r1, r2, r3, K=K)


@theorem(theory="product_measures")
def product_slice_in(M: Set[Set[a]], N: Set[Set[b]], R: Fn[a, b, bool], x: a):
    "A slice of a jointly measurable relation is measurable."
    j = given(joint_event(M, N, R))
    show({y for y in b if R(x, y)} in N)
    sp = L.joint_spaces(j)
    sn = L.conjD2(sp)

    def K(R: Fn[a, b, bool]):
        return {y for y in b if R(x, y)} in N

    for A in psetsa:
        for B in psetsb:
            if A in M:
                if B in N:
                    bn: B in N
                    s1: {y for y in b if (x in A) & (y in B)} in N = L.event_and(sn, L.event_const(sn, c=x in A), L.event_member(bn))
                    rect: K(lambda x, y: (x in A) & (y in B)) = by(auto, s1)
            rect1: implies(A in M, implies(B in N, K(lambda x, y: (x in A) & (y in B)))) = auto
    for S in prels:
        if K(S):
            k: K(S)
            s: {y for y in b if S(x, y)} in N = k
            s2: {y for y in b if ~S(x, y)} in N = L.event_not(sn, s)
            two: K(lambda x, y: ~S(x, y)) = by(auto, s2)
    for S in prelseqs:
        if all(K(S(n)) for n in nat) and all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat):
            k: all(K(S(n)) for n in nat) and all(all(all(all(implies(S(m, x, y) and S(n, x, y), m == n) for y in b) for x in a) for n in nat) for m in nat)
            ka = L.conjD1(k)
            for n in nat:
                kn: K(S(n)) = ka
                e: {y for y in b if S(n, x, y)} in N = kn
            s3: {y for y in b if any(S(n, x, y) for n in nat)} in N = L.event_ex(sn, e)
            three: K(lambda x, y: any(S(n, x, y) for n in nat)) = by(auto, s3)
    return L.joint_induct(j, rect1, two, three, K=K)


@theorem(theory="product_measures")
def product_slice_rv(D: Set[Set[a]], E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], B: Set[b]):
    "The measure of the slice inside a set of finite measure depends measurably on the point."
    h, j, hB = given(is_measure(E, k), joint_event(measurable_sets(D), measurable_sets(E), R), B in E)
    show(random_var(measurable_sets(D), lambda x: k({y for y in b if R(x, y)} & B)))
    sp = L.joint_spaces(j)
    sm = L.conjD1(sp)
    k0 = L.measure_nonneg(h, hB)
    for x in a:
        sl: {y for y in b if R(x, y)} in measurable_sets(E) = L.product_slice_in(j)
        all_: all(implies(C in E, {y for y in b if R(x, y)} & C in E) for C in psetsb) = L.measure_measurable_in(sl)
        m1: {y for y in b if R(x, y)} & B in E = by(all_, hB)
    if k(B) == 0:
        z: k(B) == 0
        for x in a:
            for y in b:
                i1: (y in {y for y in b if R(x, y)} & B) == ((y in {y for y in b if R(x, y)}) & (y in B)) = L.member_inter_iff
                i2: implies(y in {y for y in b if R(x, y)} & B, y in B) = by(auto, i1)
            l1: k({y for y in b if R(x, y)} & B) <= k(B) = L.measure_mono(h, m1, hB, i2)
            l2: 0 <= k({y for y in b if R(x, y)} & B) = L.measure_nonneg(h, m1)
            e: 0 == k({y for y in b if R(x, y)} & B) = linarith(z, l1, l2)
        c: random_var(measurable_sets(D), lambda x: real(0)) = L.rv_const(sm, c=real(0))
        r: random_var(measurable_sets(D), lambda x: k({y for y in b if R(x, y)} & B)) = L.rv_same(c, e)
    else:
        nz: ~(k(B) == 0)
        pos: 0 < k(B) = linarith(k0, nz)
        cs = L.measure_cut_sigma(h, hB)
        ps = L.measure_cut_space(h, hB, pos)
        for C in psetsb:
            if C in measurable_sets(E):
                c1: C in measurable_sets(E)
                c2: all(implies(B in E, C in cut_sets(E, B)) for B in psetsb) = L.measure_measurable_cut(c1)
                c3: C in cut_sets(E, B) = by(c2, hB)
            sub: implies(C in measurable_sets(E), C in cut_sets(E, B)) = auto
        j2: joint_event(measurable_sets(D), cut_sets(E, B), R) = L.product_joint_mono(j, cs, sub)
        te = L.tonelli_event(ps, j2)
        rv: random_var(measurable_sets(D), lambda x: cut_prob(k, B, {y for y in b if R(x, y)})) = L.conjD2(te)
        sc: random_var(measurable_sets(D), lambda x: k(B) * cut_prob(k, B, {y for y in b if R(x, y)})) = L.rv_scale(sm, rv, c=k(B))
        for x in a:
            d1: cut_prob(k, B, {y for y in b if R(x, y)}) == k({y for y in b if R(x, y)} & B) / k(B) = L.cut_prob_def
            d2: k(B) * (k({y for y in b if R(x, y)} & B) / k(B)) == k({y for y in b if R(x, y)} & B) = L.real_div_lmul(nz)
            d4: k(B) * cut_prob(k, B, {y for y in b if R(x, y)}) == k({y for y in b if R(x, y)} & B) = by(d1, d2)
        r: random_var(measurable_sets(D), lambda x: k({y for y in b if R(x, y)} & B)) = L.rv_same(sc, d4)
    return r


@theorem(theory="product_measures")
def product_inner(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], A: Set[a], B: Set[b]):
    "The integral over a set of finite measure of the measure of the slices exists, and lies between 0 and the area of the rectangle."
    h, g, j, hA, hB = given(is_measure(D, m), is_measure(E, k), joint_event(measurable_sets(D), measurable_sets(E), R), A in D, B in E)
    show(any(has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, s) and (0 <= s) and (s <= k(B) * m(A)) for s in real))
    k0 = L.measure_nonneg(g, hB)
    z0: real(0) <= real(0) = auto
    top = L.lebesgue_integral_indicator(h, hA, k0)
    bot = L.lebesgue_integral_indicator(h, hA, z0)
    sm = L.sigma_algebra_measurable_sets(h)
    rv = L.product_slice_rv(g, j, hB)
    am = L.measure_measurable_finite(h, hA)
    ri = L.rv_restrict(sm, am, rv)
    for x in a:
        sl: {y for y in b if R(x, y)} in measurable_sets(E) = L.product_slice_in(j)
        al: all(implies(C in E, {y for y in b if R(x, y)} & C in E) for C in psetsb) = L.measure_measurable_in(sl)
        m1: {y for y in b if R(x, y)} & B in E = by(al, hB)
        for y in b:
            i1: (y in {y for y in b if R(x, y)} & B) == ((y in {y for y in b if R(x, y)}) & (y in B)) = L.member_inter_iff
            i2: implies(y in {y for y in b if R(x, y)} & B, y in B) = by(auto, i1)
        l1: k({y for y in b if R(x, y)} & B) <= k(B) = L.measure_mono(g, m1, hB, i2)
        l2: 0 <= k({y for y in b if R(x, y)} & B) = L.measure_nonneg(g, m1)
        if x in A:
            u: x in A
            e1: (k({y for y in b if R(x, y)} & B) if x in A else 0) == k({y for y in b if R(x, y)} & B) = L.if_P1(u)
            e2: (k(B) if x in A else 0) == k(B) = L.if_P1(u)
            e3: (real(0) if x in A else 0) == real(0) = L.if_P1(u)
            lo: (real(0) if x in A else 0) <= (k({y for y in b if R(x, y)} & B) if x in A else 0) = linarith(e1, e3, l2)
            hi: (k({y for y in b if R(x, y)} & B) if x in A else 0) <= (k(B) if x in A else 0) = linarith(e1, e2, l1)
            nl: -(k(B) if x in A else 0) <= (k({y for y in b if R(x, y)} & B) if x in A else 0) = linarith(e1, e2, l2, k0)
        else:
            u: ~(x in A)
            e1: (k({y for y in b if R(x, y)} & B) if x in A else 0) == 0 = L.if_not_P1(u)
            e2: (k(B) if x in A else 0) == 0 = L.if_not_P1(u)
            e3: (real(0) if x in A else 0) == 0 = L.if_not_P1(u)
            lo: (real(0) if x in A else 0) <= (k({y for y in b if R(x, y)} & B) if x in A else 0) = linarith(e1, e3)
            hi: (k({y for y in b if R(x, y)} & B) if x in A else 0) <= (k(B) if x in A else 0) = linarith(e1, e2)
            nl: -(k(B) if x in A else 0) <= (k({y for y in b if R(x, y)} & B) if x in A else 0) = linarith(e1, e2)
    ex = L.lebesgue_integral_dominated(top, ri, nl, hi)
    s, hs = choose(ex)
    up = L.lebesgue_integral_mono(hs, top, hi)
    lw = L.lebesgue_integral_mono(bot, hs, lo)
    z: real(0) * m(A) == 0 = arith
    lw0: 0 <= s = linarith(lw, z)
    return by(L.conjI(hs, L.conjI(lw0, up)), witness=s)


@theorem(theory="product_measures")
def product_le(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], A: Set[a], B: Set[b], r: real, s: real):
    "Every rectangle integral is at most the product measure."
    hp, hA, hB, hs = given(has_product(D, m, E, k, R, r), A in D, B in E, has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, s))
    show(s <= r)
    d = L.has_product_def(hp)
    d2 = L.conjD1(L.conjD2(d))
    ex = d2(A, B, hA, hB)
    t, ht = choose(ex)
    q = L.lebesgue_integral_unique(hs, L.conjD2(ht))
    u = L.conjD1(ht)
    return linarith(q, u)


@theorem(theory="product_measures")
def product_intro(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], c: real):
    "A jointly measurable relation whose rectangle integrals are bounded has a product measure, at most that bound."
    h, g, j, bd = given(is_measure(D, m), is_measure(E, k), joint_event(measurable_sets(D), measurable_sets(E), R),
                        all(implies(A in D, implies(B in E, implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, s), s <= c))) for A in psetsa for B in psetsb for s in real))
    show(any(has_product(D, m, E, k, R, r) and r <= c for r in real))

    def V(s: real):
        return any(any((A in D) and (B in E) and has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, s) for B in psetsb) for A in psetsa)

    S = {s for s in real if V(s)}
    for s in real:
        mm: (s in {s for s in real if V(s)}) == V(s) = L.member_collect
        if s in {s for s in real if V(s)}:
            x: s in {s for s in real if V(s)}
            v: V(s) = by(auto, mm, x)
            A, hAx = choose(v)
            B, hABx = choose(hAx)
            a1 = L.conjD1(hABx)
            b1 = L.conjD1(L.conjD2(hABx))
            i1 = L.conjD2(L.conjD2(hABx))
            r2: s <= c = by(bd, a1, b1, i1)
    ub: any(all(implies(s in {s for s in real if V(s)}, s <= d) for s in real) for d in real) = by(r2, witness=c)
    e0: Set[a]() in D = L.conjD1(L.measure_empty(h))
    f0: Set[b]() in E = L.conjD1(L.measure_empty(g))
    i0 = L.product_inner(h, g, j, e0, f0)
    s0, hs0 = choose(i0)
    w0: any((Set[a]() in D) and (B in E) and has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in Set[a]() else 0, s0) for B in psetsb) = by(L.conjI(e0, L.conjI(f0, L.conjD1(hs0))), witness=Set[b]())
    v0: V(s0) = by(w0, witness=Set[a]())
    mm0: (s0 in {s for s in real if V(s)}) == V(s0) = L.member_collect
    m0: s0 in {s for s in real if V(s)} = by(auto, mm0, v0)
    if {s for s in real if V(s)} == Set[real]():
        e: {s for s in real if V(s)} == Set[real]()
        m1: s0 in Set[real]() = by(e, m0)
        m2: ~(s0 in Set[real]()) = L.member_empty
        bad: False = auto
    ne: ~({s for s in real if V(s)} == Set[real]()) = auto
    t = L.sup(ne, ub)
    t1 = L.conjD1(t)
    t2 = L.conjD2(t)
    top: sup({s for s in real if V(s)}) <= c = by(t2, r2)
    for A in psetsa:
        for B in psetsb:
            if A in D:
                aa: A in D
                if B in E:
                    bb: B in E
                    i2 = L.product_inner(h, g, j, aa, bb)
                    s, hs = choose(i2)
                    i3 = L.conjD1(hs)
                    w1: any((A in D) and (F in E) and has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in A else 0, s) for F in psetsb) = by(L.conjI(aa, L.conjI(bb, i3)), witness=B)
                    v: V(s) = by(w1, witness=A)
                    mm: (s in {s for s in real if V(s)}) == V(s) = L.member_collect
                    ms: s in {s for s in real if V(s)} = by(auto, mm, v)
                    le: s <= sup({s for s in real if V(s)}) = by(t1, ms)
                    ex: any((t <= sup({s for s in real if V(s)})) and has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, t) for t in real) = by(L.conjI(le, i3), witness=s)
                ex1: implies(B in E, any((t <= sup({s for s in real if V(s)})) and has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, t) for t in real)) = auto
    for d in real:
        if all(implies(A in D, implies(B in E, implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, s), s <= d))) for A in psetsa for B in psetsb for s in real):
            hd: all(implies(A in D, implies(B in E, implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, s), s <= d))) for A in psetsa for B in psetsb for s in real)
            for s in real:
                if s in {s for s in real if V(s)}:
                    x: s in {s for s in real if V(s)}
                    mm: (s in {s for s in real if V(s)}) == V(s) = L.member_collect
                    v: V(s) = by(auto, mm, x)
                    A, hAx = choose(v)
                    B, hABx = choose(hAx)
                    a1 = L.conjD1(hABx)
                    b1 = L.conjD1(L.conjD2(hABx))
                    i1 = L.conjD2(L.conjD2(hABx))
                    r3: s <= d = by(hd, a1, b1, i1)
            least: sup({s for s in real if V(s)}) <= d = by(t2, r3)
    hp: has_product(D, m, E, k, R, sup({s for s in real if V(s)})) = by(L.has_product_def, L.conjI(j, L.conjI(ex1, least)))
    return by(L.conjI(hp, top), witness=sup({s for s in real if V(s)}))


@theorem(theory="product_measures")
def has_product_unique(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], r: real, s: real):
    "A relation has at most one product measure."
    hr, hs = given(has_product(D, m, E, k, R, r), has_product(D, m, E, k, R, s))
    show(r == s)
    dr = L.has_product_def(hr)
    ds = L.has_product_def(hs)
    ur = L.conjD2(L.conjD2(dr))
    us = L.conjD2(L.conjD2(ds))
    for A in psetsa:
        for B in psetsb:
            for t in real:
                if A in D:
                    aa1: A in D
                    if B in E:
                        bb1: B in E
                        if has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, t):
                            tt1: has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, t)
                            l1: t <= s = L.product_le(hs, aa1, bb1, tt1)
    x1: r <= s = by(ur)
    for A in psetsa:
        for B in psetsb:
            for t in real:
                if A in D:
                    aa2: A in D
                    if B in E:
                        bb2: B in E
                        if has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, t):
                            tt2: has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, t)
                            l2: t <= r = L.product_le(hr, aa2, bb2, tt2)
    x2: s <= r = by(us)
    return linarith(x1, x2)


@theorem(theory="product_measures")
def prod_sets_in(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", S: "('a, 'b) prod set"):
    "The sets of finite product measure are those whose relation has a product measure."
    show((S in prod_sets(D, m, E, k)) == any(has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, r) for r in real))
    c: (S in {S for S in ppsets if any(has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, r) for r in real)}) == any(has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, r) for r in real) = L.member_collect
    return by(L.prod_sets_def, c)


@theorem(theory="product_measures")
def prod_measure_value(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", S: "('a, 'b) prod set", r: real):
    "A product measure of the relation of a set is the measure of the set."
    h = given(has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, r))
    show((S in prod_sets(D, m, E, k)) and (prod_measure(D, m, E, k, S) == r))
    ex: any(has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, t) for t in real) = by(h, witness=r)
    s: S in prod_sets(D, m, E, k) = by(L.prod_sets_in, ex)
    for t in real:
        if has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, t):
            y: has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, t)
            u: t == r = L.has_product_unique(y, h)
    v: The(lambda t: has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, t)) == r = L.the_equality(h, u)
    w: prod_measure(D, m, E, k, S) == r = by(L.prod_measure_def, v)
    return L.conjI(s, w)


@theorem(theory="product_measures")
def prod_measure_has(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", S: "('a, 'b) prod set"):
    "A set of finite product measure has its measure as product measure of its relation."
    h = given(S in prod_sets(D, m, E, k))
    show(has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, prod_measure(D, m, E, k, S)))
    ex: any(has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, t) for t in real) = by(L.prod_sets_in, h)
    r, hr = choose(ex)
    v = L.prod_measure_value(hr)
    e: prod_measure(D, m, E, k, S) == r = L.conjD2(v)
    return by(e, hr)


@theorem(theory="product_measures")
def product_finite_rect(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], A: Set[a], B: Set[b]):
    "A jointly measurable relation inside a rectangle with sides of finite measure has a product measure."
    h, g, j, hA, hB, sub = given(is_measure(D, m), is_measure(E, k), joint_event(measurable_sets(D), measurable_sets(E), R), A in D, B in E,
                                 all(all(implies(R(x, y), (x in A) and (y in B)) for y in b) for x in a))
    show(any(has_product(D, m, E, k, R, r) and r <= k(B) * m(A) for r in real))
    for C in psetsa:
        for F in psetsb:
            for s in real:
                if C in D:
                    cc: C in D
                    if F in E:
                        ff: F in E
                        if has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in C else 0, s):
                            ss: has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in C else 0, s)
                            ex = L.product_inner(h, g, j, hA, hB)
                            t, ht = choose(ex)
                            tt = L.conjD1(ht)
                            up = L.conjD2(L.conjD2(ht))
                            jf = L.product_inner(h, g, j, cc, ff)
                            for x in a:
                                sl: {y for y in b if R(x, y)} in measurable_sets(E) = L.product_slice_in(j)
                                al: all(implies(G in E, {y for y in b if R(x, y)} & G in E) for G in psetsb) = L.measure_measurable_in(sl)
                                m1: {y for y in b if R(x, y)} & F in E = by(al, ff)
                                m2: {y for y in b if R(x, y)} & B in E = by(al, hB)
                                n2: 0 <= k({y for y in b if R(x, y)} & B) = L.measure_nonneg(g, m2)
                                n1: 0 <= k({y for y in b if R(x, y)} & F) = L.measure_nonneg(g, m1)
                                sx = sub(x)
                                for y in b:
                                    i1: (y in {y for y in b if R(x, y)} & F) == ((y in {y for y in b if R(x, y)}) & (y in F)) = L.member_inter_iff
                                    i2: (y in {y for y in b if R(x, y)} & B) == ((y in {y for y in b if R(x, y)}) & (y in B)) = L.member_inter_iff
                                    i3: (y in {y for y in b if R(x, y)}) == R(x, y) = L.member_collect
                                    i4: implies(R(x, y), (x in A) and (y in B)) = sx(y)
                                    i5: implies(y in {y for y in b if R(x, y)} & F, y in {y for y in b if R(x, y)} & B) = by(auto, i1, i2, i3, i4)
                                l1: k({y for y in b if R(x, y)} & F) <= k({y for y in b if R(x, y)} & B) = L.measure_mono(g, m1, m2, i5)
                                if x in A:
                                    u: x in A
                                    e1: (k({y for y in b if R(x, y)} & B) if x in A else 0) == k({y for y in b if R(x, y)} & B) = L.if_P1(u)
                                    if x in C:
                                        v: x in C
                                        e2: (k({y for y in b if R(x, y)} & F) if x in C else 0) == k({y for y in b if R(x, y)} & F) = L.if_P1(v)
                                        le: (k({y for y in b if R(x, y)} & F) if x in C else 0) <= (k({y for y in b if R(x, y)} & B) if x in A else 0) = linarith(e1, e2, l1)
                                    else:
                                        v: ~(x in C)
                                        e2: (k({y for y in b if R(x, y)} & F) if x in C else 0) == 0 = L.if_not_P1(v)
                                        le: (k({y for y in b if R(x, y)} & F) if x in C else 0) <= (k({y for y in b if R(x, y)} & B) if x in A else 0) = linarith(e1, e2, n2)
                                else:
                                    u: ~(x in A)
                                    e1: (k({y for y in b if R(x, y)} & B) if x in A else 0) == 0 = L.if_not_P1(u)
                                    for y in b:
                                        i1: (y in {y for y in b if R(x, y)} & F) == ((y in {y for y in b if R(x, y)}) & (y in F)) = L.member_inter_iff
                                        i3: (y in {y for y in b if R(x, y)}) == R(x, y) = L.member_collect
                                        i4: implies(R(x, y), (x in A) and (y in B)) = sx(y)
                                        i6: ~(y in {y for y in b if R(x, y)} & F) = by(auto, i1, i3, i4, u)
                                        i7: ~(y in Set[b]()) = L.member_empty
                                        i8: (y in {y for y in b if R(x, y)} & F) == (y in Set[b]()) = by(auto, i6, i7)
                                    q: {y for y in b if R(x, y)} & F == Set[b]() = L.member_ext(i8)
                                    z = L.conjD2(L.measure_empty(g))
                                    z1: k({y for y in b if R(x, y)} & F) == 0 = by(q, z)
                                    if x in C:
                                        v: x in C
                                        e3: (k({y for y in b if R(x, y)} & F) if x in C else 0) == k({y for y in b if R(x, y)} & F) = L.if_P1(v)
                                        e2: (k({y for y in b if R(x, y)} & F) if x in C else 0) == 0 = linarith(e3, z1)
                                    else:
                                        v: ~(x in C)
                                        e2: (k({y for y in b if R(x, y)} & F) if x in C else 0) == 0 = L.if_not_P1(v)
                                    le: (k({y for y in b if R(x, y)} & F) if x in C else 0) <= (k({y for y in b if R(x, y)} & B) if x in A else 0) = linarith(e1, e2)
                            w: s <= t = L.lebesgue_integral_mono(ss, tt, le)
                            fin: s <= k(B) * m(A) = linarith(w, up)
    bd: all(implies(C in D, implies(F in E, implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in C else 0, s), s <= k(B) * m(A)))) for C in psetsa for F in psetsb for s in real) = auto
    return L.product_intro(h, g, j, bd)


@theorem(theory="product_measures")
def product_inner_mono(E: Set[Set[b]], k: "'b set ⇒ real", D: Set[Set[a]], m: "'a set ⇒ real", R: Fn[a, b, bool], T: Fn[a, b, bool], A: Set[a], B: Set[b], s: real, t: real):
    "A smaller relation has smaller rectangle integrals."
    g, j, jt, hB, sub, hs, ht = given(is_measure(E, k), joint_event(measurable_sets(D), measurable_sets(E), R), joint_event(measurable_sets(D), measurable_sets(E), T), B in E,
                                      all(all(implies(R(x, y), T(x, y)) for y in b) for x in a),
                                      has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, s),
                                      has_lebesgue_integral(D, m, lambda x: k({y for y in b if T(x, y)} & B) if x in A else 0, t))
    show(s <= t)
    for x in a:
        sl: {y for y in b if R(x, y)} in measurable_sets(E) = L.product_slice_in(j)
        tl: {y for y in b if T(x, y)} in measurable_sets(E) = L.product_slice_in(jt)
        al: all(implies(G in E, {y for y in b if R(x, y)} & G in E) for G in psetsb) = L.measure_measurable_in(sl)
        bl: all(implies(G in E, {y for y in b if T(x, y)} & G in E) for G in psetsb) = L.measure_measurable_in(tl)
        m1: {y for y in b if R(x, y)} & B in E = by(al, hB)
        m2: {y for y in b if T(x, y)} & B in E = by(bl, hB)
        sx = sub(x)
        for y in b:
            i1: (y in {y for y in b if R(x, y)} & B) == ((y in {y for y in b if R(x, y)}) & (y in B)) = L.member_inter_iff
            i2: (y in {y for y in b if T(x, y)} & B) == ((y in {y for y in b if T(x, y)}) & (y in B)) = L.member_inter_iff
            i3: (y in {y for y in b if R(x, y)}) == R(x, y) = L.member_collect
            i4: (y in {y for y in b if T(x, y)}) == T(x, y) = L.member_collect
            i5: implies(R(x, y), T(x, y)) = sx(y)
            i6: implies(y in {y for y in b if R(x, y)} & B, y in {y for y in b if T(x, y)} & B) = by(auto, i1, i2, i3, i4, i5)
        l1: k({y for y in b if R(x, y)} & B) <= k({y for y in b if T(x, y)} & B) = L.measure_mono(g, m1, m2, i6)
        if x in A:
            u: x in A
            e1: (k({y for y in b if R(x, y)} & B) if x in A else 0) == k({y for y in b if R(x, y)} & B) = L.if_P1(u)
            e2: (k({y for y in b if T(x, y)} & B) if x in A else 0) == k({y for y in b if T(x, y)} & B) = L.if_P1(u)
            le: (k({y for y in b if R(x, y)} & B) if x in A else 0) <= (k({y for y in b if T(x, y)} & B) if x in A else 0) = linarith(e1, e2, l1)
        else:
            u: ~(x in A)
            e1: (k({y for y in b if R(x, y)} & B) if x in A else 0) == 0 = L.if_not_P1(u)
            e2: (k({y for y in b if T(x, y)} & B) if x in A else 0) == 0 = L.if_not_P1(u)
            le: (k({y for y in b if R(x, y)} & B) if x in A else 0) <= (k({y for y in b if T(x, y)} & B) if x in A else 0) = linarith(e1, e2)
    return L.lebesgue_integral_mono(hs, ht, le)


@theorem(theory="product_measures")
def product_below(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], T: Fn[a, b, bool], r: real):
    "A jointly measurable part of a relation with a product measure has one too, at most as large."
    h, g, j, ht, sub = given(is_measure(D, m), is_measure(E, k), joint_event(measurable_sets(D), measurable_sets(E), R),
                             has_product(D, m, E, k, T, r), all(all(implies(R(x, y), T(x, y)) for y in b) for x in a))
    show(any(has_product(D, m, E, k, R, s) and s <= r for s in real))
    jt: joint_event(measurable_sets(D), measurable_sets(E), T) = L.conjD1(L.has_product_def(ht))
    for C in psetsa:
        for F in psetsb:
            for s in real:
                if C in D:
                    cc: C in D
                    if F in E:
                        ff: F in E
                        if has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in C else 0, s):
                            ss: has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in C else 0, s)
                            ex = L.product_inner(h, g, jt, cc, ff)
                            t, hh = choose(ex)
                            tt = L.conjD1(hh)
                            tr: t <= r = L.product_le(ht, cc, ff, tt)
                            w: s <= t = L.product_inner_mono(g, j, jt, ff, sub, ss, tt)
                            fin: s <= r = linarith(w, tr)
    bd: all(implies(C in D, implies(F in E, implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in C else 0, s), s <= r))) for C in psetsa for F in psetsb for s in real) = auto
    return L.product_intro(h, g, j, bd)


@theorem(theory="product_measures")
def integral_finite_union(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], S: Fn[nat, Set[a]], p: Fn[nat, real], r: real, N: nat):
    "The integral is additive over finitely many disjoint measurable sets."
    hx, hS, dj, hp = given(has_lebesgue_integral(D, m, X, r), all(S(n) in measurable_sets(D) for n in nat),
                           all(all(all(implies((w in S(i)) and (w in S(j)), i == j) for w in a) for j in nat) for i in nat),
                           all(has_lebesgue_integral(D, m, lambda w: X(w) if w in S(n) else 0, p(n)) for n in nat))
    show(has_lebesgue_integral(D, m, lambda w: X(w) if w in {w for w in a if any((i < N) and (w in S(i)) for i in nat)} else 0, psum(p, N)))

    match N:
        case 0:
            def U(n: nat):
                return {w for w in a if any((i < n) and (w in S(i)) for i in nat)}

            for n in nat:
                for w in a:
                    c: (w in U(n)) == any((i < n) and (w in S(i)) for i in nat) = L.member_collect
            for w in a:
                c0: (w in U(0)) == any((i < 0) and (w in S(i)) for i in nat) = L.member_collect
                if any((i < 0) and (w in S(i)) for i in nat):
                    i, hi = choose(any((i < 0) and (w in S(i)) for i in nat))
                    l0 = L.conjD1(hi)
                    bad: False = linarith(l0)
                    no: ~(w in U(0)) = auto
                else:
                    ne0: ~any((i < 0) and (w in S(i)) for i in nat)
                    no: ~(w in U(0)) = by(auto, c0, ne0)
                e: (X(w) if w in U(0) else 0) == 0 = L.if_not_P1(no)
                e2: 0 * X(w) == (X(w) if w in U(0) else 0) = linarith(e)
            z0 = L.lebesgue_integral_scale(hx, c=real(0))
            z1: 0 * r == 0 = arith
            p0: psum(p, 0) == 0 = L.psum_def_1
            z2: 0 * r == psum(p, 0) = linarith(z1, p0)
            r: has_lebesgue_integral(D, m, lambda w: X(w) if w in U(0) else 0, psum(p, 0)) = L.lint_same(z0, e2, z2)
            return r
        case Suc(k):
            ih = integral_finite_union(D, m, X, S, p, r, k)
            def U(n: nat):
                return {w for w in a if any((i < n) and (w in S(i)) for i in nat)}

            for n in nat:
                for w in a:
                    c: (w in U(n)) == any((i < n) and (w in S(i)) for i in nat) = L.member_collect
            hk = hp(k)
            sm = L.lebesgue_integral_add(ih, hk)
            for w in a:
                c1: (w in U(k)) == any((i < k) and (w in S(i)) for i in nat) = L.member_collect
                c2: (w in U(Suc(k))) == any((i < Suc(k)) and (w in S(i)) for i in nat) = L.member_collect
                if w in S(k):
                    yk: w in S(k)
                    lt: k < Suc(k) = arith
                    wit: any((i < Suc(k)) and (w in S(i)) for i in nat) = by(L.conjI(lt, yk), witness=k)
                    y2: w in U(Suc(k)) = by(auto, c2, wit)
                    if w in U(k):
                        yu: w in U(k)
                        ex: any((i < k) and (w in S(i)) for i in nat) = by(auto, c1, yu)
                        i, hi = choose(ex)
                        l1 = L.conjD1(hi)
                        l2 = L.conjD2(hi)
                        cj: (w in S(i)) and (w in S(k)) = L.conjI(l2, yk)
                        e: i == k = by(dj, cj)
                        bad: False = linarith(l1, e)
                    no: ~(w in U(k)) = auto
                    e1: (X(w) if w in U(k) else 0) == 0 = L.if_not_P1(no)
                    e3: (X(w) if w in S(k) else 0) == X(w) = L.if_P1(yk)
                    e4: (X(w) if w in U(Suc(k)) else 0) == X(w) = L.if_P1(y2)
                    q: (X(w) if w in U(k) else 0) + (X(w) if w in S(k) else 0) == (X(w) if w in U(Suc(k)) else 0) = linarith(e1, e3, e4)
                else:
                    nk: ~(w in S(k))
                    e3: (X(w) if w in S(k) else 0) == 0 = L.if_not_P1(nk)
                    if w in U(k):
                        yu: w in U(k)
                        ex: any((i < k) and (w in S(i)) for i in nat) = by(auto, c1, yu)
                        i, hi = choose(ex)
                        l1 = L.conjD1(hi)
                        l2 = L.conjD2(hi)
                        lt: i < Suc(k) = linarith(l1)
                        wit: any((i < Suc(k)) and (w in S(i)) for i in nat) = by(L.conjI(lt, l2), witness=i)
                        y2: w in U(Suc(k)) = by(auto, c2, wit)
                        e1: (X(w) if w in U(k) else 0) == X(w) = L.if_P1(yu)
                        e4: (X(w) if w in U(Suc(k)) else 0) == X(w) = L.if_P1(y2)
                        q: (X(w) if w in U(k) else 0) + (X(w) if w in S(k) else 0) == (X(w) if w in U(Suc(k)) else 0) = linarith(e1, e3, e4)
                    else:
                        nu: ~(w in U(k))
                        if any((i < Suc(k)) and (w in S(i)) for i in nat):
                            i, hi = choose(any((i < Suc(k)) and (w in S(i)) for i in nat))
                            l1 = L.conjD1(hi)
                            l2 = L.conjD2(hi)
                            if i == k:
                                ie: i == k
                                yk2: w in S(k) = by(ie, l2)
                                bad: False = auto
                            else:
                                ne: ~(i == k)
                                lt: i < k = linarith(l1, ne)
                                wit: any((i < k) and (w in S(i)) for i in nat) = by(L.conjI(lt, l2), witness=i)
                                y2: w in U(k) = by(auto, c1, wit)
                                bad2: False = auto
                            bad3: False = auto
                            no: ~(w in U(Suc(k))) = auto
                        else:
                            ne1: ~any((i < Suc(k)) and (w in S(i)) for i in nat)
                            no: ~(w in U(Suc(k))) = by(c2, ne1)
                        e1: (X(w) if w in U(k) else 0) == 0 = L.if_not_P1(nu)
                        e4: (X(w) if w in U(Suc(k)) else 0) == 0 = L.if_not_P1(no)
                        q: (X(w) if w in U(k) else 0) + (X(w) if w in S(k) else 0) == (X(w) if w in U(Suc(k)) else 0) = linarith(e1, e3, e4)
            ps: psum(p, Suc(k)) == psum(p, k) + p(k) = L.psum_def_2
            ps2: psum(p, k) + p(k) == psum(p, Suc(k)) = linarith(ps)
            r: has_lebesgue_integral(D, m, lambda w: X(w) if w in U(Suc(k)) else 0, psum(p, Suc(k))) = L.lint_same(sm, q, ps2)
            se: Suc(k) == k + 1 = arith
            z: has_lebesgue_integral(D, m, lambda w: X(w) if w in U(k + 1) else 0, psum(p, k + 1)) = by(se, r)
            return z


@theorem(theory="product_measures")
def integral_disjoint_union(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], S: Fn[nat, Set[a]], p: Fn[nat, real], r: real):
    "The integral is countably additive over disjoint measurable sets."
    hx, hS, dj, hp = given(has_lebesgue_integral(D, m, X, r), all(S(n) in measurable_sets(D) for n in nat),
                           all(all(all(implies((w in S(i)) and (w in S(j)), i == j) for w in a) for j in nat) for i in nat),
                           all(has_lebesgue_integral(D, m, lambda w: X(w) if w in S(n) else 0, p(n)) for n in nat))
    show(any(has_lebesgue_integral(D, m, lambda w: X(w) if any(w in S(n) for n in nat) else 0, z) and seq_lim(psum(p), z) for z in real))
    g = L.lint_measure(hx)
    sg = L.sigma_algebra_measurable_sets(g)

    def U(n: nat):
        return {w for w in a if any((i < n) and (w in S(i)) for i in nat)}

    for n in nat:
        for w in a:
            c: (w in U(n)) == any((i < n) and (w in S(i)) for i in nat) = L.member_collect
    for N in nat:
        zs1: has_lebesgue_integral(D, m, lambda w: X(w) if w in U(N) else 0, psum(p, N)) = L.integral_finite_union(hx, hS, dj, hp, N=N)
    zs: all(has_lebesgue_integral(D, m, lambda w: X(w) if w in U(N) else 0, psum(p, N)) for N in nat) = auto
    aex = L.lebesgue_integral_abs(hx)
    s0, hs = choose(aex)
    ab = L.conjD1(hs)
    for N in nat:
        for w in a:
            n0: 0 <= abs(X(w)) = L.real_abs_pos
            if w in U(N):
                y: w in U(N)
                e: (X(w) if w in U(N) else 0) == X(w) = L.if_P1(y)
                bnd: abs(X(w) if w in U(N) else 0) <= abs(X(w)) = by(e, L.real_le_refl)
            else:
                y: ~(w in U(N))
                e: (X(w) if w in U(N) else 0) == 0 = L.if_not_P1(y)
                e0: abs(real(0)) == 0 = L.real_abs_0
                bnd: abs(X(w) if w in U(N) else 0) <= abs(X(w)) = by(e, e0, n0)
    for w in a:
        if any(w in S(n) for n in nat):
            y: any(w in S(n) for n in nat)
            j, hj = choose(y)
            v: (X(w) if any(w in S(n) for n in nat) else 0) == X(w) = L.if_P1(y)
            for N in nat:
                if Suc(j) <= N:
                    ge: Suc(j) <= N
                    lt: j < N = linarith(ge)
                    wit: any((i < N) and (w in S(i)) for i in nat) = by(L.conjI(lt, hj), witness=j)
                    c2: (w in U(N)) == any((i < N) and (w in S(i)) for i in nat) = L.member_collect
                    u: w in U(N) = by(auto, c2, wit)
                    e: (X(w) if w in U(N) else 0) == X(w) = L.if_P1(u)
                    eq: (X(w) if w in U(N) else 0) == (X(w) if any(w in S(n) for n in nat) else 0) = linarith(e, v)
            ev: seq_lim(lambda N: X(w) if w in U(N) else 0, X(w) if any(w in S(n) for n in nat) else 0) = L.seq_lim_eventually(eq)
        else:
            y: ~any(w in S(n) for n in nat)
            v: (X(w) if any(w in S(n) for n in nat) else 0) == 0 = L.if_not_P1(y)
            for N in nat:
                if 0 <= N:
                    c2: (w in U(N)) == any((i < N) and (w in S(i)) for i in nat) = L.member_collect
                    if any((i < N) and (w in S(i)) for i in nat):
                        i, hi = choose(any((i < N) and (w in S(i)) for i in nat))
                        wit: any(w in S(n) for n in nat) = by(L.conjD2(hi), witness=i)
                        bad: False = auto
                        no: ~(w in U(N)) = auto
                    else:
                        ne0: ~any((i < N) and (w in S(i)) for i in nat)
                        no: ~(w in U(N)) = by(auto, c2, ne0)
                    e: (X(w) if w in U(N) else 0) == 0 = L.if_not_P1(no)
                    eq: (X(w) if w in U(N) else 0) == (X(w) if any(w in S(n) for n in nat) else 0) = linarith(e, v)
            ev: seq_lim(lambda N: X(w) if w in U(N) else 0, X(w) if any(w in S(n) for n in nat) else 0) = L.seq_lim_eventually(eq)
    dc = L.lebesgue_integral_dominated_convergence(zs, ab, bnd, ev)
    return dc


@theorem(theory="product_measures")
def integral_eq_on_generated(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real], G: Set[Set[a]], A: Set[a], r: real, s: real):
    "Two integrable functions with equal integrals over a family closed under intersections of two have equal integrals over the sets it generates."
    hx, hy, gm, gi, gu, eq, ag, ha = given(has_lebesgue_integral(D, m, X, r), has_lebesgue_integral(D, m, Y, s),
                                           all(implies(S in G, S in measurable_sets(D)) for S in psetsa),
                                           all(all(implies((S in G) and (T in G), {w for w in a if (w in S) and (w in T)} in G) for T in psetsa) for S in psetsa),
                                           Set[a].univ in G,
                                           all(all(implies(S in G, implies(has_lebesgue_integral(D, m, lambda w: X(w) if w in S else 0, t), has_lebesgue_integral(D, m, lambda w: Y(w) if w in S else 0, t))) for t in real) for S in psetsa),
                                           all(implies(sigma_algebra(C), implies(all(implies(S in G, S in C) for S in psetsa), A in C)) for C in pclasses),
                                           A in measurable_sets(D))
    show(all(implies(has_lebesgue_integral(D, m, lambda w: X(w) if w in A else 0, t), has_lebesgue_integral(D, m, lambda w: Y(w) if w in A else 0, t)) for t in real))
    g = L.lint_measure(hx)
    sg = L.sigma_algebra_measurable_sets(g)
    sd = L.sigma_algebra_def(sg)
    top: Set[a].univ in measurable_sets(D) = L.conjD1(sd)
    cl: all(implies(C in measurable_sets(D), diff(Set[a].univ, C) in measurable_sets(D)) for C in psetsa) = L.conjD1(L.conjD2(sd))
    un: all(implies(all(T(n) in measurable_sets(D) for n in nat), {w for w in a if any(w in T(n) for n in nat)} in measurable_sets(D)) for T in psetseqs) = L.conjD2(L.conjD2(sd))

    def Q(S: Set[a]):
        return all(implies(has_lebesgue_integral(D, m, lambda w: X(w) if w in S else 0, t), has_lebesgue_integral(D, m, lambda w: Y(w) if w in S else 0, t)) for t in real)

    K = {S for S in psetsa if (S in measurable_sets(D)) and Q(S)}
    for S in psetsa:
        mk: (S in {S for S in psetsa if (S in measurable_sets(D)) and Q(S)}) == ((S in measurable_sets(D)) and Q(S)) = L.member_collect

    # the whole space gives r = s
    for w in a:
        u: w in Set[a].univ = L.member_univ
        ex: (X(w) if w in Set[a].univ else 0) == X(w) = L.if_P1(u)
        ey: (Y(w) if w in Set[a].univ else 0) == Y(w) = L.if_P1(u)
        xx: X(w) == (X(w) if w in Set[a].univ else 0) = linarith(ex)
        yy: (Y(w) if w in Set[a].univ else 0) == Y(w) = linarith(ey)
    rr: r == r = L.eq_refl
    ux = L.lint_same(hx, xx, rr)
    e0 = eq(Set[a].univ, r)
    uy: has_lebesgue_integral(D, m, lambda w: Y(w) if w in Set[a].univ else 0, r) = by(e0, gu, ux)
    hy1 = L.lint_same(uy, yy, rr)
    rs: r == s = L.lebesgue_integral_unique(hy1, hy)

    # G is inside K
    for S in psetsa:
        if S in G:
            sg1: S in G
            m1: S in measurable_sets(D) = by(gm, sg1)
            for t in real:
                if has_lebesgue_integral(D, m, lambda w: X(w) if w in S else 0, t):
                    h1: has_lebesgue_integral(D, m, lambda w: X(w) if w in S else 0, t)
                    e1 = eq(S, t)
                    h2: has_lebesgue_integral(D, m, lambda w: Y(w) if w in S else 0, t) = by(e1, sg1, h1)
            q1: Q(S) = auto
            k1: S in K = by(auto, mk(S), L.conjI(m1, q1))
        gk1: implies(S in G, S in K) = auto

    # the empty set
    for w in a:
        c0: (w in {w for w in a if False}) == False = L.member_collect
        no: ~(w in {w for w in a if False}) = by(auto, c0)
        ex: (X(w) if w in {w for w in a if False} else 0) == 0 = L.if_not_P1(no)
        ey: (Y(w) if w in {w for w in a if False} else 0) == 0 = L.if_not_P1(no)
        ez: (X(w) if w in {w for w in a if False} else 0) == (Y(w) if w in {w for w in a if False} else 0) = linarith(ex, ey)
    for t in real:
        if has_lebesgue_integral(D, m, lambda w: X(w) if w in {w for w in a if False} else 0, t):
            h1: has_lebesgue_integral(D, m, lambda w: X(w) if w in {w for w in a if False} else 0, t)
            tt: t == t = L.eq_refl
            h2: has_lebesgue_integral(D, m, lambda w: Y(w) if w in {w for w in a if False} else 0, t) = L.lint_same(h1, ez, tt)
    qe: Q({w for w in a if False}) = auto
    for w in a:
        c0: (w in {w for w in a if False}) == False = L.member_collect
        c1: ~(w in Set[a]()) = L.member_empty
        c2: (w in {w for w in a if False}) == (w in Set[a]()) = by(auto, c0, c1)
    eqe: {w for w in a if False} == Set[a]() = L.member_ext(c2)
    me: Set[a]() in measurable_sets(D) = L.cond_empty_in(sg)
    me2: {w for w in a if False} in measurable_sets(D) = by(eqe, me)
    z: {w for w in a if False} in K = by(auto, mk({w for w in a if False}), L.conjI(me2, qe))

    # complements
    for S in psetsa:
        if S in K:
            sk: S in K
            both: (S in measurable_sets(D)) and Q(S) = by(auto, mk(S), sk)
            sm1 = L.conjD1(both)
            qs = L.conjD2(both)
            c1: diff(Set[a].univ, S) in measurable_sets(D) = by(cl, sm1)
            for w in a:
                c2: (w in {w for w in a if ~(w in S)}) == ~(w in S) = L.member_collect
                c3: (w in diff(Set[a].univ, S)) == ((w in Set[a].univ) and ~(w in S)) = L.member_diff
                c4: w in Set[a].univ = L.member_univ
                c5: (w in {w for w in a if ~(w in S)}) == (w in diff(Set[a].univ, S)) = by(auto, c2, c3, c4)
            qq: {w for w in a if ~(w in S)} == diff(Set[a].univ, S) = L.member_ext(c5)
            cm: {w for w in a if ~(w in S)} in measurable_sets(D) = by(qq, c1)
            x1 = L.lint_restrict(hx, sm1)
            x2, hx2 = choose(x1)
            y2: has_lebesgue_integral(D, m, lambda w: Y(w) if w in S else 0, x2) = by(qs, hx2)
            sx = L.lebesgue_integral_sub(hx, hx2)
            sy = L.lebesgue_integral_sub(hy, y2)
            for w in a:
                c2: (w in {w for w in a if ~(w in S)}) == ~(w in S) = L.member_collect
                if w in S:
                    y: w in S
                    no: ~(w in {w for w in a if ~(w in S)}) = by(auto, c2, y)
                    e1: (X(w) if w in {w for w in a if ~(w in S)} else 0) == 0 = L.if_not_P1(no)
                    e2: (X(w) if w in S else 0) == X(w) = L.if_P1(y)
                    e3: (Y(w) if w in {w for w in a if ~(w in S)} else 0) == 0 = L.if_not_P1(no)
                    e4: (Y(w) if w in S else 0) == Y(w) = L.if_P1(y)
                    xq: X(w) - (X(w) if w in S else 0) == (X(w) if w in {w for w in a if ~(w in S)} else 0) = linarith(e1, e2)
                    yq: Y(w) - (Y(w) if w in S else 0) == (Y(w) if w in {w for w in a if ~(w in S)} else 0) = linarith(e3, e4)
                else:
                    y: ~(w in S)
                    yes: w in {w for w in a if ~(w in S)} = by(auto, c2, y)
                    e1: (X(w) if w in {w for w in a if ~(w in S)} else 0) == X(w) = L.if_P1(yes)
                    e2: (X(w) if w in S else 0) == 0 = L.if_not_P1(y)
                    e3: (Y(w) if w in {w for w in a if ~(w in S)} else 0) == Y(w) = L.if_P1(yes)
                    e4: (Y(w) if w in S else 0) == 0 = L.if_not_P1(y)
                    xq: X(w) - (X(w) if w in S else 0) == (X(w) if w in {w for w in a if ~(w in S)} else 0) = linarith(e1, e2)
                    yq: Y(w) - (Y(w) if w in S else 0) == (Y(w) if w in {w for w in a if ~(w in S)} else 0) = linarith(e3, e4)
            w1: r - x2 == r - x2 = L.eq_refl
            cx = L.lint_same(sx, xq, w1)
            w2: s - x2 == r - x2 = linarith(rs)
            cy = L.lint_same(sy, yq, w2)
            for t in real:
                if has_lebesgue_integral(D, m, lambda w: X(w) if w in {w for w in a if ~(w in S)} else 0, t):
                    h1: has_lebesgue_integral(D, m, lambda w: X(w) if w in {w for w in a if ~(w in S)} else 0, t)
                    te: r - x2 == t = L.lebesgue_integral_unique(cx, h1)
                    ww: all((Y(w) if w in {w for w in a if ~(w in S)} else 0) == (Y(w) if w in {w for w in a if ~(w in S)} else 0) for w in a) = auto
                    h2: has_lebesgue_integral(D, m, lambda w: Y(w) if w in {w for w in a if ~(w in S)} else 0, t) = by(te, cy)
            q3: Q({w for w in a if ~(w in S)}) = auto
            kc: {w for w in a if ~(w in S)} in K = by(auto, mk({w for w in a if ~(w in S)}), L.conjI(cm, q3))
        ccl: implies(S in K, {w for w in a if ~(w in S)} in K) = auto

    # disjoint unions
    for S in psetseqs:
        if all(S(n) in K for n in nat) and all(all(all(implies((w in S(i)) and (w in S(j)), i == j) for w in a) for j in nat) for i in nat):
            hp: all(S(n) in K for n in nat) and all(all(all(implies((w in S(i)) and (w in S(j)), i == j) for w in a) for j in nat) for i in nat)
            ka = L.conjD1(hp)
            dj = L.conjD2(hp)
            for n in nat:
                sk: S(n) in K = ka
                both: (S(n) in measurable_sets(D)) and Q(S(n)) = by(auto, mk(S(n)), sk)
                mn: S(n) in measurable_sets(D) = L.conjD1(both)
            um: {w for w in a if any(w in S(n) for n in nat)} in measurable_sets(D) = by(un, mn)

            def pf(n: nat):
                return lebesgue_integral(D, m, lambda w: X(w) if w in S(n) else 0)

            for n in nat:
                sk: S(n) in K = ka
                both: (S(n) in measurable_sets(D)) and Q(S(n)) = by(auto, mk(S(n)), sk)
                mn1: S(n) in measurable_sets(D) = L.conjD1(both)
                qn: Q(S(n)) = L.conjD2(both)
                ex1 = L.lint_restrict(hx, mn1)
                t, ht = choose(ex1)
                ev: lebesgue_integral(D, m, lambda w: X(w) if w in S(n) else 0) == t = L.lebesgue_integral_eq(ht)
                pn: pf(n) == t = by(ev)
                xn: has_lebesgue_integral(D, m, lambda w: X(w) if w in S(n) else 0, pf(n)) = by(pn, ht)
                yn: has_lebesgue_integral(D, m, lambda w: Y(w) if w in S(n) else 0, pf(n)) = by(qn, xn)
            ux = L.integral_disjoint_union(hx, mn, dj, xn)
            zx, hzx = choose(ux)
            uy = L.integral_disjoint_union(hy, mn, dj, yn)
            zy, hzy = choose(uy)
            lx = L.conjD1(hzx)
            ly = L.conjD1(hzy)
            sx1 = L.conjD2(hzx)
            sy1 = L.conjD2(hzy)
            zz: zx == zy = L.seq_lim_unique(sx1, sy1)
            for t in real:
                if has_lebesgue_integral(D, m, lambda w: X(w) if w in {w for w in a if any(w in S(n) for n in nat)} else 0, t):
                    h1: has_lebesgue_integral(D, m, lambda w: X(w) if w in {w for w in a if any(w in S(n) for n in nat)} else 0, t)
                    for w in a:
                        c: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = L.member_collect
                        if any(w in S(n) for n in nat):
                            y: any(w in S(n) for n in nat)
                            yy: w in {w for w in a if any(w in S(n) for n in nat)} = by(auto, c, y)
                            a1: (X(w) if w in {w for w in a if any(w in S(n) for n in nat)} else 0) == X(w) = L.if_P1(yy)
                            a2: (X(w) if any(w in S(n) for n in nat) else 0) == X(w) = L.if_P1(y)
                            a3: (Y(w) if w in {w for w in a if any(w in S(n) for n in nat)} else 0) == Y(w) = L.if_P1(yy)
                            a4: (Y(w) if any(w in S(n) for n in nat) else 0) == Y(w) = L.if_P1(y)
                            xq: (X(w) if any(w in S(n) for n in nat) else 0) == (X(w) if w in {w for w in a if any(w in S(n) for n in nat)} else 0) = linarith(a1, a2)
                            yq: (Y(w) if any(w in S(n) for n in nat) else 0) == (Y(w) if w in {w for w in a if any(w in S(n) for n in nat)} else 0) = linarith(a3, a4)
                        else:
                            y: ~any(w in S(n) for n in nat)
                            yy: ~(w in {w for w in a if any(w in S(n) for n in nat)}) = by(c, y)
                            a1: (X(w) if w in {w for w in a if any(w in S(n) for n in nat)} else 0) == 0 = L.if_not_P1(yy)
                            a2: (X(w) if any(w in S(n) for n in nat) else 0) == 0 = L.if_not_P1(y)
                            a3: (Y(w) if w in {w for w in a if any(w in S(n) for n in nat)} else 0) == 0 = L.if_not_P1(yy)
                            a4: (Y(w) if any(w in S(n) for n in nat) else 0) == 0 = L.if_not_P1(y)
                            xq: (X(w) if any(w in S(n) for n in nat) else 0) == (X(w) if w in {w for w in a if any(w in S(n) for n in nat)} else 0) = linarith(a1, a2)
                            yq: (Y(w) if any(w in S(n) for n in nat) else 0) == (Y(w) if w in {w for w in a if any(w in S(n) for n in nat)} else 0) = linarith(a3, a4)
                    zr: zx == zx = L.eq_refl
                    cx = L.lint_same(lx, xq, zr)
                    te: zx == t = L.lebesgue_integral_unique(cx, h1)
                    zt: zy == t = linarith(zz, te)
                    h2: has_lebesgue_integral(D, m, lambda w: Y(w) if w in {w for w in a if any(w in S(n) for n in nat)} else 0, t) = L.lint_same(ly, yq, zt)
            q4: Q({w for w in a if any(w in S(n) for n in nat)}) = auto
            ku: {w for w in a if any(w in S(n) for n in nat)} in K = by(auto, mk({w for w in a if any(w in S(n) for n in nat)}), L.conjI(um, q4))
        dun: implies(all(S(n) in K for n in nat) and all(all(all(implies((w in S(i)) and (w in S(j)), i == j) for w in a) for j in nat) for i in nat), {w for w in a if any(w in S(n) for n in nat)} in K) = auto
    res: A in K = L.pi_lambda_sets(gu, gi, gk1, z, ccl, dun, ag)
    both: (A in measurable_sets(D)) and Q(A) = by(auto, mk(A), res)
    qa = L.conjD2(both)
    return qa


@theorem(theory="product_measures")
def measure_unique_generated(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[a]], k: "'a set ⇒ real", G: Set[Set[a]], A: Set[a]):
    "Two finite measures of the same total mass that agree on a family closed under intersections of two agree on the sets it generates."
    h, g, ud, ue, tot, gu, gi, ag, ha = given(is_measure(D, m), is_measure(E, k), Set[a].univ in D, Set[a].univ in E, m(Set[a].univ) == k(Set[a].univ),
                                              Set[a].univ in G,
                                              all(all(implies((S in G) and (T in G), {w for w in a if (w in S) and (w in T)} in G) for T in psetsa) for S in psetsa),
                                              all(implies(S in G, (S in D) and (S in E) and (m(S) == k(S))) for S in psetsa),
                                              all(implies(sigma_algebra(C), implies(all(implies(S in G, S in C) for S in psetsa), A in C)) for C in pclasses))
    show((A in D) and (A in E) and (m(A) == k(A)))

    def Q(S: Set[a]):
        return (S in D) and (S in E) and (m(S) == k(S))

    K = {S for S in psetsa if Q(S)}
    for S in psetsa:
        mk: (S in {S for S in psetsa if Q(S)}) == Q(S) = L.member_collect

    for S in psetsa:
        if S in G:
            sg1: S in G
            q1: Q(S) = by(ag, sg1)
            k1: S in K = by(auto, mk(S), q1)
        gk1: implies(S in G, S in K) = auto

    for w in a:
        c0: (w in {w for w in a if False}) == False = L.member_collect
        c1: ~(w in Set[a]()) = L.member_empty
        c2: (w in {w for w in a if False}) == (w in Set[a]()) = by(auto, c0, c1)
    eqe: {w for w in a if False} == Set[a]() = L.member_ext(c2)
    ed = L.measure_empty(h)
    ee = L.measure_empty(g)
    d0 = L.conjD1(ed)
    e0 = L.conjD1(ee)
    zd = L.conjD2(ed)
    ze = L.conjD2(ee)
    me: m(Set[a]()) == k(Set[a]()) = linarith(zd, ze)
    qz: Q(Set[a]()) = L.conjI(d0, L.conjI(e0, me))
    qz2: Q({w for w in a if False}) = by(eqe, qz)
    z: {w for w in a if False} in K = by(auto, mk({w for w in a if False}), qz2)

    for S in psetsa:
        if S in K:
            sk: S in K
            qs: Q(S) = by(auto, mk(S), sk)
            sd = L.conjD1(qs)
            se = L.conjD1(L.conjD2(qs))
            sv = L.conjD2(L.conjD2(qs))
            c1: diff(Set[a].univ, S) in D = L.measure_diff(h, ud, sd)
            c2: diff(Set[a].univ, S) in E = L.measure_diff(g, ue, se)
            for w in a:
                m1: (w in {w for w in a if ~(w in S)}) == ~(w in S) = L.member_collect
                m2: (w in diff(Set[a].univ, S)) == ((w in Set[a].univ) and ~(w in S)) = L.member_diff
                m3: w in Set[a].univ = L.member_univ
                m4: (w in Set[a].univ) == ((w in S) or (w in diff(Set[a].univ, S))) = by(auto, m2, m3)
                m5: (w in {w for w in a if ~(w in S)}) == (w in diff(Set[a].univ, S)) = by(auto, m1, m2, m3)
                m6: (w in diff(S, Set[a].univ)) == ((w in S) and ~(w in Set[a].univ)) = L.member_diff
                m7: ~(w in diff(S, Set[a].univ)) = by(auto, m6, m3)
                m8: (w in diff(diff(Set[a].univ, S), S)) == ((w in diff(Set[a].univ, S)) and ~(w in S)) = L.member_diff
                m9: (w in diff(diff(Set[a].univ, S), S)) == (w in diff(Set[a].univ, S)) = by(auto, m8, m2)
            qq: {w for w in a if ~(w in S)} == diff(Set[a].univ, S) = L.member_ext(m5)
            dq: diff(diff(Set[a].univ, S), S) == diff(Set[a].univ, S) = L.member_ext(m9)
            ud2 = L.measure_union(h, sd, c1, m4)
            ue2 = L.measure_union(g, se, c2, m4)
            a1: m(Set[a].univ) == m(S) + m(diff(diff(Set[a].univ, S), S)) = L.conjD2(ud2)
            a2: k(Set[a].univ) == k(S) + k(diff(diff(Set[a].univ, S), S)) = L.conjD2(ue2)
            a3: m(Set[a].univ) == m(S) + m(diff(Set[a].univ, S)) = by(dq, a1)
            a4: k(Set[a].univ) == k(S) + k(diff(Set[a].univ, S)) = by(dq, a2)
            cv: m(diff(Set[a].univ, S)) == k(diff(Set[a].univ, S)) = linarith(a3, a4, tot, sv)
            qc: Q(diff(Set[a].univ, S)) = L.conjI(c1, L.conjI(c2, cv))
            qc2: Q({w for w in a if ~(w in S)}) = by(qq, qc)
            kc: {w for w in a if ~(w in S)} in K = by(auto, mk({w for w in a if ~(w in S)}), qc2)
        ccl: implies(S in K, {w for w in a if ~(w in S)} in K) = auto

    for S in psetseqs:
        if all(S(n) in K for n in nat) and all(all(all(implies((w in S(i)) and (w in S(j)), i == j) for w in a) for j in nat) for i in nat):
            hp: all(S(n) in K for n in nat) and all(all(all(implies((w in S(i)) and (w in S(j)), i == j) for w in a) for j in nat) for i in nat)
            ka = L.conjD1(hp)
            dj = L.conjD2(hp)
            for n in nat:
                sk: S(n) in K = ka
                qn: Q(S(n)) = by(auto, mk(S(n)), sk)
                sdn: S(n) in D = L.conjD1(qn)
                sen: S(n) in E = L.conjD1(L.conjD2(qn))
                svn: m(S(n)) == k(S(n)) = L.conjD2(L.conjD2(qn))
                for w in a:
                    in1: implies(w in S(n), w in Set[a].univ) = by(auto, L.member_univ)
            udu: {w for w in a if any(w in S(n) for n in nat)} in D = L.measure_bounded_union(h, sdn, ud, in1)
            ueu: {w for w in a if any(w in S(n) for n in nat)} in E = L.measure_bounded_union(g, sen, ue, in1)
            sm = L.measure_count_in(h, sdn, dj, ud, in1)
            sk2 = L.measure_count_in(g, sen, dj, ue, in1)
            for N in nat:
                for n in nat:
                    pq: m(S(n)) == k(S(n)) = svn
            fe: (lambda n: m(S(n))) == (lambda n: k(S(n))) = L.extension(svn)
            sm2: seq_lim(psum(lambda n: k(S(n))), m({w for w in a if any(w in S(n) for n in nat)})) = by(fe, sm)
            vv: m({w for w in a if any(w in S(n) for n in nat)}) == k({w for w in a if any(w in S(n) for n in nat)}) = L.seq_lim_unique(sm2, sk2)
            qu: Q({w for w in a if any(w in S(n) for n in nat)}) = L.conjI(udu, L.conjI(ueu, vv))
            ku: {w for w in a if any(w in S(n) for n in nat)} in K = by(auto, mk({w for w in a if any(w in S(n) for n in nat)}), qu)
        dun: implies(all(S(n) in K for n in nat) and all(all(all(implies((w in S(i)) and (w in S(j)), i == j) for w in a) for j in nat) for i in nat), {w for w in a if any(w in S(n) for n in nat)} in K) = auto
    res: A in K = L.pi_lambda_sets(gu, gi, gk1, z, ccl, dun, ha)
    q: Q(A) = by(auto, mk(A), res)
    return q
