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
register_domain("pfunseqs")(lambda _c, _e: Domain(TFun(NatType, TFun(TVar("a"), RealType))))
register_domain("pfunseqs2")(lambda _c, _e: Domain(TFun(NatType, TFun(NatType, TFun(TVar("a"), RealType)))))
register_domain("ppsets2")(lambda _c, _e: Domain(TConst("set", TConst("prod", TVar("b"), TVar("a")))))
register_domain("pfunsb")(lambda _c, _e: Domain(TFun(TVar("b"), RealType)))
register_domain("pfuns")(lambda _c, _e: Domain(TFun(TVar("a"), RealType)))
register_domain("pairs")(lambda _c, _e: Domain(TConst("prod", TVar("a"), TVar("b"))))
register_domain("psetseqs2")(lambda _c, _e: Domain(TFun(NatType, TConst("set", TConst("prod", TVar("a"), TVar("b"))))))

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
    ('measure_unique_generated',
     {"name": "product_joint_same", "ty": "thm", "vars": {"M": "'a set set", "N": "'b set set", "R": "'a ⇒ 'b ⇒ bool", "T": "'a ⇒ 'b ⇒ bool"}, "prop": "joint_event M N R ⟶ (∀x. ∀y. R x y ⟷ T x y) ⟶ joint_event M N T"}),
    ('product_joint_same',
     {"name": "product_joint_or", "ty": "thm", "vars": {"M": "'a set set", "N": "'b set set", "R": "'a ⇒ 'b ⇒ bool", "T": "'a ⇒ 'b ⇒ bool"}, "prop": "joint_event M N R ⟶ joint_event M N T ⟶ joint_event M N (λx. λy. R x y ∨ T x y)"}),
    ('product_joint_or',
     {"name": "product_joint_diff", "ty": "thm", "vars": {"M": "'a set set", "N": "'b set set", "R": "'a ⇒ 'b ⇒ bool", "T": "'a ⇒ 'b ⇒ bool"}, "prop": ["joint_event M N R ", "⟶ joint_event M N T ⟶ joint_event M N (λx. λy. R x y ∧ ¬(T x y))"]}),
    ('product_joint_diff',
     {"name": "product_integral_psum", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "X": "nat ⇒ 'a ⇒ real", "p": "nat ⇒ real", "h0": "real", "N": "nat"}, "prop": ["has_lebesgue_integral D m (λw. 0) h0 ", "⟶ (∀n. has_lebesgue_integral D m (X n) (p n)) ", "   ⟶ has_lebesgue_integral D m (λw. psum (λi. X i w) N) (psum p N)"]}),
    ('product_integral_psum',
     {"name": "product_slice_facts", "ty": "thm", "vars": {"D": "'a set set", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "B": "'b set", "x": "'a"}, "prop": ["is_measure E k ", "⟶ joint_event (measurable_sets D) (measurable_sets E) R ", "   ⟶ B ∈ E ⟶ {y. R x y} ∩ B ∈ E ∧ 0 ≤ k ({y. R x y} ∩ B) ∧ k ({y. R x y} ∩ B) ≤ k B"]}),
    ('product_slice_facts',
     {"name": "product_inner_le", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "T": "'a ⇒ 'b ⇒ bool", "A": "'a set", "B": "'b set", "C": "'a set", "F": "'b set", "s": "real", "t": "real"}, "prop": ["is_measure E k ", "⟶ joint_event (measurable_sets D) (measurable_sets E) R ", "   ⟶ joint_event (measurable_sets D) (measurable_sets E) T ", "      ⟶ B ∈ E ", "         ⟶ F ∈ E ", "            ⟶ (∀x. ∀y. R x y ⟶ T x y) ", "               ⟶ (∀x. x ∈ A ⟶ x ∈ C) ", "                  ⟶ (∀y. y ∈ B ⟶ y ∈ F) ", "                     ⟶ has_lebesgue_integral D m (λx. if x ∈ A then k ({y. R x y} ∩ B) else 0) s ", "                        ⟶ has_lebesgue_integral D m (λx. if x ∈ C then k ({y. T x y} ∩ F) else 0) t ", "                           ⟶ s ≤ t"]}),
    ('product_inner_le',
     {"name": "product_inner_two", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "T": "'a ⇒ 'b ⇒ bool", "V": "'a ⇒ 'b ⇒ bool", "A": "'a set", "B": "'b set", "C": "'a set", "F": "'b set", "r": "real", "s": "real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ joint_event (measurable_sets D) (measurable_sets E) R ", "      ⟶ joint_event (measurable_sets D) (measurable_sets E) T ", "         ⟶ A ∈ D ", "            ⟶ B ∈ E ", "               ⟶ C ∈ D ", "                  ⟶ F ∈ E ", "                     ⟶ (∀x. ∀y. R x y ⟶ V x y) ", "                        ⟶ (∀x. ∀y. T x y ⟶ V x y) ", "                           ⟶ (∀x. ∀y. ¬(R x y ∧ T x y)) ", "                              ⟶ has_lebesgue_integral D m (λx. if x ∈ A then k ({y. R x y} ∩ B) else 0) r ", "                                 ⟶ has_lebesgue_integral D m (λx. if x ∈ C then k ({y. T x y} ∩ F) else 0) s ", "                                    ⟶ (∀t. has_product D m E k V t ⟶ r + s ≤ t)"]}),
    ('product_inner_two',
     {"name": "product_super", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "T": "'a ⇒ 'b ⇒ bool", "V": "'a ⇒ 'b ⇒ bool", "r": "real", "s": "real", "t": "real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ has_product D m E k R r ", "      ⟶ has_product D m E k T s ", "         ⟶ has_product D m E k V t ", "            ⟶ (∀x. ∀y. R x y ⟶ V x y) ", "               ⟶ (∀x. ∀y. T x y ⟶ V x y) ⟶ (∀x. ∀y. ¬(R x y ∧ T x y)) ⟶ r + s ≤ t"]}),
    ('product_super',
     {"name": "product_inner_union", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "S": "nat ⇒ 'a ⇒ 'b ⇒ bool", "A": "'a set", "B": "'b set", "p": "nat ⇒ real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ (∀n. joint_event (measurable_sets D) (measurable_sets E) (S n)) ", "      ⟶ A ∈ D ", "         ⟶ B ∈ E ", "            ⟶ (∀i. ∀j. ∀x. ∀y. S i x y ∧ S j x y ⟶ i = j) ", "               ⟶ (∀n. has_lebesgue_integral D m (λx. if x ∈ A then k ({y. S n x y} ∩ B) else 0) (p n)) ", "                  ⟶ (∃z. has_lebesgue_integral D m (λx. if x ∈ A then k ({y. ∃n. S n x y} ∩ B) else 0) z ∧ ", "                        seq_lim (psum p) z)"]}),
    ('product_inner_union',
     {"name": "product_nonneg", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "r": "real"}, "prop": "is_measure D m ⟶ is_measure E k ⟶ has_product D m E k R r ⟶ 0 ≤ r"}),
    ('product_nonneg',
     {"name": "product_finite_parts", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "S": "nat ⇒ 'a ⇒ 'b ⇒ bool", "r": "nat ⇒ real", "V": "'a ⇒ 'b ⇒ bool", "t": "real", "N": "nat"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ (∀n. has_product D m E k (S n) (r n)) ", "      ⟶ has_product D m E k V t ", "         ⟶ (∀n. ∀x. ∀y. S n x y ⟶ V x y) ", "            ⟶ (∀i. ∀j. ∀x. ∀y. S i x y ∧ S j x y ⟶ i = j) ", "               ⟶ (∃u. has_product D m E k (λx. λy. ∃i. i < N ∧ S i x y) u ∧ psum r N ≤ u)"]}),
    ('product_finite_parts',
     {"name": "product_count", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "S": "nat ⇒ 'a ⇒ 'b ⇒ bool", "r": "nat ⇒ real", "c": "real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ (∀n. has_product D m E k (S n) (r n)) ", "      ⟶ (∀i. ∀j. ∀x. ∀y. S i x y ∧ S j x y ⟶ i = j) ", "         ⟶ (∀n. psum r n ≤ c) ", "            ⟶ (∃t. has_product D m E k (λx. λy. ∃n. S n x y) t ∧ seq_lim (psum r) t)"]}),
    ('product_count',
     {"name": "is_measure_product", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ⟶ is_measure (prod_sets D m E k) (λS. prod_measure D m E k S)"]}),
    ('is_measure_product',
     {"name": "prod_measure_rectangle", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "A": "'a set", "B": "'b set", "S": "('a, 'b) prod set"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ A ∈ D ", "      ⟶ B ∈ E ", "         ⟶ (∀x. ∀y. Pair x y ∈ S ⟷ x ∈ A ∧ y ∈ B) ", "            ⟶ S ∈ prod_sets D m E k ∧ prod_measure D m E k S = k B * m A"]}),
    ('prod_measure_rectangle',
     {"name": "product_measurable", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "S": "('a, 'b) prod set"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ joint_event (measurable_sets D) (measurable_sets E) (λx. λy. Pair x y ∈ S) ", "      ⟶ S ∈ measurable_sets (prod_sets D m E k)"]}),
    ('product_measurable',
     {"name": "product_swap_integral", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "A": "'a set", "B": "'b set", "s": "real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ joint_event (measurable_sets D) (measurable_sets E) R ", "      ⟶ A ∈ D ", "         ⟶ B ∈ E ", "            ⟶ has_lebesgue_integral D m (λx. if x ∈ A then k ({y. R x y} ∩ B) else 0) s ", "               ⟶ has_lebesgue_integral E k (λy. if y ∈ B then m ({x. R x y} ∩ A) else 0) s"]}),
    ('product_swap_integral',
     {"name": "product_swap", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "r": "real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ⟶ has_product D m E k R r ⟶ has_product E k D m (λy. λx. R x y) r"]}),
    ('product_swap',
     {"name": "product_exhaust", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real"}, "prop": ["is_measure D m ", "⟶ sigma_finite D ", "   ⟶ (∃T. (∀n::nat. T n ∈ D) ∧ (∀n. ∀w. w ∈ T n ⟶ w ∈ T (n + 1)) ∧ (∀w. ∃n. w ∈ T n))"]}),
    ('product_exhaust',
     {"name": "product_later", "ty": "thm", "vars": {"T": "nat ⇒ 'a set", "w": "'a", "i": "nat", "j": "nat"}, "prop": "(∀n. ∀w1. w1 ∈ T n ⟶ w1 ∈ T (n + 1)) ⟶ w ∈ T i ⟶ w ∈ T (i + j)"}),
    ('product_later',
     {"name": "product_tonelli_slices", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "r": "real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ sigma_finite D ", "      ⟶ sigma_finite E ", "         ⟶ has_product D m E k R r ", "            ⟶ (∃G. has_lebesgue_integral D m G r ∧ ", "                  almost_everywhere D m (λx. {y. R x y} ∈ E ∧ k ({y. R x y}) = G x))"]}),
    ('product_tonelli_slices',
     {"name": "product_tonelli_back", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "R": "'a ⇒ 'b ⇒ bool", "G": "'a ⇒ real", "r": "real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ sigma_finite D ", "      ⟶ sigma_finite E ", "         ⟶ joint_event (measurable_sets D) (measurable_sets E) R ", "            ⟶ has_lebesgue_integral D m G r ", "               ⟶ almost_everywhere D m (λx. {y. R x y} ∈ E ∧ k ({y. R x y}) = G x) ", "                  ⟶ has_product D m E k R r"]}),
    ('product_tonelli_back',
     {"name": "product_psum_longer", "ty": "thm", "vars": {"u": "nat ⇒ real", "n": "nat", "j": "nat"}, "prop": "(∀i. 0 ≤ u i) ⟶ psum u n ≤ psum u (n + j)"}),
    ('product_psum_longer',
     {"name": "product_step_bounds", "ty": "thm", "vars": {"t": "real", "d": "real", "N": "nat"}, "prop": ["0 ≤ t ", "⟶ 0 < d ", "   ⟶ psum (λi. if of_nat (i + 1) * d ≤ t then d else 0) N ≤ t ∧ ", "      (of_nat N * d ≤ t ", "       ⟶ psum (λi. if of_nat (i + 1) * d ≤ t then d else 0) N = of_nat N * d) ∧ ", "      (¬(of_nat N * d ≤ t) ", "       ⟶ t - d ≤ psum (λi. if of_nat (i + 1) * d ≤ t then d else 0) N)"]}),
    ('product_step_bounds',
     {"name": "product_step_refine", "ty": "thm", "vars": {"t": "real", "d": "real", "e": "real", "M": "nat"}, "prop": ["0 < d ", "⟶ e + e = d ", "   ⟶ psum (λi. if of_nat (i + 1) * d ≤ t then d else 0) M ≤ ", "      psum (λj. if of_nat (j + 1) * e ≤ t then e else 0) (M + M)"]}),
    ('product_step_refine',
     {"name": "product_dyadic", "ty": "thm", "vars": {"t": "real"}, "prop": ["0 ≤ t ", "⟶ (∀n. 0 ≤ ", "      psum (λi. if of_nat (i + 1) * (1 / 2) ^ n ≤ t then (1 / 2) ^ n else 0) ", "        (n * 2 ^ n) ∧ ", "      psum (λi. if of_nat (i + 1) * (1 / 2) ^ n ≤ t then (1 / 2) ^ n else 0) ", "        (n * 2 ^ n) ≤ ", "      t ∧ ", "      psum (λi. if of_nat (i + 1) * (1 / 2) ^ n ≤ t then (1 / 2) ^ n else 0) ", "        (n * 2 ^ n) ≤ ", "      psum (λi. if of_nat (i + 1) * (1 / 2) ^ Suc n ≤ t then (1 / 2) ^ Suc n else 0) ", "        (Suc n * 2 ^ Suc n)) ∧ ", "   seq_lim ", "     (λn. psum (λi. if of_nat (i + 1) * (1 / 2) ^ n ≤ t then (1 / 2) ^ n else 0) ", "          (n * 2 ^ n)) ", "     t"]}),
    ('product_dyadic',
     {"name": "product_tonelli", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "F": "('a, 'b) prod ⇒ real", "r": "real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ sigma_finite D ", "      ⟶ sigma_finite E ", "         ⟶ (∀z. 0 ≤ F z) ", "            ⟶ has_lebesgue_integral (prod_sets D m E k) (λS. prod_measure D m E k S) F r ", "               ⟶ (∃G. has_lebesgue_integral D m G r ∧ ", "                     almost_everywhere D m (λx. has_lebesgue_integral E k (λy. F (Pair x y)) (G x)))"]}),
    ('product_tonelli',
     {"name": "product_fubini", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "F": "('a, 'b) prod ⇒ real", "r": "real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ sigma_finite D ", "      ⟶ sigma_finite E ", "         ⟶ has_lebesgue_integral (prod_sets D m E k) (λS. prod_measure D m E k S) F r ", "            ⟶ (∃G. has_lebesgue_integral D m G r ∧ ", "                  almost_everywhere D m (λx. has_lebesgue_integral E k (λy. F (Pair x y)) (G x)))"]}),
    ('product_fubini',
     {"name": "product_image_swap", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "B": "('b, 'a) prod set"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ (B ∈ image_sets (λz. Pair (pair_snd z) (pair_fst z)) (prod_sets D m E k) ⟷ ", "       B ∈ prod_sets E k D m) ∧ ", "      image_measure (λz. Pair (pair_snd z) (pair_fst z)) (λS. prod_measure D m E k S) ", "        B = ", "      prod_measure E k D m B"]}),
    ('product_image_swap',
     {"name": "product_integral_swap", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "F": "('a, 'b) prod ⇒ real", "r": "real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ has_lebesgue_integral (prod_sets D m E k) (λS. prod_measure D m E k S) F r ", "      ⟶ has_lebesgue_integral (prod_sets E k D m) (λS. prod_measure E k D m S) ", "           (λq. F (Pair (pair_snd q) (pair_fst q))) ", "           r"]}),
    ('product_integral_swap',
     {"name": "product_fubini_swap", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "F": "('a, 'b) prod ⇒ real", "r": "real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ sigma_finite D ", "      ⟶ sigma_finite E ", "         ⟶ has_lebesgue_integral (prod_sets D m E k) (λS. prod_measure D m E k S) F r ", "            ⟶ (∃G. ∃H. has_lebesgue_integral D m G r ∧ ", "                    has_lebesgue_integral E k H r ∧ ", "                    almost_everywhere D m (λx. has_lebesgue_integral E k (λy. F (Pair x y)) (G x)) ∧ ", "                    almost_everywhere E k (λy. has_lebesgue_integral D m (λx. F (Pair x y)) (H y)))"]}),
    ('product_fubini_swap',
     {"name": "product_divide", "ty": "thm", "vars": {"c": "real", "x": "real", "y": "real"}, "prop": "0 < c ⟶ c * x ≤ y ⟶ x ≤ 1 / c * y"}),
    ('product_divide',
     {"name": "product_level", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "F": "('a, 'b) prod ⇒ real", "G": "'a ⇒ real", "r": "real", "c": "real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ (∀z. 0 ≤ F z) ", "      ⟶ 0 < c ", "         ⟶ joint_event (measurable_sets D) (measurable_sets E) (λx. λy. c ≤ F (Pair x y)) ", "            ⟶ has_lebesgue_integral D m G r ", "               ⟶ almost_everywhere D m (λx. has_lebesgue_integral E k (λy. F (Pair x y)) (G x)) ", "                  ⟶ {z. c ≤ F z} ∈ prod_sets D m E k"]}),
    ('product_level',
     {"name": "product_tonelli_converse", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "F": "('a, 'b) prod ⇒ real", "G": "'a ⇒ real", "r": "real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ sigma_finite D ", "      ⟶ sigma_finite E ", "         ⟶ (∀z. 0 ≤ F z) ", "            ⟶ (∀c. 0 < c ", "                  ⟶ joint_event (measurable_sets D) (measurable_sets E) (λx. λy. c ≤ F (Pair x y))) ", "               ⟶ has_lebesgue_integral D m G r ", "                  ⟶ almost_everywhere D m (λx. has_lebesgue_integral E k (λy. F (Pair x y)) (G x)) ", "                     ⟶ has_lebesgue_integral (prod_sets D m E k) (λS. prod_measure D m E k S) F r"]}),
    ('product_tonelli_converse',
     {"name": "product_integrable", "ty": "thm", "vars": {"D": "'a set set", "m": "'a set ⇒ real", "E": "'b set set", "k": "'b set ⇒ real", "F": "('a, 'b) prod ⇒ real", "G": "'a ⇒ real", "r": "real"}, "prop": ["is_measure D m ", "⟶ is_measure E k ", "   ⟶ sigma_finite D ", "      ⟶ sigma_finite E ", "         ⟶ (∀c. joint_event (measurable_sets D) (measurable_sets E) (λx. λy. c ≤ F (Pair x y))) ", "            ⟶ (∀c. joint_event (measurable_sets D) (measurable_sets E) ", "                    (λx. λy. c ≤ -(F (Pair x y)))) ", "               ⟶ has_lebesgue_integral D m G r ", "                  ⟶ almost_everywhere D m ", "                       (λx. has_lebesgue_integral E k (λy. abs (F (Pair x y))) (G x)) ", "                     ⟶ (∃s. has_lebesgue_integral (prod_sets D m E k) (λS. prod_measure D m E k S) F s)"]}),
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


@theorem(theory="product_measures")
def product_joint_same(M: Set[Set[a]], N: Set[Set[b]], R: Fn[a, b, bool], T: Fn[a, b, bool]):
    "Joint measurability depends only on the relation."
    j, e = given(joint_event(M, N, R), all(all(R(x, y) == T(x, y) for y in b) for x in a))
    show(joint_event(M, N, T))
    for x in a:
        for y in b:
            ex: R(x, y) == T(x, y) = e
        r: R(x) == T(x) = L.extension(ex)
    q: R == T = L.extension(r)
    return by(q, j)


@theorem(theory="product_measures")
def product_joint_or(M: Set[Set[a]], N: Set[Set[b]], R: Fn[a, b, bool], T: Fn[a, b, bool]):
    "The union of two jointly measurable relations is jointly measurable."
    j, t = given(joint_event(M, N, R), joint_event(M, N, T))
    show(joint_event(M, N, lambda x, y: R(x, y) or T(x, y)))

    def W(n: nat, x: a, y: b):
        return ((n == 0) and R(x, y)) or (~(n == 0) and T(x, y))

    for n in nat:
        if n == 0:
            z: n == 0
            for x in a:
                for y in b:
                    e: R(x, y) == W(n, x, y) = by(auto, z)
            r1: joint_event(M, N, lambda x, y: W(n, x, y)) = L.product_joint_same(j, e)
        else:
            z: ~(n == 0)
            for x in a:
                for y in b:
                    e: T(x, y) == W(n, x, y) = by(auto, z)
            r1: joint_event(M, N, lambda x, y: W(n, x, y)) = L.product_joint_same(t, e)
    u: joint_event(M, N, lambda x, y: any(W(n, x, y) for n in nat)) = L.joint_event_union(r1)
    for x in a:
        for y in b:
            n0: nat(0) == 0 = arith
            n1: ~(nat(1) == 0) = arith
            if R(x, y):
                rr: R(x, y)
                w0: W(0, x, y) = by(auto, rr)
                ex: any(W(n, x, y) for n in nat) = by(w0, witness=0)
                up: implies(R(x, y) or T(x, y), any(W(n, x, y) for n in nat)) = auto
            elif T(x, y):
                tt: T(x, y)
                w1: W(1, x, y) = by(auto, tt, n1)
                ex: any(W(n, x, y) for n in nat) = by(w1, witness=1)
                up: implies(R(x, y) or T(x, y), any(W(n, x, y) for n in nat)) = auto
            else:
                nn: ~(R(x, y) or T(x, y)) = auto
                up: implies(R(x, y) or T(x, y), any(W(n, x, y) for n in nat)) = auto
            if any(W(n, x, y) for n in nat):
                n, hn = choose(any(W(n, x, y) for n in nat))
                d: R(x, y) or T(x, y) = by(auto, hn)
            dn: implies(any(W(n, x, y) for n in nat), R(x, y) or T(x, y)) = auto
            e2: any(W(n, x, y) for n in nat) == (R(x, y) or T(x, y)) = by(auto, up, dn)
    return L.product_joint_same(u, e2)


@theorem(theory="product_measures")
def product_joint_diff(M: Set[Set[a]], N: Set[Set[b]], R: Fn[a, b, bool], T: Fn[a, b, bool]):
    "The difference of two jointly measurable relations is jointly measurable."
    j, t = given(joint_event(M, N, R), joint_event(M, N, T))
    show(joint_event(M, N, lambda x, y: R(x, y) and ~T(x, y)))
    n1: joint_event(M, N, lambda x, y: ~R(x, y)) = L.joint_event_not(j)
    o: joint_event(M, N, lambda x, y: ~R(x, y) or T(x, y)) = L.product_joint_or(n1, t)
    n2: joint_event(M, N, lambda x, y: ~(~R(x, y) or T(x, y))) = L.joint_event_not(o)
    for x in a:
        for y in b:
            e: (~(~R(x, y) or T(x, y))) == (R(x, y) and ~T(x, y)) = auto
    return L.product_joint_same(n2, e)


@theorem(theory="product_measures")
def product_integral_psum(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real", p: Fn[nat, real], h0: real, N: nat):
    "The integral of a finite sum."
    zi, hp = given(has_lebesgue_integral(D, m, lambda w: real(0), h0), all(has_lebesgue_integral(D, m, X(n), p(n)) for n in nat))
    show(has_lebesgue_integral(D, m, lambda w: psum(lambda i: X(i, w), N), psum(p, N)))
    match N:
        case 0:
            sc = L.lebesgue_integral_scale(zi, c=real(0))
            for w in a:
                e0: real(0) * real(0) == real(0) = arith
            v0: real(0) * h0 == 0 = arith
            z0 = L.lint_same(sc, e0, v0)
            h00: h0 == 0 = L.lebesgue_integral_unique(zi, z0)
            for w in a:
                e: 0 == psum(lambda i: X(i, w), 0) = L.psum_def_1
            p0: psum(p, 0) == 0 = L.psum_def_1
            v: h0 == psum(p, 0) = linarith(h00, p0)
            r: has_lebesgue_integral(D, m, lambda w: psum(lambda i: X(i, w), 0), psum(p, 0)) = L.lint_same(zi, e, v)
            return r
        case Suc(k):
            ih = product_integral_psum(D, m, X, p, h0, k)
            hk: has_lebesgue_integral(D, m, X(k), p(k)) = hp
            sm: has_lebesgue_integral(D, m, lambda w: psum(lambda i: X(i, w), k) + X(k, w), psum(p, k) + p(k)) = L.lebesgue_integral_add(ih, hk)
            for w in a:
                s1: psum(lambda i: X(i, w), Suc(k)) == psum(lambda i: X(i, w), k) + X(k, w) = L.psum_def_2
                q: psum(lambda i: X(i, w), k) + X(k, w) == psum(lambda i: X(i, w), Suc(k)) = linarith(s1)
            ps: psum(p, Suc(k)) == psum(p, k) + p(k) = L.psum_def_2
            ps2: psum(p, k) + p(k) == psum(p, Suc(k)) = linarith(ps)
            r: has_lebesgue_integral(D, m, lambda w: psum(lambda i: X(i, w), Suc(k)), psum(p, Suc(k))) = L.lint_same(sm, q, ps2)
            se: Suc(k) == k + 1 = arith
            z: has_lebesgue_integral(D, m, lambda w: psum(lambda i: X(i, w), k + 1), psum(p, k + 1)) = by(se, r)
            return z


@theorem(theory="product_measures")
def product_slice_facts(D: Set[Set[a]], E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], B: Set[b], x: a):
    "A slice inside a set of finite measure has finite measure."
    g, j, hB = given(is_measure(E, k), joint_event(measurable_sets(D), measurable_sets(E), R), B in E)
    show(({y for y in b if R(x, y)} & B in E) and (0 <= k({y for y in b if R(x, y)} & B)) and (k({y for y in b if R(x, y)} & B) <= k(B)))
    sl: {y for y in b if R(x, y)} in measurable_sets(E) = L.product_slice_in(j)
    al: all(implies(G in E, {y for y in b if R(x, y)} & G in E) for G in psetsb) = L.measure_measurable_in(sl)
    m1: {y for y in b if R(x, y)} & B in E = by(al, hB)
    for y in b:
        i1: (y in {y for y in b if R(x, y)} & B) == ((y in {y for y in b if R(x, y)}) & (y in B)) = L.member_inter_iff
        i2: implies(y in {y for y in b if R(x, y)} & B, y in B) = by(auto, i1)
    l1: k({y for y in b if R(x, y)} & B) <= k(B) = L.measure_mono(g, m1, hB, i2)
    l2: 0 <= k({y for y in b if R(x, y)} & B) = L.measure_nonneg(g, m1)
    return L.conjI(m1, L.conjI(l2, l1))


@theorem(theory="product_measures")
def product_inner_le(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], T: Fn[a, b, bool], A: Set[a], B: Set[b], C: Set[a], F: Set[b], s: real, t: real):
    "The rectangle integrals grow with the relation and with the sides."
    g, j, jt, hB, hF, sub, sa, sb, hs, ht = given(is_measure(E, k), joint_event(measurable_sets(D), measurable_sets(E), R), joint_event(measurable_sets(D), measurable_sets(E), T), B in E, F in E,
                                                  all(all(implies(R(x, y), T(x, y)) for y in b) for x in a),
                                                  all(implies(x in A, x in C) for x in a), all(implies(y in B, y in F) for y in b),
                                                  has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, s),
                                                  has_lebesgue_integral(D, m, lambda x: k({y for y in b if T(x, y)} & F) if x in C else 0, t))
    show(s <= t)
    for x in a:
        f1 = L.product_slice_facts(g, j, hB, x=x)
        f2 = L.product_slice_facts(g, jt, hF, x=x)
        m1 = L.conjD1(f1)
        m2 = L.conjD1(f2)
        n2: 0 <= k({y for y in b if T(x, y)} & F) = L.conjD1(L.conjD2(f2))
        sx = sub(x)
        for y in b:
            i1: (y in {y for y in b if R(x, y)} & B) == ((y in {y for y in b if R(x, y)}) & (y in B)) = L.member_inter_iff
            i2: (y in {y for y in b if T(x, y)} & F) == ((y in {y for y in b if T(x, y)}) & (y in F)) = L.member_inter_iff
            i3: (y in {y for y in b if R(x, y)}) == R(x, y) = L.member_collect
            i4: (y in {y for y in b if T(x, y)}) == T(x, y) = L.member_collect
            i5: implies(R(x, y), T(x, y)) = sx(y)
            i7: implies(y in B, y in F) = sb(y)
            i6: implies(y in {y for y in b if R(x, y)} & B, y in {y for y in b if T(x, y)} & F) = by(auto, i1, i2, i3, i4, i5, i7)
        l1: k({y for y in b if R(x, y)} & B) <= k({y for y in b if T(x, y)} & F) = L.measure_mono(g, m1, m2, i6)
        if x in A:
            u: x in A
            v: x in C = by(sa, u)
            e1: (k({y for y in b if R(x, y)} & B) if x in A else 0) == k({y for y in b if R(x, y)} & B) = L.if_P1(u)
            e2: (k({y for y in b if T(x, y)} & F) if x in C else 0) == k({y for y in b if T(x, y)} & F) = L.if_P1(v)
            le: (k({y for y in b if R(x, y)} & B) if x in A else 0) <= (k({y for y in b if T(x, y)} & F) if x in C else 0) = linarith(e1, e2, l1)
        else:
            u: ~(x in A)
            e1: (k({y for y in b if R(x, y)} & B) if x in A else 0) == 0 = L.if_not_P1(u)
            if x in C:
                v: x in C
                e2: (k({y for y in b if T(x, y)} & F) if x in C else 0) == k({y for y in b if T(x, y)} & F) = L.if_P1(v)
                le: (k({y for y in b if R(x, y)} & B) if x in A else 0) <= (k({y for y in b if T(x, y)} & F) if x in C else 0) = linarith(e1, e2, n2)
            else:
                v: ~(x in C)
                e2: (k({y for y in b if T(x, y)} & F) if x in C else 0) == 0 = L.if_not_P1(v)
                le: (k({y for y in b if R(x, y)} & B) if x in A else 0) <= (k({y for y in b if T(x, y)} & F) if x in C else 0) = linarith(e1, e2)
    return L.lebesgue_integral_mono(hs, ht, le)


@theorem(theory="product_measures")
def product_inner_two(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], T: Fn[a, b, bool], V: Fn[a, b, bool], A: Set[a], B: Set[b], C: Set[a], F: Set[b], r: real, s: real):
    "The rectangle integrals of two disjoint parts of a relation add up to at most its product measure."
    h, g, j, jt, hA, hB, hC, hF, sr, st, dj, hr, hs = given(is_measure(D, m), is_measure(E, k), joint_event(measurable_sets(D), measurable_sets(E), R), joint_event(measurable_sets(D), measurable_sets(E), T),
                                                            A in D, B in E, C in D, F in E,
                                                            all(all(implies(R(x, y), V(x, y)) for y in b) for x in a), all(all(implies(T(x, y), V(x, y)) for y in b) for x in a),
                                                            all(all(~(R(x, y) and T(x, y)) for y in b) for x in a),
                                                            has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, r),
                                                            has_lebesgue_integral(D, m, lambda x: k({y for y in b if T(x, y)} & F) if x in C else 0, s))
    show(all(implies(has_product(D, m, E, k, V, t), r + s <= t) for t in real))
    for t in real:
        if has_product(D, m, E, k, V, t):
            hv: has_product(D, m, E, k, V, t)
            jv: joint_event(measurable_sets(D), measurable_sets(E), V) = L.conjD1(L.has_product_def(hv))
            G = A | C
            H = B | F
            for w in a:
                ug: (w in A | C) == ((w in A) | (w in C)) = L.member_union_iff
                ac: implies(w in A, w in A | C) = by(auto, ug)
                cc: implies(w in C, w in A | C) = by(auto, ug)
            for y in b:
                uh: (y in B | F) == ((y in B) | (y in F)) = L.member_union_iff
                bh: implies(y in B, y in B | F) = by(auto, uh)
                fh: implies(y in F, y in B | F) = by(auto, uh)
            gd: A | C in D = L.conjD1(L.measure_union(h, hA, hC, ug))
            he: B | F in E = L.conjD1(L.measure_union(g, hB, hF, uh))
            ex1 = L.product_inner(h, g, j, gd, he)
            r1, p1 = choose(ex1)
            ex2 = L.product_inner(h, g, jt, gd, he)
            s1, p2 = choose(ex2)
            ex3 = L.product_inner(h, g, jv, gd, he)
            t1, p3 = choose(ex3)
            i1 = L.conjD1(p1)
            i2 = L.conjD1(p2)
            i3 = L.conjD1(p3)
            for x in a:
                for y in b:
                    rr: implies(R(x, y), R(x, y)) = auto
                    tt: implies(T(x, y), T(x, y)) = auto
            a1: r <= r1 = L.product_inner_le(g, j, j, hB, he, rr, ac, bh, hr, i1)
            a2: s <= s1 = L.product_inner_le(g, jt, jt, hF, he, tt, cc, fh, hs, i2)
            sm = L.lebesgue_integral_add(i1, i2)
            for x in a:
                q1 = L.product_slice_facts(g, j, he, x=x)
                q2 = L.product_slice_facts(g, jt, he, x=x)
                q3 = L.product_slice_facts(g, jv, he, x=x)
                m1 = L.conjD1(q1)
                m2 = L.conjD1(q2)
                m3 = L.conjD1(q3)
                srx = sr(x)
                stx = st(x)
                djx = dj(x)
                for y in b:
                    z1: (y in {y for y in b if R(x, y)} & (B | F)) == ((y in {y for y in b if R(x, y)}) & (y in B | F)) = L.member_inter_iff
                    z2: (y in {y for y in b if T(x, y)} & (B | F)) == ((y in {y for y in b if T(x, y)}) & (y in B | F)) = L.member_inter_iff
                    z3: (y in {y for y in b if V(x, y)} & (B | F)) == ((y in {y for y in b if V(x, y)}) & (y in B | F)) = L.member_inter_iff
                    c1: (y in {y for y in b if R(x, y)}) == R(x, y) = L.member_collect
                    c2: (y in {y for y in b if T(x, y)}) == T(x, y) = L.member_collect
                    c3: (y in {y for y in b if V(x, y)}) == V(x, y) = L.member_collect
                    x1: implies(R(x, y), V(x, y)) = srx(y)
                    x2: implies(T(x, y), V(x, y)) = stx(y)
                    x3: ~(R(x, y) and T(x, y)) = djx(y)
                    ap: ~((y in {y for y in b if R(x, y)} & (B | F)) and (y in {y for y in b if T(x, y)} & (B | F))) = by(auto, z1, z2, c1, c2, x3)
                    sub: implies((y in {y for y in b if R(x, y)} & (B | F)) or (y in {y for y in b if T(x, y)} & (B | F)), y in {y for y in b if V(x, y)} & (B | F)) = by(auto, z1, z2, z3, c1, c2, c3, x1, x2)
                    un: (y in ({y for y in b if R(x, y)} & (B | F)) | ({y for y in b if T(x, y)} & (B | F))) == ((y in {y for y in b if R(x, y)} & (B | F)) | (y in {y for y in b if T(x, y)} & (B | F))) = L.member_union_iff
                    us: implies(y in ({y for y in b if R(x, y)} & (B | F)) | ({y for y in b if T(x, y)} & (B | F)), y in {y for y in b if V(x, y)} & (B | F)) = by(auto, un, sub)
                two = L.measure_two(g, m1, m2, ap, un)
                ud: ({y for y in b if R(x, y)} & (B | F)) | ({y for y in b if T(x, y)} & (B | F)) in E = L.conjD1(two)
                uv: k(({y for y in b if R(x, y)} & (B | F)) | ({y for y in b if T(x, y)} & (B | F))) == k({y for y in b if R(x, y)} & (B | F)) + k({y for y in b if T(x, y)} & (B | F)) = L.conjD2(two)
                le0: k(({y for y in b if R(x, y)} & (B | F)) | ({y for y in b if T(x, y)} & (B | F))) <= k({y for y in b if V(x, y)} & (B | F)) = L.measure_mono(g, ud, m3, us)
                if x in A | C:
                    u: x in A | C
                    e1: (k({y for y in b if R(x, y)} & (B | F)) if x in A | C else 0) == k({y for y in b if R(x, y)} & (B | F)) = L.if_P1(u)
                    e2: (k({y for y in b if T(x, y)} & (B | F)) if x in A | C else 0) == k({y for y in b if T(x, y)} & (B | F)) = L.if_P1(u)
                    e3: (k({y for y in b if V(x, y)} & (B | F)) if x in A | C else 0) == k({y for y in b if V(x, y)} & (B | F)) = L.if_P1(u)
                    le: (k({y for y in b if R(x, y)} & (B | F)) if x in A | C else 0) + (k({y for y in b if T(x, y)} & (B | F)) if x in A | C else 0) <= (k({y for y in b if V(x, y)} & (B | F)) if x in A | C else 0) = linarith(e1, e2, e3, uv, le0)
                else:
                    u: ~(x in A | C)
                    e1: (k({y for y in b if R(x, y)} & (B | F)) if x in A | C else 0) == 0 = L.if_not_P1(u)
                    e2: (k({y for y in b if T(x, y)} & (B | F)) if x in A | C else 0) == 0 = L.if_not_P1(u)
                    e3: (k({y for y in b if V(x, y)} & (B | F)) if x in A | C else 0) == 0 = L.if_not_P1(u)
                    le: (k({y for y in b if R(x, y)} & (B | F)) if x in A | C else 0) + (k({y for y in b if T(x, y)} & (B | F)) if x in A | C else 0) <= (k({y for y in b if V(x, y)} & (B | F)) if x in A | C else 0) = linarith(e1, e2, e3)
            a3: r1 + s1 <= t1 = L.lebesgue_integral_mono(sm, i3, le)
            a4: t1 <= t = L.product_le(hv, gd, he, i3)
            res: r + s <= t = linarith(a1, a2, a3, a4)
    return auto


@theorem(theory="product_measures")
def product_super(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], T: Fn[a, b, bool], V: Fn[a, b, bool], r: real, s: real, t: real):
    "The product measures of two disjoint parts add up to at most that of the whole."
    h, g, hr, hs, ht, sr, st, dj = given(is_measure(D, m), is_measure(E, k), has_product(D, m, E, k, R, r), has_product(D, m, E, k, T, s), has_product(D, m, E, k, V, t),
                                         all(all(implies(R(x, y), V(x, y)) for y in b) for x in a), all(all(implies(T(x, y), V(x, y)) for y in b) for x in a),
                                         all(all(~(R(x, y) and T(x, y)) for y in b) for x in a))
    show(r + s <= t)
    jr: joint_event(measurable_sets(D), measurable_sets(E), R) = L.conjD1(L.has_product_def(hr))
    js: joint_event(measurable_sets(D), measurable_sets(E), T) = L.conjD1(L.has_product_def(hs))
    ur = L.conjD2(L.conjD2(L.has_product_def(hr)))
    us = L.conjD2(L.conjD2(L.has_product_def(hs)))
    for C in psetsa:
        for F in psetsb:
            for v in real:
                if C in D:
                    cc: C in D
                    if F in E:
                        ff: F in E
                        if has_lebesgue_integral(D, m, lambda x: k({y for y in b if T(x, y)} & F) if x in C else 0, v):
                            vv: has_lebesgue_integral(D, m, lambda x: k({y for y in b if T(x, y)} & F) if x in C else 0, v)
                            for A in psetsa:
                                for B in psetsb:
                                    for u in real:
                                        if A in D:
                                            aa: A in D
                                            if B in E:
                                                bb: B in E
                                                if has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, u):
                                                    uu: has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, u)
                                                    two = L.product_inner_two(h, g, jr, js, aa, bb, cc, ff, sr, st, dj, uu, vv)
                                                    w: u + v <= t = by(two, ht)
                                                    q: u <= t - v = linarith(w)
                            c1: all(implies(A in D, implies(B in E, implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, u), u <= t - v))) for A in psetsa for B in psetsb for u in real) = auto
                            x1: r <= t - v = by(ur, c1)
                            x2: v <= t - r = linarith(x1)
    c2: all(implies(C in D, implies(F in E, implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if T(x, y)} & F) if x in C else 0, v), v <= t - r))) for C in psetsa for F in psetsb for v in real) = auto
    y1: s <= t - r = by(us, c2)
    return linarith(y1)


@theorem(theory="product_measures")
def product_inner_union(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", S: Fn[nat, a, b, bool], A: Set[a], B: Set[b], p: Fn[nat, real]):
    "The rectangle integral of a disjoint union is the sum of the rectangle integrals."
    h, g, js, hA, hB, dj, hp = given(is_measure(D, m), is_measure(E, k), all(joint_event(measurable_sets(D), measurable_sets(E), S(n)) for n in nat), A in D, B in E,
                                     all(all(all(all(implies(S(i, x, y) and S(j, x, y), i == j) for y in b) for x in a) for j in nat) for i in nat),
                                     all(has_lebesgue_integral(D, m, lambda x: k({y for y in b if S(n, x, y)} & B) if x in A else 0, p(n)) for n in nat))
    show(any(has_lebesgue_integral(D, m, lambda x: k({y for y in b if any(S(n, x, y) for n in nat)} & B) if x in A else 0, z) and seq_lim(psum(p), z) for z in real))
    ju: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: any(S(n, x, y) for n in nat)) = L.joint_event_union(js)

    def F(n: nat, x: a):
        return k({y for y in b if S(n, x, y)} & B) if x in A else 0

    for n in nat:
        hn: has_lebesgue_integral(D, m, F(n), p(n)) = hp
    k0: 0 <= k(B) = L.measure_nonneg(g, hB)
    z0: real(0) <= real(0) = auto
    zi0 = L.lebesgue_integral_indicator(h, hA, z0)
    for x in a:
        if x in A:
            y9: x in A
            e1: (real(0) if x in A else 0) == real(0) = L.if_P1(y9)
        else:
            y9: ~(x in A)
            e1: (real(0) if x in A else 0) == real(0) = L.if_not_P1(y9)
    h0: real(0) * m(A) == 0 = arith
    zi: has_lebesgue_integral(D, m, lambda x: real(0), 0) = L.lint_same(zi0, e1, h0)
    for N in nat:
        zs1: has_lebesgue_integral(D, m, lambda x: psum(lambda i: F(i, x), N), psum(p, N)) = L.product_integral_psum(zi, hn, N=N)
    zs: all(has_lebesgue_integral(D, m, lambda x: psum(lambda i: F(i, x), N), psum(p, N)) for N in nat) = auto
    top = L.lebesgue_integral_indicator(h, hA, k0)
    for x in a:
        for n in nat:
            jn: joint_event(measurable_sets(D), measurable_sets(E), S(n)) = js
            ft = L.product_slice_facts(g, jn, hB, x=x)
            tn: ({y for y in b if S(n, x, y)} & B) in E = L.conjD1(ft)
            pos: 0 <= k(({y for y in b if S(n, x, y)} & B)) = L.conjD1(L.conjD2(ft))
            for y in b:
                t1: (y in ({y for y in b if S(n, x, y)} & B)) == ((y in {y for y in b if S(n, x, y)}) & (y in B)) = L.member_inter_iff
                t2: (y in {y for y in b if S(n, x, y)}) == S(n, x, y) = L.member_collect
                t3: implies(y in ({y for y in b if S(n, x, y)} & B), y in B) = by(auto, t1)
        for n in nat:
            for i in nat:
                for y in b:
                    u1: (y in ({y for y in b if S(n, x, y)} & B)) == ((y in {y for y in b if S(n, x, y)}) & (y in B)) = L.member_inter_iff
                    u2: (y in {y for y in b if S(n, x, y)}) == S(n, x, y) = L.member_collect
                    v1: (y in ({y for y in b if S(i, x, y)} & B)) == ((y in {y for y in b if S(i, x, y)}) & (y in B)) = L.member_inter_iff
                    v2: (y in {y for y in b if S(i, x, y)}) == S(i, x, y) = L.member_collect
                    if (y in ({y for y in b if S(n, x, y)} & B)) and (y in ({y for y in b if S(i, x, y)} & B)):
                        both: (y in ({y for y in b if S(n, x, y)} & B)) and (y in ({y for y in b if S(i, x, y)} & B))
                        s1: S(n, x, y) = by(auto, u1, u2, both)
                        s2: S(i, x, y) = by(auto, v1, v2, both)
                        dd = dj(n, i, x, y)
                        cj: S(n, x, y) and S(i, x, y) = L.conjI(s1, s2)
                        ni: n == i = by(dd, cj)
                    ap: implies((y in ({y for y in b if S(n, x, y)} & B)) and (y in ({y for y in b if S(i, x, y)} & B)), n == i) = auto
        sl = L.measure_count_in(g, tn, ap, hB, t3)
        for y in b:
            w1: (y in {w for w in b if any(w in ({y for y in b if S(n, x, y)} & B) for n in nat)}) == any(y in ({y for y in b if S(n, x, y)} & B) for n in nat) = L.member_collect
            w2: (y in ({y for y in b if any(S(n, x, y) for n in nat)} & B)) == ((y in {y for y in b if any(S(n, x, y) for n in nat)}) & (y in B)) = L.member_inter_iff
            w3: (y in {y for y in b if any(S(n, x, y) for n in nat)}) == any(S(n, x, y) for n in nat) = L.member_collect
            for n in nat:
                t1: (y in ({y for y in b if S(n, x, y)} & B)) == ((y in {y for y in b if S(n, x, y)}) & (y in B)) = L.member_inter_iff
                t2: (y in {y for y in b if S(n, x, y)}) == S(n, x, y) = L.member_collect
                t4: (y in ({y for y in b if S(n, x, y)} & B)) == (S(n, x, y) & (y in B)) = by(auto, t1, t2)
            if any(y in ({y for y in b if S(n, x, y)} & B) for n in nat):
                n, hn2 = choose(any(y in ({y for y in b if S(n, x, y)} & B) for n in nat))
                t5 = t4(n)
                sb: S(n, x, y) & (y in B) = by(t5, hn2)
                ex: any(S(n, x, y) for n in nat) = by(L.conjD1(sb), witness=n)
                yu: y in ({y for y in b if any(S(n, x, y) for n in nat)} & B) = by(auto, w2, w3, ex, L.conjD2(sb))
            if y in ({y for y in b if any(S(n, x, y) for n in nat)} & B):
                yu2: y in ({y for y in b if any(S(n, x, y) for n in nat)} & B)
                pr: any(S(n, x, y) for n in nat) & (y in B) = by(auto, w2, w3, yu2)
                n, hn3 = choose(L.conjD1(pr))
                t5 = t4(n)
                yt: y in ({y for y in b if S(n, x, y)} & B) = by(t5, L.conjI(hn3, L.conjD2(pr)))
                ex2: any(y in ({y for y in b if S(n, x, y)} & B) for n in nat) = by(yt, witness=n)
            f1: implies(any(y in ({y for y in b if S(n, x, y)} & B) for n in nat), y in ({y for y in b if any(S(n, x, y) for n in nat)} & B)) = auto
            f2: implies(y in ({y for y in b if any(S(n, x, y) for n in nat)} & B), any(y in ({y for y in b if S(n, x, y)} & B) for n in nat)) = auto
            me: (y in {w for w in b if any(w in ({y for y in b if S(n, x, y)} & B) for n in nat)}) == (y in ({y for y in b if any(S(n, x, y) for n in nat)} & B)) = by(auto, w1, f1, f2)
        ue: {w for w in b if any(w in ({y for y in b if S(n, x, y)} & B) for n in nat)} == ({y for y in b if any(S(n, x, y) for n in nat)} & B) = L.member_ext(me)
        sl2: seq_lim(psum(lambda n: k(({y for y in b if S(n, x, y)} & B))), k(({y for y in b if any(S(n, x, y) for n in nat)} & B))) = by(ue, sl)
        fu = L.product_slice_facts(g, ju, hB, x=x)
        um2: ({y for y in b if any(S(n, x, y) for n in nat)} & B) in E = L.conjD1(fu)
        ub0: 0 <= k(({y for y in b if any(S(n, x, y) for n in nat)} & B)) = L.conjD1(L.conjD2(fu))
        ub: k(({y for y in b if any(S(n, x, y) for n in nat)} & B)) <= k(B) = L.conjD2(L.conjD2(fu))
        for n in nat:
            st: psum(lambda i: k(({y for y in b if S(i, x, y)} & B)), Suc(n)) == psum(lambda i: k(({y for y in b if S(i, x, y)} & B)), n) + k(({y for y in b if S(n, x, y)} & B)) = L.psum_def_2
            pos1: 0 <= k(({y for y in b if S(n, x, y)} & B)) = by(pos)
            inc: psum(lambda i: k(({y for y in b if S(i, x, y)} & B)), n) <= psum(lambda i: k(({y for y in b if S(i, x, y)} & B)), Suc(n)) = linarith(st, pos1)
        for N in nat:
            le1: psum(lambda i: k(({y for y in b if S(i, x, y)} & B)), N) <= k(({y for y in b if any(S(n, x, y) for n in nat)} & B)) = L.increasing_le_limit(sl2, inc)
        if x in A:
            y1: x in A
            for i in nat:
                e: F(i, x) == k(({y for y in b if S(i, x, y)} & B)) = L.if_P1(y1)
            fe: (lambda i: F(i, x)) == (lambda i: k(({y for y in b if S(i, x, y)} & B))) = L.extension(e)
            lim0: seq_lim(psum(lambda i: F(i, x)), k(({y for y in b if any(S(n, x, y) for n in nat)} & B))) = by(fe, sl2)
            v: (k(({y for y in b if any(S(n, x, y) for n in nat)} & B)) if x in A else 0) == k(({y for y in b if any(S(n, x, y) for n in nat)} & B)) = L.if_P1(y1)
            v1: k(({y for y in b if any(S(n, x, y) for n in nat)} & B)) == (k(({y for y in b if any(S(n, x, y) for n in nat)} & B)) if x in A else 0) = linarith(v)
            ev1: seq_lim(psum(lambda i: F(i, x)), k(({y for y in b if any(S(n, x, y) for n in nat)} & B)) if x in A else 0) = L.seq_lim_value(lim0, v1)
            for N in nat:
                same: psum(lambda i: F(i, x), N) == psum(lambda i: F(i, x), N) = L.eq_refl
            ev: seq_lim(lambda N: psum(lambda i: F(i, x), N), k(({y for y in b if any(S(n, x, y) for n in nat)} & B)) if x in A else 0) = L.seq_lim_same(ev1, same)
            v2: (k(B) if x in A else 0) == k(B) = L.if_P1(y1)
            for N in nat:
                q1: psum(lambda i: F(i, x), N) == psum(lambda i: k(({y for y in b if S(i, x, y)} & B)), N) = by(fe)
                pn: 0 <= psum(lambda i: k(({y for y in b if S(i, x, y)} & B)), N) = L.psum_nonneg(pos1)
                le3: psum(lambda i: k(({y for y in b if S(i, x, y)} & B)), N) <= k(({y for y in b if any(S(n, x, y) for n in nat)} & B)) = by(le1)
                lo: -(k(B) if x in A else 0) <= psum(lambda i: F(i, x), N) = linarith(q1, v2, pn, k0)
                hi: psum(lambda i: F(i, x), N) <= (k(B) if x in A else 0) = linarith(q1, v2, le3, ub)
                ab: abs(psum(lambda i: F(i, x), N)) <= (k(B) if x in A else 0) = by(L.real_abs_bounds, L.conjI(lo, hi))
        else:
            y1: ~(x in A)
            for i in nat:
                e: F(i, x) == 0 = L.if_not_P1(y1)
            v: (k(({y for y in b if any(S(n, x, y) for n in nat)} & B)) if x in A else 0) == 0 = L.if_not_P1(y1)
            for N in nat:
                z: psum(lambda i: F(i, x), N) == 0 = L.psum_zero(e)
                if 0 <= N:
                    zz: psum(lambda i: F(i, x), N) == (k(({y for y in b if any(S(n, x, y) for n in nat)} & B)) if x in A else 0) = by(z, v)
            ev: seq_lim(lambda N: psum(lambda i: F(i, x), N), k(({y for y in b if any(S(n, x, y) for n in nat)} & B)) if x in A else 0) = L.seq_lim_eventually(zz)
            v2: (k(B) if x in A else 0) == 0 = L.if_not_P1(y1)
            for N in nat:
                z2: psum(lambda i: F(i, x), N) == 0 = L.psum_zero(e)
                lo: -(k(B) if x in A else 0) <= psum(lambda i: F(i, x), N) = linarith(z2, v2)
                hi: psum(lambda i: F(i, x), N) <= (k(B) if x in A else 0) = linarith(z2, v2)
                ab: abs(psum(lambda i: F(i, x), N)) <= (k(B) if x in A else 0) = by(L.real_abs_bounds, L.conjI(lo, hi))
    return L.lebesgue_integral_dominated_convergence(zs, top, ab, ev)


@theorem(theory="product_measures")
def product_nonneg(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], r: real):
    "A product measure is not negative."
    h, g, hr = given(is_measure(D, m), is_measure(E, k), has_product(D, m, E, k, R, r))
    show(0 <= r)
    j: joint_event(measurable_sets(D), measurable_sets(E), R) = L.conjD1(L.has_product_def(hr))
    e0: Set[a]() in D = L.conjD1(L.measure_empty(h))
    f0: Set[b]() in E = L.conjD1(L.measure_empty(g))
    ex = L.product_inner(h, g, j, e0, f0)
    s, hs = choose(ex)
    lw = L.conjD1(L.conjD2(hs))
    up = L.product_le(hr, e0, f0, L.conjD1(hs))
    return linarith(lw, up)


@theorem(theory="product_measures")
def product_finite_parts(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", S: Fn[nat, a, b, bool], r: Fn[nat, real], V: Fn[a, b, bool], t: real, N: nat):
    "Finitely many disjoint parts of a relation: their product measures add up to at most that of the whole."
    h, g, hp, hv, sub, dj = given(is_measure(D, m), is_measure(E, k), all(has_product(D, m, E, k, S(n), r(n)) for n in nat), has_product(D, m, E, k, V, t),
                                  all(all(all(implies(S(n, x, y), V(x, y)) for y in b) for x in a) for n in nat),
                                  all(all(all(all(implies(S(i, x, y) and S(j, x, y), i == j) for y in b) for x in a) for j in nat) for i in nat))
    show(any(has_product(D, m, E, k, lambda x, y: any((i < N) and S(i, x, y) for i in nat), u) and psum(r, N) <= u for u in real))
    match N:
        case 0:
            for x in a:
                for y in b:
                    if any((i < 0) and S(i, x, y) for i in nat):
                        i, hi = choose(any((i < 0) and S(i, x, y) for i in nat))
                        l0 = L.conjD1(hi)
                        bad: False = linarith(l0)
                        no: ~any((i < 0) and S(i, x, y) for i in nat) = auto
                    else:
                        no: ~any((i < 0) and S(i, x, y) for i in nat)
                    im: implies(any((i < 0) and S(i, x, y) for i in nat), V(x, y)) = by(auto, no)
            sm: sigma_algebra(measurable_sets(D)) = L.sigma_algebra_measurable_sets(h)
            sn: sigma_algebra(measurable_sets(E)) = L.sigma_algebra_measurable_sets(g)
            jr = L.joint_event_rectangle(sm, sn, L.cond_empty_in(sm), L.cond_empty_in(sn))
            for x in a:
                for y in b:
                    n1: ~(x in Set[a]()) = L.member_empty
                    n2: ~any((i < 0) and S(i, x, y) for i in nat) = by(no)
                    e9: ((x in Set[a]()) and (y in Set[b]())) == any((i < 0) and S(i, x, y) for i in nat) = by(auto, n1, n2)
            jf2: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: any((i < 0) and S(i, x, y) for i in nat)) = L.product_joint_same(jr, e9)
            ex = L.product_below(h, g, jf2, hv, im)
            v, hv0 = choose(ex)
            hp0 = L.conjD1(hv0)
            p0: psum(r, 0) == 0 = L.psum_def_1
            pos = L.product_nonneg(h, g, hp0)
            le: psum(r, 0) <= v = linarith(p0, pos)
            res: any(has_product(D, m, E, k, lambda x, y: any((i < 0) and S(i, x, y) for i in nat), u2) and psum(r, 0) <= u2 for u2 in real) = by(L.conjI(hp0, le), witness=v)
            return res
        case Suc(j):
            ih = product_finite_parts(D, m, E, k, S, r, V, t, j)
            u, hu = choose(ih)
            hw = L.conjD1(hu)
            le = L.conjD2(hu)
            jw: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: any((i < j) and S(i, x, y) for i in nat)) = L.conjD1(L.has_product_def(hw))
            hsj: has_product(D, m, E, k, S(j), r(j)) = hp
            js: joint_event(measurable_sets(D), measurable_sets(E), S(j)) = L.conjD1(L.has_product_def(hsj))
            for x in a:
                for y in b:
                    if S(j, x, y):
                        yj: S(j, x, y)
                        lt: j < Suc(j) = arith
                        w: any((i < Suc(j)) and S(i, x, y) for i in nat) = by(L.conjI(lt, yj), witness=j)
                        up: implies(S(j, x, y), any((i < Suc(j)) and S(i, x, y) for i in nat)) = auto
                    else:
                        nj: ~S(j, x, y)
                        up: implies(S(j, x, y), any((i < Suc(j)) and S(i, x, y) for i in nat)) = auto
                    if any((i < j) and S(i, x, y) for i in nat):
                        i, hi = choose(any((i < j) and S(i, x, y) for i in nat))
                        l1 = L.conjD1(hi)
                        l2 = L.conjD2(hi)
                        lt: i < Suc(j) = linarith(l1)
                        w: any((i < Suc(j)) and S(i, x, y) for i in nat) = by(L.conjI(lt, l2), witness=i)
                        up2: implies(any((i < j) and S(i, x, y) for i in nat), any((i < Suc(j)) and S(i, x, y) for i in nat)) = auto
                        if S(j, x, y):
                            yj2: S(j, x, y)
                            dd = dj(i, j, x, y)
                            cj: S(i, x, y) and S(j, x, y) = L.conjI(l2, yj2)
                            eq: i == j = by(dd, cj)
                            bad: False = linarith(eq, l1)
                        ap: ~(any((i < j) and S(i, x, y) for i in nat) and S(j, x, y)) = auto
                    else:
                        nn: ~any((i < j) and S(i, x, y) for i in nat)
                        up2: implies(any((i < j) and S(i, x, y) for i in nat), any((i < Suc(j)) and S(i, x, y) for i in nat)) = auto
                        ap: ~(any((i < j) and S(i, x, y) for i in nat) and S(j, x, y)) = auto
                    if any((i < Suc(j)) and S(i, x, y) for i in nat):
                        i, hi = choose(any((i < Suc(j)) and S(i, x, y) for i in nat))
                        l1 = L.conjD1(hi)
                        l2 = L.conjD2(hi)
                        if i == j:
                            ie: i == j
                            yj3: S(j, x, y) = by(ie, l2)
                            d1: any((i < j) and S(i, x, y) for i in nat) or S(j, x, y) = auto
                        else:
                            ne: ~(i == j)
                            lt: i < j = linarith(l1, ne)
                            d2: any((i < j) and S(i, x, y) for i in nat) = by(L.conjI(lt, l2), witness=i)
                            d1: any((i < j) and S(i, x, y) for i in nat) or S(j, x, y) = auto
                        vv: V(x, y) = by(sub, l2)
                        both: V(x, y) and (any((i < j) and S(i, x, y) for i in nat) or S(j, x, y)) = L.conjI(vv, d1)
                    dn: implies(any((i < Suc(j)) and S(i, x, y) for i in nat), V(x, y)) = auto
                    dn2: implies(any((i < Suc(j)) and S(i, x, y) for i in nat), any((i < j) and S(i, x, y) for i in nat) or S(j, x, y)) = auto
                    eqv: (any((i < j) and S(i, x, y) for i in nat) or S(j, x, y)) == any((i < Suc(j)) and S(i, x, y) for i in nat) = by(auto, up, up2, dn2)
            jo: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: any((i < j) and S(i, x, y) for i in nat) or S(j, x, y)) = L.product_joint_or(jw, js)
            jn: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: any((i < Suc(j)) and S(i, x, y) for i in nat)) = L.product_joint_same(jo, eqv)
            ex = L.product_below(h, g, jn, hv, dn)
            v, hv1 = choose(ex)
            hn = L.conjD1(hv1)
            su = L.product_super(h, g, hw, hsj, hn, up2, up, ap)
            ps: psum(r, Suc(j)) == psum(r, j) + r(j) = L.psum_def_2
            le2: psum(r, Suc(j)) <= v = linarith(ps, le, su)
            res: any(has_product(D, m, E, k, lambda x, y: any((i < Suc(j)) and S(i, x, y) for i in nat), u2) and psum(r, Suc(j)) <= u2 for u2 in real) = by(L.conjI(hn, le2), witness=v)
            se: Suc(j) == j + 1 = arith
            z: any(has_product(D, m, E, k, lambda x, y: any((i < j + 1) and S(i, x, y) for i in nat), u2) and psum(r, j + 1) <= u2 for u2 in real) = by(se, res)
            return z




@theorem(theory="product_measures")
def product_count(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", S: Fn[nat, a, b, bool], r: Fn[nat, real], c: real):
    "A disjoint union of relations with bounded product measures has the sum as product measure."
    h, g, hp, dj, bd = given(is_measure(D, m), is_measure(E, k), all(has_product(D, m, E, k, S(n), r(n)) for n in nat),
                             all(all(all(all(implies(S(i, x, y) and S(j, x, y), i == j) for y in b) for x in a) for j in nat) for i in nat),
                             all(psum(r, n) <= c for n in nat))
    show(any(has_product(D, m, E, k, lambda x, y: any(S(n, x, y) for n in nat), t) and seq_lim(psum(r), t) for t in real))
    for n in nat:
        hn: has_product(D, m, E, k, S(n), r(n)) = hp
        jn: joint_event(measurable_sets(D), measurable_sets(E), S(n)) = L.conjD1(L.has_product_def(hn))
        rp: 0 <= r(n) = L.product_nonneg(h, g, hn)
    ju: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: any(S(n, x, y) for n in nat)) = L.joint_event_union(jn)
    for n in nat:
        st: psum(r, Suc(n)) == psum(r, n) + r(n) = L.psum_def_2
        rn: 0 <= r(n) = by(rp)
        inc: psum(r, n) <= psum(r, Suc(n)) = linarith(st, rn)
    lex = L.seq_lim_increasing(inc, bd)
    Lm, hL = choose(lex)
    lim = L.conjD1(hL)
    lc = L.conjD2(hL)

    for A in psetsa:
        for B in psetsb:
            for s in real:
                if A in D:
                    aa: A in D
                    if B in E:
                        bb: B in E
                        if has_lebesgue_integral(D, m, lambda x: k({y for y in b if any(S(n, x, y) for n in nat)} & B) if x in A else 0, s):
                            ss: has_lebesgue_integral(D, m, lambda x: k({y for y in b if any(S(n, x, y) for n in nat)} & B) if x in A else 0, s)

                            def p(n: nat):
                                return lebesgue_integral(D, m, lambda x: k({y for y in b if S(n, x, y)} & B) if x in A else 0)

                            for n in nat:
                                jj: joint_event(measurable_sets(D), measurable_sets(E), S(n)) = by(jn)
                                ex1 = L.product_inner(h, g, jj, aa, bb)
                                v, hv = choose(ex1)
                                iv = L.conjD1(hv)
                                ev: lebesgue_integral(D, m, lambda x: k({y for y in b if S(n, x, y)} & B) if x in A else 0) == v = L.lebesgue_integral_eq(iv)
                                pn: p(n) == v = by(ev)
                                xn: has_lebesgue_integral(D, m, lambda x: k({y for y in b if S(n, x, y)} & B) if x in A else 0, p(n)) = by(pn, iv)
                                hn: has_product(D, m, E, k, S(n), r(n)) = hp
                                le: p(n) <= r(n) = L.product_le(hn, aa, bb, xn)
                            un = L.product_inner_union(h, g, jn, aa, bb, dj, xn)
                            z, hz = choose(un)
                            zi = L.conjD1(hz)
                            zl = L.conjD2(hz)
                            sz: s == z = L.lebesgue_integral_unique(ss, zi)
                            for N in nat:
                                pm: psum(p, N) <= psum(r, N) = L.psum_mono(le)
                            zL: z <= Lm = L.seq_lim_le(zl, lim, pm)
                            fin: s <= Lm = linarith(zL, sz)
    ub: all(implies(A in D, implies(B in E, implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if any(S(n, x, y) for n in nat)} & B) if x in A else 0, s), s <= Lm))) for A in psetsa for B in psetsb for s in real) = auto
    ex = L.product_intro(h, g, ju, ub)
    t, ht = choose(ex)
    hu = L.conjD1(ht)
    tl: t <= Lm = L.conjD2(ht)
    for N in nat:
        for n in nat:
            for x in a:
                for y in b:
                    if S(n, x, y):
                        yn: S(n, x, y)
                        w: any(S(n, x, y) for n in nat) = by(yn, witness=n)
                    up: implies(S(n, x, y), any(S(n, x, y) for n in nat)) = auto
        fp = L.product_finite_parts(h, g, hp, hu, up, dj, N=N)
        u, hu1 = choose(fp)
        hw = L.conjD1(hu1)
        le1 = L.conjD2(hu1)
        for x in a:
            for y in b:
                if any((i < N) and S(i, x, y) for i in nat):
                    i, hi = choose(any((i < N) and S(i, x, y) for i in nat))
                    wi: any(S(n, x, y) for n in nat) = by(L.conjD2(hi), witness=i)
                dn: implies(any((i < N) and S(i, x, y) for i in nat), any(S(n, x, y) for n in nat)) = auto
        jw: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: any((i < N) and S(i, x, y) for i in nat)) = L.conjD1(L.has_product_def(hw))
        bl = L.product_below(h, g, jw, hu, dn)
        v2, hv2 = choose(bl)
        uv: u == v2 = L.has_product_unique(hw, L.conjD1(hv2))
        v2t: v2 <= t = L.conjD2(hv2)
        big: psum(r, N) <= t = linarith(le1, uv, v2t)
    cl: seq_lim(lambda n: t, t) = L.seq_lim_const
    for N in nat:
        bb1: psum(r, N) <= t = by(big)
    Lt: Lm <= t = L.seq_lim_le(lim, cl, bb1)
    eq: Lm == t = linarith(Lt, tl)
    fin: seq_lim(psum(r), t) = by(eq, lim)
    return by(L.conjI(hu, fin), witness=t)


@theorem(theory="product_measures")
def is_measure_product(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real"):
    "The product of two measures is a measure."
    h, g = given(is_measure(D, m), is_measure(E, k))
    show(is_measure(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S)))
    sm: sigma_algebra(measurable_sets(D)) = L.sigma_algebra_measurable_sets(h)
    sn: sigma_algebra(measurable_sets(E)) = L.sigma_algebra_measurable_sets(g)
    e0: Set[a]() in D = L.conjD1(L.measure_empty(h))
    f0: Set[b]() in E = L.conjD1(L.measure_empty(g))
    m0: m(Set[a]()) == 0 = L.conjD2(L.measure_empty(h))
    k0: k(Set[b]()) == 0 = L.conjD2(L.measure_empty(g))
    P = prod_sets(D, m, E, k)

    # the empty set
    jr = L.joint_event_rectangle(sm, sn, L.cond_empty_in(sm), L.cond_empty_in(sn))
    for x in a:
        for y in b:
            n1: ~(x in Set[a]()) = L.member_empty
            n2: ~(Pair(x, y) in Set["('a, 'b) prod"]()) = L.member_empty
            e9: ((x in Set[a]()) and (y in Set[b]())) == (Pair(x, y) in Set["('a, 'b) prod"]()) = by(auto, n1, n2)
    je: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: Pair(x, y) in Set["('a, 'b) prod"]()) = L.product_joint_same(jr, e9)
    for x in a:
        for y in b:
            n2: ~(Pair(x, y) in Set["('a, 'b) prod"]()) = L.member_empty
            sub0: implies(Pair(x, y) in Set["('a, 'b) prod"](), (x in Set[a]()) and (y in Set[b]())) = by(auto, n2)
    ex = L.product_finite_rect(h, g, je, e0, f0, sub0)
    r0, hr = choose(ex)
    hr0 = L.conjD1(hr)
    up: r0 <= k(Set[b]()) * m(Set[a]()) = L.conjD2(hr)
    lw = L.product_nonneg(h, g, hr0)
    z1: k(Set[b]()) * 0 == 0 = L.real_mul_rzero
    zz: k(Set[b]()) * m(Set[a]()) == 0 = by(m0, z1)
    rz: r0 == 0 = linarith(up, lw, zz)
    ev = L.prod_measure_value(hr0)
    c1: Set["('a, 'b) prod"]() in prod_sets(D, m, E, k) = L.conjD1(ev)
    c2a: prod_measure(D, m, E, k, Set["('a, 'b) prod"]()) == r0 = L.conjD2(ev)
    c2: prod_measure(D, m, E, k, Set["('a, 'b) prod"]()) == 0 = by(c2a, rz)

    # nonnegative
    for S in ppsets:
        if S in prod_sets(D, m, E, k):
            sp: S in prod_sets(D, m, E, k)
            hs = L.prod_measure_has(sp)
            pos: 0 <= prod_measure(D, m, E, k, S) = L.product_nonneg(h, g, hs)
        c3: implies(S in prod_sets(D, m, E, k), 0 <= prod_measure(D, m, E, k, S)) = auto

    # differences
    for S in ppsets:
        for T in ppsets:
            if S in prod_sets(D, m, E, k):
                sp: S in prod_sets(D, m, E, k)
                if T in prod_sets(D, m, E, k):
                    tp: T in prod_sets(D, m, E, k)
                    hs = L.prod_measure_has(sp)
                    ht = L.prod_measure_has(tp)
                    js = L.conjD1(L.has_product_def(hs))
                    jt = L.conjD1(L.has_product_def(ht))
                    jd = L.product_joint_diff(js, jt)
                    for x in a:
                        for y in b:
                            d1: (Pair(x, y) in diff(S, T)) == ((Pair(x, y) in S) & ~(Pair(x, y) in T)) = L.member_diff
                            d2: ((Pair(x, y) in S) and ~(Pair(x, y) in T)) == (Pair(x, y) in diff(S, T)) = by(auto, d1)
                    jd2: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: Pair(x, y) in diff(S, T)) = L.product_joint_same(jd, d2)
                    for x in a:
                        for y in b:
                            d1: (Pair(x, y) in diff(S, T)) == ((Pair(x, y) in S) & ~(Pair(x, y) in T)) = L.member_diff
                            sb: implies(Pair(x, y) in diff(S, T), Pair(x, y) in S) = by(auto, d1)
                    ex2 = L.product_below(h, g, jd2, hs, sb)
                    s2, hs2 = choose(ex2)
                    vv = L.prod_measure_value(L.conjD1(hs2))
                    in2: diff(S, T) in prod_sets(D, m, E, k) = L.conjD1(vv)
            c4: implies(S in prod_sets(D, m, E, k), implies(T in prod_sets(D, m, E, k), diff(S, T) in prod_sets(D, m, E, k))) = auto

    # countable unions
    for S in psetseqs2:
        if all(S(n) in prod_sets(D, m, E, k) for n in nat):
            hin: all(S(n) in prod_sets(D, m, E, k) for n in nat)
            if all(all(all(implies((w in S(i)) and (w in S(j)), i == j) for w in pairs) for j in nat) for i in nat):
                hdj: all(all(all(implies((w in S(i)) and (w in S(j)), i == j) for w in pairs) for j in nat) for i in nat)
                if any(all(psum(lambda n: prod_measure(D, m, E, k, S(n)), n) <= c for n in nat) for c in real):
                    hbd: any(all(psum(lambda n: prod_measure(D, m, E, k, S(n)), n) <= c for n in nat) for c in real)
                    c, hc = choose(hbd)

                    def rs(n: nat):
                        return prod_measure(D, m, E, k, S(n))

                    for n in nat:
                        sp: S(n) in prod_sets(D, m, E, k) = hin
                        hh = L.prod_measure_has(sp)
                        rr: has_product(D, m, E, k, lambda x, y: Pair(x, y) in S(n), rs(n)) = hh
                    for i in nat:
                        for j in nat:
                            for x in a:
                                for y in b:
                                    if (Pair(x, y) in S(i)) and (Pair(x, y) in S(j)):
                                        both: (Pair(x, y) in S(i)) and (Pair(x, y) in S(j))
                                        dd = hdj(i, j, Pair(x, y))
                                        eq: i == j = by(dd, both)
                                    dj2: implies((Pair(x, y) in S(i)) and (Pair(x, y) in S(j)), i == j) = auto
                    cnt = L.product_count(h, g, rr, dj2, hc)
                    t, ht = choose(cnt)
                    hu = L.conjD1(ht)
                    lim = L.conjD2(ht)
                    for x in a:
                        for y in b:
                            m1: (Pair(x, y) in {w for w in pairs if any(w in S(n) for n in nat)}) == any(Pair(x, y) in S(n) for n in nat) = L.member_collect
                            m2: any(Pair(x, y) in S(n) for n in nat) == (Pair(x, y) in {w for w in pairs if any(w in S(n) for n in nat)}) = by(auto, m1)
                    hu2: has_product(D, m, E, k, lambda x, y: Pair(x, y) in {w for w in pairs if any(w in S(n) for n in nat)}, t) = by(m2, hu)
                    vv = L.prod_measure_value(hu2)
                    in3 = L.conjD1(vv)
                    val = L.conjD2(vv)
                    q: seq_lim(psum(lambda n: prod_measure(D, m, E, k, S(n))), prod_measure(D, m, E, k, {w for w in pairs if any(w in S(n) for n in nat)})) = by(val, lim)
                    res: ({w for w in pairs if any(w in S(n) for n in nat)} in prod_sets(D, m, E, k)) and seq_lim(psum(lambda n: prod_measure(D, m, E, k, S(n))), prod_measure(D, m, E, k, {w for w in pairs if any(w in S(n) for n in nat)})) = L.conjI(in3, q)
        c5: implies(all(S(n) in prod_sets(D, m, E, k) for n in nat), implies(all(all(all(implies((w in S(i)) and (w in S(j)), i == j) for w in pairs) for j in nat) for i in nat), implies(any(all(psum(lambda n: prod_measure(D, m, E, k, S(n)), n) <= c for n in nat) for c in real), ({w for w in pairs if any(w in S(n) for n in nat)} in prod_sets(D, m, E, k)) and seq_lim(psum(lambda n: prod_measure(D, m, E, k, S(n))), prod_measure(D, m, E, k, {w for w in pairs if any(w in S(n) for n in nat)}))))) = auto
    all5 = L.conjI(c1, L.conjI(c2, L.conjI(c3, L.conjI(c4, c5))))
    return by(L.is_measure_def, all5)


@theorem(theory="product_measures")
def prod_measure_rectangle(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", A: Set[a], B: Set[b], S: "('a, 'b) prod set"):
    "A rectangle has the product of the measures of its sides."
    h, g, hA, hB, hS = given(is_measure(D, m), is_measure(E, k), A in D, B in E, all(all((Pair(x, y) in S) == ((x in A) and (y in B)) for y in b) for x in a))
    show((S in prod_sets(D, m, E, k)) and (prod_measure(D, m, E, k, S) == k(B) * m(A)))
    r = L.measure_product_rectangle(h, g, hA, hB)
    j: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: (x in A) and (y in B)) = L.conjD1(L.has_product_def(r))
    for x in a:
        for y in b:
            e: ((x in A) and (y in B)) == (Pair(x, y) in S) = by(hS)
    for x in a:
        for y in b:
            ex: ((x in A) and (y in B)) == (Pair(x, y) in S) = e
        rx: Fn[b, bool](lambda y: (x in A) and (y in B)) == Fn[b, bool](lambda y: Pair(x, y) in S) = L.extension(ex)
    q: Fn[a, b, bool](lambda x, y: (x in A) and (y in B)) == Fn[a, b, bool](lambda x, y: Pair(x, y) in S) = L.extension(rx)
    r2: has_product(D, m, E, k, lambda x, y: Pair(x, y) in S, k(B) * m(A)) = by(q, r)
    return L.prod_measure_value(r2)


@theorem(theory="product_measures")
def product_measurable(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", S: "('a, 'b) prod set"):
    "Every jointly measurable set is measurable for the product measure."
    h, g, j = given(is_measure(D, m), is_measure(E, k), joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: Pair(x, y) in S))
    show(S in measurable_sets(prod_sets(D, m, E, k)))
    for T in ppsets:
        if T in prod_sets(D, m, E, k):
            tp: T in prod_sets(D, m, E, k)
            ht = L.prod_measure_has(tp)
            jt = L.conjD1(L.has_product_def(ht))
            u1: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: Pair(x, y) in S) = by(j)
            jd1 = L.product_joint_diff(u1, jt)
            jd2 = L.product_joint_diff(u1, jd1)
            for x in a:
                for y in b:
                    i1: (Pair(x, y) in S & T) == ((Pair(x, y) in S) & (Pair(x, y) in T)) = L.member_inter_iff
                    i2: ((Pair(x, y) in S) and ~((Pair(x, y) in S) and ~(Pair(x, y) in T))) == (Pair(x, y) in S & T) = by(auto, i1)
            jc: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: Pair(x, y) in S & T) = L.product_joint_same(jd2, i2)
            for x in a:
                for y in b:
                    i1: (Pair(x, y) in S & T) == ((Pair(x, y) in S) & (Pair(x, y) in T)) = L.member_inter_iff
                    sb: implies(Pair(x, y) in S & T, Pair(x, y) in T) = by(auto, i1)
            ex = L.product_below(h, g, jc, ht, sb)
            s2, hs2 = choose(ex)
            vv = L.prod_measure_value(L.conjD1(hs2))
            in2: S & T in prod_sets(D, m, E, k) = L.conjD1(vv)
        c: implies(T in prod_sets(D, m, E, k), S & T in prod_sets(D, m, E, k)) = auto
    return by(L.measure_measurable_in, c)


@theorem(theory="product_measures")
def product_swap_integral(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], A: Set[a], B: Set[b], s: real):
    "The integrals of the slices of either variable over a rectangle are equal."
    h, g, j, hA, hB, hs = given(is_measure(D, m), is_measure(E, k), joint_event(measurable_sets(D), measurable_sets(E), R), A in D, B in E,
                                has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, s))
    show(has_lebesgue_integral(E, k, lambda y: m({x for x in a if R(x, y)} & A) if y in B else 0, s))
    sm: sigma_algebra(measurable_sets(D)) = L.sigma_algebra_measurable_sets(h)
    sn: sigma_algebra(measurable_sets(E)) = L.sigma_algebra_measurable_sets(g)

    def K(T: Fn[a, b, bool]):
        return joint_event(measurable_sets(D), measurable_sets(E), T) and all(implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if T(x, y)} & B) if x in A else 0, t), has_lebesgue_integral(E, k, lambda y: m({x for x in a if T(x, y)} & A) if y in B else 0, t)) for t in real)

    # rectangles
    for A0 in psetsa:
        for B0 in psetsb:
            if A0 in measurable_sets(D):
                am: A0 in measurable_sets(D)
                if B0 in measurable_sets(E):
                    bm: B0 in measurable_sets(E)
                    jr: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: (x in A0) and (y in B0)) = L.joint_event_rectangle(sm, sn, am, bm)
                    al: all(implies(G in D, A0 & G in D) for G in psetsa) = L.measure_measurable_in(am)
                    bl: all(implies(G in E, B0 & G in E) for G in psetsb) = L.measure_measurable_in(bm)
                    a0: A0 & A in D = by(al, hA)
                    b0: B0 & B in E = by(bl, hB)
                    kp: 0 <= k(B0 & B) = L.measure_nonneg(g, b0)
                    mp: 0 <= m(A0 & A) = L.measure_nonneg(h, a0)
                    i1 = L.lebesgue_integral_indicator(h, a0, kp)
                    i2 = L.lebesgue_integral_indicator(g, b0, mp)
                    ek = L.measure_empty(g)
                    zk = L.conjD2(ek)
                    zm = L.conjD2(L.measure_empty(h))
                    for x in a:
                        u1: (x in A0 & A) == ((x in A0) & (x in A)) = L.member_inter_iff
                        if x in A:
                            xa: x in A
                            e1: (k({y for y in b if (x in A0) and (y in B0)} & B) if x in A else 0) == k({y for y in b if (x in A0) and (y in B0)} & B) = L.if_P1(xa)
                            if x in A0:
                                x0: x in A0
                                for y in b:
                                    v1: (y in {y for y in b if (x in A0) and (y in B0)} & B) == ((y in {y for y in b if (x in A0) and (y in B0)}) & (y in B)) = L.member_inter_iff
                                    v2: (y in {y for y in b if (x in A0) and (y in B0)}) == ((x in A0) and (y in B0)) = L.member_collect
                                    v3: (y in B0 & B) == ((y in B0) & (y in B)) = L.member_inter_iff
                                    v4: (y in {y for y in b if (x in A0) and (y in B0)} & B) == (y in B0 & B) = by(auto, v1, v2, v3, x0)
                                q: {y for y in b if (x in A0) and (y in B0)} & B == B0 & B = L.member_ext(v4)
                                w1: k({y for y in b if (x in A0) and (y in B0)} & B) == k(B0 & B) == k(B0 & B) = by(q, L.eq_refl)
                                x1: x in A0 & A = by(auto, u1, x0, xa)
                                e2: (k(B0 & B) if x in A0 & A else 0) == k(B0 & B) = L.if_P1(x1)
                                fin: (k(B0 & B) if x in A0 & A else 0) == (k({y for y in b if (x in A0) and (y in B0)} & B) if x in A else 0) = linarith(e1, w1, e2)
                            else:
                                x0: ~(x in A0)
                                for y in b:
                                    v1: (y in {y for y in b if (x in A0) and (y in B0)} & B) == ((y in {y for y in b if (x in A0) and (y in B0)}) & (y in B)) = L.member_inter_iff
                                    v2: (y in {y for y in b if (x in A0) and (y in B0)}) == ((x in A0) and (y in B0)) = L.member_collect
                                    v5: ~(y in Set[b]()) = L.member_empty
                                    v4: (y in {y for y in b if (x in A0) and (y in B0)} & B) == (y in Set[b]()) = by(auto, v1, v2, v5, x0)
                                q: {y for y in b if (x in A0) and (y in B0)} & B == Set[b]() = L.member_ext(v4)
                                w1: k({y for y in b if (x in A0) and (y in B0)} & B) == 0 = by(q, zk)
                                x1: ~(x in A0 & A) = by(auto, u1, x0)
                                e2: (k(B0 & B) if x in A0 & A else 0) == 0 = L.if_not_P1(x1)
                                fin: (k(B0 & B) if x in A0 & A else 0) == (k({y for y in b if (x in A0) and (y in B0)} & B) if x in A else 0) = linarith(e1, w1, e2)
                        else:
                            xa: ~(x in A)
                            e1: (k({y for y in b if (x in A0) and (y in B0)} & B) if x in A else 0) == 0 = L.if_not_P1(xa)
                            x1: ~(x in A0 & A) = by(auto, u1, xa)
                            e2: (k(B0 & B) if x in A0 & A else 0) == 0 = L.if_not_P1(x1)
                            fin: (k(B0 & B) if x in A0 & A else 0) == (k({y for y in b if (x in A0) and (y in B0)} & B) if x in A else 0) = linarith(e1, e2)
                    for y in b:
                        u1: (y in B0 & B) == ((y in B0) & (y in B)) = L.member_inter_iff
                        if y in B:
                            yb: y in B
                            e1: (m({x for x in a if (x in A0) and (y in B0)} & A) if y in B else 0) == m({x for x in a if (x in A0) and (y in B0)} & A) = L.if_P1(yb)
                            if y in B0:
                                y0: y in B0
                                for x in a:
                                    v1: (x in {x for x in a if (x in A0) and (y in B0)} & A) == ((x in {x for x in a if (x in A0) and (y in B0)}) & (x in A)) = L.member_inter_iff
                                    v2: (x in {x for x in a if (x in A0) and (y in B0)}) == ((x in A0) and (y in B0)) = L.member_collect
                                    v3: (x in A0 & A) == ((x in A0) & (x in A)) = L.member_inter_iff
                                    v4: (x in {x for x in a if (x in A0) and (y in B0)} & A) == (x in A0 & A) = by(auto, v1, v2, v3, y0)
                                q: {x for x in a if (x in A0) and (y in B0)} & A == A0 & A = L.member_ext(v4)
                                w1: m({x for x in a if (x in A0) and (y in B0)} & A) == m(A0 & A) == m(A0 & A) = by(q, L.eq_refl)
                                y1: y in B0 & B = by(auto, u1, y0, yb)
                                e2: (m(A0 & A) if y in B0 & B else 0) == m(A0 & A) = L.if_P1(y1)
                                gin: (m(A0 & A) if y in B0 & B else 0) == (m({x for x in a if (x in A0) and (y in B0)} & A) if y in B else 0) = linarith(e1, w1, e2)
                            else:
                                y0: ~(y in B0)
                                for x in a:
                                    v1: (x in {x for x in a if (x in A0) and (y in B0)} & A) == ((x in {x for x in a if (x in A0) and (y in B0)}) & (x in A)) = L.member_inter_iff
                                    v2: (x in {x for x in a if (x in A0) and (y in B0)}) == ((x in A0) and (y in B0)) = L.member_collect
                                    v5: ~(x in Set[a]()) = L.member_empty
                                    v4: (x in {x for x in a if (x in A0) and (y in B0)} & A) == (x in Set[a]()) = by(auto, v1, v2, v5, y0)
                                q: {x for x in a if (x in A0) and (y in B0)} & A == Set[a]() = L.member_ext(v4)
                                w1: m({x for x in a if (x in A0) and (y in B0)} & A) == 0 = by(q, zm)
                                y1: ~(y in B0 & B) = by(auto, u1, y0)
                                e2: (m(A0 & A) if y in B0 & B else 0) == 0 = L.if_not_P1(y1)
                                gin: (m(A0 & A) if y in B0 & B else 0) == (m({x for x in a if (x in A0) and (y in B0)} & A) if y in B else 0) = linarith(e1, w1, e2)
                        else:
                            yb: ~(y in B)
                            e1: (m({x for x in a if (x in A0) and (y in B0)} & A) if y in B else 0) == 0 = L.if_not_P1(yb)
                            y1: ~(y in B0 & B) = by(auto, u1, yb)
                            e2: (m(A0 & A) if y in B0 & B else 0) == 0 = L.if_not_P1(y1)
                            gin: (m(A0 & A) if y in B0 & B else 0) == (m({x for x in a if (x in A0) and (y in B0)} & A) if y in B else 0) = linarith(e1, e2)
                    rf1: k(B0 & B) * m(A0 & A) == k(B0 & B) * m(A0 & A) = L.eq_refl
                    i1b = L.lint_same(i1, fin, rf1)
                    rf2: m(A0 & A) * k(B0 & B) == k(B0 & B) * m(A0 & A) = arith
                    i2b = L.lint_same(i2, gin, rf2)
                    for t in real:
                        if has_lebesgue_integral(D, m, lambda x: k({y for y in b if (x in A0) and (y in B0)} & B) if x in A else 0, t):
                            tt: has_lebesgue_integral(D, m, lambda x: k({y for y in b if (x in A0) and (y in B0)} & B) if x in A else 0, t)
                            te: k(B0 & B) * m(A0 & A) == t = L.lebesgue_integral_unique(i1b, tt)
                            res: has_lebesgue_integral(E, k, lambda y: m({x for x in a if (x in A0) and (y in B0)} & A) if y in B else 0, t) = by(te, i2b)
                    fa: all(implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if (x in A0) and (y in B0)} & B) if x in A else 0, t), has_lebesgue_integral(E, k, lambda y: m({x for x in a if (x in A0) and (y in B0)} & A) if y in B else 0, t)) for t in real) = auto
                    kk = L.conjI(jr, fa)
                    rect: K(lambda x, y: (x in A0) and (y in B0)) = by(auto, kk)
            rect1: implies(A0 in measurable_sets(D), implies(B0 in measurable_sets(E), K(lambda x, y: (x in A0) and (y in B0)))) = auto

    # complements
    top = L.lebesgue_integral_indicator(h, hA, L.measure_nonneg(g, hB))
    top2 = L.lebesgue_integral_indicator(g, hB, L.measure_nonneg(h, hA))
    for S in prels:
        if K(S):
            ks: K(S)
            js = L.conjD1(ks)
            ka = L.conjD2(ks)
            jn: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: ~S(x, y)) = L.joint_event_not(js)
            ex = L.product_inner(h, g, js, hA, hB)
            s0, hs0 = choose(ex)
            i0 = L.conjD1(hs0)
            i0b: has_lebesgue_integral(E, k, lambda y: m({x for x in a if S(x, y)} & A) if y in B else 0, s0) = by(ka, i0)
            d1 = L.lebesgue_integral_sub(top, i0)
            d2 = L.lebesgue_integral_sub(top2, i0b)
            for x in a:
                q1 = L.product_slice_facts(g, js, hB, x=x)
                m1 = L.conjD1(q1)
                for y in b:
                    c1: (y in {y for y in b if ~S(x, y)} & B) == ((y in {y for y in b if ~S(x, y)}) & (y in B)) = L.member_inter_iff
                    c2: (y in {y for y in b if S(x, y)} & B) == ((y in {y for y in b if S(x, y)}) & (y in B)) = L.member_inter_iff
                    c3: (y in {y for y in b if ~S(x, y)}) == ~S(x, y) = L.member_collect
                    c4: (y in {y for y in b if S(x, y)}) == S(x, y) = L.member_collect
                    c5: (y in diff(B, {y for y in b if S(x, y)} & B)) == ((y in B) & ~(y in {y for y in b if S(x, y)} & B)) = L.member_diff
                    c6: (y in {y for y in b if ~S(x, y)} & B) == (y in diff(B, {y for y in b if S(x, y)} & B)) = by(auto, c1, c2, c3, c4, c5)
                    c7: implies(y in {y for y in b if S(x, y)} & B, y in B) = by(auto, c2)
                q: {y for y in b if ~S(x, y)} & B == diff(B, {y for y in b if S(x, y)} & B) = L.member_ext(c6)
                df: diff(B, {y for y in b if S(x, y)} & B) in E = L.measure_diff(g, hB, m1)
                for y in b:
                    c2: (y in {y for y in b if S(x, y)} & B) == ((y in {y for y in b if S(x, y)}) & (y in B)) = L.member_inter_iff
                    c5: (y in diff(B, {y for y in b if S(x, y)} & B)) == ((y in B) & ~(y in {y for y in b if S(x, y)} & B)) = L.member_diff
                    c7: implies(y in {y for y in b if S(x, y)} & B, y in B) = by(auto, c2)
                    u1: (y in {y for y in b if S(x, y)} & B) | (y in diff(B, {y for y in b if S(x, y)} & B)) == (y in B) = by(auto, c5, c7)
                    u2: ~((y in {y for y in b if S(x, y)} & B) and (y in diff(B, {y for y in b if S(x, y)} & B))) = by(auto, c5)
                    u3: (y in B) == ((y in {y for y in b if S(x, y)} & B) | (y in diff(B, {y for y in b if S(x, y)} & B))) = by(auto, u1)
                two = L.measure_two(g, m1, df, u2, u3)
                tv: k(B) == k({y for y in b if S(x, y)} & B) + k(diff(B, {y for y in b if S(x, y)} & B)) = L.conjD2(two)
                if x in A:
                    u: x in A
                    e1: (k(B) if x in A else 0) == k(B) = L.if_P1(u)
                    e2: (k({y for y in b if S(x, y)} & B) if x in A else 0) == k({y for y in b if S(x, y)} & B) = L.if_P1(u)
                    e3: (k({y for y in b if ~S(x, y)} & B) if x in A else 0) == k({y for y in b if ~S(x, y)} & B) = L.if_P1(u)
                    e4: k({y for y in b if ~S(x, y)} & B) == k(diff(B, {y for y in b if S(x, y)} & B)) == k(diff(B, {y for y in b if S(x, y)} & B)) = by(q, L.eq_refl)
                    fx: (k(B) if x in A else 0) - (k({y for y in b if S(x, y)} & B) if x in A else 0) == (k({y for y in b if ~S(x, y)} & B) if x in A else 0) = linarith(e1, e2, e3, e4, tv)
                else:
                    u: ~(x in A)
                    e1: (k(B) if x in A else 0) == 0 = L.if_not_P1(u)
                    e2: (k({y for y in b if S(x, y)} & B) if x in A else 0) == 0 = L.if_not_P1(u)
                    e3: (k({y for y in b if ~S(x, y)} & B) if x in A else 0) == 0 = L.if_not_P1(u)
                    fx: (k(B) if x in A else 0) - (k({y for y in b if S(x, y)} & B) if x in A else 0) == (k({y for y in b if ~S(x, y)} & B) if x in A else 0) = linarith(e1, e2, e3)
            for y in b:
                q1 = L.product_slice_facts(h, L.joint_flip(js), hA, x=y)
                m1 = L.conjD1(q1)
                for x in a:
                    c1: (x in {x for x in a if ~S(x, y)} & A) == ((x in {x for x in a if ~S(x, y)}) & (x in A)) = L.member_inter_iff
                    c2: (x in {x for x in a if S(x, y)} & A) == ((x in {x for x in a if S(x, y)}) & (x in A)) = L.member_inter_iff
                    c3: (x in {x for x in a if ~S(x, y)}) == ~S(x, y) = L.member_collect
                    c4: (x in {x for x in a if S(x, y)}) == S(x, y) = L.member_collect
                    c5: (x in diff(A, {x for x in a if S(x, y)} & A)) == ((x in A) & ~(x in {x for x in a if S(x, y)} & A)) = L.member_diff
                    c6: (x in {x for x in a if ~S(x, y)} & A) == (x in diff(A, {x for x in a if S(x, y)} & A)) = by(auto, c1, c2, c3, c4, c5)
                    c7: implies(x in {x for x in a if S(x, y)} & A, x in A) = by(auto, c2)
                q: {x for x in a if ~S(x, y)} & A == diff(A, {x for x in a if S(x, y)} & A) = L.member_ext(c6)
                df: diff(A, {x for x in a if S(x, y)} & A) in D = L.measure_diff(h, hA, m1)
                for x in a:
                    c2: (x in {x for x in a if S(x, y)} & A) == ((x in {x for x in a if S(x, y)}) & (x in A)) = L.member_inter_iff
                    c5: (x in diff(A, {x for x in a if S(x, y)} & A)) == ((x in A) & ~(x in {x for x in a if S(x, y)} & A)) = L.member_diff
                    c7: implies(x in {x for x in a if S(x, y)} & A, x in A) = by(auto, c2)
                    u2: ~((x in {x for x in a if S(x, y)} & A) and (x in diff(A, {x for x in a if S(x, y)} & A))) = by(auto, c5)
                    u3: (x in A) == ((x in {x for x in a if S(x, y)} & A) | (x in diff(A, {x for x in a if S(x, y)} & A))) = by(auto, c5, c7)
                two = L.measure_two(h, m1, df, u2, u3)
                tv: m(A) == m({x for x in a if S(x, y)} & A) + m(diff(A, {x for x in a if S(x, y)} & A)) = L.conjD2(two)
                if y in B:
                    u: y in B
                    e1: (m(A) if y in B else 0) == m(A) = L.if_P1(u)
                    e2: (m({x for x in a if S(x, y)} & A) if y in B else 0) == m({x for x in a if S(x, y)} & A) = L.if_P1(u)
                    e3: (m({x for x in a if ~S(x, y)} & A) if y in B else 0) == m({x for x in a if ~S(x, y)} & A) = L.if_P1(u)
                    e4: m({x for x in a if ~S(x, y)} & A) == m(diff(A, {x for x in a if S(x, y)} & A)) == m(diff(A, {x for x in a if S(x, y)} & A)) = by(q, L.eq_refl)
                    fy: (m(A) if y in B else 0) - (m({x for x in a if S(x, y)} & A) if y in B else 0) == (m({x for x in a if ~S(x, y)} & A) if y in B else 0) = linarith(e1, e2, e3, e4, tv)
                else:
                    u: ~(y in B)
                    e1: (m(A) if y in B else 0) == 0 = L.if_not_P1(u)
                    e2: (m({x for x in a if S(x, y)} & A) if y in B else 0) == 0 = L.if_not_P1(u)
                    e3: (m({x for x in a if ~S(x, y)} & A) if y in B else 0) == 0 = L.if_not_P1(u)
                    fy: (m(A) if y in B else 0) - (m({x for x in a if S(x, y)} & A) if y in B else 0) == (m({x for x in a if ~S(x, y)} & A) if y in B else 0) = linarith(e1, e2, e3)
            r1: k(B) * m(A) - s0 == k(B) * m(A) - s0 = L.eq_refl
            c1x = L.lint_same(d1, fx, r1)
            r2: m(A) * k(B) - s0 == k(B) * m(A) - s0 = arith
            c2y = L.lint_same(d2, fy, r2)
            for t in real:
                if has_lebesgue_integral(D, m, lambda x: k({y for y in b if ~S(x, y)} & B) if x in A else 0, t):
                    tt: has_lebesgue_integral(D, m, lambda x: k({y for y in b if ~S(x, y)} & B) if x in A else 0, t)
                    te: k(B) * m(A) - s0 == t = L.lebesgue_integral_unique(c1x, tt)
                    res: has_lebesgue_integral(E, k, lambda y: m({x for x in a if ~S(x, y)} & A) if y in B else 0, t) = by(te, c2y)
            fa: all(implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if ~S(x, y)} & B) if x in A else 0, t), has_lebesgue_integral(E, k, lambda y: m({x for x in a if ~S(x, y)} & A) if y in B else 0, t)) for t in real) = auto
            kk = L.conjI(jn, fa)
            nk: K(lambda x, y: ~S(x, y)) = by(auto, kk)
        two: implies(K(S), K(lambda x, y: ~S(x, y))) = auto

    # disjoint unions
    for S in prelseqs:
        if all(K(S(n)) for n in nat) and all(all(all(all(implies(S(i, x, y) and S(j, x, y), i == j) for y in b) for x in a) for j in nat) for i in nat):
            hp: all(K(S(n)) for n in nat) and all(all(all(all(implies(S(i, x, y) and S(j, x, y), i == j) for y in b) for x in a) for j in nat) for i in nat)
            kS = L.conjD1(hp)
            dj = L.conjD2(hp)

            def p(n: nat):
                return lebesgue_integral(D, m, lambda x: k({y for y in b if S(n, x, y)} & B) if x in A else 0)

            for n in nat:
                kn: K(S(n)) = kS
                jn: joint_event(measurable_sets(D), measurable_sets(E), S(n)) = L.conjD1(kn)
                ka = L.conjD2(kn)
                ex1 = L.product_inner(h, g, jn, hA, hB)
                v, hv = choose(ex1)
                iv = L.conjD1(hv)
                ev: lebesgue_integral(D, m, lambda x: k({y for y in b if S(n, x, y)} & B) if x in A else 0) == v = L.lebesgue_integral_eq(iv)
                pn: p(n) == v = by(ev)
                xn: has_lebesgue_integral(D, m, lambda x: k({y for y in b if S(n, x, y)} & B) if x in A else 0, p(n)) = by(pn, iv)
                yn: has_lebesgue_integral(E, k, lambda y: m({x for x in a if S(n, x, y)} & A) if y in B else 0, p(n)) = by(ka, xn)
                fn: joint_event(measurable_sets(E), measurable_sets(D), lambda y, x: S(n, x, y)) = L.joint_flip(jn)
            ju: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: any(S(n, x, y) for n in nat)) = L.joint_event_union(jn)
            u1 = L.product_inner_union(h, g, jn, hA, hB, dj, xn)
            z1, h1 = choose(u1)
            for i in nat:
                for j in nat:
                    for y in b:
                        for x in a:
                            if S(i, x, y) and S(j, x, y):
                                b2: S(i, x, y) and S(j, x, y)
                                d: i == j = by(dj, b2)
                            dj2: implies(S(i, x, y) and S(j, x, y), i == j) = auto
            u2 = L.product_inner_union(g, h, fn, hB, hA, dj2, yn)
            z2, h2 = choose(u2)
            zz: z1 == z2 = L.seq_lim_unique(L.conjD2(h1), L.conjD2(h2))
            h2a = L.conjD1(h2)
            y3: has_lebesgue_integral(E, k, lambda y: m({x for x in a if any(S(n, x, y) for n in nat)} & A) if y in B else 0, z1) = by(zz, h2a)
            for t in real:
                if has_lebesgue_integral(D, m, lambda x: k({y for y in b if any(S(n, x, y) for n in nat)} & B) if x in A else 0, t):
                    tt: has_lebesgue_integral(D, m, lambda x: k({y for y in b if any(S(n, x, y) for n in nat)} & B) if x in A else 0, t)
                    te: z1 == t = L.lebesgue_integral_unique(L.conjD1(h1), tt)
                    res: has_lebesgue_integral(E, k, lambda y: m({x for x in a if any(S(n, x, y) for n in nat)} & A) if y in B else 0, t) = by(te, y3)
            fa: all(implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if any(S(n, x, y) for n in nat)} & B) if x in A else 0, t), has_lebesgue_integral(E, k, lambda y: m({x for x in a if any(S(n, x, y) for n in nat)} & A) if y in B else 0, t)) for t in real) = auto
            kk = L.conjI(ju, fa)
            uk: K(lambda x, y: any(S(n, x, y) for n in nat)) = by(auto, kk)
        three: implies(all(K(S(n)) for n in nat) and all(all(all(all(implies(S(i, x, y) and S(j, x, y), i == j) for y in b) for x in a) for j in nat) for i in nat), K(lambda x, y: any(S(n, x, y) for n in nat))) = auto

    kr: K(R) = L.joint_induct(j, rect1, two, three, K=K)
    ka = L.conjD2(kr)
    return by(ka, hs)


@theorem(theory="product_measures")
def product_swap(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], r: real):
    "The product measure does not depend on the order of the two variables."
    h, g, hp = given(is_measure(D, m), is_measure(E, k), has_product(D, m, E, k, R, r))
    show(has_product(E, k, D, m, lambda y, x: R(x, y), r))
    d = L.has_product_def(hp)
    j: joint_event(measurable_sets(D), measurable_sets(E), R) = L.conjD1(d)
    ur = L.conjD2(L.conjD2(d))
    jf: joint_event(measurable_sets(E), measurable_sets(D), lambda y, x: R(x, y)) = L.joint_flip(j)
    for B in psetsb:
        for A in psetsa:
            for s in real:
                if B in E:
                    bb: B in E
                    if A in D:
                        aa: A in D
                        if has_lebesgue_integral(E, k, lambda y: m({x for x in a if R(x, y)} & A) if y in B else 0, s):
                            ss: has_lebesgue_integral(E, k, lambda y: m({x for x in a if R(x, y)} & A) if y in B else 0, s)
                            back = L.product_swap_integral(g, h, jf, bb, aa, ss)
                            fin: s <= r = L.product_le(hp, aa, bb, back)
    ub: all(implies(B in E, implies(A in D, implies(has_lebesgue_integral(E, k, lambda y: m({x for x in a if R(x, y)} & A) if y in B else 0, s), s <= r))) for B in psetsb for A in psetsa for s in real) = auto
    ex = L.product_intro(g, h, jf, ub)
    t, ht = choose(ex)
    ht1 = L.conjD1(ht)
    le: t <= r = L.conjD2(ht)
    jf2: joint_event(measurable_sets(E), measurable_sets(D), lambda y, x: R(x, y)) = by(jf)
    for A in psetsa:
        for B in psetsb:
            for s in real:
                if A in D:
                    aa: A in D
                    if B in E:
                        bb: B in E
                        if has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, s):
                            ss: has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, s)
                            sw = L.product_swap_integral(h, g, j, aa, bb, ss)
                            fin: s <= t = L.product_le(ht1, bb, aa, sw)
    c1: all(implies(A in D, implies(B in E, implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B) if x in A else 0, s), s <= t))) for A in psetsa for B in psetsb for s in real) = auto
    rt: r <= t = by(ur, c1)
    eq: t == r = linarith(le, rt)
    return by(eq, ht1)


@theorem(theory="product_measures")
def product_exhaust(D: Set[Set[a]], m: "'a set ⇒ real"):
    "A sigma-finite measure has an increasing sequence of sets of finite measure that covers the space."
    h, sf = given(is_measure(D, m), sigma_finite(D))
    show(any(all(T(n) in D for n in nat) and all(all(implies(w in T(n), w in T(n + 1)) for w in a) for n in nat) and all(any(w in T(n) for n in nat) for w in a) for T in psetseqs))
    ex = L.conjD1(L.conjI(L.sigma_finite_def(sf), sf))
    S, hS = choose(ex)
    sm = L.conjD1(hS)
    cov = L.conjD2(hS)

    def T(n: nat):
        return {w for w in a if any((k < n) & (w in S(k)) for k in nat)}

    for n in nat:
        b4 = L.measure_before(h, sm, n=n)
        tn: T(n) in D = L.conjD1(b4)
    for n in nat:
        for w in a:
            c1: (w in T(n)) == any((k < n) & (w in S(k)) for k in nat) = L.member_collect
            c2: (w in T(n + 1)) == any((k < n + 1) & (w in S(k)) for k in nat) = L.member_collect
            if any((k < n) & (w in S(k)) for k in nat):
                k, hk = choose(any((k < n) & (w in S(k)) for k in nat))
                l1 = L.conjD1(hk)
                lt: k < n + 1 = linarith(l1)
                wit: any((k < n + 1) & (w in S(k)) for k in nat) = by(L.conjI(lt, L.conjD2(hk)), witness=k)
            up: implies(any((k < n) & (w in S(k)) for k in nat), any((k < n + 1) & (w in S(k)) for k in nat)) = auto
            inc: implies(w in T(n), w in T(n + 1)) = by(auto, c1, c2, up)
    for w in a:
        cw: any(w in S(n) for n in nat) = cov
        j, hj = choose(cw)
        lt: j < j + 1 = arith
        wit: any((k < j + 1) & (w in S(k)) for k in nat) = by(L.conjI(lt, hj), witness=j)
        c1: (w in T(j + 1)) == any((k < j + 1) & (w in S(k)) for k in nat) = L.member_collect
        yes: w in T(j + 1) = by(auto, c1, wit)
        cv: any(w in T(n) for n in nat) = by(yes, witness=j + 1)
    all3 = L.conjI(tn, L.conjI(inc, cv))
    return by(all3, witness=lambda n: T(n))


@theorem(theory="product_measures")
def product_later(T: Fn[nat, Set[a]], w: a, i: nat, j: nat):
    "A point of an increasing sequence of sets lies in all later ones."
    inc, hw = given(all(all(implies(w in T(n), w in T(n + 1)) for w in a) for n in nat), w in T(i))
    show(w in T(i + j))
    match j:
        case 0:
            z: i + 0 == i = arith
            r: w in T(i + 0) = by(z, hw)
            return r
        case Suc(l):
            ih = product_later(T, w, i, l)
            st = inc(i + l, w)
            n1: w in T(i + l + 1) = by(st, ih)
            se: i + Suc(l) == i + l + 1 = arith
            r: w in T(i + Suc(l)) = by(se, n1)
            sf: Suc(l) == l + 1 = arith
            z: w in T(i + (l + 1)) = by(sf, r)
            return z


@theorem(theory="product_measures")
def product_tonelli_slices(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], r: real):
    "For sigma-finite measures the product measure of a relation is the integral of the measures of its slices."
    h, g, sd, se, hp = given(is_measure(D, m), is_measure(E, k), sigma_finite(D), sigma_finite(E), has_product(D, m, E, k, R, r))
    show(any(has_lebesgue_integral(D, m, G, r) and almost_everywhere(D, m, lambda x: ({y for y in b if R(x, y)} in E) and (k({y for y in b if R(x, y)}) == G(x))) for G in pfuns))
    d = L.has_product_def(hp)
    j: joint_event(measurable_sets(D), measurable_sets(E), R) = L.conjD1(d)
    ur = L.conjD2(L.conjD2(d))
    ea = L.product_exhaust(h, sd)
    A, hA = choose(ea)
    eb = L.product_exhaust(g, se)
    B, hB = choose(eb)
    an = L.conjD1(hA)
    ainc: all(all(implies(w in A(n), w in A(n + 1)) for w in a) for n in nat) = L.conjD1(L.conjD2(hA))
    acov = L.conjD2(L.conjD2(hA))
    bn = L.conjD1(hB)
    binc: all(all(implies(w in B(n), w in B(n + 1)) for w in b) for n in nat) = L.conjD1(L.conjD2(hB))
    bcov = L.conjD2(L.conjD2(hB))

    def X(n: nat, x: a):
        return k({y for y in b if R(x, y)} & B(n)) if x in A(n) else 0

    def p(n: nat):
        return lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B(n)) if x in A(n) else 0)

    for n in nat:
        a1: A(n) in D = an
        b1: B(n) in E = bn
        ex1 = L.product_inner(h, g, j, a1, b1)
        v, hv = choose(ex1)
        iv = L.conjD1(hv)
        ev: lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B(n)) if x in A(n) else 0) == v = L.lebesgue_integral_eq(iv)
        pn: p(n) == v = by(ev)
        xn: has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & B(n)) if x in A(n) else 0, p(n)) = by(pn, iv)
        le: p(n) <= r = L.product_le(hp, a1, b1, xn)
        xx: has_lebesgue_integral(D, m, X(n), p(n)) = by(xn)
    for n in nat:
        for x in a:
            sl: {y for y in b if R(x, y)} in measurable_sets(E) = L.product_slice_in(j)
            al: all(implies(G in E, {y for y in b if R(x, y)} & G in E) for G in psetsb) = L.measure_measurable_in(sl)
            b1: B(n) in E = bn
            b2: B(n + 1) in E = bn
            m1: {y for y in b if R(x, y)} & B(n) in E = by(al, b1)
            m2: {y for y in b if R(x, y)} & B(n + 1) in E = by(al, b2)
            n1: 0 <= k({y for y in b if R(x, y)} & B(n)) = L.measure_nonneg(g, m1)
            n2: 0 <= k({y for y in b if R(x, y)} & B(n + 1)) = L.measure_nonneg(g, m2)
            for y in b:
                i1: (y in {y for y in b if R(x, y)} & B(n)) == ((y in {y for y in b if R(x, y)}) & (y in B(n))) = L.member_inter_iff
                i2: (y in {y for y in b if R(x, y)} & B(n + 1)) == ((y in {y for y in b if R(x, y)}) & (y in B(n + 1))) = L.member_inter_iff
                bx = binc(n)
                if y in B(n):
                    yb0: y in B(n)
                    yb1: y in B(n + 1) = by(bx, yb0)
                i3: implies(y in B(n), y in B(n + 1)) = auto
                i4: implies(y in {y for y in b if R(x, y)} & B(n), y in {y for y in b if R(x, y)} & B(n + 1)) = by(auto, i1, i2, i3)
            l1: k({y for y in b if R(x, y)} & B(n)) <= k({y for y in b if R(x, y)} & B(n + 1)) = L.measure_mono(g, m1, m2, i4)
            if x in A(n):
                u: x in A(n)
                v: x in A(n + 1) = by(ainc, u)
                e1: (k({y for y in b if R(x, y)} & B(n)) if x in A(n) else 0) == k({y for y in b if R(x, y)} & B(n)) = L.if_P1(u)
                e2: (k({y for y in b if R(x, y)} & B(n + 1)) if x in A(n + 1) else 0) == k({y for y in b if R(x, y)} & B(n + 1)) = L.if_P1(v)
                le0: (k({y for y in b if R(x, y)} & B(n)) if x in A(n) else 0) <= (k({y for y in b if R(x, y)} & B(n + 1)) if x in A(n + 1) else 0) = linarith(e1, e2, l1)
            else:
                u: ~(x in A(n))
                e1: (k({y for y in b if R(x, y)} & B(n)) if x in A(n) else 0) == 0 = L.if_not_P1(u)
                if x in A(n + 1):
                    v: x in A(n + 1)
                    e2: (k({y for y in b if R(x, y)} & B(n + 1)) if x in A(n + 1) else 0) == k({y for y in b if R(x, y)} & B(n + 1)) = L.if_P1(v)
                    le0: (k({y for y in b if R(x, y)} & B(n)) if x in A(n) else 0) <= (k({y for y in b if R(x, y)} & B(n + 1)) if x in A(n + 1) else 0) = linarith(e1, e2, n2)
                else:
                    v: ~(x in A(n + 1))
                    e2: (k({y for y in b if R(x, y)} & B(n + 1)) if x in A(n + 1) else 0) == 0 = L.if_not_P1(v)
                    le0: (k({y for y in b if R(x, y)} & B(n)) if x in A(n) else 0) <= (k({y for y in b if R(x, y)} & B(n + 1)) if x in A(n + 1) else 0) = linarith(e1, e2)
            se: Suc(n) == n + 1 = arith
            inc0: X(n, x) <= X(Suc(n), x) = by(se, le0)
    for n in nat:
        for x in a:
            qx: X(n, x) <= X(Suc(n), x) = by(inc0)
        incae: almost_everywhere(D, m, lambda x: X(n, x) <= X(Suc(n), x)) = L.ae_all(h, qx)
    bl = L.lebesgue_integral_beppo_levi(h, xx, incae, le)
    Z, hZ = choose(bl)
    z, hz = choose(hZ)
    zi = L.conjD1(hz)
    lim_ae: almost_everywhere(D, m, lambda x: seq_lim(lambda n: X(n, x), Z(x))) = L.conjD1(L.conjD2(hz))
    plim: seq_lim(p, z) = L.conjD2(L.conjD2(hz))
    cl: seq_lim(lambda n: r, r) = L.seq_lim_const
    zr: z <= r = L.seq_lim_le(plim, cl, le)
    for x in a:
        if seq_lim(lambda n: X(n, x), Z(x)):
            hl: seq_lim(lambda n: X(n, x), Z(x))
            sl: {y for y in b if R(x, y)} in measurable_sets(E) = L.product_slice_in(j)
            al: all(implies(G in E, {y for y in b if R(x, y)} & G in E) for G in psetsb) = L.measure_measurable_in(sl)

            def T(n: nat):
                return {y for y in b if R(x, y)} & B(n)

            for n in nat:
                bm: B(n) in E = bn
                tn: T(n) in E = by(al, bm)
                pos: 0 <= k(T(n)) = L.measure_nonneg(g, tn)
                for y in b:
                    i1: (y in T(n)) == ((y in {y for y in b if R(x, y)}) & (y in B(n))) = L.member_inter_iff
                    i2: (y in T(Suc(n))) == ((y in {y for y in b if R(x, y)}) & (y in B(Suc(n)))) = L.member_inter_iff
                    se: Suc(n) == n + 1 = arith
                    bx = binc(n)
                    if y in B(n):
                        yb0: y in B(n)
                        yb1: y in B(n + 1) = by(bx, yb0)
                        yb2: y in B(Suc(n)) = by(se, yb1)
                    i3: implies(y in B(n), y in B(Suc(n))) = auto
                    i4: implies(y in T(n), y in T(Suc(n))) = by(auto, i1, i2, i3)
            for n in nat:
                bm: B(n) in E = bn
                bm2: B(Suc(n)) in E = bn
                tn: T(n) in E = by(al, bm)
                tn2: T(Suc(n)) in E = by(al, bm2)
                mono: k(T(n)) <= k(T(Suc(n))) = L.measure_mono(g, tn, tn2, i4)
                step: X(n, x) <= X(Suc(n), x) = by(inc0)
            cx: any(x in A(n) for n in nat) = acov
            n0, hn0 = choose(cx)
            for n in nat:
                xa: x in A(n0 + n) = L.product_later(ainc, hn0, j=n)
                com: n0 + n == n + n0 = arith
                xa2: x in A(n + n0) = by(com, xa)
                bm: B(n) in E = bn
                bm2: B(n + n0) in E = bn
                tn: T(n) in E = by(al, bm)
                tn2: T(n + n0) in E = by(al, bm2)
                bb: all(all(implies(w in B(i), w in B(i + 1)) for w in b) for i in nat) = by(binc)
                for y in b:
                    if y in B(n):
                        yb: y in B(n)
                        ya: y in B(n + n0) = L.product_later(bb, yb, j=n0)
                    bi: implies(y in B(n), y in B(n + n0)) = auto
                    i1: (y in T(n)) == ((y in {y for y in b if R(x, y)}) & (y in B(n))) = L.member_inter_iff
                    i2: (y in T(n + n0)) == ((y in {y for y in b if R(x, y)}) & (y in B(n + n0))) = L.member_inter_iff
                    i5: implies(y in T(n), y in T(n + n0)) = by(auto, i1, i2, bi)
                u1: k(T(n)) <= k(T(n + n0)) = L.measure_mono(g, tn, tn2, i5)
                u2: X(n + n0, x) == k(T(n + n0)) = L.if_P1(xa2)
                u3: X(n + n0, x) <= Z(x) = L.increasing_le_limit(hl, step, u=lambda i: X(i, x), n=n + n0)
                bnd: k(T(n)) <= Z(x) = linarith(u1, u2, u3)
            for y in b:
                c1: (y in {y for y in b if R(x, y)}) == R(x, y) = L.member_collect
                for n in nat:
                    i1: (y in T(n)) == ((y in {y for y in b if R(x, y)}) & (y in B(n))) = L.member_inter_iff
                    tsub: implies(y in T(n), y in {y for y in b if R(x, y)}) = by(auto, i1)
                cy: any(y in B(n) for n in nat) = bcov
                if y in {y for y in b if R(x, y)}:
                    ys: y in {y for y in b if R(x, y)}
                    q, hq = choose(cy)
                    i1: (y in T(q)) == ((y in {y for y in b if R(x, y)}) & (y in B(q))) = L.member_inter_iff
                    yt: y in T(q) = by(auto, i1, ys, hq)
                    wt: any(y in T(n) for n in nat) = by(yt, witness=q)
                if any(y in T(n) for n in nat):
                    q, hq = choose(any(y in T(n) for n in nat))
                    ys2: y in {y for y in b if R(x, y)} = by(tsub, hq)
                f1: implies(y in {y for y in b if R(x, y)}, any(y in T(n) for n in nat)) = auto
                f2: implies(any(y in T(n) for n in nat), y in {y for y in b if R(x, y)}) = auto
                un: (y in {y for y in b if R(x, y)}) == any(y in T(n) for n in nat) = by(auto, f1, f2)
            ct = L.measure_continuity_increasing(g, tn, i4, bnd, un)
            se1: {y for y in b if R(x, y)} in E = L.conjD1(ct)
            kl: seq_lim(lambda n: k(T(n)), k({y for y in b if R(x, y)})) = L.conjD2(ct)
            for n in nat:
                if n0 <= n:
                    ge: n0 <= n
                    xa: x in A(n0 + (n - n0)) = L.product_later(ainc, hn0, j=n - n0)
                    sub: n0 + (n - n0) == n = arith
                    xa2: x in A(n) = by(sub, xa)
                    ev: X(n, x) == k(T(n)) = L.if_P1(xa2)
                    ev2: k(T(n)) == X(n, x) = linarith(ev)
            rf: Z(x) == Z(x) = auto
            kl2: seq_lim(lambda n: k(T(n)), Z(x)) = L.seq_lim_ofI(hl, ev, rf)
            zz: k({y for y in b if R(x, y)}) == Z(x) = L.seq_lim_unique(kl, kl2)
            qq: ({y for y in b if R(x, y)} in E) and (k({y for y in b if R(x, y)}) == Z(x)) = L.conjI(se1, zz)
        imp: implies(seq_lim(lambda n: X(n, x), Z(x)), ({y for y in b if R(x, y)} in E) and (k({y for y in b if R(x, y)}) == Z(x))) = auto
    aeq: almost_everywhere(D, m, lambda x: ({y for y in b if R(x, y)} in E) and (k({y for y in b if R(x, y)}) == Z(x))) = L.ae_mono(lim_ae, imp)

    # the integral of the limit is the product measure
    for C in psetsa:
        for F in psetsb:
            for s in real:
                if C in D:
                    cc: C in D
                    if F in E:
                        ff: F in E
                        if has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in C else 0, s):
                            ss: has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in C else 0, s)
                            for x in a:
                                sl: {y for y in b if R(x, y)} in measurable_sets(E) = L.product_slice_in(j)
                                al: all(implies(G in E, {y for y in b if R(x, y)} & G in E) for G in psetsb) = L.measure_measurable_in(sl)
                                m1: {y for y in b if R(x, y)} & F in E = by(al, ff)
                                if ({y for y in b if R(x, y)} in E) and (k({y for y in b if R(x, y)}) == Z(x)):
                                    q: ({y for y in b if R(x, y)} in E) and (k({y for y in b if R(x, y)}) == Z(x))
                                    se1 = L.conjD1(q)
                                    zz = L.conjD2(q)
                                    for y in b:
                                        i1: (y in {y for y in b if R(x, y)} & F) == ((y in {y for y in b if R(x, y)}) & (y in F)) = L.member_inter_iff
                                        i2: implies(y in {y for y in b if R(x, y)} & F, y in {y for y in b if R(x, y)}) = by(auto, i1)
                                    l1: k({y for y in b if R(x, y)} & F) <= k({y for y in b if R(x, y)}) = L.measure_mono(g, m1, se1, i2)
                                    n3: 0 <= k({y for y in b if R(x, y)}) = L.measure_nonneg(g, se1)
                                    if x in C:
                                        u: x in C
                                        e1: (k({y for y in b if R(x, y)} & F) if x in C else 0) == k({y for y in b if R(x, y)} & F) = L.if_P1(u)
                                        fin: (k({y for y in b if R(x, y)} & F) if x in C else 0) <= Z(x) = linarith(e1, l1, zz)
                                    else:
                                        u: ~(x in C)
                                        e1: (k({y for y in b if R(x, y)} & F) if x in C else 0) == 0 = L.if_not_P1(u)
                                        fin: (k({y for y in b if R(x, y)} & F) if x in C else 0) <= Z(x) = linarith(e1, n3, zz)
                                imq: implies(({y for y in b if R(x, y)} in E) and (k({y for y in b if R(x, y)}) == Z(x)), (k({y for y in b if R(x, y)} & F) if x in C else 0) <= Z(x)) = auto
                            aele: almost_everywhere(D, m, lambda x: (k({y for y in b if R(x, y)} & F) if x in C else 0) <= Z(x)) = L.ae_mono(aeq, imq)
                            fin2: s <= z = L.lebesgue_integral_ae_mono(ss, zi, aele)
    ubz: all(implies(C in D, implies(F in E, implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in C else 0, s), s <= z))) for C in psetsa for F in psetsb for s in real) = auto
    rz: r <= z = by(ur, ubz)
    zeq: z == r = linarith(rz, zr)
    zi2: has_lebesgue_integral(D, m, Z, r) = by(zeq, zi)
    res = L.conjI(zi2, aeq)
    return by(res, witness=lambda x: Z(x))


@theorem(theory="product_measures")
def product_tonelli_back(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", R: Fn[a, b, bool], G: Fn[a, real], r: real):
    "A jointly measurable relation whose slices have an integrable measure has that integral as its product measure."
    h, g, sd, se, j, hi, hae = given(is_measure(D, m), is_measure(E, k), sigma_finite(D), sigma_finite(E),
                                   joint_event(measurable_sets(D), measurable_sets(E), R), has_lebesgue_integral(D, m, G, r),
                                   almost_everywhere(D, m, lambda x: ({y for y in b if R(x, y)} in E) and (k({y for y in b if R(x, y)}) == G(x))))
    show(has_product(D, m, E, k, R, r))
    for C in psetsa:
        for F in psetsb:
            for s in real:
                if C in D:
                    cc: C in D
                    if F in E:
                        ff: F in E
                        if has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in C else 0, s):
                            ss: has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in C else 0, s)
                            for x in a:
                                sl: {y for y in b if R(x, y)} in measurable_sets(E) = L.product_slice_in(j)
                                al: all(implies(H in E, {y for y in b if R(x, y)} & H in E) for H in psetsb) = L.measure_measurable_in(sl)
                                m1: {y for y in b if R(x, y)} & F in E = by(al, ff)
                                if ({y for y in b if R(x, y)} in E) and (k({y for y in b if R(x, y)}) == G(x)):
                                    q: ({y for y in b if R(x, y)} in E) and (k({y for y in b if R(x, y)}) == G(x))
                                    se1 = L.conjD1(q)
                                    zz = L.conjD2(q)
                                    for y in b:
                                        i1: (y in {y for y in b if R(x, y)} & F) == ((y in {y for y in b if R(x, y)}) & (y in F)) = L.member_inter_iff
                                        i2: implies(y in {y for y in b if R(x, y)} & F, y in {y for y in b if R(x, y)}) = by(auto, i1)
                                    l1: k({y for y in b if R(x, y)} & F) <= k({y for y in b if R(x, y)}) = L.measure_mono(g, m1, se1, i2)
                                    n3: 0 <= k({y for y in b if R(x, y)}) = L.measure_nonneg(g, se1)
                                    if x in C:
                                        u: x in C
                                        e1: (k({y for y in b if R(x, y)} & F) if x in C else 0) == k({y for y in b if R(x, y)} & F) = L.if_P1(u)
                                        fin: (k({y for y in b if R(x, y)} & F) if x in C else 0) <= G(x) = linarith(e1, l1, zz)
                                    else:
                                        u: ~(x in C)
                                        e1: (k({y for y in b if R(x, y)} & F) if x in C else 0) == 0 = L.if_not_P1(u)
                                        fin: (k({y for y in b if R(x, y)} & F) if x in C else 0) <= G(x) = linarith(e1, n3, zz)
                                imq: implies(({y for y in b if R(x, y)} in E) and (k({y for y in b if R(x, y)}) == G(x)), (k({y for y in b if R(x, y)} & F) if x in C else 0) <= G(x)) = auto
                            aele: almost_everywhere(D, m, lambda x: (k({y for y in b if R(x, y)} & F) if x in C else 0) <= G(x)) = L.ae_mono(hae, imq)
                            fin2: s <= r = L.lebesgue_integral_ae_mono(ss, hi, aele)
    ub: all(implies(C in D, implies(F in E, implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if R(x, y)} & F) if x in C else 0, s), s <= r))) for C in psetsa for F in psetsb for s in real) = auto
    pi = L.product_intro(h, g, j, ub)
    c, hc = choose(pi)
    hp: has_product(D, m, E, k, R, c) = L.conjD1(hc)
    cr: c <= r = L.conjD2(hc)
    ts = L.product_tonelli_slices(h, g, sd, se, hp)
    Z, hZ = choose(ts)
    zi: has_lebesgue_integral(D, m, Z, c) = L.conjD1(hZ)
    zae: almost_everywhere(D, m, lambda x: ({y for y in b if R(x, y)} in E) and (k({y for y in b if R(x, y)}) == Z(x))) = L.conjD2(hZ)
    both = L.ae_and(h, hae, zae)
    for x in a:
        if (({y for y in b if R(x, y)} in E) and (k({y for y in b if R(x, y)}) == G(x))) and (({y for y in b if R(x, y)} in E) and (k({y for y in b if R(x, y)}) == Z(x))):
            q: (({y for y in b if R(x, y)} in E) and (k({y for y in b if R(x, y)}) == G(x))) and (({y for y in b if R(x, y)} in E) and (k({y for y in b if R(x, y)}) == Z(x)))
            q1 = L.conjD2(L.conjD1(q))
            q2 = L.conjD2(L.conjD2(q))
            le0: G(x) <= Z(x) = linarith(q1, q2)
        imp: implies((({y for y in b if R(x, y)} in E) and (k({y for y in b if R(x, y)}) == G(x))) and (({y for y in b if R(x, y)} in E) and (k({y for y in b if R(x, y)}) == Z(x))), G(x) <= Z(x)) = auto
    gz: almost_everywhere(D, m, lambda x: G(x) <= Z(x)) = L.ae_mono(both, imp)
    rc: r <= c = L.lebesgue_integral_ae_mono(hi, zi, gz)
    eq: c == r = linarith(rc, cr)
    return by(eq, hp)


@theorem(theory="product_measures")
def product_psum_longer(u: Fn[nat, real], n: nat, j: nat):
    "A sum of nonnegative terms does not decrease when terms are added."
    nn = given(all(0 <= u(i) for i in nat))
    show(psum(u, n) <= psum(u, n + j))
    match j:
        case 0:
            e: n + 0 == n = arith
            r: psum(u, n) <= psum(u, n) = auto
            return by(e, r)
        case Suc(k):
            ih = product_psum_longer(u, n, k)
            h1: psum(u, n) <= psum(u, n + k) = by(ih, nn)
            e: n + (k + 1) == Suc(n + k) = arith
            s: psum(u, Suc(n + k)) == psum(u, n + k) + u(n + k) = L.psum_def_2
            p: 0 <= u(n + k) = nn
            r: psum(u, n) <= psum(u, Suc(n + k)) = linarith(h1, s, p)
            return by(e, r)


@theorem(theory="product_measures")
def product_step_bounds(t: real, d: real, N: nat):
    "The sum of the steps of height d below t lies between t - d and t."
    t0, d0 = given(0 <= t, 0 < d)
    show((psum(lambda i: d if real(i + 1) * d <= t else 0, N) <= t)
         and (implies(real(N) * d <= t, psum(lambda i: d if real(i + 1) * d <= t else 0, N) == real(N) * d)
              and implies(~(real(N) * d <= t), t - d <= psum(lambda i: d if real(i + 1) * d <= t else 0, N))))
    match N:
        case 0:
            z: psum(lambda i: d if real(i + 1) * d <= t else 0, 0) == 0 = L.psum_def_1
            zr: real(nat(0)) == 0 = L.real_zero_def
            zm: 0 * d == 0 = L.real_mul_lzero
            z0: real(nat(0)) * d == 0 = by(zr, zm)
            a1: psum(lambda i: d if real(i + 1) * d <= t else 0, 0) <= t = linarith(z, t0)
            a2: implies(real(nat(0)) * d <= t, psum(lambda i: d if real(i + 1) * d <= t else 0, 0) == real(nat(0)) * d) = by(auto, z, z0)
            le: real(nat(0)) * d <= t = linarith(z0, t0)
            a3: implies(~(real(nat(0)) * d <= t), t - d <= psum(lambda i: d if real(i + 1) * d <= t else 0, 0)) = by(auto, le)
            return L.conjI(a1, L.conjI(a2, a3))
        case Suc(m):
            ih = product_step_bounds(t, d, m)
            h1: psum(lambda i: d if real(i + 1) * d <= t else 0, m) <= t = L.conjD1(ih)
            h2: implies(real(m) * d <= t, psum(lambda i: d if real(i + 1) * d <= t else 0, m) == real(m) * d) = L.conjD1(L.conjD2(ih))
            h3: implies(~(real(m) * d <= t), t - d <= psum(lambda i: d if real(i + 1) * d <= t else 0, m)) = L.conjD2(L.conjD2(ih))
            s: psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m)) == psum(lambda i: d if real(i + 1) * d <= t else 0, m) + (d if real(m + 1) * d <= t else 0) = L.psum_def_2
            c1: real(m + 1) == real(m) + 1 = arith
            dist: (real(m) + 1) * d == real(m) * d + 1 * d = L.real_add_rdistrib
            lid: 1 * d == d = L.real_mul_lid
            c2: real(m + 1) * d == real(m) * d + d = by(c1, dist, lid)
            if real(m + 1) * d <= t:
                u: real(m + 1) * d <= t
                md: real(m) * d <= t = linarith(u, c2, d0)
                pm: psum(lambda i: d if real(i + 1) * d <= t else 0, m) == real(m) * d = by(h2, md)
                tm: (d if real(m + 1) * d <= t else 0) == d = L.if_P1(u)
                v: psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m)) == real(m + 1) * d = linarith(s, pm, tm, c2)
                a1: psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m)) <= t = linarith(v, u)
                a2: implies(real(m + 1) * d <= t, psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m)) == real(m + 1) * d) = by(auto, v)
                a3: implies(~(real(m + 1) * d <= t), t - d <= psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m))) = by(auto, u)
                goal1: (psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m)) <= t) and (implies(real(m + 1) * d <= t, psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m)) == real(m + 1) * d) and implies(~(real(m + 1) * d <= t), t - d <= psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m)))) = L.conjI(a1, L.conjI(a2, a3))
                se: Suc(m) == m + 1 = arith
                return by(se, goal1)
            else:
                u: ~(real(m + 1) * d <= t)
                tm: (d if real(m + 1) * d <= t else 0) == 0 = L.if_not_P1(u)
                v: psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m)) == psum(lambda i: d if real(i + 1) * d <= t else 0, m) = linarith(s, tm)
                a1: psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m)) <= t = linarith(v, h1)
                if real(m) * d <= t:
                    md: real(m) * d <= t
                    pm: psum(lambda i: d if real(i + 1) * d <= t else 0, m) == real(m) * d = by(h2, md)
                    low: t - d <= psum(lambda i: d if real(i + 1) * d <= t else 0, m) = linarith(pm, u, c2)
                else:
                    md: ~(real(m) * d <= t)
                    low: t - d <= psum(lambda i: d if real(i + 1) * d <= t else 0, m) = by(h3, md)
                low2: t - d <= psum(lambda i: d if real(i + 1) * d <= t else 0, m) = auto
                lo: t - d <= psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m)) = linarith(v, low2)
                a2: implies(real(m + 1) * d <= t, psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m)) == real(m + 1) * d) = by(auto, u)
                a3: implies(~(real(m + 1) * d <= t), t - d <= psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m))) = by(auto, lo)
                goal2: (psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m)) <= t) and (implies(real(m + 1) * d <= t, psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m)) == real(m + 1) * d) and implies(~(real(m + 1) * d <= t), t - d <= psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m)))) = L.conjI(a1, L.conjI(a2, a3))
                se: Suc(m) == m + 1 = arith
                return by(se, goal2)


@theorem(theory="product_measures")
def product_step_refine(t: real, d: real, e: real, M: nat):
    "Halving the step height does not lower the sum of the steps below t."
    d0, ed = given(0 < d, e + e == d)
    show(psum(lambda i: d if real(i + 1) * d <= t else 0, M) <= psum(lambda j: e if real(j + 1) * e <= t else 0, M + M))
    match M:
        case 0:
            z: psum(lambda i: d if real(i + 1) * d <= t else 0, 0) == 0 = L.psum_def_1
            z2: psum(lambda j: e if real(j + 1) * e <= t else 0, 0) == 0 = L.psum_def_1
            a0: 0 + 0 == 0 = arith
            r: psum(lambda i: d if real(i + 1) * d <= t else 0, 0) <= psum(lambda j: e if real(j + 1) * e <= t else 0, 0) = linarith(z, z2)
            return by(a0, r)
        case Suc(m):
            ih = product_step_refine(t, d, e, m)
            h1: psum(lambda i: d if real(i + 1) * d <= t else 0, m) <= psum(lambda j: e if real(j + 1) * e <= t else 0, m + m) = by(ih, d0, ed)
            a2: Suc(m) + Suc(m) == Suc(Suc(m + m)) = arith
            s: psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m)) == psum(lambda i: d if real(i + 1) * d <= t else 0, m) + (d if real(m + 1) * d <= t else 0) = L.psum_def_2
            s1: psum(lambda j: e if real(j + 1) * e <= t else 0, Suc(m + m)) == psum(lambda j: e if real(j + 1) * e <= t else 0, m + m) + (e if real((m + m) + 1) * e <= t else 0) = L.psum_def_2
            s2: psum(lambda j: e if real(j + 1) * e <= t else 0, Suc(Suc(m + m))) == psum(lambda j: e if real(j + 1) * e <= t else 0, Suc(m + m)) + (e if real(Suc(m + m) + 1) * e <= t else 0) = L.psum_def_2
            c1: real(m + 1) == real(m) + 1 = arith
            c2: real((m + m) + 1) == real(m) + real(m) + 1 = arith
            c3: real(Suc(m + m) + 1) == real(m) + real(m) + 2 = arith
            e0: 0 < e = linarith(ed, d0)
            dist: (real(m) + 1) * d == real(m) * d + 1 * d = L.real_add_rdistrib
            lid: 1 * d == d = L.real_mul_lid
            f1: real(m + 1) * d == real(m) * d + d = by(c1, dist, lid)
            le1: 1 * e == e = L.real_mul_lid
            two: (real(m) + real(m)) * e == real(m) * e + real(m) * e = L.real_add_rdistrib
            d2: (real(m) + real(m) + 1) * e == (real(m) + real(m)) * e + 1 * e = L.real_add_rdistrib
            f2: real((m + m) + 1) * e == real(m) * e + real(m) * e + e = by(c2, d2, two, le1)
            c3b: real(Suc(m + m) + 1) == (real(m) + real(m) + 1) + 1 = linarith(c3)
            d3: (real(m) + real(m) + 1 + 1) * e == (real(m) + real(m) + 1) * e + 1 * e = L.real_add_rdistrib
            f3: real(Suc(m + m) + 1) * e == real(m) * e + real(m) * e + e + e = by(c3b, d3, d2, two, le1)
            lm: real(m) * (e + e) == real(m) * e + real(m) * e = L.real_add_ldistrib
            f4: real(m) * e + real(m) * e == real(m) * d = by(ed, lm)
            if real(m + 1) * d <= t:
                u: real(m + 1) * d <= t
                u2: real((m + m) + 1) * e <= t = linarith(u, f1, f2, f4, ed, e0)
                u3: real(Suc(m + m) + 1) * e <= t = linarith(u, f1, f3, f4, ed)
                t0: (d if real(m + 1) * d <= t else 0) == d = L.if_P1(u)
                t2: (e if real((m + m) + 1) * e <= t else 0) == e = L.if_P1(u2)
                t3: (e if real(Suc(m + m) + 1) * e <= t else 0) == e = L.if_P1(u3)
                r: psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m)) <= psum(lambda j: e if real(j + 1) * e <= t else 0, Suc(Suc(m + m))) = linarith(h1, s, s1, s2, t0, t2, t3, ed)
            else:
                u: ~(real(m + 1) * d <= t)
                t0: (d if real(m + 1) * d <= t else 0) == 0 = L.if_not_P1(u)
                if real((m + m) + 1) * e <= t:
                    u2: real((m + m) + 1) * e <= t
                    t2a: (e if real((m + m) + 1) * e <= t else 0) == e = L.if_P1(u2)
                    n2: 0 <= (e if real((m + m) + 1) * e <= t else 0) = linarith(t2a, e0)
                else:
                    u2: ~(real((m + m) + 1) * e <= t)
                    t2b: (e if real((m + m) + 1) * e <= t else 0) == 0 = L.if_not_P1(u2)
                    n2: 0 <= (e if real((m + m) + 1) * e <= t else 0) = linarith(t2b)
                if real(Suc(m + m) + 1) * e <= t:
                    u3: real(Suc(m + m) + 1) * e <= t
                    t3a: (e if real(Suc(m + m) + 1) * e <= t else 0) == e = L.if_P1(u3)
                    n3: 0 <= (e if real(Suc(m + m) + 1) * e <= t else 0) = linarith(t3a, e0)
                else:
                    u3: ~(real(Suc(m + m) + 1) * e <= t)
                    t3b: (e if real(Suc(m + m) + 1) * e <= t else 0) == 0 = L.if_not_P1(u3)
                    n3: 0 <= (e if real(Suc(m + m) + 1) * e <= t else 0) = linarith(t3b)
                n2b: 0 <= (e if real((m + m) + 1) * e <= t else 0) = auto
                n3b: 0 <= (e if real(Suc(m + m) + 1) * e <= t else 0) = auto
                r: psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m)) <= psum(lambda j: e if real(j + 1) * e <= t else 0, Suc(Suc(m + m))) = linarith(h1, s, s1, s2, t0, n2b, n3b)
            r2: psum(lambda i: d if real(i + 1) * d <= t else 0, Suc(m)) <= psum(lambda j: e if real(j + 1) * e <= t else 0, Suc(Suc(m + m))) = auto
            se: Suc(m) == m + 1 = arith
            return by(se, a2, r2)


@theorem(theory="product_measures")
def product_dyadic(t: real):
    "A nonnegative number is the increasing limit of sums of dyadic steps."
    t0 = given(0 <= t)
    show(all((0 <= psum(lambda i: power(real(1) / 2, n) if real(i + 1) * power(real(1) / 2, n) <= t else 0, n * power(2, n)))
             and (psum(lambda i: power(real(1) / 2, n) if real(i + 1) * power(real(1) / 2, n) <= t else 0, n * power(2, n)) <= t)
             and (psum(lambda i: power(real(1) / 2, n) if real(i + 1) * power(real(1) / 2, n) <= t else 0, n * power(2, n))
                  <= psum(lambda i: power(real(1) / 2, Suc(n)) if real(i + 1) * power(real(1) / 2, Suc(n)) <= t else 0, Suc(n) * power(2, Suc(n)))) for n in nat)
         and seq_lim(lambda n: psum(lambda i: power(real(1) / 2, n) if real(i + 1) * power(real(1) / 2, n) <= t else 0, n * power(2, n)), t))

    def V(n: nat):
        return psum(lambda i: power(real(1) / 2, n) if real(i + 1) * power(real(1) / 2, n) <= t else 0, n * power(2, n))

    for n in nat:
        g = L.cond_geo(n)
        d0: 0 < power(real(1) / 2, n) = L.conjD1(g)
        one: power(2, n) * power(real(1) / 2, n) == 1 = L.conjD1(L.conjD2(g))
        half: power(real(1) / 2, Suc(n)) == power(real(1) / 2, n) / 2 = L.conjD1(L.conjD2(L.conjD2(g)))
        sb = L.product_step_bounds(t0, d0, N=n * power(2, n))
        upper: V(n) <= t = L.conjD1(sb)
        for i in nat:
            if real(i + 1) * power(real(1) / 2, n) <= t:
                c: real(i + 1) * power(real(1) / 2, n) <= t
                e1: (power(real(1) / 2, n) if real(i + 1) * power(real(1) / 2, n) <= t else 0) == power(real(1) / 2, n) = L.if_P1(c)
                p1: 0 <= (power(real(1) / 2, n) if real(i + 1) * power(real(1) / 2, n) <= t else 0) = linarith(e1, d0)
            else:
                c: ~(real(i + 1) * power(real(1) / 2, n) <= t)
                e2: (power(real(1) / 2, n) if real(i + 1) * power(real(1) / 2, n) <= t else 0) == 0 = L.if_not_P1(c)
                p1: 0 <= (power(real(1) / 2, n) if real(i + 1) * power(real(1) / 2, n) <= t else 0) = linarith(e2)
            nn: 0 <= (power(real(1) / 2, n) if real(i + 1) * power(real(1) / 2, n) <= t else 0) = auto
        low: 0 <= V(n) = L.psum_nonneg(nn)
        for i in nat:
            ds: 0 < power(real(1) / 2, Suc(n)) = L.conjD1(L.cond_geo(Suc(n)))
            if real(i + 1) * power(real(1) / 2, Suc(n)) <= t:
                c: real(i + 1) * power(real(1) / 2, Suc(n)) <= t
                e1: (power(real(1) / 2, Suc(n)) if real(i + 1) * power(real(1) / 2, Suc(n)) <= t else 0) == power(real(1) / 2, Suc(n)) = L.if_P1(c)
                p2: 0 <= (power(real(1) / 2, Suc(n)) if real(i + 1) * power(real(1) / 2, Suc(n)) <= t else 0) = linarith(e1, ds)
            else:
                c: ~(real(i + 1) * power(real(1) / 2, Suc(n)) <= t)
                e2: (power(real(1) / 2, Suc(n)) if real(i + 1) * power(real(1) / 2, Suc(n)) <= t else 0) == 0 = L.if_not_P1(c)
                p2: 0 <= (power(real(1) / 2, Suc(n)) if real(i + 1) * power(real(1) / 2, Suc(n)) <= t else 0) = linarith(e2)
            nn2: 0 <= (power(real(1) / 2, Suc(n)) if real(i + 1) * power(real(1) / 2, Suc(n)) <= t else 0) = auto
        sum2: power(real(1) / 2, Suc(n)) + power(real(1) / 2, Suc(n)) == power(real(1) / 2, n) = linarith(half)
        ref = L.product_step_refine(d0, sum2, t=t, M=n * power(2, n))
        ps: power(2, n + 1) == 2 * power(2, n) = L.nat_power_add1
        sn: Suc(n) == n + 1 = arith
        l1: Suc(n) * power(2, Suc(n)) == (n + 1) * (2 * power(2, n)) = by(sn, ps)
        l2: (n + 1) * (2 * power(2, n)) == (n * power(2, n) + n * power(2, n)) + (power(2, n) + power(2, n)) = ring
        len0: Suc(n) * power(2, Suc(n)) == (n * power(2, n) + n * power(2, n)) + (power(2, n) + power(2, n)) = by(l1, l2)
        lg = L.product_psum_longer(nn2, n=n * power(2, n) + n * power(2, n), j=power(2, n) + power(2, n))
        lg2: psum(lambda i: power(real(1) / 2, Suc(n)) if real(i + 1) * power(real(1) / 2, Suc(n)) <= t else 0, n * power(2, n) + n * power(2, n)) <= V(Suc(n)) = by(len0, lg)
        mono: V(n) <= V(Suc(n)) = linarith(ref, lg2)
        all3: (0 <= V(n)) and (V(n) <= t) and (V(n) <= V(Suc(n))) = L.conjI(low, L.conjI(upper, mono))

    for e in real:
        if 0 < e:
            ep: 0 < e
            cl: seq_lim(lambda n: power(real(1) / 2, n), real(0)) = L.cond_geo_limit
            gl = L.seq_lim_near(cl, ep)
            N1, hN1 = choose(gl)
            ar: any(t <= real(q) for q in nat) = L.real_arch_simple
            N0, hN0 = choose(ar)
            for n in nat:
                if N0 + N1 <= n:
                    ge: N0 + N1 <= n
                    g = L.cond_geo(n)
                    d0: 0 < power(real(1) / 2, n) = L.conjD1(g)
                    one: power(2, n) * power(real(1) / 2, n) == 1 = L.conjD1(L.conjD2(g))
                    n1: N1 <= n = arith
                    small: abs(power(real(1) / 2, n) - 0) < e = by(hN1, n1)
                    ab: (abs(power(real(1) / 2, n) - 0) < e) == ((-e < power(real(1) / 2, n) - 0) and (power(real(1) / 2, n) - 0 < e)) = L.real_abs_lt
                    sm: (-e < power(real(1) / 2, n) - 0) and (power(real(1) / 2, n) - 0 < e) = by(ab, small)
                    sm2 = L.conjD2(sm)
                    small2: power(real(1) / 2, n) < e = linarith(sm2)
                    nb: real(N0) <= real(n) = arith
                    tn: t <= real(n) = linarith(hN0, nb)
                    c1: real(n * power(2, n)) == real(n) * real(power(2, n)) = L.real_of_nat_mul
                    n2: nat(2) == nat(1) + nat(1) = arith
                    ra: real(nat(1)) + real(nat(1)) == real(nat(1) + nat(1)) = L.real_of_nat_add
                    r1: real(nat(1)) == 1 = arith
                    t1: real(nat(2)) == real(nat(1) + nat(1)) = by(n2)
                    t2: real(nat(1) + nat(1)) == real(nat(1)) + real(nat(1)) = by(ra)
                    t3: real(nat(1)) + real(nat(1)) == 1 + 1 = by(r1)
                    t4: real(1) + 1 == 2 = arith
                    two: real(nat(2)) == 2 = by(t1, t2, t3, t4)
                    h2: power(real(nat(2)), n) == real(power(nat(2), n)) = L.real_of_nat_pow
                    c2: power(2, n) == real(power(2, n)) = by(two, h2)
                    a1: real(n * power(2, n)) * power(real(1) / 2, n) == (real(n) * real(power(2, n))) * power(real(1) / 2, n) = by(c1)
                    a2: (real(n) * real(power(2, n))) * power(real(1) / 2, n) == real(n) * (real(power(2, n)) * power(real(1) / 2, n)) = ring
                    a3: real(n) * (real(power(2, n)) * power(real(1) / 2, n)) == real(n) * (power(2, n) * power(real(1) / 2, n)) = by(c2)
                    a4: real(n) * (power(2, n) * power(real(1) / 2, n)) == real(n) * 1 = by(one)
                    a5: real(n) * 1 == real(n) = ring
                    c4: real(n * power(2, n)) * power(real(1) / 2, n) == real(n) = by(a1, a2, a3, a4, a5)
                    sb = L.product_step_bounds(t0, d0, N=n * power(2, n))
                    up: V(n) <= t = L.conjD1(sb)
                    eqc: implies(real(n * power(2, n)) * power(real(1) / 2, n) <= t, V(n) == real(n * power(2, n)) * power(real(1) / 2, n)) = L.conjD1(L.conjD2(sb))
                    lowc: implies(~(real(n * power(2, n)) * power(real(1) / 2, n) <= t), t - power(real(1) / 2, n) <= V(n)) = L.conjD2(L.conjD2(sb))
                    if real(n * power(2, n)) * power(real(1) / 2, n) <= t:
                        c5: real(n * power(2, n)) * power(real(1) / 2, n) <= t
                        ev: V(n) == real(n * power(2, n)) * power(real(1) / 2, n) = by(eqc, c5)
                        lo1: t - power(real(1) / 2, n) <= V(n) = linarith(ev, c4, tn, d0)
                    else:
                        c5: ~(real(n * power(2, n)) * power(real(1) / 2, n) <= t)
                        lo1: t - power(real(1) / 2, n) <= V(n) = by(lowc, c5)
                    lo2: t - power(real(1) / 2, n) <= V(n) = auto
                    k1: -e < V(n) - t = linarith(lo2, small2)
                    k2: V(n) - t < e = linarith(up, ep)
                    ab2: (abs(V(n) - t) < e) == ((-e < V(n) - t) and (V(n) - t < e)) = L.real_abs_lt
                    k3: (-e < V(n) - t) and (V(n) - t < e) = L.conjI(k1, k2)
                    close: abs(V(n) - t) < e = by(ab2, k3)
            ex: any(all(implies(q <= n, abs(V(n) - t) < e) for n in nat) for q in nat) = by(close, witness=N0 + N1)
        eimp: implies(0 < e, any(all(implies(q <= n, abs(V(n) - t) < e) for n in nat) for q in nat)) = auto
    lim: seq_lim(lambda n: V(n), t) = by(L.seq_lim_def, eimp)
    return L.conjI(all3, lim)


@theorem(theory="product_measures")
def product_tonelli(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", F: "('a, 'b) prod ⇒ real", r: real):
    "Tonelli's theorem: the integral of a nonnegative integrable function on the product is the integral of its integrals over the slices (Tao, Theorem 1.7.15)."
    h, g, sd, se, F0, hF = given(is_measure(D, m), is_measure(E, k), sigma_finite(D), sigma_finite(E),
                                 all(0 <= F(z) for z in pairs),
                                 has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), F, r))
    show(any(has_lebesgue_integral(D, m, G, r) and almost_everywhere(D, m, lambda x: has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x))) for G in pfuns))
    hpm = L.is_measure_product(h, g)

    def d(n: nat):
        return power(real(1) / 2, n)

    def K(n: nat):
        return n * power(2, n)

    def S(n: nat, i: nat):
        return {z for z in pairs if real(i + 1) * power(real(1) / 2, n) <= F(z)}

    def mu(n: nat, i: nat):
        return prod_measure(D, m, E, k, {z for z in pairs if real(i + 1) * power(real(1) / 2, n) <= F(z)})

    def V(n: nat, t: real):
        return psum(lambda i: power(real(1) / 2, n) if real(i + 1) * power(real(1) / 2, n) <= t else 0, n * power(2, n))

    for n in nat:
        for i in nat:
            dpos: 0 < d(n) = L.conjD1(L.cond_geo(n))
            ip: 0 < real(i + 1) = arith
            cpos: 0 < real(i + 1) * d(n) = L.real_lt_mul(ip, dpos)
            ai = L.lebesgue_integral_abs(hF)
            s, hs = choose(ai)
            as1: has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), lambda z: abs(F(z)), s) = L.conjD1(hs)
            mk = L.markov_inequality(as1, cpos, X=F, c=real(i + 1) * d(n), s=s)
            for z in pairs:
                z0: 0 <= F(z) = F0
                av: abs(F(z)) == F(z) = by(L.real_abs_pos_eq, z0)
                pe0: (real(i + 1) * d(n) <= abs(F(z))) == (real(i + 1) * d(n) <= F(z)) = by(av)
            pe: Pred["('a, 'b) prod"](lambda z: real(i + 1) * d(n) <= abs(F(z))) == Pred["('a, 'b) prod"](lambda z: real(i + 1) * d(n) <= F(z)) = L.extension(pe0)
            seq: {z for z in pairs if real(i + 1) * d(n) <= abs(F(z))} == S(n, i) = by(pe)
            mk1 = L.conjD1(mk)
            sm: S(n, i) in prod_sets(D, m, E, k) = by(seq, mk1)
            hp: has_product(D, m, E, k, lambda x, y: Pair(x, y) in S(n, i), mu(n, i)) = L.prod_measure_has(sm)
            ts = L.product_tonelli_slices(h, g, sd, se, hp)
            W, hW = choose(ts)
            ex: any(has_lebesgue_integral(D, m, G, mu(n, i)) and almost_everywhere(D, m, lambda x: ({y for y in b if Pair(x, y) in S(n, i)} in E) and (k({y for y in b if Pair(x, y) in S(n, i)}) == G(x))) for G in pfuns) = by(hW, witness=lambda x: W(x))
    for n in nat:
        for i in nat:
            ex2: any(has_lebesgue_integral(D, m, G, mu(n, i)) and almost_everywhere(D, m, lambda x: ({y for y in b if Pair(x, y) in S(n, i)} in E) and (k({y for y in b if Pair(x, y) in S(n, i)}) == G(x))) for G in pfuns) = ex
        sk: any(all(has_lebesgue_integral(D, m, W(i), mu(n, i)) and almost_everywhere(D, m, lambda x: ({y for y in b if Pair(x, y) in S(n, i)} in E) and (k({y for y in b if Pair(x, y) in S(n, i)}) == W(i)(x))) for i in nat) for W in pfunseqs) = by(L.skolem_thm, ex2)
    sk2: any(all(all(has_lebesgue_integral(D, m, W(n)(i), mu(n, i)) and almost_everywhere(D, m, lambda x: ({y for y in b if Pair(x, y) in S(n, i)} in E) and (k({y for y in b if Pair(x, y) in S(n, i)}) == W(n)(i)(x))) for i in nat) for n in nat) for W in pfunseqs2) = by(L.skolem_thm, sk)
    GG, hG = choose(sk2)

    def gs(n: nat, x: a):
        return psum(lambda i: power(real(1) / 2, n) * GG(n)(i)(x), n * power(2, n))

    def P(n: nat):
        return psum(lambda i: power(real(1) / 2, n) * prod_measure(D, m, E, k, {z for z in pairs if real(i + 1) * power(real(1) / 2, n) <= F(z)}), n * power(2, n))

    for n in nat:
        for z in pairs:
            z0: 0 <= F(z) = F0
            al = L.conjD1(L.product_dyadic(z0))
            q: (0 <= V(n, F(z))) and (V(n, F(z)) <= F(z)) and (V(n, F(z)) <= V(Suc(n), F(z))) = al
            q0: 0 <= V(n, F(z)) = L.conjD1(q)
            q1: V(n, F(z)) <= F(z) = L.conjD1(L.conjD2(q))
            q2: V(n, F(z)) <= V(Suc(n), F(z)) = L.conjD2(L.conjD2(q))
    for n in nat:
        dpos: 0 < d(n) = L.conjD1(L.cond_geo(n))
        d0: 0 <= d(n) = linarith(dpos)
        for i in nat:
            dp: 0 < d(n) = L.conjD1(L.cond_geo(n))
            ip: 0 < real(i + 1) = arith
            cpos: 0 < real(i + 1) * d(n) = L.real_lt_mul(ip, dp)
            ai = L.lebesgue_integral_abs(hF)
            s, hs = choose(ai)
            as1: has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), lambda z: abs(F(z)), s) = L.conjD1(hs)
            mk = L.markov_inequality(as1, cpos, X=F, c=real(i + 1) * d(n), s=s)
            for z in pairs:
                z0: 0 <= F(z) = F0
                av: abs(F(z)) == F(z) = by(L.real_abs_pos_eq, z0)
                pe0: (real(i + 1) * d(n) <= abs(F(z))) == (real(i + 1) * d(n) <= F(z)) = by(av)
            pe: Pred["('a, 'b) prod"](lambda z: real(i + 1) * d(n) <= abs(F(z))) == Pred["('a, 'b) prod"](lambda z: real(i + 1) * d(n) <= F(z)) = L.extension(pe0)
            for z in pairs:
                c3: (z in S(n, i)) == (real(i + 1) * d(n) <= F(z)) = L.member_collect
                ite: (d(n) if z in S(n, i) else 0) == (d(n) if real(i + 1) * d(n) <= F(z) else 0) = by(c3)
            seq: {z for z in pairs if real(i + 1) * d(n) <= abs(F(z))} == S(n, i) = by(pe)
            mk1 = L.conjD1(mk)
            sm: S(n, i) in prod_sets(D, m, E, k) = by(seq, mk1)
            ind = L.lebesgue_integral_indicator(hpm, sm, d0)
            fe: Fn["('a, 'b) prod", real](lambda z: d(n) if z in S(n, i) else 0) == Fn["('a, 'b) prod", real](lambda z: d(n) if real(i + 1) * d(n) <= F(z) else 0) = L.extension(ite)
            xi: has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), lambda z: d(n) if real(i + 1) * d(n) <= F(z) else 0, d(n) * mu(n, i)) = by(fe, ind)
        xp: has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), lambda z: V(n, F(z)), P(n)) = L.ae_psum_integral(hpm, xi, k=K(n))
    for n in nat:
        for z in pairs:
            qz: V(n, F(z)) <= F(z) = q1
        xn: has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), lambda z: V(n, F(z)), P(n)) = xp
        le: P(n) <= r = L.lebesgue_integral_mono(xn, hF, qz)
    for n in nat:
        for z in pairs:
            z0: 0 <= F(z) = F0
            v0: 0 <= V(n, F(z)) = q0
            v1: V(n, F(z)) <= F(z) = q1
            av: abs(V(n, F(z))) == V(n, F(z)) = by(L.real_abs_pos_eq, v0)
            ab: abs(V(n, F(z))) <= F(z) = linarith(av, v1)
    for z in pairs:
        z0: 0 <= F(z) = F0
        lm: seq_lim(lambda n: V(n, F(z)), F(z)) = L.conjD2(L.product_dyadic(z0))
    dc = L.lebesgue_integral_dominated_convergence(xp, hF, ab, lm)
    y, hy = choose(dc)
    yr: y == r = L.lebesgue_integral_unique(L.conjD1(hy), hF)
    sq = L.conjD2(hy)
    Plim: seq_lim(lambda n: P(n), r) = by(yr, sq)

    # the slices
    def good(n: nat, i: nat, x: a):
        return ({y for y in b if Pair(x, y) in S(n, i)} in E) and (k({y for y in b if Pair(x, y) in S(n, i)}) == GG(n)(i)(x))

    for n in nat:
        for i in nat:
            gi: almost_everywhere(D, m, lambda x: good(n, i, x)) = L.conjD2(hG)
        gn: almost_everywhere(D, m, lambda x: all(good(n, i, x) for i in nat)) = L.ae_countable(h, gi)
    gall: almost_everywhere(D, m, lambda x: all(all(good(n, i, x) for i in nat) for n in nat)) = L.ae_countable(h, gn)
    for n in nat:
        for i in nat:
            gh: has_lebesgue_integral(D, m, GG(n)(i), mu(n, i)) = L.conjD1(hG)
            yi: has_lebesgue_integral(D, m, lambda x: d(n) * GG(n)(i)(x), d(n) * mu(n, i)) = L.lebesgue_integral_scale(gh, c=d(n))
        gp: has_lebesgue_integral(D, m, lambda x: gs(n, x), P(n)) = L.ae_psum_integral(h, yi, k=K(n))
    for x in a:
        if all(all(good(n, i, x) for i in nat) for n in nat):
            hx: all(all(good(n, i, x) for i in nat) for n in nat)
            for n in nat:
                dpos: 0 < d(n) = L.conjD1(L.cond_geo(n))
                d0: 0 <= d(n) = linarith(dpos)
                for i in nat:
                    gd: good(n, i, x) = hx
                    sl: {y for y in b if Pair(x, y) in S(n, i)} in E = L.conjD1(gd)
                    kk: k({y for y in b if Pair(x, y) in S(n, i)}) == GG(n)(i)(x) = L.conjD2(gd)
                    ind = L.lebesgue_integral_indicator(g, sl, d0)
                    for y in b:
                        c1: (y in {y for y in b if Pair(x, y) in S(n, i)}) == (Pair(x, y) in S(n, i)) = L.member_collect
                        c2: (Pair(x, y) in S(n, i)) == (real(i + 1) * d(n) <= F(Pair(x, y))) = L.member_collect
                        ite: (d(n) if y in {y for y in b if Pair(x, y) in S(n, i)} else 0) == (d(n) if real(i + 1) * d(n) <= F(Pair(x, y)) else 0) = by(c1, c2)
                    fe: Fn[b, real](lambda y: d(n) if y in {y for y in b if Pair(x, y) in S(n, i)} else 0) == Fn[b, real](lambda y: d(n) if real(i + 1) * d(n) <= F(Pair(x, y)) else 0) = L.extension(ite)
                    xs: has_lebesgue_integral(E, k, lambda y: d(n) if real(i + 1) * d(n) <= F(Pair(x, y)) else 0, d(n) * GG(n)(i)(x)) = by(fe, kk, ind)
                xq: has_lebesgue_integral(E, k, lambda y: V(n, F(Pair(x, y))), gs(n, x)) = L.ae_psum_integral(g, xs, k=K(n))
            for n in nat:
                for y in b:
                    qm: V(n, F(Pair(x, y))) <= V(Suc(n), F(Pair(x, y))) = q2
                i1: has_lebesgue_integral(E, k, lambda y: V(n, F(Pair(x, y))), gs(n, x)) = xq
                i2: has_lebesgue_integral(E, k, lambda y: V(Suc(n), F(Pair(x, y))), gs(Suc(n), x)) = xq
                inc: gs(n, x) <= gs(Suc(n), x) = L.lebesgue_integral_mono(i1, i2, qm)
        imp: implies(all(all(good(n, i, x) for i in nat) for n in nat), all(gs(n, x) <= gs(Suc(n), x) for n in nat)) = auto
    incae: almost_everywhere(D, m, lambda x: all(gs(n, x) <= gs(Suc(n), x) for n in nat)) = L.ae_mono(gall, imp)
    for n in nat:
        for x in a:
            im2: implies(all(gs(q, x) <= gs(Suc(q), x) for q in nat), gs(n, x) <= gs(Suc(n), x)) = auto
        inn: almost_everywhere(D, m, lambda x: gs(n, x) <= gs(Suc(n), x)) = L.ae_mono(incae, im2)
    bl = L.lebesgue_integral_beppo_levi(h, gp, inn, le)
    Z, hZ = choose(bl)
    z, hz = choose(hZ)
    zi = L.conjD1(hz)
    lae: almost_everywhere(D, m, lambda x: seq_lim(lambda n: gs(n, x), Z(x))) = L.conjD1(L.conjD2(hz))
    Pz: seq_lim(lambda n: P(n), z) = L.conjD2(L.conjD2(hz))
    zr: z == r = L.seq_lim_unique(Pz, Plim)
    zi2: has_lebesgue_integral(D, m, Z, r) = by(zr, zi)
    both = L.ae_and(h, gall, lae)
    for x in a:
        if all(all(good(n, i, x) for i in nat) for n in nat) and seq_lim(lambda n: gs(n, x), Z(x)):
            qq: all(all(good(n, i, x) for i in nat) for n in nat) and seq_lim(lambda n: gs(n, x), Z(x))
            hx = L.conjD1(qq)
            hl: seq_lim(lambda n: gs(n, x), Z(x)) = L.conjD2(qq)
            for n in nat:
                dpos: 0 < d(n) = L.conjD1(L.cond_geo(n))
                d0: 0 <= d(n) = linarith(dpos)
                for i in nat:
                    gd: good(n, i, x) = by(hx)
                    sl: {y for y in b if Pair(x, y) in S(n, i)} in E = L.conjD1(gd)
                    kk: k({y for y in b if Pair(x, y) in S(n, i)}) == GG(n)(i)(x) = L.conjD2(gd)
                    ind = L.lebesgue_integral_indicator(g, sl, d0)
                    for y in b:
                        c1: (y in {y for y in b if Pair(x, y) in S(n, i)}) == (Pair(x, y) in S(n, i)) = L.member_collect
                        c2: (Pair(x, y) in S(n, i)) == (real(i + 1) * d(n) <= F(Pair(x, y))) = L.member_collect
                        ite: (d(n) if y in {y for y in b if Pair(x, y) in S(n, i)} else 0) == (d(n) if real(i + 1) * d(n) <= F(Pair(x, y)) else 0) = by(c1, c2)
                    fe: Fn[b, real](lambda y: d(n) if y in {y for y in b if Pair(x, y) in S(n, i)} else 0) == Fn[b, real](lambda y: d(n) if real(i + 1) * d(n) <= F(Pair(x, y)) else 0) = L.extension(ite)
                    xs: has_lebesgue_integral(E, k, lambda y: d(n) if real(i + 1) * d(n) <= F(Pair(x, y)) else 0, d(n) * GG(n)(i)(x)) = by(fe, kk, ind)
                xq: has_lebesgue_integral(E, k, lambda y: V(n, F(Pair(x, y))), gs(n, x)) = L.ae_psum_integral(g, xs, k=K(n))
            for n in nat:
                for y in b:
                    py: V(n, F(Pair(x, y))) <= V(Suc(n), F(Pair(x, y))) = q2
                    nn: 0 <= V(n, F(Pair(x, y))) = q0
            for y in b:
                yl: seq_lim(lambda n: V(n, F(Pair(x, y))), F(Pair(x, y))) = lm
            res: has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), Z(x)) = L.lebesgue_integral_monotone_pos(xq, nn, py, yl, hl)
        imr: implies(all(all(good(n, i, x) for i in nat) for n in nat) and seq_lim(lambda n: gs(n, x), Z(x)), has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), Z(x))) = auto
    fin: almost_everywhere(D, m, lambda x: has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), Z(x))) = L.ae_mono(both, imr)
    res2 = L.conjI(zi2, fin)
    return by(res2, witness=lambda x: Z(x))


@theorem(theory="product_measures")
def product_fubini(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", F: "('a, 'b) prod ⇒ real", r: real):
    "Fubini's theorem: the integral of an integrable function on the product is the integral of its integrals over the slices (Tao, Theorem 1.7.21)."
    h, g, sd, se, hF = given(is_measure(D, m), is_measure(E, k), sigma_finite(D), sigma_finite(E),
                             has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), F, r))
    show(any(has_lebesgue_integral(D, m, G, r) and almost_everywhere(D, m, lambda x: has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x))) for G in pfuns))
    ai = L.lebesgue_integral_abs(hF)
    s, hs = choose(ai)
    hA: has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), lambda z: abs(F(z)), s) = L.conjD1(hs)
    sum1 = L.lebesgue_integral_add(hA, hF)
    sum2 = L.lebesgue_integral_sub(hA, hF)
    hP: has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), lambda z: real(1) / 2 * (abs(F(z)) + F(z)), real(1) / 2 * (s + r)) = L.lebesgue_integral_scale(sum1, c=real(1) / 2)
    hN: has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), lambda z: real(1) / 2 * (abs(F(z)) - F(z)), real(1) / 2 * (s - r)) = L.lebesgue_integral_scale(sum2, c=real(1) / 2)
    for z in pairs:
        a1: F(z) <= abs(F(z)) = arith
        nf: -(F(z)) <= abs(F(z)) = arith
        p0: 0 <= real(1) / 2 * (abs(F(z)) + F(z)) = linarith(a1, nf)
    for z in pairs:
        a2: F(z) <= abs(F(z)) = arith
        n0: 0 <= real(1) / 2 * (abs(F(z)) - F(z)) = linarith(a2)
    tp = L.product_tonelli(h, g, sd, se, p0, hP, F=lambda z: real(1) / 2 * (abs(F(z)) + F(z)), r=real(1) / 2 * (s + r))
    G1, h1 = choose(tp)
    tn = L.product_tonelli(h, g, sd, se, n0, hN, F=lambda z: real(1) / 2 * (abs(F(z)) - F(z)), r=real(1) / 2 * (s - r))
    G2, h2 = choose(tn)
    g1: has_lebesgue_integral(D, m, G1, real(1) / 2 * (s + r)) = L.conjD1(h1)
    g2: has_lebesgue_integral(D, m, G2, real(1) / 2 * (s - r)) = L.conjD1(h2)
    gd = L.lebesgue_integral_sub(g1, g2)
    val: real(1) / 2 * (s + r) - real(1) / 2 * (s - r) == r = arith
    gr: has_lebesgue_integral(D, m, lambda x: G1(x) - G2(x), r) = by(val, gd)
    a1e: almost_everywhere(D, m, lambda x: has_lebesgue_integral(E, k, lambda y: real(1) / 2 * (abs(F(Pair(x, y))) + F(Pair(x, y))), G1(x))) = L.conjD2(h1)
    a2e: almost_everywhere(D, m, lambda x: has_lebesgue_integral(E, k, lambda y: real(1) / 2 * (abs(F(Pair(x, y))) - F(Pair(x, y))), G2(x))) = L.conjD2(h2)
    both = L.ae_and(h, a1e, a2e)
    for x in a:
        if has_lebesgue_integral(E, k, lambda y: real(1) / 2 * (abs(F(Pair(x, y))) + F(Pair(x, y))), G1(x)) and has_lebesgue_integral(E, k, lambda y: real(1) / 2 * (abs(F(Pair(x, y))) - F(Pair(x, y))), G2(x)):
            q: has_lebesgue_integral(E, k, lambda y: real(1) / 2 * (abs(F(Pair(x, y))) + F(Pair(x, y))), G1(x)) and has_lebesgue_integral(E, k, lambda y: real(1) / 2 * (abs(F(Pair(x, y))) - F(Pair(x, y))), G2(x))
            x1 = L.conjD1(q)
            x2 = L.conjD2(q)
            df = L.lebesgue_integral_sub(x1, x2)
            for y in b:
                e: real(1) / 2 * (abs(F(Pair(x, y))) + F(Pair(x, y))) - real(1) / 2 * (abs(F(Pair(x, y))) - F(Pair(x, y))) == F(Pair(x, y)) = arith
            fe: Fn[b, real](lambda y: real(1) / 2 * (abs(F(Pair(x, y))) + F(Pair(x, y))) - real(1) / 2 * (abs(F(Pair(x, y))) - F(Pair(x, y)))) == Fn[b, real](lambda y: F(Pair(x, y))) = L.extension(e)
            res: has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G1(x) - G2(x)) = by(fe, df)
        imp: implies(has_lebesgue_integral(E, k, lambda y: real(1) / 2 * (abs(F(Pair(x, y))) + F(Pair(x, y))), G1(x)) and has_lebesgue_integral(E, k, lambda y: real(1) / 2 * (abs(F(Pair(x, y))) - F(Pair(x, y))), G2(x)), has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G1(x) - G2(x))) = auto
    fin: almost_everywhere(D, m, lambda x: has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G1(x) - G2(x))) = L.ae_mono(both, imp)
    res2 = L.conjI(gr, fin)
    return by(res2, witness=lambda x: G1(x) - G2(x))


@theorem(theory="product_measures")
def product_image_swap(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", B: "('b, 'a) prod set"):
    "Exchanging the coordinates carries the product measure to the product measure in the other order."
    h, g = given(is_measure(D, m), is_measure(E, k))
    show(((B in image_sets(Fn["('a, 'b) prod", "('b, 'a) prod"](lambda z: Pair(pair_snd(z), pair_fst(z))), prod_sets(D, m, E, k))) == (B in prod_sets(E, k, D, m)))
         and (image_measure(Fn["('a, 'b) prod", "('b, 'a) prod"](lambda z: Pair(pair_snd(z), pair_fst(z))), lambda S: prod_measure(D, m, E, k, S), B) == prod_measure(E, k, D, m, B)))

    for x in a:
        for y in b:
            m1: (Pair(x, y) in {z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in B}) == (Pair(pair_snd(Pair(x, y)), pair_fst(Pair(x, y))) in B) = L.member_collect
            s1: pair_snd(Pair(x, y)) == y = L.pair_snd_def_1
            f1: pair_fst(Pair(x, y)) == x = L.pair_fst_def_1
            e: (Pair(x, y) in {z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in B}) == (Pair(y, x) in B) = by(m1, s1, f1)
        ex: Fn[b, bool](lambda y: Pair(x, y) in {z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in B}) == Fn[b, bool](lambda y: Pair(y, x) in B) = L.extension(e)
    R: Fn[a, b, bool](lambda x, y: Pair(x, y) in {z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in B}) == Fn[a, b, bool](lambda x, y: Pair(y, x) in B) = L.extension(ex)
    for r in real:
        if has_product(D, m, E, k, lambda x, y: Pair(x, y) in {z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in B}, r):
            u: has_product(D, m, E, k, lambda x, y: Pair(x, y) in {z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in B}, r)
            u2: has_product(D, m, E, k, lambda x, y: Pair(y, x) in B, r) = by(R, u)
            u3: has_product(E, k, D, m, lambda y, x: Pair(y, x) in B, r) = L.product_swap(h, g, u2)
        if has_product(E, k, D, m, lambda y, x: Pair(y, x) in B, r):
            v: has_product(E, k, D, m, lambda y, x: Pair(y, x) in B, r)
            v2: has_product(D, m, E, k, lambda x, y: Pair(y, x) in B, r) = L.product_swap(g, h, v)
            v3: has_product(D, m, E, k, lambda x, y: Pair(x, y) in {z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in B}, r) = by(R, v2)
        i1: implies(has_product(D, m, E, k, lambda x, y: Pair(x, y) in {z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in B}, r), has_product(E, k, D, m, lambda y, x: Pair(y, x) in B, r)) = auto
        i2: implies(has_product(E, k, D, m, lambda y, x: Pair(y, x) in B, r), has_product(D, m, E, k, lambda x, y: Pair(x, y) in {z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in B}, r)) = auto
        eq: has_product(D, m, E, k, lambda x, y: Pair(x, y) in {z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in B}, r) == has_product(E, k, D, m, lambda y, x: Pair(y, x) in B, r) = by(auto, i1, i2)
    Q: Pred[real](lambda r: has_product(D, m, E, k, lambda x, y: Pair(x, y) in {z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in B}, r)) == Pred[real](lambda r: has_product(E, k, D, m, lambda y, x: Pair(y, x) in B, r)) = L.extension(eq)
    ex2: any(has_product(D, m, E, k, lambda x, y: Pair(x, y) in {z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in B}, r) for r in real) == any(has_product(E, k, D, m, lambda y, x: Pair(y, x) in B, r) for r in real) = by(Q)
    s1: ({z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in B} in prod_sets(D, m, E, k)) == any(has_product(D, m, E, k, lambda x, y: Pair(x, y) in {z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in B}, r) for r in real) = L.prod_sets_in
    s2: (B in prod_sets(E, k, D, m)) == any(has_product(E, k, D, m, lambda y, x: Pair(y, x) in B, r) for r in real) = L.prod_sets_in
    c1: (B in {C for C in ppsets2 if {z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in C} in prod_sets(D, m, E, k)}) == ({z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in B} in prod_sets(D, m, E, k)) = L.member_collect
    d1: image_sets(Fn["('a, 'b) prod", "('b, 'a) prod"](lambda z: Pair(pair_snd(z), pair_fst(z))), prod_sets(D, m, E, k)) == {C for C in ppsets2 if {z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in C} in prod_sets(D, m, E, k)} = L.image_sets_def
    sets: (B in image_sets(Fn["('a, 'b) prod", "('b, 'a) prod"](lambda z: Pair(pair_snd(z), pair_fst(z))), prod_sets(D, m, E, k))) == (B in prod_sets(E, k, D, m)) = by(d1, c1, s1, s2, ex2)
    d2: image_measure(Fn["('a, 'b) prod", "('b, 'a) prod"](lambda z: Pair(pair_snd(z), pair_fst(z))), lambda S: prod_measure(D, m, E, k, S), B) == prod_measure(D, m, E, k, {z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in B}) = L.image_measure_def
    p1: prod_measure(D, m, E, k, {z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in B}) == The(lambda r: has_product(D, m, E, k, lambda x, y: Pair(x, y) in {z for z in pairs if Pair(pair_snd(z), pair_fst(z)) in B}, r)) = L.prod_measure_def
    p2: prod_measure(E, k, D, m, B) == The(lambda r: has_product(E, k, D, m, lambda y, x: Pair(y, x) in B, r)) = L.prod_measure_def
    meas: image_measure(Fn["('a, 'b) prod", "('b, 'a) prod"](lambda z: Pair(pair_snd(z), pair_fst(z))), lambda S: prod_measure(D, m, E, k, S), B) == prod_measure(E, k, D, m, B) = by(d2, p1, p2, Q)
    return L.conjI(sets, meas)


@theorem(theory="product_measures")
def product_integral_swap(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", F: "('a, 'b) prod ⇒ real", r: real):
    "The integral on the product does not change when the coordinates are exchanged."
    h, g, hF = given(is_measure(D, m), is_measure(E, k),
                     has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), F, r))
    show(has_lebesgue_integral(prod_sets(E, k, D, m), lambda S: prod_measure(E, k, D, m, S), lambda q: F(Pair(pair_snd(q), pair_fst(q))), r))
    hpm = L.is_measure_product(h, g)
    for B in ppsets2:
        t = L.product_image_swap(h, g, B=B)
        e1: (B in image_sets(Fn["('a, 'b) prod", "('b, 'a) prod"](lambda z: Pair(pair_snd(z), pair_fst(z))), prod_sets(D, m, E, k))) == (B in prod_sets(E, k, D, m)) = L.conjD1(t)
    for B in ppsets2:
        t = L.product_image_swap(h, g, B=B)
        e2: image_measure(Fn["('a, 'b) prod", "('b, 'a) prod"](lambda z: Pair(pair_snd(z), pair_fst(z))), lambda S: prod_measure(D, m, E, k, S), B) == prod_measure(E, k, D, m, B) = L.conjD2(t)
    se = L.set_equal_iff(A=image_sets(Fn["('a, 'b) prod", "('b, 'a) prod"](lambda z: Pair(pair_snd(z), pair_fst(z))), prod_sets(D, m, E, k)), B=prod_sets(E, k, D, m))
    sets: image_sets(Fn["('a, 'b) prod", "('b, 'a) prod"](lambda z: Pair(pair_snd(z), pair_fst(z))), prod_sets(D, m, E, k)) == prod_sets(E, k, D, m) = by(se, e1)
    meas: image_measure(Fn["('a, 'b) prod", "('b, 'a) prod"](lambda z: Pair(pair_snd(z), pair_fst(z))), lambda S: prod_measure(D, m, E, k, S)) == Fn["('b, 'a) prod set", real](lambda S: prod_measure(E, k, D, m, S)) = L.extension(e2)
    for z in pairs:
        s1: pair_snd(Pair(pair_snd(z), pair_fst(z))) == pair_fst(z) = L.pair_snd_def_1
        f1: pair_fst(Pair(pair_snd(z), pair_fst(z))) == pair_snd(z) = L.pair_fst_def_1
        pe: Pair(pair_fst(z), pair_snd(z)) == z = L.pair_eta
        back: F(Pair(pair_snd(Pair(pair_snd(z), pair_fst(z))), pair_fst(Pair(pair_snd(z), pair_fst(z))))) == F(z) = by(s1, f1, pe)
    fe: Fn["('a, 'b) prod", real](lambda z: F(Pair(pair_snd(Pair(pair_snd(z), pair_fst(z))), pair_fst(Pair(pair_snd(z), pair_fst(z)))))) == F = L.extension(back)
    li = L.lebesgue_integral_image(hpm, f=Fn["('a, 'b) prod", "('b, 'a) prod"](lambda z: Pair(pair_snd(z), pair_fst(z))), g=Fn["('b, 'a) prod", real](lambda q: F(Pair(pair_snd(q), pair_fst(q)))), r=r)
    j1: has_lebesgue_integral(image_sets(Fn["('a, 'b) prod", "('b, 'a) prod"](lambda z: Pair(pair_snd(z), pair_fst(z))), prod_sets(D, m, E, k)), image_measure(Fn["('a, 'b) prod", "('b, 'a) prod"](lambda z: Pair(pair_snd(z), pair_fst(z))), lambda S: prod_measure(D, m, E, k, S)), lambda q: F(Pair(pair_snd(q), pair_fst(q))), r) = by(li, fe, hF)
    return by(sets, meas, j1)


@theorem(theory="product_measures")
def product_fubini_swap(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", F: "('a, 'b) prod ⇒ real", r: real):
    "Fubini's theorem in both orders: both iterated integrals equal the integral on the product (Tao, Theorem 1.7.21)."
    h, g, sd, se, hF = given(is_measure(D, m), is_measure(E, k), sigma_finite(D), sigma_finite(E),
                             has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), F, r))
    show(any(any(has_lebesgue_integral(D, m, G, r) and has_lebesgue_integral(E, k, H, r)
                 and almost_everywhere(D, m, lambda x: has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x)))
                 and almost_everywhere(E, k, lambda y: has_lebesgue_integral(D, m, lambda x: F(Pair(x, y)), H(y))) for H in pfunsb) for G in pfuns))
    one = L.product_fubini(h, g, sd, se, hF)
    G, hG = choose(one)
    sw = L.product_integral_swap(h, g, hF)
    two = L.product_fubini(g, h, se, sd, sw, F=Fn["('b, 'a) prod", real](lambda q: F(Pair(pair_snd(q), pair_fst(q)))), r=r)
    H, hH = choose(two)
    g1: has_lebesgue_integral(D, m, G, r) = L.conjD1(hG)
    a1: almost_everywhere(D, m, lambda x: has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x))) = L.conjD2(hG)
    h1: has_lebesgue_integral(E, k, H, r) = L.conjD1(hH)
    a2x: almost_everywhere(E, k, lambda y: has_lebesgue_integral(D, m, lambda x: F(Pair(pair_snd(Pair(y, x)), pair_fst(Pair(y, x)))), H(y))) = L.conjD2(hH)
    for y in b:
        for x in a:
            s1: pair_snd(Pair(y, x)) == x = L.pair_snd_def_1
            f1: pair_fst(Pair(y, x)) == y = L.pair_fst_def_1
            e: F(Pair(pair_snd(Pair(y, x)), pair_fst(Pair(y, x)))) == F(Pair(x, y)) = by(s1, f1)
        fe: Fn[a, real](lambda x: F(Pair(pair_snd(Pair(y, x)), pair_fst(Pair(y, x))))) == Fn[a, real](lambda x: F(Pair(x, y))) = L.extension(e)
        if has_lebesgue_integral(D, m, lambda x: F(Pair(pair_snd(Pair(y, x)), pair_fst(Pair(y, x)))), H(y)):
            u: has_lebesgue_integral(D, m, lambda x: F(Pair(pair_snd(Pair(y, x)), pair_fst(Pair(y, x)))), H(y))
            v: has_lebesgue_integral(D, m, lambda x: F(Pair(x, y)), H(y)) = by(fe, u)
        imp: implies(has_lebesgue_integral(D, m, lambda x: F(Pair(pair_snd(Pair(y, x)), pair_fst(Pair(y, x)))), H(y)), has_lebesgue_integral(D, m, lambda x: F(Pair(x, y)), H(y))) = auto
    a2: almost_everywhere(E, k, lambda y: has_lebesgue_integral(D, m, lambda x: F(Pair(x, y)), H(y))) = L.ae_mono(a2x, imp)
    all4: has_lebesgue_integral(D, m, G, r) and has_lebesgue_integral(E, k, H, r) and almost_everywhere(D, m, lambda x: has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x))) and almost_everywhere(E, k, lambda y: has_lebesgue_integral(D, m, lambda x: F(Pair(x, y)), H(y))) = L.conjI(g1, L.conjI(h1, L.conjI(a1, a2)))
    w: any(has_lebesgue_integral(D, m, G, r) and has_lebesgue_integral(E, k, K, r) and almost_everywhere(D, m, lambda x: has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x))) and almost_everywhere(E, k, lambda y: has_lebesgue_integral(D, m, lambda x: F(Pair(x, y)), K(y))) for K in pfunsb) = by(all4, witness=lambda y: H(y))
    return by(w, witness=lambda x: G(x))


@theorem(theory="product_measures")
def product_divide(c: real, x: real, y: real):
    "Divide an inequality by a positive factor."
    c0, le = given(0 < c, c * x <= y)
    show(x <= 1 / c * y)
    ne: ~(c == 0) = linarith(c0)
    one: 1 / c * c == 1 = by(L.real_div_rmul, ne)
    cl: 0 <= c = linarith(c0)
    one0: 0 < real(1) = arith
    pos: 0 < 1 / c = L.real_lt_div(one0, c0)
    nn: 0 <= 1 / c = linarith(pos)
    mu: 1 / c * (c * x) <= 1 / c * y = L.real_le_lmul(nn, le)
    a1: 1 / c * (c * x) == (1 / c * c) * x = ring
    a2: (1 / c * c) * x == 1 * x = by(one)
    a3: 1 * x == x = L.real_mul_lid
    e: 1 / c * (c * x) == x = by(a1, a2, a3)
    return by(e, mu)


@theorem(theory="product_measures")
def product_level(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", F: "('a, 'b) prod ⇒ real", G: Fn[a, real], r: real, c: real):
    "A level set of a nonnegative function with a finite iterated integral has finite product measure."
    h, g, F0, c0, lv, hG, hae = given(is_measure(D, m), is_measure(E, k), all(0 <= F(z) for z in pairs), 0 < c,
                                      joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: c <= F(Pair(x, y))),
                                      has_lebesgue_integral(D, m, G, r),
                                      almost_everywhere(D, m, lambda x: has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x))))
    show({z for z in pairs if c <= F(z)} in prod_sets(D, m, E, k))

    def S(u: real):
        return {z for z in pairs if u <= F(z)}

    for x in a:
        for y in b:
            c1: (Pair(x, y) in S(c)) == (c <= F(Pair(x, y))) = L.member_collect
            c2: (c <= F(Pair(x, y))) == (Pair(x, y) in S(c)) = by(c1)
        rx: Fn[b, bool](lambda y: c <= F(Pair(x, y))) == Fn[b, bool](lambda y: Pair(x, y) in S(c)) = L.extension(c2)
    rr: Fn[a, b, bool](lambda x, y: c <= F(Pair(x, y))) == Fn[a, b, bool](lambda x, y: Pair(x, y) in S(c)) = L.extension(rx)
    j: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: Pair(x, y) in S(c)) = by(rr, lv)
    hc = L.lebesgue_integral_scale(hG, c=1 / c)
    for A in psetsa:
        for B in psetsb:
            for s in real:
                if A in D:
                    aa: A in D
                    if B in E:
                        bb: B in E
                        if has_lebesgue_integral(D, m, lambda x: k({y for y in b if Pair(x, y) in S(c)} & B) if x in A else 0, s):
                            ss: has_lebesgue_integral(D, m, lambda x: k({y for y in b if Pair(x, y) in S(c)} & B) if x in A else 0, s)
                            for x in a:
                                if has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x)):
                                    hx: has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x))
                                    for y in b:
                                        z0: 0 <= F(Pair(x, y)) = F0
                                        av: abs(F(Pair(x, y))) == F(Pair(x, y)) = by(L.real_abs_pos_eq, z0)
                                    fe: Fn[b, real](lambda y: abs(F(Pair(x, y)))) == Fn[b, real](lambda y: F(Pair(x, y))) = L.extension(av)
                                    as2: has_lebesgue_integral(E, k, lambda y: abs(F(Pair(x, y))), G(x)) = by(fe, hx)
                                    mk = L.markov_inequality(as2, c0, X=Fn[b, real](lambda y: F(Pair(x, y))), c=c, s=G(x))
                                    for y in b:
                                        z0: 0 <= F(Pair(x, y)) = F0
                                        av: abs(F(Pair(x, y))) == F(Pair(x, y)) = by(L.real_abs_pos_eq, z0)
                                        m9: (Pair(x, y) in S(c)) == (c <= F(Pair(x, y))) = L.member_collect
                                        p0: (c <= abs(F(Pair(x, y)))) == (Pair(x, y) in S(c)) = by(av, m9)
                                    pe: Pred[b](lambda y: c <= abs(F(Pair(x, y)))) == Pred[b](lambda y: Pair(x, y) in S(c)) = L.extension(p0)
                                    seq: {y for y in b if c <= abs(F(Pair(x, y)))} == {y for y in b if Pair(x, y) in S(c)} = by(pe)
                                    mk1: {y for y in b if c <= abs(F(Pair(x, y)))} in E = L.conjD1(mk)
                                    mk2: c * k({y for y in b if c <= abs(F(Pair(x, y)))}) <= G(x) = L.conjD2(mk)
                                    sl: {y for y in b if Pair(x, y) in S(c)} in E = by(seq, mk1)
                                    le1: c * k({y for y in b if Pair(x, y) in S(c)}) <= G(x) = by(seq, mk2)
                                    al: all(implies(H in E, {y for y in b if Pair(x, y) in S(c)} & H in E) for H in psetsb) = L.measure_measurable_in(L.product_slice_in(j, x=x))
                                    m1: {y for y in b if Pair(x, y) in S(c)} & B in E = by(al, bb)
                                    for y in b:
                                        i1: (y in {y for y in b if Pair(x, y) in S(c)} & B) == ((y in {y for y in b if Pair(x, y) in S(c)}) & (y in B)) = L.member_inter_iff
                                        i2: implies(y in {y for y in b if Pair(x, y) in S(c)} & B, y in {y for y in b if Pair(x, y) in S(c)}) = by(auto, i1)
                                    l1: k({y for y in b if Pair(x, y) in S(c)} & B) <= k({y for y in b if Pair(x, y) in S(c)}) = L.measure_mono(g, m1, sl, i2)
                                    n3: 0 <= k({y for y in b if Pair(x, y) in S(c)}) = L.measure_nonneg(g, sl)
                                    l2: k({y for y in b if Pair(x, y) in S(c)}) <= 1 / c * G(x) = L.product_divide(c0, le1)
                                    n4: 0 <= 1 / c * G(x) = linarith(n3, l2)
                                    if x in A:
                                        u: x in A
                                        e1: (k({y for y in b if Pair(x, y) in S(c)} & B) if x in A else 0) == k({y for y in b if Pair(x, y) in S(c)} & B) = L.if_P1(u)
                                        fin: (k({y for y in b if Pair(x, y) in S(c)} & B) if x in A else 0) <= 1 / c * G(x) = linarith(e1, l1, l2)
                                    else:
                                        u: ~(x in A)
                                        e1: (k({y for y in b if Pair(x, y) in S(c)} & B) if x in A else 0) == 0 = L.if_not_P1(u)
                                        fin: (k({y for y in b if Pair(x, y) in S(c)} & B) if x in A else 0) <= 1 / c * G(x) = linarith(e1, n4)
                                imq: implies(has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x)), (k({y for y in b if Pair(x, y) in S(c)} & B) if x in A else 0) <= 1 / c * G(x)) = auto
                            aele: almost_everywhere(D, m, lambda x: (k({y for y in b if Pair(x, y) in S(c)} & B) if x in A else 0) <= 1 / c * G(x)) = L.ae_mono(hae, imq)
                            fin2: s <= 1 / c * r = L.lebesgue_integral_ae_mono(ss, hc, aele)
    ub: all(implies(A in D, implies(B in E, implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if Pair(x, y) in S(c)} & B) if x in A else 0, s), s <= 1 / c * r))) for A in psetsa for B in psetsb for s in real) = auto
    pin = L.product_intro(h, g, j, ub)
    t, ht = choose(pin)
    hp0: has_product(D, m, E, k, lambda x, y: Pair(x, y) in S(c), t) = L.conjD1(ht)
    ex0: any(has_product(D, m, E, k, lambda x, y: Pair(x, y) in S(c), q) for q in real) = by(hp0, witness=t)
    res: S(c) in prod_sets(D, m, E, k) = by(L.prod_sets_in, ex0)
    return res


@theorem(theory="product_measures")
def product_tonelli_converse(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", F: "('a, 'b) prod ⇒ real", G: Fn[a, real], r: real):
    "Converse of Tonelli's theorem: a nonnegative function with measurable levels whose iterated integral is finite is integrable on the product (Tao, Corollary 1.7.19)."
    h, g, sd, se, F0, lv, hG, hae = given(is_measure(D, m), is_measure(E, k), sigma_finite(D), sigma_finite(E),
                                          all(0 <= F(z) for z in pairs),
                                          all(implies(0 < c, joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: c <= F(Pair(x, y)))) for c in real),
                                          has_lebesgue_integral(D, m, G, r),
                                          almost_everywhere(D, m, lambda x: has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x))))
    show(has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), F, r))
    hpm = L.is_measure_product(h, g)

    def d(n: nat):
        return power(real(1) / 2, n)

    def K(n: nat):
        return n * power(2, n)

    def S(n: nat, i: nat):
        return {z for z in pairs if real(i + 1) * power(real(1) / 2, n) <= F(z)}

    def mu(n: nat, i: nat):
        return prod_measure(D, m, E, k, {z for z in pairs if real(i + 1) * power(real(1) / 2, n) <= F(z)})

    def V(n: nat, t: real):
        return psum(lambda i: power(real(1) / 2, n) if real(i + 1) * power(real(1) / 2, n) <= t else 0, n * power(2, n))

    for n in nat:
        for i in nat:
            dpos: 0 < d(n) = L.conjD1(L.cond_geo(n))
            ip: 0 < real(i + 1) = arith
            cpos: 0 < real(i + 1) * d(n) = L.real_lt_mul(ip, dpos)
            j0: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: real(i + 1) * d(n) <= F(Pair(x, y))) = by(lv, cpos)
            hsm: S(n, i) in prod_sets(D, m, E, k) = L.product_level(h, g, F0, cpos, j0, hG, hae, F=F, G=G, r=r, c=real(i + 1) * d(n))
            hp: has_product(D, m, E, k, lambda x, y: Pair(x, y) in S(n, i), mu(n, i)) = L.prod_measure_has(hsm)
            ts = L.product_tonelli_slices(h, g, sd, se, hp)
            W, hW = choose(ts)
            ex: any(has_lebesgue_integral(D, m, Q, mu(n, i)) and almost_everywhere(D, m, lambda x: ({y for y in b if Pair(x, y) in S(n, i)} in E) and (k({y for y in b if Pair(x, y) in S(n, i)}) == Q(x))) for Q in pfuns) = by(hW, witness=lambda x: W(x))
            hpp: has_product(D, m, E, k, lambda x, y: Pair(x, y) in S(n, i), mu(n, i)) = hp
    for n in nat:
        for i in nat:
            ex2: any(has_lebesgue_integral(D, m, Q, mu(n, i)) and almost_everywhere(D, m, lambda x: ({y for y in b if Pair(x, y) in S(n, i)} in E) and (k({y for y in b if Pair(x, y) in S(n, i)}) == Q(x))) for Q in pfuns) = ex
        sk: any(all(has_lebesgue_integral(D, m, W(i), mu(n, i)) and almost_everywhere(D, m, lambda x: ({y for y in b if Pair(x, y) in S(n, i)} in E) and (k({y for y in b if Pair(x, y) in S(n, i)}) == W(i)(x))) for i in nat) for W in pfunseqs) = by(L.skolem_thm, ex2)
    sk2: any(all(all(has_lebesgue_integral(D, m, W(n)(i), mu(n, i)) and almost_everywhere(D, m, lambda x: ({y for y in b if Pair(x, y) in S(n, i)} in E) and (k({y for y in b if Pair(x, y) in S(n, i)}) == W(n)(i)(x))) for i in nat) for n in nat) for W in pfunseqs2) = by(L.skolem_thm, sk)
    GG, hG = choose(sk2)

    def gs(n: nat, x: a):
        return psum(lambda i: power(real(1) / 2, n) * GG(n)(i)(x), n * power(2, n))

    def P(n: nat):
        return psum(lambda i: power(real(1) / 2, n) * prod_measure(D, m, E, k, {z for z in pairs if real(i + 1) * power(real(1) / 2, n) <= F(z)}), n * power(2, n))

    for n in nat:
        for z in pairs:
            z0: 0 <= F(z) = F0
            al = L.conjD1(L.product_dyadic(z0))
            q: (0 <= V(n, F(z))) and (V(n, F(z)) <= F(z)) and (V(n, F(z)) <= V(Suc(n), F(z))) = al
            q0: 0 <= V(n, F(z)) = L.conjD1(q)
            q1: V(n, F(z)) <= F(z) = L.conjD1(L.conjD2(q))
            q2: V(n, F(z)) <= V(Suc(n), F(z)) = L.conjD2(L.conjD2(q))
    for n in nat:
        dpos: 0 < d(n) = L.conjD1(L.cond_geo(n))
        d0: 0 <= d(n) = linarith(dpos)
        for i in nat:
            dp: 0 < d(n) = L.conjD1(L.cond_geo(n))
            ip: 0 < real(i + 1) = arith
            cpos: 0 < real(i + 1) * d(n) = L.real_lt_mul(ip, dp)
            j0: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: real(i + 1) * d(n) <= F(Pair(x, y))) = by(lv, cpos)
            sm: S(n, i) in prod_sets(D, m, E, k) = L.product_level(h, g, F0, cpos, j0, hG, hae, F=F, G=G, r=r, c=real(i + 1) * d(n))
            for z in pairs:
                c3: (z in S(n, i)) == (real(i + 1) * d(n) <= F(z)) = L.member_collect
                ite: (d(n) if z in S(n, i) else 0) == (d(n) if real(i + 1) * d(n) <= F(z) else 0) = by(c3)
            ind = L.lebesgue_integral_indicator(hpm, sm, d0)
            fe: Fn["('a, 'b) prod", real](lambda z: d(n) if z in S(n, i) else 0) == Fn["('a, 'b) prod", real](lambda z: d(n) if real(i + 1) * d(n) <= F(z) else 0) = L.extension(ite)
            xi: has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), lambda z: d(n) if real(i + 1) * d(n) <= F(z) else 0, d(n) * mu(n, i)) = by(fe, ind)
        xp: has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), lambda z: V(n, F(z)), P(n)) = L.ae_psum_integral(hpm, xi, k=K(n))
    def good(n: nat, i: nat, x: a):
        return ({y for y in b if Pair(x, y) in S(n, i)} in E) and (k({y for y in b if Pair(x, y) in S(n, i)}) == GG(n)(i)(x))

    for n in nat:
        for i in nat:
            gi: almost_everywhere(D, m, lambda x: good(n, i, x)) = L.conjD2(hG)
        gn: almost_everywhere(D, m, lambda x: all(good(n, i, x) for i in nat)) = L.ae_countable(h, gi)
    gall: almost_everywhere(D, m, lambda x: all(all(good(n, i, x) for i in nat) for n in nat)) = L.ae_countable(h, gn)
    for n in nat:
        for i in nat:
            gh: has_lebesgue_integral(D, m, GG(n)(i), mu(n, i)) = L.conjD1(hG)
            yi: has_lebesgue_integral(D, m, lambda x: d(n) * GG(n)(i)(x), d(n) * mu(n, i)) = L.lebesgue_integral_scale(gh, c=d(n))
        gp: has_lebesgue_integral(D, m, lambda x: gs(n, x), P(n)) = L.ae_psum_integral(h, yi, k=K(n))
    for x in a:
        if all(all(good(n, i, x) for i in nat) for n in nat) and has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x)):
            qq: all(all(good(n, i, x) for i in nat) for n in nat) and has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x))
            hx = L.conjD1(qq)
            fx: has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x)) = L.conjD2(qq)
            for n in nat:
                dpos: 0 < d(n) = L.conjD1(L.cond_geo(n))
                d0: 0 <= d(n) = linarith(dpos)
                for i in nat:
                    gd: good(n, i, x) = hx
                    sl: {y for y in b if Pair(x, y) in S(n, i)} in E = L.conjD1(gd)
                    kk: k({y for y in b if Pair(x, y) in S(n, i)}) == GG(n)(i)(x) = L.conjD2(gd)
                    ind = L.lebesgue_integral_indicator(g, sl, d0)
                    for y in b:
                        c1: (y in {y for y in b if Pair(x, y) in S(n, i)}) == (Pair(x, y) in S(n, i)) = L.member_collect
                        c2: (Pair(x, y) in S(n, i)) == (real(i + 1) * d(n) <= F(Pair(x, y))) = L.member_collect
                        ite: (d(n) if y in {y for y in b if Pair(x, y) in S(n, i)} else 0) == (d(n) if real(i + 1) * d(n) <= F(Pair(x, y)) else 0) = by(c1, c2)
                    fe: Fn[b, real](lambda y: d(n) if y in {y for y in b if Pair(x, y) in S(n, i)} else 0) == Fn[b, real](lambda y: d(n) if real(i + 1) * d(n) <= F(Pair(x, y)) else 0) = L.extension(ite)
                    xs: has_lebesgue_integral(E, k, lambda y: d(n) if real(i + 1) * d(n) <= F(Pair(x, y)) else 0, d(n) * GG(n)(i)(x)) = by(fe, kk, ind)
                xq: has_lebesgue_integral(E, k, lambda y: V(n, F(Pair(x, y))), gs(n, x)) = L.ae_psum_integral(g, xs, k=K(n))
            for n in nat:
                for y in b:
                    py: V(n, F(Pair(x, y))) <= F(Pair(x, y)) = q1
                xn: has_lebesgue_integral(E, k, lambda y: V(n, F(Pair(x, y))), gs(n, x)) = xq
                bd: gs(n, x) <= G(x) = L.lebesgue_integral_mono(xn, fx, py)
        imr: implies(all(all(good(n, i, x) for i in nat) for n in nat) and has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x)), all(gs(n, x) <= G(x) for n in nat)) = auto
    both = L.ae_and(h, gall, hae)
    below: almost_everywhere(D, m, lambda x: all(gs(n, x) <= G(x) for n in nat)) = L.ae_mono(both, imr)
    for n in nat:
        for x in a:
            im2: implies(all(gs(q, x) <= G(x) for q in nat), gs(n, x) <= G(x)) = auto
        bn: almost_everywhere(D, m, lambda x: gs(n, x) <= G(x)) = L.ae_mono(below, im2)
        gn2: has_lebesgue_integral(D, m, lambda x: gs(n, x), P(n)) = gp
        le: P(n) <= r = L.lebesgue_integral_ae_mono(gn2, hG, bn)
    for n in nat:
        for z in pairs:
            qz: V(n, F(z)) <= V(Suc(n), F(z)) = q2
        x1: has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), lambda z: V(n, F(z)), P(n)) = xp
        x2: has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), lambda z: V(Suc(n), F(z)), P(Suc(n))) = xp
        inc: P(n) <= P(Suc(n)) = L.lebesgue_integral_mono(x1, x2, qz)
    il = L.seq_lim_increasing(inc, le)
    l, hl = choose(il)
    Pl: seq_lim(lambda n: P(n), l) = L.conjD1(hl)
    for z in pairs:
        z0: 0 <= F(z) = F0
        lm: seq_lim(lambda n: V(n, F(z)), F(z)) = L.conjD2(L.product_dyadic(z0))
    for n in nat:
        for z in pairs:
            nn: 0 <= V(n, F(z)) = q0
    for n in nat:
        for z in pairs:
            up: V(n, F(z)) <= V(Suc(n), F(z)) = q2
    hFl: has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), F, l) = L.lebesgue_integral_monotone_pos(xp, nn, up, lm, Pl)
    fw = L.product_tonelli(h, g, sd, se, F0, hFl)
    H, hH = choose(fw)
    hi: has_lebesgue_integral(D, m, H, l) = L.conjD1(hH)
    haH: almost_everywhere(D, m, lambda x: has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), H(x))) = L.conjD2(hH)
    two = L.ae_and(h, hae, haH)
    for x in a:
        if has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x)) and has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), H(x)):
            q: has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x)) and has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), H(x))
            u: G(x) == H(x) = L.lebesgue_integral_unique(L.conjD1(q), L.conjD2(q))
            le1: G(x) <= H(x) = linarith(u)
        e1: implies(has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x)) and has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), H(x)), G(x) <= H(x)) = auto
    for x in a:
        if has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x)) and has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), H(x)):
            q: has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x)) and has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), H(x))
            u: G(x) == H(x) = L.lebesgue_integral_unique(L.conjD1(q), L.conjD2(q))
            le2: H(x) <= G(x) = linarith(u)
        e2: implies(has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), G(x)) and has_lebesgue_integral(E, k, lambda y: F(Pair(x, y)), H(x)), H(x) <= G(x)) = auto
    g1: almost_everywhere(D, m, lambda x: G(x) <= H(x)) = L.ae_mono(two, e1)
    g2: almost_everywhere(D, m, lambda x: H(x) <= G(x)) = L.ae_mono(two, e2)
    rl: r <= l = L.lebesgue_integral_ae_mono(hG, hi, g1)
    lr: l <= r = L.lebesgue_integral_ae_mono(hi, hG, g2)
    eq: l == r = linarith(rl, lr)
    return by(eq, hFl)


@theorem(theory="product_measures")
def product_integrable(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", F: "('a, 'b) prod ⇒ real", G: Fn[a, real], r: real):
    "A measurable function whose absolute value has a finite iterated integral is integrable on the product."
    h, g, sd, se, lp, ln, hG, hae = given(is_measure(D, m), is_measure(E, k), sigma_finite(D), sigma_finite(E),
                                          all(joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: c <= F(Pair(x, y))) for c in real),
                                          all(joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: c <= -(F(Pair(x, y)))) for c in real),
                                          has_lebesgue_integral(D, m, G, r),
                                          almost_everywhere(D, m, lambda x: has_lebesgue_integral(E, k, lambda y: abs(F(Pair(x, y))), G(x))))
    show(any(has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), F, s) for s in real))
    hpm = L.is_measure_product(h, g)
    for c in real:
        if 0 < c:
            c0: 0 < c
            j1: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: c <= F(Pair(x, y))) = lp
            j2: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: c <= -(F(Pair(x, y)))) = ln
            jo = L.product_joint_or(j1, j2)
            for x in a:
                for y in b:
                    e: ((c <= F(Pair(x, y))) or (c <= -(F(Pair(x, y))))) == (c <= abs(F(Pair(x, y)))) = arith
                rx: Fn[b, bool](lambda y: (c <= F(Pair(x, y))) or (c <= -(F(Pair(x, y))))) == Fn[b, bool](lambda y: c <= abs(F(Pair(x, y)))) = L.extension(e)
            rr: Fn[a, b, bool](lambda x, y: (c <= F(Pair(x, y))) or (c <= -(F(Pair(x, y))))) == Fn[a, b, bool](lambda x, y: c <= abs(F(Pair(x, y)))) = L.extension(rx)
            ja: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: c <= abs(F(Pair(x, y)))) = by(rr, jo)
        imp: implies(0 < c, joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: c <= abs(F(Pair(x, y))))) = auto
    for z in pairs:
        a0: 0 <= abs(F(z)) = arith
    hA: has_lebesgue_integral(prod_sets(D, m, E, k), lambda S: prod_measure(D, m, E, k, S), lambda z: abs(F(z)), r) = L.product_tonelli_converse(h, g, sd, se, a0, imp, hG, hae, F=Fn["('a, 'b) prod", real](lambda z: abs(F(z))), G=G, r=r)
    for c in real:
        for x in a:
            for y in b:
                m1: (Pair(x, y) in {z for z in pairs if F(z) <= c}) == (F(Pair(x, y)) <= c) = L.member_collect
                m2: (-c <= -(F(Pair(x, y)))) == (F(Pair(x, y)) <= c) = arith
                e: (-c <= -(F(Pair(x, y)))) == (Pair(x, y) in {z for z in pairs if F(z) <= c}) = by(m1, m2)
            rx: Fn[b, bool](lambda y: -c <= -(F(Pair(x, y)))) == Fn[b, bool](lambda y: Pair(x, y) in {z for z in pairs if F(z) <= c}) = L.extension(e)
        rr: Fn[a, b, bool](lambda x, y: -c <= -(F(Pair(x, y)))) == Fn[a, b, bool](lambda x, y: Pair(x, y) in {z for z in pairs if F(z) <= c}) = L.extension(rx)
        j1: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: -c <= -(F(Pair(x, y)))) = ln
        j: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: Pair(x, y) in {z for z in pairs if F(z) <= c}) = by(rr, j1)
        ms: {z for z in pairs if F(z) <= c} in measurable_sets(prod_sets(D, m, E, k)) = L.product_measurable(h, g, j)
    rv: random_var(measurable_sets(prod_sets(D, m, E, k)), F) = by(L.random_var_def, ms)
    for z in pairs:
        lo: -(abs(F(z))) <= F(z) = arith
    for z in pairs:
        up: F(z) <= abs(F(z)) = arith
    dm = L.lebesgue_integral_dominated(hA, rv, lo, up)
    return dm
