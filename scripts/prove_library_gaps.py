#!/usr/bin/env python
"""Write kernel-checked proofs for a few library theorems that had none, and add new ones.

``mp_arith`` and ``real_linarith`` cite these theorems of ``logic`` and ``real``.  They
were stored without a proof, with a ``sorry``, or with a ``z3`` step.  This script proves
each of them from theorems that precede it in its theory file, checks the exported proof
exactly as the library loader will (re-parsed, ``no_gaps=True``, no macro evaluated on
trust) and stores it in the JSON. The ``limits`` theorems (``has_limit_unique``, on which
pyproof registers ``limit(...) == l``) are proved the same way.

The real lemmas are reduced to the ordered-field axioms that ``real.json`` states as
HOL Light does (``real_add_comm``, ``real_le_total``, ``real_le_trans``,
``real_le_ladd_imp`` ...) and to the definition of ``<`` as ``¬(y ≤ x)``. Those axioms
stay as they are: nothing in the file is more basic.

Usage, from the repository root::

    python scripts/prove_library_gaps.py [--check] [--theory THEORY ...]

``--check`` builds and checks every proof but leaves the files untouched.

Theorems listed in ``NEW`` are not in the library yet. The script inserts each after the
theorem it names, then proves it like the others, so a later theorem may cite it.
A module in ``scripts/library_pyproofs`` can also list its own helpers in a module-level
``NEW = [(anchor, item), ...]``; they are added to ``NEW`` here.
"""

from __future__ import annotations

import argparse
import copy
import json
import sys
from pathlib import Path
from typing import Callable, Dict, List, Tuple

_REPO_ROOT = Path(__file__).resolve().parents[1]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from holpy._paths import library_dir  # noqa: E402
from holpy.kernel import theory  # noqa: E402
from holpy.kernel.proofterm import ProofTerm  # noqa: E402
from holpy.kernel.report import ProofReport  # noqa: E402
from holpy.kernel.term import Not, Term, Var, false  # noqa: E402
from holpy.kernel.type import NatType  # noqa: E402
from holpy.logic import basic, context  # noqa: E402
from holpy.logic.conv import arg_conv, beta_norm_conv, rewr_conv, then_conv, top_conv, \
    top_sweep_conv  # noqa: E402
from holpy.logic.logic import apply_theorem  # noqa: E402
from holpy.proofs import write_theory  # noqa: E402
from holpy.pyproof.compress import compress  # noqa: E402
from holpy.server import items, server  # noqa: E402
from holpy.syntax import parser, printer  # noqa: E402
from holpy.syntax.settings import global_setting  # noqa: E402


def T(s: str) -> Term:
    """Parse a term in the current context."""
    return parser.parse_term(s)


def imp(A: Term, f: Callable[[ProofTerm], ProofTerm]) -> ProofTerm:
    """``A ⟶ C`` from a function that proves ``C`` given ``A``."""
    return f(ProofTerm.assume(A)).implies_intr(A)


def iff(P: Term, Q: Term, fwd, bwd) -> ProofTerm:
    """``P ⟷ Q`` from proofs of the two directions."""
    return apply_theorem("iffI", imp(P, fwd), imp(Q, bwd))


def cases(P: Term, C: Term, pos, neg) -> ProofTerm:
    """``C`` by cases on ``P`` (``classical`` and ``disjE``)."""
    em = apply_theorem("classical", inst=_inst(A=P))
    return apply_theorem("disjE", em, imp(P, pos), imp(Not(P), neg), concl=C)


def disj_elim(pt: ProofTerm, C: Term, left, right) -> ProofTerm:
    """``C`` from ``A ∨ B`` and the two branches."""
    A, B = pt.prop.arg1, pt.prop.arg
    return apply_theorem("disjE", pt, imp(A, left), imp(B, right), concl=C)


def neg_intro(A: Term, f) -> ProofTerm:
    """``¬A`` from a function that derives ``false`` given ``A``."""
    return apply_theorem("negI", imp(A, f))


def absurd(pt_not: ProofTerm, pt: ProofTerm, C: Term) -> ProofTerm:
    """``C`` from ``¬A`` and ``A``."""
    return apply_theorem("falseE", apply_theorem("negE", pt_not, pt), concl=C)


def _inst(**kw: Term):
    from holpy.kernel.term import Inst

    return Inst(**kw)


# The proofs of NEW theorems cite library theorems only through macros (apply_theorem_for,
# rewrite_goal, rewrite_fact), never through a bare ``theorem`` line: such a line states a
# schematic theorem, and holpy.proofs.levels cannot re-parse that statement once it fills in
# the ``th`` of every line.


def rewrite_fact(name: str, pt: ProofTerm) -> ProofTerm:
    """``pt`` rewritten with the equation ``name`` (stored as one ``rewrite_fact`` line)."""
    return ProofTerm("rewrite_fact", name, [pt])


def by_rewrite_goal(goal: Term, names: list, close: Callable[[Term], ProofTerm] = None) -> ProofTerm:
    """``goal``, rewritten with each equation of ``names`` in turn.

    The goal that is left is proved by ``close``; it may be omitted when the last rewrite
    leaves a reflexive equation, which ``rewrite_goal`` closes itself.
    """
    goals = [goal]
    for name in names:
        cv = then_conv(top_sweep_conv(rewr_conv(name)), beta_norm_conv())
        goals.append(cv.eval(goals[-1]).prop.rhs)
    last = goals[-1]
    reflexive = last.is_equals() and last.lhs == last.rhs
    prevs = [] if reflexive else [close(last)]
    for name, g in zip(reversed(names), reversed(goals[:-1])):
        pt = ProofTerm("rewrite_goal", (name, g), prevs)
        prevs = [pt]
    return prevs[0]


def by_rewriting(goal: Term, cvs: list, prove) -> ProofTerm:
    """Prove ``goal`` by rewriting it with ``cvs`` and proving the result."""
    eq = ProofTerm.reflexive(goal)
    for cv in cvs:
        eq = eq.transitive(cv.get_proof_term(eq.prop.rhs))
    return eq.symmetric().equal_elim(prove(eq.prop.rhs))


# --- logic -------------------------------------------------------------------------


def conj_true_left() -> ProofTerm:
    P = T("P")
    return iff(T("true ∧ P"), P, lambda h: apply_theorem("conjD2", h), lambda h: apply_theorem("conjI", apply_theorem("trueI"), h))


def conj_true_right() -> ProofTerm:
    P = T("P")
    return iff(T("P ∧ true"), P, lambda h: apply_theorem("conjD1", h), lambda h: apply_theorem("conjI", h, apply_theorem("trueI")))


def disj_true_left() -> ProofTerm:
    return iff(
        T("true ∨ P"),
        T("true"),
        lambda h: apply_theorem("trueI"),
        lambda h: apply_theorem("disjI1", h, concl=T("true ∨ P")),
    )


def imp_disj_eq() -> ProofTerm:
    return apply_theorem("disj_conv_imp", inst=_inst(A=T("A"), B=T("B"))).symmetric()


def de_morgan_thm1() -> ProofTerm:
    A, B, AB, C = T("A"), T("B"), T("A ∧ B"), T("¬A ∨ ¬B")

    def fwd(h):
        return cases(
            A,
            C,
            lambda a: cases(
                B,
                C,
                lambda b: absurd(h, apply_theorem("conjI", a, b), C),
                lambda nb: apply_theorem("disjI2", nb, concl=C),
            ),
            lambda na: apply_theorem("disjI1", na, concl=C),
        )

    def bwd(h):
        return neg_intro(
            AB,
            lambda ab: disj_elim(
                h,
                false,
                lambda na: apply_theorem("negE", na, apply_theorem("conjD1", ab)),
                lambda nb: apply_theorem("negE", nb, apply_theorem("conjD2", ab)),
            ),
        )

    return iff(Not(AB), C, fwd, bwd)


def de_morgan_thm2() -> ProofTerm:
    A, B, AB = T("A"), T("B"), T("A ∨ B")

    def fwd(h):
        na = neg_intro(A, lambda a: apply_theorem("negE", h, apply_theorem("disjI1", a, concl=AB)))
        nb = neg_intro(B, lambda b: apply_theorem("negE", h, apply_theorem("disjI2", b, concl=AB)))
        return apply_theorem("conjI", na, nb)

    def bwd(h):
        return neg_intro(
            AB,
            lambda ab: disj_elim(
                ab,
                false,
                lambda a: apply_theorem("negE", apply_theorem("conjD1", h), a),
                lambda b: apply_theorem("negE", apply_theorem("conjD2", h), b),
            ),
        )

    return iff(Not(AB), T("¬A ∧ ¬B"), fwd, bwd)


# --- real: max and min ---------------------------------------------------------------


def _unfold(name: str, cond: ProofTerm) -> list:
    """Conversions that unfold ``max``/``min`` and decide the ``if`` with ``cond``."""
    rule = "if_not_P" if cond.prop.is_not() else "if_P"
    return [top_conv(rewr_conv(name + "_def")), top_conv(rewr_conv(rule, conds=[cond]))]


def _le_total(a: str, b: str) -> ProofTerm:
    return apply_theorem("real_le_total", inst=_inst(x=T(a), y=T(b)))


def _yx_of_not_xy(nxy: ProofTerm) -> ProofTerm:
    """``y ≤ x`` from ``¬(x ≤ y)``."""
    goal = T("y ≤ x")
    return disj_elim(_le_total("x", "y"), goal, lambda xy: absurd(nxy, xy, goal), lambda yx: yx)


def _trans(p: ProofTerm, q: ProofTerm) -> ProofTerm:
    return apply_theorem("real_le_trans", p, q)


def real_le_max() -> ProofTerm:
    goal, xy = T("z ≤ max x y ⟷ z ≤ x ∨ z ≤ y"), T("x ≤ y")
    zx, zy, D = T("z ≤ x"), T("z ≤ y"), T("z ≤ x ∨ z ≤ y")

    def pos(c):  # max x y = y
        return by_rewriting(goal, _unfold("max", c), lambda g: iff(
            zy, D, lambda h: apply_theorem("disjI2", h, concl=D),
            lambda h: disj_elim(h, zy, lambda a: _trans(a, c), lambda b: b)))

    def neg(c):  # max x y = x
        return by_rewriting(goal, _unfold("max", c), lambda g: iff(
            zx, D, lambda h: apply_theorem("disjI1", h, concl=D),
            lambda h: disj_elim(h, zx, lambda a: a, lambda b: _trans(b, _yx_of_not_xy(c)))))

    return cases(xy, goal, pos, neg)


def real_le_min() -> ProofTerm:
    goal, xy = T("z ≤ min x y ⟷ z ≤ x ∧ z ≤ y"), T("x ≤ y")
    zx, zy, C = T("z ≤ x"), T("z ≤ y"), T("z ≤ x ∧ z ≤ y")

    def pos(c):  # min x y = x
        return by_rewriting(goal, _unfold("min", c), lambda g: iff(
            zx, C, lambda h: apply_theorem("conjI", h, _trans(h, c)),
            lambda h: apply_theorem("conjD1", h)))

    def neg(c):  # min x y = y
        return by_rewriting(goal, _unfold("min", c), lambda g: iff(
            zy, C, lambda h: apply_theorem("conjI", _trans(h, _yx_of_not_xy(c)), h),
            lambda h: apply_theorem("conjD2", h)))

    return cases(xy, goal, pos, neg)


def real_min_le() -> ProofTerm:
    goal, xy = T("min x y ≤ z ⟷ x ≤ z ∨ y ≤ z"), T("x ≤ y")
    xz, yz, D = T("x ≤ z"), T("y ≤ z"), T("x ≤ z ∨ y ≤ z")

    def pos(c):  # min x y = x
        return by_rewriting(goal, _unfold("min", c), lambda g: iff(
            xz, D, lambda h: apply_theorem("disjI1", h, concl=D),
            lambda h: disj_elim(h, xz, lambda a: a, lambda b: _trans(c, b))))

    def neg(c):  # min x y = y
        return by_rewriting(goal, _unfold("min", c), lambda g: iff(
            yz, D, lambda h: apply_theorem("disjI2", h, concl=D),
            lambda h: disj_elim(h, yz, lambda a: _trans(_yx_of_not_xy(c), a), lambda b: b)))

    return cases(xy, goal, pos, neg)


def real_max_eq_left() -> ProofTerm:
    def body(h):  # h: x > y
        yx = h.on_prop(rewr_conv("greater_def"))  # y < x
        nxy = neg_intro(T("x ≤ y"), lambda xy: apply_theorem(
            "negE", apply_theorem("real_lte_antisym", inst=_inst(x=T("y"), y=T("x"))), apply_theorem("conjI", yx, xy)))
        return by_rewriting(T("max x y = x"), _unfold("max", nxy), lambda g: ProofTerm.reflexive(T("x")))

    return imp(T("x > y"), body)


def real_less_max() -> ProofTerm:
    goal = T("x ≤ max x y")
    refl = apply_theorem("real_le_refl", inst=_inst(x=T("x")))
    return cases(T("x ≤ y"), goal,
                 lambda c: by_rewriting(goal, _unfold("max", c), lambda g: c),
                 lambda c: by_rewriting(goal, _unfold("max", c), lambda g: refl))


def real_greater_min() -> ProofTerm:
    goal = T("x ≥ min x y")
    ge = top_conv(rewr_conv("greater_eq_def"))
    refl = apply_theorem("real_le_refl", inst=_inst(x=T("x")))
    return cases(T("x ≤ y"), goal,
                 lambda c: by_rewriting(goal, [ge] + _unfold("min", c), lambda g: refl),
                 lambda c: by_rewriting(goal, [ge] + _unfold("min", c), lambda g: _yx_of_not_xy(c)))


# --- real: order and arithmetic lemmas derived from the field and order axioms ------------
#
# ``real.json`` states the axioms of an ordered field as HOL Light does (``real_add_comm``,
# ``real_le_total``, ``real_le_ladd_imp`` ...) and defines ``x < y`` as ``¬(y ≤ x)``. The
# lemmas below follow from those; each proof uses only items that precede the lemma.


def _less_def() -> list:
    return [top_conv(rewr_conv("real_less_def"))]


def _cong2(op_pt: ProofTerm, e1: ProofTerm, e2: ProofTerm) -> ProofTerm:
    return op_pt.combination(e1).combination(e2)


def _comm(a: Term, b: Term) -> ProofTerm:
    return apply_theorem("real_add_comm", inst=_inst(x=a, y=b))


def _le_rhs(pt: ProofTerm, eq: ProofTerm) -> ProofTerm:
    """``a ≤ c`` from ``a ≤ b`` and ``b = c``."""
    return ProofTerm.reflexive(pt.prop.fun).combination(eq).equal_elim(pt)


def _ladd(x: Term, pt: ProofTerm) -> ProofTerm:
    """``x + y ≤ x + z`` from ``y ≤ z``."""
    return apply_theorem("real_le_ladd_imp", pt, inst=_inst(x=x))


def _radd(pt: ProofTerm, z: Term) -> ProofTerm:
    """``w + z ≤ x + z`` from ``w ≤ x``."""
    w, x = pt.prop.arg1, pt.prop.arg
    step = _ladd(z, pt)  # z + w ≤ z + x
    return _cong2(ProofTerm.reflexive(step.prop.head), _comm(z, w), _comm(z, x)).equal_elim(step)


def _le_add2(a: ProofTerm, b: ProofTerm) -> ProofTerm:
    """``w + y ≤ x + z`` from ``w ≤ x`` and ``y ≤ z``."""
    w, z = a.prop.arg1, b.prop.arg
    return _trans(_ladd(w, b), _radd(a, z))


def _antisym(p: ProofTerm, q: ProofTerm) -> ProofTerm:
    """``a = b`` from ``a ≤ b`` and ``b ≤ a``."""
    a, b = p.prop.arg1, p.prop.arg
    return apply_theorem("real_le_antisym", inst=_inst(x=a, y=b)).equal_elim(apply_theorem("conjI", p, q))


def _lt_parts(pt: ProofTerm):
    """``a ≤ b`` and ``¬(a = b)`` from ``a < b``."""
    both = pt.on_prop(rewr_conv("real_lt_le"))
    return apply_theorem("conjD1", both), apply_theorem("conjD2", both)


def _lt_from(le: ProofTerm, f) -> ProofTerm:
    """``a < b`` from ``a ≤ b`` and a function deriving ``false`` from ``a = b``."""
    a, b = le.prop.arg1, le.prop.arg
    from holpy.kernel.term import Eq

    both = apply_theorem("conjI", le, neg_intro(Eq(a, b), f))
    return both.on_prop(rewr_conv("real_lt_le", sym=True))


def _strict_right(a: ProofTerm, b: ProofTerm, nyz: ProofTerm) -> ProofTerm:
    """``w + y < x + z`` from ``w ≤ x``, ``y ≤ z`` and ``¬(y = z)``."""
    w, y, z = a.prop.arg1, b.prop.arg1, b.prop.arg
    low, high = _ladd(w, b), _radd(a, z)  # w + y ≤ w + z, w + z ≤ x + z

    def contra(e):  # e: w + y = x + z
        mid = _antisym(low, _le_rhs(high, e.symmetric()))  # w + y = w + z
        yz = apply_theorem("real_eq_add_lcancel", inst=_inst(x=w, y=y, z=z)).equal_elim(mid)
        return apply_theorem("negE", nyz, yz)

    return _lt_from(_trans(low, high), contra)


def _strict_left(a: ProofTerm, b: ProofTerm, nwx: ProofTerm) -> ProofTerm:
    """``w + y < x + z`` from ``w ≤ x``, ``y ≤ z`` and ``¬(w = x)``."""
    w, x, y = a.prop.arg1, a.prop.arg, b.prop.arg1
    low, high = _radd(a, y), _ladd(x, b)  # w + y ≤ x + y, x + y ≤ x + z

    def contra(e):  # e: w + y = x + z
        mid = _antisym(low, _le_rhs(high, e.symmetric()))  # w + y = x + y
        wx = apply_theorem("real_eq_add_rcancel", inst=_inst(x=w, y=x, z=y)).equal_elim(mid)
        return apply_theorem("negE", nwx, wx)

    return _lt_from(_trans(low, high), contra)


def real_lt_le() -> ProofTerm:
    goal, xy, yx = T("x < y ⟷ x ≤ y ∧ ¬(x = y)"), T("x ≤ y"), T("y ≤ x")

    def prove(g):
        def fwd(n):  # ¬(y ≤ x)
            le = disj_elim(_le_total("x", "y"), xy, lambda a: a, lambda b: absurd(n, b, xy))
            refl_y = apply_theorem("real_le_refl", inst=_inst(x=T("y")))
            ne = neg_intro(T("x = y"), lambda e: apply_theorem("negE", n, _le_rhs(refl_y, e.symmetric())))
            return apply_theorem("conjI", le, ne)

        def bwd(h):
            le, ne = apply_theorem("conjD1", h), apply_theorem("conjD2", h)
            return neg_intro(yx, lambda b: apply_theorem("negE", ne, _antisym(le, b)))

        return iff(Not(yx), T("x ≤ y ∧ ¬(x = y)"), fwd, bwd)

    return by_rewriting(goal, _less_def(), prove)


def real_not_lt() -> ProofTerm:
    return by_rewriting(T("¬(x < y) ⟷ y ≤ x"), _less_def(),
                        lambda g: apply_theorem("double_neg", inst=_inst(A=T("y ≤ x"))))


def real_not_leq() -> ProofTerm:
    return by_rewriting(T("¬(x ≤ y) ⟷ x > y"), [top_conv(rewr_conv("greater_def"))] + _less_def(),
                        lambda g: ProofTerm.reflexive(T("¬(x ≤ y)")))


def real_le_add2() -> ProofTerm:
    return imp(T("w ≤ x"), lambda a: imp(T("y ≤ z"), lambda b: _le_add2(a, b)))


def real_lt_add2() -> ProofTerm:
    def body(a, b):
        (ale, _), (ble, bne) = _lt_parts(a), _lt_parts(b)
        return _strict_right(ale, ble, bne)

    return imp(T("w < x"), lambda a: imp(T("y < z"), lambda b: body(a, b)))


def real_let_add2() -> ProofTerm:
    def body(a, b):
        ble, bne = _lt_parts(b)
        return _strict_right(a, ble, bne)

    return imp(T("w ≤ x"), lambda a: imp(T("y < z"), lambda b: body(a, b)))


def real_lte_add2() -> ProofTerm:
    def body(a, b):
        ale, ane = _lt_parts(a)
        return _strict_left(ale, b, ane)

    return imp(T("w < x"), lambda a: imp(T("y ≤ z"), lambda b: body(a, b)))


def _minus() -> list:
    return [top_conv(rewr_conv("real_minus_def"))]


def real_neg_sub() -> ProofTerm:
    cvs = _minus() + [top_conv(rewr_conv("real_neg_add")), top_conv(rewr_conv("real_neg_neg"))]
    return by_rewriting(T("-(x - y) = y - x"), cvs, lambda g: _comm(T("-x"), T("y")))


def real_sub_lt() -> ProofTerm:
    cvs = _less_def() + _minus() + [top_conv(rewr_conv("real_le_rneg", sym=True)),
                                    top_conv(rewr_conv("real_neg_neg"))]
    return by_rewriting(T("0 < x - y ⟷ y < x"), cvs, lambda g: ProofTerm.reflexive(g.lhs))


def real_poly_neg1() -> ProofTerm:
    cvs = [top_conv(rewr_conv("real_mul_lneg")), top_conv(rewr_conv("real_mul_lid"))]
    return by_rewriting(T("-x = -1 * x"), cvs, lambda g: ProofTerm.reflexive(g.lhs))


def real_poly_neg2() -> ProofTerm:
    cvs = _minus() + [top_conv(rewr_conv("real_mul_lneg")), top_conv(rewr_conv("real_mul_lid"))]
    return by_rewriting(T("x - y = x + -1 * y"), cvs, lambda g: ProofTerm.reflexive(g.lhs))


# --- set ---------------------------------------------------------------------------
# Membership in ``image f {x. P x}``, the term a set of values ``f x`` with ``P x`` denotes.


def in_image_collect() -> ProofTerm:
    mem, ex = T("y ∈ image f {x. P x}"), T("∃x. P x ∧ y = f x")

    def fwd(h):
        return rewrite_fact("conj_comm", rewrite_fact("member_collect", rewrite_fact("in_image", h)))

    def bwd(h):
        return by_rewrite_goal(mem, ["in_image", "member_collect"],
                               lambda g: rewrite_fact("conj_comm", h))

    return iff(mem, ex, fwd, bwd)


def image_collectI() -> ProofTerm:
    def body(h):
        ex = apply_theorem("exI", apply_theorem("conjI", h, ProofTerm.reflexive(T("f x"))),
                           concl=T("∃x1. P x1 ∧ f x = f x1"))
        return by_rewrite_goal(T("f x ∈ image f {x. P x}"), ["in_image_collect"], lambda g: ex)

    return imp(T("P x"), body)


def image_collect_forall() -> ProofTerm:
    def fwd(h):
        x, px = T("(x::'a)"), T("P (x::'a)")
        mem = apply_theorem("image_collectI", ProofTerm.assume(px), concl=T("f x ∈ image f {x. P x}"))
        return h.forall_elim(T("f x")).implies_elim(mem).implies_intr(px).forall_intr(x)

    def bwd(h):
        y, x = T("(y::'b)"), T("(x::'a)")
        mem, c = T("(y::'b) ∈ image f {x. P x}"), T("P x ∧ (y::'b) = f x")
        ex = rewrite_fact("in_image_collect", ProofTerm.assume(mem))
        hc = ProofTerm.assume(c)
        q_fx = h.forall_elim(x).implies_elim(apply_theorem("conjD1", hc))
        q_y = ProofTerm("rewrite_fact_with_prev_sym", None, [apply_theorem("conjD2", hc), q_fx])
        q = apply_theorem("exE", ex, q_y.implies_intr(c).forall_intr(x))
        return q.implies_intr(mem).forall_intr(y)

    return iff(T("∀y. y ∈ image f {x. P x} ⟶ Q y"), T("∀x. P x ⟶ Q (f x)"), fwd, bwd)


def finite_induct() -> ProofTerm:
    # Rule induction for the def.pred item finite, which the loader generates as
    # finite_rule_induct; the premise finite A of its step case is not needed here.
    base, step, fin = T("finite1 ∅"), T("∀x. ∀s. finite1 s ⟶ finite1 (insert x s)"), T("finite a")

    def body(h0, h1, h2):
        A, x, ih_t, fa_t = T("(A::'a set)"), T("(x::'a)"), T("finite1 (A::'a set)"), T("finite (A::'a set)")
        ih = ProofTerm.assume(ih_t)
        case = h1.forall_elim(x).forall_elim(A).implies_elim(ih)
        case = case.implies_intr(ih_t).implies_intr(fa_t).forall_intr(x).forall_intr(A)
        return apply_theorem("finite_rule_induct", h0, case, h2, inst=_inst(P=T("finite1"), _a1=T("a")))

    return imp(base, lambda h0: imp(step, lambda h1: imp(fin, lambda h2: body(h0, h1, h2))))


# --- nat: m + 1 in place of Suc m --------------------------------------------------
# The datatype and def.ind items state their rules with the constructor Suc; most lemmas
# use m + 1. These restate the rules with m + 1, through add_1_right: x + 1 = Suc x.


def _add1_to_suc(goal: Term, eq: str) -> ProofTerm:
    """``goal``, an equation that the rewrites add_1_right and then ``eq`` make reflexive."""
    return by_rewrite_goal(goal, ["add_1_right", eq])


def nat_induct_add1() -> ProofTerm:
    base, step = T("P 0"), T("∀n. P n ⟶ P (n + 1)")

    def body(h0, h1):
        return apply_theorem("nat_induct", h0, rewrite_fact("add_1_right", h1),
                             inst=_inst(P=T("P"), x=T("x")))

    return imp(base, lambda h0: imp(step, lambda h1: body(h0, h1)))


def Pre_add1() -> ProofTerm:
    return _add1_to_suc(T("Pre (n + 1) = n"), "Pre_def_2")


def nat_plus_add1() -> ProofTerm:
    return _add1_to_suc(T("(m + 1) + n = (m + n) + 1"), "nat_plus_def_2")


def nat_times_add1() -> ProofTerm:
    return _add1_to_suc(T("(m + 1) * n = n + m * n"), "nat_times_def_2")


def nat_power_add1() -> ProofTerm:
    return _add1_to_suc(T("n ^ (m + 1) = n * n ^ m"), "nat_nat_power_def_2")


# --- nat ---------------------------------------------------------------------------
# Induction on a measure, from the strong induction rule nat_WF.


def nat_less_induct() -> ProofTerm:
    step = T("∀n. (∀m. m < n ⟶ P m) ⟶ P n")
    return imp(step, lambda h: apply_theorem("nat_WF", h).forall_elim(T("n")))


def nat_measure_induct() -> ProofTerm:
    # Strong induction on k with the motive λk. ∀x. f x = k ⟶ P x.
    step = T("∀x. (∀y. f y < f x ⟶ P y) ⟶ P x")
    motive = T("λk. ∀x. f x = k ⟶ P x")

    def body(h):
        n, x, y = T("(n::nat)"), T("(x::'a)"), T("(y::'a)")
        ih_t, e_t, lt_t = T("∀m. m < n ⟶ (∀x. f x = m ⟶ P x)"), T("f x = n"), T("f y < f x")
        ih, e, lt = ProofTerm.assume(ih_t), ProofTerm.assume(e_t), ProofTerm.assume(lt_t)
        lt_n = lt.on_prop(arg_conv(rewr_conv(e)))
        p_y = ih.forall_elim(T("f y")).implies_elim(lt_n).forall_elim(y) \
            .implies_elim(ProofTerm.reflexive(T("f y")))
        smaller = p_y.implies_intr(lt_t).forall_intr(y)
        q_n = h.forall_elim(x).implies_elim(smaller).implies_intr(e_t).forall_intr(x)
        wf = apply_theorem("nat_WF", q_n.implies_intr(ih_t).forall_intr(n), inst=_inst(P=motive))
        return wf.forall_elim(T("f x")).forall_elim(x).implies_elim(ProofTerm.reflexive(T("f x")))

    return imp(step, body)


# --- real: min and max, by linear arithmetic with case splits ------------------------------
#
# ``real_linarith`` with the ``if`` of ``min_def`` / ``max_def`` unfolded under each case
# (the splitting of ``by(linarith)`` in pyproof); every step expands to primitive ones.


def _linarith(goal: Term, facts: list = ()) -> ProofTerm:
    from holpy.pyproof.resolvers import _linarith_split
    return _linarith_split("real_linarith", goal, list(facts))


def real_min_comm() -> ProofTerm:
    return _linarith(T("min x y = min y x"))


def real_max_comm() -> ProofTerm:
    return _linarith(T("max x y = max y x"))


def real_min_assoc() -> ProofTerm:
    return _linarith(T("min (min x y) z = min x (min y z)"))


def real_max_assoc() -> ProofTerm:
    return _linarith(T("max (max x y) z = max x (max y z)"))


def real_max_le() -> ProofTerm:
    xz, yz, C = T("x ≤ z"), T("y ≤ z"), T("x ≤ z ∧ y ≤ z")
    return iff(T("max x y ≤ z"), C,
               lambda h: apply_theorem("conjI", _linarith(xz, [h]), _linarith(yz, [h])),
               lambda h: _linarith(T("max x y ≤ z"), [apply_theorem("conjD1", h),
                                                      apply_theorem("conjD2", h)]))


def all_less_0() -> ProofTerm:
    """``∀i. i < 0 ⟶ P i``: no number is below 0."""
    i = Var("i", NatType)
    return by_rewriting(T("∀i. i < 0 ⟶ P i"), [top_conv(rewr_conv("nat_less_def_1"))], lambda g: imp(
        false, lambda h: apply_theorem("falseE", h, concl=T("P")(i))).forall_intr(i))


# --- sums ---------------------------------------------------------------------------


def sum_less_0(name: str) -> ProofTerm:
    """``name ({i. i < 0}) f = 0``: the set is empty."""
    pt = ProofTerm.theorem(name + "_empty").subst_type(a=NatType).substitution(f=T("f"))
    empty = ProofTerm.theorem("empty_set_def").subst_type(a=NatType)
    unfold = top_conv(rewr_conv(empty))
    goal = T("%s ({i. i < 0}) f = 0" % name)
    return by_rewriting(goal, [top_conv(rewr_conv("nat_less_def_1"))], lambda g: pt.on_prop(unfold))


TARGETS: Dict[str, Dict[str, Callable[[], ProofTerm]]] = {
    "logic": {
        "de_morgan_thm1": de_morgan_thm1,
        "de_morgan_thm2": de_morgan_thm2,
        "conj_true_left": conj_true_left,
        "conj_true_right": conj_true_right,
        "disj_true_left": disj_true_left,
        "imp_disj_eq": imp_disj_eq,
    },
    "real": {
        "real_lt_le": real_lt_le,
        "real_lt_add2": real_lt_add2,
        "real_le_add2": real_le_add2,
        "real_neg_sub": real_neg_sub,
        "real_sub_lt": real_sub_lt,
        "real_not_lt": real_not_lt,
        "real_poly_neg1": real_poly_neg1,
        "real_poly_neg2": real_poly_neg2,
        "real_let_add2": real_let_add2,
        "real_lte_add2": real_lte_add2,
        "real_not_leq": real_not_leq,
        "real_le_max": real_le_max,
        "real_le_min": real_le_min,
        "real_min_le": real_min_le,
        "real_max_eq_left": real_max_eq_left,
        "real_greater_min": real_greater_min,
        "real_less_max": real_less_max,
        "real_min_comm": real_min_comm,
        "real_max_comm": real_max_comm,
        "real_min_assoc": real_min_assoc,
        "real_max_assoc": real_max_assoc,
        "real_max_le": real_max_le,
    },
    "nat": {
        "all_less_0": all_less_0,
        "nat_induct_add1": nat_induct_add1,
        "Pre_add1": Pre_add1,
        "nat_plus_add1": nat_plus_add1,
        "nat_times_add1": nat_times_add1,
        "nat_power_add1": nat_power_add1,
        "nat_less_induct": nat_less_induct,
        "nat_measure_induct": nat_measure_induct,
    },
    "set": {
        "finite_induct": finite_induct,
        "in_image_collect": in_image_collect,
        "image_collectI": image_collectI,
        "image_collect_forall": image_collect_forall,
    },
    "sums": {
        "nsum_less_0": lambda: sum_less_0("nsum"),
        "sum_less_0": lambda: sum_less_0("sum"),
    },
}

# Theorems the library does not have yet: (theory, theorem it follows, item without proof).
NEW: List[Tuple[str, str, dict]] = [
    ("real", "min_pos", {
        "name": "real_min_comm", "ty": "thm", "vars": {"x": "real", "y": "real"},
        "prop": "min x y = min y x"}),
    ("real", "real_min_comm", {
        "name": "real_max_comm", "ty": "thm", "vars": {"x": "real", "y": "real"},
        "prop": "max x y = max y x"}),
    ("real", "real_max_comm", {
        "name": "real_min_assoc", "ty": "thm", "vars": {"x": "real", "y": "real", "z": "real"},
        "prop": "min (min x y) z = min x (min y z)"}),
    ("real", "real_min_assoc", {
        "name": "real_max_assoc", "ty": "thm", "vars": {"x": "real", "y": "real", "z": "real"},
        "prop": "max (max x y) z = max x (max y z)"}),
    ("real", "real_max_assoc", {
        "name": "real_max_le", "ty": "thm", "vars": {"x": "real", "y": "real", "z": "real"},
        "prop": "max x y ≤ z ⟷ x ≤ z ∧ y ≤ z"}),
    ("nat", "add_1_right", {
        "name": "nat_induct_add1", "ty": "thm",
        "vars": {"P": "nat ⇒ bool", "x": "nat"},
        "prop": "P 0 ⟶ (∀n. P n ⟶ P (n + 1)) ⟶ P x"}),
    ("nat", "nat_induct_add1", {
        "name": "Pre_add1", "ty": "thm", "vars": {"n": "nat"},
        "prop": "Pre (n + 1) = n"}),
    ("nat", "Pre_add1", {
        "name": "nat_plus_add1", "ty": "thm", "vars": {"m": "nat", "n": "nat"},
        "prop": "m + 1 + n = m + n + 1"}),
    ("nat", "nat_plus_add1", {
        "name": "nat_times_add1", "ty": "thm", "vars": {"m": "nat", "n": "nat"},
        "prop": "(m + 1) * n = n + m * n"}),
    ("nat", "nat_times_add1", {
        "name": "nat_power_add1", "ty": "thm", "vars": {"m": "nat", "n": "nat"},
        "prop": "n ^ (m + 1) = n * n ^ m"}),
    ("nat", "nat_WF", {
        "name": "nat_less_induct", "ty": "thm",
        "vars": {"P": "nat ⇒ bool", "n": "nat"},
        "prop": "(∀n. (∀m. m < n ⟶ P m) ⟶ P n) ⟶ P n"}),
    ("nat", "nat_less_induct", {
        "name": "nat_measure_induct", "ty": "thm",
        "vars": {"f": "'a ⇒ nat", "P": "'a ⇒ bool", "x": "'a"},
        "prop": "(∀x. (∀y. f y < f x ⟶ P y) ⟶ P x) ⟶ P x"}),
    ("set", "in_image", {
        "name": "in_image_collect", "ty": "thm",
        "vars": {"f": "'a ⇒ 'b", "P": "'a ⇒ bool", "y": "'b"},
        "prop": "y ∈ image f {x. P x} ⟷ (∃x. P x ∧ y = f x)"}),
    ("set", "in_image_collect", {
        "name": "image_collectI", "ty": "thm",
        "vars": {"f": "'a ⇒ 'b", "P": "'a ⇒ bool", "x": "'a"},
        "prop": "P x ⟶ f x ∈ image f {x. P x}"}),
    ("set", "image_collectI", {
        "name": "image_collect_forall", "ty": "thm",
        "vars": {"f": "'a ⇒ 'b", "P": "'a ⇒ bool", "Q": "'b ⇒ bool"},
        "prop": "(∀y. y ∈ image f {x. P x} ⟶ Q y) ⟷ (∀x. P x ⟶ Q (f x))"}),
    ("transcendentals", "infsum", {
        "name": "real_sums_eventually", "ty": "thm",
        "vars": {"f": "nat ⇒ real", "l": "real", "s": "nat set"},
        "prop": "real_sums f l s ⟷ (∀e. 0 < e ⟶ eventually (λn. abs (sum (s ∩ {0..n}) f - l) < e) sequentially)"}),
    ("transcendentals", "real_sums_eventually", {
        "name": "infsum_unique", "ty": "thm",
        "vars": {"f": "nat ⇒ real", "l": "real", "s": "nat set"},
        "prop": "real_sums f l s ⟶ infsum s f = l"}),
    ("transcendentals", "sin_lower_degree", {
        "name": "sin_at_zero", "ty": "thm", "vars": {},
        "prop": "sin 0 = 0"}),
    ("transcendentals", "sin_at_zero", {
        "name": "cos_at_zero_one", "ty": "thm", "vars": {},
        "prop": "cos 0 = 1"}),
    ("transcendentals", "cos_at_zero_one", {
        "name": "sin_cont_on", "ty": "thm", "vars": {"s": "real set"},
        "prop": "real_continuous_on sin s"}),
    ("transcendentals", "sin_cont_on", {
        "name": "cos_cont_on", "ty": "thm", "vars": {"s": "real set"},
        "prop": "real_continuous_on cos s"}),
    ("nat", "less_Suc_lesseq", {
        "name": "all_less_0", "ty": "thm", "vars": {"P": "nat ⇒ bool"},
        "prop": "∀i. i < 0 ⟶ P i"}),
    ("nat", "let_cases", {
        "name": "all_between_one", "ty": "thm", "vars": {"P": "nat ⇒ bool", "n": "nat"},
        "prop": "P n ⟶ (∀i. n ≤ i ⟶ i < Suc n ⟶ P i)"}),
    ("nat", "all_between_one", {
        "name": "all_between_join", "ty": "thm",
        "vars": {"P": "nat ⇒ bool", "a": "nat", "b": "nat", "c": "nat"},
        "prop": "(∀i. a ≤ i ⟶ i < b ⟶ P i) ⟶ (∀i. b ≤ i ⟶ i < c ⟶ P i) ⟶ "
                "(∀i. a ≤ i ⟶ i < c ⟶ P i)"}),
    ("real", "real_divide_mult", {
        "name": "real_neg_divide", "ty": "thm", "vars": {"x": "real", "y": "real"},
        "prop": "-(x / y) = -x / y"}),
    ("sums", "nsum_Suc_natseg_lt", {
        "name": "nsum_less_0", "ty": "thm", "vars": {"f": "nat ⇒ nat"},
        "prop": "nsum ({i. i < 0}) f = 0"}),
    ("sums", "sum_Suc_natseg_lt", {
        "name": "sum_less_0", "ty": "thm", "vars": {"f": "nat ⇒ real"},
        "prop": "sum ({i. i < 0}) f = 0"}),
]


def insert_new(thy_name: str, content: list, new: List[Tuple[str, str, dict]] = None) -> None:
    """Insert the ``new`` theorems (default ``NEW``) of a theory that ``content`` lacks."""
    for thy, after, item in (NEW if new is None else new):
        names = [raw.get("name") for raw in content]
        if thy == thy_name and item["name"] not in names:
            content.insert(names.index(after) + 1, dict(item))


def export_lines(pt: ProofTerm) -> list:
    """Stored form of a proof: the lines of the linear proof, re-parsable by the loader."""
    with global_setting(unicode=True, line_length=None):
        lines = []
        for item in pt.export().items:
            item_lines = printer.export_proof_item(item)
            if item.rule == "subst_type":
                pairs = ", ".join("%s: %s" % (str(getattr(nm, "name", nm)).lstrip("'"), printer.print_type(ty))
                                  for nm, ty in sorted((item.args or {}).items(), key=str))
                item_lines[0]["args"] = "{" + pairs + "}"
            lines.extend(item_lines)
    for ln in lines:  # the checker recomputes these; schematic statements do not re-parse
        if ln["rule"] in ("theorem", "subst_type"):
            ln["th"] = ""
    return lines


# Theories with pyproof sources in scripts/library_pyproofs/<theory>.py (see its __init__).
# One name per line, so that branches adding a theory merge without conflicts.
PYPROOF_THEORIES = [
    "logic",
    "sat",
    "smt",
    "nat",
    "set",
    "real",
    "int",
    "rat",
    "sums",
    "iterate",
    "card",
    "realset",
    "limits",
    "floor",
    "gcd",
    "gcl",
    "hoare",
    "misc",
    "metric",
    "realanalysis",
    "realderivative",
    "vectors",
    "realseries",
    "transcendentals",
    "realintegral",
    "realgamma",
    "interval_arith",
    "prime",
    "pair",
    "topology",
    "spaces",
    "polish_spaces",
    "banach_spaces",
    "hilbert_spaces",
    "trig_series",
    "trig_exp_log",
    "trig_sin_cos",
    "probability",
    "product_probability",
    "uniform_law",
    "measures",
    "concentration",
    "cramer",
    "ergodic",
    "stopping_times",
    "cond_expectation",
    "convergence_theorems",
    "convergence_modes",
    "l2_spaces",
    "measure_extension",
    "product_measures",
    "martingale_l2",
    "martingale_l1",
    "martingale_limits",
    "experiments",
]


def _collect_module_new() -> None:
    """Add each pyproof module's own ``NEW`` list to ``NEW``.

    A module may define ``NEW = [(anchor, item), ...]``: helper theorems its theory lacks,
    each inserted after the theorem ``anchor`` names. Keeping them next to their proofs means
    two branches working on different theories do not edit the same list.
    """
    import importlib

    have = {(thy, item["name"]) for thy, _after, item in NEW}
    for thy in PYPROOF_THEORIES:
        mod = importlib.import_module("scripts.library_pyproofs." + thy)
        for after, item in getattr(mod, "NEW", []):
            if (thy, item["name"]) not in have:
                NEW.append((thy, after, item))
                have.add((thy, item["name"]))


_collect_module_new()
SOURCES: Dict[Tuple[str, str], dict] = {}  # (theory, theorem): where its pyproof source is


def compile_pyproofs(only: List[str] = None) -> None:
    """Compile the pyproof sources and add each proof to ``TARGETS``.

    Every theorem must compile without gaps and without an oracle; the replay in
    :func:`process` then checks it at its own place in the theory file. ``only`` restricts
    the work to those theories.
    """
    import importlib

    from holpy.pyproof import compile_module

    for thy in PYPROOF_THEORIES:
        if only and thy not in only:
            continue
        mod = importlib.import_module("scripts.library_pyproofs." + thy)
        for it in compile_module(mod, theory=thy).items:
            # "conditional" here means: the proof is complete but cites library theorems that
            # are stored without a proof (or as axioms); the library already stores such
            # proofs (e.g. real_negligible_diff cites real_negligible_subset). A proof with its
            # own gap or oracle step is still refused.
            ok = it.status == "proved" or (it.status == "conditional" and not it.result.gaps)
            if it.error or not ok or it.result.oracles:
                raise SystemExit("%s.%s: not proved in pyproof: %s" % (
                    thy, it.name, it.error or it.status))
            if it.result.reproves != thy:
                raise SystemExit(
                    "%s.%s: %s.json has no theorem of this name. A helper theorem must be "
                    "listed in the module's NEW; its statement is written into the file by a "
                    "run without --check." % (thy, it.name, thy))
            name = it.name
            TARGETS.setdefault(thy, {})[name] = (lambda pt=it.result.pt: pt)
            SOURCES[(thy, name)] = dict(it.source, module="scripts.library_pyproofs." + thy)


def process(thy_name: str, write: bool, targets: Dict[str, Dict[str, Callable[[], ProofTerm]]] = None,
            new: List[Tuple[str, str, dict]] = None) -> int:
    """Prove the targets of one theory file; return the number of proofs stored.

    ``targets`` and ``new`` default to this script's ``TARGETS`` and ``NEW``; other scripts
    pass their own.
    """
    targets = TARGETS if targets is None else targets
    path = Path(library_dir()) / (thy_name + ".json")
    data = json.loads(path.read_text(encoding="utf-8"))
    insert_new(thy_name, data["content"], new)
    depend = basic.get_import_order(data["imports"])
    if thy_name in ("real", "int", "rat"):
        basic.load_theory_cache(thy_name)  # registers its macros before the replay
    caches = {nm: basic.load_theory_cache(nm) for nm in depend}
    theory.thy = theory.EmptyTheory()
    for nm in depend:
        for it in caches[nm]["content"]:
            if it.error is None:
                theory.thy.unchecked_extend(it.get_extension())
    done = 0
    for raw in data["content"]:
        # only theorems: a definition can share the name of a theorem (realintegral's
        # ``real_negligible`` is both a definition and a theorem)
        build = targets[thy_name].get(raw.get("name")) if raw.get("ty") == "thm" else None
        if build is not None:
            with context.fresh_context(vars=raw["vars"]):
                prop = parser.parse_term(raw["prop"])
                pt = compress(build())
                assert pt.prop == prop and not pt.hyps, (raw["name"], str(pt.th))
                lines = export_lines(pt)
                state = server.parse_proof(lines)  # as the loader reads it
                rpt = ProofReport()
                res = theory.check_proof(state.prf, rpt, no_gaps=True)
                assert res.prop == prop and not res.hyps, raw["name"]
                assert rpt.macros_eval == set() and not rpt.gaps, (raw["name"], rpt.macros_eval)
            raw["proof"], raw["num_gaps"] = lines, 0
            if (thy_name, raw["name"]) in SOURCES:
                raw["source"] = SOURCES[(thy_name, raw["name"])]
            raw.pop("steps", None)
            done += 1
            print("%s.%s: proved, %d lines, cites %s" % (thy_name, raw["name"], len(lines), ", ".join(sorted(rpt.th_names))))
        item = items.parse_item(copy.deepcopy(raw))  # parse_item changes its argument
        if item.error is None:
            theory.thy.unchecked_extend(item.get_extension())
    assert done == len(targets[thy_name]), "a target is missing from %s.json" % thy_name
    if write:
        write_theory(path, data)
    return done


def store_new_statements(only: List[str] = None) -> None:
    """Write the statements of ``NEW`` theorems a theory file lacks, before compiling.

    pyproof compiles a re-proof against the stored statement, so a new helper must be in the
    file before its proof (or a proof citing it) compiles.
    """
    for thy_name in sorted({thy for thy, _after, _item in NEW}):
        if only and thy_name not in only:
            continue
        path = Path(library_dir()) / (thy_name + ".json")
        data = json.loads(path.read_text(encoding="utf-8"))
        before = len(data["content"])
        insert_new(thy_name, data["content"])
        if len(data["content"]) != before:
            write_theory(path, data)


def main() -> int:
    """Entry point."""
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="check the proofs, change nothing")
    ap.add_argument("--theory", nargs="+", metavar="THEORY",
                    help="only these theories (default: all); other theory files are not read "
                         "for proofs and not written")
    args = ap.parse_args()
    only = args.theory
    if only:
        unknown = sorted(set(only) - set(PYPROOF_THEORIES) - set(TARGETS))
        if unknown:
            ap.error("no proofs are listed for: " + ", ".join(unknown))
    if not args.check:
        store_new_statements(only)
    compile_pyproofs(only)
    total = sum(process(name, not args.check) for name in TARGETS if not only or name in only)
    print("%d proofs %s" % (total, "checked" if args.check else "stored"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
