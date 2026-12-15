#!/usr/bin/env python
"""Write kernel-checked proofs for foundation theorems that had none, a ``sorry`` or a broken one.

The v0.3.0 library audit found a few dozen statements in ``logic_base``, ``logic``, ``nat``,
``set``, ``iterate`` and ``real`` that many proved theorems rest on, but that are themselves
stored without a proof, with a ``sorry`` step, or with a stored proof that no longer
replays. This script proves each of them from theorems that precede it in its theory file
and stores the proof in the JSON, in the same way as ``prove_library_gaps.py`` (whose
``process`` it reuses): the exported proof is re-parsed and checked exactly as the loader
does, with ``no_gaps=True``, and must evaluate no macro on trust.

Usage, from the repository root::

    python scripts/prove_foundations.py [--check] [THEORY ...]

``--check`` builds and checks every proof but leaves the files untouched. With theory names
only those files are processed.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path
from typing import Callable, Dict

_REPO_ROOT = Path(__file__).resolve().parents[1]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))
_SCRIPTS = Path(__file__).resolve().parent
if str(_SCRIPTS) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS))

import foundation_proofs  # noqa: E402
from prove_library_gaps import (T, absurd, cases, disj_elim, iff, imp, neg_intro,  # noqa: E402
                                process)

from holpy.kernel.proofterm import ProofTerm  # noqa: E402
from holpy.kernel.term import Const, Eq, Inst, Lambda, Term, Var, false  # noqa: E402
from holpy.kernel.type import BoolType, NatType, TFun  # noqa: E402
from holpy.kernel import theory  # noqa: E402
from holpy.logic import context  # noqa: E402
from holpy.logic.matcher import first_order_match  # noqa: E402
from holpy.logic.conv import (Conv, arg1_conv, arg_conv, beta_norm, beta_norm_conv,  # noqa: E402
                              rewr_conv, top_sweep_conv)
from holpy.logic.logic import apply_theorem, conj_thms  # noqa: E402
from holpy.pyproof import compile_function  # noqa: E402
from holpy.syntax import parser  # noqa: E402

def _pyproof(fn: Callable) -> Callable[[], ProofTerm]:
    """A builder that compiles the pyproof proof ``fn`` in the current theory."""
    def build() -> ProofTerm:
        ct = compile_function(fn)
        if ct.gaps or ct.oracles:
            raise ValueError("%s: pyproof proof has gaps or oracles" % fn.__name__)
        return ct.pt
    return build


# --- helpers -----------------------------------------------------------------------
#
# Every helper builds a ProofTerm from primitive rules, ``apply_theorem`` and rewriting
# with named equations; none of them calls a decision procedure.


def declare(**types: str) -> None:
    """Add variables to the parsing context (the caller's ``fresh_context`` scopes them)."""
    for nm, ty in types.items():
        context.ctxt.vars[nm] = parser.parse_type(ty) if isinstance(ty, str) else ty


def _term(t) -> Term:
    return T(t) if isinstance(t, str) else t


def thm(name: str, **kw) -> ProofTerm:
    """The instance of theorem ``name`` given by ``kw`` (strings are parsed)."""
    return apply_theorem(name, inst=Inst(**{k: _term(v) for k, v in kw.items()}))


def assume(t) -> ProofTerm:
    return ProofTerm.assume(_term(t))


def conjI(*pts: ProofTerm) -> ProofTerm:
    return conj_thms(*pts)


def conjD(pt: ProofTerm):
    """Both halves of a conjunction."""
    return apply_theorem("conjD1", pt), apply_theorem("conjD2", pt)


def disjI1(pt: ProofTerm, C) -> ProofTerm:
    return apply_theorem("disjI1", pt, concl=_term(C))


def disjI2(pt: ProofTerm, C) -> ProofTerm:
    return apply_theorem("disjI2", pt, concl=_term(C))


def simp_eq(t: Term, rules: list, rounds: int = 6) -> ProofTerm:
    """``t = t'``: rewrite with each rule (a theorem name, an equation or a Conv) until stable."""
    eq = ProofTerm.reflexive(t)
    for _ in range(rounds):
        changed = False
        for rule in rules:
            step = top_sweep_conv(rule if isinstance(rule, Conv) else rewr_conv(rule)).get_proof_term(eq.prop.rhs)
            if step.prop.rhs != step.prop.lhs:
                eq, changed = eq.transitive(step), True
        if not changed:
            break
    return eq


def simp_fact(pt: ProofTerm, rules: list) -> ProofTerm:
    """``pt`` rewritten with ``rules``."""
    eq = simp_eq(pt.prop, rules)
    return pt if eq.prop.lhs == eq.prop.rhs else eq.equal_elim(pt)


def simp_goal(goal: Term, rules: list, prove: Callable[[Term], ProofTerm]) -> ProofTerm:
    """``goal``, rewritten with ``rules``; ``prove`` proves what is left."""
    eq = simp_eq(goal, rules)
    if eq.prop.lhs == eq.prop.rhs:
        return prove(goal)
    return eq.symmetric().equal_elim(prove(eq.prop.rhs))


def refl_goal(goal: Term) -> ProofTerm:
    """A reflexive equation ``goal``."""
    return ProofTerm.reflexive(goal.lhs)


def induct(x, motive: str, base: ProofTerm, step, n: str = "k_") -> ProofTerm:
    """``P x`` by ``nat_induct``; ``step(k, ih)`` proves ``P (Suc k)`` from ``ih: P k``."""
    mot = T(motive)
    k = Var(n, NatType)
    context.ctxt.vars[n] = NatType
    ih_t = beta_norm(mot(k))
    st = step(k, ProofTerm.assume(ih_t)).implies_intr(ih_t).forall_intr(k)
    return apply_theorem("nat_induct", base, st, inst=Inst(P=mot, x=_term(x)))


def nat_cases(x, motive: str, zero: ProofTerm, suc, n: str = "k_") -> ProofTerm:
    """``P x`` from ``P 0`` and ``suc(k)``, a proof of ``P (Suc k)``."""
    return induct(x, motive, zero, lambda k, ih: suc(k), n=n)


def ex_elim(ex: ProofTerm, C, name: str, f) -> ProofTerm:
    """``C`` from ``ex: ∃a. P a`` and ``f(x, h)``, a proof of ``C`` from ``h: P x``."""
    lam = ex.prop.arg
    x = Var(name, lam.var_T)
    context.ctxt.vars[name] = lam.var_T
    body = beta_norm(lam(x))
    r = f(x, ProofTerm.assume(body))
    return apply_theorem("exE", ex, r.implies_intr(body).forall_intr(x), concl=_term(C))


def ex_intro(goal, wit, pt: ProofTerm) -> ProofTerm:
    """``goal = ∃a. P a`` from ``pt: P wit``."""
    return apply_theorem("exI", pt, inst=Inst(P=_term(goal).arg, a=_term(wit)))


def iff_true(P: Term, Q: Term, pP: ProofTerm, pQ: ProofTerm) -> ProofTerm:
    """``P ⟷ Q`` when both hold."""
    return iff(P, Q, lambda h: pQ, lambda h: pP)


def _bn(pt: ProofTerm) -> ProofTerm:
    return pt.on_prop(beta_norm_conv())


# --- logic_base ----------------------------------------------------------------------
# The stored proofs of someI and some_the wrote ``Some P`` where the statement has
# ``SOME x1. P x1`` (an eta-expanded form); some_AX is now instantiated at the lambda.


def someI() -> ProofTerm:
    def body(h):
        ax = ProofTerm.theorem("some_AX").substitution(Inst(P=T("λx1. P x1"), x=T("x")))
        return _bn(ax).implies_elim(h)
    return imp(T("P x"), body)


def some_the() -> ProofTerm:
    def body(pa, uniq):
        s = apply_theorem("someI", pa, inst=Inst(P=T("P"), x=T("a")))  # P (SOME x. P x)
        sa = uniq.forall_elim(T("SOME x. P x")).implies_elim(s)  # (SOME x. P x) = a
        x, px = T("(x::'a)"), assume("P x")
        xs = uniq.forall_elim(x).implies_elim(px).transitive(sa.symmetric())
        return apply_theorem("the_equality", s, xs.implies_intr(px.prop).forall_intr(x))
    return imp(T("P a"), lambda pa: imp(T("∀x. P x ⟶ x = a"), lambda u: body(pa, u)))


# --- logic ---------------------------------------------------------------------------


# --- nat -----------------------------------------------------------------------------
# Only the Peano rules (nat_induct, nat_Suc_inject, nat_zero_Suc_neq), the def.ind rules of
# + * - ≤ < and lemmas proved earlier in nat.json are used.


def _suc_ne_zero(pt: ProofTerm, C) -> ProofTerm:
    """``C`` from ``Suc a = 0`` or ``0 = Suc a``."""
    e = pt if pt.prop.lhs == T("(0::nat)") else pt.symmetric()
    return absurd(apply_theorem("nat_zero_Suc_neq", inst=Inst(n=e.prop.rhs.arg)), e, _term(C))


def _inj2(pt: ProofTerm) -> ProofTerm:
    """``a = b`` from ``Suc (Suc a) = Suc (Suc b)``."""
    return apply_theorem("nat_Suc_inject", apply_theorem("nat_Suc_inject", pt))


def eq_mult_lcancel() -> ProofTerm:
    lhs, rhs = T("m * n = m * p"), T("m = 0 ∨ n = p")

    def bwd(h):
        return disj_elim(h, lhs, lambda z: simp_goal(lhs, [z, "nat_times_def_1"], refl_goal),
                         lambda e: simp_goal(lhs, [e], refl_goal))

    def cancel(nz):  # m ≠ 0 ⊢ ∀p. m * n = m * p ⟶ n = p, by induction on n
        p = T("(p::nat)")

        def base():
            h = assume("m * 0 = m * p")
            d = thm("mult_eq_0", x="m", y="p").equal_elim(simp_fact(h, ["mult_0_right"]).symmetric())
            r = disj_elim(d, T("0 = p"), lambda a: absurd(nz, a, T("0 = p")), lambda b: b.symmetric())
            return r.implies_intr(h.prop).forall_intr(p)

        def step(k, ih):
            h0 = assume("m * Suc k_ = m * 0")
            d = thm("mult_eq_0", x="m", y="Suc k_").equal_elim(simp_fact(h0, ["mult_0_right"]))
            C = T("Suc k_ = 0")
            zero = disj_elim(d, C, lambda a: absurd(nz, a, C), lambda b: b).implies_intr(h0.prop)

            def suc(q):
                h = assume(T("m * Suc k_ = m * Suc %s" % q.name))
                e = apply_theorem("add_cancel_left", simp_fact(h, ["mult_Suc_right"]))  # m*k = m*q
                return ProofTerm.reflexive(T("Suc")).combination(ih.forall_elim(q).implies_elim(e)).implies_intr(h.prop)
            return nat_cases("p", "λp. m * Suc k_ = m * p ⟶ Suc k_ = p", zero, suc, n="q_").forall_intr(p)
        return induct("n", "λn. ∀p. m * n = m * p ⟶ n = p", base(), step)

    def fwd(h):
        return cases(T("m = 0"), rhs, lambda a: disjI1(a, rhs),
                     lambda nz: disjI2(cancel(nz).forall_elim(T("p")).implies_elim(h), rhs))
    return iff(lhs, rhs, fwd, bwd)


def mult_eq_1() -> ProofTerm:
    lhs, rhs = T("m * n = 1"), T("m = 1 ∧ n = 1")

    def bwd(h):
        a, b = conjD(h)
        return simp_goal(lhs, [a, b, "mult_1_left"], refl_goal)

    def fwd(h):
        hz = assume("0 * n = 1")
        zero = absurd(thm("one_nonzero"), simp_fact(hz, ["nat_times_def_1"]).symmetric(),
                      T("(0::nat) = 1 ∧ n = 1")).implies_intr(hz.prop)

        def suc_m(a):
            hz2 = assume(T("Suc %s * 0 = 1" % a.name))
            zero2 = absurd(thm("one_nonzero"), simp_fact(hz2, ["mult_0_right"]).symmetric(),
                           T("Suc %s = 1 ∧ (0::nat) = 1" % a.name)).implies_intr(hz2.prop)

            def suc_n(b):
                C = T("Suc %s = 1 ∧ Suc %s = 1" % (a.name, b.name))
                hs = assume(T("Suc %s * Suc %s = 1" % (a.name, b.name)))
                e = simp_fact(hs, ["nat_times_def_2", "nat_plus_def_2", "nat_one_def"])
                bz, az0 = conjD(apply_theorem("add_is_zero", apply_theorem("nat_Suc_inject", e)))
                d = thm("mult_eq_0", x=a, y=T("Suc %s" % b.name)).equal_elim(az0)
                az = disj_elim(d, T("%s = 0" % a.name), lambda x: x, lambda y: _suc_ne_zero(y, T("%s = 0" % a.name)))
                one = ProofTerm.reflexive(T("(1::nat)"))
                r = simp_goal(C, [az, bz, thm("nat_one_def").symmetric()], lambda g: conjI(one, one))
                return r.implies_intr(hs.prop)
            return nat_cases("n", "λn. Suc %s * n = 1 ⟶ Suc %s = 1 ∧ n = 1" % (a.name, a.name), zero2, suc_n, n="b_")
        return nat_cases("m", "λm. m * n = 1 ⟶ m = 1 ∧ n = 1", zero, suc_m, n="a_").implies_elim(h)
    return iff(lhs, rhs, fwd, bwd)


def _even_ne_odd() -> ProofTerm:
    """``⊢ ∀n. ¬(m + m = Suc (n + n))``."""
    declare(m="nat", n="nat")
    n = T("(n::nat)")
    base = neg_intro(T("(0::nat) + 0 = Suc (n + n)"),
                     lambda h: _suc_ne_zero(simp_fact(h, ["nat_plus_def_1"]), false)).forall_intr(n)

    def step(a, ih):
        zero = neg_intro(T("Suc a_ + Suc a_ = Suc (0 + 0)"), lambda h: _suc_ne_zero(apply_theorem(
            "nat_Suc_inject", simp_fact(h, ["nat_plus_def_2", "add_Suc_right", "nat_plus_def_1"])), false))

        def suc(b):
            return neg_intro(T("Suc a_ + Suc a_ = Suc (Suc b_ + Suc b_)"), lambda h: absurd(
                ih.forall_elim(b), _inj2(simp_fact(h, ["nat_plus_def_2", "add_Suc_right"])), false))
        return nat_cases("n", "λn. ¬(Suc a_ + Suc a_ = Suc (n + n))", zero, suc, n="b_").forall_intr(n)
    return induct("m", "λm::nat. ∀n::nat. ¬(m + m = Suc (n + n))", base, step, n="a_")


def bit0_bit1_neq() -> ProofTerm:
    return simp_goal(T("¬(bit0 m = bit1 n)"), ["bit0_def", "bit1_def", "add_1_right"],
                     lambda g: _even_ne_odd().forall_elim(T("n")))


def _le_or_gt() -> ProofTerm:
    """``⊢ ∀n. m ≤ n ∨ n < m``."""
    declare(m="nat", n="nat")
    n = T("(n::nat)")
    base = disjI1(thm("le_0", n="n"), T("0 ≤ n ∨ n < 0")).forall_intr(n)

    def step(a, ih):
        zero = disjI2(thm("less_0", n=a), T("Suc a_ ≤ 0 ∨ 0 < Suc a_"))

        def suc(b):
            return simp_goal(T("Suc a_ ≤ Suc b_ ∨ Suc b_ < Suc a_"), ["le_suc", "lt_suc"], lambda g: ih.forall_elim(b))
        return nat_cases("n", "λn. Suc a_ ≤ n ∨ n < Suc a_", zero, suc, n="b_").forall_intr(n)
    return induct("m", "λm::nat. ∀n::nat. m ≤ n ∨ n < m", base, step, n="a_")


def not_le() -> ProofTerm:
    lhs, rhs = T("¬(m ≤ n)"), T("n < m")

    def fwd(h):
        return disj_elim(_le_or_gt().forall_elim(T("n")), rhs, lambda a: absurd(h, a, rhs), lambda b: b)

    def bwd(h):
        return neg_intro(T("m ≤ n"), lambda a: apply_theorem("negE", thm("let_antisym", m="m", n="n"), conjI(a, h)))
    return iff(lhs, rhs, fwd, bwd)


def nat_MAX() -> ProofTerm:
    lhs = T("(∃x. P x) ∧ (∃M. ∀x. P x ⟶ x ≤ M)")
    rhs = T("∃m. P m ∧ (∀x. P x ⟶ x ≤ m)")
    declare(m="nat")

    def fwd(h):
        hx, hb = conjD(h)
        least = apply_theorem("nat_WOP", inst=Inst(P=T("λM::nat. ∀x. P x ⟶ x ≤ M"))).equal_elim(hb)

        def f(n, hn):
            bound, mini = conjD(hn)
            hb0, hm0 = assume("∀x. P x ⟶ x ≤ 0"), assume("∀m. m < 0 ⟶ ¬(∀x. P x ⟶ x ≤ m)")

            def at_zero(a, pa):  # the bound 0 forces a = 0
                a0 = hb0.forall_elim(a).implies_elim(pa).on_prop(rewr_conv("nat_less_eq_def_1"))
                return ex_intro(rhs, "(0::nat)", conjI(pa.on_prop(arg_conv(rewr_conv(a0))), hb0))
            zero = ex_elim(hx, rhs, "a_", at_zero).implies_intr(hm0.prop).implies_intr(hb0.prop)

            def suc(k):
                hbk = assume(T("∀x. P x ⟶ x ≤ Suc k_"))
                hmk = assume(T("∀m. m < Suc k_ ⟶ ¬(∀x. P x ⟶ x ≤ m)"))
                k_lt = thm("less_Suc_lesseq", m=k, n=k).symmetric().equal_elim(thm("less_eq_refl", n=k))
                not_k = hmk.forall_elim(k).implies_elim(k_lt)  # k is not a bound
                Pk = T("P (Suc k_)")

                def no_Pk(np):  # then every x with P x is ≤ k
                    x, px = T("(x::nat)"), assume("P x")
                    d = hbk.forall_elim(x).implies_elim(px).on_prop(rewr_conv("nat_less_eq_def_2"))
                    xk = disj_elim(d, T("x ≤ k_"),
                                   lambda e: absurd(np, px.on_prop(arg_conv(rewr_conv(e))), T("x ≤ k_")),
                                   lambda le: le)
                    return absurd(not_k, xk.implies_intr(px.prop).forall_intr(x), Pk)
                r = ex_intro(rhs, "Suc k_", conjI(cases(Pk, Pk, lambda p: p, no_Pk), hbk))
                return r.implies_intr(hmk.prop).implies_intr(hbk.prop)
            mot = "λn. (∀x. P x ⟶ x ≤ n) ⟶ (∀m. m < n ⟶ ¬(∀x. P x ⟶ x ≤ m)) ⟶ (∃m. P m ∧ (∀x. P x ⟶ x ≤ m))"
            return nat_cases(n, mot, zero, suc).implies_elim(bound).implies_elim(mini)
        return ex_elim(least, rhs, "n_", f)

    def bwd(h):
        def f(m, hm):
            pm, bm = conjD(hm)
            return conjI(ex_intro("∃x. P x", m, pm), ex_intro("∃M. ∀x. P x ⟶ x ≤ M", m, bm))
        return ex_elim(h, lhs, "m_", f)
    return iff(lhs, rhs, fwd, bwd)


def div_le() -> ProofTerm:
    goal = T("m DIV n ≤ m")

    def zero(h):
        return simp_goal(goal, [h, "div_zero"], lambda g: thm("le_0", n="m"))

    def nonzero(nz):
        q, r = T("m DIV n"), T("m MOD n")
        E = apply_theorem("conjD1", apply_theorem("division", nz, inst=Inst(m=T("m"), n=T("n"))))  # m = q*n + r
        a = apply_theorem("le_mult2", thm("less_eq_refl", n=q), apply_theorem("le_1_2", nz))  # q*1 ≤ q*n
        a = a.on_prop(arg1_conv(rewr_conv("mult_1_right")))
        b = thm("le_add", m=T("m DIV n * n"), n=r).on_prop(arg_conv(rewr_conv(E.symmetric())))  # q*n ≤ m
        return apply_theorem("less_eq_trans", a, b)
    return cases(T("n = 0"), goal, zero, nonzero)


# --- set -----------------------------------------------------------------------------
# The stored proof of member_delete wrote ``delete x A`` for ``delete A x``.


def member_delete() -> ProofTerm:
    return simp_goal(T("y ∈ delete A x ⟷ ¬(y = x) ∧ y ∈ A"), ["delete_def", "member_collect"], refl_goal)


def _in_insert(y: Term, x: Term, A: Term, pt: ProofTerm, left: bool) -> ProofTerm:
    """``y ∈ insert x A`` from ``pt``: ``y = x`` (``left``) or ``y ∈ A``."""
    mi = thm("member_insert", y=y, x=x, A=A)
    d = mi.prop.rhs
    one = apply_theorem("disjI1", pt, inst=Inst(B=d.arg)) if left else apply_theorem("disjI2", pt, inst=Inst(A=d.arg1))
    return mi.symmetric().equal_elim(one)


def finite_image_inj_eq() -> ProofTerm:
    # finite s from finite (image f s): s = image g (image f s) for the inverse
    # g y = SOME x. x ∈ s ∧ f x = y, which injectivity makes exact.
    inj_t = T("∀x. ∀y. x ∈ s ⟶ y ∈ s ⟶ f x = f y ⟶ x = y")
    lhs, rhs = T("finite (image f s)"), T("finite s")
    declare(z="'a", w="'b")
    g = T("λy. SOME x. x ∈ s ∧ f x = y")

    def body(H):
        def inv(x, hx):  # x ∈ s ⊢ (SOME x1. x1 ∈ s ∧ f x1 = f x) = x
            P = T("λx1. x1 ∈ s ∧ f x1 = f %s" % x.name)
            some = _bn(apply_theorem("someI", conjI(hx, ProofTerm.reflexive(T("f %s" % x.name))), inst=Inst(P=P, x=x)))
            a, b = conjD(some)
            return H.forall_elim(some.prop.arg1.arg1).forall_elim(x).implies_elim(a).implies_elim(hx).implies_elim(b)

        def fwd(hfin):
            fin2 = apply_theorem("finite_image", hfin, inst=Inst(f=g))  # finite (image g (image f s))
            z = T("(z::'a)")

            def l2r(h):
                def f1(w, hw):
                    e1, wm = conjD(hw)  # z = g w, w ∈ image f s

                    def f2(x, hx):
                        e2, xs = conjD(hx)  # w = f x, x ∈ s
                        zx = e1.transitive(_bn(ProofTerm.reflexive(g).combination(e2))).transitive(inv(x, xs))
                        return xs.on_prop(arg1_conv(rewr_conv(zx.symmetric())))
                    return ex_elim(wm.on_prop(rewr_conv("in_image")), T("z ∈ s"), "x_", f2)
                return ex_elim(_bn(h.on_prop(rewr_conv("in_image"))), T("z ∈ s"), "w_", f1)

            def r2l(h):
                fz = ex_intro(T("∃x. f z = f x ∧ x ∈ s"), z, conjI(ProofTerm.reflexive(T("f z")), h))
                fzm = fz.on_prop(rewr_conv("in_image", sym=True))  # f z ∈ image f s
                ex = apply_theorem("exI", conjI(inv(z, h).symmetric(), fzm), inst=Inst(
                    P=T("λw. z = (SOME x. x ∈ s ∧ f x = w) ∧ w ∈ image f s"), a=T("f z")))
                return ex.on_prop(rewr_conv("in_image", sym=True))
            same = iff(T("z ∈ image (λy. SOME x. x ∈ s ∧ f x = y) (image f s)"), T("z ∈ s"), l2r, r2l)
            ext = apply_theorem("member_ext", same.forall_intr(z))
            return fin2.on_prop(arg_conv(rewr_conv(ext)))
        return iff(lhs, rhs, fwd, lambda h: apply_theorem("finite_image", h, inst=Inst(f=T("f"))))
    return imp(inj_t, body)


def card_image_inj() -> ProofTerm:
    # finite_induct_strong with the motive "injective on t ⟶ card (image f t) = card t".
    inj_t = T("∀x. ∀y. x ∈ s ⟶ y ∈ s ⟶ f x = f y ⟶ x = y")
    declare(t="'a set", u="'a", w="'a")
    mot = T("λt. (∀x. ∀y. x ∈ t ⟶ y ∈ t ⟶ f x = f y ⟶ x = y) ⟶ card (image f t) = card t")

    def base():
        h = assume("∀x. ∀y. x ∈ ∅ ⟶ y ∈ ∅ ⟶ f x = f y ⟶ x = y")
        g = T("card (image f ∅) = card (∅::'a set)")
        return simp_goal(g, ["image_empty", "card_empty"], refl_goal).implies_intr(h.prop)

    def step():
        u, t = T("(u::'a)"), T("(t::'a set)")
        ih_t = beta_norm(mot(t))
        ih = ProofTerm.assume(ih_t)
        nx, fin = assume("¬(u ∈ t)"), assume("finite t")
        H = assume("∀x. ∀y. x ∈ insert u t ⟶ y ∈ insert u t ⟶ f x = f y ⟶ x = y")
        a, b = T("(x::'a)"), T("(y::'a)")
        ha, hb, he = assume("x ∈ t"), assume("y ∈ t"), assume("f x = f y")
        inj_on_t = H.forall_elim(a).forall_elim(b).implies_elim(_in_insert(a, u, t, ha, False)) \
            .implies_elim(_in_insert(b, u, t, hb, False)).implies_elim(he)
        inj_on_t = inj_on_t.implies_intr(he.prop).implies_intr(hb.prop).implies_intr(ha.prop).forall_intr(b).forall_intr(a)
        same_card = ih.implies_elim(inj_on_t)  # card (image f t) = card t

        def fu_in_image(hm):  # f u ∈ image f t ⊢ false
            def f1(w, hw):
                e, wt = conjD(hw)  # f u = f w, w ∈ t
                uw = H.forall_elim(u).forall_elim(w).implies_elim(_in_insert(u, u, t, ProofTerm.reflexive(u), True)) \
                    .implies_elim(_in_insert(w, u, t, wt, False)).implies_elim(e)
                return apply_theorem("negE", nx, wt.on_prop(arg1_conv(rewr_conv(uw.symmetric()))))
            return ex_elim(hm.on_prop(rewr_conv("in_image")), false, "w_", f1)
        fu_new = neg_intro(T("f u ∈ image f t"), fu_in_image)
        finimg = apply_theorem("finite_image", fin, inst=Inst(f=T("f")))
        c1 = apply_theorem("card_insert", finimg, inst=Inst(x=T("f u"))).on_rhs(rewr_conv("if_not_P", conds=[fu_new]))
        c2 = apply_theorem("card_insert", fin, inst=Inst(x=u)).on_rhs(rewr_conv("if_not_P", conds=[nx]))
        res = ProofTerm.reflexive(T("(card::'b set ⇒ nat)")).combination(thm("image_insert", f=T("f"), x=u, s=t))
        res = res.transitive(c1).transitive(ProofTerm.reflexive(T("Suc")).combination(same_card)).transitive(c2.symmetric())
        res = res.implies_intr(H.prop)
        return res.implies_intr(fin.prop).implies_intr(nx.prop).implies_intr(ih_t).forall_intr(t).forall_intr(u)

    def body(H, fin):
        return apply_theorem("finite_induct_strong", fin, base(), step(), inst=Inst(P=mot)).implies_elim(H)
    return imp(inj_t, lambda H: imp(T("finite s"), lambda fin: body(H, fin)))


def nat_finite() -> ProofTerm:
    # The stored proof had three z3 steps; one of them stops being solved (60 s timeout)
    # once card_image_inj, earlier in the file, loads. This proof uses no oracle.
    declare(t="nat set", u="nat", v="nat", c="nat")
    bound = T("λt::nat set. ∃a::nat. ∀x::nat. x ∈ t ⟶ x ≤ a")

    def fwd(fin):
        v = T("(v::nat)")
        hv = assume("v ∈ (∅::nat set)")
        base = ex_intro(T("∃a::nat. ∀x::nat. x ∈ (∅::nat set) ⟶ x ≤ a"), T("(0::nat)"), absurd(
            thm("member_empty", x=v), hv, T("v ≤ 0")).implies_intr(hv.prop).forall_intr(v))

        u, t = T("(u::nat)"), T("(t::nat set)")
        ih_t = beta_norm(bound(t))
        nx, fint = assume("¬(u ∈ t)"), assume("finite t")

        def grow(c, hc):  # hc: ∀x. x ∈ t ⟶ x ≤ c; the new bound is u + c
            new = T("u + c")
            hm = assume("v ∈ insert u t")
            d = thm("member_insert", y=v, x=u, A=t).equal_elim(hm)
            u_le = thm("le_add", m=u, n=T("c"))
            c_le = thm("le_add", m=T("c"), n=u).on_prop(arg_conv(rewr_conv("add_comm")))
            le = disj_elim(d, T("v ≤ u + c"), lambda e: u_le.on_prop(arg1_conv(rewr_conv(e.symmetric()))),
                           lambda m: apply_theorem("less_eq_trans", hc.forall_elim(v).implies_elim(m), c_le))
            return ex_intro(T("∃a. ∀x. x ∈ insert u t ⟶ x ≤ a"), new, le.implies_intr(hm.prop).forall_intr(v))
        step = ex_elim(ProofTerm.assume(ih_t), T("∃a. ∀x. x ∈ insert u t ⟶ x ≤ a"), "c", grow)
        step = step.implies_intr(fint.prop).implies_intr(nx.prop).implies_intr(ih_t).forall_intr(t).forall_intr(u)
        return apply_theorem("finite_induct_strong", fin, base, step, inst=Inst(P=bound))

    def bwd(h):
        def f(n, hn):
            v = T("(v::nat)")
            hv = assume("v ∈ s")
            mem = thm("member_collect", x=v, P=T("λm::nat. m ≤ %s" % n.name)).on_prop(arg_conv(beta_norm_conv()))
            sub = mem.symmetric().equal_elim(hn.forall_elim(v).implies_elim(hv)).implies_intr(hv.prop).forall_intr(v)
            sub = thm("subset_def", A=T("s"), B=T("{m. m ≤ %s}" % n.name)).symmetric().equal_elim(sub)
            return apply_theorem("finite_subset", thm("finite_natseg_le", n=n), sub)
        return ex_elim(h, T("finite s"), "n", f)
    return iff(T("finite s"), T("∃a. ∀x. x ∈ s ⟶ x ≤ a"), fwd, bwd)


# --- iterate -------------------------------------------------------------------------


def _monoidal_ac(hm: ProofTerm) -> list:
    """The five conjuncts of monoidal_ac: lid, rid, comm, assoc, left commutativity."""
    c, parts = apply_theorem("monoidal_ac", hm), []
    for _ in range(4):
        parts.append(apply_theorem("conjD1", c))
        c = apply_theorem("conjD2", c)
    return parts + [c]


def _insert_absorb(hx: ProofTerm, x: Term, s: Term) -> ProofTerm:
    """``x ∈ s ⊢ insert x s = s``."""
    declare(z_=x.get_type())
    z = Var("z_", x.get_type())
    zs = _mem(z, s)
    mi = thm("member_insert", y=z, x=x, A=s)

    def fwd(h):
        return disj_elim(mi.equal_elim(h), zs, lambda e: hx.on_prop(arg1_conv(rewr_conv(e.symmetric()))), lambda m: m)
    return apply_theorem("member_ext", iff(mi.prop.lhs, zs, fwd, lambda h: _in_insert(z, x, s, h, False)).forall_intr(z))


def _lcomm(lcomm: ProofTerm, F: Term) -> ProofTerm:
    """``∀x y s. ¬(x = y) ⟶ F x (F y s) = F y (F x s)`` for ``F = λx a. op (f x) a``."""
    declare(a1="'b", b1="'b", c1="'a")
    a, b, c = T("(a1::'b)"), T("(b1::'b)"), T("(c1::'a)")
    eq = lcomm.forall_elim(T("f a1")).forall_elim(T("f b1")).forall_elim(c)
    lhs = ProofTerm.reflexive(F(a)(F(b)(c))).on_rhs(beta_norm_conv())
    rhs = ProofTerm.reflexive(F(b)(F(a)(c))).on_rhs(beta_norm_conv())
    eq = lhs.transitive(eq).transitive(rhs.symmetric())
    return eq.implies_intr(T("¬(a1 = b1)")).forall_intr(c).forall_intr(b).forall_intr(a)


def iterate_insert_gen() -> ProofTerm:
    goal = T("iterate op (insert x s) f = (if x ∈ s then iterate op s f else op (f x) (iterate op s f))")
    x, s, F, S, n = T("x"), T("s"), T("λx. λa. op (f x) a"), T("support op f s"), T("neutral op")

    def body(hm, hf):
        lid, _, _, _, lcomm = _monoidal_ac(hm)

        def member(hx):  # insert x s = s
            return simp_goal(goal, [_insert_absorb(hx, x, s), rewr_conv("if_P", conds=[hx])], refl_goal)

        def new(nx):
            rhs = ProofTerm.reflexive(goal.rhs).on_rhs(rewr_conv("if_not_P", conds=[nx]))  # = op (f x) (iterate op s f)
            it = goal.lhs.fun.fun  # iterate op

            def neutral(e):  # f x = neutral op: the support does not change
                si = thm("support_insert", op=T("op"), f=T("f"), x=x, s=s).on_rhs(rewr_conv("if_P", conds=[e]))
                l = thm("iterate_support", op=T("op"), f=T("f"), s=T("insert x s")).symmetric()
                l = l.transitive(ProofTerm.reflexive(it).combination(si).combination(ProofTerm.reflexive(T("f"))))
                l = l.transitive(thm("iterate_support", op=T("op"), f=T("f"), s=s))
                r = rhs.on_rhs(arg1_conv(rewr_conv(e))).on_rhs(rewr_conv(lid.forall_elim(T("iterate op s f"))))
                return l.transitive(r.symmetric())

            def not_neutral(ne):  # the support gains x: finite_recursion on it
                si = thm("support_insert", op=T("op"), f=T("f"), x=x, s=s).on_rhs(rewr_conv("if_not_P", conds=[ne]))
                rec = apply_theorem("finite_recursion", _lcomm(lcomm, F), inst=Inst(f=F, b=n))
                rec = apply_theorem("conjD2", rec).forall_elim(x).forall_elim(S).implies_elim(hf)
                x_out = neg_intro(T("x ∈ support op f s"), lambda h: apply_theorem(
                    "negE", nx, apply_theorem("conjD1", h.on_prop(rewr_conv("in_support")))))
                rec = rec.on_rhs(rewr_conv("if_not_P", conds=[x_out])).on_rhs(beta_norm_conv())
                l = thm("iterate_def", op=T("op"), s=T("insert x s"), f=T("f")).on_rhs(top_sweep_conv(rewr_conv(si)))
                fin = apply_theorem("finite_insert", hf, inst=Inst(x=x))
                l = l.on_rhs(rewr_conv("if_P", conds=[fin])).transitive(rec)
                its = thm("iterate_def", op=T("op"), s=s, f=T("f")).on_rhs(rewr_conv("if_P", conds=[hf]))
                return l.transitive(rhs.on_rhs(arg_conv(rewr_conv(its))).symmetric())
            return cases(T("f x = neutral op"), goal, neutral, not_neutral)
        return cases(T("x ∈ s"), goal, member, new)
    return imp(T("monoidal op"), lambda hm: imp(T("finite (support op f s)"), lambda hf: body(hm, hf)))


def iterate_closed() -> ProofTerm:
    goal = T("P (iterate op s f)")
    declare(t="'b set", u="'b", v="'b")
    mot = T("λt. (∀x. x ∈ t ⟶ P (f x)) ⟶ P (iterate op t f)")

    def body(hm, hn, hc, hs):
        def base():
            h = assume("∀x. x ∈ ∅ ⟶ P (f x)")
            e = apply_theorem("iterate_empty", hm, inst=Inst(f=T("f")))
            return hn.on_prop(arg_conv(rewr_conv(e.symmetric()))).implies_intr(h.prop)

        def step():
            u, t, v = T("(u::'b)"), T("(t::'b set)"), T("(v::'b)")
            ih_t = beta_norm(mot(t))
            ih = ProofTerm.assume(ih_t)
            nx, fin = assume("¬(u ∈ t)"), assume("finite t")
            H, hv = assume("∀x. x ∈ insert u t ⟶ P (f x)"), assume("v ∈ t")
            on_t = H.forall_elim(v).implies_elim(_in_insert(v, u, t, hv, False)).implies_intr(hv.prop).forall_intr(v)
            p_fu = H.forall_elim(u).implies_elim(_in_insert(u, u, t, ProofTerm.reflexive(u), True))
            p_op = hc.forall_elim(T("f u")).forall_elim(T("iterate op t f")).implies_elim(p_fu).implies_elim(ih.implies_elim(on_t))
            e = apply_theorem("iterate_insert", hm, fin, inst=Inst(x=u, f=T("f"))).on_rhs(rewr_conv("if_not_P", conds=[nx]))
            r = p_op.on_prop(arg_conv(rewr_conv(e.symmetric()))).implies_intr(H.prop)
            return r.implies_intr(fin.prop).implies_intr(nx.prop).implies_intr(ih_t).forall_intr(t).forall_intr(u)

        def finite_support(hf):
            q = apply_theorem("finite_induct_strong", hf, base(), step(), inst=Inst(P=mot))
            u, hu = T("(u::'b)"), assume("u ∈ support op f s")
            q = q.implies_elim(hs.forall_elim(u).implies_elim(hu.on_prop(rewr_conv("in_support"))).implies_intr(hu.prop).forall_intr(u))
            return q.on_prop(arg_conv(rewr_conv(thm("iterate_support", op=T("op"), f=T("f"), s=T("s")))))

        def infinite_support(nf):
            e = thm("iterate_def", op=T("op"), s=T("s"), f=T("f")).on_rhs(rewr_conv("if_not_P", conds=[nf]))
            return hn.on_prop(arg_conv(rewr_conv(e.symmetric())))
        return cases(T("finite (support op f s)"), goal, finite_support, infinite_support)
    hyps = [T("monoidal op"), T("P (neutral op)"), T("∀x. ∀y. P x ⟶ P y ⟶ P (op x y)"),
            T("∀x. x ∈ s ∧ ¬(f x = neutral op) ⟶ P (f x)")]
    return imp(hyps[0], lambda a: imp(hyps[1], lambda b: imp(hyps[2], lambda c: imp(hyps[3], lambda d: body(a, b, c, d)))))




# --- finite_recursion ------------------------------------------------------------------
#
# ``itset f s b`` is ``(THE g. P g) s`` and ``THE`` is ``SOME``, so it suffices to exhibit
# one ``g`` with ``P g``: ``G s = SOME y. R s y``, for the least relation ``R`` with
# ``R ∅ b`` and ``R t z ⟶ ¬x ∈ t ⟶ R (insert x t) (f x z)``: ``R = itset_rel f b``, defined
# impredicatively just before ``itset`` (it keeps the stored proof small).
# Left commutativity of ``f`` makes ``R`` functional; finiteness makes it total.


_LC = "∀x. ∀y. ∀s. ¬(x = y) ⟶ f x (f y s) = f y (f x s)"


def _mem(y: Term, A: Term) -> Term:
    return Const("member", TFun(y.get_type(), A.get_type(), BoolType))(y, A)


def _ins(x: Term, t: Term) -> Term:
    return Const("insert", TFun(x.get_type(), t.get_type(), t.get_type()))(x, t)


def _del(t: Term, a: Term) -> Term:
    return Const("delete", TFun(t.get_type(), a.get_type(), t.get_type()))(t, a)


def _bn(pt: ProofTerm) -> ProofTerm:
    return pt.on_prop(beta_norm_conv())


def _subst(e: ProofTerm, P: Term, pt: ProofTerm) -> ProofTerm:
    """``P l`` from ``e: l = r`` and ``pt: P r`` (``P`` a λ-term; props beta-normal)."""
    eq = ProofTerm.reflexive(P).combination(e).on_prop(beta_norm_conv())
    return eq.symmetric().equal_elim(pt)


def _intros(goal: Term, names: list, f) -> ProofTerm:
    """``goal = ∀v1 … vk. A1 ⟶ … ⟶ An ⟶ C`` from ``f(vs, hyps, C)``, a proof of ``C``."""
    vs, g = [], goal
    for nm in names:
        assert g.is_forall(), str(g)
        v = Var(nm, g.arg.var_T)
        context.ctxt.vars[nm] = g.arg.var_T
        vs.append(v)
        g = beta_norm(g.arg(v))
    hyps = []
    while g.is_implies():
        hyps.append(g.arg1)
        g = g.arg
    pt = f(vs, [ProofTerm.assume(h) for h in hyps], g)
    assert pt.prop == g, (str(pt.prop), str(g))
    for h in reversed(hyps):
        pt = pt.implies_intr(h)
    for v in reversed(vs):
        pt = pt.forall_intr(v)
    return pt


def _set_ext(A: Term, B: Term, fwd, bwd) -> ProofTerm:
    """``A = B`` from ``fwd(y, y ∈ A) ⊢ y ∈ B`` and ``bwd(y, y ∈ B) ⊢ y ∈ A``."""
    y = Var("y_", A.get_type().args[0])
    context.ctxt.vars["y_"] = y.T
    return apply_theorem("member_ext", iff(_mem(y, A), _mem(y, B), lambda h: fwd(y, h),
                                           lambda h: bwd(y, h)).forall_intr(y))


def _not_in(hx: ProofTerm, x: Term, t: Term, y: Term, m: ProofTerm) -> ProofTerm:
    """``¬(y = x)`` from ``hx: ¬x ∈ t`` and ``m: y ∈ t``."""
    v = Var("v_", x.get_type())
    P = Lambda(v, _mem(v, t))
    return neg_intro(Eq(y, x), lambda e: apply_theorem("negE", hx, _subst(e.symmetric(), P, m)))


def _del_ins(x: Term, t: Term, hx: ProofTerm) -> ProofTerm:
    """``¬x ∈ t ⊢ delete (insert x t) x = t``."""
    def fwd(y, h):
        nd, m = conjD(thm("member_delete", y=y, A=_ins(x, t), x=x).equal_elim(h))
        return disj_elim(thm("member_insert", y=y, x=x, A=t).equal_elim(m), _mem(y, t),
                         lambda e: absurd(nd, e, _mem(y, t)), lambda m2: m2)

    def bwd(y, h):
        md = thm("member_delete", y=y, A=_ins(x, t), x=x).symmetric()
        return md.equal_elim(conjI(_not_in(hx, x, t, y, h), _in_insert(y, x, t, h, False)))
    return _set_ext(_del(_ins(x, t), x), t, fwd, bwd)


def _del_ins2(x: Term, t: Term, a: Term, ne: ProofTerm) -> ProofTerm:
    """``¬(a = x) ⊢ delete (insert x t) a = insert x (delete t a)``."""
    A, B = _del(_ins(x, t), a), _ins(x, _del(t, a))
    mdA = lambda y: thm("member_delete", y=y, A=_ins(x, t), x=a)
    mdt = lambda y: thm("member_delete", y=y, A=t, x=a)

    def fwd(y, h):
        nya, m = conjD(mdA(y).equal_elim(h))
        return disj_elim(thm("member_insert", y=y, x=x, A=t).equal_elim(m), _mem(y, B),
                         lambda e: _in_insert(y, x, _del(t, a), e, True),
                         lambda m2: _in_insert(y, x, _del(t, a), mdt(y).symmetric().equal_elim(conjI(nya, m2)), False))

    def bwd(y, h):
        def left(e):  # y = x
            nya = neg_intro(Eq(y, a), lambda e2: apply_theorem("negE", ne, e2.symmetric().transitive(e)))
            return mdA(y).symmetric().equal_elim(conjI(nya, _in_insert(y, x, t, e, True)))

        def right(m):
            nya, m2 = conjD(mdt(y).equal_elim(m))
            return mdA(y).symmetric().equal_elim(conjI(nya, _in_insert(y, x, t, m2, False)))
        return disj_elim(thm("member_insert", y=y, x=x, A=_del(t, a)).equal_elim(h), _mem(y, A), left, right)
    return _set_ext(A, B, fwd, bwd)


def delete_insert_notin() -> ProofTerm:
    return imp(T("¬x ∈ t"), lambda hx: _del_ins(T("x"), T("t"), hx))


def delete_insert_neq() -> ProofTerm:
    return imp(T("¬(a = x)"), lambda ne: _del_ins2(T("x"), T("t"), T("a"), ne))


def _r_ind(hR: ProofTerm, mot: Term, base, step) -> ProofTerm:
    """``mot s y`` (beta-normal) from ``hR: itset_rel f b s y``, ``base(goal)`` and ``step(goal)``."""
    pt = _bn(hR.on_prop(rewr_conv("itset_rel_def")).forall_elim(mot))
    prem = pt.prop.arg1
    return pt.implies_elim(conjI(base(prem.arg1), step(prem.arg)))


def _r_intro(target: Term, prove) -> ProofTerm:
    """``target = itset_rel f b s y`` from ``prove(H)``, a proof of ``Q_ s y`` from the
    closure hypothesis ``H`` of an arbitrary ``Q_``."""
    unfold = rewr_conv("itset_rel_def").get_proof_term(target)
    Qv = Var("Q_", unfold.prop.rhs.arg.var_T)
    context.ctxt.vars["Q_"] = Qv.T
    body = beta_norm(unfold.prop.rhs.arg(Qv))
    pt = prove(ProofTerm.assume(body.arg1)).implies_intr(body.arg1).forall_intr(Qv)
    return unfold.symmetric().equal_elim(pt)


def _r0() -> ProofTerm:
    """``itset_rel f b ∅ b``."""
    return _r_intro(T("itset_rel f b ∅ b"), lambda H: apply_theorem("conjD1", H))


def itset_rel_insert() -> ProofTerm:
    hR, hx = T("itset_rel f b t z"), T("¬x ∈ t")

    def prove(rt, nx, H):
        qtz = rt.on_prop(rewr_conv("itset_rel_def")).forall_elim(Var("Q_", context.ctxt.vars["Q_"])).implies_elim(H)
        st = apply_theorem("conjD2", H).forall_elim(T("x")).forall_elim(T("t")).forall_elim(T("z"))
        return st.implies_elim(qtz).implies_elim(nx)
    return imp(hR, lambda rt: imp(hx, lambda nx: _r_intro(T("itset_rel f b (insert x t) (f x z)"),
                                                         lambda H: prove(rt, nx, H))))


def itset_rel_emptyD() -> ProofTerm:
    def body(hR):
        mot = T("λs::'a set. λy::'b. s = ∅ ⟶ y = b")

        def step(g):
            def st(vs, hs, C):
                x, t = vs[0], vs[1]
                Sv = Var("S_", t.get_type())
                xin = _in_insert(x, x, t, ProofTerm.reflexive(x), True)
                xe = _subst(hs[2].symmetric(), Lambda(Sv, _mem(x, Sv)), xin)
                return absurd(thm("member_empty", x=x), xe, C)
            return _intros(g, ["x_", "t_", "z_"], st)
        return _r_ind(hR, mot, lambda g: ProofTerm.reflexive(T("b")).implies_intr(g.arg1), step) \
            .implies_elim(ProofTerm.reflexive(T("(∅::'a set)")))
    return imp(T("itset_rel f b ∅ y"), body)


def itset_rel_delete() -> ProofTerm:
    f = T("f")
    dtext = "∀a. a ∈ s ⟶ (∃w. itset_rel f b (delete s a) w ∧ y = f a w)"
    mot = T("λs::'a set. λy::'b. itset_rel f b s y ∧ (%s)" % dtext)

    def body(lc, hR):
        def base(g):
            d = _intros(g.arg, ["a_"], lambda vs, hs, C: absurd(thm("member_empty", x=vs[0]), hs[0], C))
            return conjI(_r0(), d)

        def st(vs, hs, C):
            x, t, z = vs
            rtz, dtz = conjD(hs[0])
            hx = hs[1]

            def dpart(avs, ahs, concl):
                a, ha = avs[0], ahs[0]

                def at_x(e):  # a = x
                    Pa = Lambda(a, concl)
                    Sv = Var("S_", t.get_type())
                    rdel = _subst(apply_theorem("delete_insert_notin", hx), Lambda(Sv, T("itset_rel f b")(Sv, z)), rtz)
                    px = ex_intro(beta_norm(Pa(x)), z, conjI(rdel, ProofTerm.reflexive(f(x, z))))
                    return _subst(e, Pa, px)

                def in_t(m):
                    ne = _not_in(hx, x, t, a, m)

                    def g2(w, hw):
                        rw, zeq = conjD(hw)
                        nx = neg_intro(_mem(x, _del(t, a)), lambda md: apply_theorem(
                            "negE", hx, apply_theorem("conjD2", thm("member_delete", y=x, A=t, x=a).equal_elim(md))))
                        Sv = Var("S_", t.get_type())
                        r_new = _subst(thm("delete_insert_neq", a=a, x=x, t=t).implies_elim(ne), Lambda(Sv, T("itset_rel f b")(Sv, f(x, w))),
                                       apply_theorem("itset_rel_insert", rw, nx))
                        nxa = neg_intro(Eq(x, a), lambda e: apply_theorem("negE", ne, e.symmetric()))
                        comm = lc.forall_elim(x).forall_elim(a).forall_elim(w).implies_elim(nxa)
                        val = ProofTerm.reflexive(f(x)).combination(zeq).transitive(comm)
                        return ex_intro(concl, f(x, w), conjI(r_new, val))
                    return ex_elim(_bn(dtz.forall_elim(a)).implies_elim(m), concl, "w_", g2)
                return disj_elim(thm("member_insert", y=a, x=x, A=t).equal_elim(ha), concl, at_x, in_t)
            return conjI(apply_theorem("itset_rel_insert", rtz, hx), _intros(C.arg, ["a_"], dpart))
        return apply_theorem("conjD2", _r_ind(hR, mot, base, lambda g: _intros(g, ["x_", "t_", "z_"], st)))
    return imp(T(_LC), lambda lc: imp(T("itset_rel f b s y"), lambda hR: body(lc, hR)))


def itset_rel_unique() -> ProofTerm:
    f = T("f")
    mot = T("λs::'a set. λy::'b. ∀u. itset_rel f b s u ⟶ u = y")

    def body(lc, hR, hu):
        def st(vs, hs, C):
            x, t, z = vs
            ih, hx = hs

            def fin(uvs, uhs, concl):
                xin = _in_insert(x, x, t, ProofTerm.reflexive(x), True)
                ex = _bn(apply_theorem("itset_rel_delete", lc, uhs[0]).forall_elim(x)).implies_elim(xin)

                def g2(w, hw):
                    rw, ueq = conjD(hw)
                    Sv = Var("S_", t.get_type())
                    rtw = _subst(apply_theorem("delete_insert_notin", hx).symmetric(), Lambda(Sv, T("itset_rel f b")(Sv, w)), rw)
                    wz = _bn(ih.forall_elim(w)).implies_elim(rtw)
                    return ueq.transitive(ProofTerm.reflexive(f(x)).combination(wz))
                return ex_elim(ex, concl, "w_", g2)
            return _intros(C, ["u_"], fin)
        base = lambda g: _intros(g, ["u_"], lambda vs, hs, C: apply_theorem("itset_rel_emptyD", hs[0]))
        return _bn(_r_ind(hR, mot, base, lambda g: _intros(g, ["x_", "t_", "z_"], st)).forall_elim(T("u"))).implies_elim(hu)
    return imp(T(_LC), lambda lc: imp(T("itset_rel f b s y"), lambda hR: imp(T("itset_rel f b s u"), lambda hu: body(lc, hR, hu))))


def itset_rel_exists() -> ProofTerm:
    f = T("f")

    def body(hfin):
        P = T("λs::'a set. ∃y. itset_rel f b s y")
        pt = _bn(thm("finite_induct_strong", s=T("s"), P=P)).implies_elim(hfin)
        pt = pt.implies_elim(ex_intro(pt.prop.arg1, T("b"), _r0()))

        def st(vs, hs, C):
            x, t = vs
            return ex_elim(hs[0], C, "y_", lambda y, hy: ex_intro(C, f(x, y), apply_theorem("itset_rel_insert", hy, hs[1])))
        return pt.implies_elim(_intros(pt.prop.arg1, ["x_", "t_"], st))
    return imp(T("finite s"), body)


def finite_recursion() -> ProofTerm:
    f, b = T("f"), T("b")
    BT = b.get_type()

    def some_r(ex: ProofTerm) -> ProofTerm:
        """``itset_rel f b s (SOME y. itset_rel f b s y)`` from ``∃y. itset_rel f b s y``."""
        lam = ex.prop.arg
        some = Const("Some", TFun(lam.get_type(), lam.var_T))(lam)
        return ex_elim(ex, beta_norm(lam(some)), "y_", lambda y, hy: _bn(apply_theorem("someI", hy, inst=Inst(P=lam, x=y))))

    def exR(s: Term) -> Term:
        yv = Var("y_", BT)
        return Const("exists", TFun(TFun(BT, BoolType), BoolType))(Lambda(yv, T("itset_rel f b")(s, yv)))

    def body(lc):
        G = T("λs::'a set. SOME y. itset_rel f b s y")
        Pg = T("λg::'a set ⇒ 'b. g ∅ = b ∧ (∀x. ∀s1. finite s1 ⟶ g (insert x s1) = "
               "(if x ∈ s1 then g s1 else f x (g s1)))")
        empty = T("(∅::'a set)")
        Ge = beta_norm(G(empty))
        p0 = apply_theorem("itset_rel_unique", lc, _r0(), some_r(ex_intro(exR(empty), b, _r0())))

        def rec_case(vs, hs, C):
            x, s1 = vs
            Gs = beta_norm(G(s1))
            Gi = beta_norm(G(_ins(x, s1)))

            def pos(h):
                lhs = ProofTerm.reflexive(G).combination(_insert_absorb(h, x, s1)).on_prop(beta_norm_conv())
                return lhs.transitive(thm("if_P", P=_mem(x, s1), x=Gs, y=f(x, Gs)).implies_elim(h).symmetric())

            def neg(h):
                rs = some_r(thm("itset_rel_exists", f=f, b=b, s=s1).implies_elim(hs[0]))
                rins = apply_theorem("itset_rel_insert", rs, h)
                gi = apply_theorem("itset_rel_unique", lc, rins, some_r(ex_intro(exR(_ins(x, s1)), f(x, Gs), rins)))
                assert gi.prop.lhs == Gi
                return gi.transitive(thm("if_not_P", P=_mem(x, s1), x=Gs, y=f(x, Gs)).implies_elim(h).symmetric())
            return cases(_mem(x, s1), C, pos, neg)

        goal_g = beta_norm(Pg(G))
        assert p0.prop == Eq(Ge, b)
        pg = conjI(p0, _intros(goal_g.arg, ["x_", "s_"], rec_case))
        sel = _bn(thm("someI", P=Pg, x=G)).implies_elim(pg)  # P (SOME g. P g)
        goal = T("itset f ∅ b = b ∧ (∀x. ∀s. finite s ⟶ itset f (insert x s) b = "
                 "(if x ∈ s then itset f s b else f x (itset f s b)))")

        def done(g):
            assert g == sel.prop, (str(g), str(sel.prop))
            return sel
        return simp_goal(goal, ["itset_def", "The_def", beta_norm_conv()], done)
    return imp(T(_LC), body)


# --- real -------------------------------------------------------------------


def _abs_one() -> ProofTerm:
    """abs 1 = 1."""
    one = thm("real_one_def")  # 1 = of_nat 1
    return ProofTerm.reflexive(T("abs (1::real)")).on_rhs(arg_conv(rewr_conv(one))) \
        .transitive(thm("real_abs_nat", n="(1::nat)")).transitive(one.symmetric())


def real_abs_pow() -> ProofTerm:
    declare(n="nat")
    base = ProofTerm.reflexive(T("abs (x ^ (0::nat))")).on_rhs(arg_conv(rewr_conv("real_nat_power_def_1"))) \
        .transitive(_abs_one()).transitive(thm("real_nat_power_def_1", x="abs x").symmetric())
    def step(k, ih):  # ih: abs (x ^ k) = abs x ^ k
        l = ProofTerm.reflexive(T("abs (x ^ Suc k_)")).on_rhs(arg_conv(rewr_conv("real_nat_power_def_2")))
        l = l.on_rhs(rewr_conv("real_abs_mul")).on_rhs(arg_conv(rewr_conv(ih)))
        return l.transitive(thm("real_nat_power_def_2", x="abs x", m=k).symmetric())
    return induct("n", "λn::nat. abs (x ^ n) = abs x ^ n", base, step)


def real_pow_eq_1_imp() -> ProofTerm:
    def body(nz, h):
        e = h.transitive(thm("real_pow_one", n="n").symmetric())  # x ^ n = 1 ^ n
        a = apply_theorem("real_pow_eq_abs", nz, e)  # abs x = abs 1
        return a.transitive(_abs_one())
    return imp(T("¬(n = 0)"), lambda nz: imp(T("x ^ n = 1"), lambda h: body(nz, h)))


def real_pow_eq_odd_eq() -> ProofTerm:
    lhs, rhs = T("x ^ n = y ^ n"), T("x = y")
    def body(od):
        def fwd(h):
            def ne_case(ne):
                def lt_contra(lt, eq):  # a^n < b^n and a^n = b^n
                    return apply_theorem("negE", apply_theorem("conjD2", lt.on_prop(rewr_conv("real_lt_le"))), eq)
                def c1(xy):
                    return lt_contra(apply_theorem("real_pow_lt2_odd", xy, od), h)
                def c2(yx_le):
                    nyx = neg_intro(T("y = x"), lambda e: apply_theorem("negE", ne, e.symmetric()))
                    yx = thm("real_lt_le", x="y", y="x").symmetric().equal_elim(conjI(yx_le, nyx))
                    return lt_contra(apply_theorem("real_pow_lt2_odd", yx, od), h.symmetric())
                f = disj_elim(thm("real_lte_total", x="x", y="y"), false, c1, c2)
                return apply_theorem("falseE", f, concl=rhs)
            return cases(rhs, rhs, lambda e: e, ne_case)
        def bwd(e):
            return ProofTerm.reflexive(T("x ^ n")).on_rhs(arg1_conv(rewr_conv(e)))
        return iff(lhs, rhs, fwd, bwd)
    return imp(T("odd n"), body)


def eq_implies1() -> ProofTerm:
    # by cases on B, so that the stored proof has macro lines (a purely primitive proof
    # cannot be condensed, which the levels tests require of a stored proof)
    def body(h, a):
        return cases(T("B"), T("B"), lambda b: b, lambda nb: absurd(nb, h.equal_elim(a), T("B")))
    return imp(T("A ⟷ B"), lambda h: imp(T("A"), lambda a: body(h, a)))



_FB = {"f": "'a ⇒ 'b ⇒ 'b", "b": "'b"}
_LC_PROP = "(∀x. ∀y. ∀s. ¬(x = y) ⟶ f x (f y s) = f y (f x s))"

# New set items, each inserted after the one named: ``itset_rel`` is the relation whose
# graph ``itset`` picks; the lemmas build ``finite_recursion`` in reviewable pieces.
NEW_ITEMS = [
    ("set", "finite_diff", {
        "name": "delete_insert_notin", "ty": "thm", "vars": {"x": "'a", "t": "'a set"},
        "prop": "¬x ∈ t ⟶ delete (insert x t) x = t"}),
    ("set", "delete_insert_notin", {
        "name": "delete_insert_neq", "ty": "thm", "vars": {"a": "'a", "x": "'a", "t": "'a set"},
        "prop": "¬(a = x) ⟶ delete (insert x t) a = insert x (delete t a)"}),
    ("set", "delete_insert_neq", {
        "name": "itset_rel", "ty": "def", "type": "('a ⇒ 'b ⇒ 'b) ⇒ 'b ⇒ 'a set ⇒ 'b ⇒ bool",
        "prop": "itset_rel f b s y ⟷ (∀Q. Q ∅ b ∧ (∀x. ∀t. ∀z. Q t z ⟶ ¬x ∈ t ⟶ "
                "Q (insert x t) (f x z)) ⟶ Q s y)"}),
    ("set", "itset_rel", {
        "name": "itset_rel_insert", "ty": "thm", "vars": dict(_FB, x="'a", t="'a set", z="'b"),
        "prop": "itset_rel f b t z ⟶ ¬x ∈ t ⟶ itset_rel f b (insert x t) (f x z)"}),
    ("set", "itset_rel_insert", {
        "name": "itset_rel_emptyD", "ty": "thm", "vars": dict(_FB, y="'b"),
        "prop": "itset_rel f b ∅ y ⟶ y = b"}),
    ("set", "itset_rel_emptyD", {
        "name": "itset_rel_delete", "ty": "thm", "vars": dict(_FB, s="'a set", y="'b"),
        "prop": _LC_PROP + " ⟶ itset_rel f b s y ⟶ "
                "(∀a. a ∈ s ⟶ (∃w. itset_rel f b (delete s a) w ∧ y = f a w))"}),
    ("set", "itset_rel_delete", {
        "name": "itset_rel_unique", "ty": "thm", "vars": dict(_FB, s="'a set", y="'b", u="'b"),
        "prop": _LC_PROP + " ⟶ itset_rel f b s y ⟶ itset_rel f b s u ⟶ u = y"}),
    ("set", "itset_rel_unique", {
        "name": "itset_rel_exists", "ty": "thm", "vars": dict(_FB, s="'a set"),
        "prop": "finite s ⟶ (∃y. itset_rel f b s y)"}),
]


TARGETS: Dict[str, Dict[str, Callable[[], ProofTerm]]] = {
    "logic_base": {
        "someI": someI,
        "some_the": some_the,
    },
    "logic": {
        "not_imp": _pyproof(foundation_proofs.not_imp),
        "imply_neg": _pyproof(foundation_proofs.imply_neg),
        "eq_implies1": eq_implies1,
    },
    "nat": {
        "eq_mult_lcancel": eq_mult_lcancel,
        "mult_eq_1": mult_eq_1,
        "bit0_neq": _pyproof(foundation_proofs.bit0_neq),
        "bit1_neq": _pyproof(foundation_proofs.bit1_neq),
        "bit0_bit1_neq": bit0_bit1_neq,
        "bit0_neq_one": _pyproof(foundation_proofs.bit0_neq_one),
        "bit1_neq_one": _pyproof(foundation_proofs.bit1_neq_one),
        "less_lesseq": _pyproof(foundation_proofs.less_lesseq),
        "le_antisym": _pyproof(foundation_proofs.le_antisym),
        "lt_antisym": _pyproof(foundation_proofs.lt_antisym),
        "let_antisym": _pyproof(foundation_proofs.let_antisym),
        "not_le": not_le,
        "nat_minus_suc": _pyproof(foundation_proofs.nat_minus_suc),
        "sub_eq_0": _pyproof(foundation_proofs.sub_eq_0),
        "nat_MAX": nat_MAX,
        "div_le": div_le,
    },
    "set": {
        "member_delete": member_delete,
        "finite_image_inj_eq": finite_image_inj_eq,
        "card_image_inj": card_image_inj,
        "nat_finite": nat_finite,
        "delete_insert_notin": delete_insert_notin,
        "delete_insert_neq": delete_insert_neq,
        "itset_rel_insert": itset_rel_insert,
        "itset_rel_emptyD": itset_rel_emptyD,
        "itset_rel_delete": itset_rel_delete,
        "itset_rel_unique": itset_rel_unique,
        "itset_rel_exists": itset_rel_exists,
        "finite_recursion": finite_recursion,
    },
    "iterate": {
        "iterate_insert_gen": iterate_insert_gen,
        "iterate_closed": iterate_closed,
    },
    "real": {
        "real_le_lt": _pyproof(foundation_proofs.real_le_lt),
        "real_inv_neg": _pyproof(foundation_proofs.real_inv_neg),
        "real_pow_eq_1_imp": real_pow_eq_1_imp,
        "real_abs_pow": real_abs_pow,
        "real_pow_eq_odd_eq": real_pow_eq_odd_eq,
    },
}


def _cite_via_macros(pt: ProofTerm) -> ProofTerm:
    """``pt`` with every bare ``theorem`` citation (with its ``substitution``/``subst_type``
    instances) replaced by one ``apply_theorem`` line, so the stored proof cites theorems
    only through macros: a bare ``theorem`` line has no stored statement, which the proof
    levels (``holpy.proofs.levels``) cannot round-trip."""
    memo: Dict[int, ProofTerm] = {}

    def base_thm(p: ProofTerm):
        while p.rule in ("substitution", "subst_type"):
            p = p.prevs[0]
        return p.args if p.rule == "theorem" else None

    def rec(p: ProofTerm) -> ProofTerm:
        if id(p) in memo:
            return memo[id(p)]
        name = base_thm(p)
        if name is not None:
            inst = first_order_match(theory.get_theorem(name).prop, p.prop)
            new = apply_theorem(name, inst=inst)
            if new.prop != p.prop:  # apply_theorem beta-normalises the instance
                new = beta_norm_conv().get_proof_term(p.prop).symmetric().equal_elim(new)
            assert new.prop == p.prop and not p.hyps, (name, str(p.prop))
        elif p.prevs:
            prevs = [rec(q) for q in p.prevs]
            new = p if all(a is b for a, b in zip(prevs, p.prevs)) else ProofTerm(p.rule, p.args, prevs, th=None if p.rule not in ("atom", "sorry") else p.th)
            assert new.th == p.th, (p.rule, str(p.th))
        else:
            new = p
        memo[id(p)] = new
        return new
    return rec(pt)


def _scoped(build: Callable[[], ProofTerm]) -> Callable[[], ProofTerm]:
    """Run ``build`` in a copy of the parsing context, so that the variables it declares
    do not leak into the context in which the proof is exported and re-parsed (the loader
    parses the stored lines with the theorem's own variables only)."""
    def run() -> ProofTerm:
        with context.fresh_context(vars=dict(context.ctxt.vars)):
            return _cite_via_macros(build())
    return run


def main() -> int:
    """Entry point."""
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="check the proofs, change nothing")
    ap.add_argument("theories", nargs="*", help="theory files to process (default: all)")
    args = ap.parse_args()
    names = args.theories or list(TARGETS)
    targets = {thy: {nm: _scoped(fn) for nm, fn in fns.items()} for thy, fns in TARGETS.items()}
    total = sum(process(name, not args.check, targets=targets, new=NEW_ITEMS) for name in names)
    print("%d proofs %s" % (total, "checked" if args.check else "stored"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
