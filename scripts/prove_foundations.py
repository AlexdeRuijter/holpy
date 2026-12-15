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
from holpy.kernel.term import Inst, Term, Var, false  # noqa: E402
from holpy.kernel.type import NatType  # noqa: E402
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


TARGETS: Dict[str, Dict[str, Callable[[], ProofTerm]]] = {
    "logic_base": {
        "someI": someI,
        "some_the": some_the,
    },
    "logic": {
        "not_imp": _pyproof(foundation_proofs.not_imp),
        "imply_neg": _pyproof(foundation_proofs.imply_neg),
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
    total = sum(process(name, not args.check, targets=targets, new=[]) for name in names)
    print("%d proofs %s" % (total, "checked" if args.check else "stored"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
