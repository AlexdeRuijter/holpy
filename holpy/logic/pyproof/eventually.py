"""``eventually(P(n) for n in nat)``: ``∃N. ∀n. N ≤ n ⟶ P n``, with three rules.

* A fact ``∀n. P n`` gives it (witness 0), so a block ``for n in nat:`` that ends with
  ``P(n)`` proves ``eventually(P(n) for n in nat)``.
* ``eventually`` facts combine: ``eventually(P)`` and ``eventually(Q)`` give
  ``eventually(P and Q)`` (witness ``N1 + N2``).
* ``N = choose(h)`` on such a fact leaves ``∀n. N ≤ n ⟶ P n`` in scope; ``by(auto)`` then
  instantiates it where the condition follows (``P(N + 1)``).

A theory may register its own constant for it (:func:`register_eventually`), so that library
theorems with that premise match; the rules unfold it with the definition lemma and fold the
result back. Everything is kernel-checked: this module only builds proof terms.
"""

from __future__ import annotations

from typing import Any

from holpy.kernel import theory
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Comb, Const, Exists, Forall, Implies, Lambda, Nat, Term, Var, less_eq
from holpy.kernel.type import BoolType, NatType, TFun
from holpy.logic import conv, logic, matcher
from holpy.logic.pyproof.registries import EVENTUALLY
from holpy.logic.pyproof.rules import beta, beta_pt


def registered() -> tuple[str, str] | None:
    """The registered constant and its definition lemma, if the theory has them."""
    for const, lemma in EVENTUALLY:
        if theory.thy.has_term_sig(const) and theory.thy.has_theorem(lemma):
            return const, lemma
    return None


def fresh(name: str, T: Any, *terms: Term) -> Var:
    v = Var(name, T)
    while any(t.occurs_var(v) for t in terms):
        v = Var(v.name + "'", T)
    return v


def build(n: Var, body: Term) -> Term:
    """The term for ``eventually(body for n in nat)``."""
    reg = registered()
    if reg is not None:
        const = Const(reg[0], TFun(TFun(NatType, BoolType), BoolType))
        return Comb(const, Lambda(n, body))
    N = fresh("N", NatType, body)
    return Exists(N, Forall(n, Implies(less_eq(NatType)(N, n), body)))


def core_parts(t: Term) -> tuple[Var, Var, Term] | None:
    """``(N, n, B)`` for ``∃N. ∀n. N ≤ n ⟶ B``, else None."""
    if not t.is_exists():
        return None
    N, inner = t.arg.dest_abs(None)
    if not inner.is_forall():
        return None
    n, imp = inner.arg.dest_abs(None)
    if not (imp.is_implies() and imp.arg1 == less_eq(NatType)(N, n)):
        return None
    return N, n, imp.arg


def is_ev(t: Term) -> bool:
    reg = registered()
    if reg is not None and t.is_comb() and t.fun.is_const(reg[0]):
        return True
    return core_parts(t) is not None


def unfold(t: Term) -> ProofTerm:
    """``t = ∃N. ∀n. N ≤ n ⟶ B`` for an eventually-term ``t``."""
    reg = registered()
    if reg is not None and t.is_comb() and t.fun.is_const(reg[0]):
        lemma = ProofTerm.theorem(reg[1])
        inst = matcher.first_order_match(lemma.prop.lhs, t)
        eq = lemma.subst_type(inst.tyinst).substitution(inst)
        return eq.on_rhs(conv.beta_norm_conv())
    return ProofTerm.reflexive(t)


def _core(f: ProofTerm) -> ProofTerm | None:
    """The fact ``f`` in core form ``∃N. ∀n. N ≤ n ⟶ B``, if it is an eventually fact."""
    if not is_ev(f.prop):
        return None
    return unfold(f.prop).equal_elim(f)


def _witness_zero(f: ProofTerm, goal: Term) -> ProofTerm | None:
    """``∃N. ∀n. N ≤ n ⟶ B`` from the fact ``∀n. B`` (witness 0)."""
    parts = core_parts(goal)
    p = beta(f.prop)
    if parts is None or not p.is_forall():
        return None
    _, n, B = parts
    if beta(p.arg.subst_bound(n)) != B:
        return None
    step = beta_pt(f.forall_elim(n))
    stmt = step.implies_intr(less_eq(NatType)(Nat(0), n)).forall_intr(n)
    return logic.apply_theorem("exI", stmt, concl=goal)


def _part(goal: Term, facts: list[ProofTerm]) -> ProofTerm | None:
    """The core term ``goal`` from one fact: an eventually fact with that body, or a ``∀``
    fact (witness 0)."""
    for f in facts:
        core = _core(f)
        if core is not None and core.prop == goal:
            return core
    for f in facts:
        try:
            got = _witness_zero(f, goal)
        except Exception:
            continue
        if got is not None:
            return got
    return None


def _and(p1: ProofTerm, p2: ProofTerm) -> ProofTerm:
    """From ``∃N. ∀n. N ≤ n ⟶ B1`` and ``∃N. ∀n. N ≤ n ⟶ B2``: the same with ``B1 ∧ B2``,
    witness ``N1 + N2`` (``exE`` twice, then ``exI``)."""
    N1 = fresh("N1", NatType, p1.prop, p2.prop)
    N2 = fresh("N2", NatType, p1.prop, p2.prop)
    h1 = ProofTerm.assume(p1.prop.arg.subst_bound(N1))
    h2 = ProofTerm.assume(p2.prop.arg.subst_bound(N2))
    n = fresh("n", NatType, p1.prop, p2.prop)
    N = Const("plus", TFun(NatType, NatType, NatType))(N1, N2)
    a = ProofTerm.assume(less_eq(NatType)(N, n))
    le1 = ProofTerm("nat_linarith", args=less_eq(NatType)(N1, n), prevs=[a])
    le2 = ProofTerm("nat_linarith", args=less_eq(NatType)(N2, n), prevs=[a])
    b1 = h1.forall_elim(n).implies_elim(le1)
    b2 = h2.forall_elim(n).implies_elim(le2)
    conj = logic.apply_theorem("conjI", b1, b2)
    stmt = conj.implies_intr(a.prop).forall_intr(n)
    Nv = fresh("N", NatType, stmt.prop)
    target = Exists(Nv, Forall(n, Implies(less_eq(NatType)(Nv, n), conj.prop)))
    ex = logic.apply_theorem("exI", stmt, concl=target)
    t2 = logic.apply_theorem("exE", p2, ex.implies_intr(h2.prop).forall_intr(N2))
    return logic.apply_theorem("exE", p1, t2.implies_intr(h1.prop).forall_intr(N1))


def prove_core(target: Term, facts: list[ProofTerm]) -> ProofTerm | None:
    """``∃N. ∀n. N ≤ n ⟶ B`` from the facts: one fact for all of ``B``, or one per conjunct
    of ``B`` (each an eventually fact or a ``∀`` fact), combined."""
    got = _part(target, facts)
    if got is not None:
        return got
    parts = core_parts(target)
    if parts is None:
        return None
    N, n, B = parts
    conjuncts = [B]
    while conjuncts[-1].is_conj():
        last = conjuncts.pop()
        conjuncts += [last.arg1, last.arg]
    if len(conjuncts) == 1:
        return None
    subs = []
    for c in conjuncts:
        Nc = fresh("N", NatType, c)
        goal = Exists(Nc, Forall(n, Implies(less_eq(NatType)(Nc, n), c)))
        p = _part(goal, facts)
        if p is None:
            return None
        subs.append(p)
    acc = subs[-1]
    for p in reversed(subs[:-1]):
        acc = _and(p, acc)
    return acc if acc.prop == target else None


def intro(goal: Term, facts: list[ProofTerm]) -> ProofTerm | None:
    """A proof of the eventually-term ``goal`` from the facts, or None."""
    if not is_ev(goal):
        return None
    eq = unfold(goal)
    try:
        core = prove_core(eq.prop.rhs, facts)
    except Exception:
        return None
    if core is None:
        return None
    return eq.symmetric().equal_elim(core)


def unpack(h: ProofTerm) -> ProofTerm | None:
    """An eventually fact as ``∃N. ∀n. N ≤ n ⟶ P n`` (for ``choose``)."""
    return _core(h)
