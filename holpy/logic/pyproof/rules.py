"""Rule form: every lemma and fact, as ``premises ⟹ conclusion`` with schematic variables.

``as_rule(pt)`` strips outer ``∀`` into schematic variables and flattens conjunctive
premises (``P ∧ Q ⟶ R`` is used as ``P ⟶ Q ⟶ R``; the ``∧`` is introduced with
``conjI`` when the rule is applied, so the result is kernel-checked). Lemmas and facts
go through it before premise search, chains and transitivity, so a lemma stated with
``∀`` or ``∧`` behaves like one stated with schematic variables.
"""

from __future__ import annotations

from typing import Any

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import SVar, Term
from holpy.logic import conv, logic


def beta(t: Term) -> Term:
    """Beta-normal form."""
    return conv.beta_norm(t)


def beta_pt(pt: ProofTerm) -> ProofTerm:
    """The same fact with its proposition beta-normalised."""
    n = beta(pt.prop)
    if n == pt.prop:
        return pt
    return conv.beta_norm_conv().get_proof_term(pt.prop).equal_elim(pt)


class Rule:
    """``pt`` read as ``premises ⟹ conclusion`` (see module docstring)."""

    def __init__(self, pt: ProofTerm, curry: bool = False):
        self.curry = curry
        self.name = pt.args if pt.rule == "theorem" else None
        self.pt = pt
        body, self.bound = pt.prop, []
        while body.is_forall():
            self.bound.append(SVar(body.arg.var_name, body.arg.var_T))
            body = body.arg.subst_bound(self.bound[-1])
        prems, self.concl = body.strip_implies()
        self.pats: list[Term] = []
        self._tree: list[Any] = [self._flat(p) for p in prems]

    def _flat(self, p: Term) -> Any:
        """Leaf index of ``p``, or ``("and", left, right)`` for a conjunction."""
        if self.curry and p.is_conj():
            return ("and", self._flat(p.arg1), self._flat(p.arg))
        self.pats.append(p)
        return len(self.pats) - 1

    def apply(self, inst: Any, leaves: list[ProofTerm]) -> ProofTerm:
        """The conclusion, from proofs of the (flattened) premises under ``inst``."""
        if (self.name is not None and not self.bound
                and all(isinstance(n, int) for n in self._tree)):
            # a plain lemma: one compact macro step, as before
            # (the macro beta-normalises the instantiated premises: so must the leaves)
            return logic.apply_theorem(self.name, *[beta_pt(l) for l in leaves],
                                       concl=beta(self.concl.subst(inst)))
        pt = self.pt.substitution(inst)
        for v in self.bound:
            pt = pt.forall_elim(inst[v.name])

        def build(node: Any) -> ProofTerm:
            if isinstance(node, int):
                return leaves[node]
            return logic.apply_theorem("conjI", build(node[1]), build(node[2]))
        for node in self._tree:
            leaf = build(node)
            need = pt.prop.arg1
            if leaf.prop != need and beta(need) == leaf.prop:  # premises found beta-normal
                leaf = conv.beta_norm_conv().get_proof_term(need).symmetric().equal_elim(leaf)
            pt = pt.implies_elim(leaf)
        return pt


def as_rule(pt: ProofTerm, curry: bool = False) -> Rule:
    """``curry=True`` reads ``P ∧ Q ⟶ R`` as ``P ⟶ Q ⟶ R``; by default a conjunctive
    premise is one premise (so ``conjD1`` still takes a conjunction as a fact)."""
    return Rule(pt, curry)
