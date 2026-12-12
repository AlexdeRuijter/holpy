"""Built-in resolvers (``by(auto)``)."""

from __future__ import annotations

import ast

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.kernel.term import (Term)
from holpy.kernel import theory
from holpy.logic import auto, logic, matcher
from holpy.logic.pyproof.rules import as_rule
from holpy.logic.pyproof.compiler import _Compiler
from holpy.logic.pyproof.errors import PyProofError
from holpy.logic.pyproof.registries import SIMPS, register_resolver


def _saturate(facts: list[ProofTerm], limit: int = 40) -> list[ProofTerm]:
    """Close the facts under modus ponens (``P ⟶ Q`` with ``P`` gives ``Q``): the library
    solver ``auto.solve`` does not eliminate implications in hypotheses."""
    out = list(facts)
    props = {f.prop for f in out}
    changed = True
    while changed and len(out) < limit:
        changed = False
        for imp in list(out):
            if not imp.prop.is_implies():
                continue
            for f in list(out):
                if f.prop == imp.prop.arg1 and imp.prop.arg not in props:
                    new = imp.implies_elim(f)
                    out.append(new)
                    props.add(new.prop)
                    changed = True
    return out


def _unfold(c: _Compiler, facts: list[ProofTerm], rounds: int = 3) -> list[ProofTerm]:
    """Facts plus what the registered unfolding equivalences (``register_simp``) and
    conjunction elimination derive from them."""
    out = list(facts)
    props = {f.prop for f in out}
    rules = [as_rule(c.theorem_pt(n)) for n in SIMPS if theory.thy.has_theorem(n)]
    for _ in range(rounds):
        new: list[ProofTerm] = []
        for f in out:
            if f.prop.is_conj():
                for lem in ("conjD1", "conjD2"):
                    new.append(logic.apply_theorem(lem, f))
            for r in rules:
                if not (r.concl.is_equals() and not r.pats):
                    continue
                try:
                    inst = matcher.first_order_match(r.concl.arg1, f.prop)
                except matcher.MatchException:
                    continue
                new.append(r.apply(inst, []).equal_elim(f))
        fresh = [f for f in new if f.prop not in props]
        if not fresh:
            break
        for f in fresh:
            if f.prop not in props:
                props.add(f.prop)
                out.append(f)
    return out


def _via_simp(c: _Compiler, claim: Term, given: list[ProofTerm]) -> ProofTerm | None:
    """A claim matching one side of a registered equivalence, proved from the other side."""
    for n in SIMPS:
        if not theory.thy.has_theorem(n):
            continue
        r = as_rule(c.theorem_pt(n))
        if not (r.concl.is_equals() and not r.pats):
            continue
        try:
            inst = matcher.first_order_match(r.concl.arg1, claim)
        except matcher.MatchException:
            continue
        from holpy.logic.pyproof.rules import beta
        other = beta(r.concl.arg.subst(inst))
        try:
            pt = auto.solve(other, list(given))
            pt.check(rpt=ProofReport())
        except Exception:
            continue
        if pt.prop == other:
            return r.apply(inst, []).symmetric().equal_elim(pt)
    return None


@register_resolver("auto")
def _resolve_auto(c: _Compiler, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                  facts: list[ProofTerm]) -> ProofTerm:
    """``by(auto)``: HolPy's elementary solvers. Everything is expanded to primitive
    kernel steps when checked, so none of this is an oracle.

    Tried in order: propositional/condition solver (``auto.solve``) with the facts (the
    cited ones if any, else all in scope), first closed under modus ponens; for a nat equality, the ring normaliser
    (``nat_norm``).
    """
    given = _saturate(_unfold(c, _saturate(cited or facts)))
    errors = []
    via = _via_simp(c, claim, given)
    if via is not None and via.prop == claim:
        return via
    for name, run in (("auto.solve", lambda: auto.solve(claim, list(given))),
                      ("nat_norm", lambda: ProofTerm("nat_norm", args=claim))):
        try:
            pt = run()
            # Macros evaluate trustingly when a proof term is built; expanding them to
            # primitive steps now is what makes a wrong claim fail here, with a message.
            pt.check(rpt=ProofReport())
        except Exception as err:  # solvers signal failure in several ways
            errors.append(f"{name}: {type(err).__name__} {err}".rstrip())
            continue
        if pt.prop == claim:
            return pt
    shown = [f"    - {f.prop}" for f in given[:10]]
    if len(given) > 10:
        shown.append(f"    (+{len(given) - 10} more)")
    tried = "\n".join(f"    {e}" for e in errors)
    raise PyProofError(f"{c.loc(st)}: cannot show `{ast.unparse(st.test)}`\n  by(auto) could "
                       f"not close the claim; solvers tried:\n{tried}\n  facts given to "
                       f"the solvers:\n{chr(10).join(shown) or '    (none)'}")
