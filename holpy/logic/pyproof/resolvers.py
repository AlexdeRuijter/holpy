"""Built-in resolvers (``by(auto)``)."""

from __future__ import annotations

import ast

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.kernel.term import (Term)
from holpy.kernel import theory
from holpy.logic import auto, logic, matcher
import holpy.macros.linarith  # noqa: F401  (registers nat_linarith, real_linarith)
from holpy.logic.pyproof.rules import as_rule
from holpy.logic.pyproof.compiler import _Compiler
from holpy.logic.pyproof.errors import PyProofError
from holpy.logic.pyproof.registries import (AUTO_SOLVERS, SIMPS, register_auto_solver,
                                            register_resolver)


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


def _cmp_type(t: Term):
    """The type compared by a comparison or equation (possibly negated), else None."""
    if t.is_not():
        t = t.arg
    if t.is_equals() or t.is_less_eq() or t.is_less() or t.is_greater_eq() or t.is_greater():
        return t.arg.get_type()
    return None


def _tname(t: Term):
    return getattr(_cmp_type(t), "name", None)


def _resolve_linarith(c: _Compiler, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                      facts: list[ProofTerm]) -> ProofTerm:
    """``by(linarith, facts...)``: linear arithmetic over nat or real (kernel-checked)."""
    macro = {"nat": "nat_linarith", "real": "real_linarith"}.get(_tname(claim))
    if macro is None:
        raise PyProofError(f"{c.loc(st)}: by(linarith) proves nat or real comparisons, not "
                           f"`{ast.unparse(st.test)}`")
    used = [f for f in (cited or facts) if _tname(f.prop) == _tname(claim)]
    try:
        pt = ProofTerm(macro, args=claim, prevs=used)
        pt.check(rpt=ProofReport())
    except Exception as err:
        raise PyProofError(f"{c.loc(st)}: by(linarith) failed on `{ast.unparse(st.test)}`: "
                           f"{type(err).__name__} {err}") from None
    return pt


def _resolve_ring(c: _Compiler, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                  facts: list[ProofTerm]) -> ProofTerm:
    """``by(ring)``: a nat equality by the ring normaliser; real equalities by linarith."""
    if claim.is_equals() and _tname(claim) == "nat":
        try:
            pt = ProofTerm("nat_norm", args=claim)
            pt.check(rpt=ProofReport())
            return pt
        except Exception as err:
            raise PyProofError(f"{c.loc(st)}: by(ring) failed on `{ast.unparse(st.test)}`: "
                               f"{type(err).__name__} {err}") from None
    return _resolve_linarith(c, st, claim, cited, facts)


def _given(c: _Compiler, cited, facts):
    return _saturate(_unfold(c, _saturate(cited or facts)))


def _simp_run(c, st, claim, cited, facts):
    via = _via_simp(c, claim, _given(c, cited, facts))
    if via is None or via.prop != claim:
        raise PyProofError("no registered equivalence applies")
    return via


def _solve_run(c, st, claim, cited, facts):
    pt = auto.solve(claim, _given(c, cited, facts))
    pt.check(rpt=ProofReport())
    return pt


register_auto_solver("simp", lambda c, claim, facts: True, _simp_run)
register_auto_solver("auto.solve", lambda c, claim, facts: True, _solve_run)
register_auto_solver("ring", lambda c, claim, facts: claim.is_equals() and _tname(claim) == "nat",
                     _resolve_ring)
register_auto_solver("linarith", lambda c, claim, facts: _tname(claim) in ("nat", "real"),
                     _resolve_linarith)


def _relevant(claim: Term, facts: list[ProofTerm]) -> list[ProofTerm]:
    """Facts sharing a free variable or constant with the claim."""
    def names(t: Term) -> set:
        out: set = set()
        stack = [t]
        while stack:
            u = stack.pop()
            if u.is_comb():
                stack += [u.fun, u.arg]
            elif u.is_abs():
                stack.append(u.body)
            elif u.is_var() or u.is_const():
                out.add(u.name)
        return out
    want = names(claim)
    return [f for f in facts if names(f.prop) & want]


@register_resolver("auto")
def _resolve_auto(c: _Compiler, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                  facts: list[ProofTerm]) -> ProofTerm:
    """``by(auto)``: the registered elementary solvers in order (``simp``, ``auto.solve``,
    ``ring``, ``linarith``). Everything is expanded to primitive kernel steps when checked,
    so none of this is an oracle. The solver that closes the step is recorded and shown in
    the report. With no cited facts, the facts sharing a name with the claim are tried
    first, then all facts in scope."""
    pools = [cited] if cited else [_relevant(claim, facts), facts]
    errors = []
    for pool in pools:
        for solver in AUTO_SOLVERS:
            if not solver.applies(c, claim, pool):
                continue
            try:
                pt = solver.run(c, st, claim, cited, pool)
                if pt.prop != claim:
                    continue
            except Exception as err:  # solvers signal failure in several ways
                errors.append(f"{solver.name}: {type(err).__name__} {err}".rstrip())
                continue
            c.auto_steps.append((st.lineno, solver.name))
            return pt
    given = _given(c, cited, facts)
    shown = [f"    - {f.prop}" for f in given[:10]]
    if len(given) > 10:
        shown.append(f"    (+{len(given) - 10} more)")
    tried = "\n".join(f"    {e}" for e in dict.fromkeys(errors))
    raise PyProofError(f"{c.loc(st)}: cannot show `{ast.unparse(st.test)}`\n  by(auto) could "
                       f"not close the claim; solvers tried:\n{tried}\n  facts given to "
                       f"the solvers:\n{chr(10).join(shown) or '    (none)'}")
