"""Built-in resolvers (``by(auto)``)."""

from __future__ import annotations

import ast
import re

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.kernel.thm import primitive_deriv
from holpy.kernel.term import Eq, Nat, Not, Term, Var, false
from holpy.kernel.type import BoolType, NatType
from holpy.kernel import theory
from holpy.logic import auto, logic, matcher
from holpy.logic.conv import beta_norm_conv
import holpy.macros.linarith  # noqa: F401  (registers nat_linarith, real_linarith)
from holpy.macros.embedded import EMBEDDINGS, embedded_linarith  # also registers int_linarith, ...
from holpy.macros.semiring import expand_powers  # also registers semiring_norm, real_ring
from holpy.pyproof import eventually, linear, nonlinear, realarith, taut, work
from holpy.pyproof.rewriting import congruence
from holpy.pyproof.rules import as_rule, beta, beta_pt
from holpy.pyproof.basis import declare_basis
from holpy.pyproof.compiler import _Compiler
from holpy.pyproof.errors import PyProofError, cause
from holpy.pyproof.registries import (AUTO_SOLVERS, SIMPS, register_auto_solver,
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
        from holpy.pyproof.rules import beta
        other = beta(r.concl.arg.subst(inst))
        try:
            pt = auto.solve(other, list(given))
            pt.check(rpt=ProofReport())
        except Exception:
            continue
        if pt.prop == other and not _trusted_macros(pt):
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


#: The linear arithmetic macro of each numeric type, and the types whose facts it reads.
LINARITH = {"nat": ("nat_linarith", ("nat",)), "real": ("real_linarith", ("real",)),
            "int": ("int_linarith", ("nat", "int")),
            "rat": ("rat_linarith", ("nat", "int", "rat"))}


def _arith_facts(T: str | None, facts: list[ProofTerm]) -> list[ProofTerm]:
    """The comparisons and equations among ``facts`` that linear arithmetic at ``T`` reads."""
    types = LINARITH[T][1] if T in LINARITH else (T,)
    return [f for f in facts if _tname(f.prop) in types]


def _nat_extras(claim: Term, used: list[ProofTerm]) -> list[ProofTerm]:
    return _nat_extras_open(claim, used)[0]


def _nat_extras_open(claim: Term, used: list[ProofTerm]
                     ) -> tuple[list[ProofTerm], list[Term]]:
    """Facts that let ``nat_linarith`` read what it cannot: ``¬(x = 0)`` gives ``1 ≤ x`` and
    ``0 < x``, and for each truncated subtraction ``a - b`` in the claim or the facts whose
    ``b ≤ a`` follows linearly, ``a - b + b = a``; the subtraction is then an atom."""
    extras: list[ProofTerm] = []
    for f in used:
        p = f.prop
        if p.is_not() and p.arg.is_equals() and p.arg.arg == Nat(0) \
                and p.arg.arg1.get_type() == NatType:
            for lem in ("le_1_2", "le_1_1"):
                if theory.thy.has_theorem(lem):
                    extras.append(logic.apply_theorem(lem, f))
    subs: list[Term] = []

    def walk(t: Term) -> None:
        if t.is_comb():
            if t.is_minus() and t.arg1.get_type() == NatType and t not in subs:
                subs.append(t)
            walk(t.fun)
            walk(t.arg)
        elif t.is_abs():
            walk(t.body)
    for t in [claim] + [f.prop for f in used]:
        walk(t)
    unresolved: list[Term] = []
    for sub in subs:
        a, b = sub.arg1, sub.arg
        try:
            pool = [f for f in used if not (f.prop.is_not() and f.prop.arg.is_equals())]
            le = ProofTerm("nat_linarith", args=b <= a, prevs=pool + extras)
            le.check(rpt=ProofReport())
        except Exception:
            unresolved.append(sub)
            continue
        extras.append(ProofTerm.theorem("sub_add").substitution(x=a, y=b).implies_elim(le))
    return extras, unresolved


#: Most case splits ``by(linarith)`` makes (``2 ** n`` branches): truncated subtractions on
#: nat, and ``abs``, ``max``, ``min`` terms.
SPLIT_SUBTRACTIONS = 5


class SplitBound(Exception):
    """``by(linarith)`` reached :data:`SPLIT_SUBTRACTIONS` case splits on a branch."""

#: Functions defined by an ``if``: the equation lemma that unfolds each.
IF_DEFINED = {"abs": "abs_def", "max": "max_def", "min": "min_def"}


def _if_defined(claim: Term, used: list[ProofTerm], T: str) -> list[Term]:
    """Terms ``abs x``, ``max a b``, ``min a b`` of type ``T`` in the claim and facts."""
    out: list[Term] = []

    def walk(t: Term) -> None:
        if t.is_comb():
            for name in IF_DEFINED:
                if t.head.is_const(name) and str(t.get_type()) == T and t not in out:
                    out.append(t)
            walk(t.fun)
            walk(t.arg)
        elif t.is_abs():
            walk(t.body)
    for t in [claim] + [f.prop for f in used]:
        walk(t)
    return out


def _unfold_if(t: Term, positive: bool, h: ProofTerm) -> ProofTerm:
    """``t = value`` for ``t`` = ``abs x`` / ``max a b`` / ``min a b`` given ``h``: the
    condition of its ``if`` definition (``positive``) or its negation."""
    from holpy.kernel.term import Eq
    lemma = ProofTerm.theorem(IF_DEFINED[t.head.name])
    inst = matcher.first_order_match(lemma.prop.lhs, t)
    eq = lemma.subst_type(inst.tyinst).substitution(inst)  # t = if c then x else y
    ite = eq.prop.rhs
    then_, else_ = ite.fun.arg, ite.arg
    if positive:
        link = logic.apply_theorem("if_P", h, concl=Eq(ite, then_))
    else:
        link = logic.apply_theorem("if_not_P", h, concl=Eq(ite, else_))
    return eq.transitive(link)


def _linarith_split(macro: str, claim: Term, used: list[ProofTerm], depth: int = 0,
                    done: tuple[Term, ...] = ()) -> ProofTerm:
    """``nat_linarith`` / ``real_linarith`` with what the macros cannot read, by case split.
    Truncated subtraction (nat): when ``b ≤ a`` does not follow for ``a - b``, ``b ≤ a``
    gives ``a - b + b = a`` and ``¬(b ≤ a)`` gives ``a < b`` and ``a - b = 0``. ``abs x``,
    ``max a b`` and ``min a b`` are unfolded under the condition of their ``if`` definition
    and under its negation. The branches are joined with ``classical_cases``; every step is
    kernel-checked, and at most ``SPLIT_SUBTRACTIONS`` splits are made on a branch."""
    T = macro.removesuffix("_linarith")
    work.spend_on(used, work.LINEAR_CALL)
    pool = [f for f in used if not (f.prop.is_not() and f.prop.arg.is_equals())]
    extras, unresolved = _nat_extras_open(claim, used) if T != "real" else ([], [])
    try:
        pt = ProofTerm(macro, args=claim, prevs=pool + extras)
        pt.check(rpt=ProofReport())
        return pt
    except Exception:
        ifs = [t for t in _if_defined(claim, used, T) if t not in done]
        if not unresolved and not ifs:
            raise
        known = {f.prop: f for f in used}
        for t in ifs:  # a condition already decided on this branch needs no split
            cond = _condition(t)
            for positive, prop in ((True, cond), (False, Not(cond))):
                if prop in known:
                    return _linarith_split(macro, claim,
                                           used + [_unfold_if(t, positive, known[prop])],
                                           depth, done + (t,))
        if depth >= SPLIT_SUBTRACTIONS:
            left = [str(t) for t in unresolved] + [str(t) for t in ifs]
            raise SplitBound(f"gave up after {SPLIT_SUBTRACTIONS} nested case splits (on "
                             f"min/max/abs and truncated subtraction); still to split: "
                             f"{', '.join(left)}. Prove an intermediate step, or split a "
                             "case yourself with `if a <= b: ... else: ...`") from None
    if unresolved:
        sub = unresolved[0]
        a, b = sub.arg1, sub.arg
        case = b <= a
        h1 = ProofTerm.assume(case)
        p1 = _linarith_split(macro, claim, used + [h1], depth + 1, done).implies_intr(case)
        h2 = ProofTerm.assume(Not(case))
        lt = ProofTerm.theorem("not_le").substitution(m=b, n=a).equal_elim(h2)  # a < b
        le = logic.apply_theorem("lt_imp_le", lt)
        zero = ProofTerm.theorem("sub_eq_0").substitution(x=a, y=b).symmetric().equal_elim(le)
        p2 = _linarith_split(macro, claim, used + [lt, zero], depth + 1, done) \
            .implies_intr(Not(case))
        return logic.apply_theorem("classical_cases", p1, p2, concl=claim)
    t = ifs[0]
    cond = _condition(t)
    h1 = ProofTerm.assume(cond)
    p1 = _linarith_split(macro, claim, used + [h1, _unfold_if(t, True, h1)], depth + 1,
                         done + (t,)).implies_intr(cond)
    h2 = ProofTerm.assume(Not(cond))
    p2 = _linarith_split(macro, claim, used + [h2, _unfold_if(t, False, h2)], depth + 1,
                         done + (t,)).implies_intr(Not(cond))
    return logic.apply_theorem("classical_cases", p1, p2, concl=claim)


def _condition(t: Term) -> Term:
    """The condition ``c`` of the ``if`` in the definition of ``t`` (``0 ≤ x``, ``a ≤ b``)."""
    lemma = ProofTerm.theorem(IF_DEFINED[t.head.name])
    inst = matcher.first_order_match(lemma.prop.lhs, t)
    return lemma.prop.rhs.subst(inst).fun.fun.arg


def _conjuncts(facts: list[ProofTerm]) -> list[ProofTerm]:
    """The facts with every conjunction replaced by its parts (``∃k. a ∧ b`` unpacked by
    ``choose`` gives one fact ``a ∧ b``, and arithmetic wants ``a``)."""
    out: list[ProofTerm] = []
    for f in facts:
        if f.prop.is_conj():
            out += _conjuncts([logic.apply_theorem(lem, f) for lem in ("conjD1", "conjD2")])
        else:
            out.append(f)
    return out


def _linear_core(T: str) -> linear.Core:
    """The macro of the type ``T`` with the facts of :func:`_nat_extras`, checked."""
    macro = LINARITH[T][0]

    def core(goal: Term, facts: list[ProofTerm]) -> ProofTerm:
        work.spend_on(facts, work.LINEAR_CALL)
        pool = facts + (_nat_extras(goal, facts) if T == "nat" else [])
        pt = ProofTerm(macro, args=goal, prevs=pool)
        pt.check(rpt=ProofReport())
        return pt
    return core


def linear_proof(claim: Term, facts: list[ProofTerm]) -> ProofTerm:
    """``claim``, also a negation or a conjunction, by :mod:`holpy.pyproof.linear`."""
    facts = _conjuncts(facts)
    try:
        pt = linear.prove(claim, facts, _linear_core, lambda T: LINARITH[T][1])
    except Exception:
        T = _tname(claim)
        if not claim.is_not() or not _if_defined(claim, facts, str(T)):
            raise
        known = _arith_facts(T, facts) + [ProofTerm.assume(claim.arg)]  # splits on abs, max, min
        bot = _linarith_split(LINARITH[T][0], false, known)
        pt = logic.apply_theorem("negI", bot.implies_intr(claim.arg))
    pt.check(rpt=ProofReport())
    return pt


def _resolve_linarith(c: _Compiler, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                      facts: list[ProofTerm]) -> ProofTerm:
    """``by(linarith, facts...)``: linear arithmetic over nat, int, rat or real (kernel-checked)."""
    if claim == false:  # facts that contradict each other, at whichever type they do
        return _linarith_contradiction(c, st, cited or facts)
    if claim.is_conj():  # each part by itself
        return logic.apply_theorem("conjI", _resolve_linarith(c, st, claim.arg1, cited, facts),
                                   _resolve_linarith(c, st, claim.arg, cited, facts))
    macro = LINARITH.get(_tname(claim), (None,))[0]
    if macro is None:
        raise PyProofError(f"{c.loc(st)}: by(linarith) proves numeric comparisons, their "
                           f"negations and conjunctions of these (or False from contradictory "
                           f"ones), not `{claim}`")
    given = _conjuncts(cited or facts)
    used = _arith_facts(_tname(claim), given)
    try:
        pt = _linarith_split(macro, claim, used)  # case splits for what the macros cannot read
        pt.check(rpt=ProofReport())
    except Exception as err:
        if macro == "real_linarith" and any(nonlinear.is_nonlinear(t)
                                            for t in [claim] + [f.prop for f in used]):
            # products in the claim or facts: the same, with them multiplied out
            # (`0 <= (x - y) * (x - y)` gives x*x, x*y, y*y as unknowns)
            try:
                pt = nonlinear.prove(claim, used, products=False)
                pt.check(rpt=ProofReport())
                return pt
            except Exception:
                pass
        try:  # negations, disequalities, casts of nats to the reals
            return linear_proof(claim, given)
        except Exception as other:
            why = cause(other if claim.is_not() else err)
        if cited and _tname(claim) == "real":
            used = _arith_facts("nat", given) + used
        shown = "\n".join(f"    - {f.prop}" for f in used) or "    (none)"
        raise PyProofError(f"{c.loc(st)}: by(linarith) failed on `{ast.unparse(st.test)}`: "
                           f"{why}\n  facts given to linarith:\n{shown}") from None
    return pt


def _linarith_contradiction(c: _Compiler, st: ast.Assert, facts: list[ProofTerm]
                            ) -> ProofTerm:
    """``False`` from comparisons that cannot all hold."""
    used = _conjuncts(facts)
    for T in ("real", "nat", "int", "rat"):
        macro, mine = LINARITH[T][0], _arith_facts(T, used)
        if not any(_tname(f.prop) == T for f in mine):
            continue
        try:
            pt = _linarith_split(macro, false, mine)
            pt.check(rpt=ProofReport())
            if pt.prop == false:
                return pt
        except Exception:
            continue
    try:
        return linear_proof(false, used)
    except Exception:
        pass
    shown = "\n".join(f"    - {f.prop}" for f in used if _tname(f.prop) in LINARITH)
    raise PyProofError(f"{c.loc(st)}: by(linarith) failed on `{ast.unparse(st.test)}`: the facts "
                       f"do not contradict each other linearly\n  facts given to linarith:\n"
                       f"{shown or '    (none)'}")


def _nlinarith_applies(c: _Compiler, claim: Term, facts: list[ProofTerm]) -> bool:
    T = _tname(claim)
    return (T == "real" or T in EMBEDDINGS) and (
        nonlinear.is_nonlinear(claim) or any(_tname(f.prop) == T
                                             and nonlinear.is_nonlinear(f.prop) for f in facts))


def _resolve_nlinarith(c: _Compiler, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                       facts: list[ProofTerm]) -> ProofTerm:
    """``by(nlinarith, facts...)``: ``by(linarith)`` with the pairwise products of the facts
    and the negated claim, and the squares written in them (see :mod:`.nonlinear`)."""
    if _tname(claim) in EMBEDDINGS:
        return _embedded_nlinarith(c, st, claim, _conjuncts(cited or facts))
    if _tname(claim) != "real":
        raise PyProofError(f"{c.loc(st)}: by(nlinarith) proves comparisons and equations of int, "
                           f"rat and real, "
                           f"not `{ast.unparse(st.test)}`")
    used = [f for f in _conjuncts(cited or facts) if _tname(f.prop) == "real"]
    hints = getattr(c, "hints", None)
    if hints:  # the hint facts first, then the structured search (see .realarith)
        try:
            try:
                pt = nonlinear.prove(claim, [realarith.hint_fact(h) for h in hints] + used)
                pt.check(rpt=ProofReport())
                return pt
            except Exception:
                pass
            pt = realarith.prove(claim, used, hints)  # retries without the hints
            pt.check(rpt=ProofReport())
            return pt
        except Exception as err:
            try:
                pt = nonlinear.prove(claim, used)
                pt.check(rpt=ProofReport())
                return pt
            except Exception:
                pass
            why = str(err) if isinstance(err, realarith.ArithFail) else cause(err)
            shown = ", ".join(f"0 <= ({h}) * ({h})" for h in hints)
            raise PyProofError(
                f"{c.loc(st)}: by(nlinarith) failed on `{ast.unparse(st.test)}` with the "
                f"hints {shown}: {why}") from None
    try:
        pt = nonlinear.prove(claim, used)
        pt.check(rpt=ProofReport())
    except Exception as err:
        try:  # quotients, roots and defining equations (see .realarith)
            pt = realarith.prove(claim, used)
            pt.check(rpt=ProofReport())
            return pt
        except Exception:
            pass
        why = (str(err) if isinstance(err, nonlinear.NlinarithException) else
               "no linear combination of the facts, their products and squares refutes "
               "the negated claim")
        raise PyProofError(
            f"{c.loc(st)}: by(nlinarith) failed on `{ast.unparse(st.test)}`: {why}\n"
            f"  (a square that is not written in the facts can be given as a hint: "
            f"`by(nlinarith, x - y)` adds 0 <= (x - y) * (x - y), the same as the fact "
            f"`a: 0 <= (x - y) * (x - y) = L.real_le_square`)") from None
    return pt


def _embedded_nlinarith(c: _Compiler, st: ast.Assert, claim: Term, facts: list[ProofTerm]
                        ) -> ProofTerm:
    """``by(nlinarith)`` on int and rat: the facts and the negated claim are moved to the
    reals (:mod:`holpy.macros.embedded`) and refuted there."""
    T = _tname(claim)
    try:
        pt = embedded_linarith(T, claim, _arith_facts(T, facts),
                               lambda moved: nonlinear.prove(false, moved))
        pt.check(rpt=ProofReport())
        return pt
    except Exception as err:
        why = (str(err) if isinstance(err, nonlinear.NlinarithException) else
               "no linear combination of the facts, their products and squares refutes "
               "the negated claim")
        raise PyProofError(
            f"{c.loc(st)}: by(nlinarith) failed on `{ast.unparse(st.test)}`: {why}") from None


def _resolve_ring(c: _Compiler, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                  facts: list[ProofTerm]) -> ProofTerm:
    """``by(ring)``: an equation of nat by the ring normaliser ``nat_norm``, of int and rat by
    ``int_ring`` and ``rat_ring`` (their embedding in the reals), of real by
    ``semiring_norm`` with the commutativity, associativity and distributivity laws
    (``REAL_RING_LAWS``, those the theory has). Both bring the two sides to a normal form
    and expand to primitive steps. For real, numeral coefficients and subtraction are handled
    (``3*x``, ``x*2``, ``x - y``); an identity that is false as a polynomial identity is
    reported as not closed, not passed on to linarith. Laws inherited from the real theory:
    ``real_mult_comm`` and ``real_add_ldistrib`` have no proof there (axioms of the library)."""
    shown = ast.unparse(st.test)
    if not (claim.is_equals() and _tname(claim) in LINARITH):
        raise PyProofError(f"{c.loc(st)}: by(ring) proves equations of nat, int, rat or real, not `{shown}`")
    try:
        if _tname(claim) == "nat":
            pl, pr = expand_powers(claim.lhs), expand_powers(claim.rhs)
            goal = Eq(pl.rhs, pr.rhs)
            pt = ProofTerm("nat_norm", args=goal)
            if goal != claim:  # back from the written-out powers to the claim
                pt = pl.transitive(pt).transitive(pr.symmetric())
        else:
            pt = ProofTerm(f"{_tname(claim)}_ring", args=claim)
        pt.check(rpt=ProofReport())
    except Exception as err:
        extra = ("\n  (for real, by(ring) proves identities of commutative-ring arithmetic with "
                 "numeral coefficients; the two sides must agree as polynomials)"
                 if _tname(claim) == "real" else "")
        why = cause(err)
        sides = re.search(r"not equal as polynomials:\n  (.*)\n  (.*)$", why)
        if sides:  # the normal forms differ: show them
            why = (f"the two sides are different polynomials\n    left:  {sides.group(1)}"
                   f"\n    right: {sides.group(2)}")
        raise PyProofError(f"{c.loc(st)}: by(ring) failed on `{shown}`: {why}{extra}") from None
    return pt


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
    trusted = _trusted_macros(pt)
    if trusted:  # e.g. nat_eval, which the normaliser uses for numerals of nat: trusted,
        # not expanded to primitive steps, so not for by(auto); the next solver (ring)
        # may close the claim by primitive steps instead
        raise PyProofError(f"needs the trusted macro(s) {', '.join(sorted(trusted))}")
    return pt


def _trusted_macros(pt: ProofTerm) -> set[str]:
    """The macros in ``pt`` that the kernel evaluates instead of expanding (level 0 or none).
    Walks the whole term: ``ProofTerm.check`` skips nodes already checked, and the
    normaliser's cache hands out checked nodes, so a report would miss them."""
    out: set[str] = set()
    seen: set[int] = set()
    todo = [pt]
    while todo:
        p = todo.pop()
        if id(p) in seen:
            continue
        seen.add(id(p))
        todo.extend(p.prevs)
        if p.rule in ("atom", "sorry", "variable", "theorem") or p.rule in primitive_deriv:
            continue
        macro = theory.get_macro(p.rule)
        if macro.level is not None and macro.level <= 0:
            out.add(p.rule)
    return out


def _beta_applies(c: _Compiler, claim: Term, facts: list[ProofTerm]) -> bool:
    return beta_norm_conv().get_proof_term(claim).th.concl.arg != claim


def _beta_run(c: _Compiler, st: ast.Assert, claim: Term, cited: list[ProofTerm],
              facts: list[ProofTerm]) -> ProofTerm:
    """A claim with beta redexes, ``(lambda y: f(g(y)))(x) == f(g(x))``: prove its beta
    normal form with the other solvers, then rewrite back."""
    eq = beta_norm_conv().get_proof_term(claim)  # claim = normal form
    norm = eq.th.concl.arg
    errors: list[str] = []
    sub = _try_solvers(c, st, norm, cited, facts, errors, record=False)
    if sub is None:
        raise PyProofError(f"{norm} is not closed by the other solvers")
    return eq.symmetric().equal_elim(sub)


register_auto_solver("beta", _beta_applies, _beta_run)
def _arith_condition(c: _Compiler, need: Term, facts: list[ProofTerm]) -> ProofTerm | None:
    """A premise of an instantiated ``∀`` fact: from the facts, or by linear arithmetic."""
    got = c.discharge(need, facts, 1, [])
    if got is not None:
        return got
    macro = LINARITH.get(_tname(need), (None,))[0]
    if macro is None or not (need.is_less_eq() or need.is_less() or need.is_equals()):
        return None
    try:
        used = _arith_facts(_tname(need), facts)
        pt = _linarith_split(macro, need, used)
        pt.check(rpt=ProofReport())
        return pt
    except Exception:
        return None


def _needs_prenex(t: Term) -> bool:
    _, body = t.strip_forall()
    prems, concl = body.strip_implies()
    return bool(prems) and concl.is_forall()


def _prenex(f: ProofTerm) -> ProofTerm:
    """``∀xs. P ⟶ ∀i. Q`` as ``∀xs i. P ⟶ Q`` (``i`` is fresh, so not free in ``P``), by
    kernel steps; applied until the fact is in prenex form."""
    while _needs_prenex(f.prop):
        xs, body = f.prop.strip_forall()
        prems, concl = body.strip_implies()
        taken = {v.name for v in f.prop.get_vars()} | {v.name for v in xs}
        pt = f
        for x in xs:
            pt = pt.forall_elim(x)
        hyps = [ProofTerm.assume(p) for p in prems]
        for h in hyps:
            pt = pt.implies_elim(h)
        i0 = concl.arg.var_name
        name = i0
        while name in taken:
            name += "'"
        i = Var(name, concl.arg.var_T)
        pt = pt.forall_elim(i)
        for p in reversed(prems):
            pt = pt.implies_intr(p)
        pt = pt.forall_intr(i)
        for x in reversed(xs):
            pt = pt.forall_intr(x)
        f = pt
    return f


def _is_iff(f: ProofTerm) -> bool:
    body = f.prop.strip_forall()[1]
    return body.is_equals() and body.lhs.get_type() == BoolType


def _iff_halves(f: ProofTerm) -> list[ProofTerm]:
    """For a fact ``∀xs. P ⟷ Q``, the two facts ``∀xs. P ⟶ Q`` and ``∀xs. Q ⟶ P``."""
    if not _is_iff(f):
        return []
    xs, body = f.prop.strip_forall()
    pt = f
    for x in xs:
        pt = pt.forall_elim(x)
    out = []
    for eq in (pt, pt.symmetric()):
        p = eq.prop.lhs
        g = eq.equal_elim(ProofTerm.assume(p)).implies_intr(p)
        for x in reversed(xs):
            g = g.forall_intr(x)
        out.append(g)
    return out


def _instance_run(c: _Compiler, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                  facts: list[ProofTerm]) -> ProofTerm:
    """An instance of a ``∀``/``⟶`` fact, e.g. ``P(m)`` from ``∀n. N <= n ⟶ P n``: the
    claim fixes the variables, each condition comes from the facts or by linear arithmetic
    (``N <= N + 1``)."""
    if claim.is_forall():  # `∀x. Q`: prove Q for a fresh x
        x = Var(claim.arg.var_name, claim.arg.var_T)
        taken = {v.name for f in facts for v in f.prop.get_vars()} | {
            v.name for v in claim.get_vars()}
        while x.name in taken:
            x = Var(x.name + "'", x.T)
        return _instance_run(c, st, claim.arg.subst_bound(x), cited, facts).forall_intr(x)
    if claim.is_implies():  # `P ⟶ Q`: prove Q with P assumed
        hyp = ProofTerm.assume(claim.arg1)
        old_scope = getattr(c, "scope_facts", None)
        c.scope_facts = list(old_scope or []) + [hyp]
        try:
            return _instance_run(c, st, claim.arg, cited, list(facts) + [hyp]).implies_intr(
                claim.arg1)
        finally:
            c.scope_facts = old_scope
    pool = list(_given(c, cited, facts))  # conjunctions split, modus ponens saturated
    # conditions may come from any fact in scope, not only from the cited ones
    everything = list(_given(c, [], list(getattr(c, 'scope_facts', None) or []) + list(facts)))
    pool = [_prenex(f) if _needs_prenex(f.prop) else f for f in pool]
    for f in list(pool):
        pool += _iff_halves(f)  # `∀x. P ⟷ Q` also serves as `P ⟶ Q` and `Q ⟶ P`
    for f in pool:
        if not (f.prop.is_forall() or f.prop.is_implies()):
            continue
        rule = as_rule(f, curry=True)
        try:
            inst = matcher.first_order_match(rule.concl, claim)
        except matcher.MatchException:
            continue
        if any(v.name not in inst for v in rule.bound):
            continue
        leaves = []
        for pat in rule.pats:
            need = beta(pat.subst(inst))
            leaf = _arith_condition(c, need, everything) if not need.get_svars() else None
            if leaf is None:
                break
            leaves.append(leaf)
        else:
            return beta_pt(rule.apply(inst, leaves))
    raise PyProofError("no ∀ fact has the claim as an instance with provable conditions")


register_auto_solver("simp", lambda c, claim, facts: True, _simp_run)
register_auto_solver("auto.solve", lambda c, claim, facts: True, _solve_run)
register_auto_solver("ring", lambda c, claim, facts: claim.is_equals() and _tname(claim) in LINARITH,
                     _resolve_ring)
def _linarith_applies(c: _Compiler, claim: Term, facts: list[ProofTerm]) -> bool:
    if _tname(claim) not in LINARITH:
        return False
    # more real abs/max/min terms than linarith splits on: by(arith) below searches them
    return _tname(claim) != "real" or len(_if_defined(claim, facts, "real")) <= SPLIT_SUBTRACTIONS


register_auto_solver("linarith", _linarith_applies, _resolve_linarith)
def _eventually_run(c: _Compiler, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                    facts: list[ProofTerm]) -> ProofTerm:
    got = eventually.intro(claim, cited or facts)
    if got is None:
        raise PyProofError("no ∀ fact or eventually facts give it")
    return got


register_auto_solver("eventually", lambda c, claim, facts: eventually.is_ev(claim),
                     _eventually_run)
def _taut_applies(c: _Compiler, claim: Term, facts: list[ProofTerm]) -> bool:
    def prop(t: Term) -> bool:
        return t.is_not() or t.is_conj() or t.is_disj() or t.is_implies() or _is_iff_term(t)
    return prop(claim) or any(prop(f.prop) for f in facts)


def _is_iff_term(t: Term) -> bool:
    return t.is_equals() and t.arg1.get_type() == BoolType


def _taut_run(c: _Compiler, st: ast.Assert, claim: Term, cited: list[ProofTerm],
              facts: list[ProofTerm]) -> ProofTerm:
    """Propositional reasoning over the facts (:mod:`holpy.pyproof.taut`): iff, negation,
    case splits on disjunctions, implications and iffs, with ground equations substituted
    into literals."""
    try:
        return taut.prove(claim, list(cited or facts))
    except taut.TautFail as err:
        raise PyProofError(f"no propositional proof ({err})") from None


register_auto_solver("taut", _taut_applies, _taut_run)
register_auto_solver("instance", lambda c, claim, facts: any(
    f.prop.is_forall() or f.prop.is_implies() or f.prop.is_conj() or _is_iff(f)
    for f in facts), _instance_run)
def _arith_applies(c: _Compiler, claim: Term, facts: list[ProofTerm]) -> bool:
    return realarith.wants(claim, [f.prop for f in facts]) or bool(getattr(c, "hints", None))


@register_resolver("arith")
def _resolve_arith(c: _Compiler, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                   facts: list[ProofTerm]) -> ProofTerm:
    """``by(arith, facts..., hints...)``: real arithmetic with logical structure, case splits
    on ``abs``/``max``/``min`` and disequalities, defining equations substituted, quotients
    and square roots with known signs, and square hints (see :mod:`.realarith`)."""
    used = [f for f in _conjuncts(cited or facts)
            if _tname(f.prop) == "real" or f.prop.get_type() == BoolType]
    hints = getattr(c, "hints", None)
    try:
        pt = realarith.prove(claim, used, hints)
        pt.check(rpt=ProofReport())
    except Exception as err:
        if linear.compared_type(claim) in LINARITH and not hints:
            try:  # the other number types, casts
                return linear_proof(claim, cited or facts)
            except Exception:
                pass
        why = str(err) if isinstance(err, realarith.ArithFail) else cause(err)
        if hints:
            shown = ", ".join(f"0 <= ({h}) * ({h})" for h in hints)
            raise PyProofError(f"{c.loc(st)}: by(arith) failed on `{ast.unparse(st.test)}` "
                               f"with the hints {shown}: {why}") from None
        raise PyProofError(
            f"{c.loc(st)}: by(arith) failed on `{ast.unparse(st.test)}`: {why}\n"
            f"  (a square the facts do not mention can be given as a hint: "
            f"`by(arith, x - y)` adds 0 <= (x - y) * (x - y))") from None
    return pt


register_auto_solver("arith", _arith_applies, _resolve_arith)
# last: it only adds something where linarith failed, and is the slowest to fail
register_auto_solver("nlinarith", _nlinarith_applies, _resolve_nlinarith)


def _congruence_run(c: _Compiler, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                    facts: list[ProofTerm]) -> ProofTerm:
    got = congruence(claim, cited or facts)
    if got is None:
        raise PyProofError("the equations among the facts do not give the claim")
    return got


register_auto_solver("congruence", lambda c, claim, facts: any(f.prop.is_equals() for f in facts),
                     _congruence_run)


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


def _try_solvers(c: _Compiler, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                 facts: list[ProofTerm], errors: list[str], record: bool = True
                 ) -> ProofTerm | None:
    """The first registered solver that closes ``claim`` (relevant facts first, then all).
    The solvers read the sort invariants of the scope from ``c.scope_facts``."""
    pools = [cited] if cited else [_relevant(claim, facts), facts]
    for pool in pools:
        for solver in AUTO_SOLVERS:
            if not solver.applies(c, claim, pool):
                continue
            work.spend(work.SOLVER_CALL)  # raises when by(auto) as a whole has to stop
            try:
                with work.limited(work.SOLVER_STEPS):
                    pt = solver.run(c, st, claim, cited, pool)
                if pt.prop != claim:
                    continue
            except Exception as err:  # solvers signal failure in several ways
                errors.append(f"{solver.name}: {cause(err).splitlines()[0]}".rstrip())
                continue
            if record:
                c.auto_steps.append((st.lineno, solver.name))
            return pt
    return None


#: Most case splits ``by(auto)`` makes on disjunctive facts, nested.
AUTO_DISJ_SPLITS = 2


def _negation_of(a: Term, b: Term) -> bool:
    return (b.is_not() and b.arg == a) or (a.is_not() and a.arg == b)


def _resolve_units(pool: list[ProofTerm]) -> list[ProofTerm]:
    """Unit resolution: from a fact ``A | B`` and a fact that negates ``A`` (``¬A``, or
    ``X`` for ``A = ¬X``), the fact ``B``; and the same for ``B``. Repeated until nothing
    new follows. Returns the new facts."""
    new: list[ProofTerm] = []
    props = {f.prop for f in pool}
    changed = True
    while changed:
        changed = False
        for f in pool + new:
            if not f.prop.is_disj():
                continue
            for k, (side, other) in enumerate(((f.prop.arg1, f.prop.arg),
                                               (f.prop.arg, f.prop.arg1))):
                if other in props:
                    continue
                neg = next((g for g in pool + new if _negation_of(side, g.prop)), None)
                if neg is None:
                    continue
                h = ProofTerm.assume(side)
                false_ = (logic.apply_theorem("negE", neg, h) if neg.prop.is_not()
                          else logic.apply_theorem("negE", h, neg))
                dead = logic.apply_theorem("falseE", false_, concl=other).implies_intr(side)
                keep = ProofTerm.assume(other).implies_intr(other)
                imps = (dead, keep) if k == 0 else (keep, dead)
                got = logic.apply_theorem("disjE", f, *imps, concl=other)
                new.append(got)
                props.add(other)
                changed = True
    return new


def _auto_disjunctions(c: _Compiler, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                       facts: list[ProofTerm], depth: int = 0) -> ProofTerm | None:
    """``claim`` from the facts with their disjunctions used: first by unit resolution,
    then by a case split on a disjunctive fact (at most :data:`AUTO_DISJ_SPLITS` nested),
    each branch closed by the solvers."""
    pool = list(cited or facts)
    units = _resolve_units(pool)
    if units:
        more = pool + units
        got = c.from_false(claim, more) or next((u for u in units if u.prop == claim), None) \
            or _try_solvers(c, st, claim, more if cited else [], more, [], record=False)
        if got is not None:
            return got
        pool = more
    if depth >= AUTO_DISJ_SPLITS:
        return None
    for f in pool:
        if not f.prop.is_disj():
            continue
        branches = []
        for side in (f.prop.arg1, f.prop.arg):
            h = ProofTerm.assume(side)
            rest = [g for g in pool if g is not f] + [h]
            got = c.from_false(claim, rest) or (h if side == claim else None) \
                or _try_solvers(c, st, claim, rest if cited else [], rest, [], record=False) \
                or _auto_disjunctions(c, st, claim, rest if cited else [], rest, depth + 1)
            if got is None:
                break
            branches.append(got.implies_intr(side))
        else:
            return logic.apply_theorem("disjE", f, *branches, concl=claim)
    return None


@register_resolver("auto")
def _resolve_auto(c: _Compiler, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                  facts: list[ProofTerm]) -> ProofTerm:
    """``by(auto)``: the registered elementary solvers in order (``simp``, ``auto.solve``,
    ``ring``, ``linarith``). Everything is expanded to primitive kernel steps when checked,
    so none of this is an oracle. The solver that closes the step is recorded and shown in
    the report. With no cited facts, the facts sharing a name with the claim are tried
    first, then all facts in scope."""
    errors: list[str] = []
    try:
        with work.limited(work.AUTO_STEPS):
            got = _auto(c, st, claim, cited, facts, errors)
    except work.WorkLimit as err:
        errors.append(f"by(auto) as a whole: {err}")
        got = None
    if got is not None:
        return got
    given = _given(c, cited, facts)
    shown = [f"    - {f.prop}" for f in given[:10]]
    if len(given) > 10:
        shown.append(f"    (+{len(given) - 10} more)")
    tried = "\n".join(f"    {e}" for e in dict.fromkeys(errors))
    if any("the work limit" in e for e in errors):
        tried += ("\n  a solver that stops at the work limit may succeed with less to search: "
                  "cite the facts this step needs, `by(auto, h)`, or name the solver, "
                  "`by(taut, h)`, which has no work limit")
    raise PyProofError(f"{c.loc(st)}: cannot show `{ast.unparse(st.test)}`\n  by(auto) could "
                       f"not close the claim; solvers tried:\n{tried}\n  facts given to "
                       f"the solvers:\n{chr(10).join(shown) or '    (none)'}")


def _auto(c: _Compiler, st: ast.Assert, claim: Term, cited: list[ProofTerm],
          facts: list[ProofTerm], errors: list[str]) -> ProofTerm | None:
    """The proof :func:`_resolve_auto` finds, or None with what the solvers said in ``errors``."""
    got = c.from_false(claim, cited or facts)  # ex falso: a False fact proves any claim
    if got is not None:
        c.auto_steps.append((st.lineno, "false"))
        return got
    got = _try_solvers(c, st, claim, cited, facts, errors)
    if got is None and claim.is_disj():  # one level: any disjunct a solver closes
        for k, side in enumerate((claim.arg1, claim.arg)):
            sub = _try_solvers(c, st, side, cited, facts, [], record=False)
            if sub is not None:
                lem = "disjI1" if k == 0 else "disjI2"
                got = logic.apply_theorem(lem, sub, concl=claim)
                c.auto_steps.append((st.lineno, "disjunct"))
                break
    if got is None and any(f.prop.is_disj() for f in (cited or facts)):
        got = _auto_disjunctions(c, st, claim, cited, facts)
        if got is not None:
            c.auto_steps.append((st.lineno, "disjunction"))
    return got


#: Library theorems the linarith and auto resolvers cite directly (the macros they build declare their own).
#: Declared for the report of what automation cites (holpy.pyproof.basis); a
#: theorem cited outside it is listed there, never refused. Pinned to the theory
#: that stores each name.
RESOLVER_BASIS = {
    "logic_base": (
        "classical_cases", "conjD1", "conjD2", "disjE", "disjI1", "disjI2", "falseE",
        "if_P", "if_not_P", "negE", "resolution",
    ),
    "nat": (
        "add_1_right", "le_1_1", "le_1_2", "lt_imp_le", "max_def", "min_def", "not_le",
        "sub_add", "sub_eq_0",
    ),
    "real": (
        "abs_def", "real_add_assoc", "real_add_comm", "real_add_ldistrib", "real_add_rdistrib",
        "real_mult_assoc", "real_mult_comm", "real_poly_neg1", "real_poly_neg2",
    ),
}

for _tactic in ("linarith", "auto"):
    for _home, _names in RESOLVER_BASIS.items():
        declare_basis(_tactic, _home, _names)
