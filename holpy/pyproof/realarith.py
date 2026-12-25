"""Real arithmetic with logical structure, case splits and preprocessing: ``by(arith)``.

``by(linarith)`` and ``by(nlinarith)`` read comparisons only. This module proves real claims
that need a little more around them, and every step is a kernel step:

* **Logical structure.** The claim may be a conjunction, implication, iff or negation of
  comparisons; it is taken apart, and what is left is refuted from its negation. Facts that
  are disjunctions, implications, iffs, negated conjunctions or disequalities ``a ≠ b``
  (as ``a < b`` or ``b < a``) are split into cases. So ``a == b | a < b | b < a`` holds.
* **``abs``, ``max``, ``min``.** Each is unfolded in two cases, the condition of its ``if``
  definition and its negation.
* **Defining equations.** A fact ``x = t`` (``x`` a variable not in ``t``) is substituted
  into the other facts and the claim, so products of ``x`` become polynomials in ``t``.
* **Division.** For each ``p / q`` whose denominator has a known sign (proved by
  :func:`positivity` or linear arithmetic), the facts ``p / q * q = p`` and the sign of
  ``q`` are added (``1/a > 0`` from ``a > 0``). The quotient is then an unknown like any other.
* **Square roots.** For each ``sqrt t`` with ``0 ≤ t`` provable, ``0 ≤ sqrt t`` and
  ``sqrt t ^ 2 = t`` are added (``0 < sqrt t`` when ``0 < t``).
* **Hints.** Each hint term ``h`` adds ``0 ≤ h * h``: ``by(nlinarith, x - y)`` proves
  ``2*x*y <= x*x + y*y``.

Each case (leaf) is refuted by linear arithmetic on the ring normal forms of the facts, and,
when that fails and something is non-linear, with the pairwise products of the facts as in
:mod:`.nonlinear`. At most :data:`ARITH_MAX_LEAVES` cases are explored.
"""

from __future__ import annotations

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Eq, Implies, Lambda, Not, Term, Var, false
from holpy.kernel.type import BoolType, RealType
from holpy.logic import logic
from holpy.logic.conv import (beta_norm_conv)
from holpy.macros.linarith import LinarithException
from holpy.macros.polyarith import is_real_fact, prove_by_plan
from holpy.pyproof import nonlinear
from holpy.pyproof.work import LINEAR_CALL, spend_on

#: Most cases (leaves of the case splits) refuted for one claim.
ARITH_MAX_LEAVES = 64

#: Functions defined by an ``if`` (``abs_def``, ``max_def``, ``min_def``).
_IF_DEFINED = ("abs", "max", "min")


class ArithFail(Exception):
    """No proof found."""


# ---------------------------------------------------------------------------- small helpers

def _real(t: Term) -> bool:
    return t.get_type() == RealType


def _is_cmp(t: Term) -> bool:
    return ((t.is_less_eq() or t.is_less() or t.is_greater_eq() or t.is_greater())
            and _real(t.arg)) or (t.is_equals() and _real(t.lhs))


def _is_iff(t: Term) -> bool:
    return t.is_equals() and t.lhs.get_type() == BoolType


def _lin_refute(facts: list[ProofTerm], products: bool, goal: Term = false) -> ProofTerm:
    """``goal`` (``false`` or a real comparison) from the real comparisons among ``facts`` as
    one ``real_poly_cert`` line; with ``products`` the search may use their pairwise products
    (as in ``nlinarith``, the last facts, the most specific ones, if there are too many)."""
    facts = [f for f in facts if is_real_fact(f.prop)]
    spend_on(facts, LINEAR_CALL * (len(facts) if products else 1))
    pairs = None
    if products:
        facts = facts + nonlinear.square_facts([f.prop for f in facts])
        n = sum(nonlinear.n_signs(f.prop) for f in facts)
        top = range(n)[::-1][:nonlinear.NLINARITH_MAX_FACTS]
        pairs = [(i, j) for k, i in enumerate(top) for j in top[k:]]
    try:
        return prove_by_plan(goal, facts, pairs)
    except LinarithException:
        raise ArithFail("no linear combination refutes the facts") from None


def _derive(goal: Term, facts: list[ProofTerm], products: bool = False) -> ProofTerm | None:
    """``goal`` (a real comparison) from the facts by linear arithmetic, or None."""
    try:
        return _lin_refute(facts, products, goal)
    except Exception:
        return None


def _zero() -> Term:
    from holpy.kernel.term import Real
    return Real(0)


# ---------------------------------------------------------------------------- positivity

def positivity(t: Term, facts: list[ProofTerm], strict: bool) -> ProofTerm | None:
    """``0 < t`` (``strict``) or ``0 ≤ t`` from the shape of ``t``: sums, products,
    quotients, powers, squares and square roots of terms whose sign follows, numerals, and
    atoms whose sign follows linearly from the facts. None if no proof is found."""
    zero = _zero()
    if strict:
        if t.is_times():
            a = positivity(t.arg1, facts, True)
            b = a and positivity(t.arg, facts, True)
            if b:
                return logic.apply_theorem("real_lt_mul", a, b)
        elif t.is_comb("real_divide", 2):
            a = positivity(t.arg1, facts, True)
            b = a and positivity(t.arg, facts, True)
            if b:
                return logic.apply_theorem("real_lt_div", a, b)
        elif t.is_nat_power():
            a = positivity(t.arg1, facts, True)
            if a:
                return logic.apply_theorem("real_pow_lt", a, concl=zero < t)
        elif t.is_comb("sqrt", 1):
            a = positivity(t.arg, facts, True)
            if a:
                return logic.apply_theorem("sqrt_pos_lt", a)
        elif t.is_plus():  # one summand positive, the other non-negative
            for x, y in ((t.arg1, t.arg), (t.arg, t.arg1)):
                a = positivity(x, facts, True)
                b = a and positivity(y, facts, False)
                if b:
                    return _derive(zero < t, [a, b])
    else:
        if t.is_times():
            if t.arg1 == t.arg:
                return ProofTerm.theorem("real_le_square").substitution(x=t.arg)
            a = positivity(t.arg1, facts, False)
            b = a and positivity(t.arg, facts, False)
            if b:
                return logic.apply_theorem("real_le_mul", a, b)
        elif t.is_nat_power():
            if t.arg.is_number() and t.arg.dest_number() == 2:
                return ProofTerm.theorem("real_le_pow_2").substitution(x=t.arg1)
            a = positivity(t.arg1, facts, False)
            if a:
                return logic.apply_theorem("real_pow_le", a, concl=zero <= t)
        elif t.is_comb("sqrt", 1):
            a = positivity(t.arg, facts, False)
            if a:
                return logic.apply_theorem("sqrt_pos_le", a)
        elif t.is_plus():
            a = positivity(t.arg1, facts, False)
            b = a and positivity(t.arg, facts, False)
            if b:
                return logic.apply_theorem("real_le_add", a, b)
        elif t.is_comb("real_divide", 2) or t.is_comb("abs", 1):
            s = positivity(t, facts, True) if t.is_comb("real_divide", 2) else None
            if s is not None:
                return logic.apply_theorem("real_lt_imp_le", s)
        got = positivity(t, facts, True) if not t.is_var() else None
        if got is not None:
            return logic.apply_theorem("real_lt_imp_le", got)
    return _derive((zero < t) if strict else (zero <= t), facts)


# ---------------------------------------------------------------------------- preprocessing

def _subterms(ts: list[Term]) -> list[Term]:
    out: list[Term] = []
    stack = list(reversed(ts))
    while stack:
        u = stack.pop()
        if u not in out:
            out.append(u)
        if u.is_comb():
            stack += [u.arg, u.fun]
        elif u.is_abs():
            pass  # bound variables: nothing to add
    return out


def _occurs(x: Term, t: Term) -> bool:
    return x in _subterms([t])


def _subst(pt: ProofTerm, eq: ProofTerm) -> ProofTerm:
    """``P[t/x]`` from ``P`` and ``x = t``."""
    x = eq.prop.lhs
    fresh = Var("_arith_x", x.get_type())
    lam = Lambda(fresh, _abstract(pt.prop, x, fresh))
    link = ProofTerm.reflexive(lam).combination(eq).on_prop(beta_norm_conv())  # P = P[t/x]
    return link.equal_elim(pt)


def _abstract(t: Term, x: Term, fresh: Term) -> Term:
    if t == x:
        return fresh
    if t.is_comb():
        return _abstract(t.fun, x, fresh)(_abstract(t.arg, x, fresh))
    return t


def _substitute(pool: list[ProofTerm]) -> list[ProofTerm]:
    """Substitute every defining equation ``x = t`` / ``t = x`` (``x`` a real variable not
    in ``t``) into the other facts, and drop it and the facts it was substituted into."""
    pool = list(pool)
    for _ in range(len(pool)):
        for i, f in enumerate(pool):
            p = f.prop
            if not (p.is_equals() and _real(p.lhs)):
                continue
            eq = None
            if p.lhs.is_var() and not _occurs(p.lhs, p.rhs):
                eq = f
            elif p.rhs.is_var() and not _occurs(p.rhs, p.lhs):
                eq = f.symmetric()
            if eq is None:
                continue
            x = eq.prop.lhs
            if not any(_occurs(x, g.prop) for j, g in enumerate(pool) if j != i):
                continue
            pool = [g if not _occurs(x, g.prop) else _subst(g, eq)
                    for j, g in enumerate(pool) if j != i]
            break
        else:
            return pool
    return pool


def _atoms(pool: list[ProofTerm]) -> list[ProofTerm]:
    """Facts about the quotients and square roots in the facts (see the module doc)."""
    zero = _zero()
    real_facts = [f for f in pool if is_real_fact(f.prop)]
    out: list[ProofTerm] = []
    for u in _subterms([f.prop for f in pool]):
        if u.is_comb("real_divide", 2) and not u.arg.is_number():
            p, q = u.arg1, u.arg
            sign = positivity(q, real_facts, True)
            if sign is None:
                neg = _derive(q < zero, real_facts)
                if neg is None:
                    continue
                sign = neg
            h = ProofTerm.assume(Eq(q, zero))
            try:
                bot = _lin_refute([sign, h], products=False)
            except Exception:
                continue
            neq = logic.apply_theorem("negI", bot.implies_intr(h.prop))
            out.append(sign)
            out.append(ProofTerm.theorem("real_div_rmul").substitution(x=p, y=q)
                       .implies_elim(neq))
        elif u.is_comb("sqrt", 1):
            t = u.arg
            pos = positivity(t, real_facts, True)
            nn = logic.apply_theorem("real_lt_imp_le", pos) if pos else \
                positivity(t, real_facts, False)
            if nn is None:
                continue
            out.append(logic.apply_theorem("sqrt_pos_lt", pos) if pos else
                       logic.apply_theorem("sqrt_pos_le", nn))
            out.append(logic.apply_theorem("sqrt_pow_2", nn))
    return out


# ---------------------------------------------------------------------------- case splits

class _Search:
    def __init__(self, hints: list[ProofTerm]) -> None:
        self.hints = hints
        self.leaves = 0
        self.unfolding: list[Term] = []  # if-defined terms being unfolded on this path

    def simplify(self, pool: list[ProofTerm]) -> list[ProofTerm]:
        """Conjunctions split; ``¬¬A``, ``¬(A ∨ B)``, ``¬(A ⟶ B)`` pushed in."""
        out: list[ProofTerm] = []
        todo = list(pool)
        while todo:
            f = todo.pop(0)
            p = f.prop
            if p.is_conj():
                todo += [logic.apply_theorem("conjD1", f), logic.apply_theorem("conjD2", f)]
            elif p.is_not() and p.arg.is_not():
                todo.append(ProofTerm.theorem("double_neg").substitution(A=p.arg.arg)
                            .equal_elim(f))
            elif p.is_not() and p.arg.is_disj():
                a, b = p.arg.arg1, p.arg.arg
                todo.append(ProofTerm.theorem("de_morgan_thm2").substitution(A=a, B=b)
                            .equal_elim(f))
            elif p.is_not() and p.arg.is_implies():
                a, b = p.arg.arg1, p.arg.arg
                todo.append(ProofTerm.theorem("not_imp").substitution(A=a, B=b).equal_elim(f))
            elif f.prop not in [g.prop for g in out]:
                out.append(f)
        return out

    def refute(self, pool: list[ProofTerm]) -> ProofTerm:
        pool = self.simplify(pool)
        props = {f.prop: f for f in pool}
        if false in props:
            return props[false]
        for f in pool:
            if f.prop.is_not() and f.prop.arg in props:
                return logic.apply_theorem("negE", f, props[f.prop.arg])
        try:
            return _lin_refute(pool, products=False)
        except Exception:
            pass
        split = self.split(pool)
        if split is not None:
            return split
        self.leaves += 1
        if self.leaves > ARITH_MAX_LEAVES:
            raise ArithFail(f"more than {ARITH_MAX_LEAVES} cases")
        if any(nonlinear.is_nonlinear(f.prop) for f in pool if is_real_fact(f.prop)):
            try:
                return _lin_refute(pool, products=True)
            except Exception:
                pass
        raise ArithFail("a case is not refuted by linear arithmetic or products of the facts")

    def cases(self, pool: list[ProofTerm], f: ProofTerm, disj: ProofTerm) -> ProofTerm:
        """``false`` from a disjunction ``disj`` replacing the fact ``f``."""
        rest = [g for g in pool if g is not f]
        a, b = disj.prop.arg1, disj.prop.arg
        p1 = self.refute(rest + [ProofTerm.assume(a)]).implies_intr(a)
        p2 = self.refute(rest + [ProofTerm.assume(b)]).implies_intr(b)
        return logic.apply_theorem("disjE", disj, p1, p2)

    def split(self, pool: list[ProofTerm]) -> ProofTerm | None:
        for f in pool:
            p = f.prop
            if p.is_disj():
                return self.cases(pool, f, f)
            if p.is_not() and p.arg.is_conj():
                a, b = p.arg.arg1, p.arg.arg
                return self.cases(pool, f, ProofTerm.theorem("de_morgan_thm1")
                                  .substitution(A=a, B=b).equal_elim(f))
            if p.is_implies():
                a, b = p.arg1, p.arg
                return self.cases(pool, f, ProofTerm.theorem("imp_disj_eq")
                                  .substitution(A=a, B=b).equal_elim(f))
            if _is_iff(p) and not _is_cmp(p):
                a, b = p.lhs, p.rhs
                both = ProofTerm.theorem("iff_conv_conj_disj").substitution(A=a, B=b) \
                    .equal_elim(f)
                return self.refute([g for g in pool if g is not f]
                                   + [logic.apply_theorem("conjD1", both),
                                      logic.apply_theorem("conjD2", both)])
            if p.is_not() and p.arg.is_equals() and _real(p.arg.lhs):
                return self.disequality(pool, f)
        for u in _subterms([f.prop for f in pool]):
            if (u.is_comb() and any(u.head.is_const(n) for n in _IF_DEFINED) and _real(u)
                    and u not in self.unfolding
                    and len(u.args) == (1 if u.head.is_const("abs") else 2)):
                return self.unfold(pool, u)
        return None

    def disequality(self, pool: list[ProofTerm], f: ProofTerm) -> ProofTerm:
        """``a ≠ b`` as ``a < b`` or ``b < a`` (from ``a ≤ b ∨ b ≤ a``)."""
        a, b = f.prop.arg.lhs, f.prop.arg.rhs
        rest = [g for g in pool if g is not f]
        tot = ProofTerm.theorem("real_le_total").substitution(x=a, y=b)
        branches = []
        for x, y, ne in ((a, b, f), (b, a, None)):
            le = ProofTerm.assume(x <= y)
            if ne is None:  # ¬(b = a) from ¬(a = b)
                h = ProofTerm.assume(Eq(b, a))
                ne = logic.apply_theorem(
                    "negI", logic.apply_theorem("negE", f, h.symmetric()).implies_intr(Eq(b, a)))
            lt = ProofTerm.theorem("real_lt_le").substitution(x=x, y=y).symmetric() \
                .equal_elim(logic.apply_theorem("conjI", le, ne))
            branches.append(self.refute(rest + [lt]).implies_intr(x <= y))
        return logic.apply_theorem("disjE", tot, *branches)

    def unfold(self, pool: list[ProofTerm], u: Term) -> ProofTerm:
        """Cases on the condition of the ``if`` defining ``u``; in each, ``u`` is replaced by
        its value in every fact. A case whose condition is decided by the facts is the
        only one taken."""
        from holpy.pyproof.resolvers import _condition, _unfold_if
        cond = _condition(u)

        def branch(h: ProofTerm, positive: bool) -> ProofTerm:
            eq = _unfold_if(u, positive, h)
            rest = [g if not _occurs(u, g.prop) else _subst(g, eq) for g in pool]
            self.unfolding.append(u)
            try:
                return self.refute(rest + [h])
            finally:
                self.unfolding.pop()
        for positive, prop in ((True, cond), (False, Not(cond))):
            known = _derive(prop, pool) if _is_cmp(cond) else None
            if known is not None:
                return branch(known, positive)
        h1 = ProofTerm.assume(cond)
        p1 = branch(h1, True).implies_intr(cond)
        h2 = ProofTerm.assume(Not(cond))
        p2 = branch(h2, False).implies_intr(Not(cond))
        return logic.apply_theorem("classical_cases", p1, p2, concl=false)


# ---------------------------------------------------------------------------- entry points

def hint_fact(h: Term) -> ProofTerm:
    """``0 ≤ h * h``: the fact a hint term adds."""
    return ProofTerm.theorem("real_le_square").substitution(x=h)


def prove(goal: Term, facts: list[ProofTerm], hints: list[Term] | None = None) -> ProofTerm:
    """``goal`` from the facts (see the module doc); raises :class:`ArithFail`."""
    if hints:  # a hint that does not help must not crowd out the facts that do
        try:
            return _goal(_Search([hint_fact(h) for h in hints]), goal, list(facts))
        except ArithFail as err:
            try:
                return _goal(_Search([]), goal, list(facts))
            except ArithFail:
                raise err from None
    return _goal(_Search([]), goal, list(facts))


def _goal(s: _Search, goal: Term, facts: list[ProofTerm]) -> ProofTerm:
    if goal.is_conj():
        return logic.apply_theorem("conjI", _goal(s, goal.arg1, facts), _goal(s, goal.arg, facts))
    if goal.is_implies():
        a = goal.arg1
        return _goal(s, goal.arg, facts + [ProofTerm.assume(a)]).implies_intr(a)
    if _is_iff(goal) and not _is_cmp(goal):
        a, b = goal.lhs, goal.rhs
        return logic.apply_theorem("iffI", _goal(s, Implies(a, b), facts),
                                   _goal(s, Implies(b, a), facts))
    if goal.is_not():
        a = goal.arg
        bot = _refute_root(s, facts + [ProofTerm.assume(a)])
        return logic.apply_theorem("negI", bot.implies_intr(a))
    neg = Not(goal)
    bot = _refute_root(s, facts + [ProofTerm.assume(neg)])
    pt = logic.apply_theorem("falseE", bot, concl=goal)
    return logic.apply_theorem("contradiction", pt.implies_intr(neg))


def _refute_root(s: _Search, pool: list[ProofTerm]) -> ProofTerm:
    pool = s.simplify(pool)
    pool = _substitute(pool)
    # hints first: products are formed from the last facts (the claim, the case), see
    # _lin_refute
    pool = s.hints + pool + _atoms(pool)
    return s.refute(pool)


def wants(claim: Term, facts: list[Term]) -> bool:
    """Whether :func:`prove` can add something to ``linarith``/``nlinarith`` here: logical
    structure around real comparisons, ``abs``/``max``/``min``, division by a non-numeral,
    ``sqrt``, disequalities or defining equations."""
    ts = [claim] + facts
    if not any(_real(u) for u in _subterms(ts) if not u.is_abs()):
        return False
    if not (_is_cmp(claim) or claim.is_conj() or claim.is_disj() or claim.is_implies()
            or claim.is_not() or _is_iff(claim)):
        return False
    if not _is_cmp(claim):
        return True
    for u in _subterms(ts):
        if u.is_comb() and (any(u.head.is_const(n) for n in _IF_DEFINED + ("sqrt",))
                            or (u.is_comb("real_divide", 2) and not u.arg.is_number())):
            return True
    for p in facts:
        if (p.is_disj() or (p.is_not() and p.arg.is_equals())
                or (p.is_equals() and _real(p.lhs) and (p.lhs.is_var() or p.rhs.is_var()))):
            return True
    return False
