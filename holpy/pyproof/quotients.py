"""Equations and inequalities of reals with quotients, by clearing denominators.

For a term ``t`` with quotients, :meth:`_Clear.term` finds ``d`` and ``n`` without quotients
and proves ``t * d = n`` and ``d ≠ 0``: ``a / b + c`` has ``d = b`` and ``n = a + c * b``. The
denominators must be known not to be zero. An equation ``s = t`` then holds if the polynomial
that clears ``s - t`` is zero (:func:`equation`), and a fact ``s ≤ t`` gives an inequality of
polynomials once the sign of ``d`` is known (:func:`cleared`). ``real_inverse b`` is read as
``1 / b``. All steps are kernel steps.
"""

from __future__ import annotations

from collections.abc import Sequence

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.kernel.term import Eq, Not, Real, Term
from holpy.logic.logic import apply_theorem
from holpy.macros.polyarith import is_real_fact
from holpy.pyproof import realarith

__all__ = ["cleared", "equation", "has_quotient"]


def has_quotient(t: Term) -> bool:
    """Whether arithmetic on ``t`` has to divide by something that is not a numeral."""
    if t.is_comb("real_divide", 2) and not _over_numeral(t):
        return True
    if t.is_comb("real_inverse", 1):
        return True
    return t.is_comb() and any(has_quotient(a) for a in t.args)


def _over_numeral(t: Term) -> bool:
    """Whether ``t`` divides by a numeral that linear arithmetic reads."""
    return t.arg.is_number() and t.arg.dest_number() > 1


def _ring(a: Term, b: Term) -> ProofTerm:
    return ProofTerm("real_ring", args=Eq(a, b))


def _congruence(goal: Term, *facts: ProofTerm) -> ProofTerm:
    return ProofTerm("congruence", args=goal, prevs=list(facts))


class _Clear:
    def __init__(self, facts: Sequence[ProofTerm], disequalities: Sequence[ProofTerm]) -> None:
        self.facts = [f for f in facts if is_real_fact(f.prop)]
        self.plain = [f for f in self.facts if not has_quotient(f.prop)]
        self.disequalities = list(disequalities)
        self.memo: dict[Term, tuple] = {}

    def term(self, t: Term) -> tuple[Term | None, ProofTerm | None, Term, ProofTerm | None]:
        """``(d, d ≠ 0, n, t * d = n)``, or ``(None, None, t, None)`` without a quotient."""
        if t not in self.memo:
            self.memo[t] = self._term(t)
        return self.memo[t]

    def _over(self, t: Term) -> tuple[Term, ProofTerm, Term, ProofTerm]:
        """Like :meth:`term`, with the denominator 1 where there is no quotient."""
        d, nz, n, pf = self.term(t)
        if d is None:
            return Real(1), self.nonzero(Real(1)), t, _ring(t * Real(1), t)
        return d, nz, n, pf

    def _term(self, t: Term):
        if not has_quotient(t):
            return None, None, t, None
        if t.is_uminus():
            d, nz, n, pf = self.term(t.arg)
            mid = -(t.arg * d)
            return d, nz, -n, _ring(t * d, mid).transitive(_congruence(Eq(mid, -n), pf))
        if t.is_plus() or t.is_minus():
            op = (lambda x, y: x + y) if t.is_plus() else (lambda x, y: x - y)
            a, b = t.arg1, t.arg
            d1, z1, n1, p1 = self.term(a)
            d2, z2, n2, p2 = self.term(b)
            if d1 is None or d2 is None or d1 == d2:
                d, nz = (d2, z2) if d1 is None else (d1, z1)
                left = n1 if d1 is not None else a * d
                right = n2 if d2 is not None else b * d
                mid = op(a * d, b * d)
                eqs = [p for p in (p1, p2) if p is not None]
                n = op(left, right)
                return d, nz, n, _ring(t * d, mid).transitive(_congruence(Eq(mid, n), *eqs))
            d, n = d1 * d2, op(n1 * d2, n2 * d1)
            mid = op(a * d1 * d2, b * d2 * d1)
            return d, self.product(z1, z2), n, _ring(t * d, mid).transitive(
                _congruence(Eq(mid, n), p1, p2))
        if t.is_times():
            a, b = t.arg1, t.arg
            d1, z1, n1, p1 = self.term(a)
            d2, z2, n2, p2 = self.term(b)
            if d1 is None or d2 is None:
                d, nz = (d2, z2) if d1 is None else (d1, z1)
                mid = a * (b * d) if d1 is None else (a * d) * b
                n = a * n2 if d1 is None else n1 * b
                return d, nz, n, _ring(t * d, mid).transitive(
                    _congruence(Eq(mid, n), p2 if d1 is None else p1))
            d, n, mid = d1 * d2, n1 * n2, (a * d1) * (b * d2)
            return d, self.product(z1, z2), n, _ring(t * d, mid).transitive(
                _congruence(Eq(mid, n), p1, p2))
        if t.is_comb("real_inverse", 1):
            as_quotient = ProofTerm.theorem("real_inverse_divide").substitution(x=t.arg)
            d, nz, n, pf = self.term(as_quotient.prop.rhs)
            return d, nz, n, _congruence(Eq(t * d, n), as_quotient, pf)
        if t.is_comb("real_divide", 2):
            p, q = t.args
            nq = self.nonzero(q)
            back = ProofTerm.theorem("real_div_rmul").substitution(x=p, y=q).implies_elim(nq)
            d1, z1, n1, p1 = self.term(p)
            d2, z2, n2, p2 = self.term(q)
            if d1 is None and d2 is None:
                return q, nq, p, back
            d1, z1, n1, p1 = self._over(p)
            d2, z2, n2, p2 = self._over(q)
            zn = self.nonzero(n2)
            # t * (d1 * n2) = t * (d1 * (q * d2)) = (t * q) * (d1 * d2) = p * d1 * d2 = n1 * d2
            d, n = d1 * n2, n1 * d2
            a, b = t * (d1 * (q * d2)), (t * q) * (d1 * d2)
            c, e = p * (d1 * d2), (p * d1) * d2
            pf = _congruence(Eq(t * d, a), p2).transitive(_ring(a, b)) \
                .transitive(_congruence(Eq(b, c), back)).transitive(_ring(c, e)) \
                .transitive(_congruence(Eq(e, n), p1))
            return d, self.product(z1, zn), n, pf
        raise realarith.ArithFail(f"a quotient inside {t}")

    def product(self, z1: ProofTerm, z2: ProofTerm) -> ProofTerm:
        """``a * b ≠ 0`` from ``a ≠ 0`` and ``b ≠ 0``."""
        a, b = z1.prop.arg.lhs, z2.prop.arg.lhs
        h = ProofTerm.assume(Eq(a * b, Real(0)))
        either = ProofTerm.theorem("real_entire").substitution(x=a, y=b).equal_elim(h)
        bot = apply_theorem("disjE", either, *(
            apply_theorem("negE", z, ProofTerm.assume(z.prop.arg)).implies_intr(z.prop.arg)
            for z in (z1, z2)))
        return apply_theorem("negI", bot.implies_intr(h.prop))

    def nonzero(self, d: Term) -> ProofTerm:
        """``d ≠ 0``."""
        zero = Real(0)
        goal = Eq(d, zero)
        h = ProofTerm.assume(goal)

        def refuted(facts: list[ProofTerm], products: bool) -> ProofTerm:
            bot = realarith._lin_refute(facts, products)
            return apply_theorem("negI", bot.implies_intr(goal))
        for f in self.disequalities:
            if f.prop.arg == goal:
                return f
        for f in self.disequalities:  # the same up to ring arithmetic and sign
            u, v = f.prop.arg.args
            if u.get_type() != d.get_type():
                continue
            try:
                eq = realarith._lin_refute([h], False, u <= v), realarith._lin_refute(
                    [h], False, v <= u)
                same = ProofTerm.theorem("real_le_antisym").substitution(x=u, y=v) \
                    .equal_elim(apply_theorem("conjI", *eq))
                return apply_theorem("negI", apply_theorem("negE", f, same).implies_intr(goal))
            except Exception:
                continue
        if d.is_times():
            try:
                return self.product(self.nonzero(d.arg1), self.nonzero(d.arg))
            except realarith.ArithFail:
                pass
        for strict_sign in (lambda: realarith.positivity(d, self.plain, True),
                            lambda: realarith._derive(d < zero, self.plain)):
            sign = strict_sign()
            if sign is not None:
                return refuted([sign, h], False)
        try:
            return refuted(self.plain + [h], False)
        except realarith.ArithFail:
            pass
        if has_quotient(d):
            c, _nz, n, pf = self.term(d)
            zn = self.nonzero(n)
            mid = zero * c
            back = pf.symmetric().transitive(_congruence(Eq(d * c, mid), h)) \
                .transitive(_ring(mid, zero))
            bot = apply_theorem("negE", zn, back)
            return apply_theorem("negI", bot.implies_intr(goal))
        try:
            return refuted(self.plain + [h], True)
        except realarith.ArithFail:
            raise realarith.ArithFail(f"cannot show {d} is not zero") from None

    def sign(self, d: Term) -> ProofTerm:
        """``0 < d`` or ``d < 0``."""
        zero = Real(0)
        got = realarith.positivity(d, self.plain, True) or realarith._derive(d < zero, self.plain)
        if got is None and d.is_times():
            got = _derive_sign(d, [self.sign(d.arg1), self.sign(d.arg)])
        if got is None and has_quotient(d):
            raise realarith.ArithFail(f"sign of {d}")
        if got is None:
            got = _derive_sign(d, self.plain)
        if got is None:
            raise realarith.ArithFail(f"sign of {d}")
        return got

    def fact(self, f: ProofTerm) -> list[ProofTerm]:
        """``f`` without quotients, and the signs that needed; ``f`` itself if it has none."""
        p = f.prop
        neg = p.is_not()
        q = p.arg if neg else p
        if not has_quotient(p) or (neg and q.is_equals()):
            return [f]
        a, b = q.args
        if q.is_greater() or q.is_greater_eq():
            a, b = b, a
        strict = (q.is_less() or q.is_greater()) != neg
        if neg:
            a, b = b, a
        zero = Real(0)
        d, _nz, n, pf = self.term(a - b)
        if q.is_equals():
            mid = (b - b) * d
            eq = pf.symmetric().transitive(_congruence(Eq((a - b) * d, mid), f)) \
                .transitive(_ring(mid, zero))
            return [eq]
        sign = self.sign(d)
        low = sign.prop.is_less() and sign.prop.arg1 == zero
        goal = (n < zero if strict else n <= zero) if low else \
            (zero < n if strict else zero <= n)
        return [realarith._lin_refute([f, sign, pf], True, goal), sign]


def _derive_sign(d: Term, facts: list[ProofTerm]) -> ProofTerm | None:
    """``0 < d`` or ``d < 0`` with products of the facts and the negated claim."""
    zero = Real(0)
    for goal in (zero < d, d < zero):
        neg = Not(goal)
        try:
            bot = realarith._lin_refute(list(facts) + [ProofTerm.assume(neg)], True)
        except Exception:
            continue
        return apply_theorem("contradiction", apply_theorem("falseE", bot, concl=goal)
                             .implies_intr(neg))
    return None


def cleared(facts: Sequence[ProofTerm], disequalities: Sequence[ProofTerm]
            ) -> list[ProofTerm]:
    """The facts with denominators cleared; one whose denominators have no known sign stays.
    What the first facts give may show the signs the others need, hence the second pass."""
    for _ in range(2):
        c = _Clear(facts, disequalities)
        out: list[ProofTerm] = []
        for f in c.facts:
            try:
                out += [g for g in c.fact(f) if g.prop not in [h.prop for h in out]]
            except realarith.ArithFail:
                out.append(f)
        if not any(has_quotient(f.prop) for f in out):
            break
        facts = out
    return out


def equation(goal: Term, facts: Sequence[ProofTerm], disequalities: Sequence[ProofTerm]
             ) -> ProofTerm:
    """``a = b`` between reals with quotients, from the facts."""
    a, b = goal.args
    c = _Clear(facts, disequalities)
    zero = Real(0)
    d, nz, n, pf = c.term(a - b)
    try:
        is_zero = _ring(n, zero)
        is_zero.check(rpt=ProofReport())
    except Exception:
        known = cleared(facts, disequalities)
        for products in (False, True):
            try:
                both = [realarith._lin_refute(known, products, g) for g in (n <= zero, zero <= n)]
                break
            except realarith.ArithFail:
                if products:
                    raise
        is_zero = ProofTerm.theorem("real_le_antisym").substitution(x=n, y=zero) \
            .equal_elim(apply_theorem("conjI", *both))
    either = ProofTerm.theorem("real_entire").substitution(x=a - b, y=d) \
        .equal_elim(pf.transitive(is_zero))
    left, right = either.prop.arg1, either.prop.arg
    same = ProofTerm.theorem("real_sub_0").substitution(x=a, y=b) \
        .equal_elim(ProofTerm.assume(left))
    h = ProofTerm.assume(right)
    other = apply_theorem("falseE", apply_theorem("negE", nz, h), concl=goal)
    return apply_theorem("disjE", either, same.implies_intr(left),
                         other.implies_intr(right), concl=goal)
