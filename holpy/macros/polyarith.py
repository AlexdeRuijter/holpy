"""Polynomial arithmetic over the reals with a recorded certificate.

``real_poly_cert plan, goal`` proves a comparison of polynomials, the negation of one or of an
equation, or ``false`` from the previous facts. ``plan`` says how: it lists the facts, and products of two facts, whose
weighted sum contradicts the negated goal. The proof search happens once, when a proof is
written; checking the line only replays the plan.

**Sign facts.** Every previous fact, and last the negation of the goal (``a ≤ b`` for the
goal ``¬(a ≤ b)``), is read as ``0 ≤ e``
or ``0 < e``. An equation gives two such facts and any other comparison one. They are
numbered from 0 in that order.

**Plan.** Terms separated by spaces: ``k:i`` is ``k`` times sign fact ``i`` and ``k:i*j`` is
``k`` times the product of the sign facts ``i`` and ``j`` (``k`` a positive integer). For
example ``1:0*1 2:2`` adds the product of the facts 0 and 1 to twice the fact 2.

A division by a positive numeral (``x / 2``, ``3 / 2``) is a rational coefficient, also inside
a product; any other division is an unknown.

The macro is level 1. It expands to the ordered-field lemmas of ``real``: each fact of the
plan is brought to the ring normal form (:func:`ring_norm`) and the sum is refuted by the
replay of ``real_linarith_cert``. A wrong plan fails; it cannot yield a theorem.
"""

from __future__ import annotations

import re
from fractions import Fraction
from math import lcm
from typing import Tuple

from holpy.kernel import theory
from holpy.kernel.macro import Macro
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Eq, Not, Real, Term, Var, false
from holpy.kernel.theory import register_macro
from holpy.kernel.type import RealType
from holpy.logic.conv import (Conv, ConvException, arg1_conv, arg_conv, binop_conv, rewr_conv,
                              top_conv, try_conv)
from holpy.logic.logic import apply_theorem
from holpy.macros.linarith import (LINARITH_BASIS, FunConv, LinarithException, _comparison,
                                   comparisons, denom, dest_num, find_certificate, is_num,
                                   prove_false, to_sign_facts)
from holpy.macros.polynorm import instance, refute
from holpy.macros.semiring import (REAL_RING_LAWS, RING_BASIS, RING_MAX_POWER, Normaliser,
                                   _laws, _NegConv, expand_powers)

__all__ = ["Plan", "PolyArithException", "find_plan", "generalise", "is_real_fact",
           "parse_plan", "print_plan", "prove_by_plan", "ring_norm", "sign_product"]

#: Terms ``(k, i, j)`` of a certificate: ``k`` times sign fact ``i`` (``j`` None), or times
#: the product of the sign facts ``i`` and ``j``.
Plan = list[tuple[int, int, int | None]]


class PolyArithException(Exception):
    """A plan that is malformed or does not prove the goal."""


# --------------------------------------------------------------------------- normal form

def ring_norm(t: Term) -> ProofTerm:
    """``t = nf`` for a real term: numeral powers written out, subtraction and negation as
    the coefficient ``-1``, products multiplied out and sorted by ``semiring_norm``'s
    normaliser. ``real_linarith`` reads the result with each product of atoms as one
    unknown."""
    laws = " ".join(n for n in REAL_RING_LAWS if theory.thy.has_theorem(n))
    p0 = expand_powers(t)
    p1 = top_conv(try_conv(rewr_conv("real_poly_neg2"))).get_proof_term(p0.rhs)
    p2 = top_conv(try_conv(_NegConv())).get_proof_term(p1.rhs)
    p3 = Normaliser(_laws(laws, [])).norm(p2.rhs)
    return p0.transitive(p1).transitive(p2).transitive(p3)


def is_real_fact(t: Term) -> bool:
    """Whether linear arithmetic over the reals can use the fact ``t``: a comparison, a
    negated comparison or an equation (a disequality is a disjunction, so not)."""
    if t.is_not():
        t = t.arg
        if t.is_equals():
            return False
    return _comparison(t) or (t.is_equals() and t.lhs.get_type() == RealType)


def _opaque(t: Term) -> bool:
    """A real term that the ring normaliser should treat as one unknown: anything but a
    variable, a numeral, ``+ - *``, negation and a numeral power."""
    if t.get_type() != RealType or t.is_var() or is_num(t):
        return False
    if t.is_plus() or t.is_minus() or t.is_times() or t.is_uminus():
        return False
    return not (t.is_nat_power() and t.arg.is_number())


def generalise(props: list[Term]) -> tuple[list[Term], list[tuple[Var, Term]]]:
    """The statements with every maximal opaque subterm (``1 / x``, ``sqrt t``, ...) replaced
    by a fresh variable, and the replacements. The ring normaliser places numeral
    coefficients inside products of compound atoms where ``real_linarith`` does not read
    them; on variables it does."""
    reps: list[tuple[Var, Term]] = []

    def gen(t: Term) -> Term:
        if _opaque(t):
            for v, u in reps:
                if u == t:
                    return v
            v = Var(f"_arith{len(reps)}", RealType)
            reps.append((v, t))
            return v
        if t.is_comb():
            return gen(t.fun)(gen(t.arg))
        return t
    return [gen(p) for p in props], reps


class _NumDivConv(Conv):
    """``p / n`` to ``p * (1 / n)`` for a numeral ``n``: a coefficient for the normaliser."""

    def get_proof_term(self, t: Term) -> ProofTerm:
        if not (t.is_comb("real_divide", 2) and is_num(t.arg) and not t.arg1.is_one()):
            raise ConvException("not a division by a numeral")
        return rewr_conv("real_divide_def").get_proof_term(t).on_rhs(
            arg_conv(rewr_conv("real_inverse_divide")))


def _num_div(f: ProofTerm) -> ProofTerm:
    return f.on_prop(top_conv(try_conv(_NumDivConv())))


def _is_reciprocal(t: Term) -> bool:
    """``1 / n`` for a positive numeral ``n``: a rational coefficient, not an unknown."""
    return t.is_comb("real_divide", 2) and t.arg1.is_one() and (dest_num(t.arg) or 0) > 0


def _over_numeral(t: Term) -> bool:
    return t.is_comb("real_divide", 2) and (dest_num(t.arg) or 0) > 0


def _divide_last(t: Term) -> ProofTerm:
    """``t = t'`` for a sum of products, where ``t'`` divides each product as a whole by the
    numerals that occur in it: ``x * (1 / 2) * y = (x * y) / 2``. ``real_linarith`` reads a
    division by a numeral there, but not inside a product of unknowns."""
    pt = ProofTerm.reflexive(t)
    if t.is_plus():
        return pt.on_rhs(binop_conv(FunConv(_divide_last)))
    if not t.is_times():
        return pt
    unfold = rewr_conv("real_divide_def")
    pt = pt.on_rhs(binop_conv(FunConv(_divide_last)))
    a, b = pt.rhs.args
    if _over_numeral(b):  # a * (v / n)
        if b.arg1.is_one():
            pt = pt.on_rhs(arg_conv(rewr_conv("real_inverse_divide", sym=True)))
        else:
            pt = pt.on_rhs(arg_conv(unfold), rewr_conv("real_mult_assoc"))
    elif _over_numeral(a):  # (u / n) * b
        if a.arg1.is_one():
            pt = pt.on_rhs(rewr_conv("real_mult_comm"),
                           arg_conv(rewr_conv("real_inverse_divide", sym=True)))
        else:
            pt = pt.on_rhs(arg1_conv(unfold), rewr_conv("real_mult_assoc", sym=True),
                           arg_conv(rewr_conv("real_mult_comm")), rewr_conv("real_mult_assoc"))
    else:
        return pt
    return pt.on_rhs(rewr_conv("real_divide_def", sym=True), arg1_conv(FunConv(_divide_last)))


def sign_product(f: ProofTerm, g: ProofTerm) -> ProofTerm:
    """``0 ≤/< a * b`` from ``0 ≤/< a`` and ``0 ≤/< b`` (strict only if both are)."""
    if f.prop.is_less() and g.prop.is_less():
        return apply_theorem("real_lt_mul", f, g)
    if f.prop.is_less():
        f = apply_theorem("real_lt_imp_le", f)
    if g.prop.is_less():
        g = apply_theorem("real_lt_imp_le", g)
    return apply_theorem("real_le_mul", f, g)


# --------------------------------------------------------------------------- the search
#
# On Python polynomials: a search that fails builds no proof terms. A polynomial is a dict
# from monomials (sorted tuples of atoms) to coefficients.

_Poly = dict


def _add(p: _Poly, q: _Poly, k: int = 1) -> _Poly:
    r = dict(p)
    for m, c in q.items():
        r[m] = r.get(m, 0) + k * c
        if r[m] == 0:
            del r[m]
    return r


def _mul(p: _Poly, q: _Poly) -> _Poly:
    r: _Poly = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(sorted(m1 + m2, key=repr))
            r[m] = r.get(m, 0) + c1 * c2
            if r[m] == 0:
                del r[m]
    return r


def _poly(t: Term) -> _Poly:
    """``t`` multiplied out, as :func:`ring_norm` followed by ``real_linarith`` reads it."""
    n = dest_num(t)
    if n is not None:
        return {(): Fraction(n)} if n else {}
    if t.is_plus():
        return _add(_poly(t.arg1), _poly(t.arg))
    if t.is_minus():
        return _add(_poly(t.arg1), _poly(t.arg), -1)
    if t.is_uminus():
        return _add({}, _poly(t.arg), -1)
    if t.is_times():
        return _mul(_poly(t.arg1), _poly(t.arg))
    if t.is_nat_power() and t.arg.is_number() and t.arg.dest_number() <= RING_MAX_POWER:
        r: _Poly = {(): Fraction(1)}
        b = _poly(t.arg1)
        for _ in range(t.arg.dest_number()):
            r = _mul(r, b)
        return r
    if t.is_comb("real_divide", 2) and dest_num(t.arg):
        q = dest_num(t.arg)
        if q > 0:
            return {m: c / q for m, c in _poly(t.arg1).items()}
        if not t.arg1.is_one():  # as _NumDivConv; 1 / -n stays an unknown
            return _mul(_poly(t.arg1), {(Real(1) / t.arg,): Fraction(1)})
    return {(t,): Fraction(1)}


def _signs(p: Term) -> list[tuple[_Poly, bool]]:
    """``0 ≤ e`` / ``0 < e`` (as ``(e, strict)``) for a real fact, as ``to_sign_facts``."""
    if p.is_not():
        q = p.arg
        if q.is_less_eq() or q.is_greater_eq():
            return _signs(q.arg < q.arg1 if q.is_less_eq() else q.arg1 < q.arg)
        return _signs(q.arg <= q.arg1 if q.is_less() else q.arg1 <= q.arg)
    if p.is_equals():
        return _signs(p.lhs <= p.rhs) + _signs(p.rhs <= p.lhs)
    a, b = (p.arg, p.arg1) if (p.is_greater_eq() or p.is_greater()) else (p.arg1, p.arg)
    return [(_add(_poly(b), _poly(a), -1), p.is_less() or p.is_greater())]


def find_plan(props: list[Term], pairs: list[tuple[int, int]] | None = None
              ) -> tuple[Plan, list[int]]:
    """A plan that refutes the real facts ``props``, and for each sign fact the position of
    the fact it comes from. ``pairs`` are the products (of sign facts) the search may use.
    Raises :class:`~holpy.macros.linarith.LinarithException` when there is none."""
    sign: list[tuple[_Poly, bool]] = []
    owner: list[int] = []
    for i, p in enumerate(props):
        for s in _signs(p):
            sign.append(s)
            owner.append(i)
    terms: list[tuple[int, int | None]] = [(i, None) for i in range(len(sign))]
    rows = list(sign)
    for i, j in pairs or []:
        terms.append((i, j))
        rows.append((_mul(sign[i][0], sign[j][0]), sign[i][1] and sign[j][1]))
    data = [({m: c for m, c in e.items() if m}, e.get((), Fraction(0)), strict)
            for e, strict in rows]
    ks = find_certificate(data)
    return [(k, i, j) for k, (i, j) in zip(ks, terms) if k], owner


# --------------------------------------------------------------------------- the plan

def print_plan(plan: Plan) -> str:
    return " ".join(f"{k}:{i}" + ("" if j is None else f"*{j}") for k, i, j in plan)


def parse_plan(text: str) -> Plan:
    plan: Plan = []
    for word in text.split():
        m = re.fullmatch(r"([1-9][0-9]*):([0-9]+)(?:\*([0-9]+))?", word)
        if m is None:
            raise PolyArithException(f"real_poly_cert: bad plan term {word!r}")
        plan.append((int(m[1]), int(m[2]), None if m[3] is None else int(m[3])))
    if not plan:
        raise PolyArithException("real_poly_cert: empty plan")
    return plan


def negated(goal: Term) -> Term | None:
    """The fact that refutes ``goal`` when it leads to ``false``: ``¬goal`` for a comparison,
    ``A`` for ``¬A``. None if ``real_poly_cert`` does not prove goals of this form."""
    if goal.is_not():
        return goal.arg if is_real_fact(goal.arg) and not goal.arg.is_not() else None
    return Not(goal) if _comparison(goal) else None


def assume_last(pt: ProofTerm, goal: Term) -> ProofTerm | None:
    """From a ``real_poly_cert`` line for ``false`` that may cite the assumption
    :func:`negated` ``goal``: the line that proves ``goal`` without that assumption."""
    neg = negated(goal)
    if neg is None or pt.rule != "real_poly_cert" or pt.args[1] != false:
        return None
    count = [2 if q.prop.is_equals() else 1 for q in pt.prevs]
    start = [sum(count[:n]) for n in range(len(count))]
    keep = [n for n, q in enumerate(pt.prevs) if not (q.rule == "assume" and q.prop == neg)]
    drop = [n for n in range(len(count)) if n not in keep]
    new: dict[int, int] = {}
    for n in keep + drop[:1]:
        for s in range(count[n]):
            new[start[n] + s] = len(new)
    if len(drop) > 1:
        return None
    plan = [(k, new[i], None if j is None else new[j]) for k, i, j in parse_plan(pt.args[0])]
    return ProofTerm("real_poly_cert", (print_plan(plan), goal), [pt.prevs[n] for n in keep])


def _nonneg(f: ProofTerm) -> ProofTerm:
    """``0 ≤ b - a`` from ``a ≤ b`` (``0 ≤ b`` as it is), also for ``<``."""
    a, b = f.prop.args
    if a.is_zero():
        return f
    name = "real_sub_lt" if f.prop.is_less() else "real_sub_le"
    return instance(name, x=b, y=a).symmetric().equal_elim(f)


def _replay_sum(facts: list[ProofTerm], plan: Plan) -> ProofTerm:
    """``false`` from the facts by the plan, normalising only the sum of its terms."""
    sign = [s for f in facts for s in comparisons(f)]
    used = []
    for _, i, j in plan:
        if max(i, j or 0) >= len(sign):
            raise PolyArithException(
                f"real_poly_cert: the plan names sign fact {max(i, j or 0)}, there are {len(sign)}")
        used.append(sign[i] if j is None else sign_product(_nonneg(sign[i]), _nonneg(sign[j])))
    return refute(used, [k for k, _, _ in plan], ring=True)


def _replay(facts: list[ProofTerm], plan: Plan, reciprocals: list[ProofTerm]) -> ProofTerm:
    """``false`` from the facts by the plan. ``reciprocals`` are equations ``v = 1 / n`` for
    the variables that stand for a rational coefficient."""
    sign = [s for f in facts for s in to_sign_facts(f)]
    used = []
    for _, i, j in plan:
        if max(i, j or 0) >= len(sign):
            raise PolyArithException(
                f"real_poly_cert: the plan names sign fact {max(i, j or 0)}, there are {len(sign)}")
        used.append(sign[i] if j is None else sign_product(sign[i], sign[j]))

    def norm(t: Term) -> ProofTerm:
        pt = ring_norm(t)
        if not reciprocals:
            return pt
        value = {eq.lhs: eq for eq in reciprocals}

        class ValueConv(Conv):
            def get_proof_term(self, t: Term) -> ProofTerm:
                if t not in value:
                    raise ConvException("not a reciprocal")
                return value[t]
        return pt.on_rhs(top_conv(try_conv(ValueConv())), FunConv(_divide_last))
    normed = [u.on_prop(arg_conv(FunConv(norm))) for u in used]
    # prove_false first multiplies a fact by its common denominator.
    den = [denom(u.prop.arg) for u in normed]
    return prove_false(normed, [k * (lcm(*den) // d) for (k, _, _), d in zip(plan, den)])


def refute_by_plan(facts: list[ProofTerm], plan: Plan) -> ProofTerm:
    """``false`` from real facts by the plan, with compound atoms first replaced by fresh
    variables (:func:`generalise`) and the proof instantiated back."""
    try:
        return _replay_sum(facts, plan)
    except LinarithException:  # atoms equal only after rewriting inside them
        pass
    facts = [_num_div(f) for f in facts]
    gen, reps = generalise([f.prop for f in facts])
    if not reps:
        return _replay(facts, plan, [])
    known = [(v, u) for v, u in reps if _is_reciprocal(u)]
    values = [Eq(v, u) for v, u in known]
    bot = _replay([ProofTerm.assume(p) for p in gen], plan, [ProofTerm.assume(p) for p in values])
    for p in reversed(values):
        bot = bot.implies_intr(p)
    for p in reversed(gen):
        bot = bot.implies_intr(p)
    for v, _ in reversed(reps):
        bot = bot.forall_intr(v)
    for _, u in reps:
        bot = bot.forall_elim(u)
    for f in facts + [ProofTerm.reflexive(u) for _, u in known]:
        bot = bot.implies_elim(f)
    return bot


@register_macro("real_poly_cert")
class RealPolyCertMacro(Macro):
    """``real_poly_cert plan, goal``: see the module documentation."""

    def __init__(self) -> None:
        self.level = 1
        self.sig = Tuple[str, Term]
        self.limit = None

    def get_proof_term(self, args, pts) -> ProofTerm:
        text, goal = args
        plan = parse_plan(text)
        for pt in pts:
            if not is_real_fact(pt.prop):
                raise PolyArithException(f"real_poly_cert: not a real comparison: {pt.prop}")
        if goal == false:
            return refute_by_plan(list(pts), plan)
        neg = negated(goal)
        if neg is None:
            raise PolyArithException(f"real_poly_cert: unsupported goal {goal}")
        bot = refute_by_plan(list(pts) + [ProofTerm.assume(neg)], plan)
        if goal.is_not():
            return apply_theorem("negI", bot.implies_intr(neg))
        return apply_theorem("contradiction",
                             apply_theorem("falseE", bot, concl=goal).implies_intr(neg))


def _merged(*bases: dict[str, tuple[str, ...]]) -> dict[str, tuple[str, ...]]:
    return {home: tuple(sorted({n for b in bases for n in b.get(home, ())}))
            for home in sorted({home for b in bases for home in b})}


#: Library theorems the macro cites (see :data:`~holpy.macros.linarith.LINARITH_BASIS`).
RealPolyCertMacro.basis = _merged(LINARITH_BASIS, RING_BASIS, {
    "logic_base": ("negI",),
    "nat": ("bit0_bit0_add", "bit0_bit1_add", "bit1_Suc", "bit1_bit0_add", "bit1_bit1_add"),
    "real": ("real_divide_def", "real_inverse_divide", "real_le_mul")})


def prove_by_plan(goal: Term, facts: list[ProofTerm],
                  pairs: list[tuple[int, int]] | None = None) -> ProofTerm:
    """``goal`` (``false`` or a real comparison) from real facts as one ``real_poly_cert``
    line that cites only the facts its plan uses. ``pairs`` as in :func:`find_plan`, where
    the negated goal is the last fact."""
    props = [f.prop for f in facts] + ([] if goal == false else [Not(goal)])
    plan, owner = find_plan(props, pairs)
    keep = sorted({owner[i] for _, a, b in plan for i in (a, b) if i is not None})
    if goal != false and len(facts) not in keep:
        keep.append(len(facts))  # the negated goal is always the macro's last fact
    new = {i: n for n, i in enumerate(i for i, o in enumerate(owner) if o in keep)}
    plan = [(k, new[a], None if b is None else new[b]) for k, a, b in plan]
    return ProofTerm("real_poly_cert", (print_plan(plan), goal),
                     [facts[i] for i in keep if i < len(facts)])
