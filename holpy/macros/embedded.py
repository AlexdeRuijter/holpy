"""Linear and ring arithmetic on ``int`` and ``rat``, through their embedding in the reals.

``int_linarith goal`` and ``rat_linarith goal`` prove a comparison, an equation, the negation
of one, or ``false`` from the previous facts; ``int_ring`` and ``rat_ring`` prove an equation
that holds in every commutative ring. All of them move the facts to ``real``: with ``φ`` the
embedding (``of_int``, ``of_rat``),

* ``a ≤ b`` becomes ``φ a ≤ φ b`` and ``φ`` is pushed through ``+ - * ^``, negation and
  numerals (for rat also through division and through int), so what remains under ``φ`` is an
  atom;
* on int a strict fact is first made integral, ``a < b`` becoming ``a + 1 ≤ b``;
* an atom ``of_nat n`` is not negative, and a fact on nat (for rat also one on int) is used
  like the others.

The real facts are refuted by a ``real_poly_cert`` line or the equation is proved by
``real_ring``, so products are multiplied out and compared as polynomials. The search is over
the rationals: the ``+ 1`` step covers the usual off-by-one reasoning on int, but a claim that
needs divisibility (``2 * x = 1`` has no solution) is not proved.

The macros are level 1. Their expansion uses the laws in :data:`EMBEDDINGS`, which ``int`` and
``rat`` prove, and the expansions of ``real_poly_cert`` and ``real_ring``.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field

from holpy.kernel import theory
from holpy.kernel.macro import Macro
from holpy.kernel.proofterm import ProofTerm, refl
from holpy.kernel.term import Eq, Not, Term, false
from holpy.kernel.theory import register_macro
from holpy.kernel.type import NatType
from holpy.logic.conv import arg1_conv, arg_conv, binop_conv, rewr_conv
from holpy.logic.logic import apply_theorem
from holpy.macros.linarith import (LINARITH_BASIS, FunConv, LinarithException, is_disequality,
                                   nat_fact_to_real, nat_to_real)
from holpy.macros.polyarith import RealPolyCertMacro, _merged, prove_by_plan
from holpy.macros.semiring import RING_BASIS, SemiringException

__all__ = ["EMBEDDINGS", "Embedding", "embedded_linarith", "embedded_ring", "embedded_step", "fact_to_real",
           "to_real"]


#: Proves ``false`` from real facts.
Refute = Callable[[list[ProofTerm]], ProofTerm]


@dataclass(frozen=True)
class Embedding:
    """A type with a map ``phi`` into the reals, and the names of the laws of the map."""

    type_name: str
    phi: str  #: the constant ``φ``
    eq: str  #: ``φ x = φ y ⟷ x = y``
    le: str  #: ``φ x ≤ φ y ⟷ x ≤ y``
    lt: str  #: ``φ x < φ y ⟷ x < y``
    less_def: str  #: ``x < y ⟷ ¬(y ≤ x)``
    antisym: str  #: ``x ≤ y ⟶ y ≤ x ⟶ x = y``
    zero: str  #: ``φ 0 = 0``
    one: str  #: ``φ 1 = 1``
    of_nat: str  #: ``φ (of_nat n) = of_nat n``
    ops: dict[str, str]  #: operation: law ``φ x + φ y = φ (x + y)``; the values are names
    less_add1: str = ""  #: ``x < y ⟷ x + 1 ≤ y`` where it holds
    embeds: dict[str, str] = field(default_factory=dict)
    #: constant ``ψ`` from a narrower type: law ``φ (ψ x) = φ' x`` for the ``φ'`` of that type

    def laws(self) -> tuple[str, ...]:
        named = (self.eq, self.le, self.lt, self.less_def, self.antisym, self.zero, self.one,
                 self.of_nat, self.less_add1, *self.ops.values(), *self.embeds.values())
        return tuple(n for n in named if n)


EMBEDDINGS = {
    "int": Embedding(
        "int", "of_int", eq="real_of_int_eq", le="real_of_int_leq", lt="real_of_int_lt",
        less_def="int_less_def", antisym="int_le_antisym",
        zero="real_of_int_0", one="real_of_int_1", of_nat="real_of_int_of_nat",
        ops={"plus": "real_of_int_add", "minus": "real_of_int_minus", "times": "real_of_int_mul",
             "uminus": "real_of_int_neg", "power": "real_of_int_pow"},
        less_add1="int_less_add1"),
    "rat": Embedding(
        "rat", "of_rat", eq="real_of_rat_eq", le="real_of_rat_leq", lt="real_of_rat_lt",
        less_def="rat_less_def", antisym="rat_le_antisym",
        zero="real_of_rat_0", one="real_of_rat_1", of_nat="real_of_rat_of_nat",
        ops={"plus": "real_of_rat_add", "minus": "real_of_rat_minus", "times": "real_of_rat_mul",
             "uminus": "real_of_rat_neg", "power": "real_of_rat_pow",
             "rat_divide": "real_of_rat_divide", "rat_inverse": "real_of_rat_inverse"},
        embeds={"rat_of_int": "real_of_rat_of_int"}),
}


def _embedding(t: Term) -> Embedding | None:
    """The embedding for a comparison or an equation ``t`` between int or rat terms."""
    if not (t.is_compares() or t.is_equals()):
        return None
    return EMBEDDINGS.get(getattr(t.arg.get_type(), "name", ""))


def to_real(t: Term, atoms: list[Term]) -> ProofTerm:
    """``φ x = r`` for a term ``t = φ x``, with ``φ`` pushed inwards. The terms ``of_nat n``
    left in ``r`` are added to ``atoms``."""
    emb = next(e for e in EMBEDDINGS.values() if t.is_comb(e.phi, 1))
    x, head = t.arg, t.arg.head
    rec = FunConv(lambda u: to_real(u, atoms))
    if x.is_zero():
        return refl(t).on_rhs(rewr_conv(emb.zero))
    if x.is_one():
        return refl(t).on_rhs(rewr_conv(emb.one))
    if x.is_comb("of_nat", 1):
        pt = refl(t).on_rhs(rewr_conv(emb.of_nat))
        return pt if x.arg.is_binary() else pt.on_rhs(FunConv(lambda u: nat_to_real(u, atoms)))
    if head.is_const() and head.name in emb.embeds and len(x.args) == 1:
        return refl(t).on_rhs(rewr_conv(emb.embeds[head.name]), rec)
    if head.is_const() and head.name in emb.ops:
        inner = {1: arg_conv(rec), 2: binop_conv(rec)}.get(len(x.args))
        if head.name == "power":
            inner = arg1_conv(rec) if x.arg.get_type() == NatType else None
        if inner is not None:
            return refl(t).on_rhs(rewr_conv(emb.ops[head.name], sym=True), inner)
    return refl(t)


def fact_to_real(pt: ProofTerm, atoms: list[Term]) -> ProofTerm:
    """A comparison or an equation on nat, int or rat (or a negated comparison) as a real one."""
    p = pt.prop
    q = p.arg if p.is_not() else p
    if (q.is_compares() or q.is_equals()) and q.arg.get_type() == NatType:
        return nat_fact_to_real(pt, atoms)
    emb = _embedding(q)
    if emb is None:
        raise LinarithException(f"not a comparison on nat, int or rat: {p}")
    if q.is_greater() or q.is_greater_eq():
        cv = rewr_conv("greater_def" if q.is_greater() else "greater_eq_def")
        return fact_to_real(pt.on_prop(arg_conv(cv) if p.is_not() else cv), atoms)
    rec = FunConv(lambda u: to_real(u, atoms))
    if q.is_equals():
        if p.is_not():
            raise LinarithException(f"linear arithmetic cannot use the disequality {p}")
        return pt.on_prop(rewr_conv(emb.eq, sym=True), binop_conv(rec))
    if p.is_not() and q.is_less():
        return fact_to_real(pt.on_prop(arg_conv(rewr_conv(emb.less_def)),
                                       rewr_conv("double_neg")), atoms)
    if p.is_not():
        pt = pt.on_prop(rewr_conv(emb.less_def, sym=True))
    if pt.prop.is_less():
        if not emb.less_add1:
            return pt.on_prop(rewr_conv(emb.lt, sym=True), binop_conv(rec))
        pt = pt.on_prop(rewr_conv(emb.less_add1))
    return pt.on_prop(rewr_conv(emb.le, sym=True), binop_conv(rec))


def _missing(emb: Embedding) -> None:
    missing = [n for n in emb.laws() if not theory.thy.has_theorem(n)]
    if missing:
        raise LinarithException(f"arithmetic on {emb.type_name} needs the theory "
                                f"{emb.type_name} (missing {', '.join(missing)})")


def _linear(facts: list[ProofTerm]) -> ProofTerm:
    return prove_by_plan(false, facts)


def _refute(pts: list[ProofTerm], refute: Refute) -> ProofTerm:
    atoms: list[Term] = []
    facts = [fact_to_real(pt, atoms) for pt in pts]
    facts += [ProofTerm.theorem("real_pos").substitution(n=a.arg) for a in atoms]
    return refute(facts)


def embedded_linarith(type_name: str, goal: Term, pts: list[ProofTerm],
                      refute: Refute = _linear) -> ProofTerm:
    """``goal`` from facts on ``type_name`` and narrower types. ``refute`` proves ``false``
    from the facts moved to the reals, the negated goal among them."""
    emb = EMBEDDINGS[type_name]
    _missing(emb)
    pts = [pt for pt in pts if not is_disequality(pt.prop)]
    if goal == false:
        return _refute(pts, refute)
    if goal.is_not():
        if _embedding(goal.arg) != emb:
            raise LinarithException(f"{type_name}_linarith: unsupported goal {goal}")
        bot = _refute(pts + [ProofTerm.assume(goal.arg)], refute)
        return apply_theorem("negI", bot.implies_intr(goal.arg))
    if _embedding(goal) != emb:
        raise LinarithException(f"{type_name}_linarith: unsupported goal {goal}")
    if goal.is_equals():
        a, b = goal.args
        return apply_theorem(emb.antisym, embedded_linarith(type_name, a <= b, pts, refute),
                             embedded_linarith(type_name, b <= a, pts, refute))
    bot = _refute(pts + [ProofTerm.assume(Not(goal))], refute)
    return apply_theorem("contradiction",
                         apply_theorem("falseE", bot, concl=goal).implies_intr(Not(goal)))


def embedded_ring(type_name: str, goal: Term) -> ProofTerm:
    """``goal``, an equation between terms of ``type_name`` that are equal as polynomials."""
    emb = EMBEDDINGS[type_name]
    _missing(emb)
    if not goal.is_equals() or _embedding(goal) != emb:
        raise SemiringException(f"{type_name}_ring: goal is not an equation on {type_name}: {goal}")
    law = ProofTerm.theorem(emb.eq).substitution(**dict(zip(
        [v.name for v in ProofTerm.theorem(emb.eq).prop.rhs.args], goal.args)))
    a, b = (to_real(t, []) for t in law.prop.lhs.args)
    mid = ProofTerm("real_ring", Eq(a.rhs, b.rhs), [])
    return law.equal_elim(a.transitive(mid).transitive(b.symmetric()))


def embedded_step(goal: Term, pts: list[ProofTerm]) -> ProofTerm:
    """The line ``int_linarith goal`` or ``rat_linarith goal``, by the type ``goal`` compares."""
    q = goal.arg if goal.is_not() else goal
    return ProofTerm(f"{q.arg.get_type()}_linarith", args=goal, prevs=pts)


#: Library theorems the macros cite, by the theory that stores them.
_LAWS = {name: {name: emb.laws()} for name, emb in EMBEDDINGS.items()}
_USED = _merged(LINARITH_BASIS, RING_BASIS, RealPolyCertMacro.basis, {"logic": ("double_neg",)})


class _Linarith(Macro):
    type_name = ""

    def __init__(self) -> None:
        self.level = 1
        self.sig = Term
        self.limit = None

    def get_proof_term(self, goal: Term, pts) -> ProofTerm:
        return embedded_linarith(self.type_name, goal, list(pts))


class _Ring(_Linarith):
    def get_proof_term(self, goal: Term, pts) -> ProofTerm:
        return embedded_ring(self.type_name, goal)


@register_macro("int_linarith")
class IntLinarithMacro(_Linarith):
    """``int_linarith goal``: linear arithmetic on int."""

    type_name = "int"
    basis = _merged(_USED, _LAWS["int"])


@register_macro("rat_linarith")
class RatLinarithMacro(_Linarith):
    """``rat_linarith goal``: linear arithmetic on rat."""

    type_name = "rat"
    basis = _merged(_USED, _LAWS["int"], _LAWS["rat"])


@register_macro("int_ring")
class IntRingMacro(_Ring):
    """``int_ring lhs = rhs``: an identity of commutative rings on int."""

    type_name = "int"
    basis = _merged(_USED, _LAWS["int"])


@register_macro("rat_ring")
class RatRingMacro(_Ring):
    """``rat_ring lhs = rhs``: an identity of commutative rings on rat."""

    type_name = "rat"
    basis = _merged(_USED, _LAWS["int"], _LAWS["rat"])
