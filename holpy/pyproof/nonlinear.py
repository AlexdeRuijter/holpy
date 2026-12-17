"""Non-linear arithmetic over the reals by products of facts and linear arithmetic.

``by(nlinarith)`` follows the preprocessing of Lean's ``nlinarith``: the claim is negated,
and to the facts and the negated claim (each as ``0 ≤ e`` or ``0 < e``) are added

* the product of every pair of them (``real_le_mul``, ``real_lt_mul``), and
* ``0 ≤ t * t`` for every square ``t * t`` or ``t ^ 2`` written in them (``real_le_square``),
  these squares taking part in the products too.

Every fact is then brought to the ring normal form of ``by(ring)`` (powers with a numeral
exponent written out, products multiplied out), so that each product of variables is one
unknown, and ``real_linarith`` looks for a contradiction. All steps are kernel steps from
the ordered-field lemmas of ``real``; nothing is trusted. It is not complete: a claim that
needs a square the facts do not mention (``x*y <= x*x + y*y`` needs ``(x - y)^2``) is
closed once that square is given as a fact, e.g. ``a: 0 <= (x - y) * (x - y) =
L.real_le_square``.

Without the products (``products=False``) this is ``by(linarith)`` with the facts in ring
normal form; ``by(linarith)`` falls back to it when the plain linear proof fails.
"""

from __future__ import annotations

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Not, Term, false
from holpy.kernel.type import RealType
from holpy.logic.conv import Conv, ConvException, arg_conv, rewr_conv, top_conv, try_conv
from holpy.logic.logic import apply_theorem

#: Most facts (the negated claim included) whose pairwise products are formed: n facts give
#: n (n + 1) / 2 products, each multiplied out.
NLINARITH_MAX_FACTS = 8


class NlinarithException(Exception):
    """No proof found."""


def ring_norm(t: Term) -> ProofTerm:
    """``t = nf`` for a real term: numeral powers written out (``by(ring)``'s
    ``_expand_powers``), subtraction and negation as the coefficient ``-1``, products
    multiplied out and sorted by ``semiring_norm``'s normaliser. ``real_linarith`` reads
    the result with each product of atoms as one unknown."""
    from holpy.kernel import theory
    from holpy.macros.linarith import is_num
    from holpy.macros.semiring import Normaliser, _laws
    from holpy.pyproof.resolvers import REAL_RING_LAWS, _expand_powers

    class NegConv(Conv):  # `-t` to `-1 * t`, but never the numeral `-1` itself
        def get_proof_term(self, t: Term) -> ProofTerm:
            if not (t.is_uminus() and not is_num(t)):
                raise ConvException("not a negation of a non-numeral")
            return rewr_conv("real_poly_neg1").get_proof_term(t)

    laws = " ".join(n for n in REAL_RING_LAWS if theory.thy.has_theorem(n))
    p0 = _expand_powers(t)
    p1 = top_conv(try_conv(rewr_conv("real_poly_neg2"))).get_proof_term(p0.rhs)
    p2 = top_conv(try_conv(NegConv())).get_proof_term(p1.rhs)
    p3 = Normaliser(_laws(laws, [])).norm(p2.rhs)
    return p0.transitive(p1).transitive(p2).transitive(p3)


def _norm_sign_fact(pt: ProofTerm) -> ProofTerm:
    """``0 ≤/< nf`` from ``0 ≤/< e``, nf the ring normal form of e."""
    return pt.on_prop(arg_conv(_FunConv(ring_norm)))


class _FunConv(Conv):
    def __init__(self, f) -> None:
        self.f = f

    def get_proof_term(self, t: Term) -> ProofTerm:
        return self.f(t)


def _is_real_fact(t: Term) -> bool:
    from holpy.macros.linarith import _comparison
    if t.is_not():
        t = t.arg
        if t.is_equals():
            return False  # a disequality is a disjunction; linarith cannot use it
    return _comparison(t) or (t.is_equals() and t.lhs.get_type() == RealType)


def _squares(t: Term, out: list[Term]) -> None:
    """The ``t`` of every ``t * t`` and ``t ^ 2`` in a term, in order, without repeats."""
    stack = [t]
    while stack:
        u = stack.pop()
        if u.is_times() and u.arg1 == u.arg and u.arg1 not in out:
            out.append(u.arg1)
        elif u.is_nat_power() and u.arg.is_number() and u.arg.dest_number() == 2 \
                and u.arg1 not in out:
            out.append(u.arg1)
        if u.is_comb():
            stack += [u.fun, u.arg]


def _product(f: ProofTerm, g: ProofTerm) -> ProofTerm:
    """``0 ≤/< a * b`` from ``0 ≤/< a`` and ``0 ≤/< b`` (strict only if both are)."""
    if f.prop.is_less() and g.prop.is_less():
        return apply_theorem("real_lt_mul", f, g)
    if f.prop.is_less():
        f = apply_theorem("real_lt_imp_le", f)
    if g.prop.is_less():
        g = apply_theorem("real_lt_imp_le", g)
    return apply_theorem("real_le_mul", f, g)


def refute(facts: list[ProofTerm], products: bool = True) -> ProofTerm:
    """``false`` from real comparison facts, by linear arithmetic on their ring normal forms
    and (``products``) on their pairwise products and the squares written in them."""
    from holpy.macros.linarith import to_sign_facts
    sign = [s for f in facts if _is_real_fact(f.prop) for s in to_sign_facts(f)]
    if products:
        sq: list[Term] = []
        for f in facts:
            _squares(f.prop, sq)
        sign += [ProofTerm.theorem("real_le_square").substitution(x=t) for t in sq]
        if len(sign) > NLINARITH_MAX_FACTS:
            raise NlinarithException(
                f"{len(sign)} facts and squares (as 0 <= e / 0 < e) exceed the bound of "
                f"{NLINARITH_MAX_FACTS} for pairwise products; cite only the facts needed")
        sign += [_product(f, g) for i, f in enumerate(sign) for g in sign[i:]]
    normed = [_norm_sign_fact(s) for s in sign]
    return ProofTerm("real_linarith", args=false, prevs=normed)


def prove(goal: Term, facts: list[ProofTerm], products: bool = True) -> ProofTerm:
    """``goal`` (a real comparison or equation) from ``facts``, by :func:`refute` on the facts
    and the negated goal; an equation as two ``≤``."""
    if goal.is_equals():
        a, b = goal.args
        both = apply_theorem("conjI", prove(a <= b, facts, products),
                             prove(b <= a, facts, products))
        return ProofTerm.theorem("real_le_antisym").substitution(x=a, y=b).equal_elim(both)
    neg = Not(goal)
    false_pt = refute(list(facts) + [ProofTerm.assume(neg)], products)
    goal_pt = apply_theorem("falseE", false_pt, concl=goal)
    return apply_theorem("contradiction", goal_pt.implies_intr(neg))


def is_nonlinear(t: Term) -> bool:
    """Whether a term has a product of two non-numerals or a power: where ``by(nlinarith)``
    can add something to ``by(linarith)``."""
    from holpy.macros.linarith import is_num
    stack = [t]
    while stack:
        u = stack.pop()
        if u.is_times() and not is_num(u.arg1) and not is_num(u.arg):
            return True
        if u.is_nat_power() and not is_num(u.arg1):
            return True
        if u.is_comb():
            stack += [u.fun, u.arg]
    return False
