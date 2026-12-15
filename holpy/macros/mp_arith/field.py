"""Refuting real literals that divide by a positive term.

``real_linarith`` reads ``x / 2`` but not ``x / of_nat k``: a quotient by a term
that is not a numeral is an atom to it.  This module closes the leaves where
that matters, such as ``r ≤ r1, 0 < k ⊢ r / of_nat k ≤ r1 / of_nat k`` or
``of_nat k * s / of_nat k = s``, when every such denominator ``d`` is positive
by the linear facts at hand.  From the literals it derives, as theorems,

* ``0 < d`` and ``¬(d = 0)`` for each denominator;
* ``N / d * d = N`` for each quotient (``real_div_rmul``);
* each literal with a variable ``a`` that is the numerator of a quotient
  ``a / d`` replaced by ``a / d * d`` where it stands outside that quotient;
* each of these multiplied by ``d`` (``real_lt_mul``, ``real_le_mul``);

writes both sides of all of them as sums of products with the products in one
fixed order, and hands the lot to linear arithmetic, for which a product is an
atom.  Everything is a kernel proof; nothing is trusted.
"""

from __future__ import annotations

from typing import Dict, List, Optional, Tuple

from holpy.kernel import term_ord
from holpy.kernel.proofterm import ProofTerm, refl
from holpy.kernel.term import Eq, Not, Real, RealType, Term
from holpy.logic.conv import Conv, ConvException, arg_conv, binop_conv, rewr_conv, top_conv, try_conv
from holpy.logic.logic import apply_theorem
from holpy.macros import linarith as L
from holpy.macros.semiring import Normaliser, _laws

# one distributivity law: the normaliser gets the other from commutativity
RING_LAWS = ("real_add_comm", "real_add_assoc", "real_mult_comm", "real_mult_assoc", "real_add_ldistrib")


class NoFieldProof(Exception):
    """The leaf is not closed by clearing denominators."""


class _Fun(Conv):
    def __init__(self, f) -> None:
        self.f = f

    def get_proof_term(self, t: Term) -> ProofTerm:
        return self.f(t)


def _is_quot(t: Term) -> bool:
    return t.is_comb("real_divide", 2) and not L.is_num(t.arg)


def _walk(t: Term):
    yield t
    if t.is_comb():
        yield from _walk(t.fun)
        yield from _walk(t.arg)


def quotients(props: List[Term]) -> List[Term]:
    """The quotients by a non-numeral that occur in the propositions."""
    out: List[Term] = []
    for p in props:
        for s in _walk(p):
            if _is_quot(s) and s not in out:
                out.append(s)
    return out


def _cmp_sides(p: Term) -> Optional[Tuple[str, Term, Term]]:
    """``(op, a, b)`` for a real literal read as ``a op b`` with op in ``le lt eq``."""
    neg = p.is_not()
    q = p.arg if neg else p
    if not (q.is_comb() and len(q.args) == 2 and q.arg.get_type() == RealType):
        return None
    a, b = q.args
    if q.is_equals():
        return None if neg else ("eq", a, b)
    if q.is_less_eq():
        return ("lt", b, a) if neg else ("le", a, b)
    if q.is_less():
        return ("le", b, a) if neg else ("lt", a, b)
    if q.is_greater_eq():
        return ("lt", a, b) if neg else ("le", b, a)
    if q.is_greater():
        return ("le", a, b) if neg else ("lt", b, a)
    return None


def _plain(pt: ProofTerm) -> Optional[ProofTerm]:
    """The literal as ``a ≤ b``, ``a < b`` or ``a = b``, or None if it is none of these."""
    s = _cmp_sides(pt.prop)
    if s is None:
        return None
    op, a, b = s
    goal = Eq(a, b) if op == "eq" else (a <= b if op == "le" else a < b)
    if goal == pt.prop:
        return pt
    return ProofTerm("real_linarith", args=goal, prevs=[pt])


class _Poly:
    """Sums of products, with the factors of every product in one fixed order."""

    def __init__(self) -> None:
        self.norm = Normaliser(_laws(" ".join(RING_LAWS), []))
        self.unfold = top_conv(try_conv(rewr_conv("real_poly_neg2")))

        class Neg(Conv):  # -t to -1 * t, but never the numeral -1 itself
            def get_proof_term(self, t: Term) -> ProofTerm:
                if not (t.is_uminus() and not L.is_num(t)):
                    raise ConvException("not a negation of a non-numeral")
                return rewr_conv("real_poly_neg1").get_proof_term(t)

        self.unfold2 = top_conv(try_conv(Neg()))

    def _expand(self, t: Term) -> List[Tuple[List[Term], List[Term]]]:
        if L.is_num(t):
            return [([t], [])]
        if t.is_plus():
            return self._expand(t.arg1) + self._expand(t.arg)
        if t.is_times():
            return [(n1 + n2, a1 + a2) for n1, a1 in self._expand(t.arg1) for n2, a2 in self._expand(t.arg)]
        return [([], [t])]

    @staticmethod
    def _mono(nums: List[Term], atoms: List[Term]) -> Term:
        import functools

        atoms = sorted(atoms, key=functools.cmp_to_key(term_ord.fast_compare))
        body = None
        for a in atoms:
            body = a if body is None else body * a
        for n in reversed(nums):
            body = n if body is None else n * body
        return body

    def conv(self, t: Term) -> ProofTerm:
        """``t = s`` with ``s`` a sum of ``numerals * (product of atoms in fixed order)``."""
        p1 = self.unfold.get_proof_term(t)
        p2 = self.unfold2.get_proof_term(p1.rhs)
        u = p2.rhs
        monos = [self._mono(n, a) for n, a in self._expand(u)]
        target = monos[0]
        for m in monos[1:]:
            target = target + m
        nu, nt = self.norm.norm(u), self.norm.norm(target)
        if nu.rhs != nt.rhs:
            raise NoFieldProof("normal forms differ for %s" % t)
        return p1.transitive(p2).transitive(nu).transitive(nt.symmetric())

    def fact(self, pt: ProofTerm) -> ProofTerm:
        cv = binop_conv(_Fun(self.conv))
        return pt.on_prop(arg_conv(cv) if pt.prop.is_not() else cv)


def _cast_push(pt: ProofTerm) -> ProofTerm:
    """``of_nat (m * n)`` and ``of_nat (m + n)`` as a product and a sum of casts."""
    cv = top_conv(try_conv(rewr_conv("real_of_nat_mul", sym=True)))
    cv2 = top_conv(try_conv(rewr_conv("real_of_nat_add", sym=True)))
    return pt.on_prop(cv, cv2)


class _Bare(Conv):
    """Rewrite ``a`` by ``a = q * d`` wherever it stands outside the quotients."""

    def __init__(self, eqs: Dict[Term, ProofTerm], keep: List[Term]) -> None:
        self.eqs, self.keep = eqs, keep

    def get_proof_term(self, t: Term) -> ProofTerm:
        if t in self.keep:
            return refl(t)
        if t in self.eqs:
            return self.eqs[t]
        if t.is_comb():
            return refl(t.fun).on_rhs(self).combination(refl(t.arg).on_rhs(self)) if t.fun.is_comb() \
                else refl(t.fun).combination(refl(t.arg).on_rhs(self))
        return refl(t)


def _scale(pt: ProofTerm, d: Term, pos: ProofTerm, nonneg: ProofTerm) -> ProofTerm:
    """The plain literal ``a op b`` multiplied by the positive ``d``."""
    p = pt.prop
    a, b = p.args
    if p.is_equals():
        return refl((d * a).fun).combination(pt)  # d * a = d * b
    zero = Real(0)
    if p.is_less():
        diff = ProofTerm("real_linarith", args=zero < b - a, prevs=[pt])
        return apply_theorem("real_lt_mul", pos, diff)  # 0 < d * (b - a)
    diff = ProofTerm("real_linarith", args=zero <= b - a, prevs=[pt])
    return apply_theorem("real_le_mul", nonneg, diff)  # 0 ≤ d * (b - a)


def refute(pts: List[ProofTerm]) -> ProofTerm:
    """A proof of ``false`` from real literals that divide by positive terms.

    Raises
    ------
    NoFieldProof
        No quotient by a non-numeral occurs, a denominator is not positive by
        the linear facts, or the cleared facts still have no linear refutation.
    """
    facts = [f for f in (_plain(_cast_push(pt)) for pt in pts) if f is not None]
    quots = quotients([f.prop for f in facts])
    if not quots:
        raise NoFieldProof("no quotient by a term that is not a numeral")
    zero = Real(0)
    pos: Dict[Term, ProofTerm] = {}
    nonneg: Dict[Term, ProofTerm] = {}
    nz: Dict[Term, ProofTerm] = {}
    for q in quots:
        d = q.arg
        if d in pos:
            continue
        try:
            pos[d] = ProofTerm("real_linarith", args=zero < d, prevs=facts)
            nonneg[d] = ProofTerm("real_linarith", args=zero <= d, prevs=[pos[d]])
        except Exception:
            raise NoFieldProof("the denominator %s is not known to be positive" % d) from None
        is_zero = Eq(d, zero)
        false_pt = L.prove_false([pos[d], ProofTerm.assume(is_zero)])
        nz[d] = apply_theorem("negI", false_pt.implies_intr(is_zero))
    defs = [apply_theorem("real_div_rmul", nz[q.arg], concl=Eq(q * q.arg, q.arg1)) for q in quots]
    eqs: Dict[Term, ProofTerm] = {}
    for q, df in zip(quots, defs):
        if q.arg1.is_var() and q.arg1 not in eqs:
            eqs[q.arg1] = df.symmetric()  # a = a / d * d
    work = facts + defs
    if eqs:
        bare = _Bare(eqs, quots)
        for f in list(work):
            g = f.on_prop(bare)
            if g.prop != f.prop:
                work.append(g)
    scaled = [_scale(f, d, pos[d], nonneg[d]) for f in work for d in pos]
    poly = _Poly()
    final = [poly.fact(f) for f in work + scaled]
    try:
        return L.prove_false(final)
    except L.LinarithException as e:
        raise NoFieldProof("no linear refutation after clearing the denominators (%s)" % e) from None


def prove(goal: Term, pts: List[ProofTerm]) -> ProofTerm:
    """``goal`` (a real comparison or equation) from the facts, by :func:`refute`."""
    if goal.is_equals():
        a, b = goal.args
        le1, le2 = prove(a <= b, pts), prove(b <= a, pts)
        return ProofTerm("real_linarith", args=goal, prevs=[le1, le2])
    neg = Not(goal)
    false_pt = refute(list(pts) + [ProofTerm.assume(neg)])
    return apply_theorem("contradiction", apply_theorem("falseE", false_pt, concl=goal).implies_intr(neg))


__all__ = ["NoFieldProof", "quotients", "refute", "prove"]
