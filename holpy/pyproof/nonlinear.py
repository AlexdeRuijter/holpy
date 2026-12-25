"""Non-linear arithmetic over the reals by products of facts and linear arithmetic.

``by(nlinarith)`` follows the preprocessing of Lean's ``nlinarith``: the claim is negated,
and to the facts and the negated claim (each as ``0 ≤ e`` or ``0 < e``) are added

* the product of every pair of them (``real_le_mul``, ``real_lt_mul``), and
* ``0 ≤ t * t`` for every square ``t * t`` or ``t ^ 2`` written in them (``real_le_square``),
  these squares taking part in the products too.

Every fact is then brought to the ring normal form of ``by(ring)`` (powers with a numeral
exponent written out, products multiplied out), so that each product of variables is one
unknown, and a linear combination that is a contradiction is looked for. The proof is the
line ``real_poly_cert`` (:mod:`holpy.macros.polyarith`) with that combination as its plan; it
expands to the ordered-field lemmas of ``real``, and nothing is trusted. It is not complete: a claim that
needs a square the facts do not mention (``x*y <= x*x + y*y`` needs ``(x - y)^2``) is
closed once that square is given as a fact, e.g. ``a: 0 <= (x - y) * (x - y) =
L.real_le_square``.

Without the products (``products=False``) this is ``by(linarith)`` with the facts in ring
normal form; ``by(linarith)`` falls back to it when the plain linear proof fails.
"""

from __future__ import annotations

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Not, Term, false
from holpy.logic.logic import apply_theorem
from holpy.macros.polyarith import is_real_fact, prove_by_plan

#: Most facts (the negated claim included) whose pairwise products are formed: n facts give
#: n (n + 1) / 2 products, each multiplied out.
NLINARITH_MAX_FACTS = 8


class NlinarithException(Exception):
    """No proof found."""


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


def square_facts(props: list[Term]) -> list[ProofTerm]:
    """``0 ≤ t * t`` for every square written in the statements."""
    sq: list[Term] = []
    for p in props:
        _squares(p, sq)
    return [ProofTerm.theorem("real_le_square").substitution(x=t) for t in sq]


def n_signs(p: Term) -> int:
    """How many facts ``0 ≤ e`` / ``0 < e`` a real fact gives: two for an equation."""
    return 2 if p.is_equals() else 1


def prove(goal: Term, facts: list[ProofTerm], products: bool = True) -> ProofTerm:
    """``goal`` (a real comparison or equation, or ``false``) from ``facts``, by linear
    arithmetic on the ring normal forms of the facts and the negated goal and (``products``)
    of their pairwise products and the squares written in them; an equation as two ``≤``. A
    comparison is one ``real_poly_cert`` line, which cites only the facts it needs."""
    if goal.is_equals():
        a, b = goal.args
        both = apply_theorem("conjI", prove(a <= b, facts, products),
                             prove(b <= a, facts, products))
        return ProofTerm.theorem("real_le_antisym").substitution(x=a, y=b).equal_elim(both)
    facts = [f for f in facts if is_real_fact(f.prop)]
    pairs = None
    if products:
        facts = facts + square_facts([f.prop for f in facts] + [Not(goal)])
        n = sum(n_signs(f.prop) for f in facts) + (goal != false)
        if n > NLINARITH_MAX_FACTS:
            raise NlinarithException(
                f"{n} facts and squares (as 0 <= e / 0 < e) exceed the bound of "
                f"{NLINARITH_MAX_FACTS} for pairwise products; cite only the facts needed")
        pairs = [(i, j) for i in range(n) for j in range(i, n)]
    return prove_by_plan(goal, facts, pairs)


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
