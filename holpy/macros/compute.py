"""Checked computation on closed terms: the ``compute`` macro.

``compute goal`` proves a goal by evaluating it.  The goal is built from numerals (``nat``
and rational ``real``), the constructors of datatypes, ``if``, the logical connectives,
functions with defining equations, and quantifiers bounded by a numeral
(``∀i. i < 5 ⟶ ...``).  Evaluation rewrites it to ``true``; every rewrite is an instance of
a library theorem or a definition, so the macro is level 1: the kernel expands it to
primitive steps and nothing is evaluated on trust.  This differs from ``real_eval``,
``real_compare`` and ``nat_eval``, which the kernel takes at their word.

What it evaluates
-----------------
* **Numbers.**  ``+ - * /``, ``real_inverse``, powers with a numeral exponent, ``abs``,
  ``max``, ``min`` and the comparisons, exactly.  A rational value is kept in the form HolPy
  prints, ``p / q`` or ``-(p / q)`` in lowest terms.  Integers are computed in binary by
  :mod:`holpy.macros.linarith`.
* **Definitions.**  A constant applied to values is unfolded with its stored ``_def``
  equations, whatever theory they come from: ``ereal`` addition, ``bmax``, ``matmul`` and a
  concrete matrix are all the same to the evaluator.  Equations that a theory marks with the
  attribute ``compute_row`` are tried first; use it for a function whose definition cannot
  be run (a choice, a set) but which has equations that can.
* **Lazy parts.**  Only the chosen branch of an ``if`` is evaluated, ``∧``, ``∨`` and ``⟶``
  stop at the first side that decides them, and a function argument (``λj. A i j + x j``)
  is evaluated when it is applied.
* **Bounded quantifiers.**  ``∀i. i < n ⟶ P i`` and ``∃i. i < n ∧ P i`` with ``n`` a numeral
  after evaluation (also ``i ≤ n``), the bound in any position among the premises, as in
  ``∀i. ∀j. i < n ⟶ j < m ⟶ ...``.
* **Finite sums.**  ``sum {i. i < n} f`` (and ``nsum``) with ``n`` a numeral.

The value of a term is remembered, so a sum that occurs a hundred times in a matrix product
is computed and proved once.

A failure is a :class:`ComputeFailure` saying that the goal is false, with the values of the
bounded variables that show it, or naming the subterm that has no value.
"""

from __future__ import annotations

import re
import sys
from contextlib import contextmanager
from dataclasses import dataclass
from fractions import Fraction
from math import gcd
from typing import Dict, List, Optional, Tuple

from holpy.data import nat
from holpy.kernel import theory
from holpy.kernel.macro import Macro
from holpy.kernel.proofterm import ProofTerm, refl
from holpy.kernel.term import Eq, Forall, Implies, Inst, Lambda, Nat, Not, Real, Term, Var, false, true
from holpy.kernel.theory import register_macro
from holpy.kernel.thm import Thm
from holpy.kernel.type import BoolType, NatType, RealType
from holpy.logic import matcher
from holpy.logic.conv import arg1_conv, arg_conv, rewr_conv
from holpy.logic.logic import apply_theorem
from holpy.macros import linarith as L

#: Attribute of a theorem ``f args = rhs`` to be tried before the definition of ``f``.
ROW_ATTRIBUTE = "compute_row"

_DEF_NAME = re.compile(r"_def(_\d+)?$")


@dataclass
class Settings:
    """User settings of ``compute``.

    Attributes
    ----------
    max_steps : int
        Most terms one call may evaluate (a repeated term counts once).
    """

    max_steps: int = 200000


settings = Settings()


@contextmanager
def max_steps(n: int):
    """Run a block with another step limit: ``with compute.max_steps(10**6): ...``."""
    old = settings.max_steps
    settings.max_steps = n
    try:
        yield
    finally:
        settings.max_steps = old


class ComputeFailure(Exception):
    """``compute`` did not prove its goal.

    Attributes
    ----------
    kind : str
        ``false`` (the goal evaluates to false), ``stuck`` (a subterm has no value) or
        ``limit`` (more steps than :attr:`Settings.max_steps`, or nested too deeply).
    """

    def __init__(self, kind: str, message: str) -> None:
        super().__init__("compute: " + message)
        self.kind = kind


# ---------------------------------------------------------------------------
# Rational numerals
# ---------------------------------------------------------------------------


def _thm(name: str, **inst: Term) -> ProofTerm:
    return ProofTerm.theorem(name).substitution(**inst)


def is_rat(t: Term) -> bool:
    """Whether ``t`` is a real numeral in the form ``Real(q)``."""
    return t.is_number() and t == Real(t.dest_number())


def _rat(t: Term) -> Fraction:
    return Fraction(t.dest_number())


def _as_quotient(t: Term) -> Tuple[ProofTerm, int, int]:
    """``t = n / d`` with integer numerals, ``d > 0``; also ``n`` and ``d``."""
    q = _rat(t)
    if q.denominator == 1:
        return _thm("real_divide_1", x=t), q.numerator, 1
    if q > 0:
        return refl(t), q.numerator, q.denominator
    # -(p / d) = -p / d
    return (_thm("real_neg_divide", x=Real(-q.numerator), y=Real(q.denominator)),
            q.numerator, q.denominator)


def _nonzero(n: int) -> ProofTerm:
    return L.num_nonzero(n)


def _of_quotient(t: Term) -> ProofTerm:
    """``n / d = q`` for integer numerals with ``d > 0``, ``q`` in lowest terms."""
    n, d = L.dest_num(t.arg1), L.dest_num(t.arg)
    assert n is not None and d is not None and d > 0, "_of_quotient: %s" % t
    g = gcd(n, d)
    pt = refl(t)
    if g > 1:
        n1, d1 = n // g, d // g
        cross = L.num_mul(Real(n) * Real(d1)).transitive(
            L.num_mul(Real(d) * Real(n1)).symmetric())
        pt = _thm("real_divide_eq", a=Real(n), b=Real(d), c=Real(n1), d=Real(d1)).implies_elim(
            _nonzero(d), _nonzero(d1), cross)
        n, d = n1, d1
    if d == 1:
        return pt.transitive(_thm("real_div_1", x=Real(n)))
    if n < 0:
        return pt.transitive(_thm("real_neg_divide", x=Real(-n), y=Real(d)).symmetric())
    return pt


def rat_add(t: Term) -> ProofTerm:
    """``x + y = z`` for rational numerals."""
    x, y = t.arg1, t.arg
    if L.is_num(x) and L.is_num(y):
        return L.num_add(t)
    if x.is_zero():
        return refl(t).on_rhs(rewr_conv("real_add_lid"))
    if y.is_zero():
        return refl(t).on_rhs(rewr_conv("real_add_rid"))
    (px, a, b), (py, c, d) = _as_quotient(x), _as_quotient(y)
    pt = refl(t.head).combination(px).combination(py)
    A, B, C, D = Real(a), Real(b), Real(c), Real(d)
    if b == d:
        pt = pt.transitive(_thm("real_divide_add_same", a=A, b=C, c=B).implies_elim(_nonzero(b)))
        return pt.on_rhs(arg1_conv(L.FunConv(L.num_add)), L.FunConv(_of_quotient))
    pt = pt.transitive(_thm("real_divide_add", a=A, b=B, c=C, d=D).implies_elim(
        _nonzero(b), _nonzero(d)))
    return pt.on_rhs(
        arg1_conv(arg1_conv(L.FunConv(L.num_mul))), arg1_conv(arg_conv(L.FunConv(L.num_mul))),
        arg1_conv(L.FunConv(L.num_add)), arg_conv(L.FunConv(L.num_mul)), L.FunConv(_of_quotient))


def rat_mul(t: Term) -> ProofTerm:
    """``x * y = z`` for rational numerals."""
    x, y = t.arg1, t.arg
    if L.is_num(x) and L.is_num(y):
        return L.num_mul(t)
    if x.is_zero():
        return refl(t).on_rhs(rewr_conv("real_mul_lzero"))
    if y.is_zero():
        return refl(t).on_rhs(rewr_conv("real_mul_rzero"))
    (px, a, b), (py, c, d) = _as_quotient(x), _as_quotient(y)
    pt = refl(t.head).combination(px).combination(py)
    pt = pt.transitive(_thm("real_divide_mult", a=Real(a), b=Real(b), c=Real(c), d=Real(d))
                       .implies_elim(_nonzero(b), _nonzero(d)))
    return pt.on_rhs(arg1_conv(L.FunConv(L.num_mul)), arg_conv(L.FunConv(L.num_mul)),
                     L.FunConv(_of_quotient))


def rat_neg(t: Term) -> ProofTerm:
    """``-x = z`` for a rational numeral ``x``."""
    x = t.arg
    if x.is_zero():
        return refl(t).on_rhs(rewr_conv("real_neg_0"))
    if x.is_uminus():
        return refl(t).on_rhs(rewr_conv("real_neg_neg"))
    return refl(t)


def rat_sub(t: Term) -> ProofTerm:
    """``x - y = z`` for rational numerals."""
    return refl(t).on_rhs(rewr_conv("real_minus_def"), arg_conv(L.FunConv(rat_neg)),
                          L.FunConv(rat_add))


def rat_inverse(t: Term) -> ProofTerm:
    """``real_inverse x = z`` for a rational numeral; the inverse of 0 is 0, as in HOL Light."""
    x = t.arg
    if x.is_zero():
        return ProofTerm.theorem("real_inv_0")
    z = Real(1 / _rat(x))
    return _thm("real_mul_linv_uniq", x=z, y=x).implies_elim(rat_mul(z * x))


def rat_div(t: Term) -> ProofTerm:
    """``x / y = z`` for rational numerals; ``x / 0 = 0``, as in HOL Light."""
    if is_rat(t):
        return refl(t)
    d = L.dest_num(t.arg)
    if L.is_num(t.arg1) and d is not None and d > 0:
        if t.arg1.is_zero():
            return refl(t).on_rhs(rewr_conv("real_divide_def"), rewr_conv("real_mul_lzero"))
        return _of_quotient(t)
    return refl(t).on_rhs(rewr_conv("real_divide_def"), arg_conv(L.FunConv(rat_inverse)),
                          L.FunConv(rat_mul))


def rat_pos(x: Term) -> ProofTerm:
    """``0 < x`` for a positive rational numeral."""
    q = _rat(x)
    if q.denominator == 1:
        return L.num_pos(q.numerator)
    return apply_theorem("real_lt_div", L.num_pos(q.numerator), L.num_pos(q.denominator))


def rat_less(x: Term, y: Term) -> ProofTerm:
    """``x < y`` for rational numerals with ``x`` less than ``y``."""
    if x.is_zero():
        return rat_pos(y)
    diff = rat_sub(y - x)
    pos = rat_pos(diff.rhs).on_prop(arg_conv(L.EqConv(diff.symmetric())))
    return pos.on_prop(rewr_conv("real_sub_lt"))


def rat_less_eq(x: Term, y: Term) -> ProofTerm:
    """``x ≤ y`` for rational numerals with ``x`` at most ``y``."""
    if x == y:
        return _thm("real_le_refl", x=x)
    return apply_theorem("real_lt_imp_le", rat_less(x, y))


def _is_true(pt: ProofTerm) -> ProofTerm:
    """``P = true`` from ``P``."""
    return pt.on_prop(rewr_conv("eq_true"))


def _is_false(pt: ProofTerm) -> ProofTerm:
    """``P = false`` from ``¬P``."""
    return pt.on_prop(rewr_conv("eq_false"))


def rat_compare(t: Term) -> ProofTerm:
    """``t = true`` or ``t = false`` for ``=``, ``≤`` or ``<`` between rational numerals."""
    x, y = t.arg1, t.arg
    p, q = _rat(x), _rat(y)
    if t.is_equals():
        if p == q:
            return _is_true(refl(x))
        if p < q:
            return _is_false(apply_theorem("real_lt_neq", rat_less(x, y)))
        return _is_false(apply_theorem("ineq_sym", apply_theorem("real_lt_neq", rat_less(y, x))))
    if t.is_less_eq():
        if p <= q:
            return _is_true(rat_less_eq(x, y))
        gt = rat_less(y, x).on_prop(rewr_conv("real_greater_def", sym=True))
        return _is_false(gt.on_prop(rewr_conv("real_not_leq", sym=True)))
    if p < q:
        return _is_true(rat_less(x, y))
    return _is_false(rat_less_eq(y, x).on_prop(rewr_conv("real_not_lt", sym=True)))


# ---------------------------------------------------------------------------
# Natural numbers
# ---------------------------------------------------------------------------


def _is_nat_num(t: Term) -> bool:
    return t.get_type() == NatType and t.is_number()


def suc_form(n: int) -> ProofTerm:
    """``n = Suc (n - 1)`` for a numeral ``n ≥ 1``."""
    eq = nat.Suc_conv().get_proof_term(nat.Suc(Nat(n - 1).arg if n > 2 else Nat(n - 1)))
    eq = eq.on_rhs(nat.rewr_of_nat_conv(sym=True))
    return eq.on_lhs(arg_conv(nat.rewr_of_nat_conv(sym=True))).symmetric()


def nat_minus(t: Term) -> ProofTerm:
    """``m - n = d`` for nat numerals (0 when ``m ≤ n``)."""
    m, n = t.arg1.dest_number(), t.arg.dest_number()
    if m <= n:
        return nat.nat_less_eq(t.arg1, t.arg).on_prop(rewr_conv("sub_eq_0", sym=True))
    split = nat.nat_conv().get_proof_term(Nat(m - n) + t.arg).symmetric()
    return refl(t).on_rhs(arg1_conv(L.EqConv(split)), rewr_conv("nat_plus_minus"))


def nat_compare(t: Term) -> ProofTerm:
    """``t = true`` or ``t = false`` for ``=``, ``≤`` or ``<`` between nat numerals."""
    a, b = t.arg1, t.arg
    m, n = a.dest_number(), b.dest_number()
    if t.is_equals():
        return _is_true(refl(a)) if m == n else _is_false(nat.nat_const_ineq(a, b))
    if t.is_less_eq():
        if m <= n:
            return _is_true(nat.nat_less_eq(a, b))
        return _is_false(nat.nat_less(b, a).on_prop(rewr_conv("not_le", sym=True)))
    if m < n:
        return _is_true(nat.nat_less(a, b))
    return _is_false(nat.nat_less_eq(b, a).on_prop(rewr_conv("not_lt", sym=True)))


# ---------------------------------------------------------------------------
# Defining equations
# ---------------------------------------------------------------------------


@dataclass
class Row:
    """One equation ``f p1 ... pn = rhs`` used to unfold ``f``."""

    name: str
    pt: ProofTerm
    args: List[Term]

    @classmethod
    def make(cls, name: str) -> "Row":
        pt = ProofTerm.theorem(name)
        return cls(name, pt, pt.prop.lhs.args)


def _is_definition(thy, name: str, head: Term) -> bool:
    """Whether ``name`` is the name a definition of the constant ``head`` gives its equations:
    ``f_def`` or ``f_def_1``, ``f_def_2``, ..."""
    return _DEF_NAME.sub("", name) == thy.get_overload_const_name(head.name, head.get_type())


def _rows(thy) -> Dict[str, List[Row]]:
    """Head constant to its equations: marked rows first, then definitions in order."""
    theorems = thy.data["theorems"]
    marked = [n for n, attrs in thy.data["attributes"].items() if ROW_ATTRIBUTE in attrs]
    out: Dict[str, List[Row]] = {}
    for name in marked + [n for n in theorems if _DEF_NAME.search(n) and n not in set(marked)]:
        th = theorems.get(name)
        if th is None or th.hyps or not th.prop.is_equals():
            continue
        head = th.prop.lhs.head
        if head.is_const() and (name in marked or _is_definition(thy, name, head)):
            out.setdefault(head.name, []).append(Row.make(name))
    return out


_rows_cache: dict = {}


def rows_for_theory() -> Dict[str, List[Row]]:
    """The equations of the current theory (cached until the theory grows)."""
    thy = theory.thy
    key = (id(thy), len(thy.data["theorems"]), len(thy.data["attributes"]))
    if _rows_cache.get("key") != key or _rows_cache.get("thy") is not thy:
        _rows_cache.update(key=key, thy=thy, rows=_rows(thy))
    return _rows_cache["rows"]


# ---------------------------------------------------------------------------
# The evaluator
# ---------------------------------------------------------------------------


class Evaluator:
    """Evaluates closed terms, returning for each a proof of ``term = value``."""

    def __init__(self) -> None:
        self.rows = rows_for_theory()
        self.memo: Dict[Term, ProofTerm] = {}
        self.steps = 0
        self.fresh = 0
        self.depth = 0

    # -- entry ----------------------------------------------------------------
    def eval(self, t: Term) -> ProofTerm:
        """Proof of ``t = v``, ``v`` the value of ``t`` (or ``t`` as far as it evaluates)."""
        pt = self.memo.get(t)
        if pt is None:
            self.steps += 1
            if self.steps > settings.max_steps:
                raise ComputeFailure("limit", "more than %d steps; raise "
                                     "compute.settings.max_steps to go on" % settings.max_steps)
            if self.depth > sys.getrecursionlimit() // 5:
                raise _too_deep()
            self.depth += 1
            pt = self._eval(t)
            self.depth -= 1
            self.memo[t] = pt
        return pt

    def _then(self, pt: ProofTerm) -> ProofTerm:
        """``t = v`` from ``t = t'``: go on with ``t'``."""
        return pt.transitive(self.eval(pt.rhs))

    def _eval(self, t: Term) -> ProofTerm:
        if t.is_abs() or t.is_var() or t.is_svar() or t.is_bound():
            return refl(t)
        T = t.get_type()
        if T in (NatType, RealType) and t.is_number() and (T == NatType or is_rat(t)):
            return refl(t)
        if T == BoolType:
            pt = self._logic(t)
            if pt is not None:
                return pt
        if t.is_comb("IF", 3):
            return self._if(t)
        f, args = t.strip_comb()
        if f.is_abs():
            return self._then(_head_beta(t))
        pt = self._bounded_sum(t)
        if pt is not None:
            return pt
        # Call by value, but a function argument (a matrix power, say) stays as it is: it
        # is evaluated entry by entry when applied, and the terms of the proof stay small.
        pt = refl(f)
        for a in args:
            pt = pt.combination(refl(a) if a.get_type().is_fun() else self.eval(a))
        s = pt.rhs
        step = self._builtin(s)
        if step is not None:
            return pt.transitive(step)
        step = self._constructor_eq(s) or self._unfold(s)
        if step is None:
            return pt
        return self._then(pt.transitive(step))

    # -- numbers ----------------------------------------------------------------
    def _builtin(self, t: Term) -> Optional[ProofTerm]:
        """The value of an operation on numerals, or None."""
        args = t.args
        if not args:
            return None
        T = args[-1].get_type()
        if t.is_comb("of_nat", 1) and t.get_type() == RealType and _is_nat_num(args[0]):
            if args[0].is_zero():
                return refl(t).on_rhs(rewr_conv("real_zero_def", sym=True))
            if args[0].is_one():
                return refl(t).on_rhs(rewr_conv("real_one_def", sym=True))
            return refl(t).on_rhs(rewr_conv("real_of_nat_id"))
        if T == RealType and all(a.get_type() == T and is_rat(a) for a in args):
            return self._rat_op(t)
        if T == NatType and all(_is_nat_num(a) for a in args):
            if t.is_comb("Suc", 1) or t.is_plus() or t.is_times():
                return nat.nat_conv().get_proof_term(t)
            if t.is_minus():
                return nat_minus(t)
            if t.is_equals() or t.is_less_eq() or t.is_less():
                return nat_compare(t)
        return None

    @staticmethod
    def _rat_op(t: Term) -> Optional[ProofTerm]:
        if t.is_plus():
            return rat_add(t)
        if t.is_minus():
            return rat_sub(t)
        if t.is_uminus():
            return rat_neg(t)
        if t.is_times():
            return rat_mul(t)
        if t.is_divides():
            return rat_div(t)
        if t.is_real_inverse():
            return rat_inverse(t)
        if t.is_equals() or t.is_less_eq() or t.is_less():
            return rat_compare(t)
        return None

    # -- definitions --------------------------------------------------------------
    def _unfold(self, t: Term) -> Optional[ProofTerm]:
        """One use of a defining equation at the root of ``t``, or None."""
        head, args = t.strip_comb()
        if not head.is_const():
            return None
        for row in self.rows.get(head.name, ()):
            k = len(row.args)
            if k > len(args):
                continue
            pt = self._row(row, head, args[:k])
            if pt is None:
                continue
            for a in args[k:]:
                pt = pt.combination(refl(a))
            return pt
        return None

    def _row(self, row: Row, head: Term, args: List[Term]) -> Optional[ProofTerm]:
        """``head args = rhs`` by ``row``; a numeral is written ``Suc k`` where the row asks."""
        inst = Inst()
        try:
            for p, a in zip(row.args, args):
                if p.is_comb("Suc", 1) and _is_nat_num(a) and a.dest_number() >= 1:
                    a = nat.Suc(Nat(a.dest_number() - 1))
                inst = matcher.first_order_match(p, a, inst)
        except matcher.MatchException:
            return None
        pre = refl(head)
        for p, a in zip(row.args, args):
            if p.is_comb("Suc", 1) and _is_nat_num(a) and a.dest_number() >= 1:
                pre = pre.combination(suc_form(a.dest_number()))
            else:
                pre = pre.combination(refl(a))
        pt = row.pt.substitution(inst)
        if pt.lhs != pre.rhs:  # an overloaded constant at another type
            return None
        return pre.transitive(pt)

    def _constructor_eq(self, t: Term) -> Optional[ProofTerm]:
        """``C a = C b`` to equations of the arguments, ``C a = D b`` to ``false``."""
        if not t.is_equals():
            return None
        a, b = t.lhs, t.rhs
        if a == b:
            return _is_true(refl(a))
        T = a.get_type()
        if not (T.is_tconst() and a.head.is_const() and b.head.is_const()):
            return None
        ca, cb = a.head.name, b.head.name
        theorems = theory.thy.data["theorems"]
        if ca != cb:
            if "%s_%s_%s_neq" % (T.name, ca, cb) in theorems:
                neq = self._match("%s_%s_%s_neq" % (T.name, ca, cb), Not(t))
            elif "%s_%s_%s_neq" % (T.name, cb, ca) in theorems:
                neq = apply_theorem("ineq_sym",
                                    self._match("%s_%s_%s_neq" % (T.name, cb, ca), Not(Eq(b, a))))
            else:
                return None
            return _is_false(neq)
        inject = "%s_%s_inject" % (T.name, ca)
        if inject not in theorems or len(a.args) != len(b.args):
            return None
        fwd = apply_theorem(inject, ProofTerm.assume(t))
        conj = fwd.prop
        eqs, rest = [], ProofTerm.assume(conj)
        for _ in range(len(a.args) - 1):
            eqs.append(apply_theorem("conjD1", rest))
            rest = apply_theorem("conjD2", rest)
        back = refl(a.head)
        for e in eqs + [rest]:
            back = back.combination(e)
        return fwd.implies_intr(t).equal_intr(back.implies_intr(conj))

    @staticmethod
    def _match(name: str, prop: Term) -> ProofTerm:
        pt = ProofTerm.theorem(name)
        return pt.substitution(matcher.first_order_match(pt.prop, prop))

    # -- logic ----------------------------------------------------------------------
    def _if(self, t: Term) -> ProofTerm:
        c, a, b = t.args
        pc = self.eval(c)
        if pc.rhs == true:
            cond = pc.symmetric().equal_elim(ProofTerm.theorem("trueI"))
            return self._then(refl(t).on_rhs(rewr_conv("if_P", conds=[cond])))
        if pc.rhs == false:
            cond = refl(Not(c).head).combination(pc).symmetric().equal_elim(
                ProofTerm.theorem("not_false_res"))
            return self._then(refl(t).on_rhs(rewr_conv("if_not_P", conds=[cond])))
        return refl(t)

    def _logic(self, t: Term) -> Optional[ProofTerm]:
        """Connectives, evaluated left to right and only as far as needed."""
        if t == true or t == false:
            return refl(t)
        if t.is_not():
            pt = refl(t.head).combination(self.eval(t.arg))
            if pt.rhs.arg == true:
                return pt.on_rhs(rewr_conv("not_true"))
            if pt.rhs.arg == false:
                return pt.on_rhs(rewr_conv("not_false"))
            return pt
        if t.is_conj():
            return self._binary(t, true, "conj_true_left", "conj_true_right",
                                false, "conj_false_right", "conj_false_left")
        if t.is_disj():
            return self._binary(t, false, "disj_false_left", "disj_false_right",
                                true, "disj_true_left", "disj_true_right")
        if t.is_implies():
            return self._implies(t)
        if t.is_forall():
            return self._forall(t)
        if t.is_exists():
            return self._exists(t)
        if t.is_equals() and t.lhs.get_type() == BoolType:
            pt = refl(t.fun.fun).combination(self.eval(t.lhs)).combination(self.eval(t.rhs))
            a, b = pt.rhs.args
            if a == b:
                return pt.transitive(_is_true(refl(a)))
            if b == true:
                return pt.transitive(_thm("eq_true", A=a).symmetric())
            if b == false:
                return self._then(pt.transitive(_thm("eq_false", A=a).symmetric()))
            return pt
        return None

    def _binary(self, t: Term, neutral: Term, neutral_l: str, neutral_r: str,
                absorbing: Term, absorbing_l: str, absorbing_r: str) -> ProofTerm:
        """``∧`` or ``∨``; the right side is evaluated only if the left does not decide."""
        pt = refl(t.fun.fun).combination(self.eval(t.arg1)).combination(refl(t.arg))
        if pt.rhs.arg1 == absorbing:
            return pt.on_rhs(rewr_conv(absorbing_l))
        if pt.rhs.arg1 == neutral:
            return self._then(pt.on_rhs(rewr_conv(neutral_l)))
        pt = pt.on_rhs(arg_conv(L.FunConv(self.eval)))
        if pt.rhs.arg == absorbing:
            return pt.on_rhs(rewr_conv(absorbing_r))
        if pt.rhs.arg == neutral:
            return pt.on_rhs(rewr_conv(neutral_r))
        return pt

    def _implies(self, t: Term) -> ProofTerm:
        a, b = t.args
        pa = self.eval(a)
        if pa.rhs == false:
            bad = pa.equal_elim(ProofTerm.assume(a))
            return _is_true(apply_theorem("falseE", bad, concl=b).implies_intr(a))
        pb = self.eval(b)
        if pb.rhs == true:
            return _is_true(self._holds(pb).implies_intr(a))
        if pa.rhs == true:  # (a ⟶ b) = b
            fwd = ProofTerm.assume(t).implies_elim(self._holds(pa)).implies_intr(t)
            back = ProofTerm.assume(b).implies_intr(a).implies_intr(b)
            return fwd.equal_intr(back).transitive(pb)
        return refl(t.head).combination(pa).combination(pb)

    @staticmethod
    def _holds(pt: ProofTerm) -> ProofTerm:
        """``P`` from ``P = true``."""
        return pt.symmetric().equal_elim(ProofTerm.theorem("trueI"))

    # -- bounded quantifiers ----------------------------------------------------------
    def _var(self, t: Term) -> Var:
        self.fresh += 1
        return Var("%s'%d" % (t.arg.var_name, self.fresh), t.arg.var_T)

    def _bound_of(self, x: Var, g: Term) -> Optional[ProofTerm]:
        """``g = (x < n)`` with ``n`` a numeral, for ``g`` of the form ``x < e`` or ``x ≤ e``."""
        if not (g.is_less() or g.is_less_eq()) or g.arg1 != x or x.occurs_var(g.arg):
            return None
        pt = refl(g).on_rhs(arg_conv(L.FunConv(self.eval)))
        if not _is_nat_num(pt.rhs.arg):
            return None
        if g.is_less_eq():
            pt = pt.on_rhs(rewr_conv("less_Suc_lesseq", sym=True), arg_conv(nat.nat_conv()))
        return pt

    def _below(self, x: Var, n: int, P: Term, cases: List[ProofTerm]) -> ProofTerm:
        """``∀x. x < n ⟶ P`` from proofs of ``P`` at ``0 .. n - 1``."""
        lam = Lambda(x, P)
        if n == 0:
            pt = _thm("all_less_0", P=lam).forall_elim(x)
        else:
            pt = self._between(x, lam, 0, n, cases).forall_elim(x).implies_elim(
                _thm("le_0", n=x))
        h = ProofTerm.assume(x < Nat(n))
        pt = ProofTerm.beta_conv(lam(x)).equal_elim(pt.implies_elim(h))
        return pt.implies_intr(h.prop).forall_intr(x)

    def _between(self, x: Var, lam: Term, a: int, b: int, cases: List[ProofTerm]) -> ProofTerm:
        """``∀x. a ≤ x ⟶ x < b ⟶ lam x`` for ``a < b``.  Halving the range keeps the proof
        shallow.  ``lam x`` stays unreduced, so that no step walks through it."""
        if b - a > 1:
            m = (a + b) // 2
            return _thm("all_between_join", P=lam, a=Nat(a), b=Nat(m), c=Nat(b)).implies_elim(
                self._between(x, lam, a, m, cases), self._between(x, lam, m, b, cases))
        case = ProofTerm.beta_conv(lam(Nat(a))).symmetric().equal_elim(cases[a])
        pt = _thm("all_between_one", P=lam, n=Nat(a)).implies_elim(case).forall_elim(x)
        low = ProofTerm.assume(Nat(a) <= x)
        # Suc a is the numeral a + 1
        guard = refl(pt.prop.arg.arg1).on_rhs(arg_conv(L.EqConv(suc_form(b).symmetric())))
        below = guard.symmetric().equal_elim(ProofTerm.assume(guard.rhs))
        pt = pt.implies_elim(low, below)
        return pt.implies_intr(guard.rhs).implies_intr(low.prop).forall_intr(x)

    def _forall(self, t: Term) -> ProofTerm:
        if t.arg.is_abs() is False or t.arg.var_T != NatType:
            return refl(t)
        x = self._var(t)
        body = t.arg.subst_bound(x)
        # the binders and premises in front of the conclusion, down to the bound of x
        spine: List[Tuple[str, Term]] = []
        cur, bound = body, None
        while bound is None:
            if cur.is_forall():
                y = self._var(cur)
                spine.append(("all", y))
                cur = cur.arg.subst_bound(y)
            elif cur.is_implies():
                bound = self._bound_of(x, cur.arg1)
                if bound is None:
                    spine.append(("imp", cur.arg1))
                cur = cur.arg
            else:
                return refl(t)
        rest = cur  # the formula without the bound: spine ⟶ rest
        for kind, u in reversed(spine):
            rest = Forall(u, rest) if kind == "all" else Implies(u, rest)
        guard = bound.lhs
        n = bound.rhs.arg.dest_number()
        cases = []
        for k in range(n):
            pt = self.eval(_subst_var(rest, x, Nat(k)))
            if pt.rhs == false:
                return self._forall_false(t, x, k, spine, guard, bound, pt)
            if pt.rhs != true:
                raise self.stuck(pt.rhs)
            cases.append(self._holds(pt))
        # put the bound back in its place
        pt = self._below(x, n, rest, cases).forall_elim(x).implies_elim(
            bound.equal_elim(ProofTerm.assume(guard)))
        for kind, u in spine:
            pt = pt.forall_elim(u) if kind == "all" else pt.implies_elim(ProofTerm.assume(u))
        pt = pt.implies_intr(guard)
        for kind, u in reversed(spine):
            pt = pt.forall_intr(u) if kind == "all" else pt.implies_intr(u)
        pt = pt.forall_intr(x)
        assert pt.prop == t, "compute: %s is not %s" % (pt.prop, t)
        return _is_true(pt)

    def _forall_false(self, t, x, k, spine, guard, bound, bad) -> ProofTerm:
        """``t = false`` from ``rest[k] = false``."""
        num = Nat(k)
        pt = ProofTerm.assume(t).forall_elim(num)
        moved = [(kind, u if kind == "all" else _subst_var(u, x, num)) for kind, u in spine]
        for kind, u in moved:
            pt = pt.forall_elim(u) if kind == "all" else pt.implies_elim(ProofTerm.assume(u))
        in_range = self._holds(self.eval(_subst_var(guard, x, num)))
        pt = pt.implies_elim(in_range)
        for kind, u in reversed(moved):
            pt = pt.forall_intr(u) if kind == "all" else pt.implies_intr(u)
        return _is_false(apply_theorem("negI", bad.equal_elim(pt).implies_intr(t)))

    def _exists(self, t: Term) -> ProofTerm:
        if t.arg.is_abs() is False or t.arg.var_T != NatType:
            return refl(t)
        x = self._var(t)
        body = t.arg.subst_bound(x)
        bound, get = None, None
        for k, g in enumerate(body.strip_conj()):
            bound = self._bound_of(x, g)
            if bound is not None:
                get = k
                break
        if bound is None:
            return refl(t)
        n = bound.rhs.arg.dest_number()
        cases = []
        for k in range(n):
            pt = self.eval(_subst_var(body, x, Nat(k)))
            if pt.rhs == true:
                return _is_true(apply_theorem("exI", self._holds(pt), concl=t))
            if pt.rhs != false:
                raise self.stuck(pt.rhs)
            inst = pt.lhs
            cases.append(apply_theorem(
                "negI", pt.equal_elim(ProofTerm.assume(inst)).implies_intr(inst)))
        none = self._below(x, n, Not(body), cases)
        h = ProofTerm.assume(body)
        g = h
        for _ in range(get):
            g = apply_theorem("conjD2", g)
        if g.prop != bound.lhs:
            g = apply_theorem("conjD1", g)
        bad = apply_theorem("negE", none.forall_elim(x).implies_elim(bound.equal_elim(g)), h)
        bad = apply_theorem("exE", ProofTerm.assume(t),
                            bad.implies_intr(body).forall_intr(x))
        return _is_false(apply_theorem("negI", bad.implies_intr(t)))

    # -- finite sums --------------------------------------------------------------------
    def _bounded_sum(self, t: Term) -> Optional[ProofTerm]:
        """``sum {i. i < n} f`` and ``nsum {i. i < n} f`` with ``n`` a numeral."""
        if not (t.is_comb("sum", 2) or t.is_comb("nsum", 2)):
            return None
        s, f = t.args
        if not (s.is_comb("collect", 1) and s.arg.is_abs() and s.arg.var_T == NatType):
            return None
        x = self._var(s)
        bound = self._bound_of(x, s.arg.subst_bound(x))
        if bound is None:
            return None
        n = bound.rhs.arg.dest_number()
        same = refl(s.head).combination(bound.abstraction(x))
        pre = refl(t.head).combination(same).combination(refl(f))
        name = t.head.name
        # partial sums from 0 up: S(0) = 0, S(k + 1) = S(k) + f k
        acc = _thm(name + "_less_0", f=f)
        for k in range(n):
            step = _thm(name + "_Suc_natseg_lt", k=Nat(k), f=f)
            step = step.transitive(refl(step.rhs.fun.fun).combination(acc).combination(
                self.eval(step.rhs.arg)))
            total = self._builtin(step.rhs)
            if total is None:
                raise self.stuck(step.rhs)
            y = Var(x.name, NatType)
            suc = refl(y < Nat(k + 1)).on_rhs(arg_conv(L.EqConv(suc_form(k + 1))))
            sets = refl(s.head).combination(suc.abstraction(y))
            acc = refl(t.head).combination(sets).combination(refl(f)).transitive(
                step, total)
        return pre.transitive(acc)

    # -- failures -----------------------------------------------------------------------
    def stuck(self, t: Term) -> ComputeFailure:
        """The failure that names the smallest subterm of ``t`` without a value."""
        return ComputeFailure("stuck", "no value for `%s`%s" % (
            _innermost_stuck(t, self), _why_stuck(_innermost_stuck(t, self), self)))


def _head_beta(t: Term) -> ProofTerm:
    """``(λx y. b) s u ... = b[s, u] ...``: beta at the head only, the result is not
    normalised (the evaluator reaches what is left when it needs it)."""
    if t.fun.is_abs():
        return ProofTerm.beta_conv(t)
    pt = _head_beta(t.fun).combination(refl(t.arg))
    return pt.transitive(ProofTerm.beta_conv(pt.rhs)) if pt.rhs.fun.is_abs() else pt


def _subst_var(t: Term, x: Var, s: Term) -> Term:
    """``t`` with the free variable ``x`` replaced by ``s``."""
    return Lambda(x, t).subst_bound(s)


def _is_value(t: Term) -> bool:
    return t.is_abs() or t == true or t == false or (
        t.get_type() in (NatType, RealType) and t.is_number())


def _innermost_stuck(t: Term, ev: Evaluator) -> Term:
    """The first smallest subterm the evaluator could not reduce to a value."""
    if t.is_comb():
        for a in t.args:
            if not _is_value(a) and a.strip_comb()[0].is_const() and a.args \
                    and ev.eval(a).rhs == a and not _is_constructor(a):
                return _innermost_stuck(a, ev)
            if a.is_var():
                return a
    return t


def _is_constructor(t: Term) -> bool:
    T = t.get_type()
    return T.is_tconst() and t.head.is_const() and (
        "%s_%s_inject" % (T.name, t.head.name) in theory.thy.data["theorems"])


def _why_stuck(t: Term, ev: Evaluator) -> str:
    if t.is_var():
        return ": it is a variable, and compute evaluates closed terms only"
    if t.is_forall() or t.is_exists():
        return ": a quantifier needs a numeral bound, such as `i < 5`, on a nat variable"
    if t.head.is_const() and t.head.name in ev.rows:
        return ": none of the equations of `%s` applies to these arguments" % t.head.name
    if t.head.is_const():
        return ": `%s` has no defining equation" % t.head.name
    return ""


# ---------------------------------------------------------------------------
# The macro
# ---------------------------------------------------------------------------


def _false_message(goal: Term, ev: Evaluator) -> str:
    """The goal and, for bounded ``∀``, the first values where it fails."""
    values: List[str] = []
    t = goal
    while t.is_forall() or t.is_implies() or t.is_conj():
        if t.is_forall():
            x = ev._var(t)
            body, found = t.arg.subst_bound(x), None
            for k in range(settings.max_steps):
                inst = _subst_var(body, x, Nat(k))
                if ev.eval(inst).rhs == false:
                    found = inst
                    values.append("%s = %d" % (t.arg.var_name, k))
                    break
            t = found
        elif t.is_implies():
            t = t.arg
        else:
            t = t.arg1 if ev.eval(t.arg1).rhs == false else t.arg
    msg = "the goal is false"
    if values:
        msg += " at " + ", ".join(values)
    if t.is_equals() or t.is_less_eq() or t.is_less():
        a, b = ev.eval(t.arg1).rhs, ev.eval(t.arg).rhs
        msg += ": `%s` has the sides %s and %s" % (t, a, b)
    return msg


def _too_deep() -> ComputeFailure:
    return ComputeFailure("limit", "the evaluation is nested too deeply, for example a function "
                          "that calls itself a few hundred times; split the claim, or raise "
                          "sys.setrecursionlimit")


def _depth(pt: ProofTerm) -> int:
    """How deep a recursive walk over ``pt`` goes that visits each theorem once."""
    seen, deepest = {pt.th}, 0
    stack = [iter(pt.prevs)]
    while stack:
        deepest = max(deepest, len(stack))
        prev = next(stack[-1], None)
        if prev is None:
            stack.pop()
        elif prev.th not in seen:
            seen.add(prev.th)
            stack.append(iter(prev.prevs))
    return deepest


def prove(goal: Term) -> ProofTerm:
    """Proof of a closed ``goal`` by evaluation; raise :class:`ComputeFailure` otherwise."""
    try:
        pt = _prove(goal)
    except RecursionError:
        raise _too_deep() from None
    if _depth(pt) > sys.getrecursionlimit() * 7 // 10:  # ProofTerm.export is recursive
        raise _too_deep()
    return pt


def _prove(goal: Term) -> ProofTerm:
    ev = Evaluator()
    pt = ev.eval(goal)
    if pt.rhs == true:
        return ev._holds(pt)
    if pt.rhs == false:
        raise ComputeFailure("false", _false_message(goal, ev))
    raise ev.stuck(pt.rhs)


def value(t: Term) -> ProofTerm:
    """Proof of ``t = v`` with ``v`` the value of ``t``."""
    return Evaluator().eval(t)


#: Goals proved in the current theory, so that a step that is built, stored and re-read is
#: searched once.  Only the fact that it succeeded is kept: the kernel gets a new proof.
_proved: dict = {}


def _check(goal: Term) -> Thm:
    """The theorem ``goal``, after evaluating it once."""
    rows_for_theory()
    if _proved.get("rows") is not _rows_cache["rows"]:
        _proved.clear()
        _proved.update(rows=_rows_cache["rows"], goals=set())
    if goal not in _proved["goals"]:
        prove(goal)
        _proved["goals"].add(goal)
    return Thm(goal)  # with the bound names of ``goal``; the proof has others


def compute_step(goal: Term) -> ProofTerm:
    """One ``compute`` proof step for ``goal``; fails now if the goal does not evaluate."""
    return ProofTerm("compute", goal, [], th=_check(goal))


#: Library theorems a ``compute`` proof may cite, by the theory that stores each (see
#: ``holpy.pyproof.basis``). The other citations are the equations it unfolds and the
#: constructor facts of datatypes, which depend on the theory: ``ComputeMacro.in_basis``.
COMPUTE_BASIS = {
    "logic_base": (
        "conjD1", "conjD2", "exE", "exI", "falseE", "if_P", "if_not_P", "ineq_sym", "negE",
        "negI", "not_false_res", "trueI",
    ),
    "logic": (
        "conj_false_left", "conj_false_right", "conj_true_left", "conj_true_right",
        "disj_false_left", "disj_false_right", "disj_true_left", "disj_true_right", "eq_false",
        "eq_true", "not_false", "not_true",
    ),
    "nat": (
        "add_1_left", "add_1_right", "all_between_join", "all_between_one", "all_less_0",
        "bit0_Suc", "bit0_bit0_add", "bit0_bit0_mult", "bit0_bit1_add", "bit0_bit1_mult",
        "bit1_Suc", "bit1_bit0_add", "bit1_bit0_mult", "bit1_bit1_add", "bit1_bit1_mult",
        "le_0", "less_Suc_lesseq", "mult_0_right", "mult_1_left", "mult_1_right",
        "nat_plus_minus", "not_le", "not_lt", "one_Suc", "sub_eq_0",
    ),
    "real": (
        "real_add_assoc", "real_add_comm", "real_add_lid", "real_add_linv", "real_add_rid",
        "real_add_rinv", "real_div_1", "real_divide_1", "real_divide_add",
        "real_divide_add_same", "real_divide_eq", "real_divide_mult", "real_greater_def",
        "real_inv_0", "real_le_refl", "real_lt_div", "real_lt_imp_le", "real_lt_neq",
        "real_mul_linv_uniq", "real_mul_lneg", "real_mul_lzero", "real_mul_rneg",
        "real_mul_rzero", "real_neg_0", "real_neg_add", "real_neg_divide", "real_neg_neg",
        "real_not_leq", "real_not_lt", "real_of_nat_add", "real_of_nat_id", "real_of_nat_lt",
        "real_of_nat_mul", "real_sub_lt",
    ),
    "sums": (
        "nsum_Suc_natseg_lt", "nsum_less_0", "sum_Suc_natseg_lt", "sum_less_0",
    ),
}


@register_macro("compute")
class ComputeMacro(Macro):
    """``compute goal``: prove a closed goal by evaluating it in the kernel."""

    basis = COMPUTE_BASIS

    @staticmethod
    def in_basis(name: str) -> bool:
        """Whether ``name`` is an equation or a constructor fact of the current theory."""
        return name.endswith(("_neq", "_inject")) or any(
            row.name == name for rows in rows_for_theory().values() for row in rows)

    def __init__(self) -> None:
        self.level = 1
        self.sig = Term
        self.limit = None

    def eval(self, goal: Term, prevs) -> Thm:
        assert not prevs, "compute: takes no facts"
        return _check(goal)

    def get_proof_term(self, goal: Term, pts) -> ProofTerm:
        assert not pts, "compute: takes no facts"
        return prove(goal)
