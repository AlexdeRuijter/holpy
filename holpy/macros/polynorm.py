"""Normal forms of real polynomials with short proofs, and refutation of a sum of facts.

:class:`PolyNorm` proves ``t = nf``. A normal form is ``0`` or a right-nested sum ``m1 + (m2 +
...)`` of monomials with strictly increasing keys; the constant comes first. A monomial is an
integer numeral, a product of atoms ``x * (y * z)``, or ``c * p`` with an integer numeral ``c``
other than 0 and 1 and a product ``p``. Atoms are ordered by first appearance, so terms are
comparable only within one :class:`PolyNorm`, and equal sums usually need no reordering.

Sums are merged like sorted lists: the number of steps grows with the length of the sums, not
with its square. Every step instantiates a named theorem of ``real`` directly, without
matching. All of it builds proof terms that the kernel checks.

:func:`refute` derives ``false`` from facts ``a ≤ b`` / ``a < b`` and multipliers whose sum is
contradictory: it adds the left and the right sides, brings both sums to normal form, where
they differ by the constant only, and compares the constants.
"""

from __future__ import annotations

from math import gcd, lcm

from holpy.kernel import term
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Binary, Inst, Real, Term
from holpy.kernel.type import RealType
from holpy.logic.logic import apply_theorem
from holpy.macros.linarith import (LinarithException, _neg_pos, denom, dest_num, num_add, num_mul,
                                   num_nonzero, num_pos, push_denom)
from holpy.macros.semiring import RING_MAX_POWER, expand_powers

__all__ = ["PolyNorm", "add_facts", "instance", "num_less", "refute", "ring_denom",
           "ring_equation", "scale_fact"]

#: A monomial: its coefficient and the indices of its atoms, sorted (none for a constant).
Mono = tuple[int, tuple[int, ...]]
#: Proof of an equation, or None for ``t = t``.
Eq = "ProofTerm | None"
#: A normal form with the proof that a given term equals it.
Normal = tuple[Eq, list[Mono]]


def instance(name: str, **inst: Term) -> ProofTerm:
    """An instance of a library theorem."""
    return ProofTerm.theorem(name).substitution(Inst(**inst))


def _chain(*eqs: Eq) -> Eq:
    """Transitivity, where None stands for reflexivity."""
    res = None
    for eq in eqs:
        if eq is not None:
            res = eq if res is None else ProofTerm("transitive", None, [res, eq])
    return res


def _congr(op: Term, a: Term | None, eq_a: Eq, b: Term | None, eq_b: Eq) -> Eq:
    """``op a b = op a' b'``. A side with an equation need not be given."""
    if eq_a is None and eq_b is None:
        return None
    if eq_a is None:
        fun = ProofTerm.reflexive(op(a))
    else:
        fun = ProofTerm("combination", None, [ProofTerm.reflexive(op), eq_a])
    return ProofTerm("combination", None, [fun, eq_b or ProofTerm.reflexive(b)])


def ring_denom(t: Term) -> int:
    """A numeral that clears the divisions by positive numerals in ``t`` multiplied out."""
    if dest_num(t) is not None:
        return 1
    if t.is_plus() or t.is_minus():
        return lcm(ring_denom(t.arg1), ring_denom(t.arg))
    if t.is_uminus():
        return ring_denom(t.arg)
    if t.is_times():
        return ring_denom(t.arg1) * ring_denom(t.arg)
    if t.is_divides() and (dest_num(t.arg) or 0) > 0:
        return dest_num(t.arg) * ring_denom(t.arg1)
    if _expandable(t):
        return ring_denom(t.arg1) ** t.arg.dest_number()
    return 1


def _expandable(t: Term) -> bool:
    return t.is_nat_power() and t.arg.is_number() and t.arg.dest_number() <= RING_MAX_POWER


class PolyNorm:
    """Normal forms over one numbering of atoms. With ``ring``, products are multiplied out;
    without, a product of two non-numerals is an atom (its factors in normal form)."""

    def __init__(self, ring: bool = False) -> None:
        self.ring = ring
        self.index: dict[Term, int] = {}
        self.atoms: list[Term] = []
        self.plus, self.times = term.plus(RealType), term.times(RealType)
        self.zero, self.one = Real(0), Real(1)

    # ---- terms

    def _prod(self, key: tuple[int, ...]) -> Term:
        t = self.atoms[key[-1]]
        for i in reversed(key[:-1]):
            t = self.times(self.atoms[i], t)
        return t

    def _mono(self, m: Mono) -> Term:
        c, key = m
        if not key:
            return Real(c)
        return self._prod(key) if c == 1 else self.times(Real(c), self._prod(key))

    def _sum(self, ms: list[Mono]) -> Term:
        if not ms:
            return self.zero
        t = self._mono(ms[-1])
        for m in reversed(ms[:-1]):
            t = self.plus(self._mono(m), t)
        return t

    # ---- sums

    def _add_mono(self, m1: Mono, m2: Mono) -> tuple[Eq, Mono]:
        """``m1 + m2`` for monomials with the same key; the coefficient may become 0."""
        (a, key), (b, _) = m1, m2
        if not key:
            return num_add(self.plus(Real(a), Real(b))), (a + b, key)
        p = self._prod(key)
        ones = [instance("real_mul_lid", x=p).symmetric() if c == 1 else None for c in (a, b)]
        eq = _chain(_congr(self.plus, self._mono(m1), ones[0], self._mono(m2), ones[1]),
                    instance("real_add_rdistrib", x=Real(a), y=Real(b), z=p).symmetric(),
                    _congr(self.times, None, num_add(self.plus(Real(a), Real(b))), p, None))
        if a + b == 0:
            eq = _chain(eq, instance("real_mul_lzero", x=p))
        elif a + b == 1:
            eq = _chain(eq, instance("real_mul_lid", x=p))
        return eq, (a + b, key)

    def _cons(self, m: Mono, rest: list[Mono]) -> tuple[Eq, list[Mono]]:
        """``m + rest`` where the coefficient of ``m`` or ``rest`` may be 0."""
        if m[0] == 0:
            return instance("real_add_lid", x=self._sum(rest)), rest
        if not rest:
            return instance("real_add_rid", x=self._mono(m)), [m]
        return None, [m] + rest

    def add(self, p: list[Mono], q: list[Mono]) -> tuple[Eq, list[Mono]]:
        """``p + q = r``."""
        if not p:
            return instance("real_add_lid", x=self._sum(q)), q
        if not q:
            return instance("real_add_rid", x=self._sum(p)), p
        (m, *r), (n, *s) = p, q
        if m[1] < n[1]:
            if not r:
                return None, p + q
            eq, rest = self.add(r, q)
            tr, tq = self._sum(r), self._sum(q)
            eq0 = instance("real_add_assoc", x=self._mono(m), y=tr, z=tq).symmetric()
            eq1 = _congr(self.plus, self._mono(m), None, self.plus(tr, tq), eq)
            eq2, res = self._cons(m, rest)
            return _chain(eq0, eq1, eq2), res
        if m[1] > n[1]:
            if not s:
                return instance("real_add_comm", x=self._sum(p), y=self._mono(n)), [n] + p
            eq, rest = self.add(p, s)
            tail = self.plus(self._sum(p), self._sum(s))
            eq0 = instance("real_add_ac3", x=self._sum(p), y=self._mono(n), z=self._sum(s))
            eq1 = _congr(self.plus, self._mono(n), None, tail, eq)
            eq2, res = self._cons(n, rest)
            return _chain(eq0, eq1, eq2), res
        if not r and not s:
            eq, k = self._add_mono(m, n)
            return eq, [k] if k[0] else []
        tm, tn = self._mono(m), self._mono(n)
        if not r:
            eq0, rest, first = None, s, (m, n)
            assoc = instance("real_add_assoc", x=tm, y=tn, z=self._sum(s))
        elif not s:
            eq0, rest, first = instance("real_add_comm", x=self._sum(p), y=tn), r, (n, m)
            assoc = instance("real_add_assoc", x=tn, y=tm, z=self._sum(r))
        else:
            tr, ts = self._sum(r), self._sum(s)
            eq, rest = self.add(r, s)
            inner = _chain(instance("real_add_assoc", x=tm, y=tr, z=ts).symmetric(),
                           _congr(self.plus, tm, None, self.plus(tr, ts), eq))
            eq0 = _chain(instance("real_add_ac3", x=self._sum(p), y=tn, z=ts),
                         _congr(self.plus, tn, None, None, inner))
            first = (n, m)
            assoc = instance("real_add_assoc", x=tn, y=tm, z=self._sum(rest))
        eqm, k = self._add_mono(*first)
        eq1 = _congr(self.plus, None, eqm, self._sum(rest), None)
        eq2, res = self._cons(k, rest)
        return _chain(eq0, assoc, eq1, eq2), res

    # ---- products

    def scale(self, c: int, p: list[Mono]) -> tuple[Eq, list[Mono]]:
        """``c * p = r`` for a numeral ``c``."""
        ct = Real(c)
        if c == 0:
            return instance("real_mul_lzero", x=self._sum(p)), []
        if not p:
            return instance("real_mul_rzero", x=ct), []
        if c == 1:
            return instance("real_mul_lid", x=self._sum(p)), p
        if len(p) > 1:
            head, rest = [p[0]], p[1:]
            th, tr = self._sum(head), self._sum(rest)
            eq1, a = self.scale(c, head)
            eq2, b = self.scale(c, rest)
            return _chain(instance("real_add_ldistrib", x=ct, y=th, z=tr),
                          _congr(self.plus, self.times(ct, th), eq1,
                                 self.times(ct, tr), eq2)), a + b
        (d, key), = p
        if not key:
            return (instance("real_mul_rid", x=ct) if d == 1
                    else num_mul(self.times(ct, Real(d)))), [(c * d, key)]
        if d == 1:
            return None, [(c, key)]
        prod = self._prod(key)
        eq = _chain(instance("real_mult_assoc", x=ct, y=Real(d), z=prod),
                    _congr(self.times, None, num_mul(self.times(ct, Real(d))), prod, None))
        if c * d == 1:
            eq = _chain(eq, instance("real_mul_lid", x=prod))
        return eq, [(c * d, key)]

    def _mul_keys(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[Eq, tuple[int, ...]]:
        """The product of two products of atoms, sorted."""
        ta, tb = self._prod(a), self._prod(b)
        if a[0] > b[0]:
            eq, key = self._mul_keys(b, a)
            return _chain(instance("real_mult_comm", x=ta, y=tb), eq), key
        if len(a) == 1:
            return None, a + b
        tr = self._prod(a[1:])
        eq, key = self._mul_keys(a[1:], b)
        head = self.atoms[a[0]]
        return _chain(instance("real_mult_assoc", x=head, y=tr, z=tb).symmetric(),
                      _congr(self.times, head, None, self.times(tr, tb), eq)), a[:1] + key

    def _mul_mono(self, m: Mono, n: Mono) -> tuple[Eq, list[Mono]]:
        """``m * n`` for monomials."""
        (c, a), (d, b) = m, n
        tm, tn = self._mono(m), self._mono(n)
        if not a:
            return self.scale(c, [n])
        if not b:
            eq, res = self.scale(d, [m])
            return _chain(instance("real_mult_comm", x=tm, y=tn), eq), res
        if c != 1:  # (c * a) * n = c * (a * n)
            pa = self._prod(a)
            eq, res = self._mul_mono((1, a), n)
            eq2, res2 = self.scale(c, res)
            return _chain(instance("real_mult_assoc", x=Real(c), y=pa, z=tn).symmetric(),
                          _congr(self.times, Real(c), None, self.times(pa, tn), eq), eq2), res2
        if d != 1:  # a * (d * b) = d * (b * a)
            pb = self._prod(b)
            eq, key = self._mul_keys(b, a)
            return _chain(instance("real_mult_comm", x=tm, y=tn),
                          instance("real_mult_assoc", x=Real(d), y=pb, z=tm).symmetric(),
                          _congr(self.times, Real(d), None, self.times(pb, tm), eq)), [(d, key)]
        eq, key = self._mul_keys(a, b)
        return eq, [(1, key)]

    def mul(self, p: list[Mono], q: list[Mono]) -> tuple[Eq, list[Mono]]:
        """``p * q = r``, multiplied out."""
        tp, tq = self._sum(p), self._sum(q)
        if not p:
            return instance("real_mul_lzero", x=tq), []
        if not q:
            return instance("real_mul_rzero", x=tp), []
        if len(p) == 1 and len(q) == 1:
            return self._mul_mono(p[0], q[0])
        if len(p) > 1:
            th, tr = self._mono(p[0]), self._sum(p[1:])
            eq0 = instance("real_add_rdistrib", x=th, y=tr, z=tq)
            t1, (eq1, a) = self.times(th, tq), self.mul(p[:1], q)
            t2, (eq2, b) = self.times(tr, tq), self.mul(p[1:], q)
        else:
            th, tr = self._mono(q[0]), self._sum(q[1:])
            eq0 = instance("real_add_ldistrib", x=tp, y=th, z=tr)
            t1, (eq1, a) = self.times(tp, th), self.mul(p, q[:1])
            t2, (eq2, b) = self.times(tp, tr), self.mul(p, q[1:])
        eq3, res = self.add(a, b)
        return _chain(eq0, _congr(self.plus, t1, eq1, t2, eq2), eq3), res

    # ---- terms

    def _atom(self, t: Term) -> list[Mono]:
        if t not in self.index:
            self.index[t] = len(self.atoms)
            self.atoms.append(t)
        return [(1, (self.index[t],))]

    def denom(self, t: Term) -> int:
        """A numeral ``d`` such that ``d * t`` has integer coefficients."""
        return ring_denom(t) if self.ring else denom(t)

    def _via(self, eq: ProofTerm) -> Normal:
        """The normal form of the left side of ``eq`` through its right side."""
        eq1, r = self.norm(eq.rhs)
        return _chain(eq, eq1), r

    def _cleared(self, c: int, t: Term) -> Normal:
        """``c * t = nf`` where ``ring_denom(t) > 1`` divides ``c``."""
        ct = Real(c)
        if t.is_plus():
            return self._via(instance("real_add_ldistrib", x=ct, y=t.arg1, z=t.arg))
        if t.is_times():  # (e * d) * (a * b) = (e * a) * (d * b)
            a, b = t.args
            d = ring_denom(b)
            e, dt = Real(c // d), Real(d)
            ea, tail = self.times(e, a), self.times(dt, b)
            if d == 1:
                return self._via(instance("real_mult_assoc", x=ct, y=a, z=b))
            split = _congr(self.times, None, _chain(
                num_mul(self.times(e, dt)).symmetric(),
                instance("real_mult_comm", x=e, y=dt)), t, None)
            eq = _chain(split, instance("real_mult_assoc", x=dt, y=e, z=t).symmetric(),
                        _congr(self.times, dt, None, None,
                               instance("real_mult_assoc", x=e, y=a, z=b)),
                        instance("real_mult_assoc", x=dt, y=ea, z=b),
                        _congr(self.times, None, instance("real_mult_comm", x=dt, y=ea), b, None),
                        instance("real_mult_assoc", x=ea, y=dt, z=b).symmetric())
            assert eq.rhs == self.times(ea, tail)
            return self._via(eq)
        if t.is_divides():  # (k * q) * (u / q) = k * u
            u, q = t.arg1, dest_num(t.arg)
            k = c // q
            cancel = instance("real_div_lmul", x=u, y=t.arg).implies_elim(num_nonzero(q))
            if k == 1:
                return self._via(cancel)
            kt = Real(k)
            return self._via(_chain(
                _congr(self.times, None, num_mul(self.times(kt, t.arg)).symmetric(), t, None),
                instance("real_mult_assoc", x=kt, y=t.arg, z=t).symmetric(),
                _congr(self.times, kt, None, None, cancel)))
        if t.is_minus():
            eq = instance("real_poly_neg2", x=t.arg1, y=t.arg)
        elif t.is_uminus():
            eq = instance("real_poly_neg1", x=t.arg)
        else:
            eq = expand_powers(t)
        return self._via(_congr(self.times, ct, None, None, eq))

    def norm(self, t: Term) -> Normal:
        """``t = nf``."""
        n = dest_num(t)
        if n is not None:
            return None, [(n, ())] if n else []
        if t.is_plus():
            a, b = t.args
            (eq1, p), (eq2, q) = self.norm(a), self.norm(b)
            eq3, r = self.add(p, q)
            return _chain(_congr(self.plus, a, eq1, b, eq2), eq3), r
        if t.is_minus():
            a, b = t.args
            eq0 = instance("real_poly_neg2", x=a, y=b)
            eq, r = self.norm(self.plus(a, self.times(Real(-1), b)))
            return _chain(eq0, eq), r
        if t.is_uminus():
            if dest_num(t.arg) is not None:  # -0 and -(-n)
                eq = _neg_pos(t)
                c = dest_num(eq.rhs)
                return eq, [(c, ())] if c else []
            eq, r = self.norm(self.times(Real(-1), t.arg))
            return _chain(instance("real_poly_neg1", x=t.arg), eq), r
        if t.is_times():
            a, b = t.args
            c = dest_num(a)
            if c:
                d = self.denom(b)
                if d > 1 and c % d == 0:
                    if self.ring:
                        return self._cleared(c, b)
                    eq0 = push_denom(t)
                    eq, r = self.norm(eq0.rhs)
                    return _chain(eq0, eq), r
            (eq1, p), (eq2, q) = self.norm(a), self.norm(b)
            eq = _congr(self.times, a, eq1, b, eq2)
            if all(not key for _, key in p):
                eq3, r = self.scale(p[0][0] if p else 0, q)
            elif all(not key for _, key in q):
                eq3, r = self.scale(q[0][0] if q else 0, p)
                eq3 = _chain(instance("real_mult_comm", x=self._sum(p), y=self._sum(q)), eq3)
            elif self.ring:
                eq3, r = self.mul(p, q)
            else:
                eq3, r = None, self._atom(self.times(self._sum(p), self._sum(q)))
            return _chain(eq, eq3), r
        if self.ring and _expandable(t):
            eq = expand_powers(t)
            if not eq.is_reflexive():
                return self._via(eq)
        return None, self._atom(t)


# --------------------------------------------------------------------------- refutation

def scale_fact(k: int, pt: ProofTerm) -> ProofTerm:
    """``k * a ≤ k * b`` from ``a ≤ b``, and ``0 < k * (b - a)`` from ``a < b`` (the library
    proves strict monotonicity by z3 only); k a positive integer."""
    if k == 1:
        return pt
    a, b = pt.prop.args
    if pt.prop.is_less_eq():
        pos = instance("real_pos", n=Binary(k))
        return instance("real_le_lmul", x=Real(k), y=a, z=b).implies_elim(pos, pt)
    diff = b
    if a != Real(0):
        diff = b - a
        pt = instance("real_sub_lt", x=b, y=a).symmetric().equal_elim(pt)
    return instance("real_lt_mul", x=Real(k), y=diff).implies_elim(num_pos(k), pt)


_ADD = {(False, False): "real_le_add2", (True, True): "real_lt_add2",
        (False, True): "real_let_add2", (True, False): "real_lte_add2"}


def add_facts(pt1: ProofTerm, pt2: ProofTerm) -> ProofTerm:
    """``a + c ≤ b + d`` from ``a ≤ b`` and ``c ≤ d``; strict if one of them is."""
    (w, x), (y, z) = pt1.prop.args, pt2.prop.args
    name = _ADD[pt1.prop.is_less(), pt2.prop.is_less()]
    return instance(name, w=w, x=x, y=y, z=z).implies_elim(pt1, pt2)


def num_less(a: int, b: int) -> ProofTerm:
    """``a < b`` for integers, on real numerals."""
    pt = num_pos(b - a)
    if a == 0:
        return pt
    pt = add_facts(pt, instance("real_le_refl", x=Real(a)))  # 0 + a < (b - a) + a
    lt, (lo, hi) = pt.prop.head, pt.prop.args
    return _congr(lt, lo, instance("real_add_lid", x=Real(a)), hi, num_add(hi)).equal_elim(pt)


def refute(facts: list[ProofTerm], ks: list[int], ring: bool = False) -> ProofTerm:
    """``false`` from facts ``a ≤ b`` / ``a < b`` on the reals and positive multipliers with
    which they add up to a contradiction. Numeral divisions in the linear part of the facts
    are cleared first; ``ring`` as in :class:`PolyNorm`. Nothing here trusts ``ks``: wrong
    multipliers raise."""
    if not facts or len(facts) != len(ks) or any(k <= 0 for k in ks):
        raise LinarithException("real_linarith: bad multipliers %s for %d facts" % (ks, len(facts)))
    ks = [k // gcd(*ks) for k in ks]
    norm = PolyNorm(ring)
    dens = [lcm(norm.denom(f.prop.arg1), norm.denom(f.prop.arg)) for f in facts]
    more = lcm(*(d // gcd(k, d) for k, d in zip(ks, dens)))
    acc = None
    for k, f in reversed(list(zip(ks, facts))):
        f = scale_fact(k * more, f)
        acc = f if acc is None else add_facts(f, acc)
    lo, hi = acc.prop.args
    (eq1, p), (eq2, q) = norm.norm(lo), norm.norm(hi)
    eq = _congr(acc.prop.head, lo, eq1, hi, eq2)
    if eq is not None:
        acc = eq.equal_elim(acc)
    a, rest_a = (p[0][0], p[1:]) if p and not p[0][1] else (0, p)
    b, rest_b = (q[0][0], q[1:]) if q and not q[0][1] else (0, q)
    if rest_a != rest_b:
        raise LinarithException("real_linarith: certificate did not cancel: %s" % acc.prop)
    lo, hi = acc.prop.args
    if a < b or (a == b and not acc.prop.is_less()):
        raise LinarithException("real_linarith: certificate is not a contradiction: %s" % acc.prop)
    if a == b:  # t < t
        return apply_theorem("negE", instance("real_lt_neq", x=lo, y=hi).implies_elim(acc),
                             ProofTerm.reflexive(lo))
    less = num_less(b, a)
    if rest_a:  # b + r < a + r
        rest = norm._sum(rest_a)
        less = add_facts(less, instance("real_le_refl", x=rest))
        ends = [instance("real_add_lid", x=rest) if c == 0 else None for c in (b, a)]
        eq = _congr(less.prop.head, less.prop.arg1, ends[0], less.prop.arg, ends[1])
        if eq is not None:
            less = eq.equal_elim(less)
    if acc.prop.is_less():
        acc = instance("real_lt_imp_le", x=lo, y=hi).implies_elim(acc)
    return apply_theorem("negE", instance("real_lte_antisym", x=hi, y=lo),
                         apply_theorem("conjI", less, acc))


def ring_equation(a: Term, b: Term) -> ProofTerm | None:
    """``a = b`` for two real terms that are equal as polynomials with rational
    coefficients, or None if their normal forms differ."""
    norm = PolyNorm(ring=True)
    d = lcm(ring_denom(a), ring_denom(b))
    if d == 1:
        (eq1, p), (eq2, q) = norm.norm(a), norm.norm(b)
    else:
        dt = Real(d)
        (eq1, p), (eq2, q) = norm.norm(norm.times(dt, a)), norm.norm(norm.times(dt, b))
    if p != q:
        return None
    eq = _chain(eq1, None if eq2 is None else eq2.symmetric())
    if d == 1:
        return ProofTerm.reflexive(a) if eq is None else eq
    if eq is None:
        eq = ProofTerm.reflexive(norm.times(dt, a))
    # t = 1 * t = (1/d * d) * t = 1/d * (d * t); real_eq_lcancel itself is proved by z3
    unit = instance("real_mul_linv", x=dt).implies_elim(num_nonzero(d))
    inv = unit.lhs.arg1

    def scaled(t: Term) -> ProofTerm:
        return _chain(instance("real_mul_lid", x=t).symmetric(),
                      _congr(norm.times, None, unit.symmetric(), t, None),
                      instance("real_mult_assoc", x=inv, y=dt, z=t).symmetric())

    return _chain(scaled(a), _congr(norm.times, inv, None, None, eq), scaled(b).symmetric())
