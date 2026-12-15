"""Kernel half of ``mp_arith``: build a proof term for a scalar max-plus goal.

The engine refutes a list of facts (proof terms).  A goal ``G`` is proved by
assuming ``¬G`` and refuting.  Every step is a primitive rule, a cited
theorem or the level 1 linear-arithmetic replay of
:mod:`holpy.macros.linarith`; nothing is evaluated outside the kernel.

One round of :meth:`Engine.refute`:

1. **Normalise** each fact with the table rows (the stored ``_def``
   equations), constructor injectivity and distinctness, and the Boolean
   laws, into negation normal form; ``⟶`` and ``⟷`` are eliminated.
2. **Close** when a fact is ``false`` or two facts are ``p`` and ``¬p``
   (token ``X``).
3. **Split an IF** on its condition (token ``I``).
4. **Split an atom** of a table datatype on its constructors, through the
   datatype's stored induction theorem (token ``S``).  A fact ``x ≠ C``
   closes the ``C`` branch at once, which is the pruning of the design.
5. **Split a disjunction** (token ``D``).
6. **Arithmetic leaf.**  The real literals, with each ``max``/``min`` term
   bounded by its arguments, go to Farkas replay (token ``F`` with the
   multipliers).  When that does not close the leaf, one ``max``/``min``
   term is split on the order of its arguments (token ``M``), or else one
   disequality into ``<`` or ``>`` (token ``N``).  Nat comparisons among
   the facts are moved to ``real`` through ``of_nat`` and join the real
   literals.  A leaf with no ``max``/``min`` term and no disequality left
   whose literals divide by a term that is not a numeral is closed by
   clearing the denominators (token ``Q``, see :mod:`.field`).  Such a leaf
   with a product of two terms that are not numerals is closed by multiplying
   the literals by the factors that are nonnegative (token ``P``).

The table rows are the defining equations and, after them, the proved
equations a theory marks with the attribute ``mp_arith_row`` (a closed form
of a recursive definition, for instance).

The tokens, in the order the steps happen, are the *plan*.  ``S``, ``D``,
``I`` and ``X`` are forced by the facts and are recorded for validation;
``F``, ``M`` and ``N`` are the choices the search made.  Replaying a plan
does no search: no trial refutation and no Fourier-Motzkin elimination.
The exceptions are ``Q`` and ``P``, which record only that the step was
taken: their linear refutation is found again on replay.
A plan that does not fit raises :class:`PlanMismatch`; wrong multipliers
raise ``LinarithException``.  Neither can produce a theorem.
"""

from __future__ import annotations

from typing import Dict, List, Optional

from holpy.kernel.proofterm import ProofTerm, refl
from holpy.kernel.term import Eq, Implies, Lambda, Not, Or, Term, Var, false, true
from holpy.kernel.type import BoolType, NatType, RealType
from holpy.data import nat
from holpy.kernel.term import Binary
from holpy.logic import matcher
from holpy.logic.conv import ConvException, arg_conv, beta_norm_conv, rewr_conv
from holpy.logic.logic import apply_theorem
from holpy.macros import linarith as L
from holpy.macros.mp_arith import field
from holpy.macros.mp_arith.shadow import Table

PLAN_VERSION = "mp1"


class EngineError(Exception):
    """Base class of the engine's failures."""


class NoProof(EngineError):
    """A leaf is consistent: nothing closes it and nothing is left to split."""

    def __init__(self, literals):
        super().__init__("mp_arith: open leaf: " + ", ".join(str(p) for p in literals))
        self.literals = literals


class BudgetExceeded(EngineError):
    """More leaves (closed branches of every kind) than the budget allows."""


class PlanMismatch(EngineError):
    """The saved plan does not fit the goal (edited statement or other engine version)."""


# ---------------------------------------------------------------------------
# Small proof helpers
# ---------------------------------------------------------------------------


def _is_real_cmp(t: Term) -> bool:
    return (t.is_less_eq() or t.is_less() or t.is_greater_eq() or t.is_greater()) \
        and t.arg.get_type() == RealType


def _is_real_eq(t: Term) -> bool:
    return t.is_equals() and t.arg.get_type() == RealType


def _is_maxmin(t: Term) -> bool:
    return (t.is_comb("max", 2) or t.is_comb("min", 2)) and t.get_type() == RealType


def _subterms(t: Term):
    """Subterms outside abstractions, children before parents."""
    if t.is_comb():
        yield from _subterms(t.fun)
        yield from _subterms(t.arg)
    yield t


def _is_if(t: Term) -> bool:
    return t.is_comb("IF", 3)


def replace_pt(t: Term, f) -> ProofTerm:
    """``t = t'`` where ``f(s)`` gives an equation for each subterm to replace.

    ``f`` returns a proof of ``s = s'`` or None.  Abstractions are not
    entered.
    """
    pt = f(t)
    if pt is not None:
        return pt
    if t.is_comb():
        pf, pa = replace_pt(t.fun, f), replace_pt(t.arg, f)
        if pf.rhs == t.fun and pa.rhs == t.arg:
            return refl(t)
        return pf.combination(pa)
    return refl(t)


def rewrite_fact(pt: ProofTerm, f) -> ProofTerm:
    eq = replace_pt(pt.prop, f)
    if eq.rhs == pt.prop:
        return pt
    return eq.equal_elim(pt)


# ---------------------------------------------------------------------------
# The engine
# ---------------------------------------------------------------------------


class Engine:
    """Refutation engine over proof terms.

    Parameters
    ----------
    table : Table
        Datatypes and rows derived from the theory.
    plan : list of str, optional
        Tokens of a saved plan.  When given, the engine replays it.
    budget : int, optional
        Most arithmetic leaves the search may close.
    """

    def __init__(self, table: Table, plan: Optional[List[str]] = None, budget: Optional[int] = None):
        self.table = table
        self.rows_by_head: Dict[str, List[str]] = {}
        for (name, _), rows in table.rows.items():
            self.rows_by_head.setdefault(name, []).extend(r.thm for r in rows)
        self.constrs: Dict[str, List[str]] = {T: [c[0] for c in cs] for T, cs in table.datatypes.items()}
        self.replay = list(plan) if plan is not None else None
        self.pos = 0
        self.log: List[str] = []
        self.budget = budget
        self.leaves = 0
        self.memo: Dict[Term, ProofTerm] = {}
        self.sign_cache: Dict[int, tuple] = {}
        self.bound_cache: Dict[Term, List[ProofTerm]] = {}
        self.counts = {"S": 0, "D": 0, "I": 0, "X": 0, "F": 0, "M": 0, "N": 0, "Q": 0, "P": 0}
        self.notes: List[str] = []  # why a division or product step did not close a leaf

    # -- plan tokens ----------------------------------------------------------
    def _forced(self, tok: str) -> None:
        self.counts[tok] += 1
        if self.replay is None:
            self.log.append(tok)
            return
        got = self._next()
        if got != tok:
            raise PlanMismatch("mp_arith: plan has %r where the goal needs %r (step %d)" % (got, tok, self.pos))

    def _next(self) -> str:
        if self.pos >= len(self.replay):
            raise PlanMismatch("mp_arith: plan ends early (step %d)" % self.pos)
        tok = self.replay[self.pos]
        self.pos += 1
        return tok

    def finish(self) -> None:
        if self.replay is not None and self.pos != len(self.replay):
            raise PlanMismatch("mp_arith: plan has %d unused steps" % (len(self.replay) - self.pos))

    # -- datatype helpers -----------------------------------------------------
    def _dt(self, t: Term) -> Optional[str]:
        T = t.get_type()
        if T.is_tconst() and not T.args and T.name in self.constrs:
            return T.name
        return None

    def _is_constr_app(self, t: Term) -> bool:
        T = self._dt(t)
        if T is None:
            return False
        return t.head.is_const() and t.head.name in self.constrs[T]

    # -- step 1: normalisation --------------------------------------------------
    def _count_leaf(self) -> None:
        """Count one closed branch, of any kind, against the budget."""
        self.leaves += 1
        if self.budget is not None and self.leaves > self.budget:
            raise BudgetExceeded("mp_arith: more than %d leaves" % self.budget)

    def norm(self, t: Term) -> ProofTerm:
        """Proof of ``t = nf``."""
        pt = self.memo.get(t)
        if pt is None:
            pt = self._norm(t)
            self.memo[t] = pt
        return pt

    def _norm(self, t: Term) -> ProofTerm:
        if t.is_comb():
            f, args = t.strip_comb()
            pt = refl(f)
            for a in args:
                pt = pt.combination(refl(a) if a.is_abs() else self.norm(a))
        else:
            pt = refl(t)
        step = self._root(pt.rhs)
        if step is None:
            return pt
        pt = pt.transitive(step) if not pt.is_reflexive() else step
        return pt.transitive(self.norm(pt.rhs))

    def _rw(self, t: Term, name: str, conds=None, sym: bool = False) -> Optional[ProofTerm]:
        try:
            return rewr_conv(name, conds=conds, sym=sym).get_proof_term(t)
        except (ConvException, matcher.MatchException, AssertionError):
            return None

    def _root(self, t: Term) -> Optional[ProofTerm]:
        """One rewrite at the root of ``t`` (children already normal), or None."""
        head = t.head
        if head.is_const():
            for name in self.rows_by_head.get(head.name, ()):
                pt = self._rw(t, name)
                if pt is not None and pt.rhs != t:
                    return pt
            if head.name in self.rows_by_head:
                pt = self._numeral_as_suc(t)
                if pt is not None:
                    return pt
        pt = self._nat_literals(t)
        if pt is not None:
            return pt
        if t.is_not():
            a = t.arg
            if a == true:
                return self._rw(t, "not_true")
            if a == false:
                return self._rw(t, "not_false")
            if a.is_not():
                return self._rw(t, "double_neg")
            if a.is_conj():
                return self._rw(t, "de_morgan_thm1")
            if a.is_disj():
                return self._rw(t, "de_morgan_thm2")
            return None
        if t.is_conj():
            a, b = t.arg1, t.arg
            if a == false:
                return self._rw(t, "conj_false_right")
            if b == false:
                return self._rw(t, "conj_false_left")
            if a == true:
                return self._rw(t, "conj_true_left")
            if b == true:
                return self._rw(t, "conj_true_right")
            return None
        if t.is_disj():
            a, b = t.arg1, t.arg
            if a == true:
                return self._rw(t, "disj_true_left")
            if b == true:
                return self._rw(t, "disj_true_right")
            if a == false:
                return self._rw(t, "disj_false_left")
            if b == false:
                return self._rw(t, "disj_false_right")
            return None
        if t.is_implies():
            return self._rw(t, "imp_disj_eq")
        if _is_if(t):
            c = t.args[0]
            if c == true:
                return self._rw(t, "if_P", [ProofTerm.theorem("trueI")])
            if c == false:
                return self._rw(t, "if_not_P", [ProofTerm.theorem("not_false_res")])
            return None
        if t.is_equals():
            return self._root_eq(t)
        return None

    def _numeral_as_suc(self, t: Term) -> Optional[ProofTerm]:
        """Write a nat numeral argument ``n ≥ 1`` as ``Suc (n - 1)`` when a row then applies.

        The rows of a function defined by recursion on ``nat`` match ``0`` and ``Suc k``;
        a numeral such as ``2`` matches neither until it is written ``Suc 1``.
        """
        f, args = t.strip_comb()
        for i, a in enumerate(args):
            if not (a.get_type() == NatType and a.is_number() and a.dest_number() >= 1):
                continue
            # Suc (n - 1) = n, both sides as numerals (the conversion works on bit strings)
            eq = nat.Suc_conv().get_proof_term(nat.Suc(Binary(a.dest_number() - 1)))
            eq = eq.on_rhs(nat.rewr_of_nat_conv(sym=True)).on_lhs(arg_conv(nat.rewr_of_nat_conv(sym=True)))
            if eq.rhs != a:
                continue
            pt = refl(f)
            for j, b in enumerate(args):
                pt = pt.combination(eq.symmetric() if j == i else refl(b))
            if any(self._rw(pt.rhs, name) is not None for name in self.rows_by_head[f.name]):
                return pt
        return None

    def _nat_literals(self, t: Term) -> Optional[ProofTerm]:
        """Decide a comparison of two nat numerals; move ``of_nat`` of a numeral to ``real``."""
        if t.is_comb("of_nat", 1) and t.arg.get_type() == NatType and t.arg.is_number() \
                and t.get_type() == RealType:
            if t.arg.is_zero():
                return self._rw(t, "real_zero_def", sym=True)
            if t.arg.is_one():
                return self._rw(t, "real_one_def", sym=True)
            return self._rw(t, "real_of_nat_id")
        if t.is_comb("real_divide", 2) and t.arg.is_one():
            return self._rw(t, "real_div_1")  # linarith does not divide by the constant one
        if not (t.is_equals() or t.is_less_eq() or t.is_less()):
            return None
        a, b = t.args
        if not (a.get_type() == NatType and a.is_number() and b.is_number()):
            return None
        m, n = a.dest_number(), b.dest_number()
        if t.is_equals():
            if m == n:
                return None  # reflexive: handled with the other equalities
            return nat.nat_const_ineq(a, b).on_prop(rewr_conv("eq_false"))
        if t.is_less_eq():
            if m <= n:
                return nat.nat_less_eq(a, b).on_prop(rewr_conv("eq_true"))
            return nat.nat_less(b, a).on_prop(rewr_conv("not_le", sym=True), rewr_conv("eq_false"))
        if m < n:
            return nat.nat_less(a, b).on_prop(rewr_conv("eq_true"))
        return nat.nat_less_eq(b, a).on_prop(rewr_conv("not_lt", sym=True), rewr_conv("eq_false"))

    def _root_eq(self, t: Term) -> Optional[ProofTerm]:
        a, b = t.lhs, t.rhs
        if a == b:
            return refl(a).on_prop(rewr_conv("eq_true"))
        if a.get_type() == BoolType:
            if b == true:
                return ProofTerm.theorem("eq_true").substitution(A=a).symmetric()
            if b == false:
                return ProofTerm.theorem("eq_false").substitution(A=a).symmetric()
            if a == true or a == false:
                # (c ⟷ B) to (B ⟷ c)
                fwd = ProofTerm.assume(t).symmetric().implies_intr(t)
                back = ProofTerm.assume(Eq(b, a)).symmetric().implies_intr(Eq(b, a))
                return fwd.equal_intr(back)
            return self._rw(t, "iff_conv_conj_disj")
        T = self._dt(a)
        if T is not None and self._is_constr_app(a) and self._is_constr_app(b):
            ca, cb = a.head.name, b.head.name
            if ca != cb:
                names = self.constrs[T]
                i, j = names.index(ca), names.index(cb)
                if i < j:
                    neq = self._rw_thm("%s_%s_%s_neq" % (T, ca, cb), Not(t))
                else:
                    neq = self._rw_thm("%s_%s_%s_neq" % (T, cb, ca), Not(Eq(b, a)))
                    neq = apply_theorem("ineq_sym", neq)
                return neq.on_prop(rewr_conv("eq_false"))
            if not a.args:
                return None
            fwd_c = apply_theorem("%s_%s_inject" % (T, ca), ProofTerm.assume(t))
            fwd = fwd_c.implies_intr(t)
            conj = fwd_c.prop
            h = ProofTerm.assume(conj)
            eqs, rest = [], h
            for _ in range(len(a.args) - 1):
                eqs.append(apply_theorem("conjD1", rest))
                rest = apply_theorem("conjD2", rest)
            eqs.append(rest)
            back = refl(a.head)
            for e in eqs:
                back = back.combination(e)
            return fwd.equal_intr(back.implies_intr(conj))
        return None

    def _rw_thm(self, name: str, prop: Term) -> ProofTerm:
        pt = ProofTerm.theorem(name)
        inst = matcher.first_order_match(pt.prop, prop)
        return pt.substitution(inst)

    # -- the main loop --------------------------------------------------------
    def refute(self, facts: List[ProofTerm]) -> ProofTerm:
        """Proof of ``false`` from the facts (its hypotheses are among theirs)."""
        # 1. normalise and flatten conjunctions
        todo = list(facts)
        lits: List[ProofTerm] = []
        seen = set()
        while todo:
            pt = todo.pop(0)
            eq = self.norm(pt.prop)
            if not eq.is_reflexive() and eq.rhs != pt.prop:
                pt = eq.equal_elim(pt)
            p = pt.prop
            if p == false:
                self._forced("X")
                self._count_leaf()
                return pt
            if p == true or p in seen:
                continue
            if p.is_conj():
                todo = [apply_theorem("conjD1", pt), apply_theorem("conjD2", pt)] + todo
                continue
            seen.add(p)
            lits.append(pt)
        # 2. complementary literals
        by_prop = {pt.prop: pt for pt in lits}
        for pt in lits:
            if pt.prop.is_not() and pt.prop.arg in by_prop:
                self._forced("X")
                self._count_leaf()
                return apply_theorem("negE", pt, by_prop[pt.prop.arg])
        # 3. IF with an open condition
        for pt in lits:
            for s in _subterms(pt.prop):
                if _is_if(s):
                    return self._split_if(lits, s.args[0])
        # 4. datatype atom
        for pt in lits:
            atom = self._find_atom(pt.prop)
            if atom is not None:
                return self._split_atom(lits, atom)
        # 5. disjunction
        for i, pt in enumerate(lits):
            if pt.prop.is_disj():
                self._forced("D")
                rest = lits[:i] + lits[i + 1:]
                return self._cases(pt, rest, [[], []])
        # 6. arithmetic
        return self._leaf(lits)

    def _cases(self, disj: ProofTerm, rest: List[ProofTerm], extra) -> ProofTerm:
        """Refute ``rest`` plus each disjunct of ``disj`` (and ``extra[k]``)."""
        a, b = disj.prop.arg1, disj.prop.arg
        ha, hb = ProofTerm.assume(a), ProofTerm.assume(b)
        pa = self.refute(rest + [ha] + extra[0]).implies_intr(a)
        pb = self.refute(rest + [hb] + extra[1]).implies_intr(b)
        return apply_theorem("disjE", disj, pa, pb)

    # -- step 3 ---------------------------------------------------------------
    def _split_if(self, lits: List[ProofTerm], c: Term) -> ProofTerm:
        self._forced("I")
        em = ProofTerm.theorem("classical").substitution(A=c)
        hc, hn = ProofTerm.assume(c), ProofTerm.assume(Not(c))

        def conv(h, name):
            def f(s):
                if _is_if(s) and s.args[0] == c:
                    return rewr_conv(name, conds=[h]).get_proof_term(s)
                return None
            return f

        fa = [rewrite_fact(pt, conv(hc, "if_P")) for pt in lits] + [hc]
        fb = [rewrite_fact(pt, conv(hn, "if_not_P")) for pt in lits] + [hn]
        pa = self.refute(fa).implies_intr(c)
        pb = self.refute(fb).implies_intr(Not(c))
        return apply_theorem("disjE", em, pa, pb)

    # -- step 4 ---------------------------------------------------------------
    def _find_atom(self, t: Term) -> Optional[Term]:
        if t.is_comb():
            for x in [t.fun, t.arg]:
                if not x.is_abs():
                    r = self._find_atom(x)
                    if r is not None:
                        return r
        if t.is_abs() or t.is_bound():
            return None
        if self._dt(t) is not None and not self._is_constr_app(t) and not _is_if(t):
            return t
        return None

    def _fresh(self, base: str, T, used: set) -> Var:
        name, k = base, 0
        while name in used:
            k += 1
            name = "%s%d" % (base, k)
        used.add(name)
        return Var(name, T)

    def _split_atom(self, lits: List[ProofTerm], atom: Term) -> ProofTerm:
        self._forced("S")
        T = self._dt(atom)
        used = set()
        for pt in lits:
            for p in (pt.prop,) + tuple(pt.hyps):
                used.update(v.name for v in p.get_vars())
        z = self._fresh("z", atom.get_type(), set(used))
        ind = ProofTerm.theorem("%s_induct" % T)
        P = Lambda(z, Implies(Eq(atom, z), false))
        ind = ind.substitution(P=P, x=atom).on_prop(beta_norm_conv())
        assums, _ = ind.prop.strip_implies()
        branches = []
        for prem in assums[:-1]:
            bvars, _ = prem.strip_forall()
            stem = atom.name + "_" if atom.is_var() else ""
            vs = [self._fresh(stem + v.name, v.T, used) for v in bvars]
            inst = prem
            for v in vs:
                inst = inst.arg.subst_bound(v)
            h = ProofTerm.assume(inst.arg1)  # atom = C vs

            def f(s, h=h):
                return h if s == atom else None

            sub = self.refute([rewrite_fact(pt, f) for pt in lits])
            br = sub.implies_intr(h.prop)
            for v in reversed(vs):
                br = br.forall_intr(v)
            branches.append(br)
        return ind.implies_elim(*branches).implies_elim(refl(atom))

    # -- step 6 ---------------------------------------------------------------
    def _bounds(self, m: Term) -> List[ProofTerm]:
        hit = self.bound_cache.get(m)
        if hit is None:
            hit = self._bounds_new(m)
            self.bound_cache[m] = hit
        return hit

    def _bounds_new(self, m: Term) -> List[ProofTerm]:
        a, b = m.args
        le_bb = ProofTerm.theorem("real_le_refl").substitution(x=b)
        if m.is_comb("max", 2):
            b1 = ProofTerm.theorem("real_less_max").substitution(x=a, y=b)
            iff = ProofTerm.theorem("real_le_max").substitution(z=b, x=a, y=b)
        else:
            b1 = ProofTerm.theorem("real_greater_min").substitution(x=a, y=b)
            iff = ProofTerm.theorem("real_min_le").substitution(x=a, y=b, z=b)
        disj = apply_theorem("disjI2", le_bb, concl=iff.prop.rhs)
        return [b1, iff.symmetric().equal_elim(disj)]

    def _sign_facts(self, arith: List[ProofTerm]) -> List[ProofTerm]:
        """Normalised sign facts of the literals; a literal met again is not normalised again."""
        out: List[ProofTerm] = []
        for pt in arith:
            hit = self.sign_cache.get(id(pt))
            if hit is None:
                hit = (pt, L.sign_facts_of([pt]))
                self.sign_cache[id(pt)] = hit
            out.extend(hit[1])
        return out

    def _nat_facts(self, lits: List[ProofTerm]) -> List[ProofTerm]:
        """The nat comparisons among the literals, moved to real through ``of_nat``.

        Each atom ``of_nat x`` comes with ``0 ≤ of_nat x``.  ``¬(n = 0)`` is read as
        ``0 < n``; other nat disequalities are not used.
        """
        zero = nat.zero
        usable: List[ProofTerm] = []
        for pt in lits:
            p = pt.prop
            q = p.arg if p.is_not() else p
            cmp = q.is_less_eq() or q.is_less() or q.is_greater_eq() or q.is_greater() or q.is_equals()
            if not (cmp and q.arg.get_type() == NatType):
                continue
            if p.is_not() and q.is_equals():
                if q.rhs == zero:
                    usable.append(apply_theorem("le_1_1", pt))
                continue
            usable.append(pt)
        atoms: List[Term] = []
        out: List[ProofTerm] = []
        for pt in usable:
            try:
                out.append(L.nat_fact_to_real(pt, atoms))
            except (L.LinarithException, ConvException, matcher.MatchException, AssertionError):
                continue
        for a in atoms:
            out.append(ProofTerm.theorem("real_pos").substitution(n=a.arg))
        return out

    def _leaf(self, lits: List[ProofTerm]) -> ProofTerm:
        base, nes = [], []
        for pt in lits:
            p = pt.prop
            q = p.arg if p.is_not() else p
            if _is_real_cmp(q) or (_is_real_eq(q) and not p.is_not()):
                base.append(pt)
            elif _is_real_eq(q):
                nes.append(pt)
        mm: List[Term] = []
        for pt in base + nes:
            for s in _subterms(pt.prop):
                if _is_maxmin(s) and s not in mm:
                    mm.append(s)
        nat_real = self._nat_facts(lits)
        if self.replay is not None:
            tok = self._next()
            kind = tok[0]
        else:
            kind = None
        # close by Farkas replay
        if kind in (None, "F"):
            arith = base + [b for m in mm for b in self._bounds(m)] + nat_real
            if kind == "F":
                ks = [int(k) for k in tok[1:].split(".")] if len(tok) > 1 else []
                self.counts["F"] += 1
                return L.replay_certificate(self._sign_facts(arith), ks)
            if arith and L.can_refute([pt.prop for pt in arith]):
                sign_facts = self._sign_facts(arith)
                try:
                    ks = L.find_certificate(L.certificate_data(sign_facts))
                except L.LinarithException:
                    ks = None
                if ks is not None:
                    self._count_leaf()
                    self.counts["F"] += 1
                    self.log.append("F" + ".".join(str(k) for k in ks))
                    return L.replay_certificate(sign_facts, ks)
        # clear the denominators that are positive terms, then linear arithmetic again
        if kind == "Q" or (kind is None and not mm and not nes and field.quotients([pt.prop for pt in base])):
            try:
                pt = field.refute(base + nat_real)
            except field.NoFieldProof as e:
                if kind == "Q":
                    raise PlanMismatch("mp_arith: plan clears denominators where that does not close the leaf (%s)" % e)
                self.notes.append(str(e))
            else:
                self.counts["Q"] += 1
                if kind is None:
                    self._count_leaf()
                    self.log.append("Q")
                return pt
        # multiply through by the nonnegative factors of products, then linear arithmetic again
        if kind == "P" or (kind is None and not mm and not nes and field.products([pt.prop for pt in base])):
            try:
                pt = field.refute_products(base + nat_real)
            except field.NoFieldProof as e:
                if kind == "P":
                    raise PlanMismatch("mp_arith: plan multiplies through where that does not close the leaf (%s)" % e)
                self.notes.append(str(e))
            else:
                self.counts["P"] += 1
                if kind is None:
                    self._count_leaf()
                    self.log.append("P")
                return pt
        # split a max/min term
        if kind == "M" or (kind is None and mm):
            if not mm:
                raise PlanMismatch("mp_arith: plan splits a max/min term where there is none")
            self.counts["M"] += 1
            if kind is None:
                self.log.append("M")
            return self._split_maxmin(lits, mm[0])
        # split a disequality
        if kind == "N" or (kind is None and nes):
            if not nes:
                raise PlanMismatch("mp_arith: plan splits a disequality where there is none")
            self.counts["N"] += 1
            if kind is None:
                self.log.append("N")
            return self._split_ne(lits, nes[0])
        if kind is not None:
            raise PlanMismatch("mp_arith: unknown plan step %r" % tok)
        raise NoProof([pt.prop for pt in lits])

    def _split_maxmin(self, lits: List[ProofTerm], m: Term) -> ProofTerm:
        a, b = m.args
        total = ProofTerm.theorem("real_lte_total").substitution(x=b, y=a)  # b < a ∨ a ≤ b
        h_lt, h_le = ProofTerm.assume(total.prop.arg1), ProofTerm.assume(total.prop.arg)
        gt = h_lt.on_prop(rewr_conv("real_ge_to_le", sym=True))  # a > b
        if m.is_comb("max", 2):
            eq_lt, eq_le = apply_theorem("real_max_eq_left", gt), apply_theorem("real_max_eq_right", h_le)
        else:
            eq_lt, eq_le = apply_theorem("real_min_eq_right", gt), apply_theorem("real_min_eq_left", h_le)

        def conv(eq):
            return lambda s: eq if s == m else None

        fa = [rewrite_fact(pt, conv(eq_lt)) for pt in lits]
        fb = [rewrite_fact(pt, conv(eq_le)) for pt in lits]
        return self._cases(total, [], [fa, fb])

    def _split_ne(self, lits: List[ProofTerm], ne: ProofTerm) -> ProofTerm:
        a, b = ne.prop.arg.lhs, ne.prop.arg.rhs
        rest = [pt for pt in lits if pt is not ne]
        total = ProofTerm.theorem("real_lte_total").substitution(x=a, y=b)  # a < b ∨ b ≤ a
        h_le = ProofTerm.assume(total.prop.arg)
        conj = apply_theorem("conjI", h_le, apply_theorem("ineq_sym", ne))
        lt = ProofTerm.theorem("real_lt_le").substitution(x=b, y=a).symmetric().equal_elim(conj)  # b < a
        a_lt, b_le = total.prop.arg1, total.prop.arg
        pa = self.refute(rest + [ProofTerm.assume(a_lt)]).implies_intr(a_lt)
        pb = self.refute(rest + [lt]).implies_intr(b_le)
        return apply_theorem("disjE", total, pa, pb)


def prove_goal(engine: Engine, goal: Term, pts: List[ProofTerm]) -> ProofTerm:
    """Proof of ``goal`` from the facts, by refuting its negation.

    Outer ``∀`` of the goal are stripped and re-introduced.
    """
    used = set()
    for pt in pts:
        for p in (pt.prop,) + tuple(pt.hyps):
            used.update(v.name for v in p.get_vars())
    vs = []
    body = goal
    while body.is_forall():
        v = engine._fresh(body.arg.var_name, body.arg.var_T, used)
        vs.append(v)
        body = body.arg.subst_bound(v)
    neg = Not(body)
    false_pt = engine.refute(list(pts) + [ProofTerm.assume(neg)])
    engine.finish()
    body_pt = apply_theorem("falseE", false_pt, concl=body)
    pt = apply_theorem("contradiction", body_pt.implies_intr(neg))
    for v in reversed(vs):
        pt = pt.forall_intr(v)
    return pt


__all__ = ["Engine", "EngineError", "NoProof", "BudgetExceeded", "PlanMismatch", "prove_goal",
           "PLAN_VERSION", "Or"]
