"""First-order reasoning with arithmetic, by kernel steps: ``by(blast)``.

:func:`prove` closes the goals that one used to hand to Z3: a claim built with the logical
connectives, quantifiers, ``if``, sets and arithmetic, from facts of the same kind. It is a
tableau prover. The claim is taken apart (``∀``, ``⟶``, ``∧``, ``⟷``), what is left is negated
and refuted together with the facts:

* membership in ``∅``, ``univ``, ``insert``, ``∪``, ``∩``, ``diff``, ``{x. P}`` and
  intervals, set equations and ``⊆`` are unfolded to first-order statements;
* conjunctions and existentials are taken apart, disjunctions, implications and iffs split
  into cases, ``if`` terms, ``abs``, ``max`` and ``min`` split on their condition;
* universal facts are used at the terms that make one of their atoms occur in the branch, or
  else at the terms of the right type;
* a branch is closed by two contradicting literals, up to equations that follow from the
  branch, or by arithmetic on ``nat``, ``int``, ``rat`` and ``real`` (linear, then with
  products and quotients).

The search is untrusted: every step is a :class:`ProofTerm`, built from ``logic_base`` rules
and the arithmetic macros, and no oracle is called. A case split whose assumption is not needed
is left out of the proof. The search is bounded (:data:`MAX_BRANCHES`, :data:`ROUNDS`) and
incomplete; it raises :class:`BlastFail` rather than running long.
"""

from __future__ import annotations

import ast
from collections.abc import Callable, Iterable, Iterator
from itertools import chain, islice

from holpy.kernel import theory
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.kernel.term import (Abs, BoolType, Eq, Exists, Inst, Lambda, Nat, Not, Real, Term, Var,
                               false, true)
from holpy.kernel.type import NatType, RealType
from holpy.logic import conv, logic
from holpy.logic.conv import beta_norm_conv
from holpy.macros.embedded import fact_to_real
from holpy.macros.linarith import nat_preprocess, nat_to_real
from holpy.pyproof import nonlinear, quotients, realarith, taut
from holpy.pyproof.errors import PyProofError
from holpy.pyproof.registries import register_resolver
from holpy.pyproof.resolvers import (IF_DEFINED, LINARITH, _condition, _linarith_split,
                                     _unfold_if)

#: Most branches one call explores.
MAX_BRANCHES = 400
#: How often universal facts may be instantiated along a branch; tried in turn.
ROUNDS = (0, 1, 2, 3)
#: Of that many candidates for an instance, those with the most atoms known in the branch go first.
POOL = 60
#: Most instances of one universal fact added in one round.
MAX_INSTANCES = 12

#: Equations that unfold sets, used from left to right everywhere in the claim and the facts.
SET_RULES = ("member_empty_simp", "member_insert", "member_univ_simp", "member_collect",
             "member_union_iff", "member_inter_iff", "set_equal_iff", "subset_def", "diff_def",
             "real_open_interval_def", "real_closed_interval_def")


class BlastFail(Exception):
    """No proof within the bounds."""


_app = taut._app
_imp = taut._imp
_neg_intro = taut._neg_intro
_contra = taut._contra
_is_iff = taut._is_iff


def _uses(pt: ProofTerm, hyp: Term) -> bool:
    return hyp in pt.hyps


def _subterms(t: Term, out: dict[Term, None]) -> None:
    """The subterms of ``t`` without bound variables, outermost first."""
    if not t.is_open():
        out[t] = None
    if t.is_comb():
        _subterms(t.fun, out)
        _subterms(t.arg, out)
    elif t.is_abs():
        _subterms(t.body, out)


def _occurs(t: Term, s: Term) -> bool:
    """Whether the closed term ``s`` occurs in ``t``, also under binders."""
    if t == s:
        return True
    if t.is_abs():
        return _occurs(t.body, s)
    return t.is_comb() and (_occurs(t.fun, s) or _occurs(t.arg, s))


def _times_var(t: Term, x: Term) -> bool:
    """Whether ``x`` is in a product, quotient or power in ``t``."""
    if t.is_times() or t.is_divides() or t.is_nat_power() or t.is_real_power():
        return _occurs(t, x)
    return t.is_comb() and any(_times_var(a, x) for a in t.args)


def _numeric(t: Term) -> str | None:
    """The numeric type compared by a comparison or an equation, else None."""
    if t.is_equals() or t.is_compares():
        name = getattr(t.arg.get_type(), "name", None)
        return name if name in LINARITH else None
    return None


def _checked(pt: ProofTerm) -> ProofTerm:
    pt.check(rpt=ProofReport())
    return pt


class _NumeralInverse(conv.Conv):
    """``real_inverse k`` as ``1 / k`` for a numeral ``k``, which linear arithmetic reads."""

    def get_proof_term(self, t: Term) -> ProofTerm:
        if t.is_comb("real_inverse", 1) and t.arg.is_number() and t.arg.dest_number() > 1:
            return conv.rewr_conv("real_inverse_divide").get_proof_term(t)
        raise conv.ConvException("not the inverse of a numeral")


def _set_conv() -> conv.Conv:
    rules = [conv.try_conv(conv.rewr_conv(n)) for n in SET_RULES if theory.thy.has_theorem(n)]
    if theory.thy.has_theorem("eq_false"):  # (P ⟷ false) is ¬P
        rules.append(conv.try_conv(conv.rewr_conv("eq_false", sym=True)))
    if theory.thy.has_theorem("mult_eq_0"):  # on nat
        rules.append(conv.try_conv(conv.rewr_conv("mult_eq_0")))
    if theory.thy.has_theorem("real_inverse_divide"):
        rules.append(conv.try_conv(_NumeralInverse()))
    return conv.top_conv(conv.every_conv(*rules, conv.try_conv(conv.beta_conv())))


def _normal(t: Term) -> ProofTerm:
    """``t = t'`` with sets unfolded and redexes contracted."""
    pt = ProofTerm.reflexive(t)
    cv = _set_conv()
    for _ in range(12):
        step = cv.get_proof_term(pt.rhs)
        if step.rhs == pt.rhs:
            break
        pt = pt.transitive(step)
    return pt


def _to(pt: ProofTerm, prop: Term) -> ProofTerm:
    """``pt`` as a proof of ``prop``, which differs from its statement by beta conversion."""
    if pt.prop == prop:
        return pt
    a = beta_norm_conv().get_proof_term(pt.prop)
    b = beta_norm_conv().get_proof_term(prop)
    return a.transitive(b.symmetric()).equal_elim(pt)


def _exists(h: ProofTerm, claim: Term, t: Term) -> ProofTerm:
    """``claim``, an ``∃x. P x``, from ``h: P t``."""
    rule = logic.apply_theorem("exI", inst=Inst(P=claim.arg, a=t))
    return _to(rule.implies_elim(_to(h, rule.prop.arg1)), claim)


def _use_exists(f: ProofTerm, step: ProofTerm) -> ProofTerm:
    """``false`` from ``f: ∃x. P x`` and ``step: ∀x. P x ⟶ false``."""
    rule = logic.apply_theorem("exE", inst=Inst(P=f.prop.arg, C=false))
    rule = rule.implies_elim(_to(f, rule.prop.arg1))
    return rule.implies_elim(_to(step, rule.prop.arg1))


def _decided(q: Term) -> ProofTerm | None:
    """``q`` or ``¬q`` for a comparison ``q`` of two numerals of nat. Unlike the arithmetic
    macros this works before the reals are there."""
    if _numeric(q) != "nat" or not (q.arg1.is_number() and q.arg.is_number()):
        return None
    a, b = q.args
    m, n = a.dest_number(), b.dest_number()
    try:
        if q.is_equals():
            return ProofTerm.reflexive(a) if m == n else \
                ProofTerm("nat_const_ineq", args=Not(q))
        if q.is_less_eq():
            return ProofTerm("nat_const_less_eq", args=q) if m <= n else \
                ProofTerm.theorem("not_le").substitution(m=a, n=b).symmetric().equal_elim(
                    ProofTerm("nat_const_less", args=b < a))
        if q.is_less():
            return ProofTerm("nat_const_less", args=q) if m < n else \
                ProofTerm.theorem("not_lt").substitution(m=a, n=b).symmetric().equal_elim(
                    ProofTerm("nat_const_less_eq", args=b <= a))
    except Exception:  # a theorem the macro cites is not there yet
        pass
    return None


class _Branch:
    """The literals of a branch, for arithmetic and equality."""

    def __init__(self, facts: list[ProofTerm]) -> None:
        self.props = {f.prop: f for f in facts}
        self.arith: dict[str, list[ProofTerm]] = {}
        self.eqs = [f for f in facts if f.prop.is_equals()]
        self.disequalities: list[ProofTerm] = []
        for f in facts:
            p = f.prop
            q = p.arg if p.is_not() else p
            T = _numeric(q)
            if T is not None and not (p.is_not() and q.is_equals()):
                self.arith.setdefault(T, []).append(f)
            if p.is_not() and q.is_equals() and not _is_iff(q):
                self.disequalities.append(f)
            if T == "nat" and p.is_not() and q.is_equals() and (
                    q.lhs.is_zero() or q.rhs.is_zero()):
                try:
                    self.arith.setdefault(T, []).extend(nat_preprocess([f]))
                except Exception:  # le_1_2 is not there yet
                    pass
        for e in self.eqs:  # products become linear when a factor has a value
            for eq in (e, e.symmetric()):
                x, c = eq.prop.args
                if x.is_var() and c.is_number():
                    for T, known in self.arith.items():
                        known += [_replace_in(eq, f) for f in known
                                  if f is not e and _times_var(f.prop, x)]
        self.memo: dict[tuple[Term, Term], ProofTerm | None] = {}
        self.real: list[ProofTerm] | None = None

    def real_facts(self) -> list[ProofTerm]:
        """The facts on the reals, with ``of_nat`` pushed inwards and ``0 ≤ of_nat n``."""
        if self.real is None:
            atoms: list[Term] = []
            cv = conv.top_conv(conv.try_conv(_PushOfNat(atoms)))
            self.real = [f.on_prop(cv) for f in self.arith.get("real", [])]
            self.real += [ProofTerm.theorem("real_pos").substitution(n=a.arg) for a in atoms]
        return self.real

    def nat_as_real(self) -> list[ProofTerm]:
        """The facts on nat, int and rat as facts on the reals."""
        atoms: list[Term] = []
        out = []
        for T in self.arith:
            if T != "real":
                out += [fact_to_real(f, atoms) for f in self.arith[T]]
        return out + [ProofTerm.theorem("real_pos").substitution(n=a.arg) for a in atoms]

    def arithmetic(self, goals: tuple[Term, ...] = (false,), hard: bool = True
                   ) -> Iterator[Callable[[], ProofTerm]]:
        """Attempts to refute the branch by arithmetic, the cheap ones first."""
        for T, facts in self.arith.items():
            yield lambda T=T, facts=facts: _linarith_split(LINARITH[T][0], false, facts)
        if not hard:
            return
        real = self.real_facts()
        if len(self.arith) > 1 or len(real) > len(self.arith.get("real", [])):
            yield lambda: realarith._lin_refute(real + self.nat_as_real(), False)
        if any(quotients.has_quotient(f.prop) for f in real):
            def cleared():
                facts = quotients.cleared(real + self.nat_as_real(), self.disequalities)
                try:
                    return realarith._lin_refute(facts, False)
                except realarith.ArithFail:
                    return realarith._lin_refute(facts, True)
            yield cleared
        if any(nonlinear.is_nonlinear(f.prop) for f in real):
            yield lambda: realarith._lin_refute(real, True)
            yield lambda: realarith._lin_refute(real + _multiples(real), False)
        if any(nonlinear.is_nonlinear(f.prop) for T in self.arith if T != "real"
               for f in self.arith[T]):
            yield lambda: realarith._lin_refute(self.nat_as_real(), True)

    def equation(self, a: Term, b: Term) -> ProofTerm | None:
        """``a = b`` from the branch, by arithmetic, congruence and its equations."""
        if a == b:
            return ProofTerm.reflexive(a)
        if a.get_type() != b.get_type() or a.is_open() or b.is_open():
            return None
        if (a, b) not in self.memo:
            self.memo[a, b] = None  # while it is looked for
            self.memo[a, b] = self._equation(a, b)
        return self.memo[a, b]

    def _equation(self, a: Term, b: Term) -> ProofTerm | None:
        goal = Eq(a, b)
        if goal in self.props:
            return self.props[goal]
        if Eq(b, a) in self.props:
            return self.props[Eq(b, a)].symmetric()
        T = _numeric(goal)
        attempts: list[Callable[[], ProofTerm]] = []
        if self.eqs:
            attempts.append(lambda: _fewest(goal, self.eqs))
        field = T == "real" and quotients.has_quotient(goal)
        if T is not None:
            facts = self.arith.get(T, [])
            if T == "nat":
                if theory.thy.has_theorem("nat_mult_comm") or theory.thy.has_theorem("mult_comm"):
                    attempts.append(lambda: ProofTerm("nat_norm", args=goal))
            else:
                attempts.append(lambda: ProofTerm(T + "_ring", args=goal))
            attempts.append(lambda: _linarith_split(
                LINARITH[T][0], goal, facts + _commuted([goal] + [f.prop for f in facts])))
            if field:
                attempts.append(lambda: quotients.equation(goal, self.real_facts(),
                                                           self.disequalities))
            elif T == "real" and nonlinear.is_nonlinear(goal):
                attempts.append(lambda: realarith.prove(goal, facts))
        for f in attempts:
            try:
                pt = _checked(f())
                if pt.prop == goal:
                    return pt
            except Exception:
                continue
        if a.is_comb() and b.is_comb() and a.head == b.head and len(a.args) == len(b.args):
            parts = [self.equation(x, y) for x, y in zip(a.args, b.args)]
            if all(p is not None for p in parts):
                pt = ProofTerm.reflexive(a.head)
                for p in parts:
                    pt = pt.combination(p)
                return pt
        return None


def _commuted(props: list[Term]) -> list[ProofTerm]:
    """Equations between the products of naturals in ``props`` that differ in the order of the
    factors: ``nat_linarith`` takes such products for different terms."""
    terms: dict[Term, None] = {}
    for p in props:
        _subterms(p, terms)
    first: dict[tuple[Term, ...], Term] = {}
    out = []
    for t in terms:
        if t.is_times() and t.get_type() == NatType:
            factors, todo = [], [t]
            while todo:
                u = todo.pop()
                if u.is_times():
                    todo += u.args
                else:
                    factors.append(u)
            other = first.setdefault(tuple(sorted(factors, key=repr)), t)
            if other != t:
                out.append(ProofTerm("nat_norm", args=Eq(t, other)))
    return out


def _multiples(facts: list[ProofTerm]) -> list[ProofTerm]:
    """The equations among real facts, multiplied by each variable of the facts."""
    xs = dict.fromkeys(v for f in facts for v in f.prop.get_vars() if v.T == RealType)
    return [ProofTerm("congruence", args=Eq(f.prop.lhs * x, f.prop.rhs * x), prevs=[f])
            for f in facts if f.prop.is_equals() for x in xs]


class _PushOfNat(conv.Conv):
    """``of_nat`` pushed through ``+``, ``*`` and numerals; what stays under it is noted."""

    def __init__(self, atoms: list[Term]) -> None:
        self.atoms = atoms

    def get_proof_term(self, t: Term) -> ProofTerm:
        if not (t.is_comb("of_nat", 1) and t.get_type() == RealType
                and t.arg.get_type() == NatType) or t.is_open():
            raise conv.ConvException("not of_nat")
        if t.arg.is_binary() and not (t.arg.is_zero() or t.arg.is_one()):
            raise conv.ConvException("a numeral")
        pt = nat_to_real(t, self.atoms)
        if pt.rhs == t:
            raise conv.ConvException("an atom")
        return pt


def _fewest(goal: Term, eqs: list[ProofTerm]) -> ProofTerm:
    """``goal`` by ``congruence`` from as few of ``eqs`` as dropping them one by one leaves."""
    pt = ProofTerm("congruence", args=goal, prevs=eqs)
    i = 0
    while i < len(eqs):
        try:
            pt = ProofTerm("congruence", args=goal, prevs=eqs[:i] + eqs[i + 1:])
            eqs = eqs[:i] + eqs[i + 1:]
        except Exception:
            i += 1
    return pt


def _literal(p: Term) -> bool:
    q = p.arg if p.is_not() else p
    return not (q.is_not() or q.is_conj() or q.is_disj() or q.is_implies() or _is_iff(q)
                or q.is_forall() or q.is_exists() or q in (true, false))


class _Tableau(taut._Tableau):
    def __init__(self, rounds: int, hard: bool, split_first: bool) -> None:
        super().__init__()
        self.rounds = rounds
        self.hard = hard
        self.split_first = split_first
        self.names: set[str] = set()
        self.spare: dict = {}  # type -> variable that stands for some element of it

    def fresh(self, name: str, T) -> Var:
        base, i = name, 0
        while name in self.names:
            i += 1
            name = base + str(i)
        self.names.add(name)
        return Var(name, T)

    # ------------------------------------------------------------------ the search

    def refute(self, facts: list[ProofTerm], rounds: int | None = None,
               used: frozenset = frozenset()) -> ProofTerm:
        """``false`` from ``facts``. ``used`` holds the instances already added."""
        rounds = self.rounds if rounds is None else rounds
        self.branches += 1
        if self.branches > MAX_BRANCHES:
            raise BlastFail("branch bound reached")
        props: dict[Term, ProofTerm] = {}
        todo = list(facts)
        while todo:
            f = todo.pop(0)
            p = f.prop
            if p in props or p == true:
                continue
            if p == false:
                return f
            if p.is_not() and p.arg == true:
                return _contra(f, _app("trueI"))
            if p.is_not() and p.arg == false:
                continue
            if p.is_not() and p.arg.is_equals() and p.arg.lhs == p.arg.rhs:
                return _contra(f, ProofTerm.reflexive(p.arg.lhs))
            if Not(p) in props:
                return _contra(props[Not(p)], f)
            if p.is_not() and p.arg in props:
                return _contra(f, props[p.arg])
            if p.is_equals() and not _is_iff(p) and p.lhs == p.rhs:
                continue
            q = p.arg if p.is_not() else p
            known = _decided(q)
            if known is not None and (known.prop == q) == p.is_not():
                return _contra(f, known) if p.is_not() else _contra(known, f)
            if p.is_exists() or (p.is_not() and q.is_forall()):
                rest = list(props.values()) + todo
                return self.witness(f, rest, rounds, used)
            more: list[ProofTerm] = []
            out: list[ProofTerm] = []
            self.expand(f, lambda g: more.append(g), out, [])
            if more:
                todo = more + todo
                continue
            props[p] = f
        got = self.propagate(props, rounds, used)
        if got is not None:
            return got
        branch = _Branch([f for f in props.values() if _literal(f.prop)])
        got = self.close(branch)
        if got is not None:
            return got
        for f in props.values():  # case splits
            split = self.split_fact(f, props, rounds, used)
            if split is not None:
                return split
        if rounds == 0 or self.split_first:
            got = self.split_term(props, rounds, used)
            if got is not None:
                return got
        if rounds > 0:
            new = self.instances(props, used)
            if new:
                return self.refute(list(props.values()) + [f for _k, f in new], rounds - 1,
                                   used | {k for k, _f in new})
        got = self.shift(props, rounds, used) or \
            self.split_disequality(branch, props, rounds, used)
        if got is not None:
            return got
        raise BlastFail("open branch: " + "; ".join(str(p) for p in props))

    def witness(self, f: ProofTerm, rest: list[ProofTerm], rounds: int, used) -> ProofTerm:
        """``false`` from ``∃x. P`` or ``¬(∀x. P)`` and the other facts."""
        p = f.prop
        lam = p.arg if p.is_exists() else p.arg.arg
        x = self.fresh(lam.var_name, lam.var_T)
        body = lam.subst_bound(x)
        if p.is_exists():
            h = ProofTerm.assume(body)
            bot = self.refute(rest + [h], rounds, used)
            if not _uses(bot, body):
                return bot
            return _use_exists(f, bot.implies_intr(body).forall_intr(x))
        neg = body.arg if body.is_not() else Not(body)
        bot = self.refute(rest + [ProofTerm.assume(neg)], rounds, used)
        if not _uses(bot, neg):
            return bot
        pos = _app("negI", bot.implies_intr(neg)) if body.is_not() else \
            _app("contradiction", _app("falseE", bot, concl=body).implies_intr(neg))
        return _contra(f, pos.forall_intr(x))

    def by_contra(self, A: Term, f) -> ProofTerm:
        if A.is_not():  # ¬B directly
            return _neg_intro(A.arg, lambda h: f(self.dneg_intro(h)))
        neg = Not(A)
        bot = f(ProofTerm.assume(neg))
        return _app("contradiction", _app("falseE", bot, concl=A).implies_intr(neg))

    @staticmethod
    def dneg_intro(h: ProofTerm) -> ProofTerm:
        neg = Not(h.prop)
        return _app("negI", _contra(ProofTerm.assume(neg), h).implies_intr(neg))

    def cases(self, A: Term, pos, neg) -> ProofTerm:
        """``false`` by cases on ``A``, without the split if one case does not need it."""
        p = pos(ProofTerm.assume(A))
        if not _uses(p, A):
            return p
        n = neg(ProofTerm.assume(Not(A)))
        if not _uses(n, Not(A)):
            return n
        return _app("classical_cases", p.implies_intr(A), n.implies_intr(Not(A)), concl=false)

    def propagate(self, props: dict[Term, ProofTerm], rounds: int, used) -> ProofTerm | None:
        """One step with a disjunction, implication or iff of which one part is decided."""
        def holds(A: Term) -> ProofTerm | None:
            if A in props:
                return props[A]
            if A.is_not() and A.arg.is_not() and A.arg.arg in props:
                return self.dneg_intro(props[A.arg.arg])
            if A.is_equals() and Eq(A.rhs, A.lhs) in props and not _is_iff(A):
                return props[Eq(A.rhs, A.lhs)].symmetric()
            return None

        def fails(A: Term) -> ProofTerm | None:
            if Not(A) in props:
                return props[Not(A)]
            if A.is_not() and A.arg in props:
                return self.dneg_intro(props[A.arg])
            return None

        for f in props.values():
            p = f.prop
            new = None
            if p.is_disj():
                A, B = p.arg1, p.arg
                if fails(A):
                    a = fails(A)
                    new = _app("disjE", f, _imp(A, lambda h: _app("falseE", _contra(a, h), concl=B)),
                               _imp(B, lambda h: h), concl=B)
                elif fails(B):
                    b = fails(B)
                    new = _app("disjE", f, _imp(A, lambda h: h),
                               _imp(B, lambda h: _app("falseE", _contra(b, h), concl=A)), concl=A)
                elif not (holds(A) or holds(B)):
                    continue
            elif p.is_implies():
                A, B = p.arg1, p.arg
                if holds(A) or A == true:
                    new = f.implies_elim(holds(A) or _app("trueI"))
                elif fails(B) or B == false:
                    new = _neg_intro(A, lambda h: f.implies_elim(h) if B == false else
                                     _contra(fails(B), f.implies_elim(h)))
                elif not (fails(A) or holds(B)):
                    continue
            elif _is_iff(p):
                A, B = p.lhs, p.rhs
                for x, y, g in ((A, B, f), (B, A, None)):
                    g = g or f.symmetric()
                    if holds(x) or x == true:
                        new = g.equal_elim(holds(x) or _app("trueI"))
                    elif fails(x) or x == false:
                        g2 = g.symmetric()
                        new = _neg_intro(y, lambda h: g2.equal_elim(h) if x == false else
                                         _contra(fails(x), g2.equal_elim(h)))
                    if new is not None:
                        break
                else:
                    continue
            elif p.is_not() and p.arg.is_conj():
                A, B = p.arg.arg1, p.arg.arg
                if holds(A):
                    new = _neg_intro(B, lambda h: _contra(f, _app("conjI", holds(A), h)))
                elif holds(B):
                    new = _neg_intro(A, lambda h: _contra(f, _app("conjI", h, holds(B))))
                elif not (fails(A) or fails(B)):
                    continue
            else:
                continue
            rest = [g for g in props.values() if g is not f]
            return self.refute(rest + ([new] if new is not None else []), rounds, used)
        return None

    def split_fact(self, f: ProofTerm, props, rounds: int, used) -> ProofTerm | None:
        p = f.prop
        rest = [g for g in props.values() if g is not f]

        def go(*new: ProofTerm) -> ProofTerm:
            return self.refute(rest + list(new), rounds, used)
        if p.is_disj():
            A, B = p.arg1, p.arg
            a = go(ProofTerm.assume(A))
            if not _uses(a, A):
                return a
            b = go(ProofTerm.assume(B))
            if not _uses(b, B):
                return b
            return _app("disjE", f, a.implies_intr(A), b.implies_intr(B), concl=false)
        if p.is_implies():
            return self.cases(p.arg1, lambda h: go(f.implies_elim(h)), go)
        if _is_iff(p):
            A, B = p.lhs, p.rhs
            return self.cases(A, lambda h: go(h, f.equal_elim(h)), lambda h: go(
                h, _neg_intro(B, lambda b: _contra(h, f.symmetric().equal_elim(b)))))
        if p.is_not() and p.arg.is_conj():
            A, B = p.arg.arg1, p.arg.arg
            return self.cases(A, lambda h: go(h, _neg_intro(
                B, lambda b: _contra(f, _app("conjI", h, b)))), go)
        if p.is_not() and _is_iff(p.arg):
            A, B = p.arg.lhs, p.arg.rhs
            return self.cases(
                A,
                lambda h: go(h, _neg_intro(B, lambda b: _contra(
                    f, taut._iff_from(A, B, lambda _: b, lambda _: h)))),
                lambda h: go(h, self.by_contra(B, lambda nb: _contra(f, taut._iff_from(
                    A, B, lambda a: _app("falseE", _contra(h, a), concl=B),
                    lambda b: _app("falseE", _contra(nb, b), concl=A))))))
        return None

    # ------------------------------------------------------------------ if, abs, max, min

    def split_term(self, props, rounds: int, used) -> ProofTerm | None:
        """Cases on the condition of an ``if`` (also of ``abs``, ``max``, ``min``)."""
        for f in props.values():
            ts: dict[Term, None] = {}
            _subterms(f.prop, ts)
            for t in reversed(ts):
                if logic.is_if(t):
                    b, x, y = t.args
                    return self.cases(
                        b, lambda h: self.rewritten(props, _app("if_P", h, concl=Eq(t, x)), h,
                                                    rounds, used),
                        lambda h: self.rewritten(props, _app("if_not_P", h, concl=Eq(t, y)), h,
                                                 rounds, used))
                if (t.is_comb() and t.head.is_const() and t.head.name in IF_DEFINED
                        and len(t.args) == (1 if t.head.name == "abs" else 2)
                        and theory.thy.has_theorem(IF_DEFINED[t.head.name])):
                    try:
                        cond = _condition(t)
                    except Exception:
                        continue
                    return self.cases(
                        cond, lambda h: self.rewritten(props, _unfold_if(t, True, h), h,
                                                       rounds, used),
                        lambda h: self.rewritten(props, _unfold_if(t, False, h), h,
                                                 rounds, used))
        return None

    def rewritten(self, props, eq: ProofTerm, h: ProofTerm, rounds: int, used) -> ProofTerm:
        t = eq.prop.lhs
        facts = [_replace_in(eq, f) if _occurs(f.prop, t) else f for f in props.values()]
        return self.refute(facts + [h], rounds, used)

    def shift(self, props, rounds: int, used) -> ProofTerm | None:
        """For ``a - b`` on nat with a variable ``a``: ``a = k + b`` for a new ``k``, or
        ``a ≤ b``; linear arithmetic alone splits on it as well, but cannot multiply it."""
        if not any(nonlinear.is_nonlinear(p) for p in props) \
                or not theory.thy.has_theorem("real_of_nat_le"):
            return None
        ts: dict[Term, None] = {}
        for p in props:
            _subterms(p, ts)
        for t in ts:
            if not (t.is_minus() and t.get_type() == NatType):
                continue
            a, b = t.args
            if not a.is_var():
                a = None

            def above(h: ProofTerm) -> ProofTerm:
                k = self.fresh("k", NatType)
                name = ProofTerm.assume(Eq(t, k))
                some = _exists(ProofTerm.reflexive(t), Exists(k, Eq(t, k)), t)
                facts = [_replace_in(name, f) if _occurs(f.prop, t) else f
                         for f in props.values()]
                back = ProofTerm("congruence", args=Eq(t.arg1, k + b), prevs=[
                    name, _app("sub_add", h).symmetric()])
                if a is not None and not _occurs(b, a):
                    facts = [_replace_in(back, f) if _occurs(f.prop, a) else f for f in facts]
                bot = self.refute(facts + [back], rounds, used)
                if not _uses(bot, name.prop):
                    return bot
                return _use_exists(some, bot.implies_intr(name.prop).forall_intr(k))

            def below(h: ProofTerm) -> ProofTerm:
                lt = ProofTerm.theorem("not_le").substitution(m=b, n=t.arg1).equal_elim(h)
                zero = ProofTerm.theorem("sub_eq_0").substitution(x=t.arg1, y=b).symmetric() \
                    .equal_elim(_app("lt_imp_le", lt))
                facts = [_replace_in(zero, f) if _occurs(f.prop, t) else f
                         for f in props.values()]
                return self.refute(facts + [lt], rounds, used)
            return self.cases(b <= t.arg1, above, below)
        return None

    def split_disequality(self, branch: _Branch, props, rounds: int, used) -> ProofTerm | None:
        """``a ≠ b`` on a numeric type as ``a < b`` or ``b < a``."""
        for f in branch.disequalities:
            a, b = f.prop.arg.args
            T = _numeric(f.prop.arg)
            if T is None or (T == "nat" and (a.is_zero() or b.is_zero())):
                continue
            if any(p in props for p in (a < b, b < a, Not(a <= b), Not(b <= a))):
                continue
            macro = LINARITH[T][0]
            if not theory.thy.has_theorem("real_of_nat_le"):
                return None
            rest = list(props.values())

            def low(h):
                return self.refute(rest + [h], rounds, used)

            def high(h):
                h2 = ProofTerm.assume(Not(b <= a))
                p = low(h2)
                if not _uses(p, h2.prop):
                    return p
                both = _contra(f, ProofTerm(macro, args=Eq(a, b), prevs=[h, ProofTerm.assume(b <= a)]))
                neg = _app("negI", both.implies_intr(b <= a))
                return p.implies_intr(h2.prop).implies_elim(neg)
            return self.cases(a <= b, high, low)
        return None

    # ------------------------------------------------------------------ closing

    def close(self, b: _Branch) -> ProofTerm | None:
        for f in b.disequalities:
            eq = b.equation(*f.prop.arg.args)
            if eq is not None:
                return _contra(f, eq)
        for attempt in b.arithmetic(hard=self.hard):
            try:
                pt = _checked(attempt())
            except Exception:
                continue
            if pt.prop == false:
                return pt
        linear = theory.thy.has_theorem("real_of_nat_le")  # else arithmetic read no comparison
        for f in b.props.values():
            if not f.prop.is_not():
                continue
            q = f.prop.arg
            for g in b.props.values():
                p = g.prop
                if p.is_not() or p.head != q.head or len(p.args) != len(q.args) or not p.args \
                        or (_numeric(p) and linear):
                    continue
                parts = []
                for x, y in zip(p.args, q.args):
                    parts.append(b.equation(x, y))
                    if parts[-1] is None:
                        break
                else:
                    eqs = [e for e in parts if e.prop.lhs != e.prop.rhs]
                    try:
                        pos = ProofTerm("congruence", args=q, prevs=eqs + [g])
                    except Exception:
                        continue
                    return _contra(f, pos)
        return None

    # ------------------------------------------------------------------ instantiation

    def instances(self, props, used) -> list[tuple[Term, ProofTerm]]:
        """New instances of the universal facts (``∀x. P`` and ``¬(∃x. P)``)."""
        atoms: dict[Term, None] = {}
        for p in props:
            if not (p.is_forall() or (p.is_not() and p.arg.is_exists())):
                _subterms(p, atoms)
        for p in props:
            _subterms(p, atoms)
        ground = [t for t in atoms if t.get_type() != BoolType and not t.is_abs()]
        out: list[tuple[Term, ProofTerm]] = []
        for f in list(props.values()):
            p = f.prop
            if not (p.is_forall() or (p.is_not() and p.arg.is_exists())):
                continue
            count = 0
            for ts in self.candidates(p, atoms, ground):
                pt = f
                for t in ts:
                    pt = self.instance(pt, t)
                if pt.prop in used or pt.prop in props:
                    continue
                out.append((pt.prop, pt))
                count += 1
                if count >= MAX_INSTANCES:
                    break
        return out

    @staticmethod
    def instance(f: ProofTerm, t: Term) -> ProofTerm:
        p = f.prop
        if p.is_forall():
            pt = f.forall_elim(t)
            return _to(pt, beta_norm_conv().eval(pt.prop).rhs)
        lam = p.arg.arg
        body = lam.subst_bound(t)
        return _neg_intro(body, lambda h: _contra(f, _exists(h, p.arg, t)))

    def candidates(self, p: Term, atoms, ground) -> Iterator[list[Term]]:
        """Lists of terms for the leading variables of ``p``: first those for which an atom
        of ``p`` occurs in the branch, then all terms of the right types."""
        xs: list[Var] = []
        neg = p.is_not()
        body = p.arg if neg else p
        while True:
            if body.is_not() and body.arg.is_exists() and not neg:
                neg, body = True, body.arg
            if not ((body.is_exists() if neg else body.is_forall()) and body.arg.is_abs()):
                break
            x = Var("_q%d" % len(xs), body.arg.var_T)
            xs.append(x)
            body = body.arg.subst_bound(x)
        seen: set[tuple[Term, ...]] = set()
        pats: dict[Term, None] = {}
        _subterms(body, pats)

        def key(t: Term) -> int:
            return sum(1 for x in xs if _occurs(t, x))
        trig = [t for t in pats if key(t) and t.is_comb() and not t.is_not()
                and not (t.is_conj() or t.is_disj() or t.is_implies() or _is_iff(t))
                and t.head not in xs
                and not (t.head.is_const() and t.head.name in _ARITH_HEADS)]
        if not trig:  # nothing better than a comparison
            trig = [t for t in pats if key(t) and _numeric(t)]
        trig.sort(key=lambda t: -key(t))

        solved = _solutions(body, xs, pats)

        def fill(inst: dict) -> Iterator[list[Term]]:
            """Terms for the variables without one: what an equation or a bound in ``p``
            says, then the terms of the branch."""
            open_ = [x for x in xs if x not in inst]
            if not open_:
                ts = [inst[x] for x in xs]
                if tuple(ts) not in seen:
                    seen.add(tuple(ts))
                    yield ts
                return
            for x, t in solved:
                if x in open_ and not any(_occurs(t, y) for y in open_):
                    for y in xs:
                        if y in inst:
                            t = _swap(t, y, inst[y])
                    yield from fill({**inst, x: t})
            terms = [t for t in ground if t.get_type() == open_[0].T]
            if not terms or open_[0].T in (NatType, RealType):
                terms = terms + self.default(open_[0].T)
            for t in terms:
                yield from fill({**inst, open_[0]: t})

        def join(k: int, inst: dict) -> Iterator[dict]:
            """Terms that make the patterns from the ``k``-th on occur in the branch."""
            if k == len(trig) or len(inst) == len(xs):
                yield inst
                return
            new = [v for v in xs if v not in inst and _occurs(trig[k], v)]
            found = False
            for t in atoms if new else ():
                got = _match(trig[k], t, xs, dict(inst))
                if got is not None:
                    found = True
                    yield from join(k + 1, got)
            if not found:
                yield from join(k + 1, inst)

        def known(ts: list[Term]) -> int:
            """How many atoms of the instance occur in the branch."""
            count = 0
            for a in tests:
                for x, t in zip(xs, ts):
                    a = _swap(a, x, t)
                count += a in atoms
            return -count
        tests = [t for t in pats if key(t) and t.get_type() == BoolType and not (
            t.is_not() or t.is_conj() or t.is_disj() or t.is_implies() or _is_iff(t))]
        every = chain((ts for inst in join(0, {}) for ts in fill(inst)), fill({}))
        yield from sorted(islice(every, POOL), key=known)
        yield from every

    def default(self, T) -> list[Term]:
        """Terms of a type of which the branch has none, or which arithmetic often needs."""
        if T == NatType:
            return [Nat(0)]
        if T == RealType:
            return [Real(0), Real(1)]
        if T not in self.spare:  # a type has an element: any variable stands for it
            self.spare[T] = self.fresh("a", T)
        return [self.spare[T]]


def _solutions(body: Term, xs: list[Var], subterms) -> list[tuple[Var, Term]]:
    """Terms for the variables ``xs`` that the equations and bounds in ``body`` suggest:
    ``t`` for ``x = t`` and ``x ≤ t``, ``s - t`` for ``s = x + t``, and for a real ``x`` the
    middle of a lower and an upper bound, or one more or less than a bound."""
    out: list[tuple[Var, Term]] = []
    bounds: dict[Var, tuple[list[Term], list[Term]]] = {x: ([], []) for x in xs}
    for p in subterms:
        if not (p.is_equals() or p.is_compares()) or _is_iff(p):
            continue
        for a, b, low in ((p.arg1, p.arg, 1), (p.arg, p.arg1, 0)):
            if a in xs and not _occurs(b, a):
                out.append((a, b))
                if not p.is_equals():
                    if p.is_greater() or p.is_greater_eq():
                        low = 1 - low
                    bounds[a][low].append(b)
            elif p.is_equals() and _numeric(p) and a.is_plus():
                for x, t in (a.args, a.args[::-1]):
                    if x in xs and not _occurs(t, x) and not _occurs(b, x):
                        out.append((x, b - t))
            elif p.is_equals() and _numeric(p) and a.is_minus():
                x, t = a.args
                if x in xs and not _occurs(t, x) and not _occurs(b, x):  # x - t = b
                    out.append((x, b + t))
                if t in xs and not _occurs(x, t) and not _occurs(b, t):  # x - t = b
                    out.append((t, x - b))
    for x, (lows, highs) in bounds.items():
        if x.T == RealType:
            out += [(x, (a + b) / Real(2)) for a in lows for b in highs]
            out += [(x, t + Real(1)) for t in lows] + [(x, t - Real(1)) for t in highs]
        elif x.T == NatType:
            out += [(x, t + Nat(1)) for t in lows]
    return out


#: Heads of terms that are no use as patterns: they match too much.
_ARITH_HEADS = {"plus", "minus", "times", "uminus", "less", "less_eq", "greater", "greater_eq",
                "equals", "real_divide", "power", "IF", "Suc", "abs", "max", "min", "all", "exists",
                "implies", "conj", "disj", "neg"}


def _match(pat: Term, t: Term, xs: list[Var], inst: dict | None = None) -> dict | None:
    """The terms for ``xs`` that make ``pat`` equal to ``t``."""
    inst = {} if inst is None else inst
    if pat in xs:
        if pat.T != t.get_type():
            return None
        if pat in inst:
            return inst if inst[pat] == t else None
        inst[pat] = t
        return inst
    if pat.is_comb() and t.is_comb():
        return inst if _match(pat.fun, t.fun, xs, inst) is not None and \
            _match(pat.arg, t.arg, xs, inst) is not None else None
    return inst if pat == t else None


def _replace_in(eq: ProofTerm, f: ProofTerm) -> ProofTerm:
    """``f`` with the left side of ``eq`` replaced by the right side, also under binders."""
    a, b = eq.prop.args
    z = Var("_blast_z", a.get_type())
    P = Lambda(z, _swap(f.prop, a, z))
    goal = _swap(f.prop, a, b)
    link = ProofTerm.reflexive(P).combination(eq).on_prop(beta_norm_conv())
    return _to(link.equal_elim(_to(f, link.prop.lhs)), goal)


def _swap(t: Term, a: Term, b: Term) -> Term:
    if t == a:
        return b
    if t.is_comb():
        return _swap(t.fun, a, b)(_swap(t.arg, a, b))
    if t.is_abs():
        return Abs(t.var_name, t.var_T, _swap(t.body, a, b))
    return t


# ---------------------------------------------------------------------- entry points

def _direct(goal: Term, facts: list[ProofTerm]) -> ProofTerm | None:
    """One arithmetic or equality step, for a goal that is an atom."""
    for f in facts:
        if f.prop == goal:
            return f
    b = _Branch([f for f in facts if _literal(f.prop)])
    if goal.is_equals() and not _is_iff(goal):
        return b.equation(*goal.args)
    T = _numeric(goal)
    if T is None:
        return None
    attempts = [lambda: _linarith_split(LINARITH[T][0], goal, b.arith.get(T, []))]
    if T == "real":
        attempts.append(lambda: _positive(goal, b.arith.get(T, [])))
        attempts.append(lambda: realarith.prove(goal, b.arith.get(T, [])))
    for f in attempts:
        try:
            pt = _checked(f())
            if pt.prop == goal:
                return pt
        except Exception:
            continue
    return None


def _positive(goal: Term, facts: list[ProofTerm]) -> ProofTerm:
    """``0 < t``, ``0 ≤ t``, ``t > 0`` or ``t ≥ 0`` from the shape of ``t``."""
    t, zero = (goal.arg1, goal.arg) if goal.is_greater() or goal.is_greater_eq() else goal.args[::-1]
    if not zero.is_zero():
        raise BlastFail("not a sign")
    pt = realarith.positivity(t, facts, goal.is_less() or goal.is_greater())
    if pt is None:
        raise BlastFail("no sign")
    return pt if pt.prop == goal else realarith._lin_refute([pt], False, goal)


def _goal(goal: Term, facts: list[ProofTerm], names: set[str], rounds: int, hard: bool,
          split_first: bool) -> ProofTerm:
    tab = _Tableau(rounds, hard, split_first)
    tab.names = names

    def rec(goal: Term, facts: list[ProofTerm]) -> ProofTerm:
        if goal == true:
            return _app("trueI")
        if goal.is_forall() and goal.arg.is_abs():
            x = tab.fresh(goal.arg.var_name, goal.arg.var_T)
            return _to(rec(goal.arg.subst_bound(x), facts).forall_intr(x), goal)
        if goal.is_implies():
            return _imp(goal.arg1, lambda h: rec(goal.arg, _split(facts + [h])))
        if goal.is_conj():
            return _app("conjI", rec(goal.arg1, facts), rec(goal.arg, facts))
        if _is_iff(goal):
            return _app("iffI", *(_imp(a, lambda h: rec(b, _split(facts + [h])))
                                  for a, b in (goal.args, goal.args[::-1])))
        got = _direct(goal, facts)
        if got is not None:
            return got
        known = _decided(goal.arg if goal.is_not() else goal)
        if known is not None and known.prop == goal:
            return known
        if goal.is_not():
            bot = tab.refute(facts + [ProofTerm.assume(goal.arg)])
            return _app("negI", bot.implies_intr(goal.arg))
        if goal == false:
            return tab.refute(facts)
        neg = Not(goal)
        bot = tab.refute(facts + [ProofTerm.assume(neg)])
        pt = _app("falseE", bot, concl=goal)
        return _app("contradiction", pt.implies_intr(neg)) if _uses(bot, neg) else pt
    return rec(goal, _split(facts))


def _split(facts: list[ProofTerm]) -> list[ProofTerm]:
    """The facts with conjunctions taken apart."""
    out: list[ProofTerm] = []
    for f in facts:
        if f.prop.is_conj():
            out += _split([_app("conjD1", f), _app("conjD2", f)])
        else:
            out.append(f)
    return out


def prove(goal: Term, facts: list[ProofTerm], avoid: Iterable[str] = ()) -> ProofTerm:
    """``goal`` from ``facts``; raises :class:`BlastFail` when no proof is found. ``avoid``
    names variables the proof must not use for new ones."""
    norm = _normal(goal)
    pool = []
    for f in facts:
        eq = _normal(f.prop)
        pool.append(f if eq.rhs == f.prop else eq.equal_elim(f))
        if f.prop.is_equals() and eq.rhs != f.prop:
            pool.append(f)  # a set equation is also used as an equation
    names = {v.name for t in [goal] + [f.prop for f in facts] + [h for f in facts for h in f.hyps]
             for v in t.get_vars()} | set(avoid)
    last: Exception = BlastFail("no proof found")
    for hard in (False, True):
        # an instance can make a split needless, and a split an instance: try both orders
        for rounds, split_first in ((r, first) for r in ROUNDS for first in (True, False)
                                    if r > 0 or first):
            try:
                pt = _goal(norm.rhs, pool, set(names), rounds, hard, split_first)
            except (BlastFail, taut.TautFail) as err:
                last = err
                continue
            return pt if norm.rhs == goal else norm.symmetric().equal_elim(pt)
    raise BlastFail(str(last))


@register_resolver("blast")
def _resolve_blast(c, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                   facts: list[ProofTerm]) -> ProofTerm:
    """``by(blast, facts...)``: first-order reasoning with sets and arithmetic, by kernel
    steps (see the module documentation)."""
    try:
        return _checked(prove(claim, list(cited or facts)))
    except Exception as err:
        raise PyProofError(f"{c.loc(st)}: by(blast) found no proof of `{ast.unparse(st.test)}`"
                           f"\n  {err}") from None
