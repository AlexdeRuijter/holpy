"""A propositional prover for ``by(auto)``: classical tableau over the facts in scope.

Atoms are the subterms that are not built from the connectives ``¬ ∧ ∨ ⟶ ⟷`` (``=`` on
``bool`` counts as ``⟷``), ``true`` and ``false``. The prover refutes the facts together
with the negated claim: it decomposes facts, closes a branch on ``A`` and ``¬A`` (or on
``false``), and splits branches on disjunctions, implications and iffs. Equations between
non-boolean terms in a branch are used once to substitute into the other literals, so that
``x = y`` with ``x ≤ x`` refutes ``¬(x ≤ y)``.

Every step is a kernel ProofTerm built from ``logic_base`` rules (``classical``, ``disjE``,
``negE``, ``negI``, ``falseE``, ``conjI``/``conjD1``/``conjD2``, ``disjI1``/``disjI2``,
``iffI``) and primitive rules, so the prover is not trusted. The search is bounded by
:data:`MAX_BRANCHES` and, in ``by(auto)``, by :mod:`.work`; it fails rather than running long.
"""

from __future__ import annotations

from copy import copy
from typing import AbstractSet

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import BoolType, Inst, Lambda, Not, Term, Var, false, true
from holpy.logic import logic
from holpy.logic.conv import beta_norm_conv
from holpy.pyproof.work import spend_on

#: Most branches one call explores before it gives up.
MAX_BRANCHES = 256


class TautFail(Exception):
    """The facts do not refute within the bound (or are not refutable propositionally)."""


def _app(name: str, *pts: ProofTerm, concl: Term | None = None) -> ProofTerm:
    return logic.apply_theorem(name, *pts, concl=concl) if concl is not None \
        else logic.apply_theorem(name, *pts)


def _is_iff(t: Term) -> bool:
    return t.is_equals() and t.arg1.get_type() == BoolType


def _imp(A: Term, f) -> ProofTerm:
    return f(ProofTerm.assume(A)).implies_intr(A)


def _neg_intro(A: Term, f) -> ProofTerm:
    """``¬A`` from ``f(h: A)``, a proof of ``false``."""
    return _app("negI", _imp(A, f))


def _contra(neg: ProofTerm, pos: ProofTerm) -> ProofTerm:
    """``false`` from ``¬A`` and ``A``."""
    return _app("negE", neg, pos)


def _cases(A: Term, pos, neg) -> ProofTerm:
    """``false`` by cases on ``A``: ``pos(h: A)`` and ``neg(h: ¬A)`` both prove ``false``."""
    return _app("disjE", _classical(A), _imp(A, pos), _imp(Not(A), neg), concl=false)


def _classical(A: Term) -> ProofTerm:
    return logic.apply_theorem("classical", inst=Inst(A=A))


def _iff_from(A: Term, B: Term, ab, ba) -> ProofTerm:
    """``A ⟷ B`` from ``ab(h: A) ⊢ B`` and ``ba(h: B) ⊢ A``."""
    return _app("iffI", _imp(A, ab), _imp(B, ba))


def _replace(t: Term, old: Term, new: Term) -> Term:
    """``t`` with every occurrence of the closed term ``old`` replaced by ``new``."""
    if t == old:
        return new
    if t.is_comb():
        return _replace(t.fun, old, new)(_replace(t.arg, old, new))
    return t


def _occurs(t: Term, s: Term) -> bool:
    if t == s:
        return True
    return t.is_comb() and (_occurs(t.fun, s) or _occurs(t.arg, s))


def _rewrite(e: ProofTerm, pt: ProofTerm) -> ProofTerm:
    """``pt: P[b]`` rewritten with ``e: b = a`` to ``P[a]`` (first-order positions only)."""
    b = e.prop.lhs
    z = Var("_taut_z", b.get_type())
    P = Lambda(z, _replace(pt.prop, b, z))
    eq = ProofTerm.reflexive(P).combination(e).on_prop(beta_norm_conv())  # P[b] = P[a]
    return eq.equal_elim(pt)


#: Rewrites made: an equation and the literal it was used on.
_Pairs = AbstractSet[tuple[Term, Term]]


class _Tableau:
    def __init__(self) -> None:
        self.branches = 0

    def refute(self, facts: list[ProofTerm], done: _Pairs = frozenset()) -> ProofTerm:
        """``false`` from ``facts`` (each a ProofTerm, possibly with hypotheses). ``done``: the
        rewrites made before the last split, whose results are among the facts."""
        self.branches += 1
        if self.branches > MAX_BRANCHES:
            raise TautFail("branch bound reached")
        pool: list[ProofTerm] = []
        props: dict[Term, ProofTerm] = {}
        todo = list(facts)
        splits: list[ProofTerm] = []
        eqs: list[ProofTerm] = []
        now = set(done)

        def add(f: ProofTerm) -> ProofTerm | None:
            p = f.prop
            if p in props:
                return None
            spend_on([f])
            props[p] = f
            pool.append(f)
            if p == false:
                return f
            if p.is_not() and p.arg == true:
                return _contra(f, _app("trueI"))
            if p.is_not() and p.arg.is_equals() and p.arg.lhs == p.arg.rhs:  # ¬(a = a)
                return _contra(f, ProofTerm.reflexive(p.arg.lhs))
            neg = Not(p)
            if neg in props:
                return _contra(props[neg], f)
            if p.is_not() and p.arg in props:
                return _contra(f, props[p.arg])
            todo.append(f)
            if p.is_equals() and not _is_iff(p) and p.lhs != p.rhs:  # also as b = a
                return add(f.symmetric())
            return None

        while True:
            while todo:
                f = todo.pop(0)
                if f.prop not in props:
                    got = add(f)
                    if got is not None:
                        return got
                    continue
                got = self.expand(f, add, splits, eqs)
                if got is not None:
                    return got
            got = self.substitute(pool, eqs, add, now)
            if got is not None:
                return got
            if not todo:
                break
        for f in splits:
            got = self.split(f, pool, now)
            if got is not None:
                return got
        raise TautFail("open branch")

    def expand(self, f: ProofTerm, add, splits: list[ProofTerm], eqs: list[ProofTerm]):
        """Non-branching decomposition of ``f``; branching facts go to ``splits``."""
        p = f.prop
        if p.is_conj():
            return add(_app("conjD1", f)) or add(_app("conjD2", f))
        if p.is_not():
            q = p.arg
            if q.is_not():  # ¬¬A gives A
                return add(self.dneg(f))
            if q.is_disj():  # ¬(A ∨ B) gives ¬A, ¬B
                A, B = q.arg1, q.arg
                return add(_neg_intro(A, lambda h: _contra(f, _app("disjI1", h, concl=q)))) \
                    or add(_neg_intro(B, lambda h: _contra(f, _app("disjI2", h, concl=q))))
            if q.is_implies():  # ¬(A ⟶ B) gives A, ¬B
                A, B = q.arg1, q.arg
                a = self.by_contra(A, lambda na: _contra(f, _imp(A, lambda h: _app(
                    "falseE", _contra(na, h), concl=B))))
                nb = _neg_intro(B, lambda h: _contra(f, _imp(A, lambda _: h)))
                return add(a) or add(nb)
            if q.is_conj() or _is_iff(q):
                splits.append(f)
            return None
        if p.is_disj() or p.is_implies() or _is_iff(p):
            splits.append(f)
            return None
        if p.is_equals() and p.lhs != p.rhs:
            eqs.append(f)
        return None

    def dneg(self, f: ProofTerm) -> ProofTerm:
        """``A`` from ``¬¬A``."""
        A = f.prop.arg.arg
        return self.by_contra(A, lambda na: _contra(f, na))

    def by_contra(self, A: Term, f) -> ProofTerm:
        """``A`` from ``f(h: ¬A)``, a proof of ``false``."""
        em = _classical(A)
        return _app("disjE", em, _imp(A, lambda h: h),
                    _imp(Not(A), lambda h: _app("falseE", f(h), concl=A)), concl=A)

    def substitute(self, pool: list[ProofTerm], eqs: list[ProofTerm], add,
                   done: set[tuple[Term, Term]]):
        """Each equation ``a = b`` once, both ways: rewrite the literals (not the other
        equations) that contain a side. One pass per equation, so it terminates."""
        while eqs:
            e = eqs.pop(0)
            for d in (e, e.symmetric()):
                b = d.prop.lhs
                grows = _occurs(d.prop.rhs, b)  # n = n / m * m + n % m: once in a literal
                for f in list(pool):
                    if f.prop.is_equals() and not _is_iff(f.prop):
                        continue  # only literals, not equations: keeps the closure finite
                    if (d.prop, f.prop) not in done and _occurs(f.prop, b) \
                            and not (grows and _occurs(f.prop, d.prop.rhs)):
                        done.add((d.prop, f.prop))
                        spend_on([f] * 10)  # a rewrite costs that much more than a new fact
                        try:
                            g = _rewrite(d, f)
                        except Exception:  # a binder or type mismatch: skip
                            continue
                        got = add(g)
                        if got is not None:
                            return got
        return None

    def split(self, f: ProofTerm, pool: list[ProofTerm], done: _Pairs) -> ProofTerm | None:
        p = f.prop

        def refute(facts: list[ProofTerm]) -> ProofTerm:
            return self.refute(facts, done)
        rest = [g for g in pool if g is not f]
        if p.is_disj():
            A, B = p.arg1, p.arg
            return _app("disjE", f, _imp(A, lambda h: refute(rest + [h])),
                        _imp(B, lambda h: refute(rest + [h])), concl=false)
        if p.is_implies():
            A = p.arg1
            return _cases(A, lambda h: refute(rest + [f.implies_elim(h)]),
                          lambda h: refute(rest + [h]))
        if _is_iff(p):
            A, B = p.arg1, p.arg
            return _cases(A, lambda h: refute(rest + [h, f.equal_elim(h)]),
                          lambda h: refute(rest + [h, _neg_intro(B, lambda b: _contra(
                              h, f.symmetric().equal_elim(b)))]))
        q = p.arg  # ¬(A ∧ B) or ¬(A ⟷ B)
        A, B = q.arg1, q.arg
        if q.is_conj():
            return _cases(A, lambda h: refute(rest + [h, _neg_intro(
                B, lambda b: _contra(f, _app("conjI", h, b)))]),
                lambda h: refute(rest + [h]))
        # ¬(A ⟷ B): A and ¬B, or ¬A and B
        def pos(h):
            nb = _neg_intro(B, lambda b: _contra(f, _iff_from(A, B, lambda _: b, lambda _: h)))
            return refute(rest + [h, nb])

        def neg(h):
            b = self.by_contra(B, lambda nb: _contra(f, _iff_from(
                A, B, lambda a: _app("falseE", _contra(h, a), concl=B),
                lambda bb: _app("falseE", _contra(nb, bb), concl=A))))
            return refute(rest + [h, b])
        return _cases(A, pos, neg)


def prove(claim: Term, facts: list[ProofTerm]) -> ProofTerm:
    """``claim`` from ``facts`` by propositional reasoning (with ground equations).

    Raises :class:`TautFail` when no proof is found within the bound."""
    tab = _Tableau()
    neg = Not(claim)
    refutation = tab.refute(list(facts) + [ProofTerm.assume(neg)])
    em = _classical(claim)
    return _app("disjE", em, _imp(claim, lambda h: h),
                _imp(neg, lambda _: _app("falseE", refutation, concl=claim)), concl=claim) \
        if neg in refutation.hyps else _app("falseE", refutation, concl=claim)


# --- lemma instances for by(auto, L.a, L.b) -------------------------------------------

#: Most instances of one lemma that ``by(auto, L.x)`` adds as facts.
MAX_INSTANCES = 16
#: Most ground terms tried for a lemma variable that no atom of the lemma fixes.
MAX_FILL = 8

def _atoms(t: Term, out: list[Term]) -> None:
    """The propositional atoms of ``t`` (under ∀ the body, with the bound variable open)."""
    if t.is_forall() and t.arg.is_abs():
        return
    if t.is_not():
        _atoms(t.arg, out)
    elif t.is_conj() or t.is_disj() or t.is_implies() or _is_iff(t):
        _atoms(t.arg1, out)
        _atoms(t.arg, out)
    elif t not in out and t not in (true, false):
        out.append(t)


def _ground_subterms(t: Term, out: list[Term]) -> None:
    if t.is_abs() or t.is_open():
        return
    if t not in out:
        out.append(t)
    if t.is_comb():
        _ground_subterms(t.fun, out)
        _ground_subterms(t.arg, out)


def instances(lemma: ProofTerm, claim: Term, facts: list[ProofTerm]) -> list[ProofTerm]:
    """Instances of ``lemma`` (a theorem with schematic variables) for ``claim`` and
    ``facts``: each atom of the lemma is matched against the atoms of the claim and the
    facts; variables no atom fixes are filled with ground terms of the claim of their type.
    Bounded by :data:`MAX_INSTANCES`."""
    from holpy.logic import matcher

    svars = lemma.prop.get_svars()
    if not svars:
        return [lemma]
    pats: list[Term] = []
    _atoms(lemma.prop, pats)
    pats = [p for p in pats if p.get_svars()]
    targets: list[Term] = []
    for t in [claim] + [f.prop for f in facts]:
        _atoms(t, targets)
    ground: list[Term] = []
    for t in [claim] + targets:
        _ground_subterms(t, ground)

    found: list[Inst] = []

    def extend(k: int, inst: Inst) -> None:
        if len(found) >= MAX_INSTANCES:
            return
        if k == len(pats):
            found.append(inst)
            return
        progressed = False
        for t in targets:
            try:
                new = matcher.first_order_match(pats[k], t, inst=copy(inst))
            except matcher.MatchException:
                continue
            progressed = True
            extend(k + 1, new)
        if not progressed:  # this atom need not occur: leave its variables to filling
            extend(k + 1, inst)

    extend(0, Inst())
    out: list[ProofTerm] = []
    seen: set = set()
    for inst in found:
        for full in _fill(svars, inst, ground):
            try:
                pt = lemma.subst_type(full.tyinst) if full.tyinst else lemma
                pt = pt.substitution(full)
            except Exception:  # an instance the kernel refuses is simply not used
                continue
            if pt.prop.get_svars() or pt.prop in seen:
                continue
            seen.add(pt.prop)
            out.append(pt)
            if len(out) >= MAX_INSTANCES:
                return out
    return out


def _fill(svars: list, inst: Inst, ground: list[Term]):
    """Completions of ``inst`` that give each unassigned variable a ground term."""
    from holpy.logic import matcher

    open_ = [v for v in svars if v.name not in inst]
    if not open_:
        yield inst
        return
    v, n = open_[0], 0
    for t in ground:
        try:
            new = matcher.first_order_match(v, t, inst=copy(inst))
        except matcher.MatchException:
            continue
        n += 1
        if n > MAX_FILL:
            return
        yield from _fill(svars, new, ground)
