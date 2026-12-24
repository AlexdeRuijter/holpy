"""Equational reasoning in one step: ``congruence``.

``congruence goal`` proves ``goal`` from the previous facts by reflexivity, symmetry,
transitivity, congruence of application and beta conversion:

* a goal ``s = t`` follows from previous equations when the congruence closure of those
  equations puts ``s`` and ``t`` in one class;
* any other goal follows from the last previous fact ``F`` when the closure of the other
  previous facts, all equations, makes ``F`` and ``goal`` equal.

The equations are used as they stand, without instantiation. Under a binder ``λx. s`` they are
used when they are about a free variable of the type of ``x`` that no hypothesis mentions: from
``f y = g y`` follows ``(λx. f x) = (λx. g x)``. Beta conversion reaches there too. The macro is
level 1: it expands to those rules and ``abstraction``.
"""

from __future__ import annotations

from itertools import count
from typing import Iterable

from holpy.kernel.macro import Macro
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Term, Var
from holpy.kernel.theory import register_macro
from holpy.logic.conv import beta_norm_conv

__all__ = ["CongruenceException", "CongruenceMacro", "Closure"]


class CongruenceException(Exception):
    """The goal does not follow from the previous facts by equational reasoning."""


class Closure:
    """Congruence closure of proved equations that can prove the equalities it finds.

    ``free`` are the variables that may stand for a bound variable: they must not occur in a
    hypothesis of the equations."""

    def __init__(self, free: Iterable[Var] = ()) -> None:
        self.free = list(free)
        # abstraction -> its body at each variable that may stand for the bound one
        self.bodies: dict[Term, list[tuple[Var, Term]]] = {}
        self.rep: dict[Term, Term] = {}  # term -> representative of its class
        self.members: dict[Term, list[Term]] = {}  # representative -> its class
        self.users: dict[Term, list[Term]] = {}  # representative -> applications using it
        # (rep of fun, rep of arg) -> application; (variable, rep of body, None) -> abstraction
        self.table: dict[tuple, Term] = {}
        # Proof forest: term -> (parent, proof of ``term = parent``, or None for an edge by
        # congruence, or the variable at which two abstractions have equal bodies). Two terms
        # of one class are connected by a unique path, which later merges leave as it is, so
        # :meth:`prove` terminates.
        self.parent: dict[Term, tuple[Term, ProofTerm | Var | None]] = {}
        self.pending: list[tuple[Term, Term, ProofTerm | Var | None]] = []
        self.proved: dict[tuple[Term, Term], ProofTerm] = {}  # results of :meth:`_edge`

    def add_term(self, t: Term) -> None:
        """Make ``t`` and its subterms known."""
        if t in self.rep:
            return
        if t.is_comb():
            self.add_term(t.fun)
            self.add_term(t.arg)
        if t.is_abs():
            # A variable of the same name at another type cannot be abstracted over either.
            names = {x.name for x in t.get_vars()}
            new = next(name for name in (f"_bound{i}" for i in count()) if name not in names)
            self.bodies[t] = [(x, t.subst_bound(x)) for x in self.free + [Var(new, t.var_T)]
                              if x.T == t.var_T and x.name not in names]
            for _, body in self.bodies[t]:
                self.add_term(body)
        self.rep[t] = t
        self.members[t] = [t]
        self.users[t] = []
        if t.is_comb():
            self._enter(t)
            if t.head.is_abs():
                pt = beta_norm_conv().get_proof_term(t)
                self.add_term(pt.rhs)
                self.pending.append((t, pt.rhs, pt))
        elif t.is_abs():
            self._enter(t)
        self._propagate()

    def add_equation(self, pt: ProofTerm) -> None:
        """Merge the two sides of the equation ``pt`` proves."""
        self.add_term(pt.lhs)
        self.add_term(pt.rhs)
        self.pending.append((pt.lhs, pt.rhs, pt))
        self._propagate()

    def _enter(self, t: Term) -> None:
        if t.is_abs():
            for x, body in self.bodies[t]:
                b = self.rep[body]
                other = self.table.setdefault((x, b, None), t)
                if other is not t:
                    self.pending.append((t, other, x))
                self.users[b].append(t)
            return
        f, a = self.rep[t.fun], self.rep[t.arg]
        other = self.table.setdefault((f, a), t)
        if other is not t:
            self.pending.append((t, other, None))
        self.users[f].append(t)
        if a is not f:
            self.users[a].append(t)

    def _propagate(self) -> None:
        while self.pending:
            s, t, pt = self.pending.pop(0)
            a, b = self.rep[s], self.rep[t]
            if a == b:
                continue
            if len(self.members[a]) > len(self.members[b]):
                s, t, a, b = t, s, b, a
                pt = pt.symmetric() if isinstance(pt, ProofTerm) else pt
            self._link(s, t, pt)
            for m in self.members.pop(a):
                self.rep[m] = b
                self.members[b].append(m)
            for u in self.users.pop(a):
                self._enter(u)

    def _link(self, s: Term, t: Term, pt: ProofTerm | Var | None) -> None:
        """Add the edge ``s -> t`` to the forest, first making ``s`` the root of its tree."""
        cur, new = s, (t, pt)
        while True:
            old = self.parent.get(cur)
            self.parent[cur] = new
            if old is None:
                return
            nxt, q = old
            cur, new = nxt, (cur, q.symmetric() if isinstance(q, ProofTerm) else q)

    def equal(self, s: Term, t: Term) -> bool:
        return self.rep[s] == self.rep[t]

    def prove(self, s: Term, t: Term) -> ProofTerm:
        """``s = t`` for two terms of one class."""
        if s == t:
            return ProofTerm.reflexive(s)
        above = {s: 0}
        path = [s]
        while path[-1] in self.parent:
            path.append(self.parent[path[-1]][0])
            above[path[-1]] = len(path) - 1
        down = [t]
        while down[-1] not in above:
            down.append(self.parent[down[-1]][0])
        pt = ProofTerm.reflexive(s)
        for u in path[:above[down[-1]]]:
            pt = pt.transitive(self._edge(u))
        for u in reversed(down[:-1]):
            pt = pt.transitive(self._edge(u).symmetric())
        return pt

    def _edge(self, u: Term) -> ProofTerm:
        v, pt = self.parent[u]
        if isinstance(pt, ProofTerm):
            return pt
        if (u, v) in self.proved:
            return self.proved[u, v]
        if pt is not None:  # two abstractions
            a, b = dict(self.bodies[u])[pt], dict(self.bodies[v])[pt]
            self.proved[u, v] = self.prove(a, b).abstraction(pt)
        else:
            self.proved[u, v] = self.prove(u.fun, v.fun).combination(self.prove(u.arg, v.arg))
        return self.proved[u, v]


@register_macro("congruence")
class CongruenceMacro(Macro):
    """``congruence goal``: see the module documentation."""

    def __init__(self) -> None:
        self.level = 1
        self.sig = Term
        self.limit = None

    def get_proof_term(self, goal: Term, pts) -> ProofTerm:
        if goal.is_equals() and all(pt.prop.is_equals() for pt in pts):
            cc = self._closure(pts, goal.lhs, goal.rhs)
            if cc.equal(goal.lhs, goal.rhs):
                return cc.prove(goal.lhs, goal.rhs)
        if not pts or not all(pt.prop.is_equals() for pt in pts[:-1]):
            raise CongruenceException(f"congruence: no equational proof of {goal}")
        fact = pts[-1]
        cc = self._closure(pts[:-1], fact.prop, goal)
        if not cc.equal(fact.prop, goal):
            raise CongruenceException(
                f"congruence: the equations do not take {fact.prop} to {goal}")
        return cc.prove(fact.prop, goal).equal_elim(fact)

    @staticmethod
    def _closure(eqs, *terms: Term) -> Closure:
        fixed = {x for eq in eqs for h in eq.hyps for x in h.get_vars()}
        cc = Closure(dict.fromkeys(x for eq in eqs for x in eq.prop.get_vars() if x not in fixed))
        for t in terms:
            cc.add_term(t)
        for eq in eqs:
            cc.add_equation(eq)
        return cc
