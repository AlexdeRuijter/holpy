"""Equational reasoning in one step: ``congruence``.

``congruence goal`` proves ``goal`` from the previous facts by reflexivity, symmetry,
transitivity, congruence of application and beta conversion:

* a goal ``s = t`` follows from previous equations when the congruence closure of those
  equations puts ``s`` and ``t`` in one class;
* any other goal follows from the last previous fact ``F`` when the closure of the other
  previous facts, all equations, makes ``F`` and ``goal`` equal.

The equations are used as they stand (no instantiation), and not under binders. The macro is
level 1: it expands to those five primitive rules.
"""

from __future__ import annotations

from holpy.kernel.macro import Macro
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Term
from holpy.kernel.theory import register_macro
from holpy.logic.conv import beta_norm_conv

__all__ = ["CongruenceException", "CongruenceMacro", "Closure"]


class CongruenceException(Exception):
    """The goal does not follow from the previous facts by equational reasoning."""


class Closure:
    """Congruence closure of proved equations that can prove the equalities it finds."""

    def __init__(self) -> None:
        self.rep: dict[Term, Term] = {}  # term -> representative of its class
        self.members: dict[Term, list[Term]] = {}  # representative -> its class
        self.users: dict[Term, list[Term]] = {}  # representative -> applications using it
        self.table: dict[tuple[Term, Term], Term] = {}  # (rep of fun, rep of arg) -> application
        # Proof forest: term -> (parent, proof of ``term = parent``, or None for an edge by
        # congruence). Two terms of one class are connected by a unique path, which later
        # merges leave as it is, so :meth:`prove` terminates.
        self.parent: dict[Term, tuple[Term, ProofTerm | None]] = {}
        self.pending: list[tuple[Term, Term, ProofTerm | None]] = []
        self.proved: dict[tuple[Term, Term], ProofTerm] = {}  # results of :meth:`_edge`

    def add_term(self, t: Term) -> None:
        """Make ``t`` and its subterms outside binders known."""
        if t in self.rep:
            return
        if t.is_comb():
            self.add_term(t.fun)
            self.add_term(t.arg)
        self.rep[t] = t
        self.members[t] = [t]
        self.users[t] = []
        if t.is_comb():
            self._enter(t)
            if t.head.is_abs():
                pt = beta_norm_conv().get_proof_term(t)
                self.add_term(pt.rhs)
                self.pending.append((t, pt.rhs, pt))
        self._propagate()

    def add_equation(self, pt: ProofTerm) -> None:
        """Merge the two sides of the equation ``pt`` proves."""
        self.add_term(pt.lhs)
        self.add_term(pt.rhs)
        self.pending.append((pt.lhs, pt.rhs, pt))
        self._propagate()

    def _enter(self, t: Term) -> None:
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
                pt = None if pt is None else pt.symmetric()
            self._link(s, t, pt)
            for m in self.members.pop(a):
                self.rep[m] = b
                self.members[b].append(m)
            for u in self.users.pop(a):
                self._enter(u)

    def _link(self, s: Term, t: Term, pt: ProofTerm | None) -> None:
        """Add the edge ``s -> t`` to the forest, first making ``s`` the root of its tree."""
        cur, new = s, (t, pt)
        while True:
            old = self.parent.get(cur)
            self.parent[cur] = new
            if old is None:
                return
            nxt, q = old
            cur, new = nxt, (cur, None if q is None else q.symmetric())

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
        if pt is not None:
            return pt
        if (u, v) not in self.proved:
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
        cc = Closure()
        for t in terms:
            cc.add_term(t)
        for eq in eqs:
            cc.add_equation(eq)
        return cc
