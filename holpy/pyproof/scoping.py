"""What a finished block leaves behind: the names of its facts, and the parts of conjunctions.

A name bound inside ``if``/``for``/``choose`` stays usable after the block, as in Python. What
it names there is the fact with the block's assumptions in front: after ``for x in nat:``,
``if P(x):``, ``a: Q(x) = ...`` the name ``a`` is ``∀x. P x ⟶ Q x``. Such a fact is only used
when it is cited; the search and the solvers see what they always saw, the last claim of a
block (every claim, for a ``for`` block). A name that is only kept this way is *weak*: a
variable, a value or a fact bound later under the same name replaces it, and it never
replaces a fact named outside the block or hides a theorem or constant.
"""

from __future__ import annotations

import ast
from typing import Any

from holpy.kernel import theory
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Term
from holpy.logic import logic
from holpy.pyproof.classes import function_stub
from holpy.pyproof.discharge import _fresh
from holpy.pyproof.errors import PyProofError
from holpy.pyproof.registries import RESOLVERS, UNITS


def conjuncts(pt: ProofTerm) -> list[ProofTerm]:
    """``A ∧ B ∧ C`` as the facts ``A``, ``B``, ``C``."""
    if not pt.prop.is_conj():
        return [pt]
    return [q for lem in ("conjD1", "conjD2") for q in conjuncts(logic.apply_theorem(lem, pt))]


def _ends_in_conj(t: Term) -> bool:
    while True:
        if t.is_forall() and t.arg.is_abs():
            t = t.arg.body
        elif t.is_implies():
            t = t.arg
        else:
            return t.is_conj()


def conj_parts(pt: ProofTerm) -> list[ProofTerm]:
    """The parts of a fact that states a conjunction, also under ∀ and conditions:
    ``∀x. P x ⟶ A x ∧ B x`` gives ``∀x. P x ⟶ A x`` and ``∀x. P x ⟶ B x``."""
    if not _ends_in_conj(pt.prop):
        return []
    opened: list[tuple[str, Any]] = []
    while not pt.prop.is_conj():
        if pt.prop.is_forall():
            v0 = pt.prop.arg.dest_abs(None)[0]
            v = _fresh(v0.name, v0.T, [pt])
            pt = pt.forall_elim(v)
            opened.append(("all", v))
        else:
            A = pt.prop.arg1
            pt = pt.implies_elim(ProofTerm.assume(A))
            opened.append(("if", A))
    out = []
    for part in conjuncts(pt):
        for kind, x in reversed(opened):
            part = part.forall_intr(x) if kind == "all" else part.implies_intr(x)
        out.append(part)
    return out


def split_facts(facts: list[ProofTerm]) -> list[ProofTerm]:
    """The parts of the conjunctions among ``facts`` that are not themselves in ``facts``."""
    seen = {f.prop for f in facts}
    out = []
    for f in facts:
        for p in conj_parts(f):
            if p.prop not in seen:
                seen.add(p.prop)
                out.append(p)
    return out


class _Scoping:
    """Mixin of the compiler: names after a block, and ``a, b = h``."""

    names: dict[str, ProofTerm]
    vars: dict[str, Any]
    locals: dict[str, Any]
    weak: dict[str, ProofTerm]  # names kept from a finished block -> the fact they were kept for
    lost: dict[str, str]  # names a finished block could not keep -> why

    def is_weak(self, name: str) -> bool:
        return name in self.weak and self.weak[name] is self.names.get(name)

    def keep(self, name: str, pt: ProofTerm) -> None:
        """Keep ``name`` after its block, for the fact ``pt``, unless it means something else."""
        if name == "_" or name.startswith("<"):
            return
        if name in self.vars or name in self.locals or (
                name in self.names and not self.is_weak(name)):
            return
        if (name in RESOLVERS or self._is_theorem(name)  # type: ignore[attr-defined]
                or theory.thy.has_term_sig(name) or function_stub(name) is not None
                or any(name == unit for unit, _ in UNITS.values())):
            self.lost[name] = ("a block that has ended bound it, and it is not kept after the "
                               "block because it is also the name of a theorem, a constant or "
                               "a tactic; give the fact another name")
            return
        self.names[name] = self.weak[name] = pt

    def forget_weak(self, *names: str) -> None:
        """These names are bound to something new: a name kept from a block gives way."""
        for n in names:
            if self.is_weak(n):
                del self.names[n]

    # --- a, b = h ----------------------------------------------------------------------

    def is_unpacking(self, st: ast.stmt) -> bool:
        """``a, b = h`` for a reason ``h`` that states a fact."""
        return (isinstance(st, ast.Assign) and len(st.targets) == 1
                and isinstance(st.targets[0], ast.Tuple) and len(st.targets[0].elts) > 1
                and all(isinstance(t, ast.Name) for t in st.targets[0].elts)
                and self.states_fact(st.value))  # type: ignore[attr-defined]

    def unpack(self, st: ast.Assign, facts: list[ProofTerm]) -> list[ProofTerm]:
        """The parts of the conjunction ``h``, named; the last name takes what is left."""
        target = st.targets[0]
        assert isinstance(target, ast.Tuple)
        names = [t.id for t in target.elts if isinstance(t, ast.Name)]
        before = dict(self.names)
        try:
            rest = self.stated_fact(st, st.value, facts)  # type: ignore[attr-defined]
        finally:
            self.drop_hidden(before)  # type: ignore[attr-defined]
        whole, parts = rest.prop, []
        for k in range(len(names) - 1):
            if not rest.prop.is_conj():
                where = f"{self.loc(st)}: `{ast.unparse(st)}`"  # type: ignore[attr-defined]
                if whole.is_exists():
                    raise PyProofError(f"{where}\n  {whole} is existential: `{names[0]}, "
                                       f"{names[1]} = choose({ast.unparse(st.value)})` gives a "
                                       "value and the fact about it")
                raise PyProofError(f"{where}\n  this binds {len(names)} names to the parts of a "
                                   f"conjunction, but {whole} has "
                                   + (f"{k + 1} parts" if k else "no parts"))
            parts.append(logic.apply_theorem("conjD1", rest))
            rest = logic.apply_theorem("conjD2", rest)
        parts.append(rest)
        for n, pt in zip(names, parts):
            if n != "_":
                self.names[n] = pt
        return parts
