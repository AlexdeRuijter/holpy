"""``limit(E for n in nat) == l``, ``sup(f(x) for x in A) == s``, ``inf(...) == s``.

A limit, a supremum or an infimum may not exist, so none of them is a value: the notation
is one piece, ``<aggregate>(...) == l``, and compiles to the *relation* a theory registered
for the type of the expression (``has_limit``, ``eseq_tendsto``, ``has_sup``, ...). Used
anywhere else the aggregate is an error that says to name it first, ``given(limit(...) ==
l)``, and then use ``l``. ``!=`` and ``l == limit(...)`` are refused.

A registration must name the relation's uniqueness theorem (``has_limit f x ⟶ has_limit f
y ⟶ x = y``), because ``== l`` presumes one limit: it is refused without one, and one type
has one relation (a second registration for it is an error). The uniqueness theorem has to
exist where the notation is read (a library theorem, or a theorem of the module compiled
before it).

``sup`` and ``inf`` over a type with no registered relation keep their old meaning, the
value aggregate registered with ``register_aggregate(name, "set", const)``.
"""

from __future__ import annotations

import ast

from holpy.kernel import theory
from holpy.kernel.term import Lambda, Term
from holpy.kernel.type import NatType
from holpy.pyproof.errors import PyProofError
from holpy.pyproof.registries import RELATIONS
from holpy.pyproof.sets import elem_type

KINDS = ("limit", "sup", "inf")


def spelled(e: ast.expr) -> str:
    """``limit(u(n) for n in nat)`` as written (``ast.unparse`` doubles the brackets)."""
    if isinstance(e, ast.Call) and len(e.args) == 1 and isinstance(e.args[0], ast.GeneratorExp):
        inner = ast.unparse(e.args[0])
        return f"{ast.unparse(e.func)}({inner[1:-1] if inner.startswith('(') else inner})"
    return ast.unparse(e)


class _Limits:
    """Mixin of the term reader."""

    def is_relation_call(self, e: ast.expr) -> bool:
        """``limit(...)``, ``sup(...)`` or ``inf(...)`` over one generator, not shadowed."""
        return (isinstance(e, ast.Call) and isinstance(e.func, ast.Name) and e.func.id in KINDS
                and e.func.id not in self.vars  # type: ignore[attr-defined]
                and len(e.args) == 1 and not e.keywords
                and isinstance(e.args[0], ast.GeneratorExp))

    def relation_parts(self, e: ast.Call) -> tuple[Term, str, str] | None:
        """The function or set the relation takes, its type and the aggregate's name;
        ``None`` for ``sup``/``inf`` over a type nothing is registered for."""
        kind = e.func.id  # type: ignore[attr-defined]
        gen = e.args[0]
        assert isinstance(gen, ast.GeneratorExp)
        loc = self.loc(e)  # type: ignore[attr-defined]
        if kind == "limit":
            g = gen.generators[0]
            if (len(gen.generators) != 1 or g.ifs or g.is_async or not isinstance(g.target, ast.Name)
                    or not (isinstance(g.iter, ast.Name) and g.iter.id == "nat")):
                raise PyProofError(f"{loc}: limit takes one generator over nat, a limit of a "
                                   "sequence: `limit(u(n) for n in nat) == l` (limits at a "
                                   "point are not available yet)")
            n = self.variable(g.target, g.target.id, NatType)  # type: ignore[attr-defined]
            body = self.with_vars([n], gen.elt)  # type: ignore[attr-defined]
            return Lambda(n, body), str(body.get_type()), kind
        if len(gen.generators) < 1 or gen.generators[0].is_async:
            return None
        try:
            sub = ast.SetComp(elt=gen.elt, generators=gen.generators)
            ast.copy_location(sub, e)
            image = self.set_comprehension(sub)  # type: ignore[attr-defined]
        except PyProofError:
            return None
        T = elem_type(image.get_type())
        if T is None or (kind, str(T)) not in RELATIONS:
            return None
        return image, str(T), kind

    def relation_term(self, e: ast.Call, parts: tuple[Term, str, str], value: Term) -> Term:
        arg, typ, kind = parts
        reg = RELATIONS.get((kind, typ))
        if reg is None:
            known = sorted(t for k, t in RELATIONS if k == kind)
            raise PyProofError(
                f"{self.loc(e)}: no {kind} is registered for values of type {typ} "  # type: ignore[attr-defined]
                f"(registered: {', '.join(known) or 'none'}); register the relation with "
                f"register_{kind}({typ!r}, <relation>, <uniqueness theorem>), or state it "
                "with the relation's name")
        rel, unique = reg
        if not theory.thy.has_theorem(unique):
            raise PyProofError(
                f"{self.loc(e)}: {kind} for {typ} is registered with the uniqueness theorem "
                f"{unique!r}, which this theory does not have; load the theory that proves it "
                "or prove it earlier in the module")
        return self.const_app(e, rel, [arg, value])  # type: ignore[attr-defined]

    def relation_compare(self, e: ast.Compare) -> Term | None:
        """``limit(...) == l`` as a relation; ``None`` if neither side is one."""
        left, right = e.left, e.comparators[0]
        lrel = self.is_relation_call(left)
        rrel = self.is_relation_call(right)
        if not (lrel or rrel):
            return None
        pl = self.relation_parts(left) if lrel else None  # type: ignore[arg-type]
        pr = self.relation_parts(right) if rrel else None  # type: ignore[arg-type]
        if pl is None and pr is None:
            return None  # a sup/inf with no registered relation: the old value aggregate
        which = left if pl is not None else right
        name = which.func.id  # type: ignore[attr-defined]
        shown = spelled(which)
        if lrel and rrel and pl is not None and pr is not None:
            raise PyProofError(f"{self.loc(e)}: `{spelled(left)} == {spelled(right)}` has a {name} on both sides; "
                               f"name one first: given({shown} == l), then compare with l")
        if isinstance(e.ops[0], ast.NotEq):
            raise PyProofError(f"{self.loc(e)}: `!=` with a {name} is refused: it would mean "
                               f"\"does not tend to\", not \"the {name} differs\"; write "
                               f"`not ({shown} == l)`")
        if pl is None:
            raise PyProofError(f"{self.loc(e)}: write the {name} on the left, `{shown} == "
                               f"{ast.unparse(left)}`, the relation reads `{name}(...) == l`")
        value = self.term(right)  # type: ignore[attr-defined]
        return self.relation_term(which, pl, value)  # type: ignore[arg-type]

    def reject_relation_value(self, e: ast.Call) -> None:
        """A ``limit(...)``/registered ``sup(...)`` that is not directly under ``== l``."""
        if not self.is_relation_call(e):
            return
        parts = self.relation_parts(e)
        if parts is None:
            return
        name = e.func.id  # type: ignore[attr-defined]
        raise PyProofError(
            f"{self.loc(e)}: `{spelled(e)}` is not a value: a {name} may not exist, so it "
            f"is only written directly under `== l`. Name it first, `given({spelled(e)} "
            "== l)` (or assert it), and use `l`.")
