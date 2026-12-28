"""Local names for values: ``gap = abs(x - y) / 2`` and ``def near(n): return ...``.

An assignment whose right side is a value of the logic (not a reason) names that value
until the end of its block::

    gap = abs(x - y) / 2

    def near(n):                      # or: near = lambda n: abs(f(n) - x) < gap
        return abs(f(n) - x) < gap

    k: near(N1 + N2) = auto

The name is only an abbreviation: reading it gives the value itself, a call of a local
function gives its body at the arguments, and the compiled proof never mentions either.
It proves nothing, so a local name for a proposition is a statement, not a fact.
"""

from __future__ import annotations

import ast
from typing import Any, NamedTuple

from holpy.kernel import theory
from holpy.kernel.term import Lambda, Term, Var
from holpy.pyproof import casts
from holpy.pyproof.classes import function_stub
from holpy.pyproof.errors import PyProofError
from holpy.pyproof.registries import AGGREGATES, RESOLVERS, UNITS

#: Calls that build a value although their head is no constant of the theory.
_VALUE_CALLS = {"all", "any", "implies", "eventually", "greater", "greater_eq", "set", "IF",
                "The", "real", "rat", "int", "nat"}


class LocalValue(NamedTuple):
    term: Term
    sort: Any  # SortInst | None
    env: dict[str, Var]  # the variables in the term, as they were when it was named


class _Locals:
    """Mixin of the compiler: names bound to values (``locals``)."""

    locals: dict[str, LocalValue]
    vars: dict[str, Any]
    names: dict[str, Any]

    def is_local(self, name: str) -> bool:
        """A variable bound later (``for gap in real``) hides the local name."""
        return name in self.locals and name not in self.vars

    # --- defining ----------------------------------------------------------------------

    def is_value(self, v: ast.expr) -> bool:
        """Is ``v`` a value of the logic, as opposed to a reason (``L.lemma(h)``, ``auto``)?"""
        if isinstance(v, (ast.Lambda, ast.BinOp, ast.UnaryOp, ast.Compare, ast.BoolOp,
                          ast.IfExp, ast.Set, ast.SetComp, ast.Subscript)):
            return True
        if isinstance(v, ast.Constant):
            return isinstance(v.value, int)
        if isinstance(v, ast.Name):
            return (v.id in self.vars or v.id in self.locals
                    or (self._is_constant(v.id) and v.id not in RESOLVERS))
        if isinstance(v, ast.Call):
            f = v.func
            if isinstance(f, ast.Attribute):  # a method of a sorted value, not `L.x(...)`
                return isinstance(f.value, ast.Name) and self.is_value(f.value)
            if not isinstance(f, ast.Name):
                return self.is_value(f)
            if f.id in self.vars or f.id in self.locals:
                return True
            if (f.id in self.names or self.is_self_call(v) or f.id in RESOLVERS  # type: ignore[attr-defined]
                    or self.is_chain_call(v)):  # type: ignore[attr-defined]
                return False
            return (self._is_constant(f.id) or f.id in _VALUE_CALLS
                    or any(k[0] == f.id for k in AGGREGATES)) and not self._is_theorem(f.id)  # type: ignore[attr-defined]
        return False

    def _is_constant(self, name: str) -> bool:
        from holpy.pyproof.terms import keyword_const  # circular at import time
        return (name not in self.names and not self._is_theorem(name)  # type: ignore[attr-defined]
                and (theory.thy.has_term_sig(keyword_const(name))
                     or any(name == unit for unit, _ in UNITS.values())
                     or function_stub(name) is not None))

    def is_local_def(self, st: ast.stmt) -> bool:
        return isinstance(st, ast.FunctionDef) or (
            isinstance(st, ast.Assign) and len(st.targets) == 1
            and isinstance(st.targets[0], ast.Name) and self.is_value(st.value))

    def define_local(self, st: ast.stmt) -> None:
        """``name = value`` or ``def name(x): return value``."""
        if isinstance(st, ast.FunctionDef):
            name = st.name
        else:
            assert isinstance(st, ast.Assign) and isinstance(st.targets[0], ast.Name)
            name = st.targets[0].id
        self.forget_weak(name)  # type: ignore[attr-defined]
        kind = ("a variable" if name in self.vars else "a local name" if name in self.locals
                else "a fact" if name in self.names else None)
        if kind is not None:
            raise PyProofError(f"{self.loc(st)}: `{name}` is already {kind} here; a name keeps "  # type: ignore[attr-defined]
                               "its meaning in a proof, so pick another one")
        if isinstance(st, ast.FunctionDef):
            term, sort = self._local_function(st), None
        else:
            term, sort = self.read(st.value)  # type: ignore[attr-defined]
        term = self.no_open_empty(term, st)  # type: ignore[attr-defined]
        env = {v.name: self.vars[v.name] for v in term.get_vars() if v.name in self.vars}
        self.locals[name] = LocalValue(term, sort, env)

    def _local_function(self, st: ast.FunctionDef) -> Term:
        a = st.args
        body = [s for s in st.body if not (isinstance(s, ast.Expr)
                                           and isinstance(s.value, ast.Constant)
                                           and isinstance(s.value.value, str))]
        if (len(body) != 1 or not isinstance(body[0], ast.Return) or body[0].value is None
                or st.decorator_list or a.defaults or a.kwonlyargs or a.posonlyargs or a.vararg
                or a.kwarg or not a.args):
            raise PyProofError(f"{self.loc(st)}: a function inside a proof names a formula: "  # type: ignore[attr-defined]
                               f"`def {st.name}(x): return <value>`, with plain parameters and "
                               "nothing but the return")
        value = body[0].value
        vs: list[Var] = []
        for p in a.args:
            T = (self.ann_type(p.annotation, p.arg) if p.annotation is not None  # type: ignore[attr-defined]
                 else self.infer_param(p.arg, value, vs))  # type: ignore[attr-defined]
            if T is None:
                raise PyProofError(f"{self.loc(p)}: cannot infer the type of `{p.arg}` from the "  # type: ignore[attr-defined]
                                   f"body of `{st.name}`; annotate it, `{p.arg}: nat`")
            vs.append(Var(p.arg, T))
        return Lambda(*vs, self.with_vars(vs, value))  # type: ignore[attr-defined]

    # --- reading -----------------------------------------------------------------------

    def local_value(self, e: ast.expr, name: str) -> LocalValue:
        val = self.locals[name]
        for n, v in val.env.items():
            if self.vars.get(n) is not v:  # `all(near(x) for x in nat)`, near about another x
                raise PyProofError(f"{self.loc(e)}: `{name}` was defined with another `{n}` than "  # type: ignore[attr-defined]
                                   f"the `{n}` bound here; rename one of the two")
        return val

    def local_call(self, e: ast.Call, name: str) -> Term:
        """``near(t)``: the body of the local function at ``t``."""
        t = self.local_value(e, name).term
        if e.keywords:
            raise PyProofError(f"{self.loc(e)}: `{ast.unparse(e)}`: give the arguments of "  # type: ignore[attr-defined]
                               f"`{name}` by position")
        for a in e.args:
            T = t.get_type()
            if not T.is_fun():
                raise PyProofError(f"{self.loc(e)}: `{ast.unparse(e)}`: `{name}` takes fewer "  # type: ignore[attr-defined]
                                   f"arguments; it stands for {self.locals[name].term}")
            dom = T.domain_type()
            x = self.term_at(a, dom)  # type: ignore[attr-defined]
            if casts.can_cast(x.get_type(), dom):
                x = self.coerced(a, dom) or x  # type: ignore[attr-defined]
            if x.get_type() != dom:
                raise PyProofError(f"{self.loc(e)}: the argument `{ast.unparse(a)}` of `{name}` "  # type: ignore[attr-defined]
                                   f"has type {x.get_type()}, not {dom}")
            t = t.subst_bound(x) if t.is_abs() else t(x)
        return t
