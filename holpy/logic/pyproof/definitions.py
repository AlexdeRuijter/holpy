"""``@definition``: a non-recursive definition written as a Python function.

::

    @definition(theory="nat")
    def double(n: nat) -> nat:
        return n + n

adds the constant ``double :: nat ⇒ nat`` and the equation ``double n = n + n``, which
later proofs cite as ``L.double_def``. The function is never executed; the body is one
``return`` of a term (a docstring is allowed). Recursive definitions are rejected.
"""

from __future__ import annotations

import ast
import inspect
import textwrap
from dataclasses import dataclass
from typing import Any, Callable

from holpy.kernel import extension, theory
from holpy.kernel.term import Const, Eq, Term, Var
from holpy.kernel.thm import Thm
from holpy.kernel.type import TFun, Type
from holpy.logic import context
from holpy.logic.pyproof import session
from holpy.logic.pyproof.compiler import _Compiler
from holpy.logic.pyproof.errors import PyProofError


@dataclass
class CompiledDefinition:
    """A definition: the constant, its type, and its defining equation ``name_def``."""
    name: str
    type: Type
    prop: Term
    params: list[Var]

    @property
    def status(self) -> str:
        return "defined"


class LazyDefinition:
    """A decorated definition: stores the source, builds when asked (in a session)."""

    def __init__(self, fn: Callable[..., Any], theory_name: str | None):
        self.fn = fn
        self.theory_name = theory_name
        self.__name__ = fn.__name__

    def build(self, keep_going: bool = False) -> CompiledDefinition:
        """Add the constant and the equation to the session's theory."""
        lines, first = inspect.getsourcelines(self.fn)
        filename = inspect.getsourcefile(self.fn) or "<definition>"
        tree = ast.parse(textwrap.dedent("".join(lines)))
        ast.increment_lineno(tree, first - 1)
        fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef))
        return build_definition(fn, filename, self.fn.__globals__, self.theory_name)

    def compile(self, *, keep_going: bool = False) -> CompiledDefinition:
        s = session.ACTIVE
        if s is None:
            raise PyProofError(f"{self.__name__}: a definition extends a theory; compile the "
                               "module with compile_module(...)")
        return s.get(self, keep_going)


def build_definition(fn: ast.FunctionDef, filename: str, namespace: dict[str, Any],
                     theory_name: str | None, setup: Callable[[_Compiler], None] | None = None
                     ) -> CompiledDefinition:
    """Add the constant ``fn.name`` and its equation ``<name>_def`` to the current theory
    (``setup`` may bind structure operators before the body is read)."""
    name = fn.name
    loc = f"{filename}:{fn.lineno}"
    c = _Compiler(fn, filename, False, namespace)
    c.theory_name = theory_name
    if setup is not None:
        setup(c)
    if fn.returns is None:
        raise PyProofError(f"{loc}: definition {name!r} needs a return annotation "
                           "(the type of the defined value)")
    body = [s for s in fn.body if not (isinstance(s, ast.Expr)
                                       and isinstance(s.value, ast.Constant)
                                       and isinstance(s.value.value, str))]
    if len(body) != 1 or not isinstance(body[0], ast.Return) or body[0].value is None:
        raise PyProofError(f"{loc}: the body of definition {name!r} must be a single "
                           "`return <term>` (non-recursive definitions only)")
    ret = body[0].value
    if any(isinstance(n, ast.Name) and n.id == name for n in ast.walk(ret)):
        raise PyProofError(f"{filename}:{ret.lineno}: definition {name!r} refers to itself; "
                           "recursive definitions are not supported, define them with a "
                           "library `fun` item or state their equations as axioms")
    if theory.thy.has_term_sig(name):
        raise PyProofError(f"{loc}: {name!r} is already a constant of the theory")
    if theory.thy.has_theorem(name + "_def"):
        raise PyProofError(f"{loc}: a theorem named {name + '_def'!r} already exists")
    types: dict[str, Type] = {}
    params: list[Var] = []
    for a in fn.args.args:
        T, spelled = c.type_of(a.annotation, a.arg)
        c.vars[a.arg] = Var(a.arg, T)
        params.append(c.vars[a.arg])
        types[a.arg] = spelled
    result, _ = c.type_of(fn.returns, "return")
    context.set_context(None, vars=types)
    c.ctx_types = types
    c.declare_sorts()  # sort-typed parameters (and result): shapes read, operators usable
    value = c.no_open_empty(c.term(ret), ret)
    if value.get_type() != result:
        raise PyProofError(f"{filename}:{ret.lineno}: the body has type {value.get_type()} "
                           f"but {name!r} is declared to return {result}")
    T = TFun(*[p.T for p in params], result)
    cname = theory.thy.get_overload_const_name(name, T)
    theory.thy.unchecked_extend([extension.Constant(name, T, ref_name=cname)])
    prop = Eq(Const(name, T)(*params), value)
    theory.thy.check_term(prop)
    extra = {v.name for v in value.get_vars()} - {p.name for p in params}
    if extra:
        raise PyProofError(f"{loc}: the body of {name!r} uses undeclared variables "
                           f"{sorted(extra)}")
    theory.thy.unchecked_extend([extension.Theorem(cname + "_def", Thm(prop))])
    return CompiledDefinition(name, T, prop, params)


def definition(fn: Callable[..., Any] | None = None, *, theory: str | None = None) -> Any:
    """Decorator: ``@definition`` or ``@definition(theory="nat")``; built lazily."""
    if fn is not None:
        return LazyDefinition(fn, None)
    return lambda f: LazyDefinition(f, theory)
