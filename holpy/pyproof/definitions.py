"""``@definition``: a non-recursive definition written as a Python function.

::

    @definition(theory="nat")
    def double(n: nat) -> nat:
        return n + n

adds the constant ``double :: nat ⇒ nat`` and the equation ``double n = n + n``, which
later proofs cite as ``L.double_def``. The function is never executed; the body is one
``return`` of a term (a docstring is allowed).

A recursive definition is a ``match`` on a parameter of a datatype, one ``return`` per
constructor; the self-call may only take the variable the pattern binds (primitive
recursion), so the constant is conservative over the theory::

    @definition(theory="nat")
    def funpow(f: Fn[A, A], n: nat, x: A) -> A:
        match n:
            case 0:
                return x
            case Suc(m):
                return f(funpow(f, m, x))

adds ``funpow`` with one equation per constructor, ``funpow_def_1`` and ``funpow_def_2``,
in the form of a library ``fun`` item. Any other use of the name inside the body is refused.
"""

from __future__ import annotations

import ast
import copy
import inspect
import textwrap
from dataclasses import dataclass, field
from typing import Any, Callable

from holpy.kernel import extension, theory
from holpy.kernel.term import Const, Eq, Term, Var
from holpy.kernel.thm import Thm
from holpy.kernel.type import TFun, Type
from holpy.logic import context
from holpy.pyproof import session
from holpy.pyproof.compiler import _Compiler
from holpy.pyproof.errors import PyProofError


@dataclass
class CompiledDefinition:
    """A definition: the constant, its type, and its defining equation ``name_def``."""
    name: str
    type: Type
    prop: Term
    params: list[Var]
    #: the equations of a recursive definition, one per constructor (``prop`` is the first)
    equations: list[Term] = field(default_factory=list)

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
    if len(body) == 1 and isinstance(body[0], ast.Match):
        return _build_recursive(c, fn, body[0], filename)
    if len(body) != 1 or not isinstance(body[0], ast.Return) or body[0].value is None:
        raise PyProofError(f"{loc}: the body of definition {name!r} must be a single "
                           "`return <term>`, or a `match` on a parameter with one "
                           "`return` per case (a recursive definition)")
    ret = body[0].value
    if any(isinstance(n, ast.Name) and n.id == name for n in ast.walk(ret)):
        raise PyProofError(f"{filename}:{ret.lineno}: definition {name!r} refers to itself; "
                           "a recursive definition is a `match` on a parameter with one "
                           "`return` per constructor")
    if theory.thy.has_term_sig(name):
        raise PyProofError(f"{loc}: {name!r} is already a constant of the theory")
    if theory.thy.has_theorem(name + "_def"):
        raise PyProofError(f"{loc}: a theorem named {name + '_def'!r} already exists")
    types: dict[str, Type] = {}
    params: list[Var] = []
    for a in fn.args.args:
        T, spelled = c.type_of(a.annotation, a.arg)
        c.vars[a.arg] = _parameter(fn, a.arg, T)
        params.append(c.vars[a.arg])
        types[a.arg] = types[c.vars[a.arg].name] = spelled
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


def _parameter(fn: ast.FunctionDef, name: str, T: Type) -> Var:
    """The variable of the parameter ``name``. A definition holds for all values, so a
    parameter with the name of a constant (``zero``) can have another one (``zero0``) in the
    equation, which would be read back with the constant otherwise."""
    taken = {a.arg for a in fn.args.args} - {name}
    while theory.thy.has_term_sig(name) or name in taken:
        name += "0"
    return Var(name, T)


def _build_recursive(c: _Compiler, fn: ast.FunctionDef, st: ast.Match, filename: str
                     ) -> CompiledDefinition:
    """The equations of ``match x: case C(a, ...): return e`` (``x`` a parameter, ``e`` the
    only place the name occurs, as a call whose argument at ``x`` is a variable the case's
    pattern binds), added like a library ``fun`` item."""
    from holpy.macros.induct import InductException, default_rule, induct_cases, rule_shape
    from holpy.pyproof.matching import _Ctor
    name = fn.name
    loc = f"{filename}:{fn.lineno}"
    params: list[Var] = []
    types: dict[str, Type] = {}
    for a in fn.args.args:
        T0, spelled = c.type_of(a.annotation, a.arg)
        c.vars[a.arg] = _parameter(fn, a.arg, T0)
        params.append(c.vars[a.arg])
        types[a.arg] = types[c.vars[a.arg].name] = spelled
    result, _ = c.type_of(fn.returns, "return")
    names = [a.arg for a in fn.args.args]
    subj = st.subject
    if not (isinstance(subj, ast.Name) and subj.id in names):
        raise PyProofError(f"{filename}:{st.lineno}: a recursive definition matches on a "
                           f"parameter, `match {names[0] if names else 'x'}:`; got "
                           f"`{ast.unparse(subj)}`")
    pos = names.index(subj.id)
    x = params[pos]
    # the name may occur only as the callee of a call, and only inside a case's return
    callees = {id(n.func) for n in ast.walk(st) if isinstance(n, ast.Call)
               and isinstance(n.func, ast.Name) and n.func.id == name}
    for n in ast.walk(st):
        if isinstance(n, ast.Name) and n.id == name and id(n) not in callees:
            raise PyProofError(f"{filename}:{n.lineno}: {name!r} is used as a value; a "
                               "recursive definition may only call itself, "
                               f"`{name}(...)`, with the matched variable's parts")
    T = TFun(*[p.T for p in params], result)
    if theory.thy.has_term_sig(name):
        raise PyProofError(f"{loc}: {name!r} is already a constant of the theory")
    cname = theory.thy.get_overload_const_name(name, T)
    for i in range(1, len(st.cases) + 1):
        if theory.thy.has_theorem(f"{cname}_def_{i}"):
            raise PyProofError(f"{loc}: a theorem named {cname}_def_{i!r} already exists")
    try:
        rule = default_rule(x.T)
    except InductException:
        raise PyProofError(f"{filename}:{st.lineno}: `match {subj.id}:`: {x.T} is not a "
                           "datatype, so it has no cases to match on") from None
    As, _, Bs, _, _ = rule_shape(theory.get_theorem(rule).prop)
    if Bs:
        raise PyProofError(f"{filename}:{st.lineno}: the rule {rule} has side conditions")
    ctors = [_Ctor(r, p) for r, p in zip(As, induct_cases(rule, x, Eq(x, x)))]
    tname = getattr(x.T, "name", str(x.T))
    saved_thy = theory.thy
    equations: list[Term] = []
    chosen: set[int] = set()
    theory.thy = copy.copy(saved_thy)  # read the bodies in a scratch copy, so a failure
    try:  # leaves no constant behind
        theory.thy.unchecked_extend([extension.Constant(name, T, ref_name=cname)])
        for case in st.cases:
            if case.guard is not None:
                raise PyProofError(f"{filename}:{case.pattern.lineno}: guards (`if`) on a case "
                                   "are not supported")
            ctor, pnames = c._pattern(case.pattern, ctors, tname, st)
            k = ctors.index(ctor)
            if k in chosen:
                raise PyProofError(f"{filename}:{case.pattern.lineno}: the constructor "
                                   f"{ctor.shown(tname)} has two cases")
            chosen.add(k)
            cbody = [s for s in case.body if not (isinstance(s, ast.Expr)
                                                  and isinstance(s.value, ast.Constant)
                                                  and isinstance(s.value.value, str))]
            if len(cbody) != 1 or not isinstance(cbody[0], ast.Return) or cbody[0].value is None:
                raise PyProofError(f"{filename}:{case.pattern.lineno}: a case of a recursive "
                                   "definition is a single `return <term>`")
            ret = cbody[0].value
            raw_body = ctor.raw  # the pattern term and the variables it binds
            bound: list[Var] = []
            for i in range(ctor.arity):
                nm = pnames[i] if pnames[i] != "_" else f"_{i}"
                if nm in names:
                    raise PyProofError(f"{filename}:{case.pattern.lineno}: the name {nm!r} is "
                                       "already a parameter; pick a fresh one")
                v = Var(nm, raw_body.arg.var_T)
                bound.append(v)
                raw_body = raw_body.arg.subst_bound(v)
            pat = raw_body.strip_implies()[1].arg
            recursive = {v.name for v in bound if v.T == x.T}
            for call in ast.walk(ret):
                if not (isinstance(call, ast.Call) and id(call.func) in callees):
                    continue
                if len(call.args) != len(params) or call.keywords:
                    raise PyProofError(f"{filename}:{call.lineno}: the call of {name!r} takes "
                                       f"{len(params)} positional argument(s) "
                                       f"({', '.join(names)})")
                a = call.args[pos]
                if not (isinstance(a, ast.Name) and a.id in recursive):
                    raise PyProofError(
                        f"{filename}:{call.lineno}: the call of {name!r} must take, at "
                        f"{subj.id!r}, a variable bound by the pattern that has the type of "
                        f"{subj.id!r} (here: {', '.join(sorted(recursive)) or 'none'}); "
                        "other recursion is not primitive")
            saved_vars = dict(c.vars)
            c.vars.pop(subj.id)
            c.vars.update({v.name: v for v in bound})
            context.set_context(None, vars=dict(types, **{v.name: v.T for v in bound}))
            c.ctx_types = dict(types, **{v.name: v.T for v in bound})
            c.declare_sorts()
            try:
                value = c.no_open_empty(c.term(ret), ret)
            finally:
                c.vars = saved_vars
            if value.get_type() != result:
                raise PyProofError(f"{filename}:{ret.lineno}: the body has type "
                                   f"{value.get_type()} but {name!r} is declared to return "
                                   f"{result}")
            lhs = Const(name, T)(*[pat if i == pos else p for i, p in enumerate(params)])
            extra = {v.name for v in value.get_vars()} - {v.name for v in lhs.get_vars()}
            if extra:
                raise PyProofError(f"{filename}:{ret.lineno}: the body of this case uses "
                                   f"{sorted(extra)}, which the pattern does not bind")
            prop = Eq(lhs, value)
            theory.thy.check_term(prop)
            equations.append((k, prop))  # type: ignore[arg-type]
        missing = [ctor.shown(tname) for k, ctor in enumerate(ctors) if k not in chosen]
        if missing:
            raise PyProofError(f"{filename}:{st.lineno}: match on {subj.id!r} has no case for "
                               f"{', '.join(missing)}")
    finally:
        theory.thy = saved_thy
    eqs = [p for _, p in sorted(equations, key=lambda kp: kp[0])]  # type: ignore[misc]
    exts: list[extension.Extension] = [extension.Constant(name, T, ref_name=cname)]
    for i, p in enumerate(eqs):
        th_name = f"{cname}_def_{i + 1}"
        exts += [extension.Theorem(th_name, Thm(p)), extension.Attribute(th_name, "hint_rewrite")]
    theory.thy.unchecked_extend(exts)
    if session.ACTIVE is not None and tname == "nat":
        session.ACTIVE.extra.setdefault("suc_equations", set()).update(
            f"{cname}_def_{i + 1}" for i in range(len(eqs)))
    return CompiledDefinition(name, T, eqs[0], params, equations=eqs)


def definition(fn: Callable[..., Any] | None = None, *, theory: str | None = None) -> Any:
    """Decorator: ``@definition`` or ``@definition(theory="nat")``; built lazily."""
    if fn is not None:
        return LazyDefinition(fn, None)
    return lambda f: LazyDefinition(f, theory)
