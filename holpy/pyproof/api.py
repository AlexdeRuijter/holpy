"""Entry points: compile_source, compile_function, theorem."""

from __future__ import annotations

import ast
import functools
import inspect
import os
import sys
import textwrap
from typing import Any, Callable

from holpy.kernel import theory
from holpy.kernel.term import (Implies, Var)
from holpy.kernel.thm import Thm
from holpy.kernel.type import Type
from holpy.logic import context
from holpy.pyproof import optimise, session
from holpy.pyproof.compiler import _Compiler
from holpy.pyproof.errors import CompiledTheorem, PyProofError


def _user_facing(fn: Callable[..., Any]) -> Callable[..., Any]:
    """Report a :class:`PyProofError` from ``fn`` without the compiler's own frames.

    The message already says where in the proof the step failed and why; the frames of the
    compiler between the caller and the failing check say nothing about the proof. Set the
    environment variable ``HOLPY_PYPROOF_TRACEBACK=1`` to keep them (for work on pyproof
    itself)."""
    @functools.wraps(fn)
    def wrapper(*args: Any, **kwargs: Any) -> Any:
        try:
            return fn(*args, **kwargs)
        except PyProofError as err:
            if os.environ.get("HOLPY_PYPROOF_TRACEBACK"):
                raise
            raise err.with_traceback(None) from None
    return wrapper


def compile_source(text: str, *, name: str | None = None, filename: str = "<proof>",
                   first_line: int = 1, keep_going: bool = False,
                   theory_name: str | None = None,
                   namespace: dict[str, Any] | None = None) -> CompiledTheorem:
    """Compile the source text of a proof function (never executing it).

    Parameters
    ----------
    text : str
        Source containing a ``def`` in the supported subset.
    name : str, optional
        Which function to compile; the first one by default.
    filename, first_line : str, int
        Used for ``file:line`` in error messages (``first_line`` is the line of the
        first source line in the file).
    keep_going : bool
        A failed step becomes a ``sorry`` gap, remaining steps are still checked, and the
        result is marked conditional.
    theory_name : str, optional
        Theory to load before compiling (needed for lemma lookup and term parsing).
    namespace : dict, optional
        Where sort names in annotations are looked up (``globals()`` of the proof's module;
        ``compile_function`` passes the function's own globals). Without it, a sort is
        found by its simple name if that is unambiguous. By default the caller's globals.

    Raises
    ------
    PyProofError
        When a step fails and ``keep_going`` is false.
    """
    if namespace is None:  # names (type variables, sorts) come from the caller's module
        namespace = sys._getframe(1).f_globals
    return _compile_text(text, name, filename, first_line, keep_going, theory_name, namespace)


@_user_facing
def _compile_text(text: str, name: str | None, filename: str, first_line: int,
                  keep_going: bool, theory_name: str | None,
                  namespace: dict[str, Any]) -> CompiledTheorem:
    try:
        tree = ast.parse(textwrap.dedent(text), filename=filename)
    except SyntaxError as err:  # not reached for a module Python has already imported
        line = (err.lineno or 1) + first_line - 1
        raise PyProofError(f"{filename}:{line}: invalid Python syntax: {err.msg}"
                           + (f"\n    {err.text.strip()}" if err.text else "")) from None
    ast.increment_lineno(tree, first_line - 1)
    funcs = [n for n in tree.body if isinstance(n, ast.FunctionDef)
             and (name is None or n.name == name)]
    if not funcs:
        raise PyProofError(f"{filename}: no function definition"
                           + (f" named {name!r}" if name else ""))
    return compile_ast(funcs[0], filename=filename, keep_going=keep_going,
                       theory_name=theory_name, namespace=namespace)


def prepare(fn: ast.FunctionDef, filename: str, keep_going: bool, theory_name: str | None,
            namespace: dict[str, Any] | None, setup: Callable[[_Compiler], None] | None = None
            ) -> _Compiler:
    """A compiler for ``fn`` with its parameters declared (``setup`` may add operator
    bindings, aliases and class-level definitions before the statement is read)."""
    c = _Compiler(fn, filename, keep_going, namespace)
    c.theory_name = theory_name
    if theory_name is not None:
        session.use_context(theory_name)  # type annotations are parsed against it
    if setup is not None:
        setup(c)
    types: dict[str, Type] = {}
    for a in fn.args.args:
        T, spelled = c.type_of(a.annotation, a.arg)
        c.vars[a.arg] = Var(a.arg, T)
        types[a.arg] = spelled
    # set_context loads the theory; arithmetic terms are read by the HolPy parser, which
    # needs the declared variables in context.
    session.use_context(theory_name, vars=types)
    c.ctx_types = types
    c.declare_sorts()
    for arg, sort in c.sorts_by_var.items():  # invariants of sort-typed parameters
        c.pre_givens.extend(inv for _, inv in c.invariants_of(sort.cls, c.vars[arg], sort.shape))
    return c


def compile_ast(fn: ast.FunctionDef, *, filename: str, keep_going: bool = False,
                theory_name: str | None = None, namespace: dict[str, Any] | None = None,
                setup: Callable[[_Compiler], None] | None = None) -> CompiledTheorem:
    """Compile a parsed proof function (see :func:`compile_source`)."""
    c = prepare(fn, filename, keep_going, theory_name, namespace, setup)
    givens, goal, rest = c.statement()
    prop = Implies(*givens, goal)
    try:  # the statement must be well typed even when nothing is proved
        theory.thy.check_term(prop)
    except Exception as err:
        raise PyProofError(f"{filename}:{fn.lineno}: the statement of {fn.name!r} is not "
                           f"well typed: {type(err).__name__} {err}") from None
    pt = c.run(givens, goal, rest)
    if optimise.ENABLED:
        pt = optimise.optimise(pt)
    cites = list(c.cited)
    rests = [n for n, ct in c.cited.items() if ct.conditional]
    return CompiledTheorem(fn.name, prop, pt, c.steps, c.gaps, c.oracles, c.uses,
                           [c.vars[a.arg] for a in fn.args.args], cites, rests,
                           auto_steps=list(c.auto_steps), oracle_steps=list(c.oracle_steps),
                           hyps={n: givens[k] for n, k in c.given_names.items()},
                           warnings=list(c.warnings), automation=_automation(fn, c))


def _automation(fn: ast.FunctionDef, c: _Compiler) -> list[Any]:
    """What each resolver step cites that the proof does not name (see
    :mod:`holpy.pyproof.basis`)."""
    from holpy.pyproof.basis import step_cites, _WORD
    named = set(_WORD.findall(ast.unparse(fn)))
    out = []
    for line, head, pt in c.resolver_steps:
        got = step_cites(line, head, pt, named)
        if got is not None:
            out.append(got)
    return out


@_user_facing
def compile_function(fn: Callable[..., Any], *, keep_going: bool = False,
                     theory_name: str | None = None) -> CompiledTheorem:
    """Compile a function from its source file (see :func:`compile_source`)."""
    lines, first = inspect.getsourcelines(fn)
    return compile_source("".join(lines), name=fn.__name__,
                          filename=inspect.getsourcefile(fn) or "<proof>", first_line=first,
                          keep_going=keep_going, theory_name=theory_name,
                          namespace=fn.__globals__)


def stored_place(fn: Callable[..., Any], base: str | None) -> tuple[str, Any] | None:
    """Where theory ``base`` (with its imports) stores the theorem that ``fn`` re-proves:
    the file and the item, or ``None``.

    ``fn`` re-proves a stored theorem when it has its name and states the same
    proposition. Such a proof is compiled in place: in that file cut off just before the
    item, so neither it nor its automation can use a theorem stored at or after it (see
    :func:`compile_in_place`). The statement is read in the current theory (``base`` with
    everything in it), the proof is not compiled here.
    """
    if base is None:
        return None
    from holpy.kernel.extension import Extension
    from holpy.logic import basic
    try:
        found = basic.query_item_index("master", base, Extension.THEOREM, fn.__name__)
    except Exception:  # base is not a library theory file
        return None
    if found is None:
        return None
    filename, index = found
    item = basic.theory_cache["master"][filename]["content"][index]
    stored = next((e.th.prop for e in item.get_extension()
                   if e.is_theorem() and e.name == fn.__name__), None)
    try:
        lines, first = inspect.getsourcelines(fn)
        tree = ast.parse(textwrap.dedent("".join(lines)))
        ast.increment_lineno(tree, first - 1)
        fdef = next(n for n in tree.body if isinstance(n, ast.FunctionDef))
        c = prepare(fdef, inspect.getsourcefile(fn) or "<proof>", False, base, fn.__globals__)
        givens, goal, _ = c.statement()
    except Exception:  # an ill-formed statement is reported when the proof is compiled
        return None
    finally:
        context.set_context(None)
    return (filename, item) if Implies(*givens, goal) == stored else None


def compile_in_place(fn: Callable[..., Any], place: tuple[str, Any], *,
                     keep_going: bool = False) -> CompiledTheorem:
    """Compile the re-proof ``fn`` of the stored theorem at ``place`` (from
    :func:`stored_place`) in its file cut off just before it."""
    from holpy.logic import basic
    filename, item = place
    saved = theory.thy
    session.IN_PLACE.append((fn.__name__, filename))
    try:
        basic.load_theory(filename, limit=(item.ty, item.name))
        ct = compile_function(fn, keep_going=keep_going)
    finally:
        session.IN_PLACE.pop()
        theory.thy = saved
    ct.reproves = filename
    return ct


def _refuse_in_place(name: str) -> None:
    if session.IN_PLACE:
        thm, filename = session.IN_PLACE[-1]
        raise PyProofError(
            f"{thm} re-proves the stored theorem of {filename} and is compiled as of its "
            f"place there; it can cite only theorems stored before it, not {name} of "
            "this module")


class LazyTheorem:
    """A decorated proof: stores the source, compiles when asked."""

    def __init__(self, fn: Callable[..., Any], theory_name: str | None):
        self.fn = fn
        self.theory_name = theory_name
        self.__name__ = fn.__name__
        self._cache: dict[bool, CompiledTheorem] = {}
        self._busy = False

    def build(self, keep_going: bool) -> CompiledTheorem:
        """Compile in the session's theory and add the statement to it under the name.

        A re-proof of a theorem the theory already stores is compiled in place instead
        (see :func:`stored_place`) and adds nothing."""
        if theory.thy.has_theorem(self.__name__):
            place = stored_place(self.fn, session.ACTIVE.base if session.ACTIVE
                                 else self.theory_name)
            if place is None:
                raise PyProofError(f"{self.__name__}: the theory already has a theorem of "
                                   "this name with another statement; rename the proof, "
                                   "or state it as stored to re-prove it")
            return compile_in_place(self.fn, place, keep_going=keep_going)
        ct = compile_function(self.fn, keep_going=keep_going, theory_name=self.theory_name)
        theory.thy.add_theorem(self.__name__, Thm(ct.prop))
        return ct

    @_user_facing
    def compile(self, *, keep_going: bool = False) -> CompiledTheorem:
        """Load the theory, compile (never executing the function); cached.

        Inside a ``compile_module`` session the theory is not reloaded and the result is
        registered under the theorem's name. A re-proof of a stored theorem (same name) is
        compiled in place: in its file cut off just before it (see :func:`stored_place`)."""
        _refuse_in_place(self.__name__)
        if session.ACTIVE is not None:
            ct = session.ACTIVE.get(self, keep_going)
            context.set_context(None)
            return ct
        if keep_going not in self._cache:
            if self._busy:
                raise PyProofError(f"{self.__name__}: cyclic citation")
            self._busy = True
            try:
                from holpy.pyproof.registries import reachable, scoped
                place = stored_place(self.fn, self.theory_name)
                with scoped(reachable(self.fn.__globals__)):
                    self._cache[keep_going] = (
                        compile_in_place(self.fn, place, keep_going=keep_going) if place
                        else compile_function(self.fn, keep_going=keep_going,
                                              theory_name=self.theory_name))
            finally:
                self._busy = False
        if self.theory_name is not None:
            context.set_context(self.theory_name)  # the result is checked in its theory
        return self._cache[keep_going]

    @_user_facing
    def check(self, *, keep_going: bool = False) -> Thm:
        """Compile and have the kernel check the result."""
        return self.compile(keep_going=keep_going).check()


def theorem(fn: Callable[..., Any] | None = None, *, theory: str | None = None) -> Any:
    """Decorator: ``@theorem`` or ``@theorem(theory="logic_base")``; compiled lazily."""
    if fn is not None:
        return LazyTheorem(fn, theory)
    return lambda f: LazyTheorem(f, theory)
