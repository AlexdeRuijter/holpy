"""Sorts: classes whose operators, shapes and invariants a proof source can use.

A sort is an ordinary Python class, **executed** (so it gets a real MRO, validation and
editor support), but its mathematics is **read from its source** with the same ``ast``
term reader as proofs, because stubs and invariants contain ``==``, ``all(...)`` and shape
arithmetic that cannot run::

    class Seq(Sort):
        holpy_type = "nat list"            # the HolPy type of values of this sort
        params = ("n",)                    # shape parameters (nat terms)

        def invariant(self: Seq[n]):       # a hypothesis for every parameter of this sort
            return length(self) == n

        def __add__(self: Seq[m], other: Seq[n]) -> Seq[m + n]:   # shape rule + term
            return append(self, other)

    class NonEmptySeq(Seq):                # inherits operators, adds an invariant
        def invariant(self: NonEmptySeq[n]):
            return n > 0

A stub's parameter annotations are *shape patterns*: a name used twice must denote equal
shapes (a mismatch is reported NumPy-style); the return annotation computes the result
shape; the body is a term template over the stub's parameters and shape names, with HolPy
constants applied like functions. ``==`` is always HOL equality: ``__eq__``, ``__hash__``
and ``__bool__`` may not be defined. Methods defined on a subclass need that subclass's
invariants as facts in scope when called on a value of a base sort.
"""

from __future__ import annotations

import ast
import functools
import inspect
import sys
import textwrap
from dataclasses import dataclass
from typing import Any, ClassVar

from holpy.kernel.term import Term
from holpy.logic.pyproof.errors import PyProofError

#: All declared sorts by qualified name (``module.Class``); for listings and error messages.
#: Names in proof sources are resolved through the theorem's module namespace instead.
SORTS: dict[str, type[Sort]] = {}


def _qualname(cls: type) -> str:
    return f"{cls.__module__}.{cls.__qualname__}"


class Sort:
    """Base class of sorts; see the module docstring."""

    holpy_type: ClassVar[str]
    params: ClassVar[tuple[str, ...]] = ()
    #: Names in ``params`` that are *types* (``Operator[real]``); ``holpy_type`` mentions
    #: them as type variables (``"'X => 'X"``), the annotation's type arguments replace them.
    type_params: ClassVar[tuple[str, ...]] = ()

    def __init_subclass__(cls, **kwargs: Any) -> None:
        super().__init_subclass__(**kwargs)
        for bad in ("__eq__", "__hash__", "__bool__"):
            if bad in cls.__dict__:
                raise TypeError(f"{cls.__name__}: {bad} may not be defined; == is always HOL "
                                "equality")
        if not hasattr(cls, "holpy_type"):
            raise TypeError(f"{cls.__name__}: a sort needs holpy_type = \"<HolPy type>\"")
        SORTS[_qualname(cls)] = cls

    def __class_getitem__(cls, item: Any) -> type[Sort]:
        return cls  # Seq[n] in annotations: shapes are read from the source, not run


@dataclass(frozen=True)
class SortInst:
    """A value's sort together with its shape terms (for ``Seq[n]``: ``(n,)``)."""
    cls: type[Sort]
    shape: tuple[Term, ...] = ()

    def __str__(self) -> str:
        shown = [str(t.get_type()) if is_type_arg(t) else str(t) for t in self.shape]
        return f"{self.cls.__name__}[{', '.join(shown)}]" if self.shape else self.cls.__name__


TYPE_ARG = "'type"


def type_arg(T: Any) -> Term:
    """A type argument of a sort carried in its shape tuple: a placeholder variable whose
    type is the argument (never part of a statement)."""
    from holpy.kernel.term import Var
    return Var(TYPE_ARG, T)


def is_type_arg(t: Term) -> bool:
    return t.is_var() and t.name == TYPE_ARG


def mro(cls: type[Sort]) -> list[type[Sort]]:
    """Sorts in the MRO of ``cls``, most basic first."""
    return [c for c in reversed(cls.__mro__) if SORTS.get(_qualname(c)) is c]


@functools.cache
def stubs(cls: type[Sort]) -> dict[str, ast.FunctionDef]:
    """The methods defined *in* ``cls`` itself, read from its source (never run)."""
    text = cls.__dict__.get("__source__")  # for sorts defined where no file exists (REPL)
    first = 1
    if text is None:
        try:
            lines, first = inspect.getsourcelines(cls)
        except (OSError, TypeError) as err:
            raise PyProofError(f"cannot read the source of sort {cls.__name__}: {err}; "
                               "define __source__ = \"\"\"class ...\"\"\" on it") from None
        text = "".join(lines)
    tree = ast.parse(textwrap.dedent(text))
    ast.increment_lineno(tree, first - 1)
    node = tree.body[0]
    assert isinstance(node, ast.ClassDef)
    return {m.name: m for m in node.body if isinstance(m, ast.FunctionDef)}


def find_method(cls: type[Sort], name: str) -> tuple[type[Sort], ast.FunctionDef] | None:
    """Nearest definition of ``name`` along the MRO, else on a subclass (which then needs
    its invariants as facts): ``(defining class, stub)``."""
    for c in reversed(mro(cls)):
        if name in stubs(c):
            return c, stubs(c)[name]
    subs = sorted((c for c in SORTS.values() if issubclass(c, cls) and c is not cls
                   and name in stubs(c)), key=_qualname)  # defined on a subclass
    if len(subs) > 1:
        raise PyProofError(f"`{name}` of {cls.__name__} is defined by several subclasses: "
                           f"{', '.join(c.__name__ for c in subs)}; make the receiver one of "
                           "them (e.g. annotate it) so that the choice is explicit")
    return (subs[0], stubs(subs[0])[name]) if subs else None


#: Functions with shape patterns, by name (see :func:`sort_function`).
FUNCTIONS: dict[str, Any] = {}


def sort_function(fn: Any) -> Any:
    """Declare ``fn`` as a proof-source function with shape patterns, like a method::

        @sort_function
        def xsol(A: Mat[m, n], b: Vec[m]) -> Vec[n]:
            return xsol(n, A, b)          # the HolPy constant applied

    Never run; its source is read like a method stub (in its own module's namespace)."""
    FUNCTIONS[fn.__name__] = fn
    return fn


def function_stub(name: str) -> tuple[ast.FunctionDef, dict[str, Any]] | None:
    """Source and namespace of the declared function ``name``."""
    fn = FUNCTIONS.get(name)
    if fn is None:
        return None
    lines, first = inspect.getsourcelines(fn)
    tree = ast.parse(textwrap.dedent("".join(lines)))
    ast.increment_lineno(tree, first - 1)
    node = tree.body[0]
    assert isinstance(node, ast.FunctionDef)
    node.decorator_list = []
    return node, dict(vars(sys.modules[fn.__module__]))


def closure(*lemmas: Any) -> Any:
    """Decorator for a stub: the equation lemmas (``L.length_append``) from which the
    invariants of its result follow from the operands' invariants (``inv(xs + ys)``).
    Runtime no-op; the proof compiler reads it from the source."""
    return lambda f: f


def closure_lemmas(stub: ast.FunctionDef) -> list[str]:
    """Lemma names given to ``@closure(...)`` on ``stub``."""
    out = []
    for d in stub.decorator_list:
        if isinstance(d, ast.Call) and isinstance(d.func, ast.Name) and d.func.id == "closure":
            out += [a.attr if isinstance(a, ast.Attribute) else getattr(a, "id", "")
                    for a in d.args]
    return out


def defining_sorts(name: str) -> list[str]:
    """Names of all sorts that define ``name`` themselves."""
    return sorted(c.__name__ for c in SORTS.values() if name in stubs(c))


def stub_return(stub: ast.FunctionDef) -> ast.expr:
    """The expression of a stub's single ``return``."""
    body = [s for s in stub.body if not (isinstance(s, ast.Expr)
                                         and isinstance(s.value, ast.Constant))]
    if len(body) != 1 or not isinstance(body[0], ast.Return) or body[0].value is None:
        raise PyProofError(f"line {stub.lineno}: stub `{stub.name}` must be a single "
                           "`return <term>`")
    return body[0].value


def resolve_sort(name: str, ns: dict[str, Any] | None) -> type[Sort] | None:
    """The sort called ``name`` in the namespace ``ns`` (the theorem's module globals);
    without a namespace, the only declared sort of that simple name."""
    if ns is not None:
        obj = ns.get(name)
        return obj if isinstance(obj, type) and SORTS.get(_qualname(obj)) is obj else None
    found = [c for c in SORTS.values() if c.__name__ == name]
    if len(found) > 1:
        raise PyProofError(f"sort name {name!r} is ambiguous: "
                           f"{', '.join(map(_qualname, found))}; pass namespace=globals()")
    return found[0] if found else None


def stub_namespace(cls: type[Sort]) -> dict[str, Any]:
    """Names visible in a stub's annotations: the globals of its class's module."""
    return dict(vars(sys.modules[cls.__module__])) if cls.__module__ in sys.modules else {}


def pattern(ann: ast.expr | None, ns: dict[str, Any] | None = None
            ) -> tuple[type[Sort] | None, list[ast.expr]]:
    """Read ``Seq[m, n]``: the sort class (``None`` for a plain type) and its shape exprs."""
    if isinstance(ann, ast.Name):
        cls = resolve_sort(ann.id, ns)
        return (cls, []) if cls else (None, [])
    if isinstance(ann, ast.Subscript) and isinstance(ann.value, ast.Name):
        cls = resolve_sort(ann.value.id, ns)
        if cls:
            sl = ann.slice
            return cls, (list(sl.elts) if isinstance(sl, ast.Tuple) else [sl])
    return None, []


# -- error messages (written first, then made true) --------------------------------------

def msg_shape_mismatch(expr: str, operands: list[tuple[str, str]], expected: str,
                       note: str = "") -> str:
    """``A @ y: A is Mat[m, n], y is Vec[m]; expected Vec[n]`` (+ ``note``)"""
    shown = ", ".join(f"{t} is {s}" for t, s in operands)
    return f"`{expr}`: {shown}; expected {expected}" + (f"\n  {note}" if note else "")


def msg_undefined(expr: str, op: str, recv: str, definers: list[str]) -> str:
    """``xs - ys: Seq[m] does not define __sub__; sorts defining it: A, B``"""
    return (f"`{expr}`: {recv} does not define `{op}`; sorts defining it: "
            f"{', '.join(definers) or '(none)'}")


def msg_missing_invariant(expr: str, operand: str, cls: str, inv: str, facts: list[str]) -> str:
    """Needs the invariant of the subclass as a fact."""
    scope = "\n".join(f"    - {f}" for f in facts) or "    (none)"
    return (f"`{expr}`: needs {operand} to be a {cls}, i.e. the fact `{inv}`, which is not in "
            f"scope\n  facts in scope:\n{scope}")
