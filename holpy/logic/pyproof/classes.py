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
import textwrap
from dataclasses import dataclass
from typing import Any, ClassVar

from holpy.kernel.term import Term
from holpy.logic.pyproof.errors import PyProofError

#: All declared sorts by class name.
SORTS: dict[str, type[Sort]] = {}


class Sort:
    """Base class of sorts; see the module docstring."""

    holpy_type: ClassVar[str]
    params: ClassVar[tuple[str, ...]] = ()

    def __init_subclass__(cls, **kwargs: Any) -> None:
        super().__init_subclass__(**kwargs)
        for bad in ("__eq__", "__hash__", "__bool__"):
            if bad in cls.__dict__:
                raise TypeError(f"{cls.__name__}: {bad} may not be defined; == is always HOL "
                                "equality")
        if not hasattr(cls, "holpy_type"):
            raise TypeError(f"{cls.__name__}: a sort needs holpy_type = \"<HolPy type>\"")
        SORTS[cls.__name__] = cls

    def __class_getitem__(cls, item: Any) -> type[Sort]:
        return cls  # Seq[n] in annotations: shapes are read from the source, not run


@dataclass(frozen=True)
class SortInst:
    """A value's sort together with its shape terms (for ``Seq[n]``: ``(n,)``)."""
    cls: type[Sort]
    shape: tuple[Term, ...] = ()

    def __str__(self) -> str:
        return f"{self.cls.__name__}[{', '.join(map(str, self.shape))}]" if self.shape \
            else self.cls.__name__


def mro(cls: type[Sort]) -> list[type[Sort]]:
    """Sorts in the MRO of ``cls``, most basic first."""
    return [c for c in reversed(cls.__mro__) if c.__name__ in SORTS and SORTS[c.__name__] is c]


@functools.cache
def stubs(cls: type[Sort]) -> dict[str, ast.FunctionDef]:
    """The methods defined *in* ``cls`` itself, read from its source (never run)."""
    try:
        lines, first = inspect.getsourcelines(cls)
    except (OSError, TypeError) as err:
        raise PyProofError(f"cannot read the source of sort {cls.__name__}: {err}") from None
    tree = ast.parse(textwrap.dedent("".join(lines)))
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
    for sub in sorted(SORTS.values(), key=lambda c: c.__name__):  # defined on a subclass
        if issubclass(sub, cls) and name in stubs(sub):
            return sub, stubs(sub)[name]
    return None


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


def pattern(ann: ast.expr | None) -> tuple[type[Sort] | None, list[ast.expr]]:
    """Read ``Seq[m, n]``: the sort class (``None`` for a plain type) and its shape exprs."""
    if isinstance(ann, ast.Name) and ann.id in SORTS:
        return SORTS[ann.id], []
    if (isinstance(ann, ast.Subscript) and isinstance(ann.value, ast.Name)
            and ann.value.id in SORTS):
        sl = ann.slice
        return SORTS[ann.value.id], (list(sl.elts) if isinstance(sl, ast.Tuple) else [sl])
    return None, []


# -- error messages (written first, then made true) --------------------------------------

def msg_shape_mismatch(expr: str, operands: list[tuple[str, str]], expected: str) -> str:
    """``A @ y: A is Mat[m, n], y is Vec[m]; expected Vec[n]``"""
    shown = ", ".join(f"{t} is {s}" for t, s in operands)
    return f"`{expr}`: {shown}; expected {expected}"


def msg_undefined(expr: str, op: str, recv: str, definers: list[str]) -> str:
    """``xs - ys: Seq[m] does not define __sub__; sorts defining it: A, B``"""
    return (f"`{expr}`: {recv} does not define `{op}`; sorts defining it: "
            f"{', '.join(definers) or '(none)'}")


def msg_missing_invariant(expr: str, operand: str, cls: str, inv: str, facts: list[str]) -> str:
    """Needs the invariant of the subclass as a fact."""
    scope = "\n".join(f"    - {f}" for f in facts) or "    (none)"
    return (f"`{expr}`: needs {operand} to be a {cls}, i.e. the fact `{inv}`, which is not in "
            f"scope\n  facts in scope:\n{scope}")
