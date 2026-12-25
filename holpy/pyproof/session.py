"""A compilation session: one theory that grows while a module is compiled.

Outside a session every theorem is compiled in the theory it names, which is reloaded
each time. Inside a session (see :func:`holpy.pyproof.compile_module`) the theory
is loaded once; definitions extend it with a constant and its defining equation, and each
compiled theorem is added under its Python name, so later theorems cite it with the
kernel's ``theorem`` rule, exactly as they cite a library theorem.
"""

from __future__ import annotations

from typing import Any

from holpy.kernel import theory
from holpy.logic import context
from holpy.pyproof.errors import PyProofError

ACTIVE: "Session | None" = None

#: Re-proofs being compiled "in place" (see :func:`holpy.pyproof.api.stored_place`), as
#: ``(theorem, file)``, innermost last. While one runs, the theory is its file cut off
#: just before it, so items of the module cannot be compiled or cited.
IN_PLACE: list[tuple[str, str]] = []


def in_session() -> bool:
    return ACTIVE is not None


def use_context(theory_name: str | None, vars: dict[str, Any] | None = None) -> None:
    """Set the parsing context; load the theory unless a session already has it."""
    context.set_context(None if ACTIVE is not None else theory_name, vars=vars)


def taken_as_stated(name: str) -> bool:
    """Whether the session leaves the proof of the theorem ``name`` out."""
    return ACTIVE is not None and ACTIVE.only is not None and name not in ACTIVE.only


class Session:
    """The compiled items of one module, in the theory they extend.

    Parameters
    ----------
    base : str
        Name of the theory loaded once at the start.
    only : set of str, optional
        The theorems whose proofs are compiled; every other one is taken as stated.
    """

    def __init__(self, base: str, only: set[str] | None = None):
        self.base = base
        self.only = only
        self.done: dict[int, Any] = {}  # id(lazy item) -> compiled result
        self.busy: set[int] = set()
        self.names: dict[str, Any] = {}  # python name -> lazy item
        self.by_name: dict[str, Any] = {}  # kernel name -> compiled result
        self.extra: dict[Any, Any] = {}  # per-session state of other features (structures)
        self.saved_thy: Any = None
        self.thy: Any = None

    def __enter__(self) -> "Session":
        global ACTIVE
        if ACTIVE is not None:
            raise PyProofError("a compile_module session is already running")
        self.saved_thy = theory.thy
        context.set_context(self.base)  # loads the base theory into theory.thy
        self.thy = theory.thy
        ACTIVE = self
        return self

    def __exit__(self, *exc: Any) -> None:
        global ACTIVE
        ACTIVE = None
        theory.thy = self.saved_thy
        context.set_context(None)

    def get(self, lazy: Any, keep_going: bool) -> Any:
        """Compile ``lazy`` (a theorem or a definition) once, whatever the order."""
        key = id(lazy)
        if key in self.done:
            return self.done[key]
        if key in self.busy:
            raise PyProofError(f"{lazy.__name__}: cyclic citation")
        self.busy.add(key)
        try:
            result = lazy.build(keep_going)
        finally:
            self.busy.discard(key)
        self.done[key] = result
        self.by_name[getattr(result, 'name', lazy.__name__)] = result
        return result
