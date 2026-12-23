"""Names of the logic, importable: ``from holpy.pyproof.library import has_limit, real``.

A proof is read, never executed, so a constant or a type of a HolPy theory needs no
import. Importing it all the same tells Python tools what the name is: a linter then
reports a misspelt name in the proof as undefined, instead of having that check switched
off for the whole file::

    from holpy.pyproof import L, choose, given, linarith, show, theorem
    from holpy.pyproof.library import has_limit, nat, real

Any name can be imported, since which theories are loaded is only known when a proof is
compiled; a name that its theory does not have is reported there, where it is used.
"""

from __future__ import annotations

from typing import Any


class LibraryName:
    """Stands for the constant or type ``name`` of a theory; only the name matters."""

    def __init__(self, name: str):
        self.name = name

    def __repr__(self) -> str:
        return f"<name of the logic: {self.name}>"


def __getattr__(name: str) -> Any:
    if name.startswith("__"):  # `__path__`, `__all__`: asked for by the import machinery
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    return LibraryName(name)
