"""Where does a kernel item come from? Provenance of items exported by pyproof.

Every item written by :meth:`CompiledModule.save` carries ``"source": {"module", "function",
"line"}`` (the line of the ``def``). The kernel ignores it, ``basic.load_theory`` keeps it
on the item, and these helpers answer both directions:

* :func:`source_of` -- the source of a kernel theorem or definition (``name_def`` gives that
  of the definition ``name``);
* :func:`item_of` -- the kernel item a Python function produced.
"""

from __future__ import annotations

import inspect
from typing import Any

from holpy.logic import basic


def source_dict(fn: Any) -> dict[str, Any]:
    """``{"module", "function", "line"}`` of a function (the line of its ``def``)."""
    lines, first = inspect.getsourcelines(fn)
    offset = next((i for i, text in enumerate(lines) if text.lstrip().startswith("def ")), 0)
    return {"module": fn.__module__, "function": fn.__qualname__, "line": first + offset}


def _items(theory: str | None, username: str) -> list[tuple[str, Any]]:
    if username not in basic.theory_cache:
        basic.load_metadata(username)
    names = [theory] if theory else sorted(basic.theory_cache[username])
    out = []
    for name in names:
        cache = basic.load_theory_cache(name, username)
        out += [(name, item) for item in cache["content"]]
    return out


def source_of(name: str, *, theory: str | None = None, username: str = "master"
              ) -> dict[str, Any] | None:
    """Provenance of the kernel theorem or definition ``name`` (``None`` if it has none,
    e.g. a library item not written by pyproof). Searches ``theory`` or every theory on the
    path; raises ``KeyError`` if no item has that name."""
    found = False
    for _, item in _items(theory, username):
        if item.ty in ("thm", "thm.ax") and item.name == name:
            found = True
            if item.source:
                return item.source
        if item.ty == "def" and name in (item.name, item.name + "_def"):
            found = True
            if item.source:
                return item.source
    if not found:
        raise KeyError(f"no theorem or definition {name!r}")
    return None


def item_of(fn: Any, *, theory: str | None = None, username: str = "master") -> str:
    """Name of the kernel item that the function ``fn`` (a ``@theorem``/``@definition`` object
    or the plain function) produced; ``KeyError`` if no loaded theory has one."""
    fn = getattr(fn, "fn", fn)
    module, qual = fn.__module__, fn.__qualname__
    for _, item in _items(theory, username):
        src = getattr(item, "source", None)
        if src and src.get("module") == module and src.get("function") == qual:
            return item.name
    raise KeyError(f"no exported item comes from {module}.{qual}")
