"""Named imports: statements accepted from another prover, listed per source.

``by(hol_light("REAL_COMPLETE"))`` states a step that is not proved here but taken from the
named theorem of an outside system. It is a gap of kind ``"import"``: the theorem becomes
conditional, never counts as proved, and every report lists it under its source, so a
reader can decide how far to trust each source. Nothing is checked yet: each import carries
``verified: false`` and an empty certificate (the fields a later checker fills in: the
commit it checked against, the script, and the generated statement; a statement that
checked once is stored and stays usable without the outside tool, still shown as an import).

The rule: the claim of an import step must be the imported statement itself (up to HolPy's
notation and naming of variables). Anything merely derived from it is ours to prove from the
imported statement, with real steps, or to leave as ``by(sorry)``. Until a checking script
exists nothing enforces the rule; ``verified: false`` in every report line says so.

Sources are a registry: :func:`register_import_source` adds one (it returns the stub to put
in the proof source, as ``hol_light`` is). ``holpy/library/meta/imports.json`` maps library
theorems that are stored without a proof to the source they come from, so a library
statement cited by a proof is reported under that source instead of as "unproved".
"""

from __future__ import annotations

import ast
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable

from holpy.logic.pyproof.errors import PyProofError


@dataclass(frozen=True)
class ImportSource:
    """An outside system statements can be imported from."""
    name: str
    label: str = ""


IMPORT_SOURCES: dict[str, ImportSource] = {}


def register_import_source(name: str, label: str = "") -> Callable[..., Any]:
    """Register an import source; returns the stub for proof sources (``by(name("REF"))``)."""
    IMPORT_SOURCES[name] = ImportSource(name, label or name)

    def stub(*args: Any, **kwargs: Any) -> Any:
        raise RuntimeError(f"{name}(...) is proof syntax, not executable Python")
    stub.__name__ = name
    return stub


hol_light = register_import_source("hol_light", "HOL Light")


def certificate() -> dict[str, Any]:
    """The empty certificate of an unchecked import (see the module docstring)."""
    return {"checked_commit": None, "script": None, "generated": None}


@dataclass(frozen=True)
class ImportReason:
    """What ``by(hol_light("NAME", file=..., commit=...))`` says."""
    source: str
    name: str
    file: str = ""
    commit: str = ""

    def info(self) -> dict[str, Any]:
        return {"source": self.source, "name": self.name, "file": self.file,
                "commit": self.commit, "verified": False, "certificate": certificate()}

    def __str__(self) -> str:
        where = f", {self.file}" if self.file else ""
        return f"{self.source}:{self.name}{where}" + (f"@{self.commit}" if self.commit else "")


def parse_import(msg: ast.expr | None) -> ImportReason | None:
    """The import named by a ``by(source("NAME", ...))`` message, or ``None`` if the message
    is not one. A malformed call raises :class:`PyProofError` saying how to write it."""
    if not (isinstance(msg, ast.Call) and isinstance(msg.func, ast.Name) and msg.func.id == "by"
            and msg.args and isinstance(msg.args[0], ast.Call)
            and isinstance(msg.args[0].func, ast.Name)
            and msg.args[0].func.id in IMPORT_SOURCES):
        return None
    call = msg.args[0]
    src = call.func.id  # type: ignore[union-attr]
    spelled = f'by({src}("NAME", file="...", commit="..."))'
    strings = [a.value for a in call.args if isinstance(a, ast.Constant) and isinstance(a.value, str)]
    opts = {k.arg: k.value.value for k in call.keywords
            if k.arg in ("file", "commit") and isinstance(k.value, ast.Constant)
            and isinstance(k.value.value, str)}
    if (len(call.args) != 1 or len(strings) != 1 or not strings[0].strip()
            or len(call.keywords) != len(opts) or len(msg.args) != 1):
        raise PyProofError(f"line {msg.lineno}: an import names one theorem of the outside "
                           f"system as a string, optionally with file and commit: {spelled}\n"
                           "  the claim of this step must be that theorem itself (up to notation); "
                           "derive anything else from it, or leave by(sorry)")
    return ImportReason(src, strings[0], opts.get("file", ""), opts.get("commit", ""))


_TABLE = Path(__file__).resolve().parents[2] / "library" / "meta" / "imports.json"
_cache: dict[str, dict[str, Any]] | None = None


def library_imports() -> dict[str, dict[str, Any]]:
    """``{"theory.theorem": {"source": ..., "name": ..., "file": ...}}`` from
    ``holpy/library/meta/imports.json``: library statements stored without a proof and the outside
    system they come from. ``name`` is empty unless the library itself establishes it."""
    global _cache
    if _cache is None:
        try:
            data = json.loads(_TABLE.read_text(encoding="utf-8"))
        except FileNotFoundError:
            data = {}
        _cache = {k: v for k, v in data.items() if not k.startswith("_")}
    return _cache


def import_of(theory_name: str, theorem: str) -> dict[str, Any] | None:
    """The recorded source of a library theorem, if it has one."""
    return library_imports().get(f"{theory_name}.{theorem}")


__all__ = ["IMPORT_SOURCES", "ImportReason", "ImportSource", "certificate", "hol_light",
           "import_of", "library_imports", "parse_import", "register_import_source"]
