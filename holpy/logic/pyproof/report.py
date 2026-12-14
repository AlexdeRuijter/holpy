"""Status report of a module of proofs: what is proved, conditional, unproved, and why."""

from __future__ import annotations

import types
from dataclasses import dataclass, field
from typing import Any

from holpy.logic.pyproof.api import LazyTheorem
from holpy.logic.pyproof.errors import CompiledTheorem, PyProofError


@dataclass
class ItemReport:
    """One theorem: ``status`` is proved / conditional / unproved / error."""
    name: str
    status: str
    line: int
    gaps: list[str] = field(default_factory=list)  # "line N: kind"
    cites: list[str] = field(default_factory=list)
    rests_on: list[str] = field(default_factory=list)  # conditional citations, transitively
    oracles: list[str] = field(default_factory=list)
    auto: list[str] = field(default_factory=list)  # "line N: solver" for each by(auto) step
    error: str = ""


@dataclass
class ModuleReport:
    items: list[ItemReport]

    def __getitem__(self, name: str) -> ItemReport:
        return next(i for i in self.items if i.name == name)

    def __str__(self) -> str:
        out = []
        for i in self.items:
            line = f"{i.status:<11} {i.name}"
            if i.gaps:
                line += f"  gaps: {', '.join(i.gaps)}"
            if i.rests_on:
                line += f"  rests on: {', '.join(i.rests_on)}"
            if i.oracles:
                line += f"  oracles: {', '.join(i.oracles)}"
            if i.auto:
                line += f"  auto: {', '.join(i.auto)}"
            if i.error:
                line += f"  {i.error.splitlines()[0]}"
            out.append(line)
        return "\n".join(out)


def theorems_of(module: types.ModuleType | dict[str, Any]) -> list[Any]:
    """The ``@theorem`` objects of a module, in source order."""
    ns = vars(module) if isinstance(module, types.ModuleType) else module
    seen: dict[tuple[str, int], LazyTheorem] = {}
    for v in ns.values():  # one entry per proof, even if bound to several names or wrapped twice
        if isinstance(v, LazyTheorem):
            code = v.fn.__code__
            seen.setdefault((code.co_filename, code.co_firstlineno), v)
    return sorted(seen.values(), key=lambda t: t.fn.__code__.co_firstlineno)


def report(module: types.ModuleType | dict[str, Any]) -> ModuleReport:
    """Compile every theorem of ``module`` (keep-going, so failed steps are listed as
    gaps) and report status and dependencies."""
    from holpy.logic.pyproof.module import compile_module, items_of
    if any(i.theory_name for i in items_of(module)):  # names a theory: one session
        return compile_module(module, keep_going=True).report
    cts: dict[str, CompiledTheorem] = {}
    items: list[ItemReport] = []
    for t in theorems_of(module):
        line = t.fn.__code__.co_firstlineno
        try:
            ct = t.compile(keep_going=True)
        except PyProofError as err:
            items.append(ItemReport(t.__name__, "error", line, error=str(err)))
            continue
        cts[t.__name__] = ct
        items.append(ItemReport(
            t.__name__, ct.status, line,
            gaps=[f"line {g.lineno}: {g.kind}" for g in ct.gaps], cites=list(ct.cites),
            oracles=sorted(ct.oracles), auto=[f"line {n}: {sv}" for n, sv in ct.auto_steps]))

    def roots(name: str, seen: set[str]) -> list[str]:
        ct = cts.get(name)
        out: list[str] = []
        for dep in (ct.rests_on if ct else []):
            if dep not in seen:
                seen.add(dep)
                out.append(dep)
                out += roots(dep, seen)
        return out
    for it in items:
        if it.name in cts:
            it.rests_on = roots(it.name, {it.name})
    return ModuleReport(items)
