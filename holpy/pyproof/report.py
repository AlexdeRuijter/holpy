"""Status report of a module of proofs: what is proved, conditional, unproved, and why."""

from __future__ import annotations

import types
from dataclasses import dataclass, field
from typing import Any

from holpy.pyproof.api import LazyTheorem
from holpy.pyproof.errors import CompiledTheorem, PyProofError
from holpy.pyproof.trust import describe, groups_of


@dataclass
class ItemReport:
    """One theorem: ``status`` is proved / conditional / unproved / axiom / error, or
    stated (its proof was left out, ``compile_module(only=...)``)."""
    name: str
    status: str
    line: int
    gaps: list[str] = field(default_factory=list)  # "line N: kind"
    cites: list[str] = field(default_factory=list)
    rests_on: list[str] = field(default_factory=list)  # conditional citations, transitively
    oracles: list[str] = field(default_factory=list)
    auto: list[str] = field(default_factory=list)  # "line N: solver" for each by(auto) step
    #: per resolver step: library theorems its proof cites that the source does not name,
    #: by tactic (basis.StepCites); see :mod:`holpy.pyproof.basis`
    automation: list[Any] = field(default_factory=list)
    error: str = ""
    #: library theorems the proof rests on that the library does not fully prove
    #: (``inherited.Inherited``), transitively; empty for a self-contained proof
    assumptions: list[Any] = field(default_factory=list)
    #: what the result rests on, grouped by source (``sorry``, ``unproved``, ``import:hol_light``,
    #: ``oracle:z3``, ...): its own gaps and the library theorems it cites, directly and
    #: through the theorems of the module it cites; see :mod:`holpy.pyproof.trust`
    groups: dict[str, list[dict[str, Any]]] = field(default_factory=dict)
    #: size statistics (theorems only): source ``assert`` steps, stored proof items, steps the
    #: kernel counts when it checks the proof (macros expanded), the split of those, and the
    #: stored items by rule
    sizes: dict[str, Any] = field(default_factory=dict)


@dataclass
class ModuleReport:
    items: list[ItemReport]

    def __getitem__(self, name: str) -> ItemReport:
        return next(i for i in self.items if i.name == name)

    def names(self) -> list[str]:
        return [i.name for i in self.items]

    def size_table(self) -> str:
        """One line per theorem: source steps, stored items, kernel steps (theorem
        applications / primitive / evaluated macros) and the three most used stored rules."""
        out = [f"{'theorem':<32}{'source':>7}{'stored':>8}{'kernel':>8}{'thm':>6}{'prim':>6}"
               f"{'macro':>6}  top rules"]
        for i in self.items:
            z = i.sizes
            if not z:
                continue
            top = ", ".join(f"{r} {n}" for r, n in sorted(z["rules"].items(),
                                                         key=lambda kv: -kv[1])[:3])
            out.append(f"{i.name:<32}{z['source']:>7}{z['stored']:>8}{z['kernel']:>8}"
                       f"{z['thm']:>6}{z['prim']:>6}{z['macro']:>6}  {top}")
        return "\n".join(out)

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
            if i.assumptions:
                line += f"  assumes: {', '.join(a.name for a in i.assumptions)}"
            if i.automation:
                n = len({t for sc in i.automation for ns in sc.cites.values() for t in ns})
                out_ = sorted({f"{t}: {x}" for sc in i.automation for t, x in sc.outside})
                line += f"  automation cites {n} unnamed"
                if out_:
                    line += f" ({len(out_)} outside basis: {', '.join(out_)})"
            if i.error:
                line += f"  {i.error.splitlines()[0]}"
            out.append(line)
            out += [f"    rests on {d}" for d in describe(i.groups)]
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
    from holpy.pyproof.module import compile_module, items_of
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
            oracles=sorted(ct.oracles), auto=[f"line {n}: {sv}" for n, sv in ct.auto_steps],
            automation=list(ct.automation), groups=groups_of(ct.gaps, (), ct.oracle_steps)))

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
