"""Modules of definitions and theorems: compile together, export as a HolPy theory file.

``compile_module(module)`` compiles the ``@definition`` and ``@theorem`` items of a Python
module in source order into one growing theory (see :mod:`session`); later items cite
earlier ones by their Python name. ``CompiledModule.save`` writes the result as a HolPy
theory JSON file with the same item format as the library, and :func:`recheck_theory`
loads such a file and has the kernel check every proof in it.
"""

from __future__ import annotations

import json
import types
from contextlib import contextmanager
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterator

from holpy.kernel import theory
from holpy.kernel.proof import Proof
from holpy.kernel.report import ProofReport
from holpy.kernel.thm import Thm
from holpy.logic import basic, context
from holpy.logic.pyproof import session
from holpy.logic.pyproof.api import LazyTheorem
from holpy.logic.pyproof.definitions import CompiledDefinition, LazyDefinition
from holpy.logic.pyproof.errors import CompiledTheorem, PyProofError
from holpy.logic.pyproof.report import ItemReport, ModuleReport
from holpy.server.items import export_term
from holpy.syntax import parser, printer
from holpy.syntax.settings import global_setting


def items_of(module: types.ModuleType | dict[str, Any]) -> list[Any]:
    """The ``@definition`` and ``@theorem`` objects of a module, in source order (one entry
    per item even if it is bound to several names)."""
    ns = vars(module) if isinstance(module, types.ModuleType) else module
    seen: dict[tuple[str, int], Any] = {}
    for v in ns.values():
        if isinstance(v, (LazyTheorem, LazyDefinition)):
            code = v.fn.__code__
            seen.setdefault((code.co_filename, code.co_firstlineno), v)
    return sorted(seen.values(), key=lambda t: t.fn.__code__.co_firstlineno)


@dataclass
class ModuleItem:
    """One compiled item and its two JSON forms."""
    name: str
    kind: str  # "def" or "thm"
    result: CompiledDefinition | CompiledTheorem | None
    line: int
    error: str = ""
    full: dict[str, Any] = field(default_factory=dict)  # with proof (theorems) / the definition
    statement: dict[str, Any] = field(default_factory=dict)  # a theorem without its proof

    @property
    def status(self) -> str:
        if self.error:
            return "error"
        return self.result.status if self.result is not None else "error"


class CompiledModule:
    """Result of :func:`compile_module`.

    Attributes
    ----------
    name : str
        Theory name used when saving.
    base : str
        The theory the module extends (its single import).
    items : list of ModuleItem
    report : ModuleReport
    """

    def __init__(self, name: str, base: str, thy: Any):
        self.name = name
        self.base = base
        self.thy = thy
        self.items: list[ModuleItem] = []
        self.order: list[str] = []  # names in dependency order (what the theory file needs)
        self.report: ModuleReport = ModuleReport([])

    def __getitem__(self, name: str) -> ModuleItem:
        return next(i for i in self.items if i.name == name)

    @contextmanager
    def active(self) -> Iterator[None]:
        """Make the module's theory (base plus its items) the current one."""
        saved = theory.thy
        theory.thy = self.thy
        try:
            yield
        finally:
            theory.thy = saved

    def check(self) -> dict[str, Thm]:
        """Have the kernel check every theorem of the module, in the module's theory.
        Conditional theorems are checked with their gaps allowed."""
        out: dict[str, Thm] = {}
        with self.active():
            for it in self.items:
                if isinstance(it.result, CompiledTheorem):
                    th = it.result.check(ProofReport())
                    out[it.name] = th
        return out

    def unsaveable(self) -> list[str]:
        """Items that cannot be written as proved theorems, with the reason."""
        out = []
        for it in self.items:
            if it.error:
                out.append(f"{it.name}: does not compile ({it.error.splitlines()[0]})")
            elif it.kind == "thm" and it.result.conditional:
                why = [f"line {g.lineno}: {g.kind}" for g in it.result.gaps]
                why += [f"rests on {n}" for n in it.result.rests_on]
                out.append(f"{it.name}: {it.status} ({'; '.join(why)})")
        return out

    def export(self, *, allow_unproved: bool = False) -> dict[str, Any]:
        """The theory file as a dict (JSON format of the HolPy library).

        A theorem with gaps (failed, ``by(sorry)``, ``...``) or that only rests on such a
        theorem is never written as proved. By default exporting such a module raises
        :class:`PyProofError` naming them; with ``allow_unproved=True`` they are written
        as statements without proof, like an axiom, and stay visible in the file as such.
        """
        bad = self.unsaveable()
        errors = [it for it in self.items if it.error]
        if errors or (bad and not allow_unproved):
            raise PyProofError(
                "cannot export a module with unproved items (pass allow_unproved=True to "
                "write them as statements without proofs):\n  " + "\n  ".join(bad))
        content = []
        by_name = {i.name: i for i in self.items}
        for it in (by_name[n] for n in self.order):
            conditional = it.kind == "thm" and it.result.conditional
            content.append(it.statement if conditional else it.full)
        return {"name": self.name,
                "description": f"Generated by pyproof from the module {self.name!r}.",
                "imports": [self.base], "content": content}

    def save(self, directory: str | Path, *, allow_unproved: bool = False) -> Path:
        """Write ``<directory>/<name>.json`` (see :meth:`export`)."""
        data = self.export(allow_unproved=allow_unproved)
        path = Path(directory) / f"{self.name}.json"
        path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        return path


def _theorem_json(ct: CompiledTheorem, line: int) -> tuple[dict[str, Any], dict[str, Any]]:
    extra = {v.name for v in ct.prop.get_vars()} - {p.name for p in ct.params}
    if extra:
        raise PyProofError(f"{ct.name}: free variables {sorted(extra)} that are not parameters")
    with global_setting(unicode=True):
        vars_ = {v.name: printer.print_type(v.T) for v in ct.params}
        statement = {"ty": "thm", "name": ct.name, "vars": vars_, "prop": export_term(ct.prop)}
        proof = sum((printer.export_proof_item(i) for i in ct.export().items), [])
    full = dict(statement, proof=proof, num_gaps=0)
    return full, statement


def compile_module(module: types.ModuleType | dict[str, Any], *, theory: str | None = None,
                   name: str | None = None, keep_going: bool = True) -> CompiledModule:
    """Compile the definitions and theorems of ``module`` into one theory.

    Parameters
    ----------
    module : module or dict
        Where the ``@definition`` / ``@theorem`` objects live; items are compiled in source
        order, each citing earlier ones by Python name (a forward citation compiles the
        cited item first).
    theory : str, optional
        The theory the module extends; by default the one named by the first item.
    name : str, optional
        Name of the theory file to write; by default the module's name.
    keep_going : bool
        A failed step becomes a gap instead of ending that item (as for one theorem).
        An item that does not compile at all is listed as an error and never aborts the rest.
    """
    items = items_of(module)
    base = theory or next((i.theory_name for i in items if i.theory_name), None)
    if base is None:
        raise PyProofError("compile_module: name the theory the module extends, "
                           "e.g. compile_module(mod, theory='nat')")
    if name is None:
        name = module.__name__.rsplit(".", 1)[-1] if isinstance(module, types.ModuleType) \
            else module.get("__name__", "pyproof_module").rsplit(".", 1)[-1]
    with session.Session(base) as s:
        result = CompiledModule(name, base, s.thy)
        for it in items:
            line = it.fn.__code__.co_firstlineno
            kind = "def" if isinstance(it, LazyDefinition) else "thm"
            if it.theory_name not in (None, base):
                result.items.append(ModuleItem(it.__name__, kind, None, line,
                                               error=f"{it.__name__} is stated in theory "
                                                     f"{it.theory_name!r}, the module extends {base!r}"))
                continue
            try:
                ct = s.get(it, keep_going)
            except PyProofError as err:
                result.items.append(ModuleItem(it.__name__, kind, None, line, error=str(err)))
                continue
            finally:
                context.set_context(None)
            mi = ModuleItem(it.__name__, kind, ct, line)
            if kind == "thm":
                mi.full, mi.statement = _theorem_json(ct, line)
            else:
                with global_setting(unicode=True):
                    mi.full = {"ty": "def", "name": ct.name,
                               "type": printer.print_type(ct.type),
                               "prop": export_term(ct.prop)}
            result.items.append(mi)
    names = {id(it): it.__name__ for it in items}
    result.order = [names[k] for k in s.done if k in names and not result[names[k]].error]
    result.report = _report_of(result)
    return result


def _report_of(mod: CompiledModule) -> ModuleReport:
    cts = {i.name: i.result for i in mod.items if isinstance(i.result, CompiledTheorem)}

    def roots(name: str, seen: set[str]) -> list[str]:
        out: list[str] = []
        for dep in (cts[name].rests_on if name in cts else []):
            if dep not in seen:
                seen.add(dep)
                out.append(dep)
                out += roots(dep, seen)
        return out

    rows = []
    for i in mod.items:
        if isinstance(i.result, CompiledTheorem):
            ct = i.result
            rows.append(ItemReport(i.name, ct.status, i.line,
                                   gaps=[f"line {g.lineno}: {g.kind}" for g in ct.gaps],
                                   cites=list(ct.cites), oracles=sorted(ct.oracles),
                                   rests_on=roots(i.name, {i.name})))
        elif i.result is not None:
            rows.append(ItemReport(i.name, "defined", i.line))
        else:
            rows.append(ItemReport(i.name, "error", i.line, error=i.error))
    return ModuleReport(rows)


def recheck_theory(name: str, *, username: str = "master") -> dict[str, str]:
    """Load the saved theory ``name`` and have the kernel check every proof in it.

    ``basic.load_theory`` trusts the file; this re-derives each theorem with
    :func:`theory.check_proof` in the theory as it stood before that item. Returns
    ``{theorem: "checked" | "assumed"}``; ``assumed`` is a statement without proof.

    Raises
    ------
    PyProofError
        If an item fails to parse, a proof does not check, has gaps, or proves another
        statement than the item claims.
    """
    basic.load_theory(name, limit="start", username=username)
    cache = basic.theory_cache[username][name]
    status: dict[str, str] = {}
    for item in cache["content"]:
        if item.error is not None:
            raise PyProofError(f"{name}: item {item.name!r} does not load: {item.error}")
        proof = getattr(item, "proof", None)
        if item.ty == "thm" and proof:
            with context.fresh_context(vars=item.vars):
                prf = Proof()
                for line in proof:
                    prf.insert_item(parser.parse_proof_rule(line))
            try:
                th = theory.check_proof(prf, ProofReport(), no_gaps=True)
            except Exception as err:
                raise PyProofError(f"{name}: the proof of {item.name!r} does not check: "
                                   f"{type(err).__name__} {err}") from None
            if th is None or th.prop != item.prop:
                raise PyProofError(f"{name}: the proof of {item.name!r} proves {th}, "
                                   f"not the stated {item.prop}")
            status[item.name] = "checked"
        elif item.ty in ("thm", "thm.ax"):
            status[item.name] = "assumed"
        theory.thy.unchecked_extend(item.get_extension())
    return status


__all__ = ["CompiledModule", "ModuleItem", "compile_module", "items_of", "recheck_theory"]
