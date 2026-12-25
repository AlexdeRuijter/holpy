"""Modules of definitions and theorems: compile together, export as a HolPy theory file.

``compile_module(module)`` compiles the ``@definition`` and ``@theorem`` items of a Python
module in source order into one growing theory (see :mod:`session`); later items cite
earlier ones by their Python name. ``CompiledModule.save`` writes the result as a HolPy
theory JSON file with the same item format as the library, and :func:`recheck_theory`
loads such a file and has the kernel check every proof in it.
"""

from __future__ import annotations

import difflib
import json
import types
from contextlib import contextmanager
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterable, Iterator

from holpy.kernel import theory
from holpy.kernel.proof import Proof
from holpy.kernel.report import ProofReport
from holpy.logic import basic, context
from holpy.pyproof import session
from holpy.proofs import levels
from holpy.pyproof.api import LazyTheorem
from holpy.pyproof.registries import reachable, scoped
from holpy.pyproof.definitions import CompiledDefinition, LazyDefinition
from holpy.pyproof.errors import CompiledTheorem, PyProofError
from holpy.pyproof.inherited import Inherited, inherited_of
from holpy.pyproof.provenance import source_dict
from holpy.pyproof.structures import Member, Structure, StructureItem, analyse
from holpy.pyproof.report import ItemReport, ModuleReport
from holpy.pyproof.trust import groups_of, merge
from holpy.server.items import export_term
from holpy.syntax import parser, printer
from holpy.syntax.settings import global_setting


def _line(v: Any) -> int:
    return v.line if isinstance(v, StructureItem) else v.fn.__code__.co_firstlineno


def items_of(module: types.ModuleType | dict[str, Any]) -> list[Any]:
    """The ``@definition`` and ``@theorem`` objects and the ``Structure`` classes of a
    module, in source order (one entry per item even if it is bound to several names)."""
    ns = vars(module) if isinstance(module, types.ModuleType) else module
    here = ns.get("__name__")
    seen: dict[tuple[str, int], Any] = {}
    for v in ns.values():
        if isinstance(v, (LazyTheorem, LazyDefinition)):
            code = v.fn.__code__
            seen.setdefault((code.co_filename, code.co_firstlineno), v)
        elif isinstance(v, type) and issubclass(v, Structure) and v is not Structure:
            seen.setdefault((v.__module__, hash(v)), StructureItem(v))
    for item in [v for v in seen.values() if isinstance(v, StructureItem)]:
        for anc in analyse(item.cls).ancestors():  # an imported structure brings its bases
            seen.setdefault((anc.cls.__module__, hash(anc.cls)), StructureItem(anc.cls))

    def key(v: Any) -> tuple[int, int, str, int]:
        if isinstance(v, StructureItem) and v.cls.__module__ != here:
            # an imported structure comes first, ancestors before descendants
            return (0, len(analyse(v.cls).ancestors()), v.cls.__module__, v.line)
        return (1, 0, "", _line(v))
    return sorted(seen.values(), key=key)


@dataclass
class ModuleItem:
    """One compiled item and its two JSON forms."""
    name: str
    kind: str  # "def" or "thm"
    result: CompiledDefinition | CompiledTheorem | None
    line: int
    error: str = ""
    source: dict[str, Any] = field(default_factory=dict)  # module, function, line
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

    def check(self) -> dict[str, "Verdict"]:
        """Have the kernel check every proved theorem *as exported*: its JSON proof is parsed
        back and checked in the module's theory, and the verdict (oracles, trusted macros)
        is computed from that, then compared with this module's own report. Conditional
        theorems are ``assumed``.

        Raises
        ------
        PyProofError
            If a proof does not check, proves another statement, or uses an oracle or
            trusted macro that the report does not declare.
        """
        return {it.name: self.check_item(it) for it in self.items
                if isinstance(it.result, CompiledTheorem)}

    def check_item(self, it: ModuleItem) -> "Verdict":
        """:meth:`check` for one theorem."""
        ct = it.result
        assert isinstance(ct, CompiledTheorem)
        if ct.conditional or ct.is_axiom or ct.is_stated:
            return Verdict("assumed")
        with self.active():
            v = _verdict_of_proof(it.name, {p.name: p.T for p in ct.params},
                                  it.full["proof"], ct.prop)
        if (v.oracles or v.macros) and not ct.oracles:
            raise PyProofError(
                f"{it.name}: the kernel found oracles {list(v.oracles)} / trusted "
                f"macros {list(v.macros)} in the exported proof, but the report "
                "declares none")
        return v

    def size_comparison(self, library: dict[str, str]) -> str:
        """Table of this module's theorems against the stored library proofs of the same
        facts: ``library`` maps the name of an item here to the library theorem it re-proves.
        Columns: stored proof lines and kernel steps for both, and the ratio of kernel steps
        (pyproof / library); a library proof that uses an oracle says which."""
        rows = [f"{'theorem':<30}{'pyproof':>16}{'library':>16}{'ratio':>7}  library trust",
                f"{'':<30}{'stored/kernel':>16}{'stored/kernel':>16}"]
        with self.active():
            for it in self.items:
                lib_name = library.get(it.name)
                z = self.report[it.name].sizes if lib_name else None
                if not (lib_name and z):
                    continue
                lib = library_sizes(lib_name)
                if lib is None:
                    rows.append(f"{it.name:<30}{z['stored']:>8}/{z['kernel']:<7}"
                                f"{'(not re-checkable)':>16}")
                    continue
                trust = _trust(lib)
                rows.append(f"{it.name:<30}{z['stored']:>8}/{z['kernel']:<7}"
                            f"{lib['stored']:>8}/{lib['kernel']:<7}"
                            f"{z['kernel'] / max(lib['kernel'], 1):>7.2f}  {trust}")
        return "\n".join(rows)

    def unsaveable(self) -> list[str]:
        """Items that cannot be written as proved theorems, with the reason."""
        out = []
        for it in self.items:
            if it.error:
                out.append(f"{it.name}: does not compile ({it.error.splitlines()[0]})")
            elif it.kind == "thm" and it.result.reproves:
                out.append(f"{it.name}: re-proves the stored theorem of "
                           f"{it.result.reproves}; store the proof in that file")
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
        reproofs = [it.name for it in self.items if not it.error and it.kind == "thm"
                    and it.result.reproves]
        if reproofs:
            raise PyProofError("cannot export re-proofs of stored theorems; store each proof "
                               "in the theory file that has the theorem: " + ", ".join(reproofs))
        stated = [it.name for it in self.items if not it.error and it.kind == "thm"
                  and it.result.is_stated]
        if stated:
            raise PyProofError(f"cannot export a module compiled with only=...: the proofs of "
                               f"{len(stated)} theorem(s) were left out ({', '.join(stated[:5])}"
                               f"{', ...' if len(stated) > 5 else ''})")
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
        path.parent.mkdir(parents=True, exist_ok=True)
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
    if ct.is_axiom:  # no proof is intended: a library axiom item, listed by every report
        axiom = dict(statement, ty="thm.ax")
        return axiom, axiom
    full = dict(statement, proof=proof, num_gaps=0)
    return full, statement


def _assumptions_json(a: Any) -> dict[str, str]:
    out = {"name": a.name, "theory": a.theory, "status": a.status, "via": a.via}
    if a.source:
        out.update(source=a.source, ref=a.ref, file=a.file)
    return out


def compile_module(module: types.ModuleType | dict[str, Any], *, theory: str | None = None,
                   name: str | None = None, keep_going: bool = True,
                   only: Iterable[str] | None = None) -> CompiledModule:
    with scoped(reachable(module)):  # only this module's registrations (and its imports')
        return _compile_module(module, theory=theory, name=name, keep_going=keep_going,
                               only=only)


def _compile_module(module: types.ModuleType | dict[str, Any], *, theory: str | None = None,
                    name: str | None = None, keep_going: bool = True,
                    only: Iterable[str] | None = None) -> CompiledModule:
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
    only : names, optional
        Compile the proofs of these theorems alone. The other theorems up to the last of them
        are taken as stated (status ``"stated"``), so a proof in a long module is tried in
        the time it takes itself. Such a module cannot be exported.
    """
    items = items_of(module)
    base = theory or next((i.theory_name for i in items if i.theory_name), None)
    if base is None:
        raise PyProofError("compile_module: name the theory the module extends, "
                           "e.g. compile_module(mod, theory='nat')")
    if name is None:
        name = module.__name__.rsplit(".", 1)[-1] if isinstance(module, types.ModuleType) \
            else module.get("__name__", "pyproof_module").rsplit(".", 1)[-1]
    with session.Session(base, None if only is None else set(only)) as s:
        result = CompiledModule(name, base, s.thy)
        members: list[Any] = []
        for top in items:
            members += top.expand() if isinstance(top, StructureItem) else [top]
        if s.only is not None:
            members = _up_to(members, s.only, name)
        for it in members:
            line = it.line if isinstance(it, Member) else it.fn.__code__.co_firstlineno
            kind = it.kind if isinstance(it, Member) else (
                "def" if isinstance(it, LazyDefinition) else "thm")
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
            src = it.source() if isinstance(it, Member) else source_dict(it.fn)
            mi = ModuleItem(ct.name, kind, ct, line, source=src)
            if kind == "thm":
                mi.full, mi.statement = _theorem_json(ct, line)
            else:
                with global_setting(unicode=True):
                    if ct.equations:  # recursive: a library `fun` item
                        mi.full = {"ty": "def.ind", "name": ct.name,
                                   "type": printer.print_type(ct.type),
                                   "rules": [{"prop": export_term(e)} for e in ct.equations]}
                    else:
                        mi.full = {"ty": "def", "name": ct.name,
                                   "type": printer.print_type(ct.type),
                                   "prop": export_term(ct.prop)}
            mi.full["source"] = mi.source
            if kind == "thm" and not ct.is_stated:
                with result.active():
                    mi.full["assumptions"] = [_assumptions_json(a) for a in ct.assumptions(
                        exclude={x.__name__ for x in members})]
            if kind == "thm" and ct.auto_steps:  # steps by(auto) closed: the proof stores the
                # solver's result; the source keeps by(auto)
                mi.full["auto"] = [{"line": n, "solver": sv} for n, sv in ct.auto_steps]
            if kind == "thm" and ct.automation:  # library theorems automation cited unnamed
                mi.full["automation"] = [sc.as_json() for sc in ct.automation]
            if mi.statement:
                mi.statement["source"] = mi.source
            result.items.append(mi)
    names = {id(it): it.__name__ for it in members}
    result.order = [names[k] for k in s.done if k in names and not result[names[k]].error]
    result.report = _report_of(result)
    return result


def _up_to(members: list[Any], only: set[str], module: str) -> list[Any]:
    """The items up to the last one named in ``only``; the names must exist."""
    names = [m.__name__ for m in members]
    for n in sorted(only - set(names)):
        near = difflib.get_close_matches(n, names, n=3)
        raise PyProofError(f"{module} has no theorem or definition `{n}`"
                           + (f" (nearest: {', '.join(near)})" if near else ""))
    return members[:max((i for i, n in enumerate(names) if n in only), default=-1) + 1]


def _sizes(mod: CompiledModule, ct: CompiledTheorem) -> dict[str, Any]:
    """Size of a proof at each level: source steps, stored proof items, kernel steps."""
    from collections import Counter
    from holpy.kernel.report import ProofReport
    rpt = ProofReport()
    try:
        with mod.active():
            ct.check(rpt)
    except Exception:  # a failed check is reported elsewhere; sizes stay empty
        return {}
    items = ct.export().items
    return {"source": ct.steps, "stored": len(items), "kernel": rpt.steps,
            "thm": rpt.thm_steps, "prim": rpt.prim_steps, "macro": rpt.macro_steps,
            "rules": dict(Counter(it.rule for it in items))}


def _report_of(mod: CompiledModule) -> ModuleReport:
    cts = {i.name: i.result for i in mod.items if isinstance(i.result, CompiledTheorem)}

    def reach(field_: str, name: str, seen: set[str]) -> list[str]:
        out: list[str] = []
        for dep in (getattr(cts[name], field_) if name in cts else []):
            if dep not in seen:
                seen.add(dep)
                out.append(dep)
                out += reach(field_, dep, seen)
        return out

    def roots(name: str, seen: set[str]) -> list[str]:
        return reach("rests_on", name, seen)

    own = {i.name: groups_of(i.result.gaps, [Inherited(**a) for a in (i.full or {}).get(
        "assumptions", [])], i.result.oracle_steps)
           for i in mod.items if isinstance(i.result, CompiledTheorem)}
    rows = []
    for i in mod.items:
        if isinstance(i.result, CompiledTheorem):
            ct = i.result
            assumed = [Inherited(**a) for a in (i.full or {}).get("assumptions", [])]
            deps = roots(i.name, {i.name})
            # what it rests on includes what every theorem it cites rests on, proved or not
            groups = merge(own[i.name], *((d, own[d]) for d in reach("cites", i.name, {i.name})
                                          if d in own))
            if groups and i.kind == "thm":  # the saved JSON says what the result rests on
                i.full["rests_on_sources"] = groups
                if i.statement:
                    i.statement["rests_on_sources"] = groups
            rows.append(ItemReport(i.name, ct.status, i.line, groups=groups,
                                   gaps=[f"line {g.lineno}: {g.kind}" for g in ct.gaps],
                                   cites=list(ct.cites), oracles=sorted(ct.oracles),
                                   auto=[f"line {n}: {sv}" for n, sv in ct.auto_steps],
                                   automation=list(ct.automation), rests_on=deps, assumptions=assumed,
                                   sizes=_sizes(mod, ct) if i.kind == "thm"
                                   and not ct.is_stated else {}))
        elif i.result is not None:
            rows.append(ItemReport(i.name, "defined", i.line))
        else:
            rows.append(ItemReport(i.name, "error", i.line, error=i.error))
    return ModuleReport(rows)


def library_sizes(name: str, username: str = "master") -> dict[str, Any] | None:
    """Size of the stored library proof of the theorem ``name`` (any loaded theory), in the
    units of the module report: stored proof lines, kernel steps with its split, the oracle
    rules found in it. ``None`` if no loaded theory has a proof for ``name``."""
    for entry in basic.theory_cache.get(username, {}).values():
        for item in entry.get("content", []):
            proof = getattr(item, "proof", None)
            if getattr(item, "ty", None) == "thm" and item.name == name and proof:
                rpt = ProofReport()
                try:
                    from holpy.server.server import parse_proof  # handles subproofs, variables
                    with context.fresh_context(vars=item.vars):
                        prf = parse_proof(proof, check=False).prf
                    theory.check_proof(prf, rpt, no_gaps=False)
                except Exception:  # e.g. a proof that only parses in the theory before it
                    return None
                from collections import Counter
                return {"stored": len(proof), "kernel": rpt.steps, "thm": rpt.thm_steps,
                        "prim": rpt.prim_steps, "macro": rpt.macro_steps,
                        "oracles": sorted({r for _, r in levels.oracles(proof)}),
                        "rules": dict(Counter(line["rule"] for line in proof))}
    return None


def _trust(lib: dict[str, Any]) -> str:
    """What a library proof relies on beyond the kernel's primitive rules."""
    parts = list(lib["oracles"])
    if lib["macro"]:
        parts.append(f"{lib['macro']} macro step(s) evaluated")
    return ", ".join(parts) or "-"


def compare_sizes(pairs: dict[str, tuple[Any, str]]) -> str:
    """Table of single pyproofs against the stored library proofs of the same theorems.

    ``pairs`` maps a label to ``(theorem, library_name)`` where ``theorem`` is a
    ``@theorem`` object (compiled here in its own theory) or a :class:`CompiledTheorem`; the
    theory it states must be the one the library theorem lives in or extend it."""
    rows = [f"{'theorem':<30}{'pyproof':>16}{'library':>16}{'ratio':>7}  library trust",
            f"{'':<30}{'stored/kernel':>16}{'stored/kernel':>16}"]
    for label, (th, lib_name) in pairs.items():
        ct = th.compile() if hasattr(th, "compile") else th
        rpt = ProofReport()
        ct.check(rpt)
        stored = len(ct.export().items)
        lib = library_sizes(lib_name)
        mine = f"{stored:>8}/{rpt.steps:<7}"
        if lib is None:
            rows.append(f"{label:<30}{mine}{'(not re-checkable)':>16}")
            continue
        rows.append(f"{label:<30}{mine}{lib['stored']:>8}/{lib['kernel']:<7}"
                    f"{rpt.steps / max(lib['kernel'], 1):>7.2f}  "
                    f"{_trust(lib)}")
    return "\n".join(rows)


@dataclass(frozen=True)
class Verdict:
    """What the kernel says about one theorem of a saved theory.

    ``status`` is ``"checked"`` (the proof was parsed back from the file and the kernel
    accepted it with no gaps, proving exactly the stated proposition) or ``"assumed"``
    (a statement without proof). ``oracles`` are the oracle rules (``levels.ORACLES``)
    found in the proof; ``macros`` the macros the kernel evaluated instead of expanding.
    A theorem is fully kernel-checked iff both are empty.
    """
    status: str
    oracles: tuple[str, ...] = ()
    macros: tuple[str, ...] = ()
    #: Library theorems the proof rests on that the library does not fully prove
    #: (:class:`~holpy.pyproof.inherited.Inherited`), cited directly or reached
    #: through cited theorems. Empty ``oracles`` and ``macros`` say the proof itself
    #: trusts nothing; this says what the theorems it cites trust.
    inherited: tuple[Inherited, ...] = ()

    @property
    def trusted(self) -> bool:
        return bool(self.oracles or self.macros)

    @property
    def inherited_oracles(self) -> tuple[Inherited, ...]:
        """The inherited theorems that are backed by an oracle such as ``z3``."""
        return tuple(d for d in self.inherited if d.oracle)

    @property
    def self_contained(self) -> bool:
        """Checked, nothing trusted, and nothing unproved inherited from the library."""
        return self.status == "checked" and not self.trusted and not self.inherited

    def describe(self) -> str:
        """The verdict in words, inherited dependencies included (oracle-backed marked)."""
        if self.status != "checked":
            return "assumed: a statement without proof"
        own = "kernel-checked, no oracle and no trusted macro in the proof" if not self.trusted else (
            "kernel-checked, but the proof uses " + ", ".join(
                [f"oracle {o}" for o in self.oracles]
                + [f"trusted macro {m}" for m in self.macros if m not in self.oracles]))
        if not self.inherited:
            return own + "; every library theorem it rests on is proved"
        lines = [own + f"; rests on {len(self.inherited)} library theorems that are not fully "
                 f"proved ({len(self.inherited_oracles)} backed by an oracle):"]
        lines += [f"  {'[oracle] ' if d.oracle else ''}{d}" for d in self.inherited]
        return "\n".join(lines)


def _verdict_of_proof(name: str, vars_: dict[str, Any], proof: list[dict[str, Any]],
                      prop: Any, exclude: Iterable[str] = ()) -> Verdict:
    """Parse ``proof`` (JSON lines) back, check it in the current theory, compare."""
    line: dict[str, Any] = {}
    try:
        with context.fresh_context(vars=vars_):
            prf = Proof()
            for line in proof:
                prf.insert_item(parser.parse_proof_rule(line))
    except Exception as err:
        raise PyProofError(f"{name}: line {line.get('id')} of the stored proof does not read "
                           f"back: {type(err).__name__} {str(err).splitlines()[0]}\n"
                           f"  {line.get('rule')}: {line.get('args')}") from None
    rpt = ProofReport()
    try:
        th = theory.check_proof(prf, rpt, no_gaps=True)
    except Exception as err:
        raise PyProofError(f"{name}: the proof does not check: "
                           f"{type(err).__name__} {err}") from None
    if th is None or th.prop != prop:
        raise PyProofError(f"{name}: the proof proves {th}, not the stated {prop}")
    found = sorted({rule for _, rule in levels.oracles(proof)})
    return Verdict("checked", tuple(found), tuple(sorted(rpt.macros_eval)),
                   inherited_of(rpt.th_names, exclude=exclude))


def recheck_theory(name: str, *, username: str = "master") -> dict[str, Verdict]:
    """Load the saved theory ``name`` and have the kernel check every proof in it.

    ``basic.load_theory`` trusts the file; this re-derives each theorem with
    :func:`theory.check_proof` in the theory as it stood before that item. Returns
    ``{theorem: Verdict}``: status ``checked`` or ``assumed`` (a statement without proof),
    and the oracles and trusted macros found in the *reloaded* proof, so the verdict does
    not depend on pyproof's own bookkeeping.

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
            status[item.name] = _verdict_of_proof(f"{name}: {item.name!r}", item.vars, proof,
                                                  item.prop)
        elif item.ty in ("thm", "thm.ax"):
            status[item.name] = Verdict("assumed")
        theory.thy.unchecked_extend(item.get_extension())
    return status


__all__ = ["CompiledModule", "ModuleItem", "Verdict", "compile_module", "compare_sizes", "items_of", "library_sizes",
           "recheck_theory"]
