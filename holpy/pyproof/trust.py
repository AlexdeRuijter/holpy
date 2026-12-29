"""What a result rests on, grouped by source.

A conditional or oracle-backed result depends on things of different standing: a
deliberate ``sorry``, a statement nobody has proved, a statement imported from another
prover (``import:hol_light``), a step an oracle decided (``oracle:z3``). This module
sorts them into one group per source so a reader can judge each source on its own.

A group maps to entries ``{"name", "where", "via", ...}``: ``where`` is ``"gap"`` for a step
of the result itself (with its ``line``), ``"oracle step"`` for a step of the result an
oracle decided (group ``oracle:<name>``, with its ``line``), ``"library"`` for a library theorem it cites
(``via`` is ``"direct"`` or the cited theorem whose stored proof leads to it).
"""

from __future__ import annotations

import os
from typing import Any, Iterable

from holpy.pyproof import imports
from holpy.pyproof.errors import Gap

#: the order groups are shown in: gaps first, then sources of decreasing trust
ORDER = ("failed", "sorry", "unproved", "axiom")


def group_of_status(status: str, source: str = "") -> list[str]:
    """The groups a library theorem's status falls under (an oracle proof can use several)."""
    if status.startswith("oracle"):
        return ["oracle:" + o.strip() for o in status.split(":", 1)[1].split(",")]
    if status == "no proof":
        return [f"import:{source}" if source else "unproved"]
    if status == "gap":
        return ["sorry"]
    if status == "axiom":
        return ["axiom"]
    return [status]


def groups_of(gaps: Iterable[Gap], assumptions: Iterable[Any],
              oracle_steps: Iterable[tuple[int, str]] = ()) -> dict[str, list[dict[str, Any]]]:
    """Group the gaps of a result, its oracle steps ``(line, oracle)`` and the library
    theorems it rests on by source."""
    out: dict[str, list[dict[str, Any]]] = {}
    for line, oracle in oracle_steps:
        out.setdefault("oracle:" + oracle, []).append(
            {"where": "oracle step", "line": line, "name": ""})
    for g in gaps:
        if g.kind == "stated":  # proved elsewhere, not in this run
            continue
        if g.kind == "import":
            out.setdefault("import:" + g.info["source"], []).append(
                dict(g.info, where="gap", line=g.lineno))
        else:
            out.setdefault(g.kind, []).append({"where": "gap", "line": g.lineno, "name": ""})
    for a in assumptions:
        entry = {"name": a.name, "theory": a.theory, "where": "library", "via": a.via,
                 "status": a.status}
        if a.source:
            status, why = certificate_status(a.theory, a.name, a.source)
            entry.update(source=a.source, ref=a.ref, file=a.file, verified=status == "verified",
                         certificate=status, certificate_note=why)
        for grp in group_of_status(a.status, a.source):
            out.setdefault(grp, []).append(entry)
    return dict(sorted(out.items(), key=lambda kv: (_rank(kv[0]), kv[0])))


def certificate_status(theory_name: str, name: str, source: str) -> tuple[str, str]:
    """What the stored certificate of a library import is worth now (hashes only; the outside
    system is not run). Imported here so that proofs without imports never load the package."""
    from holpy.certificates import hol_light, lean, record
    from holpy.logic import basic
    global _CERTS
    if source in lean.SOURCES:
        key = f"{theory_name}.{name}"
        files = [basic.user_file(n) for n in basic.get_import_order([theory_name])]
        library = tuple((str(f), os.path.getmtime(f)) for f in files)
        if (key, library) not in _LEAN:
            _LEAN[key, library] = lean.recheck(key, imports.library_imports()[key])
        return _LEAN[key, library]
    if source != "hol_light":
        return "unverified", "no certificates for this source"
    if _CERTS is None:
        _CERTS = (record.load_certified(), hol_light.ConstMap())
    return record.recheck(f"{theory_name}.{name}", record.library_lookup, *_CERTS)


_CERTS = None
#: Lean results, since each reads every item of the theory; for the library files as they were
_LEAN: dict[Any, tuple[str, str]] = {}


def _rank(group: str) -> int:
    return ORDER.index(group) if group in ORDER else len(ORDER) + (0 if group.startswith("import") else 1)


def merge(own: dict[str, list[dict[str, Any]]],
          *deps: tuple[str, dict[str, list[dict[str, Any]]]]) -> dict[str, list[dict[str, Any]]]:
    """``own`` plus the groups of cited module theorems ``(name, groups)``, each entry marked
    ``through`` that theorem; an entry already present is not repeated."""
    out = {k: list(v) for k, v in own.items()}
    for dep, groups in deps:
        for grp, entries in groups.items():
            have = out.setdefault(grp, [])
            for e in entries:
                if e.get("through") is None and e.get("where") in ("gap", "oracle step"):
                    e = dict(e, through=dep, where=f"{e['where']} in {dep}")
                else:
                    e = dict(e, through=e.get("through") or dep)
                if all((x.get("name"), x.get("line"), x.get("through"), x.get("where"))
                       != (e.get("name"), e.get("line"), e.get("through"), e.get("where"))
                       for x in have):
                    have.append(e)
    return dict(sorted(out.items(), key=lambda kv: (_rank(kv[0]), kv[0])))


def describe(groups: dict[str, list[dict[str, Any]]]) -> list[str]:
    """One line per group: ``import:hol_light: REAL_COMPLETE (line 12), sup (realset)``."""
    lines = []
    for grp, entries in groups.items():
        parts = []
        for e in entries:
            if e["where"].startswith(("gap", "oracle step")):
                label = e.get("name") or e.get("through") or e["where"].split(" in ")[0]
                if e.get("file"):
                    label += f" ({e['file']})"
                tail = f"line {e['line']}" + (f", in {e['through']}" if e.get("through") else "")
                parts.append(f"{label} ({tail})")
            else:
                # a Lean proof of ours is not the theorem it starts from
                ref = "" if not e.get("ref") else (
                    f", our Lean proof, which mentions {e['ref']}" if e.get("source") == "lean"
                    else f" = {e['ref']}")
                if e.get("certificate"):
                    ref += " [verified]" if e["verified"] else f" [{e['certificate']}: {e['certificate_note']}]"
                tail = e["theory"] + ("" if e["via"] == "direct" else f", through {e['via']}")
                parts.append(f"{e['name']}{ref} ({tail})" + (
                    f" in {e['through']}" if e.get("through") else ""))
        lines.append(f"{grp}: " + "; ".join(parts))
    return lines


__all__ = ["certificate_status", "describe", "group_of_status", "groups_of", "merge"]
