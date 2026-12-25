"""Strict checking of a pyproof module, for CI: ``python -m holpy.pyproof check mod``.

Exits non-zero when any item does not compile, any step failed, or (unless
``--allow-unproved``) any theorem rests on ``by(sorry)`` or is a statement only (axioms
declared with ``by(axiom)`` pass but are listed; ``--no-assumptions`` fails on them); the
exported proofs are then re-checked by the kernel.

``--only NAME`` compiles the proof of that theorem alone, with the theorems before it as
stated. ``--jobs 4`` splits the proofs over four processes, each of which takes the theorems of
the others as stated; that the theorems do not cite each other in a circle is checked at the end.
"""

from __future__ import annotations

import argparse
import importlib
import inspect
import multiprocessing
import sys
import warnings
from concurrent.futures import ProcessPoolExecutor
from typing import Any, Iterable

from holpy.pyproof.api import LazyTheorem
from holpy.pyproof.errors import CompiledTheorem, PyProofError, PyProofWarning
from holpy.pyproof.module import CompiledModule, compile_module, items_of
from holpy.pyproof.structures import StructureItem
from holpy.pyproof.trust import describe


def check_module(module: Any, *, theory: str | None = None,
                 allow_unproved: bool = False, no_assumptions: bool = False,
                 allow_import: tuple[str, ...] = (),
                 info: list[str] | None = None, only: Iterable[str] | None = None) -> list[str]:
    """Problems with ``module`` (empty when it passes): items that do not compile, failed
    steps, unproved items (unless allowed), and anything the kernel rejects on re-checking
    the exported proofs. A theorem that rests on library theorems the library does not
    prove is listed in ``info`` (one line each); with ``no_assumptions`` it is a problem, unless
    the statement is recorded as imported from a source named in ``allow_import``, and so is
    every oracle step (``by(z3)``) of the module, which is otherwise listed in ``info``. An import
    step (``by(hol_light(...))``) in the module is a problem unless its source is allowed.
    With ``only``, the proofs of these theorems alone are compiled (see
    :func:`compile_module`)."""
    return _check(module, theory, allow_unproved, no_assumptions, allow_import, info, only)[0]


def _check(module: Any, theory: str | None, allow_unproved: bool, no_assumptions: bool,
           allow_import: tuple[str, ...], info: list[str] | None, only: Iterable[str] | None
           ) -> tuple[list[str], CompiledModule]:
    problems: list[str] = []
    with warnings.catch_warnings():  # listed below, with the item they belong to
        warnings.simplefilter("ignore", PyProofWarning)
        cm = compile_module(module, theory=theory, only=only)
    for it in cm.items:
        if getattr(it.result, "is_stated", False):
            continue
        if it.error:
            problems.append(f"{it.name}: does not compile: {_full(it.error)}")
            continue
        if info is not None:
            info += [f"{it.name}: line {line}: warning: {msg}"
                     for line, msg in getattr(it.result, "warnings", [])]
        for a in (it.full or {}).get("assumptions", []):
            line = f"{it.name}: assumes {a['name']} ({a['theory']}): {a['status']}" + (
                "" if a["via"] == "direct" else f", through {a['via']}")
            if a.get("source"):
                line += f" [import:{a['source']}]"
            if no_assumptions and a.get("source") not in allow_import:
                problems.append(line)
            elif info is not None:
                info.append(line)
        if info is not None and it.name in cm.report.names():
            info += [f"{it.name}: rests on {d}" for d in describe(cm.report[it.name].groups)]
        if no_assumptions and it.name in cm.report.names():  # library axioms are listed above
            for e in cm.report[it.name].groups.get("axiom", []):
                if e["where"].startswith("gap"):
                    problems.append(f"{it.name}: assumes axiom {e.get('through') or it.name} (module)")
        if no_assumptions:  # an oracle step of the module is trusted like an oracle proof
            for line, oracle in getattr(it.result, "oracle_steps", []):
                problems.append(f"{it.name}: line {line}: oracle:{oracle} (step not "
                                "checked by the kernel)")
        gaps = getattr(it.result, "gaps", [])
        for g in gaps:
            if g.kind == "axiom":  # no proof is intended; listed, never a problem by itself
                continue
            if g.kind == "import":
                if g.info["source"] not in allow_import:
                    problems.append(f"{it.name}: line {g.lineno}: import:{g.info['source']}: "
                                    f"{g.info['name']} (allow with --allow-import {g.info['source']})")
            elif g.kind == "failed" or not allow_unproved:
                problems.append(f"{it.name}: line {g.lineno}: {g.kind}: "
                                f"{_full(g.message)}".rstrip(": "))
        if not gaps and not allow_unproved and getattr(it.result, "conditional", False) and any(
                not _only_allowed_imports(cm, d, allow_import) for d in it.result.rests_on):
            problems.append(f"{it.name}: rests on {', '.join(it.result.rests_on) or 'unproved items'}")
    for it in cm.items:  # each stored proof, read back
        if isinstance(it.result, CompiledTheorem):
            try:
                cm.check_item(it)
            except PyProofError as err:
                problems.append(f"kernel re-check: {_full(str(err))}")
    return problems, cm


# ---------------------------------------------------------------------------- several processes

def _theorems(module: Any) -> list[tuple[str, int]]:
    """The theorems of ``module`` outside structures, with the lengths of their sources."""
    return [(it.__name__, len(inspect.getsourcelines(it.fn)[0])) for it in items_of(module)
            if not isinstance(it, StructureItem) and isinstance(it, LazyTheorem)]


def _shares(theorems: list[tuple[str, int]], n: int) -> list[list[str]]:
    """The names in at most ``n`` shares of about the same length of source."""
    shares: list[list[str]] = [[] for _ in range(n)]
    load = [0] * n
    for name, size in sorted(theorems, key=lambda t: -t[1]):
        k = load.index(min(load))
        shares[k].append(name)
        load[k] += size
    return [s for s in shares if s]


def _share(module: str, theory: str | None, allow_unproved: bool, no_assumptions: bool,
           allow_import: tuple[str, ...], only: list[str]
           ) -> tuple[list[str], list[str], dict[str, list[str]]]:
    """The problems and infos of ``only``, and what each of its theorems cites."""
    info: list[str] = []
    problems, cm = _check(importlib.import_module(module), theory, allow_unproved,
                          no_assumptions, allow_import, info, only)
    return problems, info, {it.name: list(it.result.cites) for it in cm.items
                            if isinstance(it.result, CompiledTheorem)
                            and not it.result.is_stated}


def _circle(cites: dict[str, list[str]]) -> list[str]:
    """Theorems that cite each other in a circle, or ``[]``."""
    done: set[str] = set()
    for start in cites:
        path: list[str] = []
        todo: list[tuple[str, bool]] = [(start, False)]
        while todo:
            name, leave = todo.pop()
            if leave:
                path.pop()
                done.add(name)
            elif name in path:
                return path[path.index(name):] + [name]
            elif name not in done and name in cites:
                path.append(name)
                todo += [(name, True)] + [(c, False) for c in cites[name]]
    return []


def check_in_parallel(module: str, jobs: int, *, theory: str | None = None,
                      allow_unproved: bool = False, no_assumptions: bool = False,
                      allow_import: tuple[str, ...] = (), info: list[str] | None = None,
                      only: Iterable[str] | None = None) -> list[str]:
    """:func:`check_module` for the module named ``module``, in ``jobs`` processes."""
    mod = importlib.import_module(module)
    theorems = _theorems(mod)
    wanted = None if only is None else set(only)
    shares = _shares([t for t in theorems if wanted is None or t[0] in wanted], 2 * jobs)
    rest = [m.__name__ for it in items_of(mod)
            for m in (it.expand() if isinstance(it, StructureItem) else [it])
            if m.__name__ not in dict(theorems)]
    if wanted is not None:
        rest = sorted(wanted - set(dict(theorems)))  # definitions, structures, unknown names
    if rest:
        shares.append(rest)
    problems: list[str] = []
    infos: list[str] = []
    cites: dict[str, list[str]] = {}
    with ProcessPoolExecutor(jobs, mp_context=multiprocessing.get_context("spawn")) as pool:
        for p, i, c in pool.map(_share, *zip(*[
                (module, theory, allow_unproved, no_assumptions, allow_import, share)
                for share in shares])):
            problems += p
            infos += i
            cites.update(c)
    order = {name: k for k, (name, _) in enumerate(theorems)}

    def place(line: str) -> int:
        return order.get(line.removeprefix("kernel re-check: ").split(":")[0], -1)
    if info is not None:
        info += sorted(dict.fromkeys(infos), key=place)
    problems = sorted(dict.fromkeys(problems), key=place)
    if circle := _circle(cites):
        problems.append(f"these theorems cite each other in a circle: {' -> '.join(circle)}")
    return problems


def _full(message: str) -> str:
    """The whole message of a failure, its detail lines indented under the problem line:
    the first line says where, the rest says what was needed and what was found."""
    lines = (message or "").rstrip().splitlines() or [""]
    return "\n".join([lines[0], *("  " + ln for ln in lines[1:])])


def _only_allowed_imports(cm: Any, name: str, allow_import: tuple[str, ...]) -> bool:
    """Whether the cited theorem is conditional only through imports from allowed sources."""
    res = cm[name].result
    gaps = getattr(res, "gaps", [])
    return all(g.kind == "import" and g.info["source"] in allow_import for g in gaps) and all(
        _only_allowed_imports(cm, d, allow_import) for d in getattr(res, "rests_on", []))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="python -m holpy.pyproof")
    sub = ap.add_subparsers(dest="cmd", required=True)
    ck = sub.add_parser("check", help="compile a module and fail on any gap")
    ck.add_argument("module", help="importable module name, e.g. max_plus.pyproofs.semirings")
    ck.add_argument("--theory", help="the theory the module extends")
    ck.add_argument("--allow-unproved", action="store_true",
                    help="accept by(sorry) and statement-only theorems")
    ck.add_argument("--no-assumptions", action="store_true",
                    help="fail when a theorem rests on library theorems that have no proof "
                         "or an oracle proof, or has an oracle step such as by(z3) "
                         "(otherwise they are listed as information)")
    ck.add_argument("--allow-import", action="append", default=[], metavar="SOURCE",
                    help="accept steps and library statements imported from SOURCE "
                         "(e.g. hol_light); repeatable. They are always listed per source")
    ck.add_argument("--only", action="append", metavar="NAME",
                    help="compile the proof of this theorem alone, the others before it as "
                         "stated; repeatable")
    ck.add_argument("--jobs", type=int, default=1, metavar="N",
                    help="split the proofs over N processes")
    args = ap.parse_args(argv)
    try:
        mod = importlib.import_module(args.module)
    except NameError as err:
        print(f"{args.module}: {err}\n  (a proof module needs `from __future__ import "
              "annotations` as its first statement: annotations such as Mat[n, n] are never "
              "evaluated)", file=sys.stderr)
        return 2
    info: list[str] = []
    options: dict[str, Any] = dict(
        theory=args.theory, allow_unproved=args.allow_unproved, info=info, only=args.only,
        no_assumptions=args.no_assumptions, allow_import=tuple(args.allow_import))
    try:
        problems = check_in_parallel(args.module, args.jobs, **options) if args.jobs > 1 \
            else check_module(mod, **options)
    except PyProofError as err:  # e.g. a name that --only does not find
        print(err, file=sys.stderr)
        return 2
    for line in info:
        print(line)
    for p in problems:
        print(p, file=sys.stderr)
    scope = f" ({', '.join(args.only)}; the theorems before as stated)" if args.only else ""
    print(f"{args.module}{scope}: {'FAILED' if problems else 'ok'}"
          f"{f' ({len(problems)} problem(s))' if problems else ''}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
