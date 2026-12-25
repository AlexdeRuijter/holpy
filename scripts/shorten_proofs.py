#!/usr/bin/env python
"""Store the proofs of theory files in fewer lines.

Every stored proof goes through :func:`holpy.pyproof.compress.compress`, the last pass of the
pyproof compiler, whoever wrote it. The shorter proof replaces the stored one only if

* it is smaller, and the kernel checks it at its place in the theory, with the same statement,
  no gap, and no macro evaluated on trust that the stored proof did not already evaluate;
* it can be expanded to primitive rules (:data:`holpy.proofs.Level.PRIMITIVE`): the expansion
  has no macro line left except oracle steps such as ``z3`` that the stored proof has too, and
  is printed, parsed and checked again with every macro that is not an oracle switched off.
  A shorter proof for which that fails is used only if it fails for the stored proof as well.

Proofs that do not check, or that contain ``sorry``, stay as they are. Statements never change.
The file is written with one proof line per text line (:func:`holpy.proofs.write_theory`).

Usage, from the repository root::

    python scripts/shorten_proofs.py [--check] [--jobs N] [--dir DIR] [THEORY ...]

``--check`` changes no file. ``--dir`` names a directory of theory files other than the
library; the theories it holds are found there and in the library. Proofs whose printed
expansion does not check are listed.
"""

from __future__ import annotations

import argparse
import contextlib
import copy
import json
import multiprocessing
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Iterator

_REPO_ROOT = Path(__file__).resolve().parents[1]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from holpy._paths import library_dir  # noqa: E402
from holpy.kernel import theory  # noqa: E402
from holpy.kernel.proof import Proof  # noqa: E402
from holpy.kernel.proofterm import ProofTerm  # noqa: E402
from holpy.kernel.report import ProofReport  # noqa: E402
from holpy.kernel.thm import Thm, primitive_deriv  # noqa: E402
from holpy.logic import basic, context  # noqa: E402
from holpy.proofs import Level, ProofContext, expand, level_of, write_theory  # noqa: E402
from holpy.proofs.levels import ORACLES  # noqa: E402
from holpy.pyproof.compress import compress  # noqa: E402
from holpy.server import items, server  # noqa: E402
from scripts.prove_library_gaps import export_lines  # noqa: E402


@dataclass
class Outcome:
    """What happened to one theorem's proof."""

    name: str
    status: str  # "shorter", "kept" or "skipped"
    note: str = ""
    lines: list[dict] | None = None  # the new proof, for "shorter"
    before: int = 0  # number of stored lines
    after: int = 0
    primitive: int = 0  # number of lines of the checked expansion, 0 if it does not check


def size(lines: list[dict]) -> int:
    """Length of a proof as stored."""
    return len(json.dumps(lines, ensure_ascii=False))


def proof_term(prf: Proof) -> ProofTerm:
    """The proof term of a checked linear proof. A ``subproof`` line stands for its last line."""
    done: dict[tuple[int, ...], ProofTerm] = {}

    def build(p: Proof) -> ProofTerm:
        for line in p.items:
            prevs = [done[prev.id] for prev in line.prevs]
            if line.subproof is not None:
                pt = build(line.subproof)
            elif line.rule == "theorem":
                pt = ProofTerm.theorem(line.args)
            elif line.rule == "variable":
                pt = ProofTerm.variable(*line.args)
            elif line.rule in primitive_deriv:
                pt = ProofTerm(line.rule, line.args, prevs)
            elif line.rule in ("", "sorry"):
                raise ValueError("the proof has a gap")
            else:
                pt = ProofTerm(line.rule, line.args, prevs, th=line.th)
            done[line.id.id] = pt
        return pt

    return build(prf)


def check(lines: list[dict]) -> tuple[Thm, ProofReport, Proof]:
    """Parse and check stored lines in the current theory, with the variables of the current
    context (a copy: ``variable`` lines add to it)."""
    with context.fresh_context(vars=dict(context.ctxt.vars)):
        prf = server.parse_proof(copy.deepcopy(lines), check=False).prf
        rpt = ProofReport()
        return theory.check_proof(prf, rpt), rpt, prf


@contextlib.contextmanager
def _only_oracle_macros() -> Iterator[None]:
    """Unregister every macro that is not an oracle, so nothing else can be expanded."""
    saved = dict(theory.global_macros)
    try:
        for name in saved:
            if name not in ORACLES:
                del theory.global_macros[name]
        yield
    finally:
        theory.global_macros.clear()
        theory.global_macros.update(saved)


def primitive_lines(lines: list[dict], ctx: ProofContext, th: Thm) -> int:
    """Expand to primitive rules and check the result, printed and parsed again, without any
    macro but the oracles. Return its number of lines; raise if a step fails."""
    full = expand(lines, Level.PRIMITIVE, ctx=ctx)
    if level_of(full, ctx=ctx) != Level.PRIMITIVE:
        raise ValueError("macro lines are left")
    with _only_oracle_macros():
        res, rpt, _prf = check(full)
    if res != th or rpt.gaps:
        raise ValueError("the expansion proves %s" % res)
    return len(full)


def shorten(name: str, lines: list[dict], variables: dict) -> Outcome:
    """The shorter form of one stored proof, in the current theory."""
    n = len(lines)
    if any(line["rule"] == "sorry" for line in lines):
        return Outcome(name, "skipped", "has a gap", before=n, after=n)
    ctx = ProofContext(vars=variables, thy=theory.thy)
    with context.fresh_context(vars=variables):
        try:
            th, old, prf = check(lines)
        except Exception as e:
            return Outcome(name, "skipped", "does not check: %s" % type(e).__name__, before=n, after=n)

        def primitive(proof: list[dict]) -> tuple[int, str]:
            """The number of lines of the checked expansion, or 0 and what went wrong."""
            try:
                return primitive_lines(proof, ctx, th), ""
            except Exception as e:
                return 0, _message(e)

        why, new = "", None
        try:
            new = export_lines(compress(proof_term(prf)))
            if len(new) > n or size(new) >= size(lines):
                new = None
            else:
                th2, rpt, _prf = check(new)
                if th2 != th or rpt.gaps:
                    raise ValueError("proves something else")
                if not rpt.macros_eval <= old.macros_eval:
                    raise ValueError("evaluates %s" % (rpt.macros_eval - old.macros_eval))
        except Exception as e:
            why, new = _message(e), None
        if new is not None:
            count, why = primitive(new)
            if count:
                return Outcome(name, "shorter", "", new, n, len(new), count)
        count, trouble = primitive(lines)
        if count or new is None:
            return Outcome(name, "kept", trouble or why, None, n, n, count)
        # The kernel expands both, but the printed expansion of neither parses back.
        return Outcome(name, "shorter", trouble, new, n, len(new), 0)


def _message(e: Exception) -> str:
    return "%s: %s" % (type(e).__name__, " ".join(str(e).split())[:200])


def run_shard(thy_name: str, shard: int, shards: int) -> dict[int, Outcome]:
    """Shorten every ``shards``-th proof of a theory, each with only what precedes it loaded."""
    basic.load_theory(thy_name, limit="start")
    data = basic.load_json_data(thy_name)
    out: dict[int, Outcome] = {}  # by position in the file
    todo = 0
    for pos, raw in enumerate(data["content"]):
        item = items.parse_item(copy.deepcopy(raw))  # parse_item changes its argument
        if item.ty == "thm" and item.error is None and raw.get("proof"):
            if todo % shards == shard:
                out[pos] = shorten(raw["name"], raw["proof"], item.vars)
            todo += 1
        if item.error is None:
            theory.thy.unchecked_extend(item.get_extension())
    return out


def _worker(job: tuple[str, int, int]) -> tuple[str, dict[int, Outcome]]:
    return job[0], run_shard(*job)


def main() -> int:
    """Entry point."""
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("theories", nargs="*", metavar="THEORY", help="default: every theory")
    ap.add_argument("--check", action="store_true", help="report only, change no file")
    ap.add_argument("--jobs", type=int, default=1, help="number of processes (default 1)")
    ap.add_argument("--dir", type=Path, help="directory of the theory files (default: library)")
    ap.add_argument("--verbose", action="store_true", help="also list the proofs that stay")
    args = ap.parse_args()
    folder = args.dir or library_dir()
    if args.dir:
        from holpy import _paths
        _paths.add_theory_path(args.dir)
        basic.load_metadata()
    names = args.theories or sorted(p.stem for p in Path(folder).glob("*.json"))
    paths = {name: Path(folder) / (name + ".json") for name in names}
    data = {name: json.loads(path.read_text(encoding="utf-8")) for name, path in paths.items()}

    # A long theory is cut into shards, each in a process of its own.
    jobs = []
    for name in names:
        n = sum(len(x.get("proof") or []) for x in data[name].get("content", []))
        shards = min(args.jobs, 1 + n // 1000)
        jobs += [(n / shards, (name, i, shards)) for i in range(shards)]
    jobs.sort(key=lambda j: -j[0])
    results: dict[str, dict[int, Outcome]] = {name: {} for name in names}
    start = time.time()
    with multiprocessing.Pool(args.jobs, maxtasksperchild=1) as pool:
        for name, outcomes in pool.imap_unordered(_worker, [job for _n, job in jobs], chunksize=1):
            results[name].update(outcomes)

    bad = 0
    total = [0, 0, 0, 0]
    for name in names:
        outcomes = [o for _pos, o in sorted(results[name].items())]
        for o in outcomes:
            bad += o.status != "skipped" and not o.primitive
            if not o.primitive or (args.verbose and o.status == "kept"):
                print("%s.%s: %s (%s)" % (name, o.name, o.status, o.note))
        old_size = paths[name].stat().st_size
        for pos, o in results[name].items():
            if o.lines is not None:
                data[name]["content"][pos]["proof"] = o.lines
        new_size = old_size
        if not args.check:
            write_theory(paths[name], data[name])
            new_size = paths[name].stat().st_size
        row = [sum(o.before for o in outcomes), sum(o.after for o in outcomes), old_size, new_size]
        total = [a + b for a, b in zip(total, row)]
        if outcomes:
            print("%s: %d proofs, %d shorter; %d to %d lines; file %d to %d bytes" % (
                name, len(outcomes), sum(o.status == "shorter" for o in outcomes), *row))
    print("total: %d to %d lines, %d to %d bytes; %.0f s" % (*total, time.time() - start))
    print("%d proofs have no printed expansion to primitive rules that checks" % bad)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
