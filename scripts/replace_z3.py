#!/usr/bin/env python
"""Replace the ``z3`` steps in the stored proofs of theory files by kernel steps.

Each ``z3`` line of a stored proof is proved again from the same facts by
:func:`holpy.pyproof.tableau.prove`, which uses no oracle. The new proof goes in the place of the
line, the whole is shortened (:func:`holpy.pyproof.compress.compress`) and stored if the kernel
checks it at its place in the theory, with the same statement, no gap and no macro evaluated on
trust that the stored proof did not evaluate already. Statements never change. A line for which
no proof is found stays, and is listed.

Usage, from the repository root::

    python scripts/replace_z3.py [--check] [--jobs N] [--dir DIR] [--hints FILE] [--rule RULE]
        [THEORY ...]

``--check`` changes no file. ``--dir`` names a directory of theory files other than the
library, as in ``scripts/shorten_proofs.py``. ``--rule`` names another macro that is evaluated on
trust, such as ``real_norm``, whose lines are replaced instead of the ``z3`` lines.

``--hints`` names a Python file for the lines that the search does not close alone. Its
dictionary ``HINTS`` gives for ``(theory, theorem, line)`` a list of statements to prove first
and library theorems to use (see :func:`with_hints`)::

    HINTS = {("nat", "lt_exp", "125"): [("¬((2::nat) ≤ 0)", []), "less_eq_refl"]}
"""

from __future__ import annotations

import argparse
import copy
import json
import multiprocessing
import runpy
import signal
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path

_REPO_ROOT = Path(__file__).resolve().parents[1]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from holpy._paths import library_dir  # noqa: E402
from holpy.kernel import theory  # noqa: E402
from holpy.kernel.proof import Proof  # noqa: E402
from holpy.kernel.proofterm import ProofTerm  # noqa: E402
from holpy.kernel.term import Abs, Inst, Number, Term, Var  # noqa: E402
from holpy.kernel.thm import primitive_deriv  # noqa: E402
from holpy.logic import basic, context  # noqa: E402
from holpy.logic.logic import apply_theorem  # noqa: E402
from holpy.proofs import ProofContext, write_theory  # noqa: E402
from holpy.prover import z3wrapper  # noqa: E402
from holpy.pyproof import tableau  # noqa: E402
from holpy.pyproof.compress import compress  # noqa: E402
from holpy.server import items  # noqa: E402
from holpy.syntax import parser  # noqa: E402
from scripts.prove_library_gaps import export_lines  # noqa: E402
from scripts.shorten_proofs import check, primitive_lines  # noqa: E402

#: Seconds the search may take for one line.
SECONDS = 40


@dataclass
class Outcome:
    """What happened to one theorem's proof."""

    name: str
    replaced: int = 0
    left: list[str] = field(default_factory=list)  # the lines that stay, with the reason
    lines: list[dict] | None = None  # the new proof
    before: int = 0  # stored lines
    after: int = 0
    seconds: float = 0  # time to check the new proof


def generalised(name: str) -> ProofTerm:
    """The library theorem ``name`` with its schematic variables bound by ``∀``."""
    th = theory.get_theorem(name)
    svars = th.prop.get_svars()
    pt = apply_theorem(name, inst=Inst({v.name: Var(v.name, v.T) for v in svars}))
    for v in reversed(svars):
        pt = pt.forall_intr(Var(v.name, v.T))
    return pt


def with_hints(goal: Term, facts: list[ProofTerm], hints: list, avoid: set[str]) -> ProofTerm:
    """``goal`` by way of the ``hints``: a pair is a statement and what to prove it from; a
    string names a theorem, as in ``"le_mult2"`` or, with values for its variables,
    ``"le_mult2 ; m = n + 1 ; n = m"``. From ``"claims"`` on only the last statements proved are
    used, not the facts before them."""
    facts, claims = list(facts), []
    for hint in hints:
        if isinstance(hint, tuple):
            claim, sub = hint
            claims.append(with_hints(parser.parse_term(claim), facts, sub, avoid))
            facts.append(claims[-1])
            continue
        if hint == "claims":
            facts = [pt for pt in facts if pt in claims]
            continue
        name, *insts = hint.split(" ; ")
        if insts:
            types = {v.name: v.T for v in theory.get_theorem(name).prop.get_svars()}
            inst = Inst()
            for var, text in (x.split(" = ", 1) for x in insts):
                inst[var] = Number(types[var], int(text)) if text.isdigit() \
                    else parser.parse_term(text)
            facts.append(apply_theorem(name, inst=inst))
        else:
            facts.append(generalised(name))
    return tableau.prove(goal, facts, avoid)


class TimeUp(BaseException):
    """The search took too long. Not an ``Exception``: the search goes on after those."""


def _timeout(*_args) -> None:
    raise TimeUp(f"more than {SECONDS} s")


def one_type_per_name(root: ProofTerm, variables: dict) -> ProofTerm:
    """``root`` with every variable renamed whose name also stands for a variable of another
    type. A stored proof is read with one type for each name. The variables of the theorem
    itself keep their names."""
    types = {name: T for name, T in variables.items() if not isinstance(T, str)}
    new: dict[Var, Var] = {}
    taken = variables_of(root) | set(variables)

    def var(v: Var) -> Var:
        if types.setdefault(v.name, v.T) == v.T:
            return v
        if v not in new:
            i = 1
            while f"{v.name}{i}" in taken:
                i += 1
            taken.add(f"{v.name}{i}")
            new[v] = Var(f"{v.name}{i}", v.T)
        return new[v]

    def term(t: Term) -> Term:
        if t.is_var():
            return var(t)
        if t.is_comb():
            f, a = term(t.fun), term(t.arg)
            return t if f is t.fun and a is t.arg else f(a)
        if t.is_abs():
            body = term(t.body)
            return t if body is t.body else Abs(t.var_name, t.var_T, body)
        return t

    def arg(a):
        if isinstance(a, Term):
            return term(a)
        if isinstance(a, Inst):
            inst = Inst({k: term(v) for k, v in a.items()})
            inst.tyinst, inst.var_inst, inst.abs_name_inst = a.tyinst, a.var_inst, a.abs_name_inst
            return inst
        if isinstance(a, (tuple, list)):
            return type(a)(arg(x) for x in a)
        return a
    done: dict[int, ProofTerm] = {}
    todo = [(root, False)]
    while todo:
        p, ready = todo.pop()
        if id(p) in done:
            continue
        if not ready:
            todo.append((p, True))
            todo += [(q, False) for q in p.prevs]
            continue
        prevs = [done[id(q)] for q in p.prevs]
        if p.rule == "variable":
            v = var(Var(*p.args))
            done[id(p)] = ProofTerm.variable(v.name, v.T)
        elif p.rule == "theorem":
            done[id(p)] = p
        else:
            args = arg(p.args)
            # a stored line can list more hypotheses than it needs
            same = all(a is b for a, b in zip(prevs, p.prevs)) and (
                args is p.args or not isinstance(p.args, Term) and not new) and all(
                term(h) is h for h in p.hyps)
            done[id(p)] = p if same else ProofTerm(p.rule, args, prevs)
    return done[id(root)]


def replay(root: ProofTerm, given: dict[Term, ProofTerm]) -> ProofTerm:
    """``root`` with the assumptions in ``given`` replaced by their proofs."""
    done: dict[int, ProofTerm] = {}
    todo = [(root, False)]
    while todo:
        p, ready = todo.pop()
        if id(p) in done:
            continue
        if not ready:
            todo.append((p, True))
            todo += [(q, False) for q in p.prevs]
            continue
        prevs = [done[id(q)] for q in p.prevs]
        if p.rule == "assume" and p.prop in given:
            done[id(p)] = given[p.prop]
        elif all(a is b for a, b in zip(prevs, p.prevs)):
            done[id(p)] = p
        else:
            done[id(p)] = ProofTerm(p.rule, p.args, prevs)
    return done[id(root)]


def variables_of(root: ProofTerm) -> set[str]:
    """The names of the variables in the statements of a proof."""
    out: set[str] = set()
    seen: set[int] = set()
    todo = [root]
    while todo:
        p = todo.pop()
        if id(p) not in seen:
            seen.add(id(p))
            out |= {v.name for t in (p.prop, *p.hyps) for v in t.get_vars()}
            todo += p.prevs
    return out


def prove_line(goal: Term, prevs: list[ProofTerm], avoid: set[str],
               lines: dict[tuple[int, ...], ProofTerm], hints: list) -> ProofTerm:
    """The statement of a ``z3`` line from its premises, without an oracle. New variables get
    names that are not in ``avoid``, and are added to it: a stored proof can use a name at one
    type only. A hint ``"line 13"`` adds a line of the stored proof to the premises."""
    prevs, given, hints = list(prevs), hints, []
    for hint in given:
        if isinstance(hint, str) and hint.startswith("line "):
            prevs.append(lines[tuple(int(i) for i in hint.split()[1].split("."))])
        else:
            hints.append(hint)
    assumed = [ProofTerm.assume(p.prop) for p in prevs]
    signal.signal(signal.SIGALRM, _timeout)
    signal.alarm(SECONDS)
    try:
        scope = {v.name: v.T for t in [goal] + [p.prop for p in assumed] for v in t.get_vars()}
        with context.fresh_context(vars={**context.ctxt.vars, **scope}):
            pt = with_hints(goal, assumed, hints, avoid)
    finally:
        signal.alarm(0)
    if pt.prop != goal or not set(pt.hyps) <= {h for p in assumed for h in p.hyps}:
        raise tableau.BlastFail(f"proves {pt.th}")
    avoid |= variables_of(pt)
    return replay(pt, {p.prop: p for p in prevs})


def replace(thy_name: str, name: str, lines: list[dict], variables: dict,
            hints: dict | None = None, rule: str = "z3") -> Outcome:
    """The proof of one theorem without its ``rule`` lines, in the current theory."""
    hints = hints or {}
    out = Outcome(name, before=len(lines), after=len(lines))
    with context.fresh_context(vars=dict(variables)):
        try:
            z3wrapper.check_z3 = False  # these lines are about to be proved
            th, old, prf = check(lines)
        except Exception as e:
            out.left.append(f"the stored proof does not check: {type(e).__name__}")
            return out
        finally:
            z3wrapper.check_z3 = True
        done: dict[tuple[int, ...], ProofTerm] = {}
        names = set(variables)

        def note(p: Proof) -> None:
            for line in p.items:
                if line.subproof is not None:
                    note(line.subproof)
                if line.rule == "variable":
                    names.add(line.args[0])
                if line.th is not None:
                    names.update(v.name for t in (line.th.prop, *line.th.hyps)
                                 for v in t.get_vars())
        note(prf)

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
                elif line.rule == "sorry":
                    raise ValueError("the proof has a gap")
                else:
                    pt = ProofTerm(line.rule, line.args, prevs, th=line.th)
                    if line.rule == rule:
                        try:
                            pt = prove_line(line.args, prevs, names, done, hints.get(
                                (thy_name, name.strip(), str(line.id)), []))
                            out.replaced += 1
                        except (Exception, TimeUp) as e:
                            why = " ".join(str(e).split())[:160]
                            out.left.append(f"line {line.id}: {type(e).__name__}: {why}")
                done[line.id.id] = pt
            return pt
        try:
            pt = build(prf)
            pt = one_type_per_name(pt, variables)
            if not out.replaced:
                return out
            # the lines above a replaced one keep their stored statement, which may list the
            # hypotheses of the replaced line; the kernel computes the sequents again
            new = export_lines(compress(pt))
            z3wrapper.check_z3 = False
            start = time.time()
            th2, rpt, _prf = check(new)
            out.seconds = time.time() - start
            if th2 != th or rpt.gaps:
                raise ValueError(f"proves {th2}")
            allowed = old.macros_eval - (set() if out.left else {rule})
            if not rpt.macros_eval <= allowed:
                raise ValueError(f"evaluates {rpt.macros_eval - allowed}")
            primitive_lines(new, ProofContext(vars=dict(variables), thy=theory.thy), th)
        except Exception as e:
            out.left.append(f"{type(e).__name__}: {' '.join(str(e).split())[:300]}")
            out.replaced = 0
            return out
        finally:
            z3wrapper.check_z3 = True
        out.lines, out.after = new, len(new)
        return out


def run_shard(thy_name: str, shard: int, shards: int, hints: dict | None = None,
              rule: str = "z3") -> dict[int, Outcome]:
    """Every ``shards``-th proof with a ``rule`` line, each with only what precedes it loaded."""
    basic.load_theory(thy_name, limit="start")
    data = basic.load_json_data(thy_name)
    out: dict[int, Outcome] = {}
    todo = 0
    for pos, raw in enumerate(data["content"]):
        item = items.parse_item(copy.deepcopy(raw))  # parse_item changes its argument
        if item.ty == "thm" and item.error is None and any(
                line["rule"] == rule for line in raw.get("proof") or []):
            if todo % shards == shard:
                out[pos] = replace(thy_name, raw["name"], raw["proof"], item.vars, hints, rule)
            todo += 1
        if item.error is None:
            theory.thy.unchecked_extend(item.get_extension())
    return out


def _worker(job: tuple[str, int, int, dict, str]) -> tuple[str, dict[int, Outcome]]:
    sys.setrecursionlimit(20000)
    return job[0], run_shard(*job)


def main() -> int:
    """Entry point. The exit code is 1 if a line of the rule is left."""
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("theories", nargs="*", metavar="THEORY", help="default: every theory")
    ap.add_argument("--check", action="store_true", help="report only, change no file")
    ap.add_argument("--jobs", type=int, default=1, help="number of processes (default 1)")
    ap.add_argument("--dir", type=Path, help="directory of the theory files (default: library)")
    ap.add_argument("--hints", type=Path, help="Python file with the dictionary HINTS")
    ap.add_argument("--rule", default="z3", help="the macro whose lines to replace (default z3)")
    args = ap.parse_args()
    hints = runpy.run_path(str(args.hints))["HINTS"] if args.hints else {}
    folder = args.dir or library_dir()
    if args.dir:
        from holpy import _paths
        _paths.add_theory_path(args.dir)
        basic.load_metadata()
    names = args.theories or sorted(p.stem for p in Path(folder).glob("*.json"))
    paths = {name: Path(folder) / (name + ".json") for name in names}
    data = {name: json.loads(path.read_text(encoding="utf-8")) for name, path in paths.items()}
    jobs = []
    for name in names:
        n = sum(line["rule"] == args.rule for x in data[name].get("content", [])
                for line in x.get("proof") or [])
        shards = min(args.jobs, 1 + n // 25)
        jobs += [(n / shards, (name, i, shards, hints, args.rule)) for i in range(shards) if n]
    jobs.sort(key=lambda j: -j[0])
    results: dict[str, dict[int, Outcome]] = {}
    with multiprocessing.Pool(args.jobs, maxtasksperchild=1) as pool:
        for name, outcomes in pool.imap_unordered(_worker, [job for _n, job in jobs], chunksize=1):
            results.setdefault(name, {}).update(outcomes)
    left = 0
    for name in sorted(results):
        outcomes = [o for _pos, o in sorted(results[name].items())]
        for o in outcomes:
            left += len(o.left)
            for why in o.left:
                print(f"{name}.{o.name}: {why}")
        for pos, o in results[name].items():
            if o.lines is not None:
                data[name]["content"][pos]["proof"] = o.lines
                data[name]["content"][pos].pop("steps", None)
        if not args.check:
            write_theory(paths[name], data[name])
        print("%s: %d proofs, %d steps replaced; %d to %d lines, checked in %.1f s" % (
            name, len(outcomes), sum(o.replaced for o in outcomes),
            sum(o.before for o in outcomes), sum(o.after for o in outcomes),
            sum(o.seconds for o in outcomes)))
    return 1 if left else 0


if __name__ == "__main__":
    raise SystemExit(main())
