#!/usr/bin/env python
"""Change statements of pyproof theorems in one place, keep their proofs, and see what notices.

A theorem of ``scripts/library_pyproofs`` gets one change in its goal or a premise: ``<`` for ``<=``, the
two sides of an inequality swapped, ``==`` for ``!=``, another sign or operation, a constant that is 1
more, ``all`` for ``any``, the converse of an implication, or a premise left out. Its proof stays as it is.

Usage, from the repository root::

    python scripts/mutate_statements.py [THEORY ...] [--theorems N] [--seed N] [--jobs N]

Each outcome is one of these:

``refused: name``     a name in the proof is gone, such as that of a premise that was left out
``refused: step``     a step of the proof fails
``refused: end``      every step is right, but they do not show the new statement
``proved``            the new statement is proved. The kernel checked it, so it is true: it follows from
                      the same proof, or automation found another. These are printed, to be read.

A refused statement can still be true: only its proof is known to be wrong.
"""

from __future__ import annotations

import argparse
import ast
import copy
import importlib
import multiprocessing
import os
import random
import sys
import warnings
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Iterator, Sequence

_REPO_ROOT = Path(__file__).resolve().parents[1]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from holpy.pyproof.api import compile_source  # noqa: E402
from holpy.pyproof.errors import PyProofError  # noqa: E402

THEORIES = ("int", "real", "vectors", "measures", "probability", "realanalysis", "transcendentals",
            "ergodic", "realseries", "realderivative")

BOUNDARY: dict[type[ast.cmpop], type[ast.cmpop]] = {
    ast.Lt: ast.LtE, ast.LtE: ast.Lt, ast.Gt: ast.GtE, ast.GtE: ast.Gt}
EQUALITY: dict[type[ast.cmpop], type[ast.cmpop]] = {ast.Eq: ast.NotEq, ast.NotEq: ast.Eq}
OPERATION: dict[type[ast.operator], type[ast.operator]] = {
    ast.Add: ast.Sub, ast.Sub: ast.Add, ast.Mult: ast.Add, ast.Div: ast.Mult}
QUANTIFIER = {"all": "any", "any": "all"}


@dataclass(frozen=True)
class Result:
    theory: str
    theorem: str
    change: str
    outcome: str
    source: str


def _called(node: ast.AST) -> str:
    return node.func.id if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) else ""


def changes(function: ast.FunctionDef) -> Iterator[tuple[str, ast.FunctionDef]]:
    """Every change of the statement, as its kind and the function with it."""
    n = 0
    while True:
        new = copy.deepcopy(function)
        kind = _change(new, n)
        if kind is None:
            return
        yield kind, new
        n += 1


def _change(function: ast.FunctionDef, wanted: int) -> str | None:
    """Make change number ``wanted`` in ``function``; its kind, or None if there are not so many."""
    count = -1

    def here() -> bool:
        nonlocal count
        count += 1
        return count == wanted

    for block in [n for n in ast.walk(function) if isinstance(getattr(n, "body", None), list)]:
        for statement in block.body:
            call = statement.value if isinstance(statement, (ast.Expr, ast.Assign)) else None
            if _called(call) not in ("show", "given"):
                continue
            part = "goal" if _called(call) == "show" else "premise"
            if part == "premise" and here():
                block.body.remove(statement)
                return "premises left out"
            for node in (n for a in [*call.args, *(k.value for k in call.keywords)]
                         for n in ast.walk(a)):
                if isinstance(node, ast.Compare) and len(node.ops) == 1:
                    op = type(node.ops[0])
                    if op in BOUNDARY and here():
                        node.ops = [BOUNDARY[op]()]
                        return "boundary, " + part
                    if op in BOUNDARY and here():
                        node.left, node.comparators = node.comparators[0], [node.left]
                        return "direction, " + part
                    if op in EQUALITY and here():
                        node.ops = [EQUALITY[op]()]
                        return "equality, " + part
                elif isinstance(node, ast.BinOp) and type(node.op) in OPERATION and here():
                    node.op = OPERATION[type(node.op)]()
                    return "operation, " + part
                elif isinstance(node, ast.Constant) and type(node.value) is int and here():
                    node.value += 1
                    return "constant, " + part
                elif _called(node) in QUANTIFIER and here():
                    node.func.id = QUANTIFIER[node.func.id]
                    return "quantifier, " + part
                elif _called(node) == "implies" and len(node.args) == 2 and here():
                    node.args.reverse()
                    return "converse, " + part
    return None


def outcome(source: str, name: str, theory: str, module: object) -> str:
    """What becomes of the theorem with this source."""
    try:
        result = compile_source(source, name=name, theory_name=theory, namespace=vars(module))
    except PyProofError as err:
        text = str(err)
        if "is neither a lemma" in text:
            return "refused: name"
        return "refused: end" if "ends without showing" in text else "refused: step"
    return "refused: step" if result.gaps else "proved"


def run(job: tuple[str, int, int]) -> list[Result]:
    """One theory: ``theorems`` of its theorems, and one change of each kind in each."""
    theory, theorems, seed = job
    warnings.simplefilter("ignore")
    module = importlib.import_module("scripts.library_pyproofs." + theory)
    tree = ast.parse(Path(str(module.__file__)).read_text(encoding="utf-8"))
    functions = [n for n in tree.body if isinstance(n, ast.FunctionDef)
                 and any(_called(d) == "theorem" for d in n.decorator_list)]
    rnd = random.Random(seed)
    rnd.shuffle(functions)
    out: list[Result] = []
    for function in functions:
        if theorems == 0:
            break
        # some proofs need another theorem of the module that the theory has only later
        if outcome(ast.unparse(function), function.name, theory, module) != "proved":
            continue
        theorems -= 1
        found = list(changes(function))
        rnd.shuffle(found)
        for kind, new in dict(found).items():
            source = ast.unparse(new)
            out.append(Result(theory, function.name, kind,
                              outcome(source, function.name, theory, module), source))
    return out


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Change statements and see what notices.")
    parser.add_argument("theories", nargs="*", default=THEORIES, metavar="THEORY")
    parser.add_argument("--theorems", type=int, default=8, help="how many per theory")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    args = parser.parse_args(argv)
    with multiprocessing.get_context("spawn").Pool(args.jobs, maxtasksperchild=1) as pool:
        results = [r for rs in pool.imap(run, [(nm, args.theorems, args.seed)
                                               for nm in args.theories]) for r in rs]
    outcomes = ("refused: name", "refused: step", "refused: end", "proved")
    print(f"{'change':<22}" + "".join(f"{o:>15}" for o in outcomes))
    for kind in [*sorted({r.change for r in results}), "total"]:
        count = Counter(r.outcome for r in results if kind in (r.change, "total"))
        print(f"{kind:<22}" + "".join(f"{count[o]:>15}" for o in outcomes))
    print(f"\n{len({(r.theory, r.theorem) for r in results})} theorems, {len(results)} changes")
    for r in results:
        if r.outcome == "proved":
            print(f"\nproved: {r.theory}.{r.theorem}, {r.change}\n{r.source}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
