"""The command line of :mod:`holpy.replay`."""

from __future__ import annotations

import argparse
import multiprocessing
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Sequence

import holpy
from holpy._paths import library_dir
from holpy.logic import basic
from holpy.replay import checker, export

CHECKER = Path(checker.__file__).resolve()

README = """\
# {title}

`proof.txt` has a proof of {title}, with the proof of every theorem that it uses.
`checker.py` checks it. It needs Python 3.10 or later and nothing else:

    python checker.py proof.txt
    python checker.py proof.txt --statements

It prints the theorem and the statements that were taken without proof: axioms, definitions, and
where there are any, imports from another prover and answers of an oracle. The second command
prints what each of them says. `checker.py` describes the logic and the format at the top.

Did somebody send you this folder? Then take `checker.py` from a holpy release instead of using this
copy, and read the definitions too: they come from the sender.

Made with holpy {version}.
"""


def run_checker(files: Sequence[Path], *args: str) -> int:
    """Run the checker on ``files`` in a new Python that cannot import holpy; its exit code."""
    return subprocess.run([sys.executable, "-I", str(CHECKER), *map(str, files), *args],
                          check=False).returncode


def export_folder(keys: Sequence[str], folder: Path) -> int:
    """Write ``keys`` and everything they rest on to a folder that stands alone, and check it."""
    folder.mkdir(parents=True, exist_ok=False)
    proof = folder / "proof.txt"
    try:
        with open(proof, "w", encoding="utf-8", newline="\n") as out:
            export.export_theorems(keys, out)
    except export.ExportError:
        shutil.rmtree(folder)  # made here, and half a proof is of no use
        raise
    shutil.copyfile(CHECKER, folder / "checker.py")
    (folder / "README.md").write_text(
        README.format(title=", ".join(k.split(".", 1)[1] for k in keys),
                      version=holpy.__version__), encoding="utf-8")
    return run_checker([proof], *(w for k in keys for w in ("--theorem", k.split(".", 1)[1])))


def check_theories(theories: Sequence[str], folder: Path, jobs: int, path: Sequence[str],
                   modules: Sequence[str]) -> int:
    """Write ``theories`` and all they import to ``folder``, one file each, and check them."""
    order = basic.get_import_order(list(theories))
    files = [folder / f"{n:03}-{name}.txt" for n, name in enumerate(order)]
    with multiprocessing.get_context("spawn").Pool(
            min(jobs, len(order)), export.start, (tuple(path), tuple(modules)),
            maxtasksperchild=1) as pool:
        pool.map(export.write_theory, [(nm, str(f)) for nm, f in zip(order, files)], chunksize=1)
    return run_checker(files, "--summary")


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python -m holpy.replay",
        description="Check stored proofs with a checker that shares no code with holpy.")
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("--path", action="append", default=[], metavar="DIR",
                        help="a directory with theories of your own (repeatable)")
    common.add_argument("--import", action="append", default=[], metavar="MODULE", dest="modules",
                        help="a Python module that defines macros of your theories (repeatable)")
    commands = parser.add_subparsers(dest="command", required=True)
    one = commands.add_parser("export", parents=[common],
                              help="write theorems with all they rest on to a folder")
    one.add_argument("theorems", nargs="+", metavar="THEORY.NAME")
    one.add_argument("-o", "--output", type=Path, required=True, metavar="DIR",
                     help="the folder to make")
    every = commands.add_parser("library", parents=[common], help="check whole theories")
    every.add_argument("theories", nargs="*", metavar="THEORY",
                       help="these and what they import (default: every bundled theory)")
    every.add_argument("--keep", type=Path, metavar="DIR", help="keep the files in this folder")
    every.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    args = parser.parse_args(argv)

    path = [str(Path(p).expanduser().resolve()) for p in args.path]
    export.start(path, args.modules)
    try:
        if args.command == "export":
            if any("." not in key for key in args.theorems):
                parser.error("give a theorem as its theory and its name, such as logic.conj_comm")
            if args.output.exists():
                parser.error(f"{args.output} exists already")
            return export_folder(args.theorems, args.output)
        if args.jobs < 1:
            parser.error("--jobs must be at least 1")
        theories = args.theories or sorted(p.stem for p in Path(library_dir()).glob("*.json"))
        if args.keep:
            args.keep.mkdir(parents=True, exist_ok=True)
            return check_theories(theories, args.keep, args.jobs, path, args.modules)
        with tempfile.TemporaryDirectory() as tmp:
            return check_theories(theories, Path(tmp), args.jobs, path, args.modules)
    except (export.ExportError, FileNotFoundError) as err:
        parser.exit(1, f"{err}\n")


if __name__ == "__main__":
    sys.exit(main())
