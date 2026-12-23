"""Run certificate lines in a natively compiled HOL Light. Optional, like the runner.

Loading HOL Light's sources into the OCaml toplevel re-proves all of them in bytecode: most
of a minute for ``core``, about 14 minutes for ``analysis``. Compiled to native code the same
sources run about four times as fast (seven times for ``core``). Compiling them takes some
minutes, once per HOL Light commit and OCaml version; the objects are kept in
``<HOL Light>/holpy-native``.

What this adds to the things a certificate rests on: HOL Light's own ``inline_load.ml``, which
replaces each ``needs "file"`` by the file; the cutting of that text into compilation units
here; and OCaml's native compiler. Neither step can add an axiom unnoticed: the program prints
the axiom list and every proved statement as the toplevel run does, and both are compared.
Releases are still checked with the toplevel (see ``external-checkers.yml``).
"""

from __future__ import annotations

import hashlib
import logging
import re
import subprocess
import tempfile
from pathlib import Path

log = logging.getLogger(__name__)

PREPROCESSOR = "camlp5r pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I . pa_j.cmo"
HEADER = ["open Hol_lib;;", "open Hol_loader;;"]
#: lines per compilation unit. One unit for everything needs more than 9 GB to compile.
UNIT_LINES = 12000


def split_units(text: str, limit: int = UNIT_LINES) -> list[str]:
    """Cut inlined HOL Light source into units of a little over ``limit`` lines.

    A cut is made only at a separator comment in column 0 that follows a finished phrase
    (``;;``), so between two top-level phrases. Line directives keep error messages pointing
    at the original files.
    """
    units: list[list[str]] = []
    unit: list[str] = []
    last = ""       # last line that is not blank
    file, number = "inlined.ml", 1
    for line in text.split("\n"):
        separator = line.startswith(("(* /", "(* update digest", "(* -----"))
        if separator and len(unit) > limit and last.rstrip().endswith(";;"):
            units.append(unit)
            unit = [f'#{number} "{file}"']
        directive = re.match(r'#(\d+) "(.*)"$', line)
        if directive:
            number, file = int(directive[1]), directive[2]
        else:
            number += 1
        unit.append(line)
        if line.strip():
            last = line
    units.append(unit)
    return ["\n".join(u) + "\n" for u in units]


def _largest_stack() -> None:
    """Raise the stack limit as far as allowed: the compiler recurses over a whole unit."""
    import resource  # not on Windows, where HOL Light does not build this way either
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))


def _call(cmd: list[str], hol_dir: Path, what: str) -> None:
    proc = subprocess.run(cmd, cwd=hol_dir, capture_output=True, text=True,
                          preexec_fn=_largest_stack)
    if proc.returncode:
        raise RuntimeError(f"{what} failed:\n{(proc.stdout + proc.stderr)[-2000:]}")


def _compile(source: Path, hol_dir: Path, units_dir: Path) -> Path:
    """Compile one unit against HOL Light and the units in ``units_dir``; its ``.cmx``."""
    _call(["ocamlopt.opt", "-w", "-a", "-pp", PREPROCESSOR, "-I", ".", "-I", "+unix",
           "-I", str(units_dir), "-c", "hol_lib.cmxa", str(source)],
          hol_dir, f"compiling {source.name}")
    return source.with_suffix(".cmx")


def _stamp(hol_dir: Path, loads: list[str]) -> str:
    """What the compiled units were made from: this file, the commit, OCaml, the loads."""
    def out(*cmd: str) -> str:
        return subprocess.run(cmd, capture_output=True, text=True, check=True).stdout.strip()
    parts = [hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             out("git", "-C", str(hol_dir), "rev-parse", "HEAD"), out("ocamlopt.opt", "-version"),
             *loads]
    return "\n".join(parts) + "\n"


def compiled_units(hol_dir: Path, context: str, loads: list[str]) -> list[Path]:
    """The compiled units of ``loads`` in link order, compiled first if they are not there."""
    if not (hol_dir / "hol_lib.cmxa").exists():
        log.info("compiling HOL Light to native code (about 2 minutes, once)")
        _call(["make", "HOLLIGHT_USE_MODULE=1", "hol.sh", "hol_lib.cmxa"], hol_dir, "make")
    if not loads:
        return []
    units_dir = hol_dir / "holpy-native" / context
    stamp_path, stamp = units_dir / "stamp", _stamp(hol_dir, loads)
    if stamp_path.exists() and stamp_path.read_text(encoding="utf-8") == stamp:
        return sorted(units_dir.glob("holpy_unit*.cmx"))
    log.info("compiling %s to native code (some minutes, once)", ", ".join(loads))
    units_dir.mkdir(parents=True, exist_ok=True)
    for old in units_dir.iterdir():
        old.unlink()
    source, inlined = units_dir / "all.ml", units_dir / "all_inlined.ml"
    source.write_text("".join(f'needs "{f}";;\n' for f in loads), encoding="utf-8")
    _call(["./hol.sh", "inline-load", str(source), str(inlined)], hol_dir, "inlining the sources")
    text = inlined.read_text(encoding="utf-8", errors="surrogateescape")
    head, out = list(HEADER), []
    for i, unit in enumerate(split_units(text)):
        path = units_dir / f"holpy_unit{i:03}.ml"
        path.write_text("\n".join(head) + "\n" + unit, encoding="utf-8",
                        errors="surrogateescape")
        out.append(_compile(path, hol_dir, units_dir))
        head.append(f"open Holpy_unit{i:03};;")
    stamp_path.write_text(stamp, encoding="utf-8")
    return out


def run_raw(lines: list[str], prelude: str, hol_dir: Path, *, timeout: int, context: str,
            loads: list[str]) -> str:
    """Compile and run certificate lines after ``loads``; what the program printed."""
    units = compiled_units(hol_dir, context, loads)
    units_dir = hol_dir / "holpy-native" / context
    head = [*HEADER, *(f"open {u.stem.capitalize()};;" for u in units)]
    # unix is linked in; #load is a command of the toplevel
    prelude = prelude.replace('#load "unix.cma";;', "")
    # The toplevel goes on after a line whose statement does not parse; so must the program.
    # Such a line prints nothing, which counts as not proved.
    lines = [f"(try ({line.rstrip().removesuffix(';;')}) with _ -> ());;" for line in lines]
    with tempfile.TemporaryDirectory() as tmp:
        source, program = Path(tmp) / "holpy_certificates.ml", Path(tmp) / "certificates"
        source.write_text("\n".join([*head, prelude, *lines,
                                     'Printf.printf "CERT-END\\n";;', ""]), encoding="utf-8")
        cmx = _compile(source, hol_dir, units_dir)
        _call(["ocamlfind", "ocamlopt", "-package", "zarith,unix", "-linkpkg", "-I", ".",
               "hol_lib.cmxa", *map(str, units), str(cmx), "-o", str(program)],
              hol_dir, "linking the certificates")
        return subprocess.run([str(program)], capture_output=True, text=True, errors="replace",
                              timeout=timeout, cwd=hol_dir).stdout


__all__ = ["compiled_units", "run_raw", "split_units"]
