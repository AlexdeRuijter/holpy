"""Run Lean on the statements imported from it, and write what an install carries.

``python -m holpy.certificates.lean_build build`` writes the statements in Lean and compiles
them; ``audit`` re-checks the compiled proofs, compares them with HolPy's statements and
writes ``lean_certificates.json``. Without an argument it does both. Compiling a Lean file can
run any code in it, so the release runs the halves on two machines.

First, in ``certificates/lean``: ``lake exe cache get`` (Mathlib, 7.7 GB).

Trusted: ``Audit.lean`` and everything up to "Writing the Lean file", and :func:`audit_all`.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

from holpy.certificates import canon
from holpy.certificates.lean import (
    CERTIFIED_PATH, CONSTANTS_PATH, SOURCES, Accepted, LeanError, certificate_hash, closed,
    expected_text, library_items, load_accepted, logic_axioms, meaning, statement,
    type_meaning, types_in)
from holpy.kernel.term import Const, Term
from holpy.kernel.type import Type

LEAN_DIR = Path(__file__).resolve().parents[2] / "certificates" / "lean"


# Judging a run --------------------------------------------------------------------------

def read_audit(output: str, returncode: int) -> dict[str, Any]:
    """What the audit reported: the last line, as JSON. Raises if it did not finish."""
    lines = output.rstrip("\n").split("\n")
    try:
        report = json.loads(lines[-1])
        proved, failed, read = (report[k] for k in ("proved", "failed", "read"))
    except (ValueError, KeyError, TypeError):
        raise LeanError("the audit did not finish") from None
    if (returncode == 0) == bool(failed) or returncode not in (0, 1):
        raise LeanError("the audit did not finish")
    return {"proved": proved, "failed": failed, "read": read}


def copy_proofs(source: Path, target: Path) -> None:
    """Copy the compiled ``HolPy/*.olean``, and nothing else that compiling left behind. Lean
    and lake also look there for programs, shared libraries and modules of other names."""
    if source.is_symlink() or not source.is_dir():
        raise LeanError(f"no compiled proofs in {source}")
    target.mkdir()
    for f in source.glob("*.olean"):
        if f.is_symlink() or not f.is_file():
            raise LeanError(f"not a plain file: {f}")
        shutil.copyfile(f, target / f.name)


def run_audit(module: str = "HolPy.Statements") -> subprocess.CompletedProcess[str]:
    """Run the audit on a copy of our compiled proofs. Not through ``lake env``, which puts the
    folder our files were compiled into on the paths for programs and libraries."""
    prefix = subprocess.run(["lean", "--print-prefix"], cwd=LEAN_DIR, capture_output=True,
                            text=True, check=True).stdout.strip()
    packages = sorted((LEAN_DIR / ".lake" / "packages").glob("*/.lake/build/lib/lean"))
    with tempfile.TemporaryDirectory() as d:
        copy_proofs(LEAN_DIR / ".lake" / "build" / "lib" / "lean" / "HolPy", Path(d, "HolPy"))
        env = os.environ | {
            "PATH": os.pathsep.join([str(Path(prefix, "bin")), os.environ.get("PATH", "")]),
            "LEAN_PATH": os.pathsep.join([str(p.resolve()) for p in packages] + [d])}
        return subprocess.run(
            [str(Path(prefix, "bin", "lean")), "--run", str(LEAN_DIR / "Audit.lean"), module],
            cwd=d, env=env, capture_output=True, text=True)


def audit() -> dict[str, Any]:
    run = run_audit()
    if run.stderr:
        print("audit:", ascii(run.stderr))  # it can quote names from files that are not trusted
    return read_audit(run.stdout, run.returncode)


def judge(report: dict[str, Any], props: dict[str, Term],
          needs: dict[str, dict[str, Term]], accepted: Accepted) -> dict[str, str]:
    """``{statement: "ok" or what is wrong}``. A statement is ok only if it and every one of
    its obligations were proved exactly as HolPy states them, and every constant in the run
    has the definition that was accepted."""
    def one(key: str, prop: Term) -> str:
        if key in report["proved"]:
            same = report["proved"][key]["text"] == expected_text(prop)
            return "ok" if same else "a different statement was proved"
        return report["failed"].get(key, "no result")

    if report["failed"]:
        return {k: f"the run has failures: {report['failed']}" for k in props}
    definitions = {e.lean: e.definition for e in accepted.entries}
    other = sorted({n for n, text in report["read"] if definitions.get(n) != text})
    if other:
        return {k: f"not the accepted definitions: {ascii(other)}" for k in props}
    out = {}
    for k, p in props.items():
        wrong = {n: r for n, q in needs[k].items() if (r := one(obligation_key(n), q)) != "ok"}
        own = one(k, p)
        out[k] = own if own != "ok" else f"obligations fail: {wrong}" if wrong else "ok"
    return out


def obligation_key(name: str) -> str:
    """The certificate's name of an obligation; never that of a statement."""
    return "obligation." + name


# Writing the Lean file (not trusted) ----------------------------------------------------

_TYPES = {"bool": "Prop", "nat": "ℕ", "real": "ℝ"}


def vocabulary() -> set[str]:
    text = (LEAN_DIR / "HolPy" / "Vocabulary.lean").read_text(encoding="utf-8")
    return {m.replace("«", "").replace("»", "") for m in re.findall(r"^def (\S+)", text, re.M)}


def lean_name(c: Term, vocab: set[str]) -> str:
    head = c.T.args[0] if c.T.is_fun() else c.T
    options = [c.name]
    if head.is_tconst():
        options += [f"{c.name}.{head.name}"]
        if c.T.is_fun():  # told apart by the result type too: of_nat, power
            tail = c.T.strip_type()
            options += [f"{c.name}.{tail[1].name}" if len(tail[0]) == 1 else
                        f"{c.name}.{'_'.join(T.name for T in tail[0])}"]
    found = [n for n in options if n in vocab]
    if not found:
        raise LeanError(f"constant {c.name} :: {c.T} is not in the Lean vocabulary")
    return "HolPy." + ".".join(f"«{p}»" for p in found[-1].split("."))


def lean_type(T: Type) -> str:
    if not T.is_tconst():
        return T.name.lstrip("'")
    args = [lean_type(a) for a in T.args]
    if T.name == "fun":
        return f"({args[0]} → {args[1]})"
    if T.name == "set":
        return f"(Set {args[0]})"
    if T.name in _TYPES:
        return _TYPES[T.name]
    raise LeanError(f"type {T.name} is not in the Lean vocabulary")


def type_variables(prop: Term) -> list[str]:
    return sorted(set(re.findall(r"\(V (\w+)\)", expected_text(prop))))


def lean_statement(prop: Term) -> str:
    """The Lean text of the closed statement."""
    vocab = vocabulary()
    taken = type_variables(prop)

    def go(t: Term, names: list[str]) -> str:
        if t.is_const():
            return f"({lean_name(t, vocab)} : {lean_type(t.T)})"
        if t.is_comb():
            return f"({go(t.fun, names)} {go(t.arg, names)})"
        if t.is_abs():
            name = re.sub(r"\W", "", t.var_name).lstrip("_") or "v"
            while name in names or name in taken:
                name += "'"
            return f"(fun («{name}» : {lean_type(t.var_T)}) => {go(t.body, [name] + names)})"
        if t.is_bound():
            return f"«{names[t.n]}»"
        raise LeanError(f"free variable {t}")
    return go(closed(prop), [])


_NAME = re.compile(r"[\w.'₀-₉]+")


def script(entries: dict[str, tuple[Term, str]]) -> str:
    """The Lean file that proves ``{key: (statement, name of the theorem it is)}``."""
    out = ["import HolPy.Probability\n-- Generated by holpy.certificates.lean. Do not edit.\n"
           "set_option linter.all false\n"]
    for key, (prop, name) in entries.items():
        if not _NAME.fullmatch(name) or not re.fullmatch(r"[\w.]+", key):
            raise ValueError(f"not a theorem name: {key!r}, {name!r}")
        binders = "".join(f" {{{a} : Type}} [Nonempty {a}]" for a in type_variables(prop))
        out.append(f"theorem Cert.«{key}»{binders} :\n    {lean_statement(prop)} :=\n"
                   f"  by holpy_exact {name}\n")
    return "\n".join(out)


def shown(t: Term | Type) -> str:
    """How ``lean_constants.json`` writes a statement or type, whatever the printer is set to."""
    from holpy.syntax.settings import global_setting
    with global_setting(unicode=False, highlight=False, line_length=None):
        return str(t)


def propose() -> int:
    """Write ``lean_constants.json`` for the imports as they are now, and compile them. It counts
    as accepted only once a person has read it: compare the changes with the version before."""
    from holpy.kernel import theory
    vocab = vocabulary()
    imports: dict[str, Term] = {}
    statements: dict[str, Term] = {}
    entries: dict[str, dict[str, Any]] = {}
    types: dict[str, dict[str, Any]] = {}
    logic: set[str] = set()
    for key in imported():
        theory_name, name = key.split(".", 1)
        items = library_items(theory_name)
        imports[key] = next(i.prop for i in items if i.ty == "thm" and i.name == name)
        axioms = logic_axioms(items)
        logic |= set(axioms)
        statements.update(axioms)
        todo = [imports[key], *axioms.values()]
        while todo:
            prop = todo.pop()
            for t in types_in(prop) - set(types):
                declared, found = type_meaning(t, items)
                types[t] = {"type": t, "declared": declared, "obligations": sorted(found)}
                statements.update(found)
                todo.extend(found.values())
            for c in prop.get_consts():
                lean = lean_name(c, vocab).replace("«", "").replace("»", "")
                if lean in entries:
                    continue
                if lean == f"HolPy.{c.name}":  # one constant for all types
                    c = Const(c.name, theory.thy.get_term_sig(c.name))
                found = meaning(c, items)
                entries[lean] = {"constant": c.name, "type": shown(c.T), "lean": lean,
                                 "definition": "", "obligations": sorted(found)}
                statements.update(found)
                todo.extend(found.values())
    if failed := compile_all(imports, statements):
        return failed
    report = audit()
    if report["failed"]:
        print(report["failed"])
        return 1
    for lean, definition in report["read"]:
        entries[lean]["definition"] = definition
    data = {
        "_about": "The HolPy constants and types a Lean import may use, and what each constant is "
                  "in Lean. The types nat, real and set are Mathlib's Nat, Real and Set "
                  "(Audit.lean). Trusted: read every change. See holpy/certificates/lean.py.",
        "constants": [entries[k] for k in sorted(entries)],
        "types": [types[t] for t in sorted(types)],
        "logic": sorted(logic),
        "statements": {n: {"says": shown(closed(p)), "sha256": canon.statement_hash(closed(p))}
                       for n, p in sorted(statements.items())}}
    CONSTANTS_PATH.write_text(json.dumps(data, indent=1, ensure_ascii=False) + "\n",
                              encoding="utf-8")
    return 0


# Both halves ----------------------------------------------------------------------------

def imported() -> dict[str, dict[str, Any]]:
    """The library statements recorded as imported from Lean: ``{"theory.theorem": record}``."""
    from holpy.pyproof.imports import library_imports
    return {k: v for k, v in library_imports().items() if v["source"] in SOURCES}


def mathlib_commit() -> str:
    manifest = json.loads((LEAN_DIR / "lake-manifest.json").read_text(encoding="utf-8"))
    return next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")


def compile_all(imports: dict[str, Term], needs: dict[str, Term]) -> int:
    proofs = json.loads((LEAN_DIR / "proofs.json").read_text(encoding="utf-8"))
    if missing := sorted((set(imports) | set(needs)) - set(proofs)):
        raise LeanError(f"proofs.json names no proof of {missing}")
    entries = {k: (p, proofs[k]) for k, p in imports.items()}
    entries.update({obligation_key(o): (p, proofs[o]) for o, p in sorted(needs.items())})
    (LEAN_DIR / "HolPy" / "Statements.lean").write_text(script(entries), encoding="utf-8")
    build = subprocess.run(["lake", "build", "HolPy.Statements"], cwd=LEAN_DIR,
                           capture_output=True, text=True)
    if build.returncode:
        print(build.stdout[-3000:], build.stderr[-1000:])
    return build.returncode


def build_all() -> int:
    imports, needs = {}, {}
    for key in imported():
        imports[key], found, _ = statement(key)
        needs.update(found)
    return compile_all(imports, needs)


def from_source(record: dict[str, Any], cert: dict[str, Any]) -> bool:
    """Whether the proof is what the record says. For ``mathlib`` it is the named theorem, applied
    to the statement's variables and hypotheses, with no lemma of ours. For ``lean`` our lemma
    behind it mentions the named theorem; how it uses it only the lemma can tell."""
    if record["source"] == "mathlib":
        return not cert["ours"] and cert["is"] == record["name"]
    return cert["ours"] and record["name"] in cert["cites"]


def audit_all() -> int:
    """Audit every import, and write the certificates if all of them pass."""
    records = imported()
    found = {key: statement(key) for key in records}
    accepted = load_accepted()
    props = {k: prop for k, (prop, _, _) in found.items()}
    needs = {k: n for k, (_, n, _) in found.items()}
    report = audit()
    state = judge(report, props, needs, accepted)
    for k, s in state.items():
        if s == "ok" and not from_source(records[k], report["proved"][k]):
            state[k] = s = f"the proof is not from {records[k]['source']}: {records[k]['name']}"
        print(f"{k}: {s}, {len(needs[k])} obligations")
    if any(s != "ok" for s in state.values()):
        return 1
    commit = mathlib_commit()
    data = {"mathlib": commit, "certified": {
        k: certificate_hash(props[k], needs[k], accepted, records[k], commit)
        for k in sorted(props)}}
    CERTIFIED_PATH.write_text(json.dumps(data, indent=1) + "\n", encoding="utf-8")
    return 0


def main() -> int:
    steps = sys.argv[1:] or ["build", "audit"]
    if steps == ["propose"]:
        return propose()
    if "build" in steps and (failed := build_all()):
        return failed
    if "audit" not in steps:
        return 0
    result = audit_all()
    if "build" in steps:
        print("Our Lean files were compiled on this machine, which can run any code in them: "
              "this result counts only if they were read first.")
    return result


if __name__ == "__main__":
    raise SystemExit(main())
