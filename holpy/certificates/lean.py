"""Statements proved in Lean: writing them, and judging what Lean's audit prints. Prototype.

A HolPy statement is written in Lean with one Lean constant per HolPy constant, all from
``certificates/lean/HolPy/Vocabulary.lean``. ``certificates/lean/Audit.lean``, a program of
its own, re-checks the compiled proofs and gives each statement in HolPy's canonical text
(:mod:`holpy.certificates.canon`), which is compared with the statement itself.

Only the constants in ``certificates/lean/accepted.json`` are accepted. A person has read
each entry: the constant with its type, its exact Lean definition, and its obligations, the
definitions and axioms HolPy has about it, which must be proved in Lean under the same
reading. The obligations are found again in the library's items at every check, and an entry
that no longer names exactly those is refused, as is any constant without an entry.

Trusted here: everything up to "Writing the Lean file", ``accepted.json``, and in
:func:`main` the half that audits. The functions that write are not.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Iterable

from holpy.certificates import canon
from holpy.kernel.term import Const, Forall, Term, Var
from holpy.kernel.type import TConst, Type

LEAN_DIR = Path(__file__).resolve().parents[2] / "certificates" / "lean"


class LeanError(Exception):
    """A statement cannot be written in the vocabulary, or nothing says what it means."""


#: The axioms of the reals. HolPy stores them as statements without a proof, so unlike the
#: axioms marked as such they cannot be told from an ordinary gap by looking at the item.
UNPROVED = {("real", c): [
    "real_add_assoc", "real_add_comm", "real_add_lid", "real_add_linv", "real_mult_assoc",
    "real_mult_comm", "real_mul_lid", "real_mul_linv", "real_inv_0", "real_add_ldistrib",
    "real_le_refl", "real_le_antisym", "real_le_trans_conj", "real_le_total",
    "real_le_ladd_imp", "real_le_mul_conj", "real_of_nat_add", "real_of_nat_eq",
    "real_of_nat_le", "real_of_nat_mul", "sup_conj"]
    for c in ("of_nat", "plus", "times", "uminus", "real_inverse", "less_eq")}

KERNEL = {"equals", "implies", "all"}


def closed(prop: Term) -> Term:
    """``prop`` closed over its free variables in name order."""
    for v in sorted(prop.get_vars(), key=lambda v: v.name, reverse=True):
        prop = Forall(Var(v.name, v.T), prop)
    return prop


def expected_text(prop: Term) -> str:
    """What the audit must print for the statement: HolPy's own canonical text."""
    return canon.term_text(closed(prop)).replace("(V '", "(V ")


# What a statement's constants mean ------------------------------------------------------

def library_items(theory_name: str) -> list[Any]:
    """The items of a theory and everything it imports. Loads the theory."""
    from holpy.logic import basic
    basic.load_theory(theory_name)
    names = basic.get_import_order([theory_name])
    items = [i for n in names for i in basic.load_theory_cache(n)["content"]]
    broken = [i.name for i in items if i.error is not None]
    if broken:
        raise LeanError(f"items that cannot be read, so axioms may be missing: {broken}")
    return items


def _theorems(item: Any) -> dict[str, Term]:
    """The statements an item adds, with ordinary (not schematic) variables."""
    return {e.name: e.th.prop for e in item.get_extension() if e.is_theorem()}


def _general(c: Term, name: str, T: Type) -> dict[str, Type] | None:
    """How the constant ``name :: T`` of an item is specialised to ``c``, if it can be."""
    if c.name != name:
        return None
    inst: dict[str, Type] = {}

    def match(a: Type, b: Type) -> bool:
        if a.is_tvar():
            return inst.setdefault(a.name, b) == b
        return b.is_tconst() and a.name == b.name and len(a.args) == len(b.args) and \
            all(match(x, y) for x, y in zip(a.args, b.args))
    return inst if match(T, c.T) else None


def _may_overlap(a: Type, b: Type) -> bool:
    """Whether some type is an instance of both; may say yes too often, never no wrongly."""
    if not (a.is_tconst() and b.is_tconst()):
        return True
    return a.name == b.name and len(a.args) == len(b.args) and all(
        _may_overlap(x, y) for x, y in zip(a.args, b.args))


def meaning(c: Term, items: Iterable[Any]) -> dict[str, Term]:
    """Every definition and axiom of the library about ``c`` at the type it is used at, or at
    any type that has instances in common with it.

    Taken from the items' kinds, never from theorem names: a theorem that happens to be
    called ``conj_def`` is not a definition and changes nothing here.

    An overloaded constant is refused at a type with variables. Such a type can become any
    type, and nobody lists what every type assumes about the constant (see UNPROVED)."""
    out: dict[str, Term] = {}
    if c.name in KERNEL:
        return out
    if _by_type(c):
        raise LeanError(f"the overloaded {c.name} is used at an open type, {c.T}")

    def put(name: str, prop: Term) -> None:
        if out.setdefault(name, prop) != prop:
            raise LeanError(f"two different statements are called {name}")

    def add(name: str, prop: Term, inst: dict[str, Type]) -> None:
        # all of the instantiation or none: a part of it could capture a type variable
        if any(T.is_tconst() for T in inst.values()):
            prop = _subst(prop, inst)
            name += "." + "_".join(
                T.name if T.is_tconst() and not T.args else
                canon.sha256_text(canon.type_text(T))[:6] for _, T in sorted(inst.items()))
        put(name, prop)

    for item in items:
        if item.ty in ("def", "def.ind", "def.pred"):
            if c.name == item.name and _may_overlap(item.type, c.T):
                inst = _general(c, item.name, item.type) or {}
                # only a definition through overloaded constants depends on the type
                props = _theorems(item)
                for n, p in props.items():
                    add(n, p, inst if _overloaded(p, item.name) else {})
        elif item.ty == "type.ind":
            if any(c.name == k["name"] and _may_overlap(k["type"], c.T) for k in item.constrs):
                for n, p in _theorems(item).items():
                    put(n, p)
        elif item.ty == "thm.ax":
            if any(c.name == d.name and _may_overlap(d.T, c.T)
                   for d in item.prop.get_consts()):
                put(item.name, item.prop)
    for (type_name, const), names in UNPROVED.items():
        if const == c.name and any(T.name == type_name for T in _parts(c.T)):
            found = {i.name: i.prop for i in items if i.ty == "thm" and i.name in names}
            if len(found) != len(names):
                raise LeanError(f"axioms of {type_name} are missing: "
                                f"{sorted(set(names) - set(found))}; load realset")
            for n, p in found.items():
                put(n, p)
    if not out:
        raise LeanError(f"nothing in HolPy says what {c.name} :: {c.T} means")
    return out


def _parts(T: Type) -> list[Type]:
    return [T] + [p for a in T.args for p in _parts(a)] if T.is_tconst() else []


def _by_type(c: Term) -> bool:
    """Whether what ``c`` means depends on what the variables in its type become."""
    from holpy.kernel import theory
    # uminus is overloaded in use, but not declared so in the library
    return bool(c.T.get_tvars()) and (
        theory.thy.is_overload_const(c.name) or c.name == "uminus")


def _overloaded(prop: Term, name: str) -> bool:
    return any(_by_type(d) for d in prop.get_consts() if d.name != name)


def _subst(t: Term, inst: dict[str, Type]) -> Term:
    from holpy.kernel.term import Abs, Bound, Comb, Const

    def ty(T: Type) -> Type:
        if T.is_tvar():
            return inst.get(T.name, T)
        return TConst(T.name, *[ty(a) for a in T.args])
    if t.is_var():
        return Var(t.name, ty(t.T))
    if t.is_const():
        return Const(t.name, ty(t.T))
    if t.is_comb():
        return Comb(_subst(t.fun, inst), _subst(t.arg, inst))
    if t.is_abs():
        return Abs(t.var_name, ty(t.var_T), _subst(t.body, inst))
    return Bound(t.n)


# The constants that are accepted --------------------------------------------------------

@dataclass(frozen=True)
class Entry:
    """One accepted constant: at this type, or at every instance of it if it has variables."""
    const: Term
    lean: str
    definition: str
    obligations: frozenset[str]


@dataclass(frozen=True)
class Accepted:
    """The list a person has read. ``statements`` has the hash of every obligation, and
    ``logic`` names the axioms about the kernel's own constants, which every result needs."""
    entries: tuple[Entry, ...]
    logic: frozenset[str]
    statements: dict[str, str]

    def entry(self, c: Term) -> Entry:
        for e in self.entries:
            if _general(c, e.const.name, e.const.T) is not None:
                return e
        raise LeanError(f"{c.name} :: {c.T} is not on the list of accepted constants")


def parse_accepted(data: dict[str, Any]) -> Accepted:
    from holpy.syntax import parser
    entries: list[Entry] = []
    for d in data["constants"]:
        const = Const(d["constant"], parser.parse_type(d["type"]))
        for e in entries:
            if e.lean == d["lean"] or (
                    e.const.name == const.name and _may_overlap(e.const.T, const.T)):
                raise LeanError(f"two entries for {const.name} or {d['lean']}")
        entries.append(Entry(const, d["lean"], d["definition"], frozenset(d["obligations"])))
    return Accepted(tuple(entries), frozenset(data["logic"]),
                    {n: s["sha256"] for n, s in data["statements"].items()})


def load_accepted() -> Accepted:
    return parse_accepted(json.loads((LEAN_DIR / "accepted.json").read_text(encoding="utf-8")))


def logic_axioms(items: Iterable[Any]) -> dict[str, Term]:
    """Axioms about the kernel's own constants alone: every statement rests on them."""
    return {i.name: i.prop for i in items
            if i.ty == "thm.ax" and all(c.name in KERNEL for c in i.prop.get_consts())}


def obligations(prop: Term, items: list[Any], accepted: Accepted) -> dict[str, Term]:
    """Every definition and axiom behind the constants of ``prop``, and behind the constants
    those mention. All constants must be accepted, with these definitions and axioms."""
    out: dict[str, Term] = {}

    def add(what: str, found: dict[str, Term], names: frozenset[str]) -> None:
        if set(found) != names:
            raise LeanError(f"the entry of {what} was read with other obligations; "
                            f"they differ in {sorted(set(found) ^ names)}")
        for n, p in found.items():
            if accepted.statements.get(n) != canon.statement_hash(closed(p)):
                raise LeanError(f"{n}, an obligation of {what}, is not the statement read")
            out[n] = p
            todo.extend(p.get_consts())

    todo = list(prop.get_consts())
    add("the logic", logic_axioms(items), accepted.logic)
    seen: set[str] = set()
    while todo:
        e = accepted.entry(todo.pop())
        if e.lean not in seen:
            seen.add(e.lean)
            # at the entry's own type, so for all its instances at once
            add(e.lean, meaning(e.const, items), e.obligations)
    return out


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
    out = ["import HolPy.Bridge\n-- Generated by holpy.certificates.lean. Do not edit.\n"
           "set_option linter.all false\n"]
    for key, (prop, name) in entries.items():
        if not _NAME.fullmatch(name) or not re.fullmatch(r"[\w.]+", key):
            raise ValueError(f"not a theorem name: {key!r}, {name!r}")
        binders = "".join(f" {{{a} : Type}} [Nonempty {a}]" for a in type_variables(prop))
        out.append(f"theorem Cert.«{key}»{binders} :\n    {lean_statement(prop)} :=\n"
                   f"  by holpy_exact {name}\n")
    return "\n".join(out)


def shown(t: Term | Type) -> str:
    """How ``accepted.json`` writes a statement or type, whatever the printer is set to."""
    from holpy.syntax.settings import global_setting
    with global_setting(unicode=False, highlight=False, line_length=None):
        return str(t)


def propose() -> int:
    """Write ``accepted.json`` for the prototype as it is compiled now. It counts as accepted
    only once a person has read it: compare the changes with the version before."""
    from holpy.kernel import theory
    items, props = load_prototype()
    vocab = vocabulary()
    definitions = dict(audit()["read"])
    logic = logic_axioms(items)
    statements, entries = dict(logic), {}
    todo = [c for p in [*props.values(), *logic.values()] for c in p.get_consts()]
    while todo:
        c = todo.pop()
        lean = lean_name(c, vocab).replace("«", "").replace("»", "")
        if lean in entries:
            continue
        if lean == f"HolPy.{c.name}":  # one constant for all types
            c = Const(c.name, theory.thy.get_term_sig(c.name))
        found = meaning(c, items)
        entries[lean] = {"constant": c.name, "type": shown(c.T), "lean": lean,
                         "definition": definitions[lean], "obligations": sorted(found)}
        statements.update(found)
        todo.extend(d for p in found.values() for d in p.get_consts())
    data = {
        "constants": [entries[k] for k in sorted(entries)],
        "logic": sorted(logic),
        "statements": {n: {"says": shown(closed(p)), "sha256": canon.statement_hash(closed(p))}
                       for n, p in sorted(statements.items())}}
    (LEAN_DIR / "accepted.json").write_text(
        json.dumps(data, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    return 0


# The prototype --------------------------------------------------------------------------

def load_prototype() -> tuple[list[Any], dict[str, Term]]:
    """The library's items with the prototype's on top, and the prototype's statements."""
    from holpy.kernel import theory
    from holpy.server import items as server_items
    data = json.loads((LEAN_DIR / "prototype.json").read_text(encoding="utf-8"))
    base, *more = data["imports"]
    if more:
        raise LeanError(f"only one import is loaded, so nothing would see {more}")
    items = library_items(base)
    props = {}
    for d in data["content"]:
        item = server_items.parse_item(d)
        if item.error:
            raise item.error
        theory.thy.unchecked_extend(item.get_extension())
        items.append(item)
        if item.ty == "thm":
            props[item.name] = item.prop
    return items, props


def prototype_entries() -> tuple[
        dict[str, Term], dict[str, dict[str, Term]], dict[str, dict], Accepted]:
    """The statements, the obligations of each, the proof named for each of them all, and the
    accepted constants."""
    items, props = load_prototype()
    accepted = load_accepted()
    table = json.loads((LEAN_DIR / "proofs.json").read_text(encoding="utf-8"))
    proofs = {k: v if isinstance(v, dict) else {"by": v} for k, v in table.items()}
    needs = {k: obligations(p, items, accepted) for k, p in props.items()}
    missing = sorted({o for n in needs.values() for o in n if o not in proofs})
    if missing:
        raise LeanError(f"obligations without a proof: {', '.join(missing)}")
    return props, needs, proofs, accepted


def main() -> int:
    """Check the prototype's statements and all their obligations in Lean. First, in
    ``certificates/lean``: ``lake exe cache get`` (Mathlib, 7.7 GB). ``build`` and ``audit``
    do one half each, so that the audit can run where our Lean files were never compiled.
    ``propose`` writes ``accepted.json`` after a build, for a person to read."""
    steps = sys.argv[1:] or ["build", "audit"]
    if steps == ["propose"]:
        return propose()
    props, needs, proofs, accepted = prototype_entries()
    if "build" in steps:
        entries = {obligation_key(o): (p, proofs[o]["by"])
                   for n in needs.values() for o, p in n.items()}
        entries.update({k: (p, proofs[k]["by"]) for k, p in props.items()})
        (LEAN_DIR / "HolPy" / "Statements.lean").write_text(script(entries), encoding="utf-8")
        build = subprocess.run(["lake", "build", "HolPy.Statements"], cwd=LEAN_DIR,
                               capture_output=True, text=True)
        if build.returncode:
            print(build.stdout[-3000:])
            return 1
    if "audit" not in steps:
        return 0
    report = audit()
    state = judge(report, props, needs, accepted)
    for k, s in state.items():
        if s != "ok":
            print(f"{k}: {s}")
            continue
        cert, src = report["proved"][k], proofs[k].get("from", "")
        kind = "uses no lemma of ours" if not cert["ours"] else "uses our Lean lemmas" + (
            f", which mention {src}" if src in cert["cites"] and _NAME.fullmatch(src) else "")
        print(f"{k}: ok, {len(needs[k])} obligations, {kind}")
    if "build" in steps:
        print("Our Lean files were compiled on this machine, which can run any code in them: "
              "this result counts only if they were read first.")
    return int(any(s != "ok" for s in state.values()))


if __name__ == "__main__":
    raise SystemExit(main())
