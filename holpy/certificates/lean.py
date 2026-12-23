"""Statements proved in Lean: writing them, and judging what Lean's audit prints. Prototype.

A HolPy statement is written in Lean with one Lean constant per HolPy constant, all from
``certificates/lean/HolPy/Vocabulary.lean``. ``certificates/lean/Audit.lean``, a program of
its own, re-checks the compiled proofs and prints each statement in HolPy's canonical text
(:mod:`holpy.certificates.canon`), which is compared with the statement itself.

Whether a vocabulary entry means what the HolPy constant means is settled by its
obligations: the definitions and axioms of the constant, found in the library's items, must
be proved in Lean under the same reading. A constant nothing describes is refused.

Trusted here: :func:`expected_text`, :func:`obligations` with what it calls, :data:`UNPROVED`
and :func:`judge`. The functions that write Lean text are not.
"""

from __future__ import annotations

import json
import re
import subprocess
from pathlib import Path
from typing import Any, Iterable

from holpy.certificates import canon
from holpy.kernel.term import Forall, Term, Var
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
    return [i for n in names for i in basic.load_theory_cache(n)["content"] if i.error is None]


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


def meaning(c: Term, items: Iterable[Any]) -> dict[str, Term]:
    """Every definition and axiom of the library about ``c`` at the type it is used at.

    Taken from the items' kinds, never from theorem names: a theorem that happens to be
    called ``conj_def`` is not a definition and changes nothing here."""
    out: dict[str, Term] = {}
    if c.name in KERNEL:
        return out

    def add(name: str, prop: Term, inst: dict[str, Type]) -> None:
        inst = {k: T for k, T in inst.items() if not T.is_tvar()}
        if inst:
            prop = _subst(prop, inst)
            name += "." + "_".join(canon.sha256_text(canon.type_text(T))[:6] if T.args else T.name
                                   for _, T in sorted(inst.items()))
        out[name] = prop

    for item in items:
        if item.ty in ("def", "def.ind", "def.pred"):
            inst = _general(c, item.name, item.type)
            if inst is not None:
                # only a definition through overloaded constants depends on the type
                props = _theorems(item)
                for n, p in props.items():
                    add(n, p, inst if _overloaded(p, item.name) else {})
        elif item.ty == "type.ind":
            if any(_general(c, k["name"], k["type"]) is not None for k in item.constrs):
                out.update(_theorems(item))
        elif item.ty == "thm.ax":
            if any(_general(c, d.name, d.T) is not None for d in item.prop.get_consts()):
                out[item.name] = item.prop
    for (type_name, const), names in UNPROVED.items():
        if const == c.name and any(T.name == type_name for T in _parts(c.T)):
            found = {i.name: i.prop for i in items if i.ty == "thm" and i.name in names}
            out.update({n: found[n] for n in names})
    if not out:
        raise LeanError(f"nothing in HolPy says what {c.name} :: {c.T} means")
    return out


def _parts(T: Type) -> list[Type]:
    return [T] + [p for a in T.args for p in _parts(a)] if T.is_tconst() else []


def _overloaded(prop: Term, name: str) -> bool:
    from holpy.kernel import theory
    return any(d.T.get_tvars() and (theory.thy.is_overload_const(d.name) or d.name == "uminus")
               for d in prop.get_consts() if d.name != name)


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


def obligations(prop: Term, items: list[Any]) -> dict[str, Term]:
    """Every definition and axiom behind the constants of ``prop``, and behind the constants
    those mention. Constants are told apart by their full type."""
    # axioms about the kernel's own constants alone: every statement rests on them
    out = {i.name: i.prop for i in items
           if i.ty == "thm.ax" and all(c.name in KERNEL for c in i.prop.get_consts())}
    seen: set[tuple[str, str]] = set()
    todo = list(prop.get_consts())
    while todo:
        c = todo.pop()
        key = (c.name, canon.type_text(c.T))
        if key in seen:
            continue
        seen.add(key)
        for n, p in meaning(c, items).items():
            if n in out and out[n] != p:
                raise LeanError(f"two different statements are called {n}")
            if n not in out:
                out[n] = p
                todo.extend(p.get_consts())
    return out


# Judging a run --------------------------------------------------------------------------

def judge(output: str, returncode: int, props: dict[str, Term]) -> dict[str, str]:
    """``{key: "ok" or what is wrong}``. The run counts only if it reached its end."""
    lines = output.splitlines()
    if not lines or not lines[-1].startswith("END ") or \
            (returncode == 0) != (lines[-1] == "END 0"):
        return {k: "the audit did not finish" for k in props}
    got: dict[str, list[str]] = {}
    for line in lines:
        kind, _, rest = line.partition(" ")
        if kind in ("CERT", "FAIL"):
            key, _, text = rest.partition(" ")
            got.setdefault(key, []).append(text if kind == "CERT" else "FAIL " + text)
    out = {}
    for k, p in props.items():
        res = got.get(k, [])
        out[k] = ("no result" if len(res) != 1 else "ok" if res[0] == expected_text(p) else
                  res[0][5:] if res[0].startswith("FAIL ") else "a different statement was proved")
    return out


def sources(output: str) -> dict[str, tuple[str, set[str]]]:
    """``{key: ("mathlib" or "bridge", theorems our own proof cites)}``."""
    return {m[1]: (m[2], set(re.split(r"[\[\], ]+", m[3])))
            for m in re.finditer(r"^FROM (\S+) (\w+) (.*)$", output, re.M)}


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


def script(entries: dict[str, tuple[Term, str]]) -> str:
    """The Lean file that proves ``{key: (statement, name of the theorem it is)}``."""
    out = ["import HolPy.Bridge\n-- Generated by holpy.certificates.lean. Do not edit.\n"
           "set_option linter.all false\n"]
    for key, (prop, name) in entries.items():
        if not re.fullmatch(r"[\w.'₀-₉]+", name) or not re.fullmatch(r"[\w.]+", key):
            raise ValueError(f"not a theorem name: {key!r}, {name!r}")
        binders = "".join(f" {{{a} : Type}} [Nonempty {a}]" for a in type_variables(prop))
        out.append(f"theorem Cert.«{key}»{binders} :\n    {lean_statement(prop)} :=\n"
                   f"  by holpy_exact {name}\n")
    return "\n".join(out)


# The prototype --------------------------------------------------------------------------

def load_prototype() -> tuple[list[Any], dict[str, Term]]:
    """The library's items with the prototype's on top, and the prototype's statements."""
    from holpy.kernel import theory
    from holpy.server import items as server_items
    data = json.loads((LEAN_DIR / "prototype.json").read_text(encoding="utf-8"))
    items = library_items(data["imports"][0])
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


def prototype_entries() -> tuple[dict[str, Term], dict[str, dict[str, Term]], dict[str, dict]]:
    """The statements, the obligations of each, and the proof named for each of them all."""
    items, props = load_prototype()
    table = json.loads((LEAN_DIR / "proofs.json").read_text(encoding="utf-8"))
    proofs = {k: v if isinstance(v, dict) else {"by": v} for k, v in table.items()}
    needs = {k: obligations(p, items) for k, p in props.items()}
    missing = sorted({o for n in needs.values() for o in n if o not in proofs})
    if missing:
        raise LeanError(f"obligations without a proof: {', '.join(missing)}")
    return props, needs, proofs


def main() -> int:
    """Check the prototype's statements and all their obligations in Lean. First, in
    ``certificates/lean``: ``lake exe cache get`` (Mathlib, 7.7 GB)."""
    props, needs, proofs = prototype_entries()
    everything = {n: p for group in (props, *needs.values()) for n, p in group.items()}
    (LEAN_DIR / "HolPy" / "Statements.lean").write_text(
        script({n: (p, proofs[n]["by"]) for n, p in everything.items()}), encoding="utf-8")
    build = subprocess.run(["lake", "build"], cwd=LEAN_DIR, capture_output=True, text=True)
    if build.returncode:
        print(build.stdout[-3000:])
        return 1
    run = subprocess.run(["lake", "env", "lean", "--run", "Audit.lean"], cwd=LEAN_DIR,
                         capture_output=True, text=True)
    state, origin = judge(run.stdout, run.returncode, everything), sources(run.stdout)
    if run.stderr:
        print(run.stderr, end="")
        return 1
    for n, s in state.items():
        if s != "ok":
            print(f"{n}: {s} (by {proofs[n]['by']})")
    for k in props:
        ok = sum(state[n] == "ok" for n in needs[k])
        kind, cited = origin.get(k, ("?", set()))
        if kind == "bridge":
            src = proofs[k].get("from", "")
            kind = f"our Lean proof, from Mathlib's {src}" if src in cited else "our Lean proof"
        print(f"{k}: {state[k]}, {ok}/{len(needs[k])} obligations, {kind}")
    return int(any(v != "ok" for v in state.values()))


if __name__ == "__main__":
    raise SystemExit(main())
