"""Statements proved in Lean: writing them, and reading the result back. Prototype.

A HolPy statement is written in Lean with one Lean constant per HolPy constant, all from
``certificates/lean/HolPy/Vocabulary.lean``. Lean proves it and prints it back in HolPy's own
canonical text (:mod:`holpy.certificates.canon`), so the comparison is with the statement
itself, not with a translation of it. Whether a vocabulary entry means what the HolPy
constant means is settled by its obligations: HolPy's definition of the constant (found
here, not chosen by hand) must be proved in Lean under the same reading. A constant with
neither a definition nor listed axioms is refused, since nothing says what it means.
"""

from __future__ import annotations

import json
import re
import subprocess
from pathlib import Path
from typing import Any

from holpy.certificates import canon
from holpy.kernel import theory
from holpy.kernel.term import Forall, Term, Var
from holpy.kernel.type import Type

LEAN_DIR = Path(__file__).resolve().parents[2] / "certificates" / "lean"


class LeanError(Exception):
    """A statement cannot be written in the vocabulary."""


_TYPES = {"bool": "Prop", "nat": "ℕ", "real": "ℝ"}

#: What fixes the constants HolPy does not define. ``equals``, ``implies`` and ``all`` are
#: the kernel's own; ``zero``, ``Suc`` come with the datatype ``nat``.
_REAL = ["real_add_assoc", "real_add_comm", "real_add_lid", "real_add_linv", "real_mult_assoc",
         "real_mult_comm", "real_mul_lid", "real_mul_linv", "real_inv_0", "real_add_ldistrib",
         "real_le_refl", "real_le_antisym", "real_le_trans_conj", "real_le_total",
         "real_le_ladd_imp", "real_le_mul_conj", "real_of_nat_add", "real_of_nat_eq",
         "real_of_nat_le", "real_of_nat_mul", "sup_conj"]
PRIMITIVE: dict[str, list[str]] = {
    "equals": [], "implies": [], "all": [],
    "conj": ["conjI", "conjD1", "conjD2"], "disj": ["disjI1", "disjI2", "disjE"],
    "neg": ["negI", "negE"], "true": ["trueI"], "false": ["falseE"], "exists": ["exI", "exE"],
    "Some": ["some_AX"], "IF": ["if_P", "if_not_P"],
    "nat_zero": ["nat_zero_Suc_neq", "nat_Suc_inject", "nat_induct"],
    "Suc": ["nat_zero_Suc_neq", "nat_Suc_inject", "nat_induct"],
    "member": ["member_collect", "member_ext"], "collect": ["member_collect", "member_ext"],
    **{c: _REAL for c in ("real_of_nat", "real_plus", "real_times", "real_uminus",
                          "real_inverse", "real_less_eq")},
}

#: Axioms about no constant in particular; every statement rests on them.
LOGIC = ["classical", "extension", "eta_conversion"]


def closed(prop: Term) -> Term:
    """``prop`` closed over its free variables in name order."""
    for v in sorted(prop.get_vars(), key=lambda v: v.name, reverse=True):
        prop = Forall(Var(v.name, v.T), prop)
    return prop


def _type_by_type(c: Term) -> bool:
    """Whether HolPy describes the polymorphic constant ``c`` through overloaded ones, so
    that its meaning depends on the type it is used at (``abs``, ``uminus``)."""
    if c.name in PRIMITIVE:
        return False
    names = definitions(c.name)
    return not names or any(
        d.T.is_tconst() and theory.thy.is_overload_const(d.name) and d.T.get_tvars()
        for n in names for d in theory.thy.get_theorem(n, svar=False).prop.get_consts())


def full_name(c: Term) -> str:
    """The name that tells the uses of a constant at different types apart: ``real_plus``
    for ``plus`` on the reals, ``real_abs`` for the polymorphic ``abs`` there."""
    full = theory.thy.get_overload_const_name(c.name, c.T)
    if full == c.name and c.T.is_fun() and c.T.args[0].is_tconst() and _type_by_type(c):
        return f"{c.T.args[0].name}_{c.name}"
    return full


def definition_props(c: Term) -> dict[str, Term]:
    """HolPy's defining equations or listed axioms for ``c`` at the type it is used at."""
    full = full_name(c)
    names = definitions(full) or ([] if full in PRIMITIVE else definitions(c.name))
    if not names and full not in PRIMITIVE:
        raise LeanError(f"nothing in HolPy says what {full} means")
    out: dict[str, Term] = {}
    for n in names or PRIMITIVE[full]:
        prop = theory.thy.get_theorem(n, svar=False).prop
        if names and not n.startswith(full + "_def"):  # a general definition, used at one type
            general = next(d for d in prop.get_consts() if d.name == c.name)
            prop = prop.subst_type(general.T.match(c.T))
            n = f"{n}.{full[:-len(c.name) - 1]}"
        out[n] = prop
    return out


def definitions(full: str) -> list[str]:
    """The names of HolPy's defining equations of a constant."""
    return [n for n in theory.thy.get_data("theorems")
            if re.fullmatch(re.escape(full) + r"_def(_\d+)?", n)]


def vocabulary() -> set[str]:
    text = (LEAN_DIR / "HolPy" / "Vocabulary.lean").read_text(encoding="utf-8")
    return {m.replace("«", "").replace("»", "") for m in re.findall(r"^def (\S+)", text, re.M)}


def lean_name(c: Term, vocab: set[str]) -> str:
    full = full_name(c)
    name = c.name
    if full != c.name and full.endswith("_" + c.name):
        name = f"{c.name}.{full[:-len(c.name) - 1]}"
    if name not in vocab:
        raise LeanError(f"constant {full} is not in the Lean vocabulary")
    return "HolPy." + ".".join(f"«{p}»" for p in name.split("."))


def obligations(prop: Term) -> dict[str, Term]:
    """Every HolPy definition or axiom that says what the constants of ``prop`` mean,
    including the constants those definitions use."""
    out = {n: theory.thy.get_theorem(n, svar=False).prop for n in LOGIC}
    seen: set[str] = set()
    todo = [c for p in (prop, *out.values()) for c in p.get_consts()]
    while todo:
        c = todo.pop()
        if full_name(c) in seen:
            continue
        seen.add(full_name(c))
        for n, p in definition_props(c).items():
            if n not in out:
                out[n] = p
                todo.extend(p.get_consts())
    return out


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
    return sorted(set(re.findall(r"\(V '?(\w+)\)", canon.term_text(closed(prop)))))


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


def lean_theorem(key: str, prop: Term, proof: str) -> str:
    binders = "".join(f" {{{a} : Type}} [Nonempty {a}]" for a in type_variables(prop))
    return (f"theorem Cert.«{key}»{binders} :\n    {lean_statement(prop)} := {proof}\n"
            f'#holpy_cert "{key}" Cert.«{key}»\n')


def expected_text(prop: Term) -> str:
    """What Lean must print for the statement: HolPy's own canonical text."""
    return canon.term_text(closed(prop)).replace("(V '", "(V ")


def parse_output(out: str) -> dict[str, str]:
    """``{key: text}`` from the ``CERT`` lines of a Lean run."""
    text = re.sub(r"\n\s+", " ", out)
    return {m[1]: m[2].strip() for m in re.finditer(r"CERT (\S+) OK (\(.*)", text)}


def load_prototype() -> dict[str, Any]:
    """Load the prototype's definitions and statements on top of the library."""
    from holpy.logic import basic
    from holpy.server import items
    data = json.loads((LEAN_DIR / "prototype.json").read_text(encoding="utf-8"))
    for name in data["imports"]:
        basic.load_theory(name)
    for d in data["content"]:
        item = items.parse_item(d)
        if item.error:
            raise item.error
        theory.thy.unchecked_extend(item.get_extension())
    return data


def script(entries: dict[str, tuple[Term, str]]) -> str:
    """The Lean file that proves ``{key: (statement, name of the theorem it is)}``. Only
    names reach the file; the proof is always the fixed ``holpy_exact``."""
    for key, (_, name) in entries.items():
        if not re.fullmatch(r"[\w.'₀-₉]+", name) or not re.fullmatch(r"[\w.]+", key):
            raise ValueError(f"not a theorem name: {key!r}, {name!r}")
    return ("import HolPy.Bridge\n-- Generated by holpy.certificates.lean. Do not edit.\n"
            "set_option linter.all false\n\n"
            + "\n".join(lean_theorem(k, p, f"by holpy_exact {n}")
                        for k, (p, n) in entries.items()))


def main() -> int:
    """Check the prototype's statements and all their obligations in Lean. First, in
    ``certificates/lean``: ``lake exe cache get`` (Mathlib, 7.7 GB) and ``lake build``."""
    data = load_prototype()
    proofs = json.loads((LEAN_DIR / "proofs.json").read_text(encoding="utf-8"))
    props = {d["name"]: theory.thy.get_theorem(d["name"], svar=False).prop
             for d in data["content"] if d["ty"] == "thm"}
    needs = {k: obligations(p) for k, p in props.items()}
    everything = {n: p for group in (props, *needs.values()) for n, p in group.items()}
    missing = [n for n in everything if n not in proofs]
    if missing:
        raise LeanError(f"obligations without a proof: {', '.join(missing)}")
    path = LEAN_DIR / "Statements.lean"
    path.write_text(script({n: (p, proofs[n]) for n, p in everything.items()}), encoding="utf-8")
    run = subprocess.run(["lake", "env", "lean", str(path)], cwd=LEAN_DIR, capture_output=True, text=True)
    got = parse_output(run.stdout)
    for line in run.stdout.splitlines():
        if ": error" in line:
            print(line)
    state = {n: "no result" if n not in got else
             "ok" if got[n] == expected_text(p) else "different statement"
             for n, p in everything.items()}
    for n in state:
        if state[n] != "ok":
            print(f"{n}: {state[n]} (by {proofs[n]})")
    for k in props:
        bad = [n for n in needs[k] if state[n] != "ok"]
        kind = "our Lean proof" if proofs[k].startswith("HolPyBridge.") else f"Mathlib {proofs[k]}"
        print(f"{k}: {state[k]}, {len(needs[k]) - len(bad)}/{len(needs[k])} obligations, {kind}")
    return int(any(v != "ok" for v in state.values()))


if __name__ == "__main__":
    raise SystemExit(main())
