"""Statements proved in Lean: which constants are accepted, and what a stored certificate is
worth now. Lean itself is run by :mod:`holpy.certificates.lean_build`.

A HolPy statement is written in Lean with one Lean constant per HolPy constant. A separate
audit re-checks the compiled proofs and prints each statement in HolPy's canonical text
(:mod:`holpy.certificates.canon`), which is compared with the statement itself.

Only the constants and types in ``library/meta/lean_constants.json`` are accepted. A person has read
each entry: the constant with its type, its exact Lean definition, and its obligations, the
definitions and axioms HolPy has about it, which must be proved in Lean under the same
reading. The obligations are found again in the library's items at every check, and an entry
that no longer names exactly those is refused, as is any constant without an entry.

An install carries one hash per certified statement (``lean_certificates.json``).
:func:`recheck` computes it again from the library and the list as they are now. A matching
hash shows that nothing drifted since the run, not that the run happened: for that the
repository repeats the run at every release.

Everything here is trusted.
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Iterable

from holpy.certificates import canon
from holpy.kernel.term import Const, Forall, Term, Var
from holpy.kernel.type import TConst, Type

META = Path(__file__).resolve().parents[1] / "library" / "meta"
CONSTANTS_PATH = META / "lean_constants.json"
CERTIFIED_PATH = META / "lean_certificates.json"

#: Where an import comes from: a theorem Mathlib has, or a Lean proof of ours that uses one.
SOURCES = ("mathlib", "lean")


class LeanError(Exception):
    """A statement cannot be accepted: a constant or an entry is not what was read."""


#: The axioms of the reals. HolPy stores them as statements without a proof, so unlike the
#: axioms marked as such they cannot be told from an ordinary gap by looking at the item.
UNPROVED = {"real": [
    "real_add_assoc", "real_add_comm", "real_add_lid", "real_add_linv", "real_mult_assoc",
    "real_mult_comm", "real_mul_lid", "real_mul_linv", "real_inv_0", "real_add_ldistrib",
    "real_le_refl", "real_le_antisym", "real_le_trans_conj", "real_le_total",
    "real_le_ladd_imp", "real_le_mul_conj", "real_of_nat_add", "real_of_nat_eq",
    "real_of_nat_le", "real_of_nat_mul", "sup_conj"]}

#: The constants and types of the logic itself, which are the same in Lean.
KERNEL = {"equals", "implies", "all"}
KERNEL_TYPES = {"bool", "fun"}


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
        elif item.ty == "type.def":
            if c.name in (item.abs_name, item.rep_name):
                for n, p in _theorems(item).items():
                    put(n, p)
        elif item.ty == "thm.ax":
            if any(c.name == d.name and _may_overlap(d.T, c.T)
                   for d in item.prop.get_consts()):
                put(item.name, item.prop)
    for type_name in {T.name for T in _parts(c.T)} & set(UNPROVED):
        for n, p in _unproved(type_name, items).items():
            if any(c.name == d.name and _may_overlap(d.T, c.T) for d in p.get_consts()):
                put(n, p)
    if not out:
        raise LeanError(f"nothing in HolPy says what {c.name} :: {c.T} means")
    return out


def _unproved(type_name: str, items: Iterable[Any]) -> dict[str, Term]:
    names = UNPROVED.get(type_name, [])
    found = {i.name: i.prop for i in items if i.ty == "thm" and i.name in names}
    if len(found) != len(names):
        raise LeanError(f"axioms of {type_name} are missing: "
                        f"{sorted(set(names) - set(found))}; load realset")
    return found


def type_meaning(name: str, items: Iterable[Any]) -> tuple[str, dict[str, Term]]:
    """How the type is declared, and every axiom that mentions it. For a datatype these
    include that its constructors differ, are one to one, and give all its elements."""
    declared = [i for i in items if i.ty.startswith("type.") and i.name == name]
    if len(declared) != 1:
        raise LeanError(f"the type {name} is declared {len(declared)} times")
    out = _theorems(declared[0]) | _unproved(name, items)
    out.update((i.name, i.prop) for i in items if i.ty == "thm.ax" and name in types_in(i.prop))
    if not out:
        raise LeanError(f"nothing in HolPy says what the type {name} is")
    return f"{declared[0].ty}, {len(declared[0].args)} arguments", out


def types_in(t: Term) -> set[str]:
    """The type constructors in a statement, those of the logic left out."""
    if t.is_comb():
        return types_in(t.fun) | types_in(t.arg)
    if t.is_abs():
        return {T.name for T in _parts(t.var_T)} - KERNEL_TYPES | types_in(t.body)
    if t.is_bound():
        return set()
    return {T.name for T in _parts(t.T)} - KERNEL_TYPES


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
class TypeEntry:
    """One accepted type. ``Audit.lean`` says which Lean type each of them is."""
    declared: str
    obligations: frozenset[str]


@dataclass(frozen=True)
class Accepted:
    """The list a person has read. ``statements`` has the hash of every obligation, and
    ``logic`` names the axioms about the kernel's own constants, which every result needs."""
    entries: tuple[Entry, ...]
    types: dict[str, TypeEntry]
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
        const = Const(d["constant"], parser.parse_type(d["type"], check_type=False))
        for e in entries:
            if e.lean == d["lean"] or (
                    e.const.name == const.name and _may_overlap(e.const.T, const.T)):
                raise LeanError(f"two entries for {const.name} or {d['lean']}")
        entries.append(Entry(const, d["lean"], d["definition"], frozenset(d["obligations"])))
    types = {d["type"]: TypeEntry(d["declared"], frozenset(d["obligations"]))
             for d in data["types"]}
    return Accepted(tuple(entries), types, frozenset(data["logic"]),
                    {n: s["sha256"] for n, s in data["statements"].items()})


def load_accepted() -> Accepted:
    return parse_accepted(json.loads(CONSTANTS_PATH.read_text(encoding="utf-8")))


def logic_axioms(items: Iterable[Any]) -> dict[str, Term]:
    """Axioms about the kernel's own constants alone: every statement rests on them."""
    return {i.name: i.prop for i in items
            if i.ty == "thm.ax" and all(c.name in KERNEL for c in i.prop.get_consts())}


def obligations(prop: Term, items: list[Any], accepted: Accepted) -> dict[str, Term]:
    """Every definition and axiom behind the constants and types of ``prop``, and behind the
    ones those mention. All must be accepted, with these definitions and axioms."""
    out: dict[str, Term] = {}

    def add(what: str, found: dict[str, Term], names: frozenset[str]) -> None:
        if set(found) != names:
            raise LeanError(f"the entry of {what} was read with other obligations; "
                            f"they differ in {sorted(set(found) ^ names)}")
        for n, p in found.items():
            if accepted.statements.get(n) != canon.statement_hash(closed(p)):
                raise LeanError(f"{n}, an obligation of {what}, is not the statement read")
            out[n] = p
            todo.append(p)

    todo = [prop]
    add("the logic", logic_axioms(items), accepted.logic)
    seen: set[str] = set()
    while todo:
        p = todo.pop()
        for e in map(accepted.entry, p.get_consts()):
            if e.lean not in seen:
                seen.add(e.lean)
                # at the entry's own type, so for all its instances at once
                add(e.lean, meaning(e.const, items), e.obligations)
        for name in types_in(p) - seen:
            seen.add(name)
            if name not in accepted.types:
                raise LeanError(f"the type {name} is not on the list of accepted types")
            declared, found = type_meaning(name, items)
            if declared != accepted.types[name].declared:
                raise LeanError(f"the type {name} was read with another declaration")
            add(f"the type {name}", found, accepted.types[name].obligations)
    return out


# What an install carries ----------------------------------------------------------------

def certificate_hash(prop: Term, needs: dict[str, Term], accepted: Accepted,
                     record: dict[str, Any], mathlib: str) -> str:
    """The one hash kept per certified statement. It binds the statement, its obligations, the
    Lean definition of every constant in them, how their types are declared, the record of
    the import (source and theorem), and the Mathlib commit."""
    used = {accepted.entry(c).lean: accepted.entry(c).definition
            for p in [prop, *needs.values()] for c in p.get_consts()}
    types = {t: accepted.types[t].declared for p in [prop, *needs.values()] for t in types_in(p)}
    return canon.sha256_text(json.dumps([
        canon.HASH_FORMAT, sorted(record.items()), mathlib, canon.statement_hash(closed(prop)),
        sorted((n, canon.statement_hash(closed(p))) for n, p in needs.items()),
        sorted(used.items()), sorted(types.items())], ensure_ascii=True))


def statement(key: str) -> tuple[Term, dict[str, Term], Accepted]:
    """The library statement ``theory.theorem``, its obligations, and the list. The theory
    that was current is current again afterwards."""
    from holpy.kernel import theory
    before = theory.thy
    theory_name, name = key.split(".", 1)
    try:
        items = library_items(theory_name)
        props = [i.prop for i in items if i.ty == "thm" and i.name == name]
        if len(props) != 1:
            raise LeanError("the statement no longer exists")
        accepted = load_accepted()
        return props[0], obligations(props[0], items, accepted), accepted
    finally:
        theory.thy = before


def recheck(key: str, record: dict[str, Any]) -> tuple[str, str]:
    """``(status, reason)`` of a library statement that ``imports.json`` has this record of:
    ``"verified"``, ``"stale"`` (it, a definition it rests on or an entry of the list
    changed) or ``"unverified"`` (no certificate). Lean is not run."""
    try:
        data = json.loads(CERTIFIED_PATH.read_text(encoding="utf-8"))
    except FileNotFoundError:
        return "unverified", "no certificate"
    if key not in data["certified"]:
        return "unverified", "no certificate"
    try:
        prop, needs, accepted = statement(key)
        now = certificate_hash(prop, needs, accepted, record, data["mathlib"])
    except LeanError as e:
        return "stale", str(e)
    if now != data["certified"][key]:
        return "stale", "the statement, or what its constants rest on, changed"
    return "verified", ""


__all__ = ["Accepted", "Entry", "LeanError", "SOURCES", "certificate_hash", "closed",
           "expected_text", "load_accepted", "meaning", "obligations", "parse_accepted",
           "recheck", "statement"]
