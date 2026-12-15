"""Reading a HolPy statement in HOL Light: translation, the readable script, the raw form.

A HOL Light term is held as nested tuples ``("C", name, type)``, ``("F", name, type)``,
``("B", index)``, ``("A", fun, arg)``, ``("L", binder_name, type, body)`` with types as
canonical text. :func:`raw` gives the text HOL Light's ``cert_tm`` prints for the same term,
so a proved statement can be compared with the expected one without relying on HOL Light's
parser or printer. :func:`syntax` gives the text put in the script for people to read.

This module is a generator: nothing it writes is believed until HOL Light has proved it and
the raw form printed back equals :func:`raw` of the translation.
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

from holpy.certificates import canon
from holpy.kernel.term import Term
from holpy.kernel.type import Type

MAP_PATH = Path(__file__).resolve().parents[1] / "library" / "meta" / "hol_light_map.json"

HL = tuple  # a HOL Light term as nested tuples


class TranslationError(Exception):
    """A type or constant of the statement has no entry in the map."""


class ConstMap:
    """The constant map (``holpy/library/meta/hol_light_map.json``)."""

    def __init__(self, data: dict[str, Any] | None = None) -> None:
        if data is None:
            data = json.loads(MAP_PATH.read_text(encoding="utf-8"))
        self.types: dict[str, str] = data["types"]
        self.exact: dict[tuple[str, str], dict[str, Any]] = {}
        self.generic: dict[str, dict[str, Any]] = {}
        for e in data["constants"]:
            if "type" in e:
                self.exact[(e["holpy"], e["type"])] = e
            else:
                self.generic[e["holpy"]] = e

    def type(self, T: Type) -> str:
        """The raw text of the HOL Light type that ``T`` is read as."""
        if not T.is_tconst():
            return f"(V {T.name.lstrip(chr(39)).upper()})"
        if T.name not in self.types:
            raise TranslationError(f"type {T.name} is not in the map")
        out = self.types[T.name]
        for i, a in enumerate(T.args):
            out = out.replace(f"${i}", self.type(a))
        return out

    def entry(self, c: Term) -> dict[str, Any]:
        e = self.exact.get((c.name, canon.type_text(c.T))) or self.generic.get(c.name)
        if e is None:
            raise TranslationError(f"constant {c.name} :: {c.T} is not in the map")
        return e

    def obligations(self, prop: Term) -> list[str]:
        """``theory.theorem`` names that fix the meaning of the constants ``prop`` mentions."""
        out: list[str] = []
        for c in prop.get_consts():
            for o in self.entry(c).get("obligations", []):
                if o not in out:
                    out.append(o)
        return sorted(out)


def translate(prop: Term, cmap: ConstMap) -> HL:
    """The HOL Light reading of a statement, universally closed over its free variables
    (in name order, so the result does not depend on where they first occur)."""
    frees: dict[str, str] = {}

    def go(t: Term) -> HL:
        if t.is_svar() or t.is_var():
            ty = cmap.type(t.T)
            if frees.setdefault(t.name, ty) != ty:
                raise TranslationError(f"variable {t.name} occurs at two types")
            return ("F", t.name, ty)
        if t.is_const():
            e = cmap.entry(t)
            if "term" in e:
                return ("R", e["term"], e)
            return ("C", e["const"], cmap.type(t.T), e)
        if t.is_comb():
            return ("A", go(t.fun), go(t.arg))
        if t.is_abs():
            return ("L", t.var_name, cmap.type(t.var_T), go(t.body))
        if t.is_bound():
            return ("B", t.n)
        raise TypeError(type(t).__name__)

    body = go(prop)
    for name in sorted(frees, reverse=True):
        ty = frees[name]
        forall = ("C", "!", f"(T fun (T fun {ty} (T bool)) (T bool))", cmap.generic["all"])
        body = ("A", forall, ("L", name, ty, _bind(body, name, 0)))
    return body


def _bind(t: HL, name: str, depth: int) -> HL:
    if t[0] == "F" and t[1] == name:
        return ("B", depth)
    if t[0] == "A":
        return ("A", _bind(t[1], name, depth), _bind(t[2], name, depth))
    if t[0] == "L":
        return ("L", t[1], t[2], _bind(t[3], name, depth + 1))
    return t


def raw(t: HL) -> str:
    """The text HOL Light's ``cert_tm`` prints for ``t``."""
    if t[0] == "C" or t[0] == "F":
        return f"({t[0]} {t[1]} {t[2]})"
    if t[0] == "R":
        return t[1]
    if t[0] == "A":
        return f"(A {raw(t[1])} {raw(t[2])})"
    if t[0] == "L":
        return f"(L {t[2]} {raw(t[3])})"
    return f"(B {t[1]})"


_TY = re.compile(r"\(T fun |\(T (\w+)\)|\(V (\w+)\)")


def type_syntax(text: str) -> str:
    """HOL Light concrete syntax of a raw type: ``(T fun (T real) (T bool))`` is ``(real->bool)``."""
    toks = text.replace("(", " ( ").replace(")", " ) ").split()
    pos = 0

    def parse() -> str:
        nonlocal pos
        pos += 1  # (
        kind, name = toks[pos], toks[pos + 1]
        pos += 2
        args = []
        while toks[pos] == "(":
            args.append(parse())
        pos += 1  # )
        if kind == "V":
            return name
        if name == "fun":
            return f"({args[0]}->{args[1]})"
        return ("(" + ",".join(args) + ")" if args else "") + name

    return parse()


def syntax(t: HL) -> str:
    """Readable HOL Light text of ``t``: every binder typed, every operator bracketed."""

    def go(t: HL, names: list[str]) -> str:
        if t[0] == "B":
            return names[t[1]]
        if t[0] == "F":
            return t[1]
        if t[0] in ("C", "R"):
            kind, text = t[-1]["syntax"]
            if t[0] == "C" and kind == "atom" and "type" not in t[-1]:
                return f"({text}:{type_syntax(t[2])})"
            return text if kind == "atom" else f"({text})"
        if t[0] == "L":
            name = _fresh(t[1], names)
            return f"(\\{name}:{type_syntax(t[2])}. {go(t[3], [name] + names)})"
        fun, arg = t[1], t[2]
        if fun[0] == "C" and fun[-1]["syntax"][0] == "binder" and arg[0] == "L":
            name = _fresh(arg[1], names)
            return (f"({fun[-1]['syntax'][1]}{name}:{type_syntax(arg[2])}. "
                    f"{go(arg[3], [name] + names)})")
        if fun[0] == "C" and fun[-1]["syntax"][0] == "prefix":
            return f"({fun[-1]['syntax'][1]} {go(arg, names)})"
        if (fun[0] == "A" and fun[1][0] == "C" and fun[1][-1]["syntax"][0] == "infix"):
            return f"({go(fun[2], names)} {fun[1][-1]['syntax'][1]} {go(arg, names)})"
        return f"({go(fun, names)} {go(arg, names)})"

    return go(t, [])


def _fresh(name: str, names: list[str]) -> str:
    # HOL Light does not read a name that starts with "_" (HolPy's generated "_a1") as a
    # variable. Binder names are not part of the raw form, so renaming here changes nothing
    # that is compared.
    name = name.lstrip("_") or "v"
    while name in names:
        name += "'"
    return name


_TACTIC_WORD = re.compile(r"[A-Za-z_][A-Za-z_0-9']*")
_TACTIC_OK = re.compile(r"[A-Za-z_0-9'\[\];() ]*")


def check_tactic(text: str) -> None:
    """Refuse a tactic that could do more than prove: only upper-case names (HOL Light's
    theorems and tactics), brackets, ``;`` and spaces. That leaves no strings, no printing
    and none of the lower-case OCaml and HOL Light functions (``new_axiom``, ``mk_thm``)."""
    if not _TACTIC_OK.fullmatch(text):
        raise ValueError(f"tactic has a character outside the allowed set: {text!r}")
    for w in _TACTIC_WORD.findall(text):
        if w != w.upper() or w == "CHEAT_TAC":
            raise ValueError(f"tactic uses {w!r}; only upper-case theorem and tactic names")


def tactic(name: str, bridge: str, text: str = "") -> str:
    """The proof line of a certificate.

    ``exact``: the statement is the HOL Light theorem ``name`` (up to the order of its
    variables). ``curried``: the same after HolPy's chained premises ``A ⟶ B ⟶ C`` are
    joined into HOL Light's ``A /\\ B ==> C``. ``derived``: ``text`` is a tactic that proves
    the statement, citing ``name`` if one is given.
    """
    if name and not _TACTIC_WORD.fullmatch(name):
        raise ValueError(f"not a theorem name: {name!r}")
    if bridge == "exact" and name:
        return f"REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC {name}"
    if bridge == "curried" and name:
        return f"REWRITE_TAC[IMP_IMP] THEN REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC {name}"
    if bridge == "derived" and text:
        check_tactic(text)
        if name and name not in _TACTIC_WORD.findall(text):
            raise ValueError(f"a derived bridge must cite {name}")
        return text
    raise ValueError(f"bridge {bridge!r} needs a theorem name (exact, curried) or a tactic (derived)")


def script_line(key: str, prop: Term, cmap: ConstMap, name: str, bridge: str, text: str = "") -> str:
    """One self-contained line of a certificate script."""
    if not re.fullmatch(r"[A-Za-z_0-9.]+", key):
        raise ValueError(f"bad key {key!r}")
    return f'cert_run "{key}" `{syntax(translate(prop, cmap))}` (fun () -> {tactic(name, bridge, text)});;'


__all__ = ["ConstMap", "TranslationError", "check_tactic", "raw", "script_line", "syntax",
           "tactic", "translate", "type_syntax"]
