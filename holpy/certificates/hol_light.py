"""Reading a HolPy statement in HOL Light: translation, the readable script, the raw form.

A HOL Light term is held as nested tuples ``("C", name, type)``, ``("F", name, type)``,
``("B", index)``, ``("A", fun, arg)``, ``("L", binder_name, type, body)`` with types as
canonical text; ``("R", raw, entry)`` is a closed term given in raw form, ``("P", entry, args)``
a constant applied to all its arguments that the map writes as a pattern (for example
``real_interval[a,b]``), and ``("S", term, name, type, body)`` a set ``{x | P x}``. :func:`raw` gives the text HOL Light's ``cert_tm`` prints for the same term,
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


#: the HOL Light sessions, each loading everything the one before it loads (the files are in
#: ``holpy.certificates.runner.CONTEXTS``).
CONTEXT_ORDER = ("core", "analysis", "gamma")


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

    def context(self, prop: Term) -> str:
        """The HOL Light session ``prop`` is proved in: ``"core"`` (HOL Light as ``make``
        builds it) unless one of its constants is only defined in a larger one. Each session
        of ``CONTEXT_ORDER`` loads everything the ones before it load, so the largest that a
        constant asks for serves them all."""
        found = {self.entry(c).get("context", "core") for c in prop.get_consts()}
        unknown = found - set(CONTEXT_ORDER)
        if unknown:
            raise TranslationError(f"unknown context: {sorted(unknown)}")
        return max(found, key=CONTEXT_ORDER.index, default="core")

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
        num = _numeral(t, cmap)
        if num is not None:
            return num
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
            head, args = t.strip_comb()
            if head.is_const():
                e = cmap.entry(head)
                if "apply" in e and len(args) == e["apply"][0]:
                    return ("P", e, [go(a) for a in args])
                if head.name == "collect" and len(args) == 1 and args[0].is_abs():
                    return _set_builder(go(args[0]), cmap.type(args[0].var_T))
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


_NUM = "(T num)"
_NUM_FN = "(T fun (T num) (T num))"
_NAT = "(T nat)"
_NAT_FN = "(T fun (T nat) (T nat))"


def _bits(t: Term) -> str | None:
    """HOL Light's binary form (without ``NUMERAL``) of a HolPy chain of ``bit0`` and
    ``bit1`` that ends in ``one``; ``None`` if ``t`` is not such a chain."""
    if t.is_const("one") and canon.type_text(t.T) == _NAT:
        return f"(A (C BIT1 {_NUM_FN}) (C _0 {_NUM}))"
    if t.is_comb() and t.fun.is_const() and t.fun.name in ("bit0", "bit1") and \
            canon.type_text(t.fun.T) == _NAT_FN:
        inner = _bits(t.arg)
        if inner is not None:
            return f"(A (C {t.fun.name.upper()} {_NUM_FN}) {inner})"
    return None


def _numeral(t: Term, cmap: ConstMap) -> HL | None:
    """A HolPy numeral ``of_nat (bit0 (bit1 ... one))`` at ``nat`` or ``real``, read as HOL
    Light writes the same number: ``NUMERAL`` around the binary form, under ``real_of_num``
    for a real. This is the only place where the reading is not constant by constant; it
    agrees with the constant-by-constant reading because the map's ``of_nat``, ``bit0``,
    ``bit1`` and ``one`` at ``nat`` carry their definitions as obligations, and ``NUMERAL``
    is the identity in HOL Light."""
    if not (t.is_comb() and t.fun.is_const("of_nat")):
        return None
    bits = _bits(t.arg)
    if bits is None:
        return None
    n = _bits_value(t.arg)
    num = f"(A (C NUMERAL {_NUM_FN}) {bits})"
    target = canon.type_text(t.get_type())
    if target == _NAT:
        return ("R", num, {"syntax": ["atom", str(n)]})
    e = cmap.entry(t.fun)
    if target == "(T real)" and e.get("const") == "real_of_num":
        return ("R", f"(A (C real_of_num (T fun (T num) (T real))) {num})",
                {"syntax": ["atom", f"(&{n})"]})
    return None


def _bits_value(t: Term) -> int:
    if t.is_const("one"):
        return 1
    return 2 * _bits_value(t.arg) + (1 if t.fun.name == "bit1" else 0)


def _shift(t: HL, depth: int) -> HL:
    """``t`` with its bound-variable indices at or above ``depth`` raised by one."""
    if t[0] == "B":
        return ("B", t[1] + 1) if t[1] >= depth else t
    if t[0] == "A":
        return ("A", _shift(t[1], depth), _shift(t[2], depth))
    if t[0] == "L":
        return ("L", t[1], t[2], _shift(t[3], depth + 1))
    if t[0] == "P":
        return ("P", t[1], [_shift(a, depth) for a in t[2]])
    if t[0] == "S":
        return ("S", _shift(t[1], depth), t[2], t[3], _shift(t[4], depth + 1))
    return t


def _set_builder(abs_: HL, ty: str) -> HL:
    """HolPy ``{x. P x}`` (``collect`` of an abstraction) in the form HOL Light's parser gives
    ``{x | P x}``: ``GSPEC (\\v. ?x. SETSPEC v (P x) x)``. In HOL Light a set is its own
    predicate and this term equals ``P``, which is what ``collect``'s obligations say."""
    _, name, _, body = abs_
    setspec = ("C", "SETSPEC", f"(T fun {ty} (T fun (T bool) (T fun {ty} (T bool))))",
               {"syntax": ["prefix", "SETSPEC"]})
    exists = ("C", "?", f"(T fun (T fun {ty} (T bool)) (T bool))", {"syntax": ["binder", "?"]})
    gspec = ("C", "GSPEC", f"(T fun (T fun {ty} (T bool)) (T fun {ty} (T bool)))",
             {"syntax": ["prefix", "GSPEC"]})
    # under the new binders v (outer) and x (inner): x stays B0, v is B1, outer bound
    # variables of the body move up by one.
    inner = ("A", ("A", ("A", setspec, ("B", 1)), _shift(body, 1)), ("B", 0))
    return ("S", ("A", gspec, ("L", "_v", ty, ("A", exists, ("L", name, ty, inner)))),
            name, ty, body)


def _bind(t: HL, name: str, depth: int) -> HL:
    if t[0] == "F" and t[1] == name:
        return ("B", depth)
    if t[0] == "A":
        return ("A", _bind(t[1], name, depth), _bind(t[2], name, depth))
    if t[0] == "L":
        return ("L", t[1], t[2], _bind(t[3], name, depth + 1))
    if t[0] == "P":
        return ("P", t[1], [_bind(a, name, depth) for a in t[2]])
    if t[0] == "S":
        return ("S", _bind(t[1], name, depth), t[2], t[3], _bind(t[4], name, depth + 1))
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
    if t[0] == "P":
        # an argument put under binders of the template has its bound indices raised
        under = t[1]["apply"][3] if len(t[1]["apply"]) > 3 else 0
        out = t[1]["apply"][1]
        for i, a in enumerate(t[2]):
            for _ in range(under):
                a = _shift(a, 0)
            out = out.replace(f"${i}", raw(a))
        return out
    if t[0] == "S":
        return raw(t[1])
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
            if kind == "atom" or t[0] == "R":
                return text if kind == "atom" else f"({text})"
            # a constant not in operator position: give its type, since HOL Light
            # overloads names such as + and would otherwise pick another constant
            return f"(({text}):{type_syntax(t[2])})"
        if t[0] == "P":
            out = t[1]["apply"][2]
            for i, a in enumerate(t[2]):
                out = out.replace(f"${i}", go(a, names))
            return f"({out})"
        if t[0] == "S":
            name = _fresh(t[2], names)
            return f"{{{name}:{type_syntax(t[3])} | {go(t[4], [name] + names)}}}"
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


_NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9']*")


def tactic(name: str = "", follows: list[str] | None = None) -> str:
    """The proof line of a certificate. There are two kinds and no free text.

    ``name``: the statement is the HOL Light theorem ``name`` as it stands, up to the order
    of its variables. ``follows``: the statement follows from the listed HOL Light theorems
    by HOL Light's automatic prover; an empty list means by logic alone. Only theorem names
    ever reach the script, so a table entry cannot make HOL Light do anything but prove.
    """
    for n in [name] if name else (follows or []):
        if not _NAME.fullmatch(n):
            raise ValueError(f"not a theorem name: {n!r}")
    if name and follows is None:
        return f"REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC {name}"
    if not name and follows is not None:
        return f"MESON_TAC[{'; '.join(follows)}]"
    raise ValueError("a certificate names one theorem (name) or lists theorems it follows from")


def script_line(key: str, prop: Term, cmap: ConstMap, name: str = "",
                follows: list[str] | None = None) -> str:
    """One self-contained line of a certificate script."""
    if not re.fullmatch(r"[A-Za-z_0-9.]+", key):
        raise ValueError(f"bad key {key!r}")
    return f'cert_run "{key}" `{syntax(translate(prop, cmap))}` (fun () -> {tactic(name, follows)});;'


__all__ = ["ConstMap", "TranslationError", "raw", "script_line", "syntax",
           "tactic", "translate", "type_syntax"]
