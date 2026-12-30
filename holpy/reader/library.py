"""The statements of a library for a reader, each with the definitions that it uses.

:class:`Reader` collects :class:`Shown` theorems and, in :attr:`Reader.glossary`, a
:class:`Meaning` for every constant and type that they speak of, directly or through other
definitions. All LaTeX comes from the terms that the theory loader made of the stored statements;
the words next to it are fixed, except a title and a text that the caller gives.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import Any, Iterable, Sequence

from holpy.kernel.term import Const, Var
from holpy.kernel.type import TConst, TVar
from holpy.logic import basic
from holpy.reader.latex import Entry, Link, Notation, Statement, statement, term_latex, type_latex
from holpy.syntax import printer
from holpy.syntax.settings import global_setting

#: constants and types that need no explanation
LOGIC = frozenset({"equals", "implies", "all", "exists", "exists1", "conj", "disj", "neg", "true",
                   "false", "IF", "collect", "cons", "nil"})
TYPES = frozenset({"nat", "int", "rat", "real", "bool", "set", "prod", "fun"})

DEFINED = "defined by"
RECURSIVE = "defined by recursion"
SMALLEST = "the smallest relation with these rules"
DATATYPE = "a datatype: each element is one of these, in one way"
SUBTYPE = "a type with one element for each value that satisfies this"
UNDEFINED = "not defined: only axioms and statements stored without a proof say what it is"
OVERLOADED = "each type gives this its own meaning"


@dataclass(frozen=True)
class Shown:
    """A statement to read.

    ``uses`` are the keys in the glossary of what it speaks of. ``source`` is where the theory says
    that it comes from. ``proof`` is False for a statement stored without a proof.
    """

    theory: str
    name: str
    statement: Statement
    hol: str
    uses: tuple[str, ...]
    source: str = ""
    proof: bool = True

    @property
    def key(self) -> str:
        return f"{self.theory}.{self.name}"


@dataclass(frozen=True)
class Meaning:
    """What a constant or a type means.

    ``symbol`` is how it is written, with the variables of its definition, ``says`` what it means
    in words that a person wrote, ``link`` a page on the same notion, ``kind`` one of the phrases
    above, and ``lines`` the definition: an equation, the rules of a recursion, or the constructors
    of a datatype.
    ``note`` says what a reader could get wrong, and ``by`` which theorems show that.
    """

    key: str
    name: str
    theory: str
    symbol: str
    kind: str
    lines: tuple[Statement, ...]
    uses: tuple[str, ...]
    note: str = ""
    by: tuple[str, ...] = ()
    says: str = ""
    link: Link | None = None


def _source(item: Any) -> str:
    """The reference that a theory stores with an item, such as ``Theorem 1.6.9 (But)``."""
    source = getattr(item, "source", None)
    if not isinstance(source, list):  # a dict says which Python function made the proof
        return ""
    return "; ".join(f"{s.get('kind', '')} {s.get('num', '')}".strip() + f" ({s.get('ref', '')})"
                     for s in source)


class Reader:
    """Reads statements of stored theories.

    Parameters
    ----------
    notation : Notation
        How constants and types are written.
    """

    def __init__(self, notation: Notation | None = None) -> None:
        self.notation = notation or Notation.load()
        self.glossary: dict[str, Meaning] = {}
        self._theory = ""
        #: for the constants and types of the current theory: where they come from
        self._constants: dict[str, tuple[str, Any]] = {}
        self._types: dict[str, tuple[str, Any]] = {}
        self._items: dict[str, Any] = {}

    def load(self, theory_name: str) -> None:
        """Make ``theory_name`` the theory whose statements are read."""
        if self._theory == theory_name:
            return
        basic.load_theory(theory_name)
        self._theory = theory_name
        self._constants, self._types = {}, {}
        for nm in basic.get_import_order([theory_name]):
            for item in basic.load_theory_cache(nm)["content"]:
                if item.error is not None or item.ty == "header":
                    continue
                for ext in item.get_extension():
                    if ext.is_constant():
                        self._constants[ext.ref_name] = nm, item
                    elif ext.is_tconst():
                        self._types[ext.name] = nm, item
        self._items = {item.name: item for item in basic.load_theory_cache(theory_name)["content"]
                       if item.ty in ("thm", "thm.ax")}

    def names(self, theory_name: str) -> list[str]:
        """The names of the theorems of a theory, in order, without those that did not load."""
        self.load(theory_name)
        return [name for name, item in self._items.items() if item.error is None]

    def theorem(self, theory_name: str, name: str) -> Shown:
        """One theorem.

        Raises
        ------
        KeyError
            If the theory has no such theorem.
        """
        self.load(theory_name)
        item = self._items[name]
        if item.error is not None:
            raise item.error
        st = statement(item.prop, self.notation)
        with global_setting(unicode=True):
            hol = printer.print_term(item.prop)
        return Shown(theory_name, name, st, hol, self._uses([st]), _source(item),
                     bool(getattr(item, "proof", None)))

    # meanings

    def _uses(self, statements: Iterable[Statement], but: str = "") -> tuple[str, ...]:
        """The keys of what ``statements`` speak of, with their meanings put in the glossary."""
        found: dict[str, None] = {}
        for st in statements:
            for name, resolved in st.constants:
                entry = self.notation.find(name, resolved)
                if name in LOGIC or (entry is not None and entry.standard):
                    continue
                found.setdefault(self._constant(name, resolved))
            for name in st.types:
                if name not in TYPES:
                    found.setdefault(self._type(name))
        return tuple(k for k in found if k != but)

    def _constant(self, name: str, resolved: str) -> str:
        where, item = self._constants.get(resolved) or self._constants.get(name) or ("", None)
        if item is not None and item.ty in ("type.ind", "type.def"):
            return self._type(item.name)  # a constructor, or a map of a subtype
        key = f"{where}.{resolved}"
        if key in self.glossary:
            return key
        entry = self.notation.find(name, resolved)
        symbol = self._symbol(item, name, entry)
        note, by, says = (entry.note, entry.by, entry.says) if entry is not None else \
            ("", (), self.notation.says.get(name, ""))
        link = self.notation.links.get(resolved) or self.notation.links.get(name)
        # in the glossary before its lines are read: a definition can come back to it
        self.glossary[key] = Meaning(key, resolved, where, symbol, "", (), (), note, by, says, link)
        kind, lines = self._definition(item, name)
        self.glossary[key] = Meaning(key, resolved, where, symbol, kind, tuple(lines),
                                     self._uses(lines, key), note, by, says, link)
        return key

    def _symbol(self, item: Any, name: str, entry: Entry | None) -> str:
        """How a constant is written, applied to the variables of its definition."""
        if entry is None:
            return self.notation.name(name)
        if item is not None and item.ty == "def" and not entry.binds and "#T" not in entry.tex:
            head, args = item.prop.strip_implies()[1].lhs.strip_comb()
            if len(args) >= entry.arity and all(a.is_var() for a in args):
                return term_latex(head(*args[:entry.arity]), self.notation)
        return re.sub(r"#[\dT]", r"{\\square}", entry.tex).replace("#x", "x")

    def _type(self, name: str) -> str:
        where, item = self._types[name]
        key = f"{where}.type {name}"
        if key in self.glossary:
            return key
        T = TConst(name, *(TVar(a) for a in getattr(item, "args", ())))
        symbol = type_latex(T, self.notation)
        self.glossary[key] = Meaning(key, "type " + name, where, symbol, "", (), ())
        kind, lines = self._definition(item, name)
        note = "" if item.ty != "type.def" else (
            "$%s$ gives the value of an element, and $%s$ the element of a value; that is "
            "unspecified for a value that does not satisfy this" % (
                self.notation.name(item.rep_name), self.notation.name(item.abs_name)))
        self.glossary[key] = Meaning(key, "type " + name, where, symbol, kind, tuple(lines),
                                     self._uses(lines, key), note,
                                     link=self.notation.links.get("type " + name))
        return key

    def _definition(self, item: Any, name: str) -> tuple[str, list[Statement]]:
        """The phrase for the kind of definition, and its lines."""
        if item is None:
            return UNDEFINED, []
        if item.ty == "def":
            return DEFINED, [statement(item.prop, self.notation)]
        if item.ty in ("def.ind", "def.pred"):
            return (RECURSIVE if item.ty == "def.ind" else SMALLEST,
                    [statement(rule["prop"], self.notation) for rule in item.rules])
        if item.ty == "type.ind":
            lines = []
            for constr in item.constrs:
                types, _ = constr["type"].strip_type()
                value = Const(constr["name"], constr["type"])(
                    *(Var(a, U) for a, U in zip(constr["args"], types)))
                st = statement(value, self.notation)
                tex = st.conclusion
                if self.notation.name(constr["name"]) not in tex:  # a notation hides the name
                    tex += r"\quad (%s)" % self.notation.name(constr["name"])
                # the constants of the line are the constructors that it shows
                lines.append(Statement(st.variables, (), tex, (), st.types))
            return DATATYPE, lines
        if item.ty == "type.def":
            r = Var("r", item.rep_type)
            return SUBTYPE, [statement(item.pred(r).beta_norm(), self.notation)]
        if getattr(item, "overloaded", False):
            return OVERLOADED, []
        return UNDEFINED, []


def read(reader: Reader, wanted: Sequence[str]) -> list[Shown]:
    """The theorems ``wanted``, each a theory for all of its theorems or ``theory.name``."""
    out = []
    for key in wanted:
        nm, _, name = key.partition(".")
        out += [reader.theorem(nm, n) for n in ([name] if name else reader.names(nm))]
    return out
