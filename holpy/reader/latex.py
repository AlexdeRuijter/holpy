"""LaTeX for the terms and types of the kernel.

:class:`Writer` turns a :class:`~holpy.kernel.term.Term` into LaTeX. It reads the term itself, not
the text or the description that a theory stores next to it. How a constant is written comes from
a :class:`Notation`; a constant without an entry is written by its name, as ``name(x, y)``.

Two different statements must not get the same LaTeX, or a reader could take one for the other.
So everything that a printed formula usually leaves out is written:

* the type of every variable, free or bound;
* the map from one kind of number to another: ``n`` in the reals is ``n`` with a small ``R``;
* the type of a constant that nothing else in the statement fixes, after a colon;
* subtraction of natural numbers, which stops at 0, as a minus with a dot.

Terms are written the same way only if they differ in the names of bound variables, in ``f`` for
``x ↦ f x``, in ``n + 1`` for the successor of ``n``, or in how ``A ∧ B ∧ C`` is bracketed.
``tests/latex_test.py`` changes statements in one place and looks for changes that do not show.

A notation can also be words, for a concept that no formula names: ``f is convex on K``. The words
stand for the definition and do not replace it: :mod:`holpy.reader.library` gives that with them.
"""

from __future__ import annotations

import json
import re
from copy import copy
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Iterable, Sequence

from holpy._paths import library_dir
from holpy.data import function as hol_function
from holpy.data import list as hol_list
from holpy.data import set as hol_set
from holpy.data import string as hol_string
from holpy.kernel import theory
from holpy.kernel.term import Abs, Bound, Comb, Term
from holpy.kernel.type import BoolType, NatType, Type
from holpy.logic import logic
from holpy.syntax import infertype

#: priorities: a part with a lower one than its place asks for gets parentheses
SLOT, BINDER, RELATION, ATOM = 0, 10, 50, 100
APPLICATION, SCRIPT_BASE = 97, 96

QUANTIFIERS = {"all": r"\forall", "exists": r"\exists", "exists1": r"\exists!",
               "The": r"\operatorname{the}", "Some": r"\operatorname{some}"}

GREEK = frozenset(
    "alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu nu xi pi rho sigma tau "
    "upsilon phi chi psi omega Gamma Delta Theta Lambda Xi Pi Sigma Upsilon Phi Psi Omega".split())
_SHORT_GREEK = {"lam": "lambda", "eps": "epsilon", "sig": "sigma", "al": "alpha"}
_UNICODE_GREEK = dict(zip("αβγδεζηθικλμνξπρστυφχψωΓΔΘΛΞΠΣΥΦΨΩ", (
    "alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu nu xi pi rho sigma tau "
    "upsilon phi chi psi omega Gamma Delta Theta Lambda Xi Pi Sigma Upsilon Phi Psi Omega").split()))


def escape(name: str) -> str:
    """A name as it is, for use in a LaTeX formula."""
    return re.sub(r"([_#$%&{}])", r"\\\1", name)


def constant_name(name: str) -> str:
    """How a constant without a notation is written: its own name, upright."""
    return r"\operatorname{%s}" % escape(name)


def variable_name(name: str) -> str:
    """How a variable is written: a letter, a Greek letter by its name, digits as an index."""
    match = re.fullmatch(r"([A-Za-z]+|[α-ωΑ-Ω])_?(\d*)", name)
    if match is None:
        return r"\mathit{%s}" % escape(name)
    letters, digits = match.groups()
    letters = _SHORT_GREEK.get(letters, _UNICODE_GREEK.get(letters, letters))
    base = ("\\" + letters if letters in GREEK else
            letters if len(letters) == 1 else r"\mathit{%s}" % letters)
    return base + ("_{%s}" % digits if digits else "")


@dataclass(frozen=True)
class Entry:
    """How one constant is written.

    Parameters
    ----------
    tex : str
        The LaTeX, with ``#1``, ``#2``, ... for the arguments and ``#T`` for the type of the
        elements when the constant is a set.
    prec : int
        The priority of the whole, from 0 to 100.
    args : tuple of int
        The least priority of each argument that needs no parentheses. An argument without a
        number here stands between delimiters.
    binds : int
        The argument that is a function and is written as its value at a variable ``#x``, as in a
        sum; 0 for none.
    standard : bool
        Whether the constant is common enough to leave out of the list of what a statement uses.
    note : str
        What a reader could get wrong, such as the value of a division by 0.
    by : tuple of str
        The theorems that show what the note says, as ``theory.name``.
    says : str
        What the constant means, in words, with the names of variables of its definition.
    partial : str
        The LaTeX for fewer arguments, such as ``\\langle\\cdot,\\cdot\\rangle_{#1}`` for an
        inner product of which only the dimension is given.
    """

    tex: str
    prec: int = ATOM
    args: tuple[int, ...] = ()
    binds: int = 0
    standard: bool = False
    note: str = ""
    by: tuple[str, ...] = ()
    says: str = ""
    partial: str = ""

    @property
    def arity(self) -> int:
        return max((int(n) for n in re.findall(r"#(\d)", self.tex)), default=0)


@dataclass(frozen=True)
class Link:
    """A page of an encyclopedia on the notion that a constant is meant to be.

    ``here`` says how the definition differs from the one on that page, and is empty when a person
    found them the same. Nothing checks this.
    """

    title: str
    url: str
    here: str = ""

    def __post_init__(self) -> None:
        if not re.fullmatch(r"https://[^\s\"<>\\{}]+", self.url):
            raise ValueError(f"not an https address: {self.url!r}")

    @property
    def words(self) -> str:
        """What follows the title."""
        return "here: " + self.here if self.here else "the same definition"


@dataclass
class Notation:
    """How constants and types are written.

    ``constants`` goes by the name that the theory gives a constant at its type, such as
    ``nat_minus``, or else by the plain name, such as ``minus`` for every type.
    """

    constants: dict[str, Entry] = field(default_factory=dict)
    types: dict[str, str] = field(default_factory=dict)
    #: what a library puts before the names of its constants, left out of the LaTeX
    prefixes: set[str] = field(default_factory=set)
    #: constants whose prefix stays, because another one has the same name after it
    whole: set[str] = field(default_factory=set)
    #: what a constant without an entry means, in words
    says: dict[str, str] = field(default_factory=dict)
    #: where a constant or, as ``type name``, a type is explained
    links: dict[str, Link] = field(default_factory=dict)

    @classmethod
    def load(cls, files: Iterable[Path] = ()) -> Notation:
        """The notation of the bundled library, then that of ``files``, a later entry winning."""
        out = cls()
        for file in (library_dir() / "meta" / "notation.json", *files):
            data = json.loads(Path(file).read_text(encoding="utf-8"))
            for name, raw in data.get("constants", {}).items():
                raw = {"tex": raw} if isinstance(raw, str) else raw
                out.constants[name] = Entry(**{k: tuple(v) if isinstance(v, list) else v
                                               for k, v in raw.items()})
            out.types.update(data.get("types", {}))
            out.prefixes.update(data.get("prefixes", ()))
            out.whole.update(data.get("whole", ()))
            out.says.update(data.get("says", {}))
            out.links.update({k: Link(**v) for k, v in data.get("links", {}).items()})
        return out

    def find(self, name: str, resolved: str) -> Entry | None:
        """The entry for a constant with its plain name and its name at its type."""
        return self.constants.get(resolved) or self.constants.get(name)

    def name(self, name: str) -> str:
        """A constant without an entry: its name, upright, without the prefix of its library and
        with hyphens, so ``lsc_metric_open`` is ``metric-open``."""
        prefix, _, rest = name.partition("_")
        if rest and prefix in self.prefixes and name not in self.whole:
            name = rest
        return constant_name(name.replace("_", "-"))


def conjuncts(t: Term) -> list[Term]:
    """The parts of ``A ∧ B ∧ C``, however it is bracketed."""
    return conjuncts(t.arg1) + conjuncts(t.arg) if t.is_conj() else [t]


def resolved_name(const: Term) -> str:
    """The name that the theory gives a constant at its type, such as ``nat_plus``."""
    return theory.thy.get_overload_const_name(const.name, const.T)


def type_latex(T: Type, notation: Notation, prec: int = SLOT,
               letters: frozenset[str] = frozenset()) -> str:
    """LaTeX for a type.

    A type variable ``'a`` is a Greek letter; ``'X`` is ``X`` when it is in ``letters``, and any
    other is a ``τ`` with the name of the variable.

    A function of several arguments, ``X ⇒ X ⇒ real``, is written ``X × X → ℝ``. A function of one
    pair has the pair in parentheses, ``(X × X) → ℝ``. A map from functions to functions stays
    one: ``(X → ℝ) → (X → ℝ)``.
    """
    def write(U: Type, prec: int = SLOT) -> str:
        return type_latex(U, notation, prec, letters)

    if T.is_tvar() or T.is_stvar():
        letter = {"a": r"\alpha", "b": r"\beta", "c": r"\gamma", "d": r"\delta"}.get(T.name)
        if T.name in letters:
            return T.name
        return letter or r"\tau_{\mathrm{%s}}" % escape(T.name)
    if T.is_fun():
        domain, rest = [T.args[0]], T.args[1]
        while rest.is_fun() and (rest.args[0].is_fun() or not domain[-1].is_fun()):
            domain.append(rest.args[0])
            rest = rest.args[1]
        out = r"%s \to %s" % (r" \times ".join(write(A, 21) for A in domain), write(rest, 21))
        return "(%s)" % out if prec > 20 else out
    args = [write(A) for A in T.args]
    template = notation.types.get(T.name)
    if template is None:
        name = r"\mathsf{%s}" % escape(T.name)
        return name + ("(%s)" % ", ".join(args) if args else "")
    out = template
    for i, arg in enumerate(args, 1):
        out = out.replace("#%d" % i, arg)
    return out


@dataclass(frozen=True)
class Statement:
    """A statement in LaTeX.

    ``variables`` are the free variables in order of appearance, grouped by type: the names and
    the type. ``constants`` are the constants written, by their name at their type, and ``types``
    the names of the types.
    """

    variables: tuple[tuple[tuple[str, ...], str], ...]
    assumptions: tuple[str, ...]
    conclusion: str
    constants: tuple[tuple[str, str], ...]
    types: tuple[str, ...]
    #: the parts of a conclusion ``A ∧ B ∧ C``, or the conclusion alone
    parts: tuple[str, ...] = ()


class Writer:
    """Writes the terms of one statement, with one name for each free variable throughout."""

    def __init__(self, notation: Notation) -> None:
        self.notation = notation
        #: (plain name, name at its type) of the constants written so far, in order
        self.constants: dict[tuple[str, str], None] = {}
        self.types: dict[str, None] = {}
        self._names: dict[tuple[str, Type], str] = {}
        self._used: list[str] = []
        #: the type variables that are written as they are, because nothing else has that letter
        self._letters: frozenset[str] = frozenset()

    # names

    def _start(self, terms: Sequence[Term]) -> None:
        """Choose the names of the free variables of ``terms``. A name that a constant or a type
        variable of the statement is written with is not given to a variable."""
        for t in terms:
            for c in t.get_consts():
                entry = self.notation.find(c.name, resolved_name(c))
                if entry is not None:
                    self._used.append(entry.tex)
                    self._see(c.T)
        self._letters = self._free_letters(terms)
        self._used += sorted(self._letters)
        for t in terms:
            for v in t.get_vars():
                self._see(v.T)
                for T in v.T.get_tvars():
                    self._used.append(type_latex(T, self.notation, letters=self._letters))
        for t in terms:
            for v in t.get_vars():
                if (v.name, v.T) not in self._names:
                    self._names[v.name, v.T] = self._fresh(v.name)

    def _free_letters(self, terms: Sequence[Term]) -> frozenset[str]:
        """The type variables with a capital as name that no variable and no notation has."""
        taken = " ".join(self._used)
        names = {v.name for t in terms for v in t.get_vars()}
        types: list[Type] = []
        stack = list(terms)
        while stack:
            t = stack.pop()
            if t.is_abs():
                names.add(t.var_name)
                types.append(t.var_T)
                stack.append(t.body)
            elif t.is_comb():
                stack += [t.fun, t.arg]
            elif t.is_const() or t.is_var():
                types.append(t.T)
        letters = {A.name for T in types for A in T.get_tvars()}
        return frozenset(a for a in letters if re.fullmatch("[A-Z]", a) and a not in names
                         and not re.search(r"(?<![A-Za-z\\])%s(?![A-Za-z])" % a, taken))

    def _fresh(self, name: str) -> str:
        """A LaTeX name for a variable that is not in use, and put it in use."""
        tex = variable_name(name)
        if tex in self._used and not tex.startswith("\\mathit"):
            # another reading of the same name, before primes: pi as a variable next to π
            spelled = r"\mathit{%s}" % escape(name)
            if len(name) > 1 and spelled not in self._used:
                tex = spelled
        base, primes = tex, 0
        while tex in self._used:
            primes += 1
            tex = base + "'" * primes
        self._used.append(tex)
        return tex

    def _see(self, T: Type) -> None:
        for sub in T.get_tsubs():
            if sub.is_tconst() and not sub.is_fun():
                self.types.setdefault(sub.name)

    def type(self, T: Type, prec: int = SLOT) -> str:
        self._see(T)
        return type_latex(T, self.notation, prec, self._letters)

    # terms

    def term(self, t: Term, prec: int = SLOT) -> str:
        """LaTeX for a closed term whose variables have names, as a part of priority ``prec``."""
        t = copy(t)
        infertype.infer_printed_type(t)  # marks what needs a type written; changes only the copy
        return self._write(t, [], prec)

    def _write(self, t: Term, bound: list[str], prec: int) -> str:
        tex, own = self._parts(t, bound)
        return "(%s)" % tex if own < prec else tex

    def _typed(self, t: Term, tex: str) -> str:
        """``tex`` with the type of ``t`` when nothing else in the statement says it."""
        if not hasattr(t, "print_type"):
            return tex
        return r"{%s}_{:\,%s}" % (tex, self.type(t.T))

    def _bind(self, abs_: Term) -> str:
        """A name for a bound variable. Its own name says nothing, so a long one such as ``jxe2``
        becomes one letter: its first if that is free, or else another."""
        name = abs_.var_name
        match = re.fullmatch(r"([A-Za-z]+)_?\d*", name)
        if match and match.group(1) not in GREEK and match.group(1) not in _SHORT_GREEK:
            for letter in name[0] + ("klrstuvwyz" if len(match.group(1)) > 1 else ""):
                if letter not in self._used:
                    self._used.append(letter)
                    return letter
        return self._fresh(name)

    def _free(self, name: str) -> None:
        self._used.remove(name)

    def _quantified(self, symbol: str, t: Term, bound: list[str]) -> str:
        """A quantifier; ``∀`` and ``∃`` with those of the same kind that follow directly."""
        quantifier = t.head.name
        groups: list[tuple[list[str], Type]] = []
        while t.is_comb(quantifier, 1) and not (groups and quantifier not in ("all", "exists")):
            body = _as_abs(t.arg, t.head.T.args[0].args[0])
            name = self._bind(body)
            bound = [name, *bound]
            if groups and groups[-1][1] == body.var_T:
                groups[-1][0].append(name)
            else:
                groups.append(([name], body.var_T))
            t = body.body
        out = r"%s " % symbol + r",\ ".join(
            "%s : %s" % (", ".join(names), self.type(T, 21)) for names, T in groups)
        out += r".\; " + self._write(t, bound, SLOT)
        for names, _ in groups:
            for name in names:
                self._free(name)
        return out

    def _parts(self, t: Term, bound: list[str]) -> tuple[str, int]:
        """LaTeX for ``t`` without outer parentheses, and its priority."""
        if t.is_bound():
            return bound[t.n], ATOM
        if t.is_var():
            return self._names[t.name, t.T], ATOM
        if t.is_svar():
            return "{?}" + variable_name(t.name), ATOM
        if t.is_abs():
            name = self._bind(t)
            body = self._write(t.body, [name] + bound, BINDER)
            self._free(name)
            return r"%s : %s \mapsto %s" % (name, self.type(t.var_T, 21), body), BINDER

        head, args = t.strip_comb()
        special = self._special(t, head, args, bound)
        if special is not None:
            return special
        if head.is_const():
            name = resolved_name(head)
            entry = None if head.name in QUANTIFIERS else self.notation.find(head.name, name)
            self.constants.setdefault((head.name, name))
            if entry is not None and len(args) < entry.arity and entry.partial:
                entry = replace(entry, tex=entry.partial, prec=ATOM, args=(), binds=0)
            if entry is not None and len(args) >= entry.arity:
                return self._with_entry(head, entry, args, bound)
            tex, prec = self._typed(head, self.notation.name(head.name)), ATOM
        else:
            tex, prec = self._parts(head, bound)
            if prec < ATOM:
                tex, prec = "(%s)" % tex, ATOM
        return self._apply(tex, prec, args, bound)

    def _apply(self, tex: str, prec: int, args: Sequence[Term], bound: list[str]
               ) -> tuple[str, int]:
        if not args:
            return tex, prec
        least = BINDER + 1 if len(args) > 1 else SLOT  # where does a function end: (x ↦ t), y
        return "%s(%s)" % (tex, ", ".join(self._write(a, bound, least) for a in args)), APPLICATION

    def _with_entry(self, head: Term, entry: Entry, args: Sequence[Term], bound: list[str]
                    ) -> tuple[str, int]:
        n = entry.arity
        tex, values, name = entry.tex, {}, None
        for i in range(1, n + 1):
            least = entry.args[i - 1] if i <= len(entry.args) else SLOT
            arg = args[i - 1]
            if i == entry.binds:
                body = _as_abs(arg, head.T.strip_type()[0][i - 1].args[0])
                name = self._bind(body)
                values["x"] = name if not hasattr(body, "print_type") else \
                    "%s : %s" % (name, self.type(body.var_T))
                values[str(i)] = self._write(body.body, [name] + bound, least)
                self._free(name)
            elif least == SCRIPT_BASE:
                if _is_numeral(arg) and "#1_" in tex:  # which kind of number goes into the map
                    arg = copy(arg)
                    (arg if arg.is_const() else arg.fun).print_type = True
                values[str(i)] = "{%s}" % self._write(arg, bound, least)
            else:
                values[str(i)] = self._write(self._plain_exponent(head, i, arg), bound, least)
        if "#T" in tex:
            values["T"] = self.type(head.T.args[0])
        tex = re.sub(r"#(\d|x|T)", lambda m: values[m.group(1)], tex)
        prec = entry.prec
        if hasattr(head, "print_type") and "#T" not in entry.tex:
            tex, prec = self._typed(head, tex if prec == ATOM else "(%s)" % tex), ATOM
        if len(args) == n:
            return tex, prec
        # an index or an exponent comes before an argument: A^*(x, y)
        return self._apply(tex if prec >= 81 else "(%s)" % tex, ATOM, args[n:], bound)

    @staticmethod
    def _plain_exponent(head: Term, i: int, arg: Term) -> Term:
        """A numeral in an exponent is a natural number unless a type says otherwise, since
        ``x^2`` with a real exponent is another function."""
        if head.name == "power" and i == 2 and arg.is_number() and str(arg.get_type()) == "nat":
            arg = copy(arg)
            for part in (arg, getattr(arg, "fun", None)):
                if part is not None and hasattr(part, "print_type"):
                    del part.print_type
        return arg

    def _special(self, t: Term, head: Term, args: Sequence[Term], bound: list[str]
                 ) -> tuple[str, int] | None:
        """The forms that no template can give, or None."""
        if head.is_const() and resolved_name(head) in self.notation.constants and \
                head.name in ("zero", "one", "of_nat") and not _is_literal(t):
            return None
        if _is_numeral(t) and not (t.is_const() and
                                   resolved_name(t) in self.notation.constants):
            mark = t if t.is_const() else t.fun
            tex = str(t.dest_number())
            if hasattr(mark, "print_type"):
                return r"{%s}_{:\,%s}" % (tex, self.type(t.get_type())), ATOM
            return tex, ATOM
        if not head.is_const():
            return None
        if hol_set.is_literal_set(t) and not hol_set.is_empty_set(t):
            items = [self._write(a, bound, SLOT) for a in hol_set.dest_literal_set(t)]
            return r"\{%s\}" % ", ".join(items), ATOM
        if hol_string.is_char(t):
            return r"\text{`%s'}" % escape(hol_string.dest_char(t)), ATOM
        if hol_string.is_string(t):
            return r"\text{``%s''}" % escape(hol_string.dest_string(t)), ATOM
        if hol_list.is_literal_list(t) and args:
            self.constants.setdefault(("cons", "cons"))
            items = [self._write(a, bound, SLOT) for a in hol_list.dest_literal_list(t)]
            return r"\operatorname{list}[%s]" % ", ".join(items), ATOM
        if hol_set.is_set_of(t):
            value, cond = t.arg1, t.arg.arg
            name = self._bind(cond)
            out = r"\{%s \mid %s : %s,\ %s\}" % (
                self._write(value.body, [name] + bound, SLOT), name, self.type(cond.var_T, 21),
                self._write(cond.body, [name] + bound, SLOT))
            self._free(name)
            return out, ATOM
        if head.name == "collect" and len(args) == 1:
            body = _as_abs(args[0], head.T.args[0].args[0])
            name = self._bind(body)
            out = r"\{%s : %s \mid %s\}" % (name, self.type(body.var_T, 21),
                                           self._write(body.body, [name] + bound, SLOT))
            self._free(name)
            return out, ATOM
        if head.name == "IF" and len(args) >= 3:
            tex = self._cases(head(*args[:3]), bound)
            return self._apply("(%s)" % tex, ATOM, args[3:], bound) if args[3:] else \
                (tex, RELATION + 1)
        if hol_function.is_fun_upd(t):
            f, updates = hol_function.strip_fun_upd(t)
            return "%s[%s]" % (self._write(f, bound, APPLICATION), ",\\ ".join(
                r"%s \mapsto %s" % (self._write(a, bound, BINDER + 1),
                                    self._write(b, bound, BINDER + 1))
                for a, b in updates)), APPLICATION
        if args and head.name in QUANTIFIERS:
            self.constants.setdefault((head.name, head.name))
            tex = self._quantified(QUANTIFIERS[head.name], head(args[0]), bound)
            return self._apply("(%s)" % tex, ATOM, args[1:], bound) if args[1:] else (tex, BINDER)
        if head.name == "equals" and len(args) == 2:
            symbol, own = (r"\iff", 25) if head.T.args[0] == BoolType else ("=", RELATION)
            return "%s %s %s" % (self._write(args[0], bound, own + 1), symbol,
                                 self._write(args[1], bound, own + 1)), own
        if head.name == "conj" and len(args) == 2:
            self.constants.setdefault(("conj", "conj"))
            return r" \land ".join(self._write(p, bound, 36) for p in conjuncts(t)), 35
        if head.name == "neg" and len(args) == 1:
            inner, inner_args = args[0].strip_comb()
            symbol = {"equals": r"\ne", "member": r"\notin"}.get(
                inner.name if inner.is_const() else "")
            if symbol and len(inner_args) == 2 and inner.T.args[0] != BoolType:
                return "%s %s %s" % (self._write(inner_args[0], bound, RELATION + 1), symbol,
                                     self._write(inner_args[1], bound, RELATION + 1)), RELATION
        return None

    def _cases(self, t: Term, bound: list[str]) -> str:
        """``if P then a else if Q then b else c`` as one brace."""
        rows = []
        while logic.is_if(t):
            P, a, t = t.args
            rows.append(r"%s & \text{if } %s" % (self._write(a, bound, SLOT),
                                                 self._write(P, bound, SLOT)))
        rows.append(r"%s & \text{otherwise}" % self._write(t, bound, SLOT))
        return r"\begin{cases}%s\end{cases}" % r" \\ ".join(rows)


def _as_abs(f: Term, T: Type) -> Term:
    """``f`` as a function of a bound variable of type ``T``: itself, or ``x ↦ f x``."""
    if f.is_abs():
        return f
    return Abs("n" if T == NatType else "x", T, Comb(f.incr_boundvars(1), Bound(0)))


def _is_literal(t: Term) -> bool:
    return t.is_comb("of_nat", 1) and t.arg.is_binary() and t.arg.dest_binary() >= 2


def _is_numeral(t: Term) -> bool:
    return t.is_zero() or t.is_one() or _is_literal(t)


def statement(prop: Term, notation: Notation) -> Statement:
    """A proposition in LaTeX, with its assumptions apart."""
    writer = Writer(notation)
    writer._start([prop])
    assumptions, conclusion = prop.strip_implies()
    # types are inferred over the whole statement, so that its parts are marked as in one piece
    whole = copy(prop)
    infertype.infer_printed_type(whole)
    parts, end = whole.strip_implies()
    texts = [writer._write(p, [], SLOT) for p in parts]
    final = writer._write(end, [], SLOT)
    shown = [writer._write(p, [], SLOT) for p in conjuncts(end)]
    groups: dict[Type, list[str]] = {}
    order: dict[tuple[str, Type], None] = {}
    for t in (*assumptions, conclusion):
        for v in t.get_vars():
            order.setdefault((v.name, v.T))
    for key in order:
        groups.setdefault(key[1], []).append(writer._names[key])
    return Statement(tuple((tuple(ns), writer.type(T)) for T, ns in groups.items()),
                     tuple(texts), final, tuple(writer.constants), tuple(writer.types),
                     tuple(shown))


def term_latex(t: Term, notation: Notation | None = None) -> str:
    """LaTeX for one term, for example for use in a notebook."""
    writer = Writer(notation or Notation.load())
    writer._start([t])
    return writer.term(t)
