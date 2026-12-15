"""Python shadow of HOL terms for the ``mp_arith`` search, and the rewrite table.

The search never builds proof terms. It works on immutable tuples that mirror
the HOL terms of the scalar fragment:

* ``('v', name, ty)``: a variable, or an opaque subterm kept as an atom
  (its name is then the printed HOL term);
* ``('c', name, ty)``: a nullary constant (``ereal_bot``, ``true``, ...);
* ``('n', value, ty)``: a numeral of type ``nat``, ``int`` or ``real``
  (``value`` is a :class:`fractions.Fraction`);
* ``('a', name, fty, args, rty)``: a constant ``name`` of type ``fty``
  applied to the tuple ``args``, with result type ``rty``;
* ``('p', name, ty)``: a pattern variable, only inside table rows.

Types are their printed strings (``'ereal'``, ``'real'``, ``'bool'``).

The table is derived from the theory, not written by hand: the constructors
of each datatype come from its stored induction theorem ``<T>_induct``, and
the rows are the stored equations ``<c>_def`` and ``<c>_def_<k>`` of every
constant whose type mentions one of the datatypes (``def`` and ``def.ind``
items). Rows are first-order rewrite rules whose patterns are constructor
applications and variables; a ``Suc k`` pattern also matches a ``nat``
numeral greater than zero.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Dict, Iterable, List, Optional, Set, Tuple

from holpy.syntax.settings import global_setting

BOOL = "bool"
REAL = "real"
NAT = "nat"
INT = "int"
NUM_TYPES = (NAT, INT, REAL)

TRUE = ("c", "true", BOOL)
FALSE = ("c", "false", BOOL)

LOGICAL = {"conj", "disj", "neg", "implies"}
ARITH = {"plus", "minus", "uminus", "times", "real_divide", "max", "min", "of_nat", "of_int", "Suc"}
COMPARE = {"less_eq", "less", "greater_eq", "greater"}


class OutOfFragment(Exception):
    """The term uses a construct the procedure does not decide (∃, λ, nested ∀)."""


# ---------------------------------------------------------------------------
# Term helpers
# ---------------------------------------------------------------------------


def _tystr(T) -> str:
    """Type as an ASCII string (``real => ereal``), whatever the print settings are."""
    with global_setting(unicode=False):
        return str(T)


def ty_of(t) -> str:
    """Return the type string of a shadow term."""
    return t[4] if t[0] == "a" else t[2]


def app(name: str, fty: str, args, rty: str):
    """Build an application node."""
    return ("a", name, fty, tuple(args), rty)


def mk_not(x):
    return app("neg", "bool => bool", (x,), BOOL)


def mk_conj(x, y):
    return app("conj", "bool => bool => bool", (x, y), BOOL)


def mk_disj(x, y):
    return app("disj", "bool => bool => bool", (x, y), BOOL)


def mk_implies(x, y):
    return app("implies", "bool => bool => bool", (x, y), BOOL)


def mk_eq(x, y):
    T = ty_of(x)
    return app("equals", f"{T} => {T} => bool", (x, y), BOOL)


def mk_cmp(op: str, x, y):
    T = ty_of(x)
    return app(op, f"{T} => {T} => bool", (x, y), BOOL)


def num(v, ty: str = REAL):
    return ("n", Fraction(v), ty)


def show(t) -> str:
    """Print a shadow term in a compact HOL-like syntax."""
    k = t[0]
    if k in ("v", "p"):
        return t[1] if " " not in t[1] else f"({t[1]})"
    if k == "c":
        return {"ereal_bot": "ε"}.get(t[1], t[1])
    if k == "n":
        v = t[1]
        return str(v.numerator) if v.denominator == 1 else f"{v.numerator}/{v.denominator}"
    name, args = t[1], t[3]
    infix = {"plus": "+", "minus": "-", "times": "*", "real_divide": "/", "conj": "∧", "disj": "∨",
             "implies": "⟶", "equals": "=", "less_eq": "≤", "less": "<"}
    if name in infix and len(args) == 2:
        return f"({show(args[0])} {infix[name]} {show(args[1])})"
    if name == "neg":
        return f"¬{show(args[0])}"
    if name == "uminus":
        return f"-{show(args[0])}"
    parts = [show(a) for a in args]
    return f"{name} " + " ".join(x if (" " not in x or x.startswith("(")) else f"({x})" for x in parts)


def subterms(t):
    """Yield every subterm (pre-order)."""
    yield t
    if t[0] == "a":
        for a in t[3]:
            yield from subterms(a)


def replace(t, old, new):
    """Replace every occurrence of subterm ``old`` by ``new``."""
    if t == old:
        return new
    if t[0] != "a":
        return t
    args = tuple(replace(a, old, new) for a in t[3])
    if args == t[3]:
        return t
    return ("a", t[1], t[2], args, t[4])


# ---------------------------------------------------------------------------
# The table
# ---------------------------------------------------------------------------


#: Theorem attribute that makes a proved equation a row of the table.
ROW_ATTRIBUTE = "mp_arith_row"


@dataclass
class Row:
    """One rewrite rule ``name args = rhs`` taken from a stored theorem."""

    thm: str
    name: str
    fty: str
    pats: tuple
    rhs: tuple


@dataclass
class Table:
    """Constructors of the datatypes and the definitional rewrite rows."""

    datatypes: Dict[str, List[Tuple[str, str, List[str]]]] = field(default_factory=dict)
    rows: Dict[Tuple[str, str], List[Row]] = field(default_factory=dict)
    skipped: List[Tuple[str, str]] = field(default_factory=list)

    # -- queries ------------------------------------------------------------
    def constructor(self, name: str, ty: str):
        for c in self.datatypes.get(ty, []):
            if c[0] == name:
                return c
        return None

    def is_constr_term(self, t) -> bool:
        if t[0] == "c":
            return self.constructor(t[1], t[2]) is not None
        if t[0] == "a":
            return self.constructor(t[1], t[4]) is not None
        return False

    def is_target(self, ty: str) -> bool:
        return ty in self.datatypes

    def known(self, name: str, fty: str) -> bool:
        if (name, fty) in self.rows:
            return True
        rty = fty.split(" => ")[-1]
        return self.constructor(name, rty) is not None

    def n_rows(self) -> int:
        return sum(len(v) for v in self.rows.values())

    # -- construction from a HolPy theory -------------------------------------
    @classmethod
    def from_theory(cls, thy, datatypes: Optional[Iterable[str]] = None) -> "Table":
        """Derive the table from the datatypes and definitions stored in ``thy``.

        Parameters
        ----------
        thy : holpy.kernel.theory.Theory
            The loaded theory.
        datatypes : iterable of str, optional
            Datatype names to treat as split targets. By default every
            datatype with a stored ``<T>_induct`` theorem that has a
            constructor with no recursive argument, other than the
            library's ``nat``, ``list`` and similar types.
        """
        tab = cls()
        theorems = thy.data["theorems"]
        wanted = set(datatypes) if datatypes is not None else None
        for nm, th in theorems.items():
            if not nm.endswith("_induct"):
                continue
            T = nm[: -len("_induct")]
            if wanted is not None and T not in wanted:
                continue
            constrs = _constructors_from_induct(th.prop, T)
            if constrs is None or any(T in argT for _, _, argTs in constrs for argT in argTs):
                continue  # recursive datatype (nat, list, ...): not a split target
            if wanted is None and T in ("bool", "prod", "option", "unit", "sum", "char", "string"):
                continue
            tab.datatypes[T] = constrs
        names = set(tab.datatypes)
        pat = re.compile(r".*_def(_\d+)?$")
        for nm, th in theorems.items():
            if not pat.match(nm) or th.hyps:
                continue
            prop = th.prop
            if not prop.is_equals():
                continue
            f, args = prop.lhs.strip_comb()
            if not f.is_const():
                continue
            fty = _tystr(f.T)
            if not any(re.search(rf"\b{re.escape(T)}\b", fty) for T in names):
                continue
            try:
                pats = tuple(from_hol(a, tab, pattern=True, opaque_ok=False) for a in args)
                rhs = from_hol(prop.rhs, tab, pattern=True, opaque_ok=False, extra_known={(f.name, fty)})
            except OutOfFragment as e:
                tab.skipped.append((nm, str(e)))
                continue
            tab.rows.setdefault((f.name, fty), []).append(Row(nm, f.name, fty, pats, rhs))
        for k in tab.rows:
            tab.rows[k].sort(key=lambda r: _thm_order(r.thm))
        # lemma rows: proved equations a theory marks with the attribute ``mp_arith_row``,
        # tried after the defining equations (a closed form of a recursive definition)
        for nm in sorted(n for n, attrs in thy.data["attributes"].items() if ROW_ATTRIBUTE in attrs):
            th = theorems.get(nm)
            if th is None or th.hyps or not th.prop.is_equals():
                tab.skipped.append((nm, "a lemma row must be an unconditional equation"))
                continue
            f, args = th.prop.lhs.strip_comb()
            if not f.is_const():
                tab.skipped.append((nm, "the left side is not a constant applied to arguments"))
                continue
            fty = _tystr(f.T)
            try:
                pats = tuple(from_hol(a, tab, pattern=True, opaque_ok=False) for a in args)
                rhs = from_hol(th.prop.rhs, tab, pattern=True, opaque_ok=False, extra_known={(f.name, fty)})
            except OutOfFragment as e:
                tab.skipped.append((nm, str(e)))
                continue
            tab.rows.setdefault((f.name, fty), []).append(Row(nm, f.name, fty, pats, rhs))
        return tab


def _thm_order(nm: str):
    m = re.search(r"_def_(\d+)$", nm)
    return int(m.group(1)) if m else 0


def _constructors_from_induct(prop, T: str):
    """Read ``[(name, fty, [argT...])]`` from ``?P (C1 ...) ⟶ ... ⟶ ?P ?x``."""
    while prop.is_forall():
        _, prop = prop.strip_forall(num=1)
    assums, concl = prop.strip_implies()
    if not concl.is_comb() or not (concl.fun.is_var() or concl.fun.is_svar()):
        return None
    if _tystr(concl.arg.get_type()) != T:
        return None
    res = []
    for a in assums:
        _, b = a.strip_forall()
        b = b.strip_implies()[1]
        if not b.is_comb() or not (b.fun.is_var() or b.fun.is_svar()):
            return None
        c, cargs = b.arg.strip_comb()
        if not c.is_const():
            return None
        res.append((c.name, _tystr(c.T), [_tystr(x.get_type()) for x in cargs]))
    return res


# ---------------------------------------------------------------------------
# HOL → shadow
# ---------------------------------------------------------------------------


def from_hol(t, table: Table, *, pattern: bool = False, opaque_ok: bool = True, extra_known=frozenset()):
    """Convert a HolPy term to a shadow term.

    Constants that are neither logical, arithmetic, constructors nor heads of
    table rows make the whole application an opaque atom (named by its
    printed form). ``∃``, ``λ`` and ``∀`` below the top level raise
    :class:`OutOfFragment`.
    """
    T = _tystr(t.get_type()) if not t.is_abs() else None
    if pattern and (t.is_svar() or t.is_var()):
        return ("p", t.name, T)
    if t.is_var() or t.is_svar():
        return ("v", t.name, T)
    if t.is_abs():
        raise OutOfFragment("λ-term")
    if T in NUM_TYPES and t.is_number():
        return ("n", Fraction(t.dest_number()), T)
    if t.is_const():
        return ("c", t.name, T)
    if t.is_forall():
        raise OutOfFragment("nested ∀")
    if t.is_exists():
        raise OutOfFragment("∃")
    f, args = t.strip_comb()
    if f.is_const():
        name, fty = f.name, _tystr(f.T)
        builtin = (name in LOGICAL or name in ARITH or name in COMPARE or name == "equals"
                   or name == "IF")
        if builtin or table.known(name, fty) or (name, fty) in extra_known:
            if name == "greater_eq":
                name, args = "less_eq", [args[1], args[0]]
                fty = fty
            elif name == "greater":
                name, args = "less", [args[1], args[0]]
            try:
                sargs = tuple(from_hol(a, table, pattern=pattern, opaque_ok=opaque_ok, extra_known=extra_known)
                              for a in args)
                return ("a", name, fty, sargs, T)
            except OutOfFragment:
                if builtin or not opaque_ok:
                    raise
                # a table function applied to a λ (bmax n (λj. ...)): keep it whole as an atom
    if not opaque_ok:
        raise OutOfFragment(f"opaque {t}")
    return ("v", str(t), T)


# ---------------------------------------------------------------------------
# Normalisation (rewriting with the table plus evaluation of numerals)
# ---------------------------------------------------------------------------


def _match(p, t, s) -> bool:
    k = p[0]
    if k == "p":
        if p[1] in s:
            return s[p[1]] == t
        s[p[1]] = t
        return True
    if k in ("c", "n"):
        return p == t
    if k == "a":
        if p[1] == "Suc" and t[0] == "n" and t[2] == NAT and t[1] >= 1:
            return _match(p[3][0], ("n", t[1] - 1, NAT), s)
        if t[0] != "a" or t[1] != p[1] or t[2] != p[2]:
            return False
        return all(_match(a, b, s) for a, b in zip(p[3], t[3]))
    return p == t


def _inst(t, s):
    k = t[0]
    if k == "p":
        return s[t[1]]
    if k == "a":
        return ("a", t[1], t[2], tuple(_inst(a, s) for a in t[3]), t[4])
    return t


class Normaliser:
    """Bottom-up rewriting with the table rows and evaluation of ground terms."""

    def __init__(self, table: Table):
        self.table = table
        self.memo: Dict[tuple, tuple] = {}
        self.rows_used: Set[str] = set()

    def __call__(self, t):
        r = self.memo.get(t)
        if r is None:
            r = self._norm(t)
            self.memo[t] = r
        return r

    def _norm(self, t):
        if t[0] == "c":
            for row in self.table.rows.get((t[1], t[2]), ()):
                if not row.pats:
                    self.rows_used.add(row.thm)
                    return self(row.rhs)
            return t
        if t[0] != "a":
            return t
        name, fty, rty = t[1], t[2], t[4]
        if name == "IF":
            c = self(t[3][0])
            if c == TRUE:
                return self(t[3][1])
            if c == FALSE:
                return self(t[3][2])
            return ("a", name, fty, (c, self(t[3][1]), self(t[3][2])), rty)
        args = tuple(self(a) for a in t[3])
        t = ("a", name, fty, args, rty)
        r = self._builtin(t)
        if r is not None:
            return r
        for row in self.table.rows.get((name, fty), ()):
            s: Dict[str, tuple] = {}
            if all(_match(p, a, s) for p, a in zip(row.pats, args)):
                self.rows_used.add(row.thm)
                return self(_inst(row.rhs, s))
        return t

    def _builtin(self, t):
        name, args = t[1], t[3]
        tab = self.table
        if name == "neg":
            (x,) = args
            if x == TRUE:
                return FALSE
            if x == FALSE:
                return TRUE
            if x[0] == "a" and x[1] == "neg":
                return x[3][0]
            return None
        if name in ("conj", "disj", "implies"):
            x, y = args
            if name == "conj":
                if FALSE in (x, y):
                    return FALSE
                if x == TRUE:
                    return y
                if y == TRUE:
                    return x
            elif name == "disj":
                if TRUE in (x, y):
                    return TRUE
                if x == FALSE:
                    return y
                if y == FALSE:
                    return x
            else:
                if x == FALSE or y == TRUE:
                    return TRUE
                if x == TRUE:
                    return y
                if y == FALSE:
                    return self(mk_not(x))
            return None
        if name == "equals":
            x, y = args
            if x == y:
                return TRUE
            T = ty_of(x)
            if T == BOOL:
                if x == TRUE:
                    return y
                if y == TRUE:
                    return x
                if x == FALSE:
                    return self(mk_not(y))
                if y == FALSE:
                    return self(mk_not(x))
                return None
            if x[0] == "n" and y[0] == "n":
                return TRUE if x[1] == y[1] else FALSE
            if tab.is_constr_term(x) and tab.is_constr_term(y):
                cx = x[1]
                cy = y[1]
                if cx != cy:
                    return FALSE
                if x[0] == "c":
                    return TRUE
                res = TRUE
                for a, b in zip(x[3], y[3]):
                    res = mk_conj(res, mk_eq(a, b)) if res != TRUE else mk_eq(a, b)
                return self(res)
            return None
        if name in ("less_eq", "less"):
            x, y = args
            if x[0] == "n" and y[0] == "n":
                ok = x[1] <= y[1] if name == "less_eq" else x[1] < y[1]
                return TRUE if ok else FALSE
            if x == y and ty_of(x) in NUM_TYPES:
                return TRUE if name == "less_eq" else FALSE
            return None
        if name in ("max", "min") and t[4] in NUM_TYPES and not all(a[0] == "n" for a in args):
            x, y = args
            if x == y:
                return x
            if show(y) < show(x):  # commutativity: a canonical argument order
                return ("a", name, t[2], (y, x), t[4])
            return None
        if all(a[0] == "n" for a in args) and name in ARITH:
            v = [a[1] for a in args]
            T = t[4]
            if name == "plus":
                return ("n", v[0] + v[1], T)
            if name == "minus":
                r = v[0] - v[1]
                return ("n", max(r, Fraction(0)) if T == NAT else r, T)
            if name == "times":
                return ("n", v[0] * v[1], T)
            if name == "real_divide":
                return ("n", v[0] / v[1] if v[1] != 0 else Fraction(0), T)
            if name == "uminus":
                return ("n", -v[0], T)
            if name == "max":
                return ("n", max(v), T)
            if name == "min":
                return ("n", min(v), T)
            if name in ("of_nat", "of_int"):
                return ("n", v[0], T)
            if name == "Suc":
                return ("n", v[0] + 1, T)
        return None
