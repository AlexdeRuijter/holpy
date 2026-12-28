"""Extension points: domains, resolvers and transitivity lemmas."""

from __future__ import annotations

import ast
from dataclasses import dataclass
from typing import Any, Callable

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import (Term, Var, less)
from holpy.kernel.type import BoolType, NatType, Type
from holpy.pyproof.errors import PyProofError


# --- scoping -----------------------------------------------------------------------------
# A registration belongs to the module that made it (the first caller outside this package);
# registrations made by the library itself are always active. Compiling a module activates
# the registrations of that module and of the modules it imports (transitively) only, so two
# modules can name different units, domains or simplifications for the same type in one
# process, in either order.

_LIBRARY = "holpy.pyproof"


def _is_library(name: str) -> bool:
    """The package's own modules, whose registrations are always on; its tests (fixture
    modules that register things) are ordinary user modules."""
    return (name == _LIBRARY or name.startswith(_LIBRARY + ".")) and not (
        name == _LIBRARY + ".tests" or name.startswith(_LIBRARY + ".tests."))


_LOG: list[tuple[str, Callable[[], None]]] = []


def _owner() -> str:
    """The module that made the registration: the first caller outside the ``register_*``
    functions (and the decorators they return). A library module registering at import time
    is the library, whoever imported it."""
    import sys
    f = sys._getframe(1)
    while f is not None and ((f.f_code.co_filename == __file__ and f.f_code.co_name != "<module>")
                             or f.f_code.co_name.startswith("register_")
                             or f.f_code.co_name == "deco"):
        f = f.f_back
    return (f.f_globals.get("__name__") if f is not None else None) or _LIBRARY


def _record(apply: Callable[[], None]) -> None:
    """Apply a registration now and remember it under its owner."""
    _LOG.append((_owner(), apply))
    apply()


def _tables() -> list[Any]:
    from holpy.pyproof import discharge
    return [RESOLVERS, AUTO_SOLVERS, DOMAINS, TRANS, UNARY, AGGREGATES, UNITS, INTROS, SIMPS,
            EVENTUALLY, RELATIONS, discharge.SIDE_LEMMAS]


_IMPORTS: dict[tuple[str, float], list[str]] = {}  # (file, mtime) -> imported module names


def _followable(name: str) -> bool:
    """Whether registrations can come from module ``name``: not the standard library, not
    holpy's own code (the library's registrations are always on), not the test runner."""
    import sys
    top = name.split(".", 1)[0]
    if top in sys.stdlib_module_names or top in ("pytest", "_pytest", "pluggy", "ruff"):
        return False
    return not (name.startswith("holpy.") and not name.startswith("holpy.pyproof.tests"))


def _imported_names(d: dict[str, Any]) -> list[str]:
    """Modules named by the import statements of the module whose namespace is ``d``
    (``import a.b.c`` names ``a.b.c``, which binds only ``a``; ``from a import b`` names
    ``a`` and ``a.b``)."""
    import ast
    import sys
    mod = sys.modules.get(d.get("__name__") or "")
    path = getattr(mod, "__file__", None) or d.get("__file__")
    if not path or not str(path).endswith(".py"):
        return []
    import os
    try:
        key = (str(path), os.path.getmtime(path))
    except OSError:
        return []
    if key in _IMPORTS:
        return _IMPORTS[key]
    try:
        with open(path, encoding="utf-8") as fh:
            tree = ast.parse(fh.read())
    except (OSError, SyntaxError, ValueError):
        return []
    out: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            out += [a.name for a in node.names]
        elif isinstance(node, ast.ImportFrom) and node.module and not node.level:
            out.append(node.module)
            out += [f"{node.module}.{a.name}" for a in node.names]
    _IMPORTS[key] = out
    return out


def reachable(ns: Any) -> set[str]:
    """Names of the modules whose registrations apply when compiling in the namespace
    ``ns`` (a module or dict): the module itself and everything it imports, transitively:
    through its import statements (so ``import a.b.c`` counts ``a.b.c``), the modules bound
    in its namespace, and the modules that objects it holds were defined in."""
    import sys
    import types
    todo = [vars(ns) if isinstance(ns, types.ModuleType) else ns]
    seen: set[str] = set()

    def visit(mod: Any) -> None:
        if mod is None or mod.__name__ in seen or not _followable(mod.__name__):
            return
        seen.add(mod.__name__)
        # not into the library, nor into a package (its attributes include every
        # submodule imported anywhere, which would defeat the scoping)
        if not (_is_library(mod.__name__) or hasattr(mod, "__path__")):
            todo.append(vars(mod))

    while todo:
        d = todo.pop()
        me = d.get("__name__")
        if me:
            seen.add(me)
        for name in _imported_names(d):
            visit(sys.modules.get(name))
        for v in list(d.values()):
            if isinstance(v, types.ModuleType):
                visit(v)
            else:
                fn = getattr(v, "__dict__", {}).get("fn", v)
                visit(sys.modules.get(getattr(fn, "__module__", None) or ""))
    return seen


class scoped:
    """Context manager: only the library's registrations and those of ``modules`` are active
    (re-entrant and exception-safe; the previous state is restored on exit)."""

    def __init__(self, modules: set[str]):
        self.modules = modules

    def __enter__(self) -> "scoped":
        tables = _tables()
        self.saved = [(t.copy() if isinstance(t, dict) else list(t)) for t in tables]
        for t in tables:
            t.clear()
        for owner, apply in list(_LOG):
            if _is_library(owner) or owner in self.modules:
                apply()
        return self

    def __exit__(self, *exc: Any) -> None:
        for t, old in zip(_tables(), self.saved):
            if isinstance(t, dict):
                t.clear()
                t.update(old)
            else:
                t[:] = old


@dataclass
class Resolver:
    """A way to justify a step: ``by(name, facts...)``.

    ``fn(compiler, st, claim, cited, facts)`` returns a proof term whose proposition is
    ``claim`` or raises :class:`PyProofError`. ``cited`` are the facts named in ``by(...)``
    (empty if none), ``facts`` everything in scope. An ``oracle`` resolver is trusted
    beyond the kernel: its name is recorded in ``CompiledTheorem.oracles`` and it must be
    named in the source, never chosen silently.
    """
    fn: Callable[..., ProofTerm]
    oracle: bool = False


#: Resolvers by the name written in ``by(...)``. Anything else is a library lemma.
RESOLVERS: dict[str, Resolver] = {}


def register_resolver(name: str, *, oracle: bool = False) -> Callable[[Callable[..., ProofTerm]],
                                                                       Callable[..., ProofTerm]]:
    """Register ``by(name)`` as a justification (plugin point; see :class:`Resolver`)."""
    def deco(fn: Callable[..., ProofTerm]) -> Callable[..., ProofTerm]:
        _record(lambda: RESOLVERS.__setitem__(name, Resolver(fn, oracle)))
        return fn
    return deco


@dataclass
class AutoSolver:
    """A solver ``by(auto)`` may try: ``applies(compiler, claim, facts)`` says whether the
    claim has the shape and type it handles; ``run(compiler, st, claim, cited, facts)`` has
    the signature of a resolver. Besides the fact pool it is given, a solver may read the
    facts in scope (sort invariants among them) from ``compiler.scope_facts``: this attribute
    is supported API."""
    name: str
    applies: Callable[..., bool]
    run: Callable[..., ProofTerm]


#: Solvers ``by(auto)`` dispatches to, in order. Each is also callable by name, ``by(name)``.
AUTO_SOLVERS: list[AutoSolver] = []


def register_auto_solver(name: str, applies: Callable[..., bool], run: Callable[..., ProofTerm],
                         *, oracle: bool = False) -> None:
    """Make ``by(auto)`` try ``run`` on the claims ``applies`` accepts, and make it callable
    as ``by(name)``. ``by(auto)`` never uses an oracle: registering a solver as an oracle,
    or under the name of a registered oracle, is an error (an oracle must be named in the
    source with ``by(name)``; register it with :func:`register_resolver` instead)."""
    if oracle or (name in RESOLVERS and RESOLVERS[name].oracle):
        raise PyProofError(f"register_auto_solver({name!r}): by(auto) never calls an oracle; "
                           "register an oracle with register_resolver(..., oracle=True) so "
                           "that the source must name it")
    def apply() -> None:
        AUTO_SOLVERS[:] = [a for a in AUTO_SOLVERS if a.name != name]
        AUTO_SOLVERS.append(AutoSolver(name, applies, run))
        RESOLVERS[name] = Resolver(run, False)
    _record(apply)


@dataclass
class Domain:
    """What ``for x in D`` needs to know about ``D``.

    Attributes
    ----------
    var_type : Type
        Type of the fixed variable ``x``.
    bound : callable or None
        Maps ``x`` to a hypothesis assumed inside the block (``i < n`` for ``range(n)``),
        or ``None`` when the domain imposes no condition. A block over a domain with a
        bound proves ``∀x. bound(x) ⟶ P``; otherwise ``∀x. P``.
    """
    var_type: Type
    bound: Callable[[Var], Term] | None = None
    set: Term | None = None  # for a set domain, the set itself (``for x in S``)


#: Domain constructors by head name: ``fn(compiler, call_node) -> Domain``. New iterable
#: classes register here, like a Python class defining ``__iter__``.
DOMAINS: dict[str, Callable[[Any, ast.expr], Domain]] = {}


def register_domain(name: str) -> Callable[[Callable[[Any, ast.expr], Domain]],
                                            Callable[[Any, ast.expr], Domain]]:
    """Register ``name`` (``nat``, ``range(n)``, ``Fin(n)`` ...) as an iteration domain."""
    def deco(fn: Callable[[Any, ast.expr], Domain]) -> Callable[[Any, ast.expr], Domain]:
        _record(lambda: DOMAINS.__setitem__(name, fn))
        return fn
    return deco


@register_domain("nat")
def _dom_nat(c: Any, e: ast.expr) -> Domain:
    return Domain(NatType)


@register_domain("bool")
def _dom_bool(c: Any, e: ast.expr) -> Domain:
    return Domain(BoolType)


@register_domain("type")
def _dom_type(c: Any, e: ast.expr) -> Domain:
    """``type(v)``: the variable ranges over the type of the declared variable ``v``."""
    if (isinstance(e, ast.Call) and len(e.args) == 1 and isinstance(e.args[0], ast.Name)
            and e.args[0].id in c.vars):
        return Domain(c.vars[e.args[0].id].T)
    raise PyProofError(f"{c.loc(e)}: type(v) needs a declared variable v")


@register_domain("range")
def _dom_range(c: Any, e: ast.expr) -> Domain:
    """``range(n)``: natural numbers ``i`` with the hypothesis ``i < n``."""
    if not (isinstance(e, ast.Call) and len(e.args) == 1):
        raise PyProofError(f"{c.loc(e)}: only range(n) is supported")
    n = c.term(e.args[0])
    return Domain(NatType, lambda i: less(NatType)(i, n))

_REL: dict[type, str] = {ast.Eq: "==", ast.Lt: "<", ast.LtE: "<="}
#: Transitivity lemmas for chains: ``(type, rel1, rel2) -> lemma`` proving
#: ``a rel1 b ⟶ b rel2 c ⟶ a rel c``. Equality links need no lemma.
TRANS: dict[tuple[str, str, str], str] = {}


def register_transitivity(typ: str, rel1: str, rel2: str, lemma: str) -> None:
    """Teach chains how to combine ``rel1`` then ``rel2`` on type ``typ`` (plugin point)."""
    _record(lambda: TRANS.__setitem__((typ, rel1, rel2), lemma))


for _a, _b, _lem in (("<=", "<=", "less_eq_trans"), ("<", "<", "lt_trans"),
                     ("<=", "<", "let_trans"), ("<", "<=", "lte_trans")):
    register_transitivity("nat", _a, _b, _lem)
for _a, _b, _lem in (("<=", "<=", "real_le_trans"), ("<", "<", "real_lt_trans"),
                     ("<=", "<", "real_let_trans"), ("<", "<=", "real_lte_trans")):
    register_transitivity("real", _a, _b, _lem)
for _typ in ("int", "rat"):
    for _a, _b, _lem in (("<=", "<=", "le_trans"), ("<", "<", "lt_trans"),
                         ("<=", "<", "let_trans"), ("<", "<=", "lte_trans")):
        register_transitivity(_typ, _a, _b, f"{_typ}_{_lem}")


#: Notation for a type: ``(symbol, type) -> constant``, e.g. ``("-", "ereal") -> "ereal_neg"``
#: makes ``-x`` on an ``ereal`` the constant applied (unary minus otherwise needs ``uminus``).
UNARY: dict[tuple[str, str], str] = {}

#: Big operators: ``(name, domain head, type or None) -> constant`` taking the size and a
#: lambda, e.g. ``("max", "range", "ereal") -> "bmax"`` reads ``max(f(k) for k in range(n))``
#: as ``bmax n (λk. f k)``.
AGGREGATES: dict[tuple[str, str, str | None], str] = {}

#: Named constants of a type: ``type -> (name, HolPy term)``; a bare integer literal next to
#: a value of such a type is an error telling the reader the name (``e``, not ``1``).
UNITS: dict[str, tuple[str, str]] = {}


def register_unary(symbol: str, typ: str, const: str) -> None:
    """``-x`` (symbol ``"-"``) on type ``typ`` is ``const x``."""
    _record(lambda: UNARY.__setitem__((symbol, typ), const))


#: Introduction lemmas, tried in order when what a block proved is not literally the claim.
INTROS: list[str] = []


def register_intro(lemma: str) -> None:
    """Register ``lemma`` as an introduction form. A claim that is not itself a fact is
    tried against each registered lemma whose conclusion matches it: the lemma's premises
    must be facts in scope (``A ⊆ B`` from ``∀x. x ∈ A ⟶ x ∈ B``; ``A = B`` from two
    inclusions); an equivalence lemma ``P ⟷ Q`` serves in either direction. The author
    names no lemma; the result is kernel-checked like any step."""
    _record(lambda: INTROS.append(lemma) if lemma not in INTROS else None)


#: Unfolding equivalences ``P ⟷ Q`` that ``by(auto)`` may use on facts and claims.
SIMPS: list[str] = []


def register_simp(lemma: str) -> None:
    """Register an equivalence lemma (no premises) that ``by(auto)`` unfolds: facts matching
    one side also give the other side, and a claim matching one side is proved through the
    other (``x ∈ A ∩ B ⟷ x ∈ A ∧ x ∈ B``). Conjunctive facts are split."""
    _record(lambda: SIMPS.append(lemma) if lemma not in SIMPS else None)


def register_aggregate(name: str, domain: str, const: str, typ: str | None = None) -> None:
    """``name(f for k in domain(n))`` is ``const n (λk. f)`` (for ``typ``, if given)."""
    _record(lambda: AGGREGATES.__setitem__((name, domain, typ), const))


def register_unit(typ: str, name: str, term: str) -> None:
    """Name ``name`` for the HolPy term ``term`` of type ``typ``; integer literals on
    ``typ`` become errors that say so."""
    _record(lambda: UNITS.__setitem__(typ, (name, term)))


#: The constant a theory uses for "from some N on": ``(constant, definition lemma)``. The
#: constant takes a predicate on nat, the lemma is ``const P ⟷ ∃N. ∀n. N ≤ n ⟶ P n``.
EVENTUALLY: list[tuple[str, str]] = []


def register_eventually(const: str, definition: str) -> None:
    """``eventually(P(n) for n in nat)`` is ``const (λn. P n)`` in this theory (max-plus:
    ``eseq_ev`` with ``eseq_ev_def``), so library theorems with that premise match. Without
    a registration it is written out, ``∃N. ∀n. N ≤ n ⟶ P n``."""
    _record(lambda: EVENTUALLY.append((const, definition)) if (const, definition)
            not in EVENTUALLY else None)


#: ``(kind, element type) -> (relation, uniqueness theorem)`` for ``limit``, ``sup``, ``inf``.
RELATIONS: dict[tuple[str, str], tuple[str, str]] = {}


def _register_relation(kind: str, typ: str, relation: str, unique: str) -> None:
    if not unique:
        raise ValueError(f"register_{kind}({typ!r}, {relation!r}): name the relation's "
                         "uniqueness theorem; `== l` presumes there is one limit, so a "
                         "relation without one is reachable only as a predicate call")
    have = RELATIONS.get((kind, typ))
    if have is not None and have != (relation, unique):
        raise ValueError(f"{kind} for {typ} is already registered as {have[0]} "
                         f"(unique: {have[1]}); one type has one relation, add a bridge "
                         "lemma instead of a second registration")
    _record(lambda: RELATIONS.__setitem__((kind, typ), (relation, unique)))


def register_limit(typ: str, relation: str, unique: str) -> None:
    """``limit(E for n in nat) == l`` with ``E`` of type ``typ`` is ``relation (λn. E) l``;
    ``unique`` names ``relation f a ⟶ relation f b ⟶ a = b``."""
    _register_relation("limit", typ, relation, unique)


def register_sup(typ: str, relation: str, unique: str) -> None:
    """``sup(E for x in A) == s`` with ``E`` of type ``typ`` is ``relation {E | x ∈ A} s``
    (``s`` is the least upper bound); ``unique`` names ``relation S a ⟶ relation S b ⟶ a = b``."""
    _register_relation("sup", typ, relation, unique)


def register_inf(typ: str, relation: str, unique: str) -> None:
    """The greatest lower bound, as :func:`register_sup`."""
    _register_relation("inf", typ, relation, unique)


# The real sequences' limit is the library's `has_limit` (theory `limits`)
register_limit("real", "has_limit", "has_limit_unique")
