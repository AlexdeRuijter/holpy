"""Extension points: domains, resolvers and transitivity lemmas."""

from __future__ import annotations

import ast
from dataclasses import dataclass
from typing import Any, Callable

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import (Term, Var, less)
from holpy.kernel.type import BoolType, NatType, Type
from holpy.logic.pyproof.errors import PyProofError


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
        RESOLVERS[name] = Resolver(fn, oracle)
        return fn
    return deco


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
        DOMAINS[name] = fn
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
    TRANS[(typ, rel1, rel2)] = lemma


for _a, _b, _lem in (("<=", "<=", "less_eq_trans"), ("<", "<", "lt_trans"),
                     ("<=", "<", "let_trans"), ("<", "<=", "lte_trans")):
    register_transitivity("nat", _a, _b, _lem)
for _a, _b, _lem in (("<=", "<=", "real_le_trans"), ("<", "<", "real_lt_trans"),
                     ("<=", "<", "real_let_trans"), ("<", "<=", "real_lte_trans")):
    register_transitivity("real", _a, _b, _lem)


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
    UNARY[(symbol, typ)] = const


#: Introduction lemmas, tried in order when what a block proved is not literally the claim.
INTROS: list[str] = []


def register_intro(lemma: str) -> None:
    """Register ``lemma`` as an introduction form. A claim that is not itself a fact is
    tried against each registered lemma whose conclusion matches it: the lemma's premises
    must be facts in scope (``A ⊆ B`` from ``∀x. x ∈ A ⟶ x ∈ B``; ``A = B`` from two
    inclusions); an equivalence lemma ``P ⟷ Q`` serves in either direction. The author
    names no lemma; the result is kernel-checked like any step."""
    if lemma not in INTROS:
        INTROS.append(lemma)


#: Unfolding equivalences ``P ⟷ Q`` that ``by(auto)`` may use on facts and claims.
SIMPS: list[str] = []


def register_simp(lemma: str) -> None:
    """Register an equivalence lemma (no premises) that ``by(auto)`` unfolds: facts matching
    one side also give the other side, and a claim matching one side is proved through the
    other (``x ∈ A ∩ B ⟷ x ∈ A ∧ x ∈ B``). Conjunctive facts are split."""
    if lemma not in SIMPS:
        SIMPS.append(lemma)


def register_aggregate(name: str, domain: str, const: str, typ: str | None = None) -> None:
    """``name(f for k in domain(n))`` is ``const n (λk. f)`` (for ``typ``, if given)."""
    AGGREGATES[(name, domain, typ)] = const


def register_unit(typ: str, name: str, term: str) -> None:
    """Name ``name`` for the HolPy term ``term`` of type ``typ``; integer literals on
    ``typ`` become errors that say so."""
    UNITS[typ] = (name, term)
