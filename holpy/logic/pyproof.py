"""Plain-Python front end for HolPy proofs (prototype).

A proof is written as an ordinary Python function whose source is read with
:mod:`inspect` and parsed with :mod:`ast`. The function is **never executed**:
the names ``given``, ``show``, ``by`` and ``implies`` below only exist so that
editors and linters accept the source. The source compiles to a
:class:`~holpy.kernel.proofterm.ProofTerm`, which the existing kernel checks
(``theory.check_proof``) after export to the normal linear proof format.

Supported subset::

    @theorem(theory="logic_base")
    def resolution_left(A: bool, B: bool):
        given(A | B, ~A)          # hypotheses: leading statements, then one show
        show(B)                   # the conclusion
        if A:                     # hypothetical block: yields  A ⟶ <last claim>
            assert B, by(L.negE_gen)
        if B:
            assert B              # no ``by``: the claim is a fact in scope
        assert B, by(L.disjE)     # a library lemma, premises found among the facts

    @theorem(theory="nat")
    def mult_2(n: nat):
        show(2 * n == n + n)
        # chain: one reason per link, a link may rewrite with several lemmas in turn
        assert 2 * n == (1 + 1) * n == n + n, by((L.bit0_def, L.nat_of_nat_def),
                                                  (L.distrib_r, L.mult_1_left))

Supported syntax
================

==============================  =====================================================
``def f(A: bool, n: nat)``      variables; type ``bool``, ``nat``, a type variable ``T``
                                (``T = TypeVar("T")``), ``Pred[T]`` (``T ⇒ bool``),
                                ``Fn[T, U]`` (``T ⇒ U``); ``for x in T`` ranges over it
``given(P, Q, h=R)``            hypotheses (leading statements); ``h=`` names one
``show(P)``                     the conclusion; exactly one, after the ``given`` calls
``assert P``                    ``P`` is a fact in scope
``assert P, by(L.lemma)``       apply a library lemma; its premises are matched against
                                the facts in scope (``L.`` is optional)
``assert P, by(h, L.lemma)``    same, trying the cited facts ``h`` first
``assert P, by(h)``             ``P`` is ``h`` or an instance of the ∀ fact ``h``
``assert P, by(..., name="k")`` name the new fact ``k`` for later ``by(k)``
``assert a == b <= c < d, by(r1, r2, r3)``  mixed chain, one reason per link. ``==``
                                link: lemmas/equation facts rewriting in turn, ``(L.x, L.y)``;
                                order link: ``by``-style arguments (lemma, cited facts,
                                ``auto``). Joined by ``register_transitivity`` lemmas
``if P:`` block                 hypothetical: adds the fact ``P ⟶ (last claim)``
``if A: .. else: ..``         excluded middle on ``A``; both branches end with the same
                                claim, which becomes a fact
``if A: .. elif B: ..``         needs the fact ``A | B`` in scope (``disjE``); same rule
``assert Ex, by(witness=t)``    ``Ex`` is ``any(P(x) for x in D)`` and ``P(t)`` is a fact
``k = choose(h)``               ``h: any(P(x) ..)`` is a named fact: the rest of the block is
                                proved for a fresh ``k`` with ``P(k)`` as a fact; its final
                                claim may not mention ``k``
``for x in nat:`` block         fresh ``x`` (also ``bool``, ``type(v)``, ``range(n)``):
                                adds ``∀x. (last claim)``; ``range(n)`` assumes ``x < n``
                                inside and gives ``∀x. x < n ⟶ (last claim)``
``assert P, by(auto)``          HolPy's elementary solvers: propositional ``auto.solve`` with
                                the facts in scope, then ``nat_norm`` for nat equalities;
                                macros are expanded to kernel steps, not trusted
``a < b``, ``a <= b``           order on any ordered type (``>``, ``>=`` too)
``A | B``, ``A & B``, ``~A``    ∨, ∧, ¬
``implies(A, B)``, ``a == b``   ⟶, =
``all(P(x) for x in nat)``      ∀x. P x (``f(x)`` is application); ``any(...)`` is ∃
``2 * n + 1`` (nat)             arithmetic, read by HolPy's term parser
==============================  =====================================================

New iteration domains register with :func:`register_domain` (see ``Domain``).
New justifications (``by(name)``) register with :func:`register_resolver`; an oracle
resolver is flagged and listed in ``CompiledTheorem.oracles``.

Not supported yet: three-way ``elif``, inequality solving in ``by(auto)``, classes,
rewriting with conditional lemmas, oracle steps. Errors are reported as ``file:line``.

Oracles are never used silently: ``by(z3)`` is reserved for a future named oracle
step and currently raises a :class:`PyProofError`.
"""

from __future__ import annotations

import ast
import difflib
import inspect
import textwrap
from dataclasses import dataclass, field
from typing import Any, Callable

from holpy.kernel import theory
from holpy.kernel.proof import ItemID, Proof
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.kernel.term import (And, Eq, Exists, Forall, Implies, Not, Or, Term, Var, false,
                               less, less_eq, true)
from holpy.kernel.thm import Thm
from holpy.kernel.type import BoolType, NatType, TFun, TVar, Type
from holpy.logic import auto, context, conv, logic, matcher
from holpy.syntax import parser

ORACLES = {"z3"}


class _Lemmas:
    """Lazy namespace: ``L.disjE`` is just the lemma name (the source is never run)."""

    def __getattr__(self, name: str) -> str:
        return name


L = _Lemmas()
lemmas = L


def _stub(name: str) -> Callable[..., Any]:
    def f(*args: Any, **kwargs: Any) -> Any:
        raise RuntimeError(f"{name}(...) is proof syntax, not executable Python")
    f.__name__ = name
    return f


given = _stub("given")
show = _stub("show")
by = _stub("by")
implies = _stub("implies")


class _TypeForm:
    """``Pred[T]`` and ``Fn[T, U]`` in annotations; never evaluated by the compiler."""

    def __init__(self, name: str):
        self.name = name

    def __getitem__(self, item: Any) -> Any:
        return self


#: ``Pred[T]`` is ``T ⇒ bool``; ``Fn[T, U, V]`` is ``T ⇒ U ⇒ V``.
Pred = _TypeForm("Pred")
Fn = _TypeForm("Fn")
choose = _stub("choose")


class PyProofError(Exception):
    """A step of a plain-Python proof failed; the message explains how."""


@dataclass
class Gap:
    """A failed step that was kept as a gap in keep-going mode."""
    lineno: int
    claim: Term
    message: str


@dataclass
class CompiledTheorem:
    """Result of compiling a plain-Python proof.

    Attributes
    ----------
    name : str
        Function name.
    prop : Term
        The statement, built from ``given`` and ``show``.
    pt : ProofTerm
        Proof term of ``prop`` (contains ``sorry`` nodes iff there are gaps).
    steps : int
        Number of source-level steps (``assert`` statements).
    gaps : list of Gap
        Failed steps (keep-going mode only).
    oracles : set of str
        Names of oracle resolvers used; empty when the kernel checks everything.
    """
    name: str
    prop: Term
    pt: ProofTerm
    steps: int
    gaps: list[Gap] = field(default_factory=list)
    oracles: set[str] = field(default_factory=set)

    @property
    def conditional(self) -> bool:
        """True when the result depends on unproven gaps."""
        return bool(self.gaps)

    def export(self) -> Proof:
        """Export the proof term to HolPy's linear proof format."""
        return self.pt.export(prefix=ItemID(0), subproof=False)

    def check(self, rpt: ProofReport | None = None) -> Thm:
        """Check with the kernel; gaps are allowed only in conditional results.

        ``rpt`` (a :class:`ProofReport`) records which macros were *evaluated* (trusted
        at level 1) rather than expanded to primitive steps; for proofs from this front
        end ``rpt.macros_eval`` should be empty.
        """
        return theory.check_proof(self.export(), rpt, no_gaps=not self.conditional)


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


class _Compiler:
    def __init__(self, tree: ast.FunctionDef, filename: str, keep_going: bool):
        self.name = tree.name
        self.tree = tree
        self.filename = filename
        self.keep_going = keep_going
        self.vars: dict[str, Var] = {}
        self.tyvars: set[str] = set()  # names used as type variables in annotations
        self.names: dict[str, ProofTerm] = {}  # named facts in scope
        self.given_names: dict[str, int] = {}  # given(h=...) name -> index in givens
        self.steps = 0
        self.gaps: list[Gap] = []
        self.oracles: set[str] = set()
        self.scope_facts: list[ProofTerm] = []  # facts visible to the current step

    def loc(self, node: ast.AST | None) -> str:
        return f"{self.filename}:{getattr(node, 'lineno', '?')}"

    # -- terms ---------------------------------------------------------------
    def ann_type(self, ann: ast.expr | None, arg: str) -> Type:
        """Read a parameter annotation: ``bool``, ``nat``, a type variable name such as
        ``T``, ``Pred[T]`` (``T ⇒ bool``), ``Fn[T, U, ...]`` (``T ⇒ U ⇒ ...``), or a HolPy
        type string."""
        if isinstance(ann, ast.Name):
            if ann.id == "bool":
                return BoolType
            if ann.id == "nat":
                return NatType
            self.tyvars.add(ann.id)
            return TVar(ann.id)
        if (isinstance(ann, ast.Subscript) and isinstance(ann.value, ast.Name)
                and ann.value.id in ("Pred", "Fn")):
            sl = ann.slice
            args = list(sl.elts) if isinstance(sl, ast.Tuple) else [sl]
            ts = [self.ann_type(a, arg) for a in args]
            if ann.value.id == "Pred":
                if len(ts) != 1:
                    raise PyProofError(f"{self.loc(ann)}: Pred takes one type, Pred[T]")
                return TFun(ts[0], BoolType)
            if len(ts) < 2:
                raise PyProofError(f"{self.loc(ann)}: Fn takes at least two types")
            return TFun(*ts)
        if isinstance(ann, ast.Constant) and isinstance(ann.value, str):
            try:
                return parser.parse_type(ann.value)
            except Exception as err:
                raise PyProofError(f"{self.loc(ann)}: bad type {ann.value!r}: {err}") from None
        raise PyProofError(f"{self.loc(ann or self.tree)}: parameter {arg!r} needs an "
                           "annotation: bool, nat, a type variable, Pred[T] or Fn[T, U]")

    def type_of(self, ann: ast.expr | None, arg: str) -> tuple[Type, Type]:
        """Type of a parameter (twice: the second is what the parser's context wants)."""
        T = self.ann_type(ann, arg)
        return T, T

    def domain(self, e: ast.expr) -> Domain:
        """Resolve ``D`` in ``for x in D`` through the :data:`DOMAINS` registry."""
        head = e.id if isinstance(e, ast.Name) else (
            e.func.id if isinstance(e, ast.Call) and isinstance(e.func, ast.Name) else None)
        if head in DOMAINS:
            return DOMAINS[head](self, e)
        if isinstance(e, ast.Name) and e.id in self.tyvars:  # `for x in T`, T a type variable
            return Domain(TVar(e.id))
        raise PyProofError(f"{self.loc(e)}: unknown iteration domain `{ast.unparse(e)}`; "
                           f"known: {', '.join(sorted(DOMAINS))}")

    def fix(self, target: ast.expr, dom: ast.expr) -> tuple[Var, Term | None]:
        """Fresh variable for ``for target in dom`` and the hypothesis its domain imposes."""
        if not isinstance(target, ast.Name):
            raise PyProofError(f"{self.loc(target)}: `for` needs a single variable name")
        d = self.domain(dom)
        x = Var(target.id, d.var_type)
        return x, (d.bound(x) if d.bound else None)

    def term(self, e: ast.expr) -> Term:
        if isinstance(e, ast.Name):
            if e.id not in self.vars:
                raise PyProofError(
                    f"{self.loc(e)}: unknown variable {e.id!r}; "
                    f"declared: {', '.join(self.vars) or '(none)'}")
            return self.vars[e.id]
        if isinstance(e, ast.Constant) and isinstance(e.value, bool):
            return true if e.value else false
        if isinstance(e, ast.BinOp) and isinstance(e.op, ast.BitOr):
            return Or(self.term(e.left), self.term(e.right))
        if isinstance(e, ast.BinOp) and isinstance(e.op, ast.BitAnd):
            return And(self.term(e.left), self.term(e.right))
        if isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.Invert):
            return Not(self.term(e.operand))
        if isinstance(e, ast.Compare) and len(e.ops) == 1:
            l, r = self.term(e.left), self.term(e.comparators[0])
            op = e.ops[0]
            if isinstance(op, ast.Eq):
                return Eq(l, r)
            if isinstance(op, ast.Lt):
                return less(l.get_type())(l, r)
            if isinstance(op, ast.LtE):
                return less_eq(l.get_type())(l, r)
            if isinstance(op, ast.Gt):
                return less(l.get_type())(r, l)
            if isinstance(op, ast.GtE):
                return less_eq(l.get_type())(r, l)
        if (isinstance(e, ast.Call) and isinstance(e.func, ast.Name) and e.func.id == "implies"
                and len(e.args) == 2):
            return Implies(self.term(e.args[0]), self.term(e.args[1]))
        if (isinstance(e, ast.Call) and isinstance(e.func, ast.Name) and e.func.id == "all"
                and len(e.args) == 1 and isinstance(e.args[0], ast.GeneratorExp)
                and len(e.args[0].generators) == 1):
            gen = e.args[0]
            x, bound = self.fix(gen.generators[0].target, gen.generators[0].iter)
            saved = self.vars.get(x.name)
            self.vars[x.name] = x
            try:
                body = self.term(gen.elt)
                return Forall(x, body if bound is None else Implies(bound, body))
            finally:
                if saved is None:
                    del self.vars[x.name]
                else:
                    self.vars[x.name] = saved
        if (isinstance(e, ast.Call) and isinstance(e.func, ast.Name) and e.func.id == "any"
                and len(e.args) == 1 and isinstance(e.args[0], ast.GeneratorExp)
                and len(e.args[0].generators) == 1):
            gen = e.args[0]
            x, bound = self.fix(gen.generators[0].target, gen.generators[0].iter)
            saved = self.vars.get(x.name)
            self.vars[x.name] = x
            try:
                body = self.term(gen.elt)
                return Exists(x, body if bound is None else And(bound, body))
            finally:
                if saved is None:
                    del self.vars[x.name]
                else:
                    self.vars[x.name] = saved
        if (isinstance(e, ast.Call) and isinstance(e.func, ast.Name) and e.func.id in self.vars
                and self.vars[e.func.id].T.is_fun()):
            return self.vars[e.func.id](*[self.term(a) for a in e.args])
        if isinstance(e, ast.BinOp) or (isinstance(e, ast.Constant) and isinstance(e.value, int)):
            # Arithmetic: delegate to HolPy's parser, with the declared variables in scope.
            try:
                return parser.parse_term(ast.unparse(e))
            except Exception as err:
                raise PyProofError(f"{self.loc(e)}: cannot parse arithmetic "
                                   f"`{ast.unparse(e)}`: {err}") from None
        raise PyProofError(f"{self.loc(e)}: cannot read `{ast.unparse(e)}` as a term "
                           "(supported: | & ~ == implies(a, b) True False, nat arithmetic, "
                           "variables)")

    # -- statement of the theorem --------------------------------------------
    def statement(self) -> tuple[list[Term], Term, list[ast.stmt]]:
        """Leading ``given(...)``* then exactly one ``show(...)``; return the rest."""
        body = list(self.tree.body)
        if body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant):
            body = body[1:]  # docstring
        givens: list[Term] = []
        i = 0
        while i < len(body) and self._is(body[i], "given"):
            call = self._call(body[i])
            assert call is not None
            givens.extend(self.term(a) for a in call.args)
            for kw in call.keywords:
                if kw.arg is None:
                    raise PyProofError(f"{self.loc(call)}: given(**...) is not supported")
                self.given_names[kw.arg] = len(givens)
                givens.append(self.term(kw.value))
            i += 1
        if i >= len(body) or not self._is(body[i], "show"):
            raise PyProofError(f"{self.loc(body[i] if i < len(body) else self.tree)}: "
                               "expected `given(...)` statements followed by one `show(...)` "
                               "at the start of the theorem")
        call = self._call(body[i])
        assert call is not None
        if len(call.args) != 1:
            raise PyProofError(f"{self.loc(call)}: show(...) takes one claim")
        goal = self.term(call.args[0])
        rest = body[i + 1:]
        for st in rest:
            if self._is(st, "given") or self._is(st, "show"):
                raise PyProofError(f"{self.loc(st)}: given/show are only allowed at the start "
                                   "of the theorem")
        return givens, goal, rest

    @staticmethod
    def _call(st: ast.stmt) -> ast.Call | None:
        if (isinstance(st, ast.Expr) and isinstance(st.value, ast.Call)
                and isinstance(st.value.func, ast.Name)):
            return st.value
        return None

    def _is(self, st: ast.stmt, fname: str) -> bool:
        call = self._call(st)
        return call is not None and call.func.id == fname  # type: ignore[union-attr]

    # -- proof ----------------------------------------------------------------
    def run(self, givens: list[Term], goal: Term, rest: list[ast.stmt]) -> ProofTerm:
        facts = [ProofTerm.assume(g) for g in givens]
        self.names = {n: facts[k] for n, k in self.given_names.items()}
        concl, _ = self.block(rest, facts, assumed=list(givens))
        if concl is None or concl.prop != goal:
            got = "nothing" if concl is None else str(concl.prop)
            raise PyProofError(f"{self.loc(self.tree)}: theorem {self.name!r}: the proof ends "
                               f"with {got}, but show(...) claims {goal}")
        pt = concl
        for g in reversed(givens):
            pt = pt.implies_intr(g)
        if pt.hyps:
            raise PyProofError(
                f"{self.loc(self.tree)}: theorem {self.name!r} depends on hypotheses that "
                f"are not given(...): {', '.join(map(str, pt.hyps))}")
        return pt

    def block(self, body: list[ast.stmt], facts: list[ProofTerm], assumed: list[Term]
              ) -> tuple[ProofTerm | None, list[ProofTerm]]:
        """Run statements; return the last established fact and the facts in scope."""
        facts = list(facts)
        last: ProofTerm | None = None
        outer_names = dict(self.names)  # names introduced in this block stay inside it
        for idx, st in enumerate(body):
            if isinstance(st, ast.For) and not st.orelse:
                x, bound = self.fix(st.target, st.iter)
                if any(h.occurs_var(x) for f in facts for h in f.hyps):
                    raise PyProofError(f"{self.loc(st)}: variable {x.name!r} is already free "
                                       "in a hypothesis in scope; pick a fresh name")
                saved = self.vars.get(x.name)
                self.vars[x.name] = x
                try:
                    if bound is None:
                        inner, _ = self.block(st.body, facts, assumed)
                    else:
                        inner, _ = self.block(st.body, facts + [ProofTerm.assume(bound)],
                                              assumed + [bound])
                finally:
                    if saved is None:
                        del self.vars[x.name]
                    else:
                        self.vars[x.name] = saved
                if inner is None:
                    raise PyProofError(f"{self.loc(st)}: `for` block establishes nothing; end "
                                       "it with an assert")
                if bound is not None:
                    inner = inner.implies_intr(bound)
                last = inner.forall_intr(x)
                facts.append(last)
            elif isinstance(st, ast.If) and st.orelse:
                last = self.cases(st, facts, assumed)
                facts.append(last)
            elif isinstance(st, ast.Assign):
                last = self.choose(st, body[idx + 1:], facts, assumed)
                facts.append(last)
                break  # the rest of the block was the proof under the chosen witness
            elif isinstance(st, ast.If) and not st.orelse:
                P = self.term(st.test)
                inner, _ = self.block(st.body, facts + [ProofTerm.assume(P)], assumed + [P])
                if inner is None:
                    raise PyProofError(f"{self.loc(st)}: `if {ast.unparse(st.test)}:` block "
                                       "establishes nothing; end it with an assert")
                last = inner.implies_intr(P)
                facts.append(last)
            elif isinstance(st, ast.Assert):
                self.scope_facts = facts
                last = self.step(st, facts, assumed)
                facts.append(last)
            else:
                raise PyProofError(f"{self.loc(st)}: unsupported statement "
                                   f"`{ast.unparse(st).splitlines()[0]}`")
        self.names = outer_names
        return last, facts

    def branch(self, st: ast.stmt, hyp: Term, body: list[ast.stmt], facts: list[ProofTerm],
               assumed: list[Term]) -> ProofTerm:
        inner, _ = self.block(body, facts + [ProofTerm.assume(hyp)], assumed + [hyp])
        if inner is None:
            raise PyProofError(f"{self.loc(st)}: the branch under {hyp} establishes nothing; "
                               "end it with an assert")
        return inner

    def cases(self, st: ast.If, facts: list[ProofTerm], assumed: list[Term]) -> ProofTerm:
        """``if A: .. else: ..`` (excluded middle on A) or ``if A: .. elif B: ..`` (needs
        the fact ``A | B``). Every branch must end with the same claim."""
        P = self.term(st.test)
        if len(st.orelse) == 1 and isinstance(st.orelse[0], ast.If):
            other = st.orelse[0]
            if other.orelse:
                raise PyProofError(f"{self.loc(other)}: only `if/elif` (two branches, from a "
                                   "fact `A | B`) or `if/else` are supported")
            Q = self.term(other.test)
            disj = Or(P, Q)
            fact = next((f for f in facts if f.prop == disj), None)
            if fact is None:
                scope = "\n".join(f"    - {f.prop}" for f in facts) or "    (none)"
                raise PyProofError(f"{self.loc(st)}: `if/elif` needs the fact {disj} in scope"
                                   f"\n  facts in scope:\n{scope}")
            b1 = self.branch(st, P, st.body, facts, assumed)
            b2 = self.branch(other, Q, other.body, facts, assumed)
            thm, hyps = "disjE", (fact, P, Q)
        else:
            Q = Not(P)
            b1 = self.branch(st, P, st.body, facts, assumed)
            b2 = self.branch(st.orelse[0], Q, st.orelse, facts, assumed)
            thm, hyps = "classical_cases", (None, P, Q)
        if b1.prop != b2.prop:
            raise PyProofError(f"{self.loc(st)}: the branches end with different claims: "
                               f"{b1.prop} and {b2.prop}")
        imps = (b1.implies_intr(hyps[1]), b2.implies_intr(hyps[2]))
        return logic.apply_theorem(thm, *(imps if hyps[0] is None else (hyps[0], *imps)))

    def choose(self, st: ast.Assign, rest: list[ast.stmt], facts: list[ProofTerm],
               assumed: list[Term]) -> ProofTerm:
        """``k = choose(h)`` for a fact ``h: ∃x. B x``: the rest of the block is proved
        for a fresh ``k`` with ``B k`` as a fact, and must not mention ``k`` in its claim."""
        v = st.value
        if not (len(st.targets) == 1 and isinstance(st.targets[0], ast.Name)
                and isinstance(v, ast.Call) and isinstance(v.func, ast.Name)
                and v.func.id == "choose" and len(v.args) == 1
                and isinstance(v.args[0], ast.Name) and v.args[0].id in self.names):
            raise PyProofError(f"{self.loc(st)}: the only assignment is `k = choose(h)` for a "
                               "named fact h")
        h = self.names[v.args[0].id]
        if not h.prop.is_exists():
            raise PyProofError(f"{self.loc(st)}: choose({v.args[0].id}): {h.prop} is not an "
                               "existential")
        k = Var(st.targets[0].id, h.prop.arg.var_T)
        if any(t.occurs_var(k) for f in facts for t in f.hyps):
            raise PyProofError(f"{self.loc(st)}: {k.name!r} is already free in a hypothesis "
                               "in scope; pick a fresh name")
        Bk = h.prop.arg.subst_bound(k)
        saved = self.vars.get(k.name)
        self.vars[k.name] = k
        try:
            inner, _ = self.block(rest, facts + [ProofTerm.assume(Bk)], assumed + [Bk])
        finally:
            if saved is None:
                del self.vars[k.name]
            else:
                self.vars[k.name] = saved
        if inner is None:
            raise PyProofError(f"{self.loc(st)}: nothing is established after choose(...)")
        if inner.prop.occurs_var(k):
            raise PyProofError(f"{self.loc(st)}: the claim {inner.prop} mentions the chosen "
                               f"{k.name!r}, which only exists inside the block")
        second = inner.implies_intr(Bk).forall_intr(k)
        return logic.apply_theorem("exE", h, second)

    def exists_intro(self, st: ast.Assert, claim: Term, facts: list[ProofTerm],
                     witness: ast.expr, where: str) -> ProofTerm:
        """``by(witness=t)``: from the fact ``B t`` in scope, ``∃x. B x``."""
        if not claim.is_exists():
            raise PyProofError(f"{where}\n  witness=... needs an existential claim")
        t = self.term(witness)
        body = claim.arg.subst_bound(t)
        for f in facts:
            if f.prop == body:
                return logic.apply_theorem("exI", f, concl=claim)
        scope = "\n".join(f"    - {f.prop}" for f in facts) or "    (none)"
        raise PyProofError(f"{where}\n  witness {t}: the fact {body} is not in scope\n"
                           f"  facts in scope:\n{scope}")

    def step(self, st: ast.Assert, facts: list[ProofTerm], assumed: list[Term]) -> ProofTerm:
        self.steps += 1
        t = st.test
        if isinstance(t, ast.Compare) and len(t.ops) > 1:  # a R1 b R2 c claims a R c
            claim = self.chain_claim(t)
        else:
            claim = self.term(t)
        try:
            if isinstance(t, ast.Compare) and len(t.ops) > 1:
                pt = self.chain(st, t)
            else:
                pt = self.justify(st, claim, facts)
            self.label(st, pt)
            return pt
        except PyProofError as err:
            if not self.keep_going:
                raise
            self.gaps.append(Gap(st.lineno, claim, str(err)))
            hyps = tuple(dict.fromkeys(assumed))
            return ProofTerm.sorry(Thm(claim, hyps))

    def label(self, st: ast.Assert, pt: ProofTerm) -> None:
        """Register ``by(..., name="h")`` so later steps can cite the fact as ``h``."""
        msg = st.msg
        if isinstance(msg, ast.Call):
            for kw in msg.keywords:
                if kw.arg == "name" and isinstance(kw.value, ast.Constant):
                    self.names[str(kw.value.value)] = pt

    def instantiate(self, f: ProofTerm, claim: Term, facts: list[ProofTerm]
                    ) -> ProofTerm | None:
        """Instantiate the ∀ fact ``f`` at some subterm of ``claim`` to get ``claim``.

        A condition ``B t ⟶ claim`` (as in ``∀i. i < n ⟶ P i``) is discharged by a fact.
        """
        if not f.prop.is_forall():
            return None
        T = f.prop.arg.var_T
        todo = [claim]
        while todo:
            t = todo.pop()
            if t.is_comb():
                todo += [t.fun, t.arg]
            elif t.is_abs():
                todo.append(t.body)
            try:
                ok = t.get_type() == T
            except Exception:
                ok = False
            if ok and not t.is_abs():
                cand = f.forall_elim(t)
                if cand.prop == claim:
                    return cand
                if cand.prop.is_implies() and cand.prop.arg == claim:
                    for g in facts:
                        if g.prop == cand.prop.arg1:
                            return cand.implies_elim(g)
        return None

    def lemma_name(self, e: ast.expr) -> str | None:
        """Lemma named by ``L.x``, ``lemmas.x`` or a bare name that is no variable."""
        if isinstance(e, ast.Attribute) and isinstance(e.value, ast.Name):
            return e.attr
        if isinstance(e, ast.Name) and e.id not in self.vars:
            return e.id
        return None

    def lemma(self, st: ast.stmt, e: ast.expr, where: str) -> str:
        name = self.lemma_name(e)
        if name is None:
            raise PyProofError(f"{self.loc(st)}: expected a lemma name in by(...), "
                               f"got `{ast.unparse(e)}`")
        if name in ORACLES and name not in RESOLVERS:
            raise PyProofError(f"{self.loc(st)}: oracle {name!r} is named explicitly but "
                               "oracle steps are not implemented in this prototype")
        try:
            theory.get_theorem(name)
        except Exception:
            names = list(theory.thy.get_data("theorems"))
            near = difflib.get_close_matches(name, names, n=3)
            raise PyProofError(f"{where}\n  unknown lemma {name!r}; nearest: "
                               f"{', '.join(near) or '(none)'}") from None
        return name

    def chain_claim(self, cmp: ast.Compare) -> Term:
        """The relation a chain establishes between its ends: ``<`` if any link is strict,
        else ``<=`` if any is, else ``==``."""
        ops = [_REL[type(o)] for o in cmp.ops if type(o) in _REL]
        if len(ops) != len(cmp.ops):
            raise PyProofError(f"{self.loc(cmp)}: chains may use only ==, <, <=")
        rel = "<" if "<" in ops else "<=" if "<=" in ops else "=="
        return self.relation(rel, self.term(cmp.left), self.term(cmp.comparators[-1]))

    @staticmethod
    def relation(rel: str, l: Term, r: Term) -> Term:
        if rel == "==":
            return Eq(l, r)
        return (less if rel == "<" else less_eq)(l.get_type())(l, r)

    def rewrite_link(self, st: ast.Assert, lhs: Term, rhs: Term, rs: list[ast.expr],
                     k: int, where: str) -> ProofTerm:
        """Prove ``lhs == rhs`` by rewriting ``lhs`` with each reason (lemma or equation
        fact) in turn."""
        link = ProofTerm.reflexive(lhs)
        for r in rs:
            if isinstance(r, ast.Name) and r.id in self.names:
                eq, name = self.names[r.id], r.id
            else:
                name = self.lemma(st, r, where)
                eq = ProofTerm.theorem(name)
            cv = conv.then_conv(conv.top_sweep_conv(conv.rewr_conv(eq)), conv.beta_norm_conv())
            try:
                link = link.transitive(cv.get_proof_term(link.rhs))
            except Exception:
                raise PyProofError(f"{where}\n  link {k}: {name} does not rewrite "
                                   f"{link.rhs}") from None
        if link.rhs != rhs:
            raise PyProofError(f"{where}\n  link {k}: rewriting {lhs} with "
                               f"{', '.join(ast.unparse(r) for r in rs)} gives {link.rhs}, "
                               f"not {rhs}")
        return link

    def combine(self, acc: ProofTerm, rel1: str, link: ProofTerm, rel2: str, k: int,
                where: str) -> tuple[ProofTerm, str]:
        """Chain ``a rel1 b`` with ``b rel2 c``: equalities substitute, orders use the
        transitivity lemma registered for the type in :data:`TRANS`."""
        if rel1 == "==" and rel2 == "==":
            return acc.transitive(link), "=="
        if rel1 == "==":  # a = b, b R c: rewrite a to b in `b R c`
            R = link.prop.fun.fun
            eq = ProofTerm.reflexive(R).combination(acc).combination(
                ProofTerm.reflexive(link.prop.arg))
            return eq.symmetric().equal_elim(link), rel2
        if rel2 == "==":  # a R b, b = c
            R = acc.prop.fun.fun
            eq = ProofTerm.reflexive(R(acc.prop.fun.arg)).combination(link)
            return eq.equal_elim(acc), rel1
        T = str(acc.prop.fun.arg.get_type())
        lemma = TRANS.get((T, rel1, rel2))
        if lemma is None:
            raise PyProofError(f"{where}\n  link {k}: no transitivity lemma registered for "
                               f"`{rel1}` then `{rel2}` on {T}; see register_transitivity")
        pt = logic.apply_theorem(lemma, acc, link)
        return pt, "<" if "<" in (rel1, rel2) else "<="

    def chain(self, st: ast.Assert, cmp: ast.Compare) -> ProofTerm:
        """``a == b <= c < d`` with one reason per link: ``by(r1, r2, r3)``.

        An ``==`` link rewrites with its reason(s): lemmas or equation facts, a tuple
        applies each in turn. An order link is a step in its own right: its reason is
        ``by``-style arguments (``L.lemma``, cited facts, ``auto``), with premises found
        among the facts in scope. Links are chained by equality substitution or the
        transitivity lemma registered for the pair of relations.
        """
        where = f"{self.loc(st)}: cannot show `{ast.unparse(st.test)}`"
        self.chain_claim(cmp)  # validates the operators
        terms = [self.term(x) for x in [cmp.left, *cmp.comparators]]
        reasons = self.reasons(st)
        if len(reasons) != len(terms) - 1:
            raise PyProofError(f"{where}\n  {len(terms) - 1} links but {len(reasons)} reasons "
                               "in by(...)")
        facts = list(self.scope_facts)
        pt: ProofTerm | None = None
        rel = "=="
        for k, (lhs, rhs, op, rs) in enumerate(zip(terms, terms[1:], cmp.ops, reasons),
                                               start=1):
            lrel = _REL[type(op)]
            if lrel == "==":
                link = self.rewrite_link(st, lhs, rhs, rs, k, where)
            else:
                link = self.justify(st, self.relation(lrel, lhs, rhs), facts, rs)
            pt, rel = (link, lrel) if pt is None else self.combine(pt, rel, link, lrel, k,
                                                                    where)
        assert pt is not None
        return pt

    def reasons(self, st: ast.Assert) -> list[list[ast.expr]]:
        msg = st.msg
        if not (isinstance(msg, ast.Call) and isinstance(msg.func, ast.Name)
                and msg.func.id == "by"):
            raise PyProofError(f"{self.loc(st)}: a chain needs by(reason, ...)")
        return [list(a.elts) if isinstance(a, ast.Tuple) else [a] for a in msg.args]

    def justify(self, st: ast.Assert, claim: Term, facts: list[ProofTerm],
                args: list[ast.expr] | None = None) -> ProofTerm:
        """Prove ``claim`` from ``by(...)`` of ``st``, or from ``args`` (one chain link)."""
        where = f"{self.loc(st)}: cannot show `{ast.unparse(st.test)}`"
        scope = "\n".join(f"    - {f.prop}" for f in facts) or "    (none)"
        msg = st.msg
        if args is None and isinstance(msg, ast.Call):
            for kw in msg.keywords:
                if kw.arg == "witness":
                    return self.exists_intro(st, claim, facts, kw.value, where)
        if args is not None:
            by_args = args
        elif msg is None:
            for f in facts:
                if f.prop == claim:
                    return f
            raise PyProofError(f"{where}\n  no `by(...)` given and the claim is not a fact in "
                               f"scope.\n  claim: {claim}\n  facts in scope:\n{scope}")
        else:
            if not (isinstance(msg, ast.Call) and isinstance(msg.func, ast.Name)
                    and msg.func.id == "by"):
                raise PyProofError(f"{self.loc(st)}: the justification must look like by(...)")
            by_args = list(msg.args)
        cited = [self.names[a.id] for a in by_args
                 if isinstance(a, ast.Name) and a.id in self.names]
        lemma_args = [a for a in by_args
                      if not (isinstance(a, ast.Name) and a.id in self.names)]
        if len(lemma_args) > 1:
            raise PyProofError(f"{self.loc(st)}: by(...) takes at most one lemma besides facts")
        if not lemma_args:  # only facts: the claim is one of them, or an instance of a ∀ fact
            for f in cited:
                got = f if f.prop == claim else self.instantiate(f, claim, facts)
                if got is not None:
                    return got
            raise PyProofError(f"{where}\n  none of the cited facts "
                               f"({', '.join(str(f.prop) for f in cited) or 'none'}) is the "
                               f"claim or a ∀ instance of it\n  facts in scope:\n{scope}")
        head = self.lemma_name(lemma_args[0])
        if head in RESOLVERS:
            res = RESOLVERS[head]
            pt = res.fn(self, st, claim, cited, facts)
            if pt.prop != claim:
                raise PyProofError(f"{where}\n  {head} proved {pt.prop} instead")
            if res.oracle:
                self.oracles.add(head)
            return pt
        lemma = self.lemma(st, lemma_args[0], where)
        facts = cited + [f for f in facts if all(f is not c for c in cited)]  # cited first
        th = theory.get_theorem(lemma)
        premises, concl = th.prop.strip_implies()
        try:
            inst = matcher.first_order_match(concl, claim)
        except matcher.MatchException:
            raise PyProofError(f"{where}\n  tried {lemma}: {th.prop}\n  its conclusion "
                               f"{concl} does not match the claim {claim}") from None
        fail: dict[str, Any] = {"depth": -1, "pat": None}
        chosen = self.find_premises(premises, facts, inst, 0, fail)
        if chosen is None:
            raise PyProofError(f"{where}\n  tried {lemma}: {th.prop}\n  no fact in scope "
                               f"matches premise {fail['depth'] + 1} of {len(premises)}: "
                               f"{fail['pat']}\n  facts in scope:\n{scope}")
        pt = logic.apply_theorem(lemma, *chosen, concl=claim)
        if pt.prop != claim:
            raise PyProofError(f"{where}\n  {lemma} gives {pt.prop} instead")
        return pt

    def find_premises(self, pats: list[Term], facts: list[ProofTerm], inst: Any,
                      depth: int, fail: dict[str, Any]) -> list[ProofTerm] | None:
        """Backtracking search: match each premise against some fact in scope.

        ``fail`` records the deepest premise that no fact matched, as instantiated so far.
        """
        if not pats:
            return []
        for f in facts:
            try:
                inst2 = matcher.first_order_match(pats[0], f.prop, inst)
            except matcher.MatchException:
                continue
            rest = self.find_premises(pats[1:], facts, inst2, depth + 1, fail)
            if rest is not None:
                return [f] + rest
        if depth > fail["depth"]:
            fail["depth"], fail["pat"] = depth, pats[0].subst(inst)
        return None


@register_resolver("auto")
def _resolve_auto(c: _Compiler, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                  facts: list[ProofTerm]) -> ProofTerm:
    """``by(auto)``: HolPy's elementary solvers. Everything is expanded to primitive
    kernel steps when checked, so none of this is an oracle.

    Tried in order: propositional/condition solver (``auto.solve``) with the facts (the
    cited ones if any, else all in scope); for a nat equality, the ring normaliser
    (``nat_norm``).
    """
    given = cited or facts
    errors = []
    for name, run in (("auto.solve", lambda: auto.solve(claim, list(given))),
                      ("nat_norm", lambda: ProofTerm("nat_norm", args=claim))):
        try:
            pt = run()
            # Macros evaluate trustingly when a proof term is built; expanding them to
            # primitive steps now is what makes a wrong claim fail here, with a message.
            pt.check(rpt=ProofReport())
        except Exception as err:  # solvers signal failure in several ways
            errors.append(f"{name}: {type(err).__name__} {err}".rstrip())
            continue
        if pt.prop == claim:
            return pt
    shown = [f"    - {f.prop}" for f in given[:10]]
    if len(given) > 10:
        shown.append(f"    (+{len(given) - 10} more)")
    tried = "\n".join(f"    {e}" for e in errors)
    raise PyProofError(f"{c.loc(st)}: cannot show `{ast.unparse(st.test)}`\n  by(auto) could "
                       f"not close the claim; solvers tried:\n{tried}\n  facts given to "
                       f"the solvers:\n{chr(10).join(shown) or '    (none)'}")


def compile_source(text: str, *, name: str | None = None, filename: str = "<proof>",
                   first_line: int = 1, keep_going: bool = False,
                   theory_name: str | None = None) -> CompiledTheorem:
    """Compile the source text of a proof function (never executing it).

    Parameters
    ----------
    text : str
        Source containing a ``def`` in the supported subset.
    name : str, optional
        Which function to compile; the first one by default.
    filename, first_line : str, int
        Used for ``file:line`` in error messages (``first_line`` is the line of the
        first source line in the file).
    keep_going : bool
        A failed step becomes a ``sorry`` gap, remaining steps are still checked, and the
        result is marked conditional.
    theory_name : str, optional
        Theory to load before compiling (needed for lemma lookup and term parsing).

    Raises
    ------
    PyProofError
        When a step fails and ``keep_going`` is false.
    """
    tree = ast.parse(textwrap.dedent(text))
    ast.increment_lineno(tree, first_line - 1)
    funcs = [n for n in tree.body if isinstance(n, ast.FunctionDef)
             and (name is None or n.name == name)]
    if not funcs:
        raise PyProofError(f"{filename}: no function definition"
                           + (f" named {name!r}" if name else ""))
    fn = funcs[0]
    c = _Compiler(fn, filename, keep_going)
    if theory_name is not None:
        context.set_context(theory_name)  # type annotations are parsed against it
    types: dict[str, Type] = {}
    for a in fn.args.args:
        T, spelled = c.type_of(a.annotation, a.arg)
        c.vars[a.arg] = Var(a.arg, T)
        types[a.arg] = spelled
    # set_context loads the theory; arithmetic terms are read by the HolPy parser, which
    # needs the declared variables in context.
    context.set_context(theory_name, vars=types)
    givens, goal, rest = c.statement()
    prop = Implies(*givens, goal)
    pt = c.run(givens, goal, rest)
    return CompiledTheorem(fn.name, prop, pt, c.steps, c.gaps, c.oracles)


def compile_function(fn: Callable[..., Any], *, keep_going: bool = False,
                     theory_name: str | None = None) -> CompiledTheorem:
    """Compile a function from its source file (see :func:`compile_source`)."""
    lines, first = inspect.getsourcelines(fn)
    return compile_source("".join(lines), name=fn.__name__,
                          filename=inspect.getsourcefile(fn) or "<proof>", first_line=first,
                          keep_going=keep_going, theory_name=theory_name)


class LazyTheorem:
    """A decorated proof: stores the source, compiles when asked."""

    def __init__(self, fn: Callable[..., Any], theory_name: str | None):
        self.fn = fn
        self.theory_name = theory_name
        self.__name__ = fn.__name__

    def compile(self, *, keep_going: bool = False) -> CompiledTheorem:
        """Load the theory, compile (never executing the function)."""
        return compile_function(self.fn, keep_going=keep_going, theory_name=self.theory_name)

    def check(self, *, keep_going: bool = False) -> Thm:
        """Compile and have the kernel check the result."""
        return self.compile(keep_going=keep_going).check()


def theorem(fn: Callable[..., Any] | None = None, *, theory: str | None = None) -> Any:
    """Decorator: ``@theorem`` or ``@theorem(theory="logic_base")``; compiled lazily."""
    if fn is not None:
        return LazyTheorem(fn, theory)
    return lambda f: LazyTheorem(f, theory)
