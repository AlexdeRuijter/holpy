"""Plain-Python front end for HolPy proofs (prototype).

A proof is written as an ordinary Python function whose source is read with
:mod:`inspect` and parsed with :mod:`ast`. The function is **never executed**:
the names ``given``, ``show``, ``by`` and ``implies`` below only exist so that
editors and linters accept the source. The source compiles to a
:class:`~holpy.kernel.proofterm.ProofTerm`, which the existing kernel checks
(``theory.check_proof``) after export to the normal linear proof format.

Supported subset::

    @theorem
    def resolution_left(A: bool, B: bool):
        given(A | B, ~A)          # hypotheses of the theorem
        show(B)                   # its conclusion
        if A:                     # hypothetical block: yields  A ⟶ <last claim>
            assert B, by(negE_gen)
        if B:
            assert B              # no ``by``: the claim is a fact in scope
        assert B, by(disjE)       # a library lemma, premises found among the facts

Terms: ``A | B`` (∨), ``A & B`` (∧), ``~A`` (¬), ``implies(A, B)`` (⟶),
``a == b``, ``True``/``False``. Parameter annotations give variable types
(``bool`` or ``nat``).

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
from holpy.kernel.term import (And, Eq, Implies, Not, Or, Term, Var, false, true)
from holpy.kernel.thm import Thm
from holpy.kernel.type import BoolType, NatType, Type
from holpy.logic import logic, matcher

ORACLES = {"z3"}


def _stub(name: str) -> Callable[..., Any]:
    def f(*args: Any, **kwargs: Any) -> Any:
        raise RuntimeError(f"{name}(...) is proof syntax, not executable Python")
    f.__name__ = name
    return f


given = _stub("given")
show = _stub("show")
by = _stub("by")
implies = _stub("implies")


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
    """
    name: str
    prop: Term
    pt: ProofTerm
    steps: int
    gaps: list[Gap] = field(default_factory=list)

    @property
    def conditional(self) -> bool:
        """True when the result depends on unproven gaps."""
        return bool(self.gaps)

    def export(self) -> Proof:
        """Export the proof term to HolPy's linear proof format."""
        return self.pt.export(prefix=ItemID(0), subproof=False)

    def check(self) -> Thm:
        """Check with the kernel; gaps are allowed only in conditional results."""
        return theory.check_proof(self.export(), no_gaps=not self.conditional)


class _Compiler:
    def __init__(self, fn_name: str, tree: ast.FunctionDef, keep_going: bool):
        self.name = fn_name
        self.tree = tree
        self.keep_going = keep_going
        self.vars: dict[str, Var] = {}
        self.steps = 0
        self.gaps: list[Gap] = []

    # -- terms ---------------------------------------------------------------
    def type_of(self, ann: ast.expr | None, arg: str) -> Type:
        if isinstance(ann, ast.Name) and ann.id == "bool":
            return BoolType
        if isinstance(ann, ast.Name) and ann.id == "nat":
            return NatType
        raise PyProofError(f"line {self._ln(ann)}: parameter {arg!r} needs an annotation "
                           "`bool` or `nat`")

    @staticmethod
    def _ln(node: ast.AST | None) -> int | str:
        return getattr(node, "lineno", "?")

    def term(self, e: ast.expr) -> Term:
        if isinstance(e, ast.Name):
            if e.id not in self.vars:
                raise PyProofError(
                    f"line {e.lineno}: unknown variable {e.id!r}; "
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
        if isinstance(e, ast.Compare) and len(e.ops) == 1 and isinstance(e.ops[0], ast.Eq):
            return Eq(self.term(e.left), self.term(e.comparators[0]))
        if (isinstance(e, ast.Call) and isinstance(e.func, ast.Name) and e.func.id == "implies"
                and len(e.args) == 2):
            return Implies(self.term(e.args[0]), self.term(e.args[1]))
        raise PyProofError(f"line {self._ln(e)}: cannot read {ast.unparse(e)!r} as a term "
                           "(supported: | & ~ == implies(a, b) True False and variables)")

    # -- statement of the theorem --------------------------------------------
    def statement(self) -> tuple[list[Term], Term]:
        givens: list[Term] = []
        goal: Term | None = None
        for st in self.tree.body:
            call = self._call(st)
            if call is not None and call.func.id == "given":  # type: ignore[union-attr]
                givens.extend(self.term(a) for a in call.args)
            elif call is not None and call.func.id == "show":  # type: ignore[union-attr]
                if len(call.args) != 1:
                    raise PyProofError(f"line {st.lineno}: show(...) takes one claim")
                goal = self.term(call.args[0])
        if goal is None:
            raise PyProofError(f"theorem {self.name!r} has no show(...)")
        return givens, goal

    @staticmethod
    def _call(st: ast.stmt) -> ast.Call | None:
        if (isinstance(st, ast.Expr) and isinstance(st.value, ast.Call)
                and isinstance(st.value.func, ast.Name)):
            return st.value
        return None

    # -- proof ----------------------------------------------------------------
    def run(self, givens: list[Term], goal: Term) -> ProofTerm:
        facts = [ProofTerm.assume(g) for g in givens]
        concl, facts = self.block(self.tree.body, facts, assumed=list(givens))
        if concl is None or concl.prop != goal:
            got = "nothing" if concl is None else str(concl.prop)
            raise PyProofError(f"theorem {self.name!r}: the proof ends with {got}, "
                               f"but show(...) claims {goal}")
        pt = concl
        for g in reversed(givens):
            pt = pt.implies_intr(g)
        return pt

    def block(self, body: list[ast.stmt], facts: list[ProofTerm], assumed: list[Term]
              ) -> tuple[ProofTerm | None, list[ProofTerm]]:
        """Run statements; return the last established fact and the facts in scope."""
        facts = list(facts)
        last: ProofTerm | None = None
        for st in body:
            call = self._call(st)
            if call is not None and call.func.id in ("given", "show"):  # type: ignore[union-attr]
                continue
            if isinstance(st, ast.If) and not st.orelse:
                P = self.term(st.test)
                inner, _ = self.block(st.body, facts + [ProofTerm.assume(P)], assumed + [P])
                if inner is None:
                    raise PyProofError(f"line {st.lineno}: `if {ast.unparse(st.test)}:` block "
                                       "establishes nothing; end it with an assert")
                last = inner.implies_intr(P)
                facts.append(last)
            elif isinstance(st, ast.Assert):
                last = self.step(st, facts, assumed)
                facts.append(last)
            else:
                raise PyProofError(f"line {st.lineno}: unsupported statement "
                                   f"`{ast.unparse(st).splitlines()[0]}`")
        return last, facts

    def step(self, st: ast.Assert, facts: list[ProofTerm], assumed: list[Term]) -> ProofTerm:
        self.steps += 1
        claim = self.term(st.test)
        try:
            return self.justify(st, claim, facts)
        except PyProofError as err:
            if not self.keep_going:
                raise
            self.gaps.append(Gap(st.lineno, claim, str(err)))
            hyps = tuple(dict.fromkeys(assumed))
            return ProofTerm.sorry(Thm(claim, hyps))

    def justify(self, st: ast.Assert, claim: Term, facts: list[ProofTerm]) -> ProofTerm:
        where = f"line {st.lineno}: cannot show `{ast.unparse(st.test)}`"
        scope = "\n".join(f"    - {f.prop}" for f in facts) or "    (none)"
        msg = st.msg
        if msg is None:
            for f in facts:
                if f.prop == claim:
                    return f
            raise PyProofError(f"{where}\n  no `by(...)` given and the claim is not a fact in "
                               f"scope.\n  claim: {claim}\n  facts in scope:\n{scope}")
        if not (isinstance(msg, ast.Call) and isinstance(msg.func, ast.Name)
                and msg.func.id == "by" and len(msg.args) == 1
                and isinstance(msg.args[0], ast.Name)):
            raise PyProofError(f"line {st.lineno}: the justification must look like by(lemma)")
        lemma = msg.args[0].id
        if lemma in ORACLES:
            raise PyProofError(f"line {st.lineno}: oracle {lemma!r} is named explicitly but "
                               "oracle steps are not implemented in this prototype")
        try:
            th = theory.get_theorem(lemma)
        except Exception:
            names = list(theory.thy.get_data("theorems"))
            near = difflib.get_close_matches(lemma, names, n=3)
            raise PyProofError(f"{where}\n  unknown lemma {lemma!r}; nearest: "
                               f"{', '.join(near) or '(none)'}") from None
        premises, concl = th.prop.strip_implies()
        try:
            inst = matcher.first_order_match(concl, claim)
        except matcher.MatchException:
            raise PyProofError(f"{where}\n  tried {lemma}: {th.prop}\n  its conclusion "
                               f"{concl} does not match the claim {claim}") from None
        chosen = self.find_premises(premises, facts, inst)
        if chosen is None:
            raise PyProofError(f"{where}\n  tried {lemma}: {th.prop}\n  could not find facts "
                               f"for all premises\n  premises: "
                               f"{'; '.join(map(str, premises))}\n  facts in scope:\n{scope}")
        pt = logic.apply_theorem(lemma, *chosen, concl=claim)
        if pt.prop != claim:
            raise PyProofError(f"{where}\n  {lemma} gives {pt.prop} instead")
        return pt

    def find_premises(self, pats: list[Term], facts: list[ProofTerm], inst: Any
                      ) -> list[ProofTerm] | None:
        """Backtracking search: match each premise against some fact in scope."""
        if not pats:
            return []
        for f in facts:
            try:
                inst2 = matcher.first_order_match(pats[0], f.prop, inst)
            except matcher.MatchException:
                continue
            rest = self.find_premises(pats[1:], facts, inst2)
            if rest is not None:
                return [f] + rest
        return None


def compile_function(fn: Callable[..., Any], *, keep_going: bool = False) -> CompiledTheorem:
    """Compile the source of ``fn`` (never executing it) to a proof term.

    Parameters
    ----------
    fn : callable
        A function written in the supported subset.
    keep_going : bool
        If true, a failed step becomes a ``sorry`` gap, the remaining steps are still
        checked, and the result is marked conditional.

    Raises
    ------
    PyProofError
        When a step fails and ``keep_going`` is false.
    """
    src = textwrap.dedent(inspect.getsource(fn))
    tree = ast.parse(src).body[0]
    assert isinstance(tree, ast.FunctionDef)
    c = _Compiler(tree.name, tree, keep_going)
    for a in tree.args.args:
        c.vars[a.arg] = Var(a.arg, c.type_of(a.annotation, a.arg))
    givens, goal = c.statement()
    prop = Implies(*givens, goal)
    pt = c.run(givens, goal)
    return CompiledTheorem(tree.name, prop, pt, c.steps, c.gaps)


def theorem(fn: Callable[..., Any]) -> CompiledTheorem:
    """Decorator: compile ``fn`` (strict mode) and replace it by the result."""
    return compile_function(fn)
