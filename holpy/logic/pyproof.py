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

Lemmas are written ``L.name`` (``from holpy.logic.pyproof import L``) or as bare names.
Boolean terms: ``A | B`` (∨), ``A & B`` (∧), ``~A`` (¬), ``implies(A, B)`` (⟶),
``a == b``, ``True``/``False``. Arithmetic on ``nat`` (``+ - *``, numerals) is read by
HolPy's own term parser. Parameter annotations give variable types (``bool``/``nat``).
Errors are reported as ``file:line``.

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
from holpy.logic import context, conv, logic, matcher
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
    def __init__(self, tree: ast.FunctionDef, filename: str, keep_going: bool):
        self.name = tree.name
        self.tree = tree
        self.filename = filename
        self.keep_going = keep_going
        self.vars: dict[str, Var] = {}
        self.steps = 0
        self.gaps: list[Gap] = []

    def loc(self, node: ast.AST | None) -> str:
        return f"{self.filename}:{getattr(node, 'lineno', '?')}"

    # -- terms ---------------------------------------------------------------
    def type_of(self, ann: ast.expr | None, arg: str) -> Type:
        if isinstance(ann, ast.Name) and ann.id == "bool":
            return BoolType
        if isinstance(ann, ast.Name) and ann.id == "nat":
            return NatType
        raise PyProofError(f"{self.loc(ann or self.tree)}: parameter {arg!r} needs an "
                           "annotation `bool` or `nat`")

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
        if isinstance(e, ast.Compare) and len(e.ops) == 1 and isinstance(e.ops[0], ast.Eq):
            return Eq(self.term(e.left), self.term(e.comparators[0]))
        if (isinstance(e, ast.Call) and isinstance(e.func, ast.Name) and e.func.id == "implies"
                and len(e.args) == 2):
            return Implies(self.term(e.args[0]), self.term(e.args[1]))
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
            givens.extend(self.term(a) for a in self._call(body[i]).args)  # type: ignore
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
        for st in body:
            if isinstance(st, ast.If) and not st.orelse:
                P = self.term(st.test)
                inner, _ = self.block(st.body, facts + [ProofTerm.assume(P)], assumed + [P])
                if inner is None:
                    raise PyProofError(f"{self.loc(st)}: `if {ast.unparse(st.test)}:` block "
                                       "establishes nothing; end it with an assert")
                last = inner.implies_intr(P)
                facts.append(last)
            elif isinstance(st, ast.Assert):
                last = self.step(st, facts, assumed)
                facts.append(last)
            else:
                raise PyProofError(f"{self.loc(st)}: unsupported statement "
                                   f"`{ast.unparse(st).splitlines()[0]}`")
        return last, facts

    def step(self, st: ast.Assert, facts: list[ProofTerm], assumed: list[Term]) -> ProofTerm:
        self.steps += 1
        t = st.test
        if isinstance(t, ast.Compare) and len(t.ops) > 1:  # a == b == c claims a == c
            claim = Eq(self.term(t.left), self.term(t.comparators[-1]))
        else:
            claim = self.term(t)
        try:
            if isinstance(t, ast.Compare) and len(t.ops) > 1:
                return self.chain(st, t)
            return self.justify(st, claim, facts)
        except PyProofError as err:
            if not self.keep_going:
                raise
            self.gaps.append(Gap(st.lineno, claim, str(err)))
            hyps = tuple(dict.fromkeys(assumed))
            return ProofTerm.sorry(Thm(claim, hyps))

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
        if name in ORACLES:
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

    def chain(self, st: ast.Assert, cmp: ast.Compare) -> ProofTerm:
        """``a == b == c`` with one reason per link: ``by(r1, r2)``; a reason that is a
        tuple of lemmas rewrites with each in turn."""
        where = f"{self.loc(st)}: cannot show `{ast.unparse(st.test)}`"
        if not all(isinstance(o, ast.Eq) for o in cmp.ops):
            raise PyProofError(f"{where}\n  only chains of == are supported")
        terms = [self.term(x) for x in [cmp.left, *cmp.comparators]]
        reasons = self.reasons(st)
        if len(reasons) != len(terms) - 1:
            raise PyProofError(f"{where}\n  {len(terms) - 1} links but {len(reasons)} reasons "
                               "in by(...)")
        pt: ProofTerm | None = None
        for k, (lhs, rhs, rs) in enumerate(zip(terms, terms[1:], reasons), start=1):
            link = ProofTerm.reflexive(lhs)
            for r in rs:
                name = self.lemma(st, r, where)
                cv = conv.then_conv(conv.top_sweep_conv(conv.rewr_conv(
                    ProofTerm.theorem(name))), conv.beta_norm_conv())
                try:
                    link = link.transitive(cv.get_proof_term(link.rhs))
                except Exception:
                    raise PyProofError(f"{where}\n  link {k}: {name} does not rewrite "
                                       f"{link.rhs}") from None
            if link.rhs != rhs:
                raise PyProofError(f"{where}\n  link {k}: rewriting {lhs} with "
                                   f"{', '.join(ast.unparse(r) for r in rs)} gives {link.rhs}, "
                                   f"not {rhs}")
            pt = link if pt is None else pt.transitive(link)
        assert pt is not None
        return pt

    def reasons(self, st: ast.Assert) -> list[list[ast.expr]]:
        msg = st.msg
        if not (isinstance(msg, ast.Call) and isinstance(msg.func, ast.Name)
                and msg.func.id == "by"):
            raise PyProofError(f"{self.loc(st)}: a chain needs by(reason, ...)")
        return [list(a.elts) if isinstance(a, ast.Tuple) else [a] for a in msg.args]

    def justify(self, st: ast.Assert, claim: Term, facts: list[ProofTerm]) -> ProofTerm:
        where = f"{self.loc(st)}: cannot show `{ast.unparse(st.test)}`"
        scope = "\n".join(f"    - {f.prop}" for f in facts) or "    (none)"
        msg = st.msg
        if msg is None:
            for f in facts:
                if f.prop == claim:
                    return f
            raise PyProofError(f"{where}\n  no `by(...)` given and the claim is not a fact in "
                               f"scope.\n  claim: {claim}\n  facts in scope:\n{scope}")
        if not (isinstance(msg, ast.Call) and isinstance(msg.func, ast.Name)
                and msg.func.id == "by" and len(msg.args) == 1):
            raise PyProofError(f"{self.loc(st)}: the justification must look like by(lemma)")
        lemma = self.lemma(st, msg.args[0], where)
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
    types: dict[str, str] = {}
    for a in fn.args.args:
        T = c.type_of(a.annotation, a.arg)
        c.vars[a.arg] = Var(a.arg, T)
        types[a.arg] = "bool" if T == BoolType else "nat"
    # set_context loads the theory; arithmetic terms are read by the HolPy parser, which
    # needs the declared variables in context.
    context.set_context(theory_name, vars=types)
    givens, goal, rest = c.statement()
    prop = Implies(*givens, goal)
    pt = c.run(givens, goal, rest)
    return CompiledTheorem(fn.name, prop, pt, c.steps, c.gaps)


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
