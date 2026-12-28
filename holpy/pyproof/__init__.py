"""Plain-Python front end for HolPy proofs (prototype).

A proof is written as an ordinary Python function whose source is read with
:mod:`inspect` and parsed with :mod:`ast`. The function is **never executed**:
the names ``given``, ``show``, ``by`` and ``implies`` below only exist so that
editors and linters accept the source. The source compiles to a
:class:`~holpy.kernel.proofterm.ProofTerm`, which the existing kernel checks
(``theory.check_proof``) after export to the normal linear proof format.

Supported subset::

    from __future__ import annotations   # required: `nat`, `real` are not Python names
    from holpy.pyproof import L, by, given, show, theorem

    @theorem(theory="logic_base")
    def resolution_left(A: bool, B: bool):
        given(A | B, ~A)          # hypotheses: leading statements, then one show
        show(B)                   # the conclusion
        if A:                     # hypothetical block: yields  A ⟶ <last claim>
            from_a: B = L.negE_gen    # a step: name, statement, reason
        if B:
            from_b: B                 # no reason: the claim is a fact in scope
        return L.disjE(from_a, from_b)  # the statement shown; other premises are searched

    @theorem(theory="nat")
    def mult_2(n: nat):
        show(2 * n == n + n)
        # chain: one reason per link, a link may rewrite with several lemmas in turn
        chain: 2 * n == (1 + 1) * n == n + n = by((L.bit0_def, L.nat_of_nat_def),
                                                  (L.distrib_r, L.mult_1_left))

A step is a binding, ``name: statement = reason``. ``assert statement, by(reason)`` is the
explicit form of the same step: it keeps working, and reads as "check this", which suits a
step that deserves attention. Every reason in the table can be written either way.

Names are bound by ordinary assignment, so a linter sees every one of them: hypotheses with
``h1, h2 = given(P, Q)``, facts with ``k: P = reason``, a chosen value and the fact about it
with ``N, near = choose(L.lemma(h))``, and a long formula with ``gap = abs(x - y) / 2`` or a
small ``def``. Constants and types of the theory can be imported from
:mod:`holpy.pyproof.library`; a proof file then needs no ``noqa`` for undefined names::

    from holpy.pyproof.library import has_limit

    @theorem(theory="limits")
    def has_limit_unique(f: Fn[nat, real], x: real, y: real):
        to_x, to_y = given(has_limit(f, x), has_limit(f, y))
        show(x == y)
        if x != y:
            apart: x - y != 0 = L.real_sub_0
            half: 0 < abs(x - y) / 2 = linarith(L.real_abs_nz(apart))
            N1, near_x = choose(L.has_limit_D1(to_x, half))
            N2, near_y = choose(L.has_limit_D1(to_y, half))
            n = N1 + N2
            _: False = linarith(near_x(n), near_y(n))
        return auto

A reason names the facts it uses: ``L.lemma(h1, h2)``, ``linarith(h1, h2)``, ``near_x(n)``.

A module of proofs starts with ``from __future__ import annotations``: the types in a
signature (``n: nat``, ``x: real``) are names of the logic, and without that line Python
evaluates them when it defines the function and stops with a ``NameError``. A bare name in a reason is a fact only if it names a step or hypothesis that is in
scope. As in Python, a name bound inside an ``if`` or ``for`` block can still be used after
it; there it names the fact with the block's assumptions in front (``a: Q(x)`` inside
``for x in nat:``, ``if P(x):`` is ``∀x. P x ⟶ Q x`` afterwards). Only a fact about a value
from ``choose`` ends with its block. Such a fact has to be cited: the search and the solvers
see only the last claim of a finished block. A step may reuse the
name of a variable or hypothesis (``x: x <= y = ...``); that is allowed but generally bad
practice, since the name then stands for the new fact in later reasons.

Supported syntax
================

==============================  =====================================================
``def f(A: bool, n: nat)``      variables; type ``bool``, ``nat``, a type variable ``T``
                                (``T = TypeVar("T")``), ``Pred[T]`` (``T ⇒ bool``),
                                ``Fn[T, U]`` (``T ⇒ U``), ``Set[T]`` (``T set``), nested
                                (``Fn[nat, Fn[real, real]]``); ``for x in T`` ranges over
                                it. The annotations are read as text: nothing to import
``h1, h2 = given(P, Q)``        hypotheses (leading statements) and their names;
                                ``h = given(P)`` for one, ``given(P, h=R)`` names with ``h=``
``show(P)``                     the conclusion; exactly one, after the ``given`` calls
``def f(x: real, *, h: P) -> Q``  the statement in the signature: parameters after ``*``
                                are named hypotheses (as ``given(h=P)``), ``-> Q`` is the
                                conclusion (as ``show(Q)``); ``h: P = auto`` may spell out
                                that a call can leave ``h`` to the search. Not for the
                                axioms of a structure, which keep ``show``
``f(u, h=fact)``                a call of a theorem may pass a fact for a named hypothesis
                                (also one named by ``given(h=...)``): that fact is used and
                                nothing else is tried; left out, it is searched in scope.
                                The two failures have their own errors: "was not given, and
                                it could not be found" and "the fact given ... does not
                                state it"
``k: P = reason``               a step: name, statement, reason. ``reason`` is ``by(...)``
                                or what stands inside it (``L.lemma``, ``auto``, a fact, a
                                tuple); ``_`` names nothing
``k: P``                        no reason: ``P`` is a fact in scope. A fact and a claim
                                that differ only in ``~A`` vs ``implies(A, False)`` or by
                                eta (``lambda b: f(b)`` vs ``f``) match here and in ``by(h)``
``assert P, by(reason)``        the explicit form of the same step ("check this");
                                ``assert P`` alone for a fact in scope, and
                                ``by(..., name="k")`` names the fact like ``k: P`` does
``k: P = L.lemma``              apply a library lemma; its premises are matched against
                                the facts in scope (``L.`` is optional)
``k: P = by(h, L.lemma)``       same, trying the cited facts ``h`` first
``k: P = h``                    ``P`` is ``h``, an instance of the ∀ fact ``h``, or what the
                                conditional fact ``h: A ⟶ P`` gives when ``A`` is cited or
                                in scope
``k: P = by(e, h)``              ``e: a == b`` an equation fact: it rewrites the claim (or
                                ``h``) until the claim is ``h`` or a fact in scope (Lean's
                                ``e ▸ h``)
``c: a == b <= d < e = by(r1, r2, r3)``  mixed chain, one reason per link. ``==``
                                link: lemmas/equation facts rewriting in turn, ``(L.x, L.y)``;
                                order link: ``by``-style arguments (lemma, cited facts,
                                ``auto``). Joined by ``register_transitivity`` lemmas
``k = chain((a <= b, r1), (... == c, r2))``  the same chain with each step next to its reason;
                                ``...`` is the right side of the step before. The fact is
                                ``a <= c``. Several reasons for one step go in a tuple. Also a
                                reason: ``return chain(...)``
``k: P = L.lemma(u, h)``        a lemma applied to arguments: values fill its variables,
                                facts (a named fact, a self-call, a nested ``L.x(...)``, a
                                proposition that is a fact in scope when every argument is
                                a fact) are its premises; the rest is searched in scope
``k = h(u, v)``                  the named ∀ fact ``h`` at ``u, v`` (its leading binders);
                                its remaining premises are found in scope, as for a lemma
``k = L.lemma(h1, h2)``         the statement left out: it is what the lemma concludes from
                                these facts (an iff lemma is used in the direction that
                                fits); an error asks for the statement if they do not fix
                                it. Only an applied lemma may leave the statement out:
                                ``k = auto`` and ``k = L.lemma`` are errors
``linarith(h1, h2)``            a solver and the facts it uses, as a reason: the same as
                                ``by(linarith, h1, h2)``; an argument may be applied,
                                ``linarith(near(n), L.x(h))``. In a chain it is the reason
                                of one link
``gap = abs(x - y) / 2``        a local name for a value, until the end of its block; it is
                                an abbreviation, so the stored proof has the value itself.
                                It proves nothing: ``c = x < y`` names a statement
``def near(n): return P(n)``    a local name for a formula, called as ``near(N + 1)`` (or
                                ``near = lambda n: P(n)``); allowed before ``show`` too
``return reason``               the statement being shown, by ``reason``: at the end of the
                                theorem, of a ``match`` case, or of both branches of a final
                                ``if/else``; ``return k`` for a fact ``k`` that states it
``if P:`` block                 hypothetical: adds the fact ``P ⟶ (last claim)``; every
                                name bound in the block names its fact afterwards, under
                                ``P ⟶`` (after ``if/else``: the plain fact, for a name that
                                both branches bind to it)
``if A: .. else: ..``         excluded middle on ``A``; both branches end with the same
                                claim, which becomes a fact
``if A: .. elif B: ..``         needs the fact ``A | B`` in scope (``disjE``); same rule
``if .. elif .. else: ..``      any number of cases: each ``elif`` is an ``if`` inside the
                                ``else`` before it, so nothing has to be in scope
``if A: if B: ..`` (nested)     gives ``A ⟶ B ⟶ C``, the curried form the library uses;
                                ``if A and B:`` gives ``A ∧ B ⟶ C``, a different statement
``k: Ex = by(witness=t)``      ``Ex`` is ``any(P(x) for x in D)`` and ``P(t)`` is a fact
                                in scope or an instance of one; ``by(reason, witness=t)``
                                proves ``P(t)`` by ``reason``. As one fact: for ``any(A and B ...)`` first state
                                ``A(t) and B(t)`` as a step (``by(auto)`` joins the parts)
``a, b = h``                    takes the conjunction ``h: A and B`` apart (also ``h(x)`` and
                                ``L.lemma(h1)``); ``a, b, c = h`` for three parts, and the
                                last name takes what is left. A step finds a part of a
                                conjunction in scope by itself: ``k: A = h``, ``k: A``
``k = choose(h)``               ``h: any(P(x) ..)`` is a named fact: the rest of the block is
                                proved for a fresh ``k`` with ``P(k)`` as a fact; its final
                                claim may not mention ``k``. ``h`` may also be a reason that
                                states its fact, ``choose(L.lemma(h1))``.
``k, hk = choose(h)``           the same, and names the fact ``P(k)``. For ``∃x. ∃y. P``, choose ``x``,
                                state the inner ``any(...)`` as a named step, then choose ``y``
``for x in nat:`` block         fresh ``x`` (also ``bool``, ``type(v)``, ``range(n)``):
                                adds ``∀x. (last claim)``; ``range(n)`` assumes ``x < n``
                                inside and gives ``∀x. x < n ⟶ (last claim)``
``k: P = auto``                the non-oracle solvers in turn: ``simp``, propositional
                                ``auto.solve`` with the facts in scope, ``ring``,
                                ``linarith``, beta, ``taut`` (complete propositional
                                reasoning over the facts: iff, negation, case splits,
                                ground equations), structure instances; the step that
                                closed the claim is recorded as auto-generated. The search
                                stops at a work limit counted in steps, the same on every
                                machine; the error names the solver that reached it
``by(auto, L.a, L.b)``          ``by(auto)`` with instances of the lemmas as extra facts,
                                found by matching their atoms against the claim and facts
``k: P = by(linarith, h)``     linear arithmetic on ``nat``, ``int``, ``rat`` and
                                ``real`` from the cited facts (``real_linarith``,
                                ``int_linarith``, ..., no oracle; ``False``
                                from facts that contradict each other), with
                                case splits for ``max``, ``min``, ``abs`` and nat subtraction.
                                Also proves negations (``~(x == 0)``, ``~(a <= b)``) and
                                conjunctions of comparisons, uses facts ``a != b``, and
                                for ``real(n)`` with ``n`` a nat knows ``0 <= real(n)``,
                                ``real(n + 1) == real(n) + 1`` and what the facts about
                                ``n`` say (``m <= n`` gives ``real(m) <= real(n)``)
``k: P = by(nlinarith, h)``    int, rat or real comparisons with products: ``linarith``
                                after adding the products of pairs of facts and the negated claim, and the
                                squares written in them (no oracle); ``by(auto)`` tries it last
``by(nlinarith, x - y)``        a hint term ``t`` adds the fact ``0 <= t * t``; also taken by
                                ``by(arith, ..)`` and ``by(auto, ..)``
``k: P = by(arith, h)``         real arithmetic with structure: iff/not/and/implies claims,
                                case splits on ``abs``/``max``/``min``, ``a != b`` and
                                disjunctions, defining equations ``x == t`` substituted,
                                ``p / q`` and ``sqrt t`` with known signs (``1 / a > 0``);
                                ``by(auto)`` tries it before ``nlinarith``
``k: P = by(compute)``          a claim about concrete values, evaluated with the definitions
                                of the theory: exact rationals, ``if``, bounded ``for .. in
                                range(5)``; no facts, no oracle, and not
                                tried by ``by(auto)``
``k: a == b = ring``            commutative (semi)ring identities; ``power(x, k)`` with a
                                numeral ``k <= 32`` counts as ``x * ... * x``
``match m:`` / ``case Suc(k):`` induction on a datatype: one ``case`` per constructor, the
                                induction hypothesis is a call of the theorem itself
                                (``ih = thm(k)``); ``decreasing(measure)`` gives strong
                                induction; ``by(induct(x))`` is the explicit form
``(a == b) == (c == d)``        an iff between equations needs the brackets: unbracketed,
                                ``a == b == c`` is a chain (a justification, not a term)
``f(x)``, ``lambda y: ..``      function application; ``(lambda y: f(g(y)))(x)`` is a beta
                                redex that ``by(auto)`` normalises; ``f == g`` is introduced
                                from ``for x in T: assert f(x) == g(x)``
``Fn[T, U](lambda y: ..)``    a ``lambda`` with its type written out (``Pred[T](...)`` for a
                                predicate), where the body does not say what ``y`` is. A
                                proved equation between two lambdas rewrites like any other
``all(P for b in D if C)``      ∀b. b∈D ⟶ C ⟶ P; ``any`` gives ∃b. b∈D ∧ C ∧ P
``by(all(P(x) for x in T))``    a reason written as a proposition: the fact in scope that
                                states it (no name needed); ``by(auto)`` also closes an
                                ``==`` link of a chain
``a < b``, ``a <= b``           order on any ordered type (``>``, ``>=`` too: ``a >= b`` is
                                read as ``b <= a``, also written ``greater_eq(a, b)``);
                                library statements with ``≥``/``>`` are matched and cited
                                in that form without help
``IF(c, x, y)``                 the term ``if c then x else y``, as ``x if c else y``
``The(lambda x: P(x))``         the term ``THE x. P x``
``nat_interval(m, n)``          ``{m..n}``
``x in s``, ``Set[T]``          membership; ``{x for x in real if P(x)}`` is a set
                                (``{x. P x}``); ``for t in type(s)`` ranges over the
                                element type of ``s``
``Set[T]()``, ``Set[T].univ``  the empty set and the set of all elements of ``T``
``L.c_def``                     the equation of the definition ``c``; ``L.c`` is a theorem
                                named ``c`` (the theorem wins where both exist)
``A | B``, ``A & B``, ``~A``    ∨, ∧, ¬
``implies(A, B)``, ``a == b``   ⟶, =
``x if c else y``               the term ``if c then x else y`` (also ``IF(c, x, y)``)
``all(P(x) for x in nat)``      ∀x. P x (``f(x)`` is application); ``any(...)`` is ∃; the
                                domain may be a type, ``for g in Fn[nat, real]``
``2 * n + 1`` (nat)             arithmetic; a numeral takes the type of the term next to
                                it (``x + 1`` with ``x: real``) and is nat when nothing
                                fixes its type (``0 + 0 == 0`` alone is about nat)
``x <= m - 1`` (x real, m nat)  numeric casts ``nat`` ⊂ ``int`` ⊂ ``rat`` ⊂ ``real``: a narrower
                                value next to a wider one is cast up at its leaves
                                (``x <= of_nat m - 1``, real subtraction); ``real(e)``,
                                ``rat(e)``, ``int(e)`` cast the whole value (``real(m - 1)`` is
                                ``of_nat (m - 1)``) and type a numeral (``real(0)``); never
                                down: use ``floor``/``ceil``/``round``
==============================  =====================================================

New iteration domains register with :func:`register_domain` (see ``Domain``).
New justifications (``by(name)``) register with :func:`register_resolver`; an oracle
resolver is flagged and listed in ``CompiledTheorem.oracles``.

Sorts (classes with shapes such as ``Seq[n]``, operator stubs, invariants and inheritance)
are described in :mod:`holpy.pyproof.classes`; sort-typed parameters add their
invariants as hypotheses; cite them with ``by(inv(xs))`` (all along the MRO) or
``by(inv(xs, Seq))``; ``by(inv(xs + ys))`` derives them for a compound value from a
``@closure(L.lemma)`` declared on the operator.

Statements without proofs and gaps: a body of ``...`` after ``given``/``show`` gives a
type-checked statement with one gap of kind ``"unproved"``; ``assert P, by(sorry)`` is a
deliberate gap in every mode (kind ``"sorry"``: a proof is owed); ``by(axiom)`` as the single step of a whole statement
(``assert <the claim>, by(axiom)``) is an axiom: no proof is intended, the status is ``"axiom"``,
the JSON item is ``thm.ax``, and everything that cites it lists it under its own group
``axiom``. A structure's axioms are hypotheses and cannot make a theory inconsistent; a global
axiom can, which is why it is always listed. ``by(hol_light("NAME"))`` is a named import from another prover (kind
``"import"``, listed per source, never counted as proved; the step's claim must be that
theorem itself, nothing derived; see ``imports.py``). Another theorem of the module is cited by
its Python name, ``by(zero_right)``; a theorem that cites an unproved or conditional one is
conditional and lists it in ``rests_on``. ``report(module)`` lists proved / conditional /
unproved with their dependencies.

Definitions and modules: ``@definition(theory="nat")`` on ``def double(n: nat) -> nat:
return n + n`` adds a constant and the equation ``double_def`` (cited ``L.double_def``).
Limits are relations, never values: ``limit(u(n) for n in nat) == l`` reads as the relation
registered for the element type (``register_limit(typ, relation, uniqueness_theorem)``;
``has_limit`` on ``real`` is built in), and ``sup(f(x) for x in A) == s`` / ``inf(...)`` as
the relation of ``register_sup`` / ``register_inf`` (``has_sup``, ``has_inf``). A registration
names the uniqueness theorem, one type has one relation, and the aggregate used anywhere but
directly under ``== l`` is an error telling the author to name it first.
A recursive definition is a ``match`` on a parameter with one ``return`` per constructor
whose self-call takes a variable the pattern binds (``funpow(f, m, x)`` in ``case Suc(m)``);
it is saved as a library ``fun`` item with equations ``name_def_1``, ``name_def_2``, ...
(on ``nat`` they are cited in the ``m + 1`` form).
``compile_module(module)`` compiles definitions and theorems in source order into one
theory; ``.save(dir)`` writes a HolPy theory file (same names, so ``L.name`` works after
loading it), refusing to write theorems with gaps as proved unless ``allow_unproved=True``
(they become statements without proof). ``recheck_theory(name)`` loads a saved theory and
has the kernel check every proof in it. ``python -m holpy.pyproof check MODULE`` compiles a
module and reads every stored proof back; ``--only NAME`` does so for one theorem, with the
others as stated (``compile_module(module, only=[...])``), and ``--jobs 4`` uses four processes.

What rewrites what: ``by(L.lemma)`` rewrites the claim with an equation or iff lemma, and
a rule list ``(L.a, L.b)`` rewrites the claim's left side with each rule in turn until it
reaches the right side; a cited equation fact rewrites a chain link or a plain claim
(``by(e, h)``, until the claim is ``h`` or a fact in scope; ``h`` may be an equation too).
An equation without conditions also rewrites under a binder (``lambda``, ``all``, the body of
a sum), every instance at once; one with a condition does not, because the condition has to be
shown for each value: prove the equation inside a ``for`` block first. ``by(...)`` takes at most one lemma besides facts; give several as
a rule list ``by((L.a, L.b))``, or split the step. A body of ``...`` is only a whole body
(a statement without proof), not a placeholder after other steps.

Not supported yet: rewriting a fact in scope with a lemma (``by(L.lemma, h)``
rewrites the claim only), rewriting with conditional lemmas. Errors are reported as ``file:line``.

``by(blast, facts...)`` proves first-order goals with quantifiers, sets and arithmetic by
kernel steps (:mod:`holpy.pyproof.tableau`); it takes longer than ``by(auto)``, which does
not try it.

Oracles are never used silently: ``by(auto)`` never calls one, an oracle such as
``by(z3)`` must be named in the source, and every oracle step is listed in
``CompiledTheorem.oracles``, in the report and in the trust verdict. ``by(z3, facts...)``
asks the SMT solver Z3 (imported only then; without ``z3-solver`` the step fails
with an error that says so); see :mod:`holpy.pyproof.z3_resolver`.
"""

from __future__ import annotations

from holpy.pyproof.api import LazyTheorem, compile_function, compile_source, theorem
from holpy.pyproof.classes import SORTS, Sort, SortInst, closure, sort_function
from holpy.pyproof.definitions import LazyDefinition, definition
from holpy.pyproof.discharge import SIDE_LEMMAS, register_side_condition
from holpy.pyproof.errors import CompiledTheorem, Gap, PyProofError, PyProofWarning
from holpy.pyproof.module import (CompiledModule, Verdict, compare_sizes, compile_module,
                                        library_sizes, recheck_theory)
from holpy.pyproof.imports import hol_light, register_import_source
from holpy.pyproof.provenance import item_of, source_of
from holpy.pyproof.registries import (DOMAINS, RESOLVERS, TRANS, Domain, Resolver,
                                            register_aggregate, register_auto_solver, register_domain,
                                            register_eventually, register_intro,
                                            register_inf, register_limit, register_sup,
                                            register_resolver, register_transitivity,
                                            register_unary, register_unit)
from holpy.pyproof.report import ItemReport, ModuleReport, report
from holpy.pyproof import functions  # noqa: F401  (registers the function-equality introduction)
from holpy.pyproof.check import check_module
from holpy.pyproof.resolvers import _resolve_auto  # noqa: F401  (registers by(auto))
from holpy.pyproof import z3_resolver  # noqa: F401  (registers by(z3); imports no z3)
from holpy.pyproof.mp_arith_resolver import _resolve_mp_arith  # noqa: F401  (registers by(mp_arith))
from holpy.pyproof.tableau import _resolve_blast  # noqa: F401  (registers by(blast))
from holpy.pyproof.compute_resolver import _resolve_compute  # noqa: F401  (registers by(compute))
from holpy.pyproof.structures import Structure, hol_type
from holpy.pyproof.tyvars import equal_up_to_tyvars, rename_tyvars
from holpy.pyproof.syntax import (L, auto, Fn, Pred, by, chain, choose, given, implies, inv,
                                        decreasing, eventually, induct, limit, lemmas, linarith, mp_arith, nlinarith, arith, blast, compute, ring, show, simp, sorry)
from holpy.pyproof.syntax import axiom

# type names usable as type arguments at class level: ``class NatLe(TotalOrder[nat])``
nat = hol_type("nat")
real = hol_type("real")
rat = hol_type("rat")

__all__ = [
    "DOMAINS", "RESOLVERS", "SIDE_LEMMAS", "SORTS", "TRANS", "CompiledTheorem", "Domain", "Fn", "Gap", "L",
    "LazyTheorem", "Pred", "PyProofError", "PyProofWarning", "Resolver", "Sort", "SortInst", "auto", "decreasing", "induct", "linarith", "mp_arith", "nlinarith", "arith", "blast", "compute", "ring", "simp", "by",
    "chain", "choose", "eventually", "limit", "register_eventually", "register_limit", "register_sup", "register_inf", "closure", "sort_function", "register_aggregate", "register_unary", "register_unit", "compile_function", "compile_source", "equal_up_to_tyvars", "given", "implies", "inv",
    "lemmas", "register_domain", "register_resolver", "register_side_condition", "register_transitivity",
    "rename_tyvars", "report", "definition", "LazyDefinition", "compile_module",
    "CompiledModule", "check_module", "compare_sizes", "library_sizes", "Structure", "hol_type", "nat", "rat", "real", "Verdict", "item_of", "source_of", "recheck_theory", "ItemReport", "ModuleReport", "show", "theorem", "sorry",
    "hol_light", "register_import_source", "axiom", "register_auto_solver", "register_intro",
]
