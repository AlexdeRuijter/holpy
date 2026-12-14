"""``match x:`` as case analysis by the constructors of a datatype.

    match n:
        case 0:
            assert ...
        case Suc(m):
            assert ...

The cases are compiled with the type's case/induction rule (``default_rule``) through the
``induct`` macro, so the kernel re-checks the result as it does any other proof. Every
constructor needs a case; the claim of the proof (the theorem's, or the enclosing case's)
is what each case must establish, with the matched variable replaced by the pattern.
Assumptions that mention the matched variable are carried into each case, instantiated.

Patterns: literals (``0``), constructor patterns (``Suc(m)``, ``cons(h, t)``, ``ereal.real(r)``),
dotted names for constants (``ereal.eps``), and ``[]`` / ``[h, *t]`` for lists. A bare name
is a Python capture pattern and is refused.
"""

from __future__ import annotations

import ast
from typing import Any

from holpy.kernel import theory
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Forall, Implies, Inst, Term, Var
from holpy.logic import matcher
from holpy.logic.conv import rewr_conv, top_conv, try_conv
from holpy.logic.pyproof.discharge import DEPTH
from holpy.logic.pyproof.errors import PyProofError
from holpy.macros.induct import InductException, default_rule, induct_cases, rule_shape


class _Ctor:
    """One constructor of the matched type, read off a premise of its rule."""

    def __init__(self, raw: Term, prem: Term):
        self.raw, self.prem = raw, prem
        raw_xs, raw_body = raw.strip_forall()
        self.arity = len(raw_xs)
        self.hyps = len(raw_body.strip_implies()[0])  # induction hypotheses, ignored
        concl = raw_body.strip_implies()[1]
        self.head = concl.arg.strip_comb()[0]
        self.name: str = self.head.name

    def spelled(self, T: str) -> set[str]:
        n = self.name
        out = {n, n.split("_", 1)[-1], f"{T}.{n}"}
        if n.startswith(T + "_"):
            out.add(f"{T}.{n[len(T) + 1:]}")
        return out

    def shown(self, T: str) -> str:
        nice = {"zero": "0", "nil": "[]", "cons": "[h, *t]"}
        if self.name in nice and T in ("nat", "list"):
            return nice[self.name]
        dotted = self.name.startswith(T + "_")
        base = f"{T}.{self.name[len(T) + 1:]}" if dotted else self.name
        return f"{base}({', '.join('_' * self.arity)})" if self.arity else base


class _Matching:
    """Mixin of :class:`_Compiler`."""

    def _pattern(self, p: ast.pattern, ctors: list[_Ctor], T: str, st: ast.stmt
                 ) -> tuple[_Ctor, list[str]]:
        """The constructor a case pattern names and the names it binds."""
        by_arity = {c.arity: c for c in ctors}
        avail = ", ".join(c.shown(T) for c in ctors)

        def pick(label: str, arity: int) -> _Ctor:
            hits = [c for c in ctors if label in c.spelled(T) and c.arity == arity]
            if not hits:
                named = [c for c in ctors if label in c.spelled(T)]
                if named:
                    raise PyProofError(f"{self.loc(p)}: constructor {label} takes "
                                       f"{named[0].arity} argument(s), the pattern has {arity}")
                raise PyProofError(f"{self.loc(p)}: {label!r} is not a constructor of {T}; "
                                   f"the constructors are: {avail}")
            return hits[0]

        def label_of(e: ast.expr) -> str:
            return ast.unparse(e)

        if isinstance(p, ast.MatchValue):
            if isinstance(p.value, ast.Constant):
                want = self.term(p.value)
                hits = [c for c in ctors if c.arity == 0 and c.head == want]
                if not hits:
                    hits = [c for c in ctors if c.arity == 0 and str(c.head) == str(want)]
                if not hits:
                    raise PyProofError(f"{self.loc(p)}: the literal {ast.unparse(p.value)} is "
                                       f"not a constructor of {T}; the constructors are: {avail}")
                return hits[0], []
            return pick(label_of(p.value), 0), []
        if isinstance(p, ast.MatchClass):
            if p.kwd_patterns:
                raise PyProofError(f"{self.loc(p)}: keyword patterns are not supported; "
                                   "write the constructor's arguments positionally")
            names = []
            for q in p.patterns:
                if not isinstance(q, ast.MatchAs) or q.pattern is not None:
                    raise PyProofError(f"{self.loc(q)}: only names may stand for a "
                                       "constructor's arguments (no nested patterns yet); "
                                       "match the argument again inside the case")
                names.append(q.name or "_")
            return pick(label_of(p.cls), len(names)), names
        if isinstance(p, ast.MatchSequence):
            if T != "list":
                raise PyProofError(f"{self.loc(p)}: sequence patterns are for lists; "
                                   f"write {T}'s constructors: {avail}")
            ps = p.patterns
            if not ps:
                return pick("nil", 0), []
            if (len(ps) == 2 and isinstance(ps[0], ast.MatchAs) and ps[0].pattern is None
                    and isinstance(ps[1], ast.MatchStar)):
                return pick("cons", 2), [ps[0].name or "_", ps[1].name or "_"]
            raise PyProofError(f"{self.loc(p)}: list patterns are `[]` and `[h, *t]`")
        if isinstance(p, ast.MatchAs):
            if p.pattern is None and p.name is None:
                raise PyProofError(f"{self.loc(p)}: `case _` is not supported: write a case for "
                                   f"every constructor: {avail}")
            hint = ""
            if p.name in {c.name.split("_", 1)[-1] for c in ctors if c.arity == 0}:
                hint = f"; for the constant write `{T}.{p.name}`"
            raise PyProofError(f"{self.loc(p)}: a bare name in a pattern is a Python capture "
                               f"(it would match anything), not a constructor{hint}. "
                               f"The constructors are: {avail}")
        raise PyProofError(f"{self.loc(p)}: unsupported pattern `{ast.unparse(p)}`; use "
                           f"constructor patterns such as {by_arity.get(1, ctors[0]).shown(T)}")

    def match_cases(self, st: ast.Match, facts: list[ProofTerm], assumed: list[Term],
                    goal: Term | None, nested: Any) -> ProofTerm:
        if goal is None:
            raise PyProofError(f"{self.loc(st)}: match needs the claim it proves: it must be "
                               "the last statement of the theorem's proof or of a case of an "
                               "enclosing match")
        subj = st.subject
        if not (isinstance(subj, ast.Name) and subj.id in self.vars):
            raise PyProofError(f"{self.loc(st)}: match is on a variable of the theorem, "
                               f"`match x:`; got `{ast.unparse(subj)}`")
        x = self.vars[subj.id]
        if subj.id in self.sorts_by_var:
            raise PyProofError(f"{self.loc(st)}: match on {subj.id!r}, a value of a sort with "
                               "a shape, is not supported yet")
        T = getattr(x.T, "name", str(x.T))
        try:
            rule = default_rule(x.T)
        except InductException as err:
            raise PyProofError(f"{self.loc(st)}: match on {subj.id!r}: {T} has no datatype "
                               f"case rule ({err})") from None
        calls = self.self_calls(st)
        ys: list[Var] = []
        if calls:
            if goal is not getattr(self, "theorem_goal", None) or self.match_index != 0:
                raise PyProofError(f"{self.loc(calls[0])}: a match with a self-call is an "
                                   "induction on the whole theorem, so it must be the first "
                                   "statement of the proof; for an induction inside a proof state "
                                   "a lemma, or use by(induct(x))")
            ys = self.varying_params(calls, subj.id)
        Hs = [a for a in assumed if a.occurs_var(x) or any(a.occurs_var(y) for y in ys)]
        motive = Implies(*Hs, goal) if Hs else goal
        if ys:
            motive = Forall(*ys, motive)
        As, _, Bs, _, _ = rule_shape(theory.get_theorem(rule).prop)
        if Bs:
            raise PyProofError(f"{self.loc(st)}: the rule {rule} has side conditions")
        ctors = [_Ctor(r, p) for r, p in zip(As, induct_cases(rule, x, motive))]
        chosen: dict[int, tuple[ast.match_case, list[str]]] = {}
        for case in st.cases:
            if case.guard is not None:
                raise PyProofError(f"{self.loc(case.pattern)}: guards (`if`) on a case are not "
                                   "supported")
            c, names = self._pattern(case.pattern, ctors, T, st)
            k = ctors.index(c)
            if k in chosen:
                raise PyProofError(f"{self.loc(case.pattern)}: the constructor "
                                   f"{c.shown(T)} has two cases")
            chosen[k] = (case, names)
        missing = [c.shown(T) for k, c in enumerate(ctors) if k not in chosen]
        if missing:
            raise PyProofError(f"{self.loc(st)}: match on {subj.id!r} has no case for "
                               f"{', '.join(missing)}")
        premises: list[ProofTerm] = []
        saved_x = self.vars.pop(subj.id)
        try:
            for k, c in enumerate(ctors):
                case, names = chosen[k]
                premises.append(self._case(case, c, names, x, Hs, facts, assumed, motive, T,
                                           ys, bool(calls)))
        finally:
            self.vars[subj.id] = saved_x
        pt = ProofTerm("induct", (rule, x, motive), premises)
        for y in ys:
            pt = pt.forall_elim(y)
        for h in Hs:
            pt = pt.implies_elim(ProofTerm.assume(h))
        if pt.prop != goal:
            raise PyProofError(f"{self.loc(st)}: the cases proved {pt.prop}, not {goal}")
        return pt

    def _case(self, case: ast.match_case, c: _Ctor, names: list[str], x: Var, Hs: list[Term],
              facts: list[ProofTerm], assumed: list[Term], motive: Term, T: str,
              ys: list[Var], inductive: bool) -> ProofTerm:
        body = c.prem
        xs: list[Var] = []
        used = {v for v in self.vars}
        for k in range(c.arity):
            raw = names[k] if names[k] != "_" else f"_{len(xs)}"
            nm = raw
            if nm in used and nm != "_":
                raise PyProofError(f"{self.loc(case.pattern)}: the name {nm!r} is already a "
                                   "variable here; pick a fresh one")
            v = Var(nm, body.arg.var_T)
            xs.append(v)
            used.add(nm)
            body = body.arg.subst_bound(v)
        ih = []
        for _ in range(c.hyps):
            ih.append(body.arg1)
            body = body.arg
        # body is Hs[pat] ==> goal[pat]; the pattern itself is read off the rule
        raw_body = c.raw
        for v in xs:
            raw_body = raw_body.arg.subst_bound(v)
        pat = raw_body.strip_implies()[1].arg
        for y in ys:
            body = body.arg.subst_bound(y)
        hs_pat: list[Term] = []
        for _ in Hs:
            hs_pat.append(body.arg1)
            body = body.arg
        goal_pat = body
        inst = Inst()
        inst.var_inst = {x.name: pat}
        back = conv = None  # nat: inside a case `Suc m` is written `m + 1`, as in the source
        if T == "nat" and c.name == "Suc" and theory.thy.has_theorem("add_1_right"):
            conv = top_conv(try_conv(rewr_conv("add_1_right", sym=True)))
            back = conv.get_proof_term(goal_pat)
            orig_hs = hs_pat
            hs_pat = [conv.get_proof_term(h).rhs for h in hs_pat]
            goal_pat = back.rhs

        def move(f: ProofTerm) -> ProofTerm:  # a fact, now about the pattern
            g = f.substitution(inst)
            return g.on_prop(conv) if conv is not None else g
        local = [move(f) for f in facts]
        saved_ih = self.ih_ctx
        self.ih_ctx = {"x": x, "ih": ih, "ys": ys, "Hs": Hs, "xs": xs, "T": T,
                       "motive": motive} if inductive else None
        saved_names = self.names
        self.names = {n: move(f) for n, f in self.names.items()}
        saved = {v.name: self.vars.get(v.name) for v in xs}
        self.vars.update({v.name: v for v in xs})
        try:
            new_assumed = [a for a in assumed if a not in Hs] + hs_pat
            concl, scope = self.block(case.body, local, new_assumed, goal=goal_pat)
        finally:
            self.ih_ctx = saved_ih
            self.names = saved_names
            for name, old in saved.items():
                if old is None:
                    del self.vars[name]
                else:
                    self.vars[name] = old
        if concl is not None and conv is not None:
            concl = concl.on_prop(conv)  # a claim written with Suc is accepted as well
        if concl is not None and concl.prop != goal_pat and concl.prop.get_stvars():
            try:  # a polymorphic constant (`nil`) left unfixed by the claim: take the case's type
                m = matcher.first_order_match(concl.prop, goal_pat)
                concl = concl.subst_type(m.tyinst)
            except Exception:  # not an instance: reported below
                pass
        if concl is not None and concl.prop != goal_pat:
            closed, _ = self.intro(goal_pat, scope)
            if closed is not None:
                concl = closed
        if concl is None or concl.prop != goal_pat:
            got = "nothing" if concl is None else str(concl.prop)
            raise PyProofError(f"{self.loc(case.pattern)}: the case {c.shown(T)} ends with {got}"
                               f", but it has to establish {goal_pat}")
        pt = concl
        if back is not None:  # restore `Suc m` in the claim and the hypotheses
            pt = back.symmetric().equal_elim(pt)
            hs_pat = [h0 for h0 in orig_hs]
        for h in reversed(hs_pat):
            pt = pt.implies_intr(h)
        for y in reversed(ys):
            pt = pt.forall_intr(y)
        for h in reversed(ih):
            pt = pt.implies_intr(h)
        for v in reversed(xs):
            pt = pt.forall_intr(v)
        if pt.prop != c.prem:
            raise PyProofError(f"{self.loc(case.pattern)}: the case {c.shown(T)} proved "
                               f"{pt.prop}, expected {c.prem}")
        return pt

    # -- self-calls: the induction hypothesis --------------------------------------------
    def is_self_call(self, e: ast.expr) -> bool:
        return (isinstance(e, ast.Call) and isinstance(e.func, ast.Name)
                and e.func.id == self.name)

    def self_calls(self, st: ast.stmt) -> list[ast.Call]:
        return [n for n in ast.walk(st) if self.is_self_call(n)]  # type: ignore[misc]

    def call_args(self, call: ast.Call) -> dict[str, ast.expr]:
        """The arguments of a self-call by parameter name (positional or keyword)."""
        params = [a.arg for a in self.tree.args.args]
        if len(call.args) > len(params):
            raise PyProofError(f"{self.loc(call)}: {self.name} takes {len(params)} argument(s) "
                               f"({', '.join(params)}), the call has {len(call.args)}")
        out = dict(zip(params, call.args))
        for kw in call.keywords:
            if kw.arg not in params:
                raise PyProofError(f"{self.loc(call)}: {self.name} has no parameter {kw.arg!r}; "
                                   f"its parameters are {', '.join(params)}")
            if kw.arg in out:
                raise PyProofError(f"{self.loc(call)}: parameter {kw.arg!r} given twice")
            out[kw.arg] = kw.value
        return out

    def varying_params(self, calls: list[ast.Call], matched: str) -> list[Var]:
        """The parameters (other than the matched one) that some self-call changes: the
        induction is generalised over them."""
        varies: set[str] = set()
        for call in calls:
            for name, e in self.call_args(call).items():
                if name != matched and not (isinstance(e, ast.Name) and e.id == name):
                    varies.add(name)
        return [self.vars[a.arg] for a in self.tree.args.args if a.arg in varies]

    def self_fact(self, call: ast.Call, facts: list[ProofTerm]) -> ProofTerm:
        """The induction hypothesis at the call's arguments, its premises discharged from
        the facts in scope."""
        ctx = self.ih_ctx
        forms = ("a self-call is accepted in two forms: on a variable bound by a `match` "
                 "pattern (structural induction), or after `decreasing(measure)`")
        if ctx is None:
            raise PyProofError(f"{self.loc(call)}: {self.name}(...) cannot be called here; "
                               f"{forms}")
        args = self.call_args(call)
        x: Var = ctx["x"]
        if x.name not in args:
            raise PyProofError(f"{self.loc(call)}: the call must give the matched argument "
                               f"{x.name!r}")
        arg = args[x.name]
        rec = [v for v in ctx["xs"] if isinstance(arg, ast.Name) and arg.id == v.name]
        ih_terms = [h for v in rec for h in ctx["ih"] if h.occurs_var(v)]
        if not (rec and ih_terms):
            raise PyProofError(f"{self.loc(call)}: {self.name}({ast.unparse(arg)}, ...) is not "
                               "on a recursive argument bound by the pattern of this case; "
                               f"{forms}")
        ih = ih_terms[0]
        body = ih
        pt = ProofTerm.assume(ih)
        for y in ctx["ys"]:
            e = args.get(y.name)
            a = self.term(e) if e is not None else y
            pt = pt.forall_elim(a)
        shown = pt.prop
        scope = list(facts)
        for _ in ctx["Hs"]:
            prem = pt.prop.arg1
            got = self.discharge(prem, scope, DEPTH, [])
            if got is None:
                raise PyProofError(f"{self.loc(call)}: the induction hypothesis\n    {shown}\n"
                                   f"  needs {prem}, which is not provable from the facts in "
                                   f"scope (the motive is {ctx['motive']})")
            pt = pt.implies_elim(got)
        del body
        return pt
