"""Reading Python source as HolPy terms and types."""

from __future__ import annotations

import ast

from holpy.kernel import theory
from holpy.kernel.term import (And, Const, Eq, Exists, Forall, Implies, Not, Or, Term, Var, false,
                               less, less_eq, true)
from holpy.kernel.type import BoolType, NatType, TFun, TVar, TyInst, Type
from holpy.syntax import parser
from holpy.logic.pyproof.classes import (SortInst, defining_sorts, find_method, mro, pattern,
                                         msg_missing_invariant, msg_shape_mismatch,
                                         msg_undefined, stub_return, stubs)
from holpy.logic.pyproof.errors import PyProofError
from holpy.logic.pyproof.registries import DOMAINS, Domain, _REL


_DUNDER: dict[type, str] = {
    ast.Add: "__add__", ast.Sub: "__sub__", ast.Mult: "__mul__", ast.MatMult: "__matmul__",
    ast.BitOr: "__or__", ast.BitAnd: "__and__",
}


_ARITH: dict[type, str] = {ast.Add: "plus", ast.Sub: "minus", ast.Mult: "times"}


class _Terms:
    """Term and type reading; state (``vars``, ``tyvars``, ``tree``, ``filename``) is set by
    the compiler that mixes this in."""

    def loc(self, node: ast.AST | None) -> str:
        return f"{self.filename}:{getattr(node, 'lineno', '?')}"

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
        """Type of a parameter (twice: the second is what the parser's context wants).
        A sort annotation such as ``Seq[n]`` gives the sort's HolPy type; its shape
        expressions are read later, in :meth:`declare_sorts`."""
        cls, shape = pattern(ann)
        if cls is not None:
            if len(shape) != len(cls.params):
                raise PyProofError(f"{self.loc(ann)}: {cls.__name__} has shape parameters "
                                   f"{cls.params or '()'} but {len(shape)} were given")
            self.param_sorts[arg] = (cls, shape)
            T = parser.parse_type(cls.holpy_type)
            return T, T
        T = self.ann_type(ann, arg)
        return T, T

    def declare_sorts(self) -> None:
        """Read the shape expressions of sort-typed parameters (variables are declared)."""
        for arg, (cls, shape) in self.param_sorts.items():
            self.sorts_by_var[arg] = SortInst(cls, tuple(self.term(x) for x in shape))

    # -- constants, sorts and operators -----------------------------------------------
    def const_app(self, e: ast.expr, name: str, args: list[Term]) -> Term:
        """Apply the HolPy constant ``name``, instantiating its type variables."""
        if not theory.thy.has_term_sig(name):
            raise PyProofError(f"{self.loc(e)}: unknown function or constant {name!r}")
        sig = theory.thy.get_term_sig(name, stvar=True)
        tyinst = TyInst()
        T = sig
        for a in args:
            if not T.is_fun():
                raise PyProofError(f"{self.loc(e)}: {name} takes fewer arguments")
            try:
                T.domain_type().match_incr(a.get_type(), tyinst)
            except Exception:
                raise PyProofError(f"{self.loc(e)}: argument `{a}` has type {a.get_type()}, "
                                   f"{name} expects {T.domain_type()}") from None
            T = T.range_type()
        c = Const(name, sig.subst(tyinst))
        return c(*args) if args else c

    def sort_of(self, e: ast.expr) -> SortInst | None:
        """Sort of an already-read expression (variables and operator results)."""
        if isinstance(e, ast.Name):
            return self.sorts_by_var.get(e.id)
        return self._sorts.get(id(e))

    def has_sorted(self, e: ast.expr) -> bool:
        return any(isinstance(n, ast.Name) and n.id in self.sorts_by_var for n in ast.walk(e))

    def eval_in(self, env: dict[str, Term], sorts: dict[str, SortInst], e: ast.expr) -> Term:
        """Read ``e`` with only ``env`` in scope (stubs are hygienic)."""
        saved = self.vars, self.sorts_by_var
        self.vars, self.sorts_by_var = dict(env), dict(sorts)
        try:
            return self.term(e)
        finally:
            self.vars, self.sorts_by_var = saved

    def invariants_of(self, cls: type, term: Term, shape: tuple[Term, ...]
                      ) -> list[tuple[type, Term]]:
        """Invariants of ``cls`` and its base sorts (base first) for the value ``term``."""
        out = []
        for c in mro(cls):
            stub = stubs(c).get("invariant")
            if stub is None:
                continue
            _, exprs = pattern(stub.args.args[0].annotation)
            env = {"self": term}
            env.update({x.id: t for x, t in zip(exprs, shape) if isinstance(x, ast.Name)})
            out.append((c, self.eval_in(env, {}, stub_return(stub))))
        return out

    def dispatch(self, e: ast.expr, recv: ast.expr, op: str, args: list[ast.expr]) -> Term:
        """Operator or method call ``recv.op(*args)`` through the receiver's sort."""
        shown = ast.unparse(e)
        operands = [(recv, self.term(recv))] + [(a, self.term(a)) for a in args]
        sorts = [self.sort_of(x) for x, _ in operands]
        rs = sorts[0]
        found = find_method(rs.cls, op) if rs is not None else None
        if found is None:
            raise PyProofError(f"{self.loc(e)}: " + msg_undefined(
                shown, op, str(rs) if rs else f"`{ast.unparse(recv)}` (no sort)",
                defining_sorts(op)))
        definer, stub = found
        params = stub.args.args
        if len(params) != len(operands):
            raise PyProofError(f"{self.loc(e)}: `{op}` of {definer.__name__} takes "
                               f"{len(params) - 1} argument(s), got {len(args)}")
        env: dict[str, Term] = {}  # shape names -> shapes, then parameter names -> operands
        for p, (x, t), s_ in zip(params, operands, sorts):
            pcls, shape_pat = pattern(p.annotation)
            if pcls is None:
                continue
            if s_ is None:
                raise PyProofError(f"{self.loc(e)}: `{ast.unparse(x)}` has no sort; "
                                   f"`{op}` expects {pcls.__name__}")
            if not issubclass(s_.cls, pcls):
                if issubclass(pcls, s_.cls):
                    self.need_invariants(e, shown, x, t, s_, pcls)
                else:
                    raise PyProofError(f"{self.loc(e)}: " + msg_shape_mismatch(
                        shown, [(ast.unparse(x), str(s_))], f"{pcls.__name__}[...]"))
            for pe, got in zip(shape_pat, s_.shape):
                if not isinstance(pe, ast.Name):
                    raise PyProofError(f"{self.loc(pe)}: parameter shapes must be names")
                if pe.id in env and env[pe.id] != got:
                    want = SortInst(pcls, tuple(env.get(q.id, q) for q in shape_pat))  # type: ignore[arg-type]
                    raise PyProofError(f"{self.loc(e)}: " + msg_shape_mismatch(
                        shown, [(ast.unparse(o), str(so)) for (o, _), so in zip(operands, sorts)
                                if so is not None], str(want)))
                env[pe.id] = got
        pvals = {p.arg: t for p, (_, t) in zip(params, operands)}
        psorts = {p.arg: s_ for p, s_ in zip(params, sorts) if s_ is not None}
        result = self.eval_in({**env, **pvals}, psorts, stub_return(stub))
        rcls, rshape = pattern(stub.returns)
        self._sorts[id(e)] = (SortInst(rcls, tuple(self.eval_in({**env, **pvals}, psorts, x)
                                                   for x in rshape)) if rcls else None)
        return result

    def need_invariants(self, e: ast.expr, shown: str, x: ast.expr, t: Term, s_: SortInst,
                        pcls: type) -> None:
        """The operand's sort is a base of the one required: its invariants must be facts."""
        have = set(mro(s_.cls))
        for c, inv in self.invariants_of(pcls, t, s_.shape):
            if c in have:
                continue
            if not any(f.prop == inv for f in self.scope_facts):
                raise PyProofError(f"{self.loc(e)}: " + msg_missing_invariant(
                    shown, f"`{ast.unparse(x)}` ({s_})", c.__name__, str(inv),
                    [str(f.prop) for f in self.scope_facts]))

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
            if e.id not in self.vars and theory.thy.has_term_sig(e.id):
                return self.const_app(e, e.id, [])
            if e.id not in self.vars:
                raise PyProofError(
                    f"{self.loc(e)}: unknown variable {e.id!r}; "
                    f"declared: {', '.join(self.vars) or '(none)'}")
            return self.vars[e.id]
        if isinstance(e, ast.Constant) and isinstance(e.value, bool):
            return true if e.value else false
        if isinstance(e, ast.BinOp) and self.has_sorted(e) and type(e.op) in _DUNDER:
            lt, rt = self.term(e.left), self.term(e.right)
            if self.sort_of(e.left) is None and self.sort_of(e.right) is None:
                # sorted names only inside, e.g. `length(xs) + length(ys)`: plain arithmetic
                if type(e.op) in _ARITH:
                    return self.const_app(e, _ARITH[type(e.op)], [lt, rt])
            else:
                return self.dispatch(e, e.left, _DUNDER[type(e.op)], [e.right])
        if (isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.Invert) and self.has_sorted(e)
                and (self.term(e.operand) is not None) and self.sort_of(e.operand) is not None):
            return self.dispatch(e, e.operand, "__invert__", [])
        if (isinstance(e, ast.Call) and isinstance(e.func, ast.Attribute)
                and self.has_sorted(e.func.value)):
            return self.dispatch(e, e.func.value, e.func.attr, list(e.args))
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
        if (isinstance(e, ast.Call) and isinstance(e.func, ast.Name)
                and e.func.id not in self.vars and theory.thy.has_term_sig(e.func.id)):
            return self.const_app(e, e.func.id, [self.term(a) for a in e.args])
        if isinstance(e, ast.Constant) and isinstance(e.value, int):
            return parser.parse_term(f"({e.value}::nat)")
        if isinstance(e, ast.BinOp):
            # Arithmetic: delegate to HolPy's parser, with the declared variables in scope.
            try:
                return parser.parse_term(ast.unparse(e))
            except Exception as err:
                raise PyProofError(f"{self.loc(e)}: cannot parse arithmetic "
                                   f"`{ast.unparse(e)}`: {err}") from None
        raise PyProofError(f"{self.loc(e)}: cannot read `{ast.unparse(e)}` as a term "
                           "(supported: | & ~ == implies(a, b) True False, nat arithmetic, "
                           "variables)")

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
