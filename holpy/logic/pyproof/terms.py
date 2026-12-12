"""Reading Python source as HolPy terms and types."""

from __future__ import annotations

import ast

from holpy.kernel.term import (And, Eq, Exists, Forall, Implies, Not, Or, Term, Var, false,
                               less, less_eq, true)
from holpy.kernel.type import BoolType, NatType, TFun, TVar, Type
from holpy.syntax import parser
from holpy.logic.pyproof.errors import PyProofError
from holpy.logic.pyproof.registries import DOMAINS, Domain, _REL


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
