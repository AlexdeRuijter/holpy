"""Reading Python source as HolPy terms and types."""

from __future__ import annotations

import ast
import contextlib
import difflib
import io
import keyword
import re
from typing import TypeVar

from typing import Any

from holpy.kernel import theory
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.kernel.term import (And, Const, Eq, Exists, Forall, Implies, Lambda, Not, Or, Term, Var, false,
                               less, less_eq, true, TermException, TypeCheckException)
from holpy.kernel.thm import InvalidDerivationException
from holpy.kernel.type import (BoolType, NatType, TFun, TVar, TyInst, Type, TypeException,
                              TypeMatchException)
from holpy.syntax import parser
from holpy.pyproof.classes import (SortInst, defining_sorts, find_method, is_type_arg, mro,
                                         pattern, type_arg,
                                         msg_missing_invariant, msg_shape_mismatch,
                                         function_stub, msg_undefined, stub_namespace, stub_return,
                                         stubs)
from holpy.pyproof import casts
from holpy.pyproof.errors import PyProofError
from holpy.pyproof.eventually import build as ev_build
from holpy.pyproof.carriers import _Carriers
from holpy.pyproof.limits import _Limits
from holpy.pyproof.locals import _Locals
from holpy.pyproof.sets import _Sets, elem_type, is_open_empty, set_type
from holpy.pyproof.registries import (AGGREGATES, DOMAINS, UNARY, UNITS, Domain, _REL)


def keyword_const(name: str) -> str:
    """The HolPy constant that ``name`` stands for: a constant whose name is a Python keyword
    (``from``) is written with a trailing underscore (``from_``), as PEP 8 suggests."""
    if (name.endswith("_") and keyword.iskeyword(name[:-1]) and theory.thy is not None
            and not theory.thy.has_term_sig(name) and theory.thy.has_term_sig(name[:-1])):
        return name[:-1]
    return name


_DUNDER: dict[type, str] = {
    ast.Add: "__add__", ast.Sub: "__sub__", ast.Mult: "__mul__", ast.MatMult: "__matmul__",
    ast.BitOr: "__or__", ast.BitAnd: "__and__",
}


_ARITH: dict[type, str] = {ast.Add: "plus", ast.Sub: "minus", ast.Mult: "times"}

#: Python operators with no counterpart in terms: their symbol and how to write the term.
_NO_OPERATOR: dict[type, tuple[str, str]] = {
    ast.Pow: ("**", "write a power as `power(x, n)`"),
    ast.FloorDiv: ("//", "write integer division as `nat_divide(a, b)`"),
    ast.Mod: ("%", "write the remainder as `nat_modulus(a, b)`"),
    ast.LShift: ("<<", "it has no meaning in terms"),
    ast.RShift: (">>", "it has no meaning in terms"),
}

_CMP: dict[type, str] = {ast.Lt: "__lt__", ast.LtE: "__le__", ast.Gt: "__gt__",
                         ast.GtE: "__ge__"}

#: An operand already read: its source expression, its term and its sort (if it has one).
Operand = tuple[ast.expr, Term, "SortInst | None"]


def _reflected(op: str) -> str:
    return "__r" + op[2:]


_OPSYM = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">",
          ast.GtE: ">=", ast.In: "in", ast.NotIn: "not in", ast.Is: "is", ast.IsNot: "is not"}


class _Terms(_Sets, _Carriers, _Limits, _Locals):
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
            return self.named_type(ann)
        if (isinstance(ann, ast.Subscript) and isinstance(ann.value, ast.Name)
                and ann.value.id == "Set" and not isinstance(ann.slice, ast.Tuple)):
            return set_type(self.ann_type(ann.slice, arg))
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

    def named_type(self, ann: ast.Name) -> Type:
        """A bare annotation name: a module-level ``TypeVar`` of the namespace, else a type
        constructor of the loaded theory (``real``, ``int``, ``ereal``, ...); never an
        implicit type variable."""
        name = ann.id
        ns = self.namespace or {}
        if isinstance(ns.get(name), TypeVar):
            self.tyvars.add(name)
            return TVar(name)
        sigs = theory.thy.get_data("type_sig")
        if name in sigs and sigs[name] == 0:
            return parser.parse_type(name)
        known = [n for n, k in sigs.items() if k == 0]
        known += [n for n, v in ns.items() if isinstance(v, TypeVar)]
        near = difflib.get_close_matches(name, known, n=4)
        raise PyProofError(f"{self.loc(ann)}: unknown type {name!r}; a type variable needs "
                           f"`{name} = TypeVar(\"{name}\")` at module level"
                           + (f"; nearest: {', '.join(near)}" if near else ""))

    def type_of(self, ann: ast.expr | None, arg: str) -> tuple[Type, Type]:
        """Type of a parameter (twice: the second is what the parser's context wants).
        A sort annotation such as ``Seq[n]`` gives the sort's HolPy type; its shape
        expressions are read later, in :meth:`declare_sorts`."""
        cls, shape = pattern(ann, self.namespace)
        if cls is not None:
            if len(shape) != len(cls.params):
                raise PyProofError(f"{self.loc(ann)}: {cls.__name__} has shape parameters "
                                   f"{cls.params or '()'} but {len(shape)} were given")
            self.param_sorts[arg] = (cls, shape)
            T = parser.parse_type(cls.holpy_type)
            tys = {n: self.ann_type(x, arg) for n, x in zip(cls.params, shape)
                   if n in cls.type_params}
            if tys:
                T = T.convert_stvar().subst(**tys)
            return T, T
        T = self.ann_type(ann, arg)
        return T, T

    def declare_sorts(self) -> None:
        """Read the shape expressions of sort-typed parameters (variables are declared)."""
        for arg, (cls, shape) in self.param_sorts.items():
            self.sorts_by_var[arg] = SortInst(cls, tuple(
                type_arg(self.ann_type(x, arg)) if n in cls.type_params else self.term(x)
                for n, x in zip(cls.params, shape)))

    # -- constants, sorts and operators -----------------------------------------------
    def const_app(self, e: ast.expr, name: str, args: list[Term]) -> Term:
        """Apply the HolPy constant ``name``, instantiating its type variables."""
        if not theory.thy.has_term_sig(name):
            thy = getattr(self, "theory_name", None)
            raise PyProofError(f"{self.loc(e)}: `{ast.unparse(e)}` needs the constant "
                               f"`{name}`, which "
                               + (f"theory {thy!r}" if thy else "the theory")
                               + " does not define; state the theorem in a theory that has it")
        sig = theory.thy.get_term_sig(name, stvar=True)
        tyinst = TyInst()
        doms: list[Type] = []
        T = sig
        for _ in args:
            if not T.is_fun():
                raise PyProofError(f"{self.loc(e)}: {name} takes fewer arguments")
            doms.append(T.domain_type())
            T = T.range_type()
        args = list(args)
        # arguments of a determined type first; a polymorphic one (`plus`) then takes the
        # type the others fix, e.g. IdemSemiring_le(ereal_max, plus, ...)
        order = sorted(range(len(args)), key=lambda k: bool(args[k].get_type().get_stvars()))
        for k in order:
            a = args[k]
            if a.get_type().get_stvars():
                try:
                    a = a.subst_type(a.get_type().match(doms[k].subst(tyinst)))
                except Exception:
                    pass
                args[k] = a
            try:
                doms[k].match_incr(a.get_type(), tyinst)
            except Exception:
                raise PyProofError(f"{self.loc(e)}: argument `{a}` has type {a.get_type()}, "
                                   f"{name} expects {doms[k]}") from None
        c = Const(name, sig.subst(tyinst))
        return c(*args) if args else c

    def shapes_equal(self, a: Term, b: Term) -> bool:
        """Equal shape terms: syntactically, else by ``nat_norm`` (a kernel-checked ring
        normaliser), so that ``m + n`` and ``n + m`` agree."""
        if a == b:
            return True
        if a.get_type() != NatType:
            return False
        try:
            pt = ProofTerm("nat_norm", args=Eq(a, b))
            pt.check(rpt=ProofReport())
            return pt.prop == Eq(a, b)
        except Exception:
            return False

    def eval_in(self, env: dict[str, Term], sorts: dict[str, SortInst], e: ast.expr) -> Term:
        """Read ``e`` with only ``env`` in scope (stubs are hygienic)."""
        saved = self.vars, self.sorts_by_var, self.locals
        self.vars, self.sorts_by_var, self.locals = dict(env), dict(sorts), {}
        try:
            return self.term(e)
        finally:
            self.vars, self.sorts_by_var, self.locals = saved

    def invariants_of(self, cls: type, term: Term, shape: tuple[Term, ...]
                      ) -> list[tuple[type, Term]]:
        """Invariants of ``cls`` and its base sorts (base first) for the value ``term``.

        A sort states one with ``invariant(self)`` or several as ``invariant_<name>(self)``.
        """
        out = []
        for c in mro(cls):
            for name, stub in stubs(c).items():
                if name != "invariant" and not name.startswith("invariant_"):
                    continue
                _, exprs = pattern(stub.args.args[0].annotation, stub_namespace(c))
                env = {"self": term}
                env.update({x.id: t for x, t in zip(exprs, shape) if isinstance(x, ast.Name)})
                out.append((c, self.eval_in(env, {}, stub_return(stub))))
        return out

    def dispatch(self, e: ast.expr, op: str, operands: list[Operand],
                 func: tuple[ast.FunctionDef, dict[str, Any]] | None = None
                 ) -> tuple[Term, SortInst | None]:
        """Operator or method ``op`` through the sort of the first operand (the receiver),
        or a declared function (``func``: its stub and namespace) on all operands."""
        shown = ast.unparse(e)
        recv = operands[0]
        sorts = [s_ for _, _, s_ in operands]
        rs = sorts[0]
        if func is not None:
            stub, ns = func
            owner = "function"
        else:
            found = find_method(rs.cls, op) if rs is not None else None
            if found is None:
                raise PyProofError(f"{self.loc(e)}: " + msg_undefined(
                    shown, op, str(rs) if rs else f"`{ast.unparse(recv[0])}` (no sort)",
                    defining_sorts(op)))
            definer, stub = found
            ns = stub_namespace(definer)
            owner = definer.__name__
        params = stub.args.args
        if len(params) != len(operands):
            extra = 0 if func is not None else 1
            raise PyProofError(f"{self.loc(e)}: `{op}` of {owner} takes "
                               f"{len(params) - extra} argument(s), got "
                               f"{len(operands) - extra}")
        env: dict[str, Term] = {}  # shape names -> shapes, then parameter names -> operands
        for p, (x, t, s_) in zip(params, operands):
            pcls, shape_pat = pattern(p.annotation, ns)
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
                if pe.id in env and not self.shapes_equal(env[pe.id], got):
                    want = SortInst(pcls, tuple(env.get(q.id, q) for q in shape_pat))  # type: ignore[arg-type]
                    raise PyProofError(f"{self.loc(e)}: " + msg_shape_mismatch(
                        shown, [(ast.unparse(o), str(so)) for o, _, so in operands
                                if so is not None], str(want),
                        f"{env[pe.id]} and {got} are not equal by normalisation"))
                env.setdefault(pe.id, got)
        pvals = {p.arg: t for p, (_, t, _) in zip(params, operands)}
        psorts = {p.arg: s_ for p, s_ in zip(params, sorts) if s_ is not None}
        scope = {**env, **pvals}
        if func is not None:
            self.expanding.add(op)  # the body names the HolPy constant of the same name
        try:
            result = self.eval_in(scope, psorts, stub_return(stub))
        finally:
            self.expanding.discard(op)
        rcls, rshape = pattern(stub.returns, ns)
        rsort = SortInst(rcls, tuple(self.eval_in(scope, psorts, x) for x in rshape)) \
            if rcls else None
        return result, rsort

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
        if (isinstance(e, ast.Name) and e.id in self.vars
                and is_type_arg(self.vars[e.id])):  # `for x in X`, X a sort's type argument
            return Domain(self.vars[e.id].get_type())
        if isinstance(e, ast.Name) and e.id in self.tyvars:  # `for x in T`, T a type variable
            return Domain(TVar(e.id))
        if (isinstance(e, ast.Name) and e.id not in self.vars
                and theory.thy.get_data("type_sig").get(e.id) == 0):  # `for b in real`
            return Domain(parser.parse_type(e.id))
        if (isinstance(e, ast.Subscript) and isinstance(e.value, ast.Name)
                and e.value.id in ("Fn", "Pred", "Set") and e.value.id not in self.vars):
            return Domain(self.ann_type(e, ast.unparse(e)))  # `for g in Fn[nat, real]`
        if not (isinstance(e, ast.Call) and isinstance(e.func, ast.Name) and e.func.id in DOMAINS):
            try:
                S = self.term(e)
            except PyProofError:
                S = None
            T = elem_type(S.get_type()) if S is not None else None
            if T is not None:  # `for x in S`, S a set
                return Domain(T, lambda x, S=S: self.const_app(e, "member", [x, S]), S)
        raise PyProofError(f"{self.loc(e)}: unknown iteration domain `{ast.unparse(e)}`; "
                           f"known: {', '.join(sorted(DOMAINS))}, a type such as "
                           "`Fn[nat, real]` or `Set[real]`, and sets")

    def variable(self, node: ast.AST, name: str, T: Type) -> Var:
        """The variable ``name`` that the source introduces at ``node``. A constant's name is
        refused: the stored proof would be read back with the constant in its place."""
        if theory.thy.has_term_sig(name):
            what = "the numeral" if name in ("zero", "one") else "a constant of the theory"
            raise PyProofError(f"{self.loc(node)}: `{name}` cannot be the name of a variable: it "
                               f"is {what}, so the stored proof would not mean the same; use "
                               f"another name, such as `{name[0]}` or `{name}0`")
        return Var(name, T)

    def fix(self, target: ast.expr, dom: ast.expr) -> tuple[Var, Term | None]:
        """Fresh variable for ``for target in dom`` and the hypothesis its domain imposes."""
        if not isinstance(target, ast.Name):
            raise PyProofError(f"{self.loc(target)}: `for` needs a single variable name")
        d = self.domain(dom)
        x = self.variable(target, target.id, d.var_type)
        return x, (d.bound(x) if d.bound else None)

    def fix_many(self, target: ast.expr, dom: ast.expr) -> tuple[list[Var], list[Term]]:
        """Variables and conditions of ``for target in dom``. ``for i, j in product(D, E)``
        (``itertools.product``) fixes several at once: the flat form ``∀i j. i∈D ⟶ j∈E ⟶ P``;
        nested ``for`` loops mean the nested form."""
        is_product = isinstance(dom, ast.Call) and (
            (isinstance(dom.func, ast.Name) and dom.func.id == "product")
            or (isinstance(dom.func, ast.Attribute) and dom.func.attr == "product"))
        if not is_product:
            x, bound = self.fix(target, dom)
            return [x], ([bound] if bound is not None else [])
        assert isinstance(dom, ast.Call)
        if not (isinstance(target, ast.Tuple) and len(target.elts) == len(dom.args)):
            raise PyProofError(f"{self.loc(target)}: product(...) with {len(dom.args)} "
                               "domains needs a tuple of that many variables: "
                               "`for i, j in product(D, E)`")
        xs, bounds = [], []
        for tg, d in zip(target.elts, dom.args):
            x, bound = self.fix(tg, d)
            xs.append(x)
            if bound is not None:
                bounds.append(bound)
        return xs, bounds

    def check_literals(self, e: ast.expr, l: Operand, r: Operand) -> None:
        """An integer literal next to a value of a type with a registered unit is an error."""
        for lit, other in ((l, r), (r, l)):
            if (isinstance(lit[0], ast.Constant) and isinstance(lit[0].value, int)
                    and not isinstance(lit[0].value, bool)):
                T = str(other[1].get_type())
                if T in UNITS and lit[1].get_type() != other[1].get_type():
                    name, term = UNITS[T]
                    raise PyProofError(
                        f"{self.loc(e)}: the literal {lit[0].value} next to a {T} value in "
                        f"`{ast.unparse(e)}` is ambiguous: it reads as a number, but the unit "
                        f"of {T} is written `{name}` ({term}); there are no integer literals "
                        f"on {T}")

    @staticmethod
    def is_lit(e: ast.expr) -> bool:
        return (isinstance(e, ast.Constant) and isinstance(e.value, int)
                and not isinstance(e.value, bool))

    @classmethod
    def is_lit_expr(cls, e: ast.expr) -> bool:
        """An integer literal, or arithmetic on literals only (``1 + 1``, ``-2``)."""
        if isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.USub):
            return cls.is_lit_expr(e.operand)
        if isinstance(e, ast.BinOp) and type(e.op) in _ARITH:
            return cls.is_lit_expr(e.left) and cls.is_lit_expr(e.right)
        return cls.is_lit(e)

    @classmethod
    def is_numeral_expr(cls, e: ast.expr) -> bool:
        """Arithmetic on integer literals, division included (``1/2``, ``-3/4``): left to
        HolPy's parser, which types it from the context."""
        if isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.USub):
            return cls.is_numeral_expr(e.operand)
        if isinstance(e, ast.BinOp) and (type(e.op) in _ARITH or isinstance(e.op, ast.Div)):
            return cls.is_numeral_expr(e.left) and cls.is_numeral_expr(e.right)
        return cls.is_lit(e)

    def lit_at(self, e: ast.expr, T: Type) -> Term | None:
        """Read the literal expression ``e`` with its numerals of type ``T``, or None if
        ``T`` has no such numerals or operators."""
        if T == NatType or T.is_fun() or T.get_stvars():
            return None
        saved = getattr(self, "lit_type", None)
        self.lit_type = T
        try:
            t = self.term(e)  # type: ignore[attr-defined]
        except Exception:
            return None
        finally:
            self.lit_type = saved
        return t if t.get_type() == T else None

    def retype(self, l: Operand, r: Operand) -> tuple[Operand, Operand]:
        """An integer literal takes the type of the term it is combined or compared with;
        an open ``set()`` takes the set type of its neighbour."""
        l, r = self.retype_sets(l, r)
        for i, (a, b) in enumerate(((l, r), (r, l))):  # a polymorphic constant (`one`)
            ta, tb = a[1].get_type(), b[1].get_type()
            if a[2] is None and b[2] is None and ta.get_stvars() and not tb.get_stvars():
                try:
                    a = (a[0], a[1].subst_type(ta.match(tb)), a[2])
                except Exception:
                    continue
                return (a, r) if i == 0 else (l, a)
        for i, (a, b) in enumerate(((l, r), (r, l))):
            if (any(self.is_lit(c) for c in ast.walk(a[0])) and a[2] is None
                    and b[2] is None and a[1].get_type() != b[1].get_type()):
                t = self.lit_at(a[0], b[1].get_type())  # `a <= of_nat(m) - 1`, a: real
                if t is None:
                    continue
                a = (a[0], t, a[2])
                return (a, r) if i == 0 else (l, a)
        for i, (a, b) in enumerate(((l, r), (r, l))):  # `x <= m` (x: real, m: nat): cast m
            if a[2] is None and b[2] is None and casts.can_cast(a[1].get_type(),
                                                                b[1].get_type()):
                t = self.coerced(a[0], b[1].get_type())
                if t is not None:
                    a = (a[0], t, a[2])
                    return (a, r) if i == 0 else (l, a)
        return l, r

    def aggregate(self, e: ast.Call, name: str) -> Term | None:
        """``max(f for k in range(n))`` through :data:`AGGREGATES`."""
        gen = e.args[0]
        assert isinstance(gen, ast.GeneratorExp)
        if len(gen.generators) != 1:
            return None
        g = gen.generators[0]
        dom = g.iter
        head = dom.func.id if isinstance(dom, ast.Call) and isinstance(dom.func, ast.Name) \
            else None
        if head is None or not any(k[:2] == (name, head) for k in AGGREGATES):
            return self.set_aggregate(e, name, gen)  # `sup(f(x) for x in S)`, S a set
        if g.ifs:
            return None
        if head is None or not isinstance(g.target, ast.Name) or len(dom.args) != 1:  # type: ignore[attr-defined]
            return None
        x = self.variable(g.target, g.target.id, NatType)
        body = self.with_vars([x], gen.elt)
        const = (AGGREGATES.get((name, head, str(body.get_type())))
                 or AGGREGATES.get((name, head, None)))
        if const is None:
            return None
        n = self.term(dom.args[0])  # type: ignore[attr-defined]
        return self.const_app(e, const, [n, Lambda(x, body)])

    def args_of(self, name: str, args: list[ast.expr]) -> list[Term]:
        """Read the arguments of constant ``name``. The other arguments are read first, so
        that they fix the constant's type variables; then a ``lambda`` takes its parameter
        types from the constant's argument type (``image(lambda y: y + a, s)``: ``s`` fixes
        the type of ``y``), and a literal (or ``1 + 1``) the type the constant expects there
        (``plus(u, 1)`` with ``u: ereal``)."""
        T = theory.thy.get_term_sig(name, stvar=True)
        wants: list[Type | None] = []
        for _ in args:
            wants.append(T.domain_type() if T.is_fun() else None)
            T = T.range_type() if T.is_fun() else T
        out: list[Term | None] = []
        tyinst = TyInst()

        def fix(t: Term, want: Type | None) -> None:
            if want is not None:
                try:
                    want.match_incr(t.get_type(), tyinst)
                except Exception:
                    pass  # reported where the constant is applied

        for a, want in zip(args, wants):
            if isinstance(a, ast.Lambda) or (self.is_lit_expr(a) and want is not None):
                out.append(None)  # read once the other arguments are known
                continue
            t = self.term(a)
            if want is not None and is_open_empty(t):
                t = self.fit_empty((a, t, None), want)[1]
            if want is not None and t.get_type() != want.subst(tyinst) \
                    and not want.subst(tyinst).get_stvars():
                t = self.term_at(a, want.subst(tyinst))
            out.append(t)
            fix(t, want)
        for k, (a, want) in enumerate(zip(args, wants)):
            if out[k] is None and isinstance(a, ast.Lambda):
                out[k] = self.lambda_term(a, want.subst(tyinst) if want is not None else None)
                fix(out[k], want)  # type: ignore[arg-type]
        for k, (a, want) in enumerate(zip(args, wants)):
            if out[k] is None:
                assert want is not None
                out[k] = self.lit_at(a, want.subst(tyinst)) or self.term(a)
        return out  # type: ignore[return-value]

    def term_at(self, e: ast.expr, T: Type | None) -> Term:
        """Read ``e`` where a value of type ``T`` is expected: a ``lambda`` takes its
        parameter types from ``T``, a polymorphic constant (``one``, ``of_nat(1)``) and the
        numerals in ``e`` (``of_nat(m) - 1``) take the type ``T``. Otherwise ``e`` is read
        as usual, and a remaining mismatch is reported where the value is used."""
        if isinstance(e, ast.Lambda):
            return self.lambda_term(e, T)
        t = self.term(e)
        if T is None or T.get_stvars() or t.get_type() == T:
            return t
        if t.get_type().get_stvars():
            try:
                return t.subst_type(t.get_type().match(T))
            except Exception:
                pass
        if casts.can_cast(t.get_type(), T):  # nat/int value where a wider one is expected
            return self.coerced(e, T) or t
        if any(self.is_lit(c) for c in ast.walk(e)):
            return self.lit_at(e, T) or t
        return t

    def lambda_term(self, e: ast.Lambda, want: Type | None) -> Term:
        """``lambda i, j: body`` against the expected function type ``want``; without one,
        each parameter's type is read off the body (:meth:`infer_param`)."""
        names = [a.arg for a in e.args.args]
        vs, T = [], want
        for nm in names:
            if T is not None and T.is_fun() and not T.domain_type().get_stvars():
                vs.append(self.variable(e, nm, T.domain_type()))
                T = T.range_type()
                continue
            dom = self.infer_param(nm, e.body, vs, partial=want is not None)
            if dom is None:
                raise PyProofError(f"{self.loc(e)}: cannot infer the type of `{nm}` in "
                                   f"`{ast.unparse(e)}`: it is not passed to a function "
                                   "of known type"
                                   + (f" (expected type {want})" if want is not None else "")
                                   + "; write the type out as `Fn[T, U](lambda ...)`")
            vs.append(self.variable(e, nm, dom))
            T = None
        return Lambda(*vs, self.with_vars(vs, e.body))

    def infer_param(self, name: str, body: ast.expr, earlier: list[Var],
                    partial: bool = False) -> Type | None:
        """Type of the lambda parameter ``name``: the domain of a function of known type it
        is passed to somewhere in ``body`` (``b(x)``, ``g(x)(y)``). With ``partial``, a type
        with open parts will do (``set ?a`` for ``S`` in ``card(S)``): the lambda is an argument
        of a lemma, whose other arguments fill them in."""
        open_dom: Type | None = None
        for c in ast.walk(body):
            if isinstance(c, (ast.Compare, ast.BinOp)):  # `y == x`, `y + a`: x's type
                sides = ([c.left, *c.comparators] if isinstance(c, ast.Compare)
                         else [c.left, c.right])
                if any(isinstance(x, ast.Name) and x.id == name for x in sides):
                    for other in sides:
                        if any(isinstance(n, ast.Name) and n.id == name
                               for n in ast.walk(other)) or self.is_lit_expr(other):
                            continue
                        try:
                            T = (self.with_vars(earlier, other) if earlier
                                 else self.term(other)).get_type()
                        except Exception:
                            continue
                        if not T.get_stvars() and not (
                                isinstance(c, ast.Compare)
                                and not isinstance(c.ops[0], (ast.Eq, ast.NotEq, ast.Lt,
                                                              ast.LtE, ast.Gt, ast.GtE))):
                            return T
                continue
            if not isinstance(c, ast.Call):
                continue
            for i, a in enumerate(c.args):
                if not (isinstance(a, ast.Name) and a.id == name):
                    continue
                try:
                    head = self.with_vars(earlier, c.func).get_type() if earlier \
                        else self.term(c.func).get_type()
                except Exception:
                    continue
                for _ in range(i):
                    if not head.is_fun():
                        break
                    head = head.range_type()
                if not head.is_fun():
                    continue
                dom = head.domain_type()
                if dom.get_stvars():  # polymorphic (`insert(x, s)`): the other arguments say
                    open_dom = open_dom or dom
                    dom = self.domain_from_siblings(name, c, i, earlier)
                if dom is not None:
                    return dom
        return open_dom if partial else None

    def domain_from_siblings(self, name: str, call: ast.Call, i: int,
                             earlier: list[Var]) -> Type | None:
        """The type of argument ``i`` of a polymorphic function, fixed by the types of its
        other arguments that can be read without ``name``; ``None`` if they do not fix it."""
        try:
            T = (self.with_vars(earlier, call.func) if earlier
                 else self.term(call.func)).get_type()
        except Exception:
            return None
        tyinst, dom = TyInst(), None
        for j, a in enumerate(call.args):
            if not T.is_fun():
                return None
            if j == i:
                dom = T.domain_type()
            elif not any(isinstance(n, ast.Name) and n.id == name for n in ast.walk(a)):
                try:
                    t = self.with_vars(earlier, a) if earlier else self.term(a)
                    T.domain_type().match_incr(t.get_type(), tyinst)
                except Exception:
                    pass  # an argument that cannot be read alone says nothing
            T = T.range_type()
        if dom is None or dom.subst(tyinst).get_stvars():
            return None
        return dom.subst(tyinst)

    def read_lambda(self, e: ast.Lambda) -> Term:
        return self.lambda_term(e, None)

    @staticmethod
    def is_typed_lambda(e: ast.expr) -> bool:
        """``Fn[T, U](lambda x: ...)`` or ``Pred[T](lambda x: ...)``: a ``lambda`` with its
        type written out, for a place where the type cannot be read off the body."""
        return (isinstance(e, ast.Call) and not e.keywords and len(e.args) == 1
                and isinstance(e.args[0], ast.Lambda) and isinstance(e.func, ast.Subscript)
                and isinstance(e.func.value, ast.Name) and e.func.value.id in ("Fn", "Pred"))

    def term(self, e: ast.expr) -> Term:
        return self.read(e)[0]

    def operand(self, e: ast.expr) -> Operand:
        t, s_ = self.read(e)
        return e, t, s_

    def operand_list(self, exprs: list[ast.expr]) -> list[Operand]:
        """Operands of a comparison; a bare ``lambda`` takes its type from a neighbour
        (``h == (lambda y: f(g(y)))``)."""
        out: list[Operand | None] = [None if isinstance(x, ast.Lambda) else self.operand(x)
                                     for x in exprs]
        for i, x in enumerate(exprs):
            if out[i] is None:
                near = next((o for o in (out[i - 1] if i else None,
                                         out[i + 1] if i + 1 < len(out) else None)
                             if o is not None), None)
                assert isinstance(x, ast.Lambda)
                out[i] = (x, self.lambda_term(x, near[1].get_type() if near else None), None)
        return out  # type: ignore[return-value]

    def with_vars(self, names: list[Var], body: ast.expr) -> Term:
        """Read ``body`` with the variables ``names`` in scope."""
        saved = {x.name: self.vars.get(x.name) for x in names}
        self.vars.update({x.name: x for x in names})
        try:
            return self.term(body)
        finally:
            for n, old in saved.items():
                if old is None:
                    del self.vars[n]
                else:
                    self.vars[n] = old

    def eventually(self, e: ast.Call) -> Term:
        """``eventually(P(n) for n in nat)``: ``∃N. ∀n. N ≤ n ⟶ P n``, or the constant the
        theory registered for it (``register_eventually``)."""
        gen = e.args[0]
        assert isinstance(gen, ast.GeneratorExp)
        g = gen.generators[0]
        if (len(gen.generators) != 1 or g.ifs or not isinstance(g.target, ast.Name)
                or not (isinstance(g.iter, ast.Name) and g.iter.id == "nat")):
            raise PyProofError(f"{self.loc(e)}: eventually takes one generator over nat, "
                               "`eventually(P(n) for n in nat)`")
        n = self.variable(g.target, g.target.id, NatType)
        body = self.with_vars([n], gen.elt)
        if body.get_type() != BoolType:
            raise PyProofError(f"{self.loc(gen.elt)}: `{ast.unparse(gen.elt)}` is not a "
                               "proposition")
        return ev_build(n, body)

    def quantifier(self, e: ast.Call, forall: bool) -> Term:
        """``all(P for x in D for y in E)`` is ``∀x. ∀y. x∈D ⟶ y∈E ⟶ P`` (binders first,
        then the conditions, as in the library); ``any`` is ``∃x. ∃y. x∈D ∧ y∈E ∧ P``."""
        gen = e.args[0]
        assert isinstance(gen, ast.GeneratorExp)
        xs: list[Var] = []
        bounds: list[Term] = []
        saved = dict(self.vars)
        try:
            for g in gen.generators:
                if g.is_async:
                    raise PyProofError(f"{self.loc(g)}: `async` in a generator is not supported")
                gx, gb = self.fix_many(g.target, g.iter)
                self.vars.update({x.name: x for x in gx})
                xs += gx
                bounds += gb
                for cond in g.ifs:  # `for b in D if C`: the condition follows the bound
                    c = self.term(cond)
                    if c.get_type() != BoolType:
                        raise PyProofError(f"{self.loc(cond)}: the condition "
                                           f"`{ast.unparse(cond)}` is not a proposition")
                    bounds.append(c)
            body = self.term(gen.elt)
        finally:
            self.vars = saved
        if forall:
            return Forall(*xs, Implies(*bounds, body)) if bounds else Forall(*xs, body)
        return Exists(*xs, And(*bounds, body)) if bounds else Exists(*xs, body)

    def read(self, e: ast.expr) -> tuple[Term, SortInst | None]:
        """Read an expression once: its term and, for sorted values, its sort. While
        :meth:`coerced` reads an arithmetic expression at a wider numeric type, each leaf
        (a variable, an application) of a narrower type is cast up."""
        T = getattr(self, "coerce_to", None)
        if T is None or (isinstance(e, ast.BinOp) and type(e.op) in _ARITH) or (
                isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.USub)) or self.is_lit(e):
            return self.read_checked(e)
        self.coerce_to, saved_lit = None, getattr(self, "lit_type", None)
        self.lit_type = None
        try:
            t, s_ = self.read_checked(e)
        finally:
            self.coerce_to, self.lit_type = T, saved_lit
        if s_ is None and casts.can_cast(t.get_type(), T):
            t = casts.cast(t, T)
        return t, s_

    def explicit_cast(self, e: ast.Call, name: str) -> Term:
        """``real(v)``, ``int(v)``, ``nat(v)``: the value ``v`` as a whole, cast up."""
        a = e.args[0]
        T = parser.parse_type(name)
        if self.is_lit_expr(a):
            t = self.lit_at(a, T) if T != NatType else self.term(a)
            if t is not None and t.get_type() == T:
                return t
        t = self.term(a)
        if t.get_type() == T:
            return t
        if casts.can_cast(t.get_type(), T):
            return casts.cast(t, T)
        if casts.can_cast(T, t.get_type()):
            raise PyProofError(
                f"{self.loc(e)}: `{ast.unparse(e)}` would cast {t.get_type()} down to {name}, "
                "which needs a choice of rounding; write it with `floor`, `ceil` or `round`")
        raise PyProofError(f"{self.loc(e)}: `{ast.unparse(e)}`: there is no cast from "
                           f"{t.get_type()} to {name}")

    def coerced(self, e: ast.expr, T: Type) -> Term | None:
        """``e`` read at the wider numeric type ``T``: numerals of type ``T``, and every
        leaf of a narrower type cast up. None if that does not give a value of ``T``."""
        saved = getattr(self, "coerce_to", None), getattr(self, "lit_type", None)
        self.coerce_to, self.lit_type = T, T
        try:
            t = self.term(e)
        except Exception:
            return None
        finally:
            self.coerce_to, self.lit_type = saved
        return t if t.get_type() == T else None

    def read_checked(self, e: ast.expr) -> tuple[Term, SortInst | None]:
        """Read ``e`` (:meth:`read_expr`); a failure
        inside the kernel's term functions (an ill-typed application or abstraction) is
        reported at the innermost expression where it happened, never as a raw kernel
        exception."""
        try:
            return self.read_expr(e)
        except (TermException, TypeCheckException, TypeException, TypeMatchException,
                InvalidDerivationException) as err:
            raise PyProofError(f"{self.loc(e)}: cannot read `{ast.unparse(e)}` as a term: "
                               f"its parts do not fit together ({type(err).__name__}: "
                               f"{str(err).strip().rstrip('.')})") from None

    def read_expr(self, e: ast.expr) -> tuple[Term, SortInst | None]:
        """:meth:`read` without the casts and the translation of kernel exceptions."""
        if isinstance(e, ast.Name) and self.is_local(e.id):
            val = self.local_value(e, e.id)
            return val.term, val.sort
        if (isinstance(e, ast.Call) and isinstance(e.func, ast.Name)
                and self.is_local(e.func.id)):
            return self.local_call(e, e.func.id), None
        if self.is_typed_lambda(e):
            assert isinstance(e, ast.Call)
            return self.lambda_term(e.args[0], self.ann_type(e.func, "lambda")), None  # type: ignore[arg-type]
        if self.is_set_syntax(e):
            return self.read_set_syntax(e), None
        if self.carriers:
            res = self.struct_operator(e)
            if res is not None:
                return res, None
        if isinstance(e, ast.Lambda):
            return self.read_lambda(e), None
        if isinstance(e, ast.Name):
            if e.id not in self.vars:
                for name, term in UNITS.values():
                    if e.id == name:
                        return parser.parse_term(term), None
            if e.id not in self.vars and theory.thy.has_term_sig(keyword_const(e.id)):
                return self.const_app(e, keyword_const(e.id), []), None
            if e.id not in self.vars:
                if e.id in getattr(self, "names", {}):
                    raise PyProofError(
                        f"{self.loc(e)}: `{e.id}` names a fact, but a value is expected here"
                        " (a fact is cited as a positional argument of a lemma or of by())")
                if ended := self.ended(e.id):
                    raise PyProofError(f"{self.loc(e)}: `{e.id}` is not in scope here: {ended}")
                near = difflib.get_close_matches(e.id, [*self.vars, *self.locals], n=2)
                near_facts = difflib.get_close_matches(
                    e.id, [n for n in getattr(self, "names", {}) if not n.startswith("_")], n=2)
                raise PyProofError(
                    f"{self.loc(e)}: {e.id!r} is neither a variable nor a constant of the "
                    f"theory; variables in scope: {', '.join(self.vars) or '(none)'}"
                    + (f"\n  did you mean the variable {' or '.join(f'`{n}`' for n in near)}?"
                       if near else "")
                    + (f"\n  did you mean the fact {' or '.join(f'`{n}`' for n in near_facts)}?"
                       if near_facts else ""))
            return self.vars[e.id], self.sorts_by_var.get(e.id)
        if isinstance(e, ast.Constant) and isinstance(e.value, bool):
            return (true if e.value else false), None
        if isinstance(e, ast.Constant) and isinstance(e.value, int):
            T = getattr(self, "lit_type", None) or NatType  # nat unless the context says
            return parser.parse_term(f"({e.value}::{T})"), None
        if isinstance(e, ast.BinOp) and isinstance(e.op, ast.Sub):  # `S - T` on sets
            l, r = self.retype(self.operand(e.left), self.operand(e.right))
            if l[2] is None and r[2] is None and elem_type(l[1].get_type()) is not None:
                res = self.set_binop(e, l, r)
                if res is not None:
                    return res, None
        if isinstance(e, ast.BinOp) and type(e.op) in _DUNDER:
            l, r = self.operand(e.left), self.operand(e.right)
            self.check_literals(e, l, r)
            l, r = self.retype(l, r)
            op = _DUNDER[type(e.op)]
            if l[2] is not None:
                return self.dispatch(e, op, [l, r])
            if r[2] is not None:  # `2 * A`: the right operand's reflected operator
                return self.dispatch(e, _reflected(op), [r, l])
            if elem_type(l[1].get_type()) is not None:  # sets: | & -
                res = self.set_binop(e, l, r)
                if res is not None:
                    return res, None
            if isinstance(e.op, ast.BitOr):
                return Or(l[1], r[1]), None
            if isinstance(e.op, ast.BitAnd):
                return And(l[1], r[1]), None
            if type(e.op) in _ARITH and l[1].get_type() == r[1].get_type():
                return self.const_app(e, _ARITH[type(e.op)], [l[1], r[1]]), None
            if type(e.op) in _ARITH:
                raise PyProofError(
                    f"{self.loc(e)}: type mismatch in `{ast.unparse(e)}`: "
                    f"`{ast.unparse(e.left)}` has type {l[1].get_type()}, "
                    f"`{ast.unparse(e.right)}` has type {r[1].get_type()}")
        if (isinstance(e, ast.BinOp) and isinstance(e.op, ast.Div)
                and not self.is_numeral_expr(e)):  # `u / v`: read the operands here, not as text
            l, r = self.operand(e.left), self.operand(e.right)
            self.check_literals(e, l, r)
            l, r = self.retype(l, r)
            if l[2] is None and r[2] is None:
                T = l[1].get_type()
                if T != r[1].get_type():
                    raise PyProofError(
                        f"{self.loc(e)}: type mismatch in `{ast.unparse(e)}`: "
                        f"`{ast.unparse(e.left)}` has type {T}, "
                        f"`{ast.unparse(e.right)}` has type {r[1].get_type()}")
                try:
                    div = (Const("rat_divide", TFun(T, T, T)) if str(T) == "rat" else
                           parser.parse_term(f"(_u::{T}) / (_v::{T})").fun.fun)
                except Exception:
                    raise PyProofError(f"{self.loc(e)}: there is no division `/` on {T} "
                                       f"(in `{ast.unparse(e)}`)") from None
                return div(l[1], r[1]), None
        if isinstance(e, ast.IfExp):  # `x if c else y`: the term `if c then x else y`
            c = self.term(e.test)
            if c.get_type() != BoolType:
                raise PyProofError(f"{self.loc(e.test)}: the condition `{ast.unparse(e.test)}`"
                                   " of a conditional term is not a proposition")
            x, y = self.retype(*self.operand_list([e.body, e.orelse]))
            if x[1].get_type() != y[1].get_type():
                raise PyProofError(
                    f"{self.loc(e)}: the branches of `{ast.unparse(e)}` have different types:"
                    f" `{ast.unparse(e.body)}` is {x[1].get_type()}, `{ast.unparse(e.orelse)}`"
                    f" is {y[1].get_type()}")
            return self.const_app(e, "IF", [c, x[1], y[1]]), None
        if isinstance(e, ast.BoolOp):  # `a and b`, `a or b` (a chained comparison is a Compare)
            parts = [self.operand(v)[1] for v in e.values]
            return (And(*parts) if isinstance(e.op, ast.And) else Or(*parts)), None
        if isinstance(e, ast.UnaryOp):
            o = self.operand(e.operand)
            if isinstance(e.op, ast.Invert):
                return (self.dispatch(e, "__invert__", [o]) if o[2] is not None
                        else (Not(o[1]), None))
            if isinstance(e.op, ast.USub):
                if o[2] is not None:
                    return self.dispatch(e, "__neg__", [o])
                const = UNARY.get(("-", str(o[1].get_type())), "uminus")
                return self.const_app(e, const, [o[1]]), None
            if isinstance(e.op, ast.Not):
                return Not(o[1]), None
        if isinstance(e, ast.Subscript):
            o = self.operand(e.value)
            idx = e.slice.elts if isinstance(e.slice, ast.Tuple) else [e.slice]
            if o[2] is None:
                raise PyProofError(f"{self.loc(e)}: `{ast.unparse(e.value)}` has no sort, so "
                                   "it cannot be indexed; apply functions as f(x)")
            return self.dispatch(e, "__getitem__", [o, *map(self.operand, idx)])
        if (isinstance(e, ast.Compare) and len(e.ops) == 1
                and isinstance(e.ops[0], (ast.In, ast.NotIn))):
            return self.membership(e), None
        if (isinstance(e, ast.Compare) and len(e.ops) == 1
                and isinstance(e.ops[0], (ast.Eq, ast.NotEq))):
            rel = self.relation_compare(e)  # `limit(...) == l`: a registered relation
            if rel is not None:
                return rel, None
        if isinstance(e, ast.Compare) and len(e.ops) == 1:
            op = e.ops[0]
            l, r = self.operand_list([e.left, e.comparators[0]])
            self.check_literals(e, l, r)
            l, r = self.retype(l, r)
            if l[1].get_type() != r[1].get_type() and not (
                    l[2] is not None or r[2] is not None):
                raise PyProofError(
                    f"{self.loc(e)}: type mismatch in `{ast.unparse(e)}`: `{ast.unparse(e.left)}` "
                    f"has type {l[1].get_type()}, `{ast.unparse(e.comparators[0])}` has type "
                    f"{r[1].get_type()}")
            if isinstance(op, (ast.Eq, ast.NotEq)):
                eq = Eq(l[1], r[1])
                return (eq if isinstance(op, ast.Eq) else Not(eq)), None
            if (type(op) in _CMP and l[2] is None and r[2] is None
                    and elem_type(l[1].get_type()) is not None):  # sets: <= >=
                res = self.set_compare(e, l, r)
                if res is not None:
                    return res, None
            if type(op) in _CMP and l[2] is not None:
                return self.dispatch(e, _CMP[type(op)], [l, r])
            if type(op) in _CMP and r[2] is not None:  # `0 <= A`: A's reflected comparison
                flip = {"__lt__": "__gt__", "__le__": "__ge__", "__gt__": "__lt__",
                        "__ge__": "__le__"}
                return self.dispatch(e, flip[_CMP[type(op)]], [r, l])
            lt, rt = l[1], r[1]
            if isinstance(op, ast.Lt):
                return less(lt.get_type())(lt, rt), None
            if isinstance(op, ast.LtE):
                return less_eq(lt.get_type())(lt, rt), None
            if isinstance(op, ast.Gt):
                return less(lt.get_type())(rt, lt), None
            if isinstance(op, ast.GtE):
                return less_eq(lt.get_type())(rt, lt), None
        if (isinstance(e, ast.Call) and isinstance(e.func, ast.Name)
                and e.func.id in self.struct_defs and e.func.id not in self.vars):
            return self.struct_defs[e.func.id](self, e), None
        if isinstance(e, ast.Call):
            f = e.func
            self.reject_relation_value(e)
            if isinstance(f, ast.Attribute):  # method of a sorted value
                o = self.operand(f.value)
                return self.dispatch(e, f.attr, [o, *map(self.operand, e.args)])
            if (isinstance(f, ast.Name) and f.id not in self.vars
                    and len(e.args) == 1 and isinstance(e.args[0], ast.GeneratorExp)
                    and any(k[0] == f.id for k in AGGREGATES)):
                agg = self.aggregate(e, f.id)
                if agg is not None:
                    return agg, None
            if isinstance(f, ast.Name) and f.id not in self.vars:
                fn = function_stub(f.id) if f.id not in self.expanding else None
                if (fn is not None and len(fn[0].args.args) != len(e.args)
                        and theory.thy.has_term_sig(f.id)):
                    fn = None  # another arity: the HolPy constant of that name
                if fn is not None:
                    return self.dispatch(e, f.id, [self.operand(a) for a in e.args], fn)
            if (isinstance(f, ast.Name) and f.id == "eventually" and f.id not in self.vars
                    and len(e.args) == 1 and isinstance(e.args[0], ast.GeneratorExp)):
                return self.eventually(e), None
            if (isinstance(f, ast.Name) and f.id in ("greater_eq", "greater")
                    and f.id not in self.vars and len(e.args) == 2):  # normal form: b <= a
                l, r = self.retype(*self.operand_list(list(e.args)))
                rel = less_eq if f.id == "greater_eq" else less
                return rel(l[1].get_type())(r[1], l[1]), None
            if (isinstance(f, ast.Name) and f.id in casts.CHAIN and f.id not in self.vars
                    and len(e.args) == 1 and not e.keywords
                    and not theory.thy.has_term_sig(f.id)):
                return self.explicit_cast(e, f.id), None
            if isinstance(f, ast.Name) and f.id == "implies" and len(e.args) == 2:
                return Implies(self.term(e.args[0]), self.term(e.args[1])), None
            if (isinstance(f, ast.Name) and f.id in ("all", "any") and len(e.args) == 1
                    and isinstance(e.args[0], ast.GeneratorExp)):
                return self.quantifier(e, f.id == "all"), None
            if isinstance(f, ast.Name) and f.id not in self.vars:
                if theory.thy.has_term_sig(keyword_const(f.id)):
                    name = keyword_const(f.id)
                    return self.const_app(e, name, self.args_of(name, e.args)), None
            elif isinstance(f, ast.Lambda):  # `(lambda y: ...)(x)`: parameter types from the arguments
                args = [self.term(a) for a in e.args]
                names = [a.arg for a in f.args.args]
                if len(names) != len(args):
                    raise PyProofError(f"{self.loc(e)}: the lambda takes {len(names)} "
                                       f"argument(s), {len(args)} given")
                vs = [Var(n, a.get_type()) for n, a in zip(names, args)]
                return Lambda(*vs, self.with_vars(vs, f.body))(*args), None
            elif isinstance(f, (ast.Name, ast.Call, ast.BinOp, ast.Subscript)):  # variable, curried or computed head
                head = self.term(f)
                if head.get_type().is_fun():
                    args, HT = [], head.get_type()
                    for a in e.args:
                        t = self.term_at(a, HT.domain_type() if HT.is_fun() else None)
                        if HT.is_fun() and casts.can_cast(t.get_type(), HT.domain_type()):
                            t = self.coerced(a, HT.domain_type()) or t
                        args.append(t)
                        HT = HT.range_type() if HT.is_fun() else HT
                    return head(*args), None
                raise PyProofError(f"{self.loc(e)}: `{ast.unparse(f)}` is not a function")
        if isinstance(e, ast.BinOp):
            # Other arithmetic: delegate to HolPy's parser, with the declared variables in scope.
            text = ast.unparse(e)
            try:
                with contextlib.redirect_stdout(io.StringIO()):  # the parser prints its input
                    return parser.parse_term(text), None
            except Exception as err:
                raise PyProofError(f"{self.loc(e)}: cannot read `{text}` as a term: "
                                   f"{self.arith_failure(e, err)}") from None
        if isinstance(e, ast.Compare) and len(e.ops) > 1:
            self.reject_bitop_chain(e)
            raise PyProofError(
                f"{self.loc(e)}: `{ast.unparse(e)}` is a chain, which is a way to justify an "
                "`assert` (one reason per link), not a term. In a statement write the claim "
                "between its ends; for an iff between two equations use brackets, "
                "`(a == b) == (c == d)`, since without them Python reads `a == b == c == d` "
                "as a chain")
        if (isinstance(e, ast.Call) and isinstance(e.func, ast.Name)
                and e.func.id not in self.vars and not theory.thy.has_term_sig(e.func.id)):
            consts = [c + "_" if keyword.iskeyword(c) else c
                      for c in theory.thy.get_data("term_sig")]
            near = difflib.get_close_matches(e.func.id, consts, n=3)
            lemma = any(n.startswith(e.func.id + "_def")
                        for n in theory.thy.get_data("theorems"))
            raise PyProofError(
                f"{self.loc(e)}: `{e.func.id}` is not a constant of the theory"
                + (f" (nearest: {', '.join(near)})" if near else "") + "; an operation on a type is usually written "
                "with its operator (`u + v`, `u * v`, `u <= v`)"
                + (f", and the lemmas `{e.func.id}_def...` are about that operator"
                   if lemma else ""))
        raise PyProofError(f"{self.loc(e)}: cannot read `{ast.unparse(e)}` as a term "
                           "(supported: and or not | & ~ == != < <= implies(a, b) True False, "
                           "x if c else y, all/any, arithmetic, function application, sorted operators)")

    def arith_failure(self, e: ast.expr, err: Exception) -> str:
        """Why HolPy's parser could not read the arithmetic ``e``, in one line: the Python
        operator that has no counterpart if there is one, else the parser's own reason
        without its grammar dump."""
        thy = getattr(self, "theory_name", None)
        for node in ast.walk(e):
            if isinstance(node, ast.BinOp) and type(node.op) in _NO_OPERATOR:
                sym, hint = _NO_OPERATOR[type(node.op)]
                return f"`{sym}` in `{ast.unparse(node)}` is not an operator of terms; {hint}"
        msg = str(err)
        m = re.match(r"Const (\w+) not found", msg)
        if m:
            return (f"it needs the constant `{m.group(1)}`, which "
                    + (f"theory {thy!r}" if thy else "the theory") + " does not define")
        tok = getattr(err, "token", None)
        if tok is not None:
            return f"unexpected `{tok}` at column {getattr(err, 'column', '?')}"
        if getattr(err, "char", None) is not None:
            return f"unexpected `{err.char}` at column {getattr(err, 'column', '?')}"
        first = msg.strip().splitlines()[0] if msg.strip() else type(err).__name__
        return first

    def reject_bitop_chain(self, cmp: ast.Compare) -> None:
        """``u <= v | v <= u`` is Python's chain ``u <= (v | v) <= u`` (``|`` and ``&``
        bind tighter than comparisons): say so and give the bracketed form."""
        exprs = [cmp.left, *cmp.comparators]
        for i, m in enumerate(exprs[1:-1], start=1):
            if isinstance(m, ast.BinOp) and isinstance(m.op, (ast.BitOr, ast.BitAnd)):
                sym = "|" if isinstance(m.op, ast.BitOr) else "&"
                left = ast.Compare(exprs[i - 1], [cmp.ops[i - 1]], [m.left])
                right = ast.Compare(m.right, [cmp.ops[i]], [exprs[i + 1]])
                raise PyProofError(
                    f"{self.loc(cmp)}: Python reads `{ast.unparse(cmp)}` as the chain "
                    f"`{ast.unparse(exprs[i - 1])} {_OPSYM[type(cmp.ops[i - 1])]} "
                    f"({ast.unparse(m)}) {_OPSYM[type(cmp.ops[i])]} "
                    f"{ast.unparse(exprs[i + 1])}`, since `{sym}` binds tighter than a "
                    f"comparison; write `({ast.unparse(left)}) {sym} ({ast.unparse(right)})`")

    def chain_claim(self, cmp: ast.Compare) -> Term:
        """The relation a chain establishes between its ends: ``<`` if any link is strict,
        else ``<=`` if any is, else ``==``."""
        self.reject_bitop_chain(cmp)
        ops = [_REL[type(o)] for o in cmp.ops if type(o) in _REL]
        if len(ops) != len(cmp.ops):
            raise PyProofError(f"{self.loc(cmp)}: chains may use only ==, <, <=")
        rel = "<" if "<" in ops else "<=" if "<=" in ops else "=="
        ts = self.chain_terms(cmp)
        return self.relation(rel, ts[0], ts[-1])

    def chain_terms(self, cmp: ast.Compare) -> list[Term]:
        """The terms of a chain, literals typed from a neighbour."""
        exprs = [cmp.left, *cmp.comparators]
        ops = self.operand_list(exprs)
        for _ in range(len(ops)):  # a literal next to a literal next to a typed term
            for i in range(len(ops) - 1):
                ops[i], ops[i + 1] = self.retype(ops[i], ops[i + 1])
            for i in reversed(range(len(ops) - 1)):
                ops[i], ops[i + 1] = self.retype(ops[i], ops[i + 1])
        for i in range(len(ops) - 1):
            ta, tb = ops[i][1].get_type(), ops[i + 1][1].get_type()
            if ta != tb and ops[i][2] is None and ops[i + 1][2] is None:
                raise PyProofError(
                    f"{self.loc(cmp)}: type mismatch in the chain `{ast.unparse(cmp)}`: "
                    f"`{ast.unparse(exprs[i])}` has type {ta}, `{ast.unparse(exprs[i + 1])}` "
                    f"has type {tb}; every term of a chain must have the same type")
        return [o[1] for o in ops]

    def relation(self, rel: str, l: Term, r: Term) -> Term:
        if rel != "==" and self.carriers and l.get_type() in self.carriers:
            return self.carrier_relation(rel, l, r)
        if rel == "==":
            return Eq(l, r)
        return (less if rel == "<" else less_eq)(l.get_type())(l, r)
