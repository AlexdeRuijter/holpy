"""Sets: ``Set[T]`` over HolPy's ``'a set`` (theory ``set``).

====================================  =====================================================
``S: Set[T]``                         a variable of type ``T set``
``x in S`` / ``x not in S``           ``x ∈ S`` / ``¬(x ∈ S)``
``{a, b}``                            ``insert a (insert b ∅)``
``set()`` / ``Set[T]()``              ``∅``; ``set()`` takes its element type from the other
                                      operand, otherwise write ``Set[T]()``
``{f(x) for x in S if P(x)}``         ``image (λx. f x) {x. x ∈ S ∧ P x}`` (just ``S`` for
                                      ``{x for x in S}``; ``range(n)`` and other registered
                                      domains work as the source)
``S <= T``, ``S >= T``                ``S ⊆ T``, ``T ⊆ S``
``S | T``, ``S & T``, ``S - T``       ``S ∪ T``, ``S ∩ T``, ``diff S T``
``for x in S`` / ``all(P for x in S)``  ``x ∈ S`` is the hypothesis (``∃x. x ∈ S ∧ P`` for any)
``sup(f(x) for x in S)``              through :func:`register_aggregate` with domain ``"set"``:
                                      ``const (image (λx. f x) S)``
====================================  =====================================================

Nothing here knows about a particular order or number type; ``{}`` is rejected because in
Python it is the empty dict.
"""

from __future__ import annotations

import ast
from typing import Any

from holpy.kernel.term import And, Comb, Const, Lambda, Not, Term, Var
from holpy.kernel.type import BoolType, TConst, TVar, Type
from holpy.pyproof.errors import PyProofError
from holpy.pyproof.registries import register_intro, register_simp

PLACEHOLDER = "'_empty_elem"  # element type of a `set()` whose type is not known yet


def elem_type(T: Type) -> Type | None:
    """The element type of ``T set``, else ``None``."""
    return T.args[0] if isinstance(T, TConst) and T.name == "set" else None  # type: ignore[attr-defined]


def set_type(T: Type) -> Type:
    return TConst("set", T)


def empty_set(T: Type) -> Term:
    return Const("empty_set", set_type(T))


def is_open_empty(t: Term) -> bool:
    """The ``set()`` placeholder whose element type is still to be inferred."""
    return (isinstance(t, Const) and t.name == "empty_set"
            and elem_type(t.T) == TVar(PLACEHOLDER))


class _Sets:
    """Reading set syntax; mixed into the term reader."""

    def is_set_syntax(self, e: ast.expr) -> bool:
        if isinstance(e, (ast.Set, ast.SetComp, ast.Dict)):
            return True
        if isinstance(e, ast.Call) and not e.keywords:
            f = e.func
            if isinstance(f, ast.Name) and f.id == "set" and "set" not in self.vars:  # type: ignore[attr-defined]
                return True
            if (isinstance(f, ast.Subscript) and isinstance(f.value, ast.Name)
                    and f.value.id == "Set"):
                return True
        return self.is_typed_univ(e)

    @staticmethod
    def is_typed_univ(e: ast.expr) -> bool:
        """``Set[T].univ``: the set of all elements of ``T``."""
        return (isinstance(e, ast.Attribute) and e.attr == "univ"
                and isinstance(e.value, ast.Subscript) and isinstance(e.value.value, ast.Name)
                and e.value.value.id == "Set")

    def read_set_syntax(self, e: ast.expr) -> Term:
        if isinstance(e, ast.Dict):
            raise PyProofError(f"{self.loc(e)}: `{{}}` is an empty dict in Python; "  # type: ignore[attr-defined]
                               "write the empty set as `set()`")
        if isinstance(e, ast.Set):
            return self.set_display(e)
        if isinstance(e, ast.SetComp):
            return self.set_comprehension(e)
        if isinstance(e, ast.Attribute):  # Set[T].univ
            T = self.ann_type(e.value.slice, "Set")  # type: ignore[attr-defined]
            return Const("univ", set_type(T))
        assert isinstance(e, ast.Call)
        if isinstance(e.func, ast.Subscript):  # Set[T]()
            if e.args:
                raise PyProofError(f"{self.loc(e)}: Set[T]() takes no arguments")  # type: ignore[attr-defined]
            return empty_set(self.ann_type(e.func.slice, "Set"))  # type: ignore[attr-defined]
        if e.args:
            raise PyProofError(f"{self.loc(e)}: set(...) of an iterable is not supported; "  # type: ignore[attr-defined]
                               "write {a, b}, a comprehension {f(x) for x in S}, or set() "
                               "for the empty set")
        return empty_set(TVar(PLACEHOLDER))

    def set_display(self, e: ast.Set) -> Term:
        ops = [self.operand(x) for x in e.elts]  # type: ignore[attr-defined]
        for _ in range(2):  # literals take the type of a neighbour
            for i in range(len(ops) - 1):
                ops[i], ops[i + 1] = self.retype(ops[i], ops[i + 1])  # type: ignore[attr-defined]
        T = ops[0][1].get_type()
        for o in ops:
            if o[1].get_type() != T:
                raise PyProofError(
                    f"{self.loc(e)}: the elements of `{ast.unparse(e)}` have different types: "  # type: ignore[attr-defined]
                    f"`{ast.unparse(ops[0][0])}` is {T}, `{ast.unparse(o[0])}` is "
                    f"{o[1].get_type()}")
        res = empty_set(T)
        for o in reversed(ops):
            res = Const("insert", TypeFun(T, set_type(T), set_type(T)))(o[1], res)
        return res

    def set_comprehension(self, e: ast.SetComp) -> Term:
        if len(e.generators) != 1 or e.generators[0].is_async:
            raise PyProofError(f"{self.loc(e)}: a set comprehension takes one `for` "  # type: ignore[attr-defined]
                               "(nest sets for more)")
        g = e.generators[0]
        if not isinstance(g.target, ast.Name):
            raise PyProofError(f"{self.loc(g)}: `for` needs a single variable name")  # type: ignore[attr-defined]
        dom = self.domain(g.iter)  # type: ignore[attr-defined]
        x = self.variable(g.target, g.target.id, dom.var_type)  # type: ignore[attr-defined]
        conds = [self.with_vars([x], c) for c in g.ifs]  # type: ignore[attr-defined]
        for c, src in zip(conds, g.ifs):
            if c.get_type() != BoolType:
                raise PyProofError(f"{self.loc(src)}: the condition `{ast.unparse(src)}` "  # type: ignore[attr-defined]
                                   "is not a proposition")
        if dom.set is not None and not conds:
            base = dom.set
        else:
            bound = [dom.bound(x)] if dom.bound else []
            body = And(*bound, *conds) if bound or conds else Const("true", BoolType)
            base = Comb(Const("collect", TypeFun(TypeFun(dom.var_type, BoolType),
                                                 set_type(dom.var_type))), Lambda(x, body))
        elt = self.with_vars([x], e.elt)  # type: ignore[attr-defined]
        if elt == x:
            return base
        T = elt.get_type()
        return Const("image", TypeFun(TypeFun(dom.var_type, T), set_type(dom.var_type),
                                      set_type(T)))(eta_lambda(x, elt), base)

    def set_aggregate(self, e: ast.Call, name: str, gen: ast.GeneratorExp) -> Term | None:
        """``name(f(x) for x in S if P(x))`` for a set ``S``: the constant registered with
        ``register_aggregate(name, "set", const)`` applied to ``image (λx. f x) {x. x ∈ S ∧ P x}``
        (just ``S`` for ``name(x for x in S)``). ``None`` if ``S`` is no set or nothing is
        registered."""
        from holpy.pyproof.registries import AGGREGATES
        g = gen.generators[0]
        if not isinstance(g.target, ast.Name) or g.is_async:
            return None
        try:
            dom = self.domain(g.iter)  # type: ignore[attr-defined]
        except PyProofError:
            return None
        if dom.set is None:
            return None
        sub = ast.SetComp(elt=gen.elt, generators=gen.generators)
        ast.copy_location(sub, e)
        image = self.set_comprehension(sub)
        T = elem_type(image.get_type())
        assert T is not None
        const = AGGREGATES.get((name, "set", str(T))) or AGGREGATES.get((name, "set", None))
        if const is None:
            raise PyProofError(
                f"{self.loc(e)}: `{name}` over a set is not registered; use "  # type: ignore[attr-defined]
                f"register_aggregate({name!r}, 'set', <constant>[, <element type>])")
        return self.const_app(e, const, [image])  # type: ignore[attr-defined]

    # -- operators ----------------------------------------------------------------------
    def membership(self, e: ast.Compare) -> Term:
        l, r = self.operand(e.left), self.operand(e.comparators[0])  # type: ignore[attr-defined]
        r = self.fit_empty(r, None)
        T = elem_type(r[1].get_type())
        if T is None:
            raise PyProofError(f"{self.loc(e)}: `{ast.unparse(e.comparators[0])}` is not a "  # type: ignore[attr-defined]
                               f"set (it has type {r[1].get_type()}), so `in` does not apply")
        if T.get_stvars() and not l[1].get_type().get_stvars():  # `x in univ`: the type of x
            r = (r[0], r[1].subst_type(T.match(l[1].get_type())), r[2])
            T = l[1].get_type()
        if self.is_lit(l[0]) and l[1].get_type() != T:  # type: ignore[attr-defined]
            l = self.literal_as(l, T)
        if l[1].get_type() != T:
            raise PyProofError(
                f"{self.loc(e)}: `{ast.unparse(e.left)}` has type {l[1].get_type()} but "  # type: ignore[attr-defined]
                f"`{ast.unparse(e.comparators[0])}` is a set of {T}")
        mem = self.const_app(e, "member", [l[1], r[1]])  # type: ignore[attr-defined]
        return Not(mem) if isinstance(e.ops[0], ast.NotIn) else mem

    def literal_as(self, o: Any, T: Type) -> Any:
        from holpy.syntax import parser
        try:
            return (o[0], parser.parse_term(f"({o[0].value}::{T})"), o[2])
        except Exception:
            return o

    def fit_empty(self, o: Any, want_set: Type | None) -> Any:
        """Give an open ``set()`` the set type ``want_set`` (if known)."""
        if want_set is not None and is_open_empty(o[1]) and elem_type(want_set) is not None:
            return (o[0], empty_set(elem_type(want_set)), o[2])
        return o

    def retype_sets(self, l: Any, r: Any) -> tuple[Any, Any]:
        """An open ``set()`` next to a set takes its type."""
        if is_open_empty(l[1]) and not is_open_empty(r[1]):
            l = self.fit_empty(l, r[1].get_type())
        elif is_open_empty(r[1]) and not is_open_empty(l[1]):
            r = self.fit_empty(r, l[1].get_type())
        return l, r

    def set_binop(self, e: ast.BinOp, l: Any, r: Any) -> Term | None:
        name = {ast.BitOr: "union", ast.BitAnd: "inter", ast.Sub: "diff"}.get(type(e.op))
        if name is None:
            return None
        if l[1].get_type() != r[1].get_type():
            raise PyProofError(f"{self.loc(e)}: type mismatch in `{ast.unparse(e)}`: "  # type: ignore[attr-defined]
                               f"{l[1].get_type()} and {r[1].get_type()}")
        return self.const_app(e, name, [l[1], r[1]])  # type: ignore[attr-defined]

    def set_compare(self, e: ast.Compare, l: Any, r: Any) -> Term | None:
        op = e.ops[0]
        if isinstance(op, ast.LtE):
            return self.const_app(e, "subset", [l[1], r[1]])  # type: ignore[attr-defined]
        if isinstance(op, ast.GtE):
            return self.const_app(e, "subset", [r[1], l[1]])  # type: ignore[attr-defined]
        if isinstance(op, (ast.Lt, ast.Gt)):
            raise PyProofError(f"{self.loc(e)}: strict subset `{ast.unparse(e)}` is not "  # type: ignore[attr-defined]
                               "supported; write `S <= T` and `S != T`")
        return None

    def no_open_empty(self, t: Term, node: ast.AST) -> Term:
        """Fail if a ``set()`` in ``t`` could not be given an element type."""
        for c in t.get_consts():
            if PLACEHOLDER in str(c.T):
                raise PyProofError(
                    f"{self.loc(node)}: cannot infer the element type of `set()` here; "  # type: ignore[attr-defined]
                    "annotate it by combining it with a typed set, or write the explicit "
                    "form `Set[T]()`, e.g. `Set[nat]()`")
        return t


def eta_lambda(x: Var, body: Term) -> Term:
    """``λx. f x`` is written ``f`` when ``x`` is not free in ``f`` (the form the library's
    lemmas about ``image f s`` match)."""
    if isinstance(body, Comb) and body.arg == x and not body.fun.occurs_var(x):
        return body.fun
    return Lambda(x, body)


def TypeFun(*ts: Type) -> Type:
    from holpy.kernel.type import TFun
    return TFun(*ts)


# introduction forms for sets: A ⊆ B from ∀x. x ∈ A ⟶ x ∈ B; A = B from two inclusions or
# from ∀x. x ∈ A ⟷ x ∈ B
for _lemma in ("subsetI", "subset_antisym", "set_equal_iff"):
    register_intro(_lemma)
for _lemma in ("member_inter_iff", "member_union_iff", "member_diff", "member_insert"):
    register_simp(_lemma)  # by(auto) unfolds membership in a combined set
