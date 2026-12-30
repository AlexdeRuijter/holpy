"""Statements changed in one place, for the test that every change shows in the LaTeX."""

from __future__ import annotations

import re
from typing import Iterator, Mapping, Sequence

from holpy.data import nat
from holpy.kernel.term import Abs, And, Bound, Comb, Const, Term, Var
from holpy.kernel.type import BoolType, TFun, Type
from holpy.reader.latex import conjuncts

_NEG = TFun(BoolType, BoolType)


def places(t: Term, binders: tuple[Type, ...] = ()) -> Iterator[tuple[tuple[str, ...], Term,
                                                                        tuple[Type, ...]]]:
    """Every subterm, with the way to it and the types of the binders around it."""
    def walk(t, way, binders):
        yield way, t, binders
        if t.is_comb():
            yield from walk(t.fun, (*way, "fun"), binders)
            yield from walk(t.arg, (*way, "arg"), binders)
        elif t.is_abs():
            yield from walk(t.body, (*way, "body"), (t.var_T, *binders))
    yield from walk(t, (), binders)


def put(t: Term, way: Sequence[str], new: Term) -> Term:
    """``t`` with the subterm at ``way`` replaced."""
    if not way:
        return new
    if way[0] == "fun":
        return Comb(put(t.fun, way[1:], new), t.arg)
    if way[0] == "arg":
        return Comb(t.fun, put(t.arg, way[1:], new))
    return Abs(t.var_name, t.var_T, put(t.body, way[1:], new))


def visible(tex: str) -> str:
    """What is left of LaTeX in print: without spaces, and without braces that only group."""
    tex = re.sub(r"\\[,;! ]|\s|\\mathbin(?=\{)", "", tex.replace(r"\\", "|newline|"))
    out, keep = "", []
    for i, c in enumerate(tex):
        escaped = tex[i - 1:i] == "\\"
        if c == "{" and not escaped:
            keep.append(bool(re.search(r"([_^}]|\\(frac|sqrt|operatorname|wide\w+|overline|math\w+|text|dot|begin|end))$", tex[:i])))
            out += c if keep[-1] else ""
        elif c == "}" and not escaped:
            out += c if keep.pop() else ""
        else:
            out += c
    return out


def normal(t: Term) -> Term:
    """``t`` with ``f`` for every ``x ↦ f x``, ``n + 1`` for the successor of ``n``, and one way to
    bracket ``A ∧ B ∧ C``: the pairs that the reader writes alike. Names of bound variables do not count for ``==``."""
    if t.is_comb("Suc", 1):
        return nat.plus(normal(t.arg), nat.one)
    if t.is_conj():
        return And(*(normal(p) for p in conjuncts(t)))
    if t.is_comb():
        return Comb(normal(t.fun), normal(t.arg))
    if t.is_abs():
        body = normal(t.body)
        if body.is_comb() and body.arg.is_bound() and body.arg.n == 0 and \
                not _has_bound(body.fun, 0):
            return _lower(body.fun)
        return Abs(t.var_name, t.var_T, body)
    return t


def _has_bound(t: Term, n: int) -> bool:
    if t.is_comb():
        return _has_bound(t.fun, n) or _has_bound(t.arg, n)
    return _has_bound(t.body, n + 1) if t.is_abs() else t.is_bound() and t.n == n


def _lower(t: Term, n: int = 0) -> Term:
    if t.is_comb():
        return Comb(_lower(t.fun, n), _lower(t.arg, n))
    if t.is_abs():
        return Abs(t.var_name, t.var_T, _lower(t.body, n + 1))
    return Bound(t.n - 1) if t.is_bound() and t.n > n else t


def _type(t: Term, binders: Sequence[Type]) -> Type:
    for T in binders:
        t = Abs("_", T, t)
    T = t.get_type()
    for _ in binders:
        T = T.args[1]
    return T


def changes(prop: Term, pool: Mapping[Type, Sequence[str]]) -> Iterator[tuple[str, Term]]:
    """``prop`` changed in one place, with the kind of the change. Every result has a type.

    ``pool`` has, for a type, the names of the constants at that type.
    """
    found = list(places(prop))
    typed = [(way, t, binders, _type(t, binders)) for way, t, binders in found]
    for way, t, binders, T in typed:
        if t.is_const():
            for name in pool.get(t.T, ()):
                if name != t.name:
                    yield "constant", put(prop, way, Const(name, t.T))
        if t.is_comb() and t.fun.is_comb():
            op, a, b = t.fun.fun, t.fun.arg, t.arg
            A, B = _type(a, binders), _type(b, binders)
            if A == B:
                yield "swapped", put(prop, way, op(b, a))
            if A == B == T:
                for side, inner in ((0, a), (1, b)):
                    if inner.is_comb() and inner.fun.is_comb() and \
                            _type(inner.fun.fun, binders) == _type(op, binders):
                        op2, c, d = inner.fun.fun, inner.fun.arg, inner.arg
                        new = op2(c, op(d, b)) if side == 0 else op2(op(a, c), d)
                        yield "parentheses", put(prop, way, new)
        if t.is_comb() and t.arg.is_comb():
            # f (g a b) and g (f a) b, such as -(a * b) and -a * b, or f (g a) and g (f a)
            f, inner = t.fun, t.arg
            g = inner.fun
            if inner.fun.is_comb():
                a = inner.fun.arg
                if _type(a, binders) == _type(inner, binders) == _type(f, binders).args[0]\
                        and T == _type(a, binders):
                    yield "scope", put(prop, way, g.fun(f(a), inner.arg))
            if _type(f, binders) == _type(g, binders) and T == _type(inner, binders):
                yield "order", put(prop, way, g(f(inner.arg)))
        if t.is_comb() and t.arg.is_abs() and t.arg.body.is_comb() and t.arg.body.fun.is_comb():
            # ∀x. A ∧ B and (∀x. A) ∧ B
            op, a, b = t.arg.body.fun.fun, t.arg.body.fun.arg, t.arg.body.arg
            if not _has_bound(op, 0) and not _has_bound(b, 0) and \
                    _type(t, binders) == _type(a, (t.arg.var_T, *binders)) == \
                    _type(b, (t.arg.var_T, *binders)):
                yield "scope", put(prop, way, _lower(op)(
                    t.fun(Abs(t.arg.var_name, t.arg.var_T, a)), _lower(b)))
        if t.is_implies():
            yield "assumption left out", put(prop, way, t.arg)
        if T == BoolType:
            yield "negated", put(prop, way, Const("neg", _NEG)(t))
        if t.is_bound():
            for n, U in enumerate(binders):
                if n != t.n and U == T:
                    yield "variable", put(prop, way, Bound(n))
        # another part of the statement in this place, or a new variable
        closed = {s for _, s, _, U in typed if U == T and not s.is_open()} - {t}
        for s in sorted(closed, key=str)[:6]:
            yield "part", put(prop, way, s)
        yield "variable", put(prop, way, Var("x", T))

