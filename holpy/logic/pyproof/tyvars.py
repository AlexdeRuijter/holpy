"""Comparing statements up to renaming of type variables.

A proof source names its type variable ``T`` while the library says ``'a``; the statements
are the same theorem. :func:`equal_up_to_tyvars` renames the type variables of one term by
position of first occurrence and compares.
"""

from __future__ import annotations

from holpy.kernel.term import Abs, Comb, Const, Term, Var
from holpy.kernel.type import TConst, TVar, Type


def _types(t: Term, out: list[str]) -> None:
    """Type variable names in order of first occurrence (terms, then their types)."""
    def ty(T: Type) -> None:
        if isinstance(T, TVar):
            if T.name not in out:
                out.append(T.name)
        elif isinstance(T, TConst):
            for a in T.args:
                ty(a)
    if t.is_var() or t.is_const():
        ty(t.T)
    elif t.is_comb():
        _types(t.fun, out)
        _types(t.arg, out)
    elif t.is_abs():
        ty(t.var_T)
        _types(t.body, out)


def _rename_type(T: Type, m: dict[str, str]) -> Type:
    if isinstance(T, TVar):
        return TVar(m.get(T.name, T.name))
    if isinstance(T, TConst):
        return TConst(T.name, *[_rename_type(a, m) for a in T.args])
    return T


def rename_tyvars(t: Term, m: dict[str, str]) -> Term:
    """``t`` with type variable names replaced according to ``m``."""
    if t.is_var():
        return Var(t.name, _rename_type(t.T, m))
    if t.is_const():
        return Const(t.name, _rename_type(t.T, m))
    if t.is_comb():
        return Comb(rename_tyvars(t.fun, m), rename_tyvars(t.arg, m))
    if t.is_abs():
        return Abs(t.var_name, _rename_type(t.var_T, m), rename_tyvars(t.body, m))
    return t


def equal_up_to_tyvars(a: Term, b: Term) -> bool:
    """True if ``a`` and ``b`` are equal after a bijective renaming of type variables."""
    va: list[str] = []
    vb: list[str] = []
    _types(a, va)
    _types(b, vb)
    if len(va) != len(vb):
        return False
    return rename_tyvars(a, dict(zip(va, vb))) == b
