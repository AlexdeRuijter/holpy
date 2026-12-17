"""Numeric casts: ``nat`` ⊂ ``int`` ⊂ ``real``.

A value of a narrower type next to a wider one is cast up without being asked: pyproof
reads ``x <= m - 1`` (``x: real``, ``m: nat``) as ``x <= of_nat m - 1``, casting the
leaves of the arithmetic (Lean does the same), so ``-`` is the subtraction of the wider
type. ``real(e)`` and ``int(e)`` cast explicitly, the whole value: ``real(m - 1)`` is
``of_nat (m - 1)``, with nat's truncated subtraction. Casting down is never automatic:
``int(x)`` of a real is an error that asks for ``floor``/``ceil``/``round``, since each
gives a different value.

Upcasts are the library's embeddings: ``of_nat`` (``nat ⇒ 'a``) and ``of_int``
(``int ⇒ real``). A rational type joins the chain between ``int`` and ``real`` once the
library has one.
"""

from __future__ import annotations

from holpy.kernel import theory
from holpy.kernel.term import Const, Term
from holpy.kernel.type import TFun, Type

#: the numeric types, narrowest first
CHAIN = ("nat", "int", "real")


def rank(T: Type) -> int | None:
    s = str(T)
    return CHAIN.index(s) if s in CHAIN else None


def can_cast(src: Type, dst: Type) -> bool:
    """Is ``src`` strictly narrower than ``dst`` in the chain?"""
    a, b = rank(src), rank(dst)
    return a is not None and b is not None and a < b


def cast(t: Term, T: Type) -> Term:
    """``t`` (a narrower numeric type) as a value of ``T``."""
    S = t.get_type()
    if S == T:
        return t
    if str(S) == "nat":
        return Const("of_nat", TFun(S, T))(t)
    if str(S) == "int" and str(T) == "real" and theory.thy.has_term_sig("of_int"):
        return Const("of_int", TFun(S, T))(t)
    raise ValueError(f"no cast from {S} to {T}")
