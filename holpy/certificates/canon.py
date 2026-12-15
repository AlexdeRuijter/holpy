"""Canonical text of a kernel term, and its hash.

The text is built from the term's structure alone: constants and free variables carry their
full type, bound variables are de Bruijn indices, and binder names are left out. It therefore
does not change with the printer, with optional notation, or with how a JSON file breaks a
statement into lines, and two statements that print alike at different types get different
texts.
"""

from __future__ import annotations

import hashlib

from holpy.kernel.term import Term
from holpy.kernel.type import Type

HASH_FORMAT = "holpy-sexp-1"


def type_text(T: Type) -> str:
    """``(T fun (T real) (T bool))`` for ``real ⇒ bool``; ``(V a)`` for a type variable."""
    if T.is_tconst():
        return "(T " + " ".join([T.name] + [type_text(a) for a in T.args]) + ")"
    return f"(V {T.name})"


def term_text(t: Term) -> str:
    """The canonical text of ``t``. Schematic and ordinary free variables are both ``F``."""
    if t.is_svar() or t.is_var():
        return f"(F {t.name} {type_text(t.T)})"
    if t.is_const():
        return f"(C {t.name} {type_text(t.T)})"
    if t.is_comb():
        return f"(A {term_text(t.fun)} {term_text(t.arg)})"
    if t.is_abs():
        return f"(L {type_text(t.var_T)} {term_text(t.body)})"
    if t.is_bound():
        return f"(B {t.n})"
    raise TypeError(type(t).__name__)


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def statement_hash(prop: Term) -> str:
    """SHA-256 of the canonical text of a statement, prefixed by the format name."""
    return sha256_text(HASH_FORMAT + "\n" + term_text(prop))


__all__ = ["HASH_FORMAT", "sha256_text", "statement_hash", "term_text", "type_text"]
