"""Operators on the carrier type of a structure, read inside the structure's body.

Inside ``class IdemSemiring(Structure[T])`` the operator ``x + y`` on values of type ``T``
means the operation declared as ``def __add__(x: T, y: T) -> T: ...`` (or ``__add__ = add``),
``x <= y`` means ``__le__``, and so on. Outside the structure operators keep the meaning
HolPy gives them on the concrete type. Using an operator on the carrier without declaring
its dunder is an error that names the missing stub.
"""

from __future__ import annotations

import ast

from holpy.kernel.term import Term
from holpy.logic.pyproof.errors import PyProofError

BINARY = {ast.Add: "__add__", ast.Sub: "__sub__", ast.Mult: "__mul__",
          ast.MatMult: "__matmul__", ast.BitOr: "__or__", ast.BitAnd: "__and__"}
COMPARE = {ast.Lt: "__lt__", ast.LtE: "__le__", ast.Gt: "__gt__", ast.GtE: "__ge__"}
SYMBOL = {"__add__": "+", "__sub__": "-", "__mul__": "*", "__matmul__": "@", "__or__": "|",
          "__and__": "&", "__lt__": "<", "__le__": "<=", "__gt__": ">", "__ge__": ">="}


class _Carriers:
    """Mixed into the term reader; ``carriers`` and ``operators`` are set per structure."""

    def missing_operator(self, node: ast.AST, dunder: str) -> PyProofError:
        return PyProofError(
            f"{self.loc(node)}: the operator `{SYMBOL[dunder]}` is used on the carrier type of "  # type: ignore[attr-defined]
            f"structure {self.struct_name}, which declares no `{dunder}`; add "  # type: ignore[attr-defined]
            f"`def {dunder}(x: T, y: T) -> ...: ...` (or `{dunder} = <operation>`) to it")

    def struct_operator(self, e: ast.expr) -> Term | None:
        if isinstance(e, ast.BinOp) and type(e.op) in BINARY:
            dunder, left, right = BINARY[type(e.op)], e.left, e.right
        elif (isinstance(e, ast.Compare) and len(e.ops) == 1 and type(e.ops[0]) in COMPARE):
            dunder, left, right = COMPARE[type(e.ops[0])], e.left, e.comparators[0]
        else:
            return None
        l, r = self.operand(left), self.operand(right)  # type: ignore[attr-defined]
        if l[1].get_type() not in self.carriers and r[1].get_type() not in self.carriers:  # type: ignore[attr-defined]
            return None
        if l[1].get_type() != r[1].get_type():
            raise PyProofError(f"{self.loc(e)}: type mismatch in `{ast.unparse(e)}`: "  # type: ignore[attr-defined]
                               f"{l[1].get_type()} and {r[1].get_type()}")
        op = self.operators.get(dunder)  # type: ignore[attr-defined]
        if op is not None:
            return op(l[1], r[1])  # type: ignore[no-any-return]
        swap = {"__gt__": "__lt__", "__ge__": "__le__"}.get(dunder)
        if swap is not None and swap in self.operators:  # type: ignore[attr-defined]
            return self.operators[swap](r[1], l[1])  # type: ignore[attr-defined,no-any-return]
        raise self.missing_operator(e, dunder)

    def carrier_relation(self, rel: str, l: Term, r: Term) -> Term:
        """``a < b`` / ``a <= b`` in a chain on the carrier."""
        dunder = "__lt__" if rel == "<" else "__le__"
        op = self.operators.get(dunder)  # type: ignore[attr-defined]
        if op is None:
            raise self.missing_operator(self.tree, dunder)  # type: ignore[attr-defined]
        return op(l, r)  # type: ignore[no-any-return]

