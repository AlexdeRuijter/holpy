"""Round-trip tests for printing proof items with explicit types."""

from __future__ import annotations

import unittest

from holpy.data import list as hol_list
from holpy.data import set as hol_set
from holpy.kernel.term import Const, Eq, Lambda, SVar, Var
from holpy.kernel.type import BoolType, STVar, TFun, TVar, TyInst
from holpy.logic import basic, context, logic
from holpy.syntax import parser, printer


class ProofPrinterTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        basic.load_theory("logic_base")

    def test_typed_schematic_variable_parses(self) -> None:
        expected = SVar("P", TFun(TVar("a"), BoolType))
        self.assertEqual(parser.parse_term("(?P::'a => bool)"), expected)

    def test_proof_print_annotates_fresh_variable(self) -> None:
        term = Var("x", BoolType)
        with context.fresh_context(vars={}):
            text = printer.print_term(term, proof=True)
            self.assertEqual(text, "(x::bool)")
            self.assertEqual(parser.parse_term(text), term)

    def test_proof_print_annotates_fresh_schematic_variable(self) -> None:
        term = SVar("P", TFun(TVar("a"), BoolType))
        text = printer.print_term(term, proof=True)
        with context.fresh_context(vars={}):
            self.assertEqual(parser.parse_term(text), term)

    def test_proof_print_does_not_reuse_undeclared_context_cache(self) -> None:
        term = Var("z", BoolType)
        with context.fresh_context(vars={"z": BoolType}):
            self.assertEqual(printer.print_term(term, proof=True), "z")
        with context.fresh_context(vars={}):
            text = printer.print_term(term, proof=True)
            self.assertEqual(text, "(z::bool)")
            self.assertEqual(parser.parse_term(text), term)

    def test_proof_print_finds_a_place_for_types_under_brackets(self) -> None:
        """No type can be written on the head of ``{a}``, ``[a]``, an ``if`` or an image."""
        basic.load_theory("list")
        a, b = STVar("a"), STVar("b")
        f, v, w = SVar("f", TFun(a, b)), SVar("v", a), SVar("w", a)
        x, cond, s = Var("x", a), SVar("P", TFun(a, BoolType)), SVar("S", hol_set.setT(b))
        image = Const("image", TFun(TFun(a, b), hol_set.setT(a), hol_set.setT(b)))
        for term in (
            hol_set.mk_mem(f(v), hol_set.mk_literal_set([f(w)], b)),
            Eq(hol_list.mk_literal_list([f(v)], b), hol_list.mk_literal_list([f(w)], b)),
            Eq(f(v), logic.mk_if(SVar("c", BoolType), f(w), f(v))),
            Eq(image(Lambda(x, f(x)), hol_set.mk_collect(x, cond(x))), s),
        ):
            with context.fresh_context(vars={}):
                text = printer.print_term(term, proof=True)
                self.assertEqual(parser.parse_term(text), term, text)

    def test_tyinst_args_round_trip(self) -> None:
        tyinst = TyInst(a=TVar("a"))
        text = printer.print_str_args("subst_type", tyinst, None, proof=True)
        self.assertEqual(text, "{a: 'a}")
        self.assertEqual(parser.parse_args(TyInst, text), tyinst)


if __name__ == "__main__":
    unittest.main()
