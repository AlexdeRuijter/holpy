"""Tests for the LaTeX of statements: what is written, and that no difference is lost."""

from __future__ import annotations

import random
import unittest
from collections import defaultdict
from dataclasses import replace

from holpy._paths import library_dir
from holpy.kernel.term import Eq, Term, Var
from holpy.kernel.type import TVar
from holpy.logic import basic, context
from holpy.reader.latex import Entry, Notation, Statement, statement, term_latex, type_latex
from holpy.reader.tests.changes import changes, normal, visible
from holpy.syntax import parser


def props(theory_name: str) -> dict[str, Term]:
    basic.load_theory(theory_name)
    return {item.name: item.prop for item in basic.load_theory_cache(theory_name)["content"]
            if item.error is None and getattr(item, "prop", None) is not None}


def as_seen(st: Statement) -> str:
    return visible(" ; ".join([*(", ".join(names) + " : " + T for names, T in st.variables), "-",
                               *st.assumptions, "=>", st.conclusion]))


def hidden(statements: dict[str, Term], notation: Notation, each: int) -> tuple[int, list[str]]:
    """Change every statement in ``each`` ways. The number of changes, and those that do not
    show."""
    pool = defaultdict(set)
    for prop in statements.values():
        for c in prop.get_consts():
            pool[c.T].add(c.name)
    names = {T: sorted(found) for T, found in pool.items()}
    choose, count, out = random.Random(1), 0, []
    for name, prop in statements.items():
        if prop.size() > 100:
            continue
        before, all_changes = as_seen(statement(prop, notation)), list(changes(prop, names))
        for kind, changed in choose.sample(all_changes, min(each, len(all_changes))):
            count += 1
            if as_seen(statement(changed, notation)) == before and normal(changed) != normal(prop):
                out.append(f"{name}: {kind}: {changed}")
    return count, out


class LatexTest(unittest.TestCase):
    def check(self, theory: str, variables: dict[str, str], tests: dict[str, str]) -> None:
        context.set_context(theory, vars=variables)
        for text, tex in tests.items():
            with self.subTest(text):
                self.assertEqual(visible(term_latex(parser.parse_term(text))), visible(tex))

    def test_what_a_printed_formula_leaves_out_is_written(self) -> None:
        self.check("transcendentals", {"m": "nat", "n": "nat", "x": "real", "y": "real"}, {
            "m - n": r"m \mathbin{\dot{-}} n",
            "x - y": "x - y",
            "of_nat n * x": r"{n}_{\mathbb{R}} \cdot x",
            "Suc n": "n + 1",
            "!k. k < n": r"\forall k : \mathbb{N}.\; k < n",
        })

    def test_types(self) -> None:
        context.set_context("pair")
        for text, tex in {
                "'X => 'X => bool": r"X \times X \to \mathrm{Prop}",
                "('X, 'X) prod => bool": r"(X \times X) \to \mathrm{Prop}",
                "nat => 'X => nat": r"\mathbb{N} \times X \to \mathbb{N}",
                "('X => nat) => nat": r"(X \to \mathbb{N}) \to \mathbb{N}",
                "('X => nat) => ('X => nat)": r"(X \to \mathbb{N}) \to (X \to \mathbb{N})",
                "('X => nat) => ('X => nat) => bool":
                    r"(X \to \mathbb{N}) \times (X \to \mathbb{N}) \to \mathrm{Prop}"}.items():
            with self.subTest(text):
                T = parser.parse_type(text)
                self.assertEqual(type_latex(T, Notation.load(), letters=frozenset("X")), tex)
        # a variable of the same name keeps the letter
        x = Var("X", TVar("X"))
        self.assertEqual(statement(Eq(x, x), Notation.load()).variables,
                         ((("X",), r"\tau_{\mathrm{X}}"),))

    def test_parentheses(self) -> None:
        self.check("real", {"x": "real", "y": "real", "z": "real", "p": "bool", "q": "bool"}, {
            "x - (y - z)": "x - (y - z)",
            "x - y - z": "x - y - z",
            "(x + y) * z": r"(x + y) \cdot z",
            "(p --> q) --> p": r"(p \Rightarrow q) \Rightarrow p",
            "p --> q --> p": r"p \Rightarrow q \Rightarrow p",
            "~(p & q)": r"\neg (p \land q)",
        })

    def test_a_notation_in_words(self) -> None:
        notation = Notation.load()
        notation.constants["finite"] = Entry(r"#1 \text{ is finite}", 50, (51,), says="no more")
        notation.constants["image"] = Entry("#1[#2]", partial=r"#1[\cdot]")
        notation.prefixes, notation.whole = {"seq", "has"}, {"has_sup"}
        context.set_context("real", vars={"A": "nat set", "f": "nat => nat"})
        for text, tex in {"finite A & ~finite (image f A)":
                          r"A \text{ is finite} \land \neg (f[A] \text{ is finite})",
                          "image f = image f": r"f[\cdot] = f[\cdot]"}.items():
            self.assertEqual(visible(term_latex(parser.parse_term(text), notation)), visible(tex))
        self.assertEqual(notation.name("seq_lim"), r"\operatorname{lim}")
        self.assertEqual(notation.name("has_sup"), r"\operatorname{has-sup}")

    def test_the_whole_library_is_written(self) -> None:
        notation, count = Notation.load(), 0
        for file in sorted(library_dir().glob("*.json")):
            for prop in props(file.stem).values():
                statement(prop, notation)
                count += 1
        self.assertGreater(count, 5000)

    def test_a_change_of_a_statement_shows(self) -> None:
        for name in ("logic_base", "nat", "set", "sums", "limits", "probability"):
            with self.subTest(name):
                count, found = hidden(props(name), Notation.load(), 3)
                self.assertGreater(count, 10)
                self.assertEqual(found, [])

    def test_the_test_sees_a_notation_that_hides_something(self) -> None:
        notation = Notation.load()
        plus = notation.find("plus", "nat_plus")
        less_eq = notation.find("less_eq", "nat_less_eq")
        for name, bad in (("plus", replace(plus, args=())), ("less", less_eq)):
            with self.subTest(name):
                broken = Notation({**notation.constants, "nat_" + name: bad, name: bad},
                                  notation.types)
                self.assertNotEqual(hidden(props("nat"), broken, 20)[1], [])


if __name__ == "__main__":
    unittest.main()
