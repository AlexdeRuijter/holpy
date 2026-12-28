"""Cases from a pilot of proof-writing agents: each test is a step one of them wrote."""

from __future__ import annotations

import unittest
from unittest import mock

from holpy.logic import basic
from holpy.pyproof import L, PyProofError, by, compile_source, show, theorem  # noqa: F401
from holpy.pyproof import registries
from holpy.syntax.settings import settings


def compile_in(theory: str, src: str):  # type: ignore[no-untyped-def]
    basic.load_theory(theory)
    return compile_source(src, filename="t.py", theory_name=theory, namespace={})


@theorem(theory="nat")
def zero_plus(n: nat):  # noqa: F821
    show(0 + n == n)
    assert 0 + n == n, by(L.nat_plus_def_1)


@theorem(theory="nat")
def uses_zero_plus(n: nat):  # noqa: F821
    show(n + 0 == n)
    assert n + 0 == n, by(zero_plus)  # rewrites the wrong way round: an error, not a crash


class PilotTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)

    def test_tuple_of_lemmas_rewrites_in_turn(self) -> None:
        ct = compile_in("nat", "def f(n: nat):\n    show(n + 0 == n)\n"
                               "    assert n + 0 == n, by((L.add_comm, L.nat_plus_def_1))\n")
        self.assertEqual(str(ct.prop), "n + 0 = n")

    def test_single_forall_lemma_that_does_not_close_gives_an_error_not_a_crash(self) -> None:
        basic.load_theory("nat")
        with self.assertRaisesRegex(PyProofError, "zero_plus does not rewrite n \\+ 0") as cm:
            uses_zero_plus.compile()
        self.assertNotIn("internal error", str(cm.exception))


    def test_no_backward_rewrite_with_a_bare_variable_on_the_right(self) -> None:
        # `0 + ?n = ?n` backwards would rewrite every subterm t to 0 + t
        src = ("def f(n: nat, m: nat):\n    show(n * m == m * n)\n"
               "    assert n * m == m * n, by(L.nat_plus_def_1)\n")
        with self.assertRaisesRegex(PyProofError, "nat_plus_def_1 does not rewrite n \\* m"):
            compile_in("nat", src)

    def test_a_numeral_definition_is_named_when_a_pattern_fails(self) -> None:
        head = "def f(n: nat):\n    show(1 + n == Suc(0 + n))\n"
        with self.assertRaisesRegex(PyProofError, r"defined by nat_one_def"):
            compile_in("nat", head + "    assert 1 + n == Suc(0 + n), by(L.nat_plus_def_2)\n")
        ct = compile_in("nat", head + "    assert 1 + n == Suc(0 + n), "
                                      "by(L.nat_one_def, L.nat_plus_def_2)\n")
        self.assertEqual(str(ct.prop), "1 + n = Suc (0 + n)")


    def test_literal_arithmetic_takes_the_type_of_its_neighbour(self) -> None:
        ct = compile_in("real", "def f(x: real):\n    show(x + (1 + 1) == x + 2)\n"
                                "    assert x + (1 + 1) == x + 2, by(auto)\n")
        self.assertEqual(str(ct.prop), "x + (1 + 1) = x + 2")

    def test_literal_argument_takes_the_type_fixed_by_the_other_arguments(self) -> None:
        ct = compile_in("real", "def f(x: real):\n    show(plus(x, 1) == x + 1)\n"
                                "    assert plus(x, 1) == x + 1, by(auto)\n")
        self.assertEqual(str(ct.prop), "x + 1 = x + 1")

    def test_a_literal_alone_is_nat(self) -> None:
        ct = compile_in("nat", "def f():\n    show(1 + 1 == 2)\n    assert 1 + 1 == 2, by(auto)\n")
        self.assertEqual(str(ct.prop), "(1::nat) + 1 = 2")

    def test_an_unknown_function_name_is_reported_with_the_nearest_constants(self) -> None:
        with self.assertRaisesRegex(PyProofError, "`real_plus` is not a constant"):
            compile_in("real", "def f(x: real):\n    show(real_plus(x, 1) == x + 1)\n"
                               "    assert real_plus(x, 1) == x + 1, by(auto)\n")


    def test_chain_literals_take_the_type_of_the_chain(self) -> None:
        ct = compile_in("real", "def f(x: real):\n    given(h=x <= 2)\n    show(x <= 1 + 1)\n"
                                "    assert x <= 2 == 1 + 1, by(h, auto)\n")
        self.assertEqual(str(ct.prop), "x <= 2 --> x <= 1 + 1")

    def test_chain_of_terms_of_different_types_is_reported_not_a_kernel_error(self) -> None:
        with self.assertRaisesRegex(PyProofError, r"t.py:3: type mismatch in the chain "
                                                  r"`x <= n == 2`: `x` has type real, `n` has "
                                                  r"type real set"):
            compile_in("real", "def f(x: real, n: Set[real]):\n    show(x <= 2)\n"
                               "    assert x <= n == 2, by(sorry, sorry)\n")

    def test_chain_casts_a_nat_term_up(self) -> None:
        ct = compile_in("real", "def f(x: real, n: nat):\n    show(x <= 2)\n"
                                "    assert x <= n == 2, by(sorry, sorry)\n")
        self.assertIn("x <= of_nat n", [str(g.claim) for g in ct.gaps])


    def test_unbracketed_disjunction_of_comparisons_gets_the_bracketed_form(self) -> None:
        src = ("def f(u: real, v: real):\n    given(t=(u <= v) | (v <= u))\n"
               "    show(min(u, v) <= max(u, v))\n    if u <= v | v <= u:\n"
               "        assert min(u, v) <= max(u, v), by(sorry)\n")
        with self.assertRaisesRegex(PyProofError, r"t.py:4: Python reads `u <= v \| v <= u` as "
                                                  r"the chain `u <= \(v \| v\) <= u`.*write "
                                                  r"`\(u <= v\) \| \(v <= u\)`"):
            compile_in("real", src)


    def test_an_elif_body_left_as_ellipsis_is_an_unproved_gap(self) -> None:
        ct = compile_in("real", "def f(u: real, v: real):\n    given(t=(u <= v) | (v <= u))\n"
                                "    show((u <= v) | (v <= u))\n    if u <= v:\n"
                                "        assert (u <= v) | (v <= u), by(auto)\n"
                                "    elif v <= u:\n        ...\n")
        self.assertEqual(ct.status, "unproved")
        self.assertEqual([(g.lineno, g.kind, str(g.claim)) for g in ct.gaps],
                         [(7, "unproved", "v <= u --> u <= v | v <= u")])

    def test_an_else_body_left_as_ellipsis_is_an_unproved_gap(self) -> None:
        ct = compile_in("real", "def f(u: real, v: real):\n    show((u <= v) | (v <= u))\n"
                                "    if u <= v:\n        assert (u <= v) | (v <= u), by(auto)\n"
                                "    else:\n        ...\n")
        self.assertEqual([g.kind for g in ct.gaps], ["unproved"])

    def test_both_branches_as_ellipsis_is_an_error(self) -> None:
        with self.assertRaisesRegex(PyProofError, "both branches are `...`"):
            compile_in("real", "def f(u: real, v: real):\n    show((u <= v) | (v <= u))\n"
                               "    if u <= v:\n        ...\n    else:\n        ...\n")


    def test_linarith_splits_nested_min_and_max(self) -> None:
        ct = compile_in("real", "def f(x: real, y: real, z: real):\n"
                                "    show(min(min(x, y), z) <= min(x, min(y, z)))\n"
                                "    assert min(min(x, y), z) <= min(x, min(y, z)), by(linarith)\n")
        self.assertEqual(ct.status, "proved")
        ct = compile_in("real", "def f(x: real, y: real):\n"
                                "    show(abs(abs(x) - abs(y)) <= abs(x - y))\n"
                                "    assert abs(abs(x) - abs(y)) <= abs(x - y), by(linarith)\n")
        self.assertEqual(ct.status, "proved")

    def test_linarith_says_when_it_reaches_the_split_bound(self) -> None:
        terms = " + ".join(f"min(a{i}, b{i})" for i in range(7))
        params = ", ".join(f"a{i}: real, b{i}: real" for i in range(7))
        with self.assertRaisesRegex(PyProofError, "gave up after 5 nested case splits"):
            compile_in("real", f"def f({params}):\n    show({terms} <= 0)\n"
                               f"    assert {terms} <= 0, by(linarith)\n")


    def test_auto_uses_a_disjunction_with_the_negation_of_one_side(self) -> None:
        ct = compile_in("real", "def f(u: real, v: real, w: real):\n"
                                "    given(h1=(u <= v) | (w <= u), h2=~(u <= v))\n"
                                "    show(w <= u)\n    assert w <= u, by(auto)\n")
        self.assertEqual(ct.status, "proved")

    def test_auto_splits_on_a_disjunctive_fact(self) -> None:
        ct = compile_in("real", "def f(x: real, y: real, z: real):\n"
                                "    given(h=(x <= y) | (x <= z))\n"
                                "    show(x <= max(y, z))\n    assert x <= max(y, z), by(auto)\n")
        self.assertEqual(ct.status, "proved")


    def test_real_min_and_max_lemmas(self) -> None:
        ct = compile_in("real", "def f(x: real, y: real, z: real):\n"
                                "    show(min(min(x, y), z) == min(z, min(x, y)))\n"
                                "    assert min(min(x, y), z) == min(z, min(x, y)), "
                                "by(L.real_min_comm)\n")
        self.assertEqual(ct.status, "proved")
        for name in ("real_max_comm", "real_min_assoc", "real_max_assoc", "real_max_le"):
            from holpy.kernel import theory
            self.assertTrue(theory.thy.has_theorem(name), name)

    def test_a_cited_equation_is_accepted_either_way_round(self) -> None:
        ct = compile_in("real", "def f(x: real, y: real):\n    given(h=x == y)\n"
                                "    show(y == x)\n    assert y == x, by(h)\n")
        self.assertEqual(ct.status, "proved")


    def test_a_missing_transitivity_registration_says_how_to_register(self) -> None:
        src = ("def f(u: int, v: int, w: int):\n    given(h1=u <= v, h2=v <= w)\n"
               "    show(u <= w)\n    assert u <= v <= w, by(h1, h2)\n")
        with mock.patch.dict(registries.TRANS):
            del registries.TRANS["int", "<=", "<="]
            with self.assertRaisesRegex(PyProofError, r"no transitivity lemma registered for "
                                                      r"`<=` then `<=` on int.*\n.*"
                                                      r"register_transitivity\('int', '<=', '<='"):
                compile_in("int", src)


    def test_a_chain_link_that_is_no_rewrite_is_proved_as_a_step(self) -> None:
        # `==` link by an antisymmetry lemma and two facts, between compound terms
        ct = compile_in("real", "def f(x: real, y: real):\n"
                                "    given(h1=min(x, y) <= min(y, x), h2=min(y, x) <= min(x, y))\n"
                                "    show(min(x, y) == min(y, x) + 0)\n"
                                "    assert min(x, y) == min(y, x) == min(y, x) + 0, "
                                "by((L.real_le_antisym, h1, h2), L.real_add_rid)\n")
        self.assertEqual(ct.status, "proved")


if __name__ == "__main__":
    unittest.main()
