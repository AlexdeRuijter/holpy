"""Tests for the definitions that the independent checker accepts.

Most of these are definitions that would make the logic inconsistent if they were accepted."""

from __future__ import annotations

import unittest

from holpy.replay import checker
from holpy.replay.checker import (BOOL, Term, Type, apply, arguments, bind, call, conjunction, equals,
                                  for_all, fun, implies, negation, type_constructor, type_variable,
                                  variable)

A, B = type_variable("a"), type_variable("b")
N, L, LL = (type_constructor("n", ()), type_constructor("list", (A,)),
            type_constructor("list", (type_constructor("list", (A,)),)))
LN = type_constructor("list", (N,))
TRUE, FALSE = checker.constant("true", BOOL), checker.constant("false", BOOL)


def c(name: str, T: Type) -> Term:
    return checker.constant(name, T)


class DefinitionsTest(unittest.TestCase):
    """The checker has the types n = zero | suc n and 'a list = nil | cons, ``false``, ``neg`` and
    ``conj``, and the overloaded constants ``r`` and ``s`` of type ``'a => bool``."""

    def setUp(self) -> None:
        self.checker = checker.Checker()
        self.d = self.checker.definitions
        for name, arity in (("n", 0), ("list", 1), ("new", 0), ("box", 1)):
            self.checker.declare_type(name, arity)
        two = fun(BOOL, fun(BOOL, BOOL))
        for name, T in (("false", BOOL), ("true", BOOL), ("neg", fun(BOOL, BOOL)), ("conj", two),
                        ("zero", N), ("suc", fun(N, N)), ("nil", L), ("cons", fun(A, fun(L, L))),
                        ("r", fun(A, BOOL)), ("s", fun(A, BOOL)), ("pair", fun(A, fun(B, BOOL)))):
            self.checker.declare_constant(name, T)
        self.d.overloaded |= {"r", "s", "pair"}
        self.zero, self.suc = c("zero", N), c("suc", fun(N, N))
        self.nil, self.cons = c("nil", L), c("cons", fun(A, fun(L, L)))
        self.define("datatype", N, self.zero, self.suc)
        self.define("datatype", L, self.nil, self.cons)

    def const(self, name: str, T: Type) -> Term:
        self.checker.declare_constant(name, T)
        return c(name, T)

    def define(self, word: str, *args: Type | Term | str) -> None:
        self.checker.define(word, list(args), lambda T: T, lambda t: t)

    def refuses(self, message: str, word: str, *args: Type | Term | str) -> None:
        with self.assertRaisesRegex(checker.Error, message):
            self.define(word, *args)

    def set_to(self, name: str, T: Type, value: Term) -> Term:
        """The equation ``name x = value``, for x the variable of ``value``."""
        x = next(iter(value.free), variable("x", T))
        return equals(apply(c(name, fun(T, BOOL)), x), value)

    # equations

    def test_a_constant_is_not_its_own_negation(self) -> None:
        k = self.const("k", BOOL)
        self.refuses("recursion may not end", "define", equals(k, negation(k)))

    def test_variables_and_types_come_from_the_left(self) -> None:
        k = self.const("k", fun(N, BOOL))
        x, y = variable("x", N), variable("y", N)
        self.refuses("only on the right", "define", equals(apply(k, x), equals(x, y)))
        a, b = variable("a", A), variable("b", A)
        one_value = for_all([a, b], equals(a, b))  # true at some types and false at others
        self.refuses("type variable is only on the right", "define", equals(apply(k, x), one_value))
        both = self.const("both", fun(N, fun(N, BOOL)))
        self.refuses("twice on the left", "define", equals(call(both, [x, x]), TRUE))

    def test_a_constant_is_defined_once(self) -> None:
        k = self.const("k", BOOL)
        self.define("define", equals(k, TRUE))
        self.refuses("defined twice", "define", equals(k, FALSE))
        same = self.const("same", fun(A, fun(A, BOOL)))
        self.refuses("before its definition", "define",
                     equals(c("equals", fun(A, fun(A, BOOL))), same))

    def test_a_statement_settles_what_it_speaks_about(self) -> None:
        k, user = self.const("k", BOOL), self.const("user", BOOL)
        self.define("define", equals(user, k))
        self.refuses("before its definition", "define", equals(k, TRUE))
        other = self.const("other", BOOL)
        self.checker.given("axiom", "ax", other)
        self.refuses("before its definition", "define", equals(other, FALSE))

    def test_a_statement_settles_what_is_behind_a_definition(self) -> None:
        # user stands for r at every type; then an axiom about user is one about r
        x = variable("x", A)
        user = self.const("user", fun(A, BOOL))
        self.define("define", equals(apply(user, x), apply(c("r", fun(A, BOOL)), x)))
        self.checker.given("axiom", "ax", apply(user, x))
        self.refuses("before its definition", "define", self.set_to("r", N, FALSE))

    def test_a_statement_at_one_type_settles_that_type(self) -> None:
        x = variable("x", A)
        user = self.const("user", fun(A, BOOL))
        self.define("define", equals(apply(user, x), apply(c("r", fun(A, BOOL)), x)))
        self.checker.given("axiom", "ax", apply(c("user", fun(N, BOOL)), variable("x", N)))
        self.define("define", self.set_to("r", BOOL, TRUE))
        self.refuses("before its definition", "define", self.set_to("r", N, FALSE))

    def test_recursion_is_on_parts(self) -> None:
        f = self.const("f", fun(N, fun(N, BOOL)))
        m, n = variable("m", N), variable("n", N)
        base = equals(call(f, [self.zero, n]), TRUE)

        def step(*args: Term) -> Term:
            return equals(call(f, [apply(self.suc, m), n]), negation(call(f, list(args))))

        for args in ((apply(self.suc, m), n), (n, m), (m,)):
            if len(args) == 2:
                self.refuses("may not end", "define", base, step(*args))
        self.refuses("two equations fit", "define", base, equals(call(f, [m, n]), FALSE))
        self.define("define", base, step(m, apply(self.suc, n)))

    def test_recursion_under_a_binder_is_seen(self) -> None:
        f, m = self.const("f", fun(N, BOOL)), variable("m", N)
        for body in (for_all([m], apply(f, m)), equals(f, f)):
            self.refuses("may not end", "define", equals(apply(f, variable("x", N)), negation(body)))

    def test_only_constructors_are_patterns(self) -> None:
        f, g = self.const("f", fun(N, BOOL)), self.const("g", fun(N, N))
        self.refuses("not a pattern", "define", equals(apply(f, apply(g, self.zero)), TRUE))

    # overloading

    def test_no_circle_through_another_constant(self) -> None:
        # q rests on r at n; r at n is then defined as the negation of q
        q = self.const("q", BOOL)
        self.define("define", equals(q, apply(c("r", fun(N, BOOL)), self.zero)))
        self.refuses("before its definition", "define", self.set_to("r", N, negation(q)))

    def test_no_circle_through_a_type_variable(self) -> None:
        x = variable("x", A)
        user = self.const("user", fun(A, BOOL))
        self.define("define", equals(apply(user, x), apply(c("r", fun(A, BOOL)), x)))
        at_n = apply(c("user", fun(N, BOOL)), variable("x", N))
        self.refuses("before its definition", "define", self.set_to("r", N, negation(at_n)))
        # and with two overloaded constants
        self.define("define", self.set_to("s", N, negation(at_n)))
        self.refuses("before its definition", "define",
                     self.set_to("r", N, apply(c("s", fun(N, BOOL)), variable("x", N))))

    def test_open_uses_are_at_smaller_types(self) -> None:
        x = variable("x", L)
        some = apply(c("r", fun(A, BOOL)), variable("y", A))
        self.define("define", self.set_to("s", L, bind_all(some, x)))
        self.define("define", self.set_to("r", L, bind_all(
            apply(c("s", fun(A, BOOL)), variable("y", A)), x)))
        # pair at (n, 'b) through pair at ('b, n): the type does not get smaller
        y, z = variable("x", N), variable("y", B)
        self.refuses("not smaller", "define", equals(
            call(c("pair", fun(N, fun(B, BOOL))), [y, z]),
            negation(call(c("pair", fun(B, fun(N, BOOL))), [z, y]))))

    def test_instances_do_not_overlap(self) -> None:
        self.define("define", self.set_to("r", LN, TRUE))
        self.refuses("defined twice", "define", self.set_to("r", L, FALSE))
        self.define("define", self.set_to("r", N, FALSE))
        k = self.const("k", fun(L, BOOL))
        x = variable("x", L)
        self.refuses("some instances", "define", equals(apply(k, x), apply(c("r", fun(L, BOOL)), x)))

    def test_a_constant_that_is_not_overloaded_has_one_definition(self) -> None:
        self.const("k", fun(A, BOOL))
        self.refuses("not overloaded", "define", self.set_to("k", N, TRUE))

    # predicates

    def test_a_predicate_is_monotone(self) -> None:
        p, x = self.const("p", fun(N, BOOL)), variable("x", N)
        px = apply(p, x)
        self.refuses("not of the right form", "inductive", implies(negation(px), px))
        self.refuses("not of the right form", "inductive", implies(implies(px, FALSE), px))
        self.refuses("something else", "inductive", px, FALSE)
        self.define("inductive", apply(p, self.zero),
                    implies(px, apply(p, apply(self.suc, x))))
        self.checker.rule("cases", implies(apply(p, x), implies(
            implies(equals(x, self.zero), FALSE_),
            implies(for_all([Y], chain_(equals(x, apply(self.suc, Y)), apply(p, Y), FALSE_)), FALSE_))))
        with self.assertRaisesRegex(checker.Error, "not a rule"):
            self.checker.rule("all", px)

    # types

    def test_no_type_with_as_many_values_as_predicates_on_it(self) -> None:
        new = type_constructor("new", ())
        k = self.const("K", fun(fun(new, BOOL), new))
        self.refuses("inside the type of an argument", "datatype", new, self.const("none", new), k)

    def test_a_datatype_has_a_value(self) -> None:
        new = type_constructor("new", ())
        self.refuses("no value", "datatype", new, self.const("K", fun(new, new)))

    def test_a_type_is_defined_once_and_before_its_use(self) -> None:
        self.refuses("a meaning already", "datatype", N, self.const("other", N))
        new = type_constructor("new", ())
        x, y = variable("x", new), variable("y", new)
        self.checker.given("axiom", "one_value", equals(x, y))
        self.refuses("a meaning already", "datatype", new, self.const("K1", new), self.const("K2", new))

    def test_type_variables_of_a_constructor(self) -> None:
        new = type_constructor("new", ())
        self.refuses("type variable too many", "datatype", new, self.const("K", fun(A, new)))
        at_n = type_constructor("box", (N,))
        self.refuses("different type variables", "datatype", at_n, self.const("Box", at_n))

    def test_rules_of_a_datatype_need_the_connectives(self) -> None:
        a, b, x, y = (variable("a", A), variable("b", L), variable("x", A), variable("y", L))
        rule = implies(equals(call(self.cons, [a, b]), call(self.cons, [x, y])),
                       conjunction(equals(a, x), equals(b, y)))
        with self.assertRaisesRegex(checker.Error, "needs the theorem conjI"):
            self.checker.rule("cons_inject", rule)
        p, q = variable("p", BOOL), variable("q", BOOL)
        self.checker.given("axiom", "conjI", implies(p, implies(q, conjunction(p, q))))
        self.checker.rule("cons_inject", rule)
        self.assertEqual(self.checker.rests["cons_inject"], {"cons_inject", "conjI"})
        with self.assertRaisesRegex(checker.Error, "not a rule"):  # one name for two arguments
            self.checker.rule("same", implies(equals(call(self.cons, [a, b]), call(self.cons, [a, y])),
                                              conjunction(equals(a, a), equals(b, y))))

    def test_a_type_definition_needs_a_value(self) -> None:
        new = type_constructor("new", ())
        to, back = self.const("to", fun(N, new)), self.const("back", fun(new, N))
        x, C = variable("x", N), variable("C", BOOL)
        P = bind(x, equals(x, self.zero))
        self.checker.given("axiom", "wrong", implies(implies(equals(x, self.zero), C), C))
        self.refuses("not empty", "typedef", to, back, P, "wrong")

    def test_a_type_definition_needs_a_theorem(self) -> None:
        new = type_constructor("new", ())
        to, back = self.const("to", fun(N, new)), self.const("back", fun(new, N))
        P = bind(variable("x", N), TRUE)
        self.refuses("not empty", "typedef", to, back, P, "missing")

    def test_a_type_definition(self) -> None:
        new = type_constructor("new", ())
        to, back = self.const("to", fun(N, new)), self.const("back", fun(new, N))
        x, C = variable("x", N), variable("C", BOOL)
        P = bind(x, equals(x, self.zero))
        self.checker.given("axiom", "some", implies(
            for_all([x], implies(equals(x, self.zero), C)), C))
        self.define("typedef", to, back, P, "some")
        self.checker.rule("back_to", equals(equals(x, self.zero),
                                            equals(apply(back, apply(to, x)), x)))
        self.assertEqual(self.checker.rests["back_to"], {"back_to", "some"})

    def test_a_type_definition_uses_only_what_is_settled(self) -> None:
        box = type_constructor("box", (A,))
        to, back = self.const("to", fun(A, box)), self.const("back", fun(box, A))
        self.refuses("no definition yet", "typedef", to, back, c("r", fun(A, BOOL)), "some")
        x, y = variable("x", N), variable("y", A)
        new = type_constructor("new", ())
        P = bind(x, for_all([y], equals(y, y)))
        self.refuses("type variable too many", "typedef", self.const("to1", fun(N, new)),
                     self.const("back1", fun(new, N)), P, "some")

    def test_unify(self) -> None:
        for T, U, expected in ((A, N, True), (L, LN, True), (L, LL, True), (L, N, False),
                               (fun(A, A), fun(N, LN), False), (fun(A, N), fun(N, A), True),
                               (fun(A, A), fun(B, type_constructor("list", (B,))), False)):
            self.assertEqual(checker.unify(T, U), expected, (T, U))
            self.assertEqual(checker.unify(U, T), expected, (U, T))

    def test_arguments(self) -> None:
        self.assertEqual(arguments(fun(A, fun(B, BOOL))), [A, B, BOOL])


Y, FALSE_ = variable("y", N), variable("C", BOOL)


def chain_(*parts: Term) -> Term:
    return checker.chain(list(parts[:-1]), parts[-1])


def bind_all(t: Term, x: Term) -> Term:
    """A statement about ``x`` that has ``t`` in it, for all of its variables."""
    return conjunction(equals(x, x), for_all(sorted(t.free, key=lambda v: v.name), t))


if __name__ == "__main__":
    unittest.main()
