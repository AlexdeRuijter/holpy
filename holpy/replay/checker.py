#!/usr/bin/env python3
"""A proof checker for higher-order logic in one file.

It reads proofs that ``python -m holpy.replay`` writes and checks every step. It needs Python and
nothing else: it does not import holpy, and no code is shared with it, so it can be read, copied
and run on its own::

    python checker.py proof.txt                     # check, and say what was taken without proof
    python checker.py logic_base.txt logic.txt      # several files; a later one may cite an earlier
    python checker.py proof.txt --statements        # also print the statements

The logic
---------
Types are variables and constructors with arguments. Two constructors are built in, ``bool`` and
``fun``. Terms are variables, constants, applications and abstractions. A variable is its name
together with its type. Three constants are built in: ``equals``, ``implies`` and ``all``.

A theorem is a finite set of hypotheses and a conclusion, all closed terms of type ``bool``.
The class :class:`Checker` makes theorems only in the methods named ``rule_*``, by :meth:`given`,
by :meth:`rule` from a definition, and by citing one it has.

Definitions
-----------
A definition gives a meaning to constants and types that have none yet. The checker makes the
rules of a definition itself and accepts no others. The form it asks for makes sure that such a
meaning exists, so a definition adds no contradiction: see :class:`Definitions` for the argument.
What is left to believe is only what ``given`` lines say.

The file
--------
A text file with one entry per line and words separated by spaces. Types, terms and steps are
numbered from 0 in the order they appear, each with a count of its own; steps start again at 0
after every ``qed``. ``i``, ``j`` stand for such numbers.

=====================  ===============================================================
``ty v NAME``          a type variable
``ty c NAME i ...``    a type constructor applied to types
``tm v NAME i``        a variable of type i
``tm c NAME i``        a constant of type i
``tm a i j``           term i applied to term j
``tm b N i``           the variable that the N-th enclosing ``tm l`` binds, of type i
``tm l NAME i j``      abstraction over a variable of type i with body j
``type NAME N``        declare a type constructor with N arguments
``const NAME i``       declare a constant; it may be used at the instances of type i
``overload NAME i``    the same, for one that may get a definition at each instance
``given KIND NAME i``  take term i as a theorem without proof; KIND says why
``define i ...``       the equations i ... define the constant on their left sides
``inductive i ...``    the least predicate for which the implications i ... hold
``datatype i j ...``   type i has the values that the constructors, terms j ..., make
``typedef i j k NAME`` a type for the part of another where predicate k holds, with the
                       maps i to the new type and j back; NAME proves the part not empty
``rule NAME i``        term i is a rule of the last definition; keep it as NAME
``qed NAME i``         the last step proves term i, without hypotheses; keep it as NAME
=====================  ===============================================================

Every other line is a step: the word is a rule, see :data:`Checker.RULES`.
"""

from __future__ import annotations

import argparse
import sys
from collections import Counter

NONE: frozenset = frozenset()


class Error(Exception):
    """The file is not a proof."""


def need(condition: object, message: str) -> None:
    if not condition:
        raise Error(message)


# Types and terms ----------------------------------------------------------------------------
#
# Equal types are one object, and so are terms that are equal up to the names of bound
# variables: `make` looks them up in a table. So `is` decides equality everywhere below.

class Type:
    """``args`` is None for a type variable. ``variables`` are the type variables inside."""
    __slots__ = ("name", "args", "variables")


class Term:
    """``kind`` is one of ``v c a b l``, as in the file.

    ``name``: of a variable or constant; for an abstraction, only for printing.
    ``a``, ``b``: function and argument, or for an abstraction ``b`` is the body and ``a`` the
    type of its variable. For ``b``, ``a`` is the number of abstractions to skip.
    ``type``: the type of the term.
    ``free``: the variables in it.
    ``loose``: pairs (N, type) of the bound variables whose abstraction is outside the term.
    ``variables``: the type variables in it.
    """
    __slots__ = ("kind", "name", "a", "b", "type", "free", "loose", "variables")


_types: dict = {}
_terms: dict = {}


def type_variable(name: str) -> Type:
    T = _types.get(name)
    if T is None:
        T = _types[name] = Type()
        T.name, T.args, T.variables = name, None, frozenset([T])
    return T


def type_constructor(name: str, args: tuple) -> Type:
    T = _types.get((name, args))
    if T is None:
        T = _types[name, args] = Type()
        T.name, T.args = name, args
        T.variables = NONE.union(*(A.variables for A in args))
    return T


def make(kind: str, name, a, b, T: Type, free, loose, variables) -> Term:
    key = (kind, None if kind == "l" else name, a, b, None if kind == "a" else T)
    t = _terms.get(key)
    if t is None:
        t = _terms[key] = Term()
        t.kind, t.name, t.a, t.b, t.type = kind, name, a, b, T
        t.free, t.loose, t.variables = free, loose, variables
    return t


BOOL = type_constructor("bool", ())


def fun(A: Type, B: Type) -> Type:
    return type_constructor("fun", (A, B))


def join(x: frozenset, y: frozenset) -> frozenset:
    return x if x is y or not y else y if not x else x | y


def variable(name: str, T: Type) -> Term:
    t = make("v", name, None, None, T, NONE, NONE, T.variables)
    if not t.free:
        t.free = frozenset([t])
    return t


def constant(name: str, T: Type) -> Term:
    return make("c", name, None, None, T, NONE, NONE, T.variables)


def bound(n: int, T: Type) -> Term:
    return make("b", None, n, None, T, NONE, frozenset([(n, T)]), T.variables)


def apply(f: Term, x: Term) -> Term:
    F = f.type
    need(F.name == "fun" and F.args and F.args[0] is x.type, "application: the types do not fit")
    return make("a", None, f, x, F.args[1], join(f.free, x.free), join(f.loose, x.loose),
                join(f.variables, x.variables))


def abstraction(name: str, T: Type, body: Term) -> Term:
    loose = NONE
    if body.loose:
        need(all(U is T for n, U in body.loose if n == 0), "abstraction: the types do not fit")
        loose = frozenset([(n - 1, U) for n, U in body.loose if n > 0])
    return make("l", name, T, body, fun(T, body.type), body.free, loose,
                join(T.variables, body.variables))


def equals(s: Term, t: Term) -> Term:
    return apply(apply(constant("equals", fun(s.type, fun(s.type, BOOL))), s), t)


def implies(s: Term, t: Term) -> Term:
    return apply(apply(constant("implies", fun(BOOL, fun(BOOL, BOOL))), s), t)


def binary(t: Term, name: str) -> tuple:
    """The two sides of ``name s t``."""
    need(t.kind == "a" and t.a.kind == "a" and t.a.a.kind == "c" and t.a.a.name == name,
         "expected a statement with " + name)
    return t.a.b, t.b


def put(body: Term, value: Term) -> Term:
    """``body`` with the closed term ``value`` for the bound variable that belongs to the
    abstraction around it. No other bound variable of ``body`` may be loose."""
    memo: dict = {}

    def walk(t: Term, n: int) -> Term:
        if not t.loose:
            return t
        if t.kind == "b":
            return value if t.a == n else t
        done = memo.get((t, n))
        if done is None:
            if t.kind == "a":
                done = apply(walk(t.a, n), walk(t.b, n))
            else:
                done = abstraction(t.name, t.a, walk(t.b, n + 1))
            memo[t, n] = done
        return done

    need(not value.loose and all(n == 0 for n, _ in body.loose), "a term is not closed")
    return walk(body, 0)


def bind(x: Term, t: Term) -> Term:
    """The abstraction of the closed term ``t`` over the variable ``x``."""
    memo: dict = {}

    def walk(t: Term, n: int) -> Term:
        if x not in t.free:
            return t
        if t is x:
            return bound(n, x.type)
        done = memo.get((t, n))
        if done is None:
            if t.kind == "a":
                done = apply(walk(t.a, n), walk(t.b, n))
            else:
                done = abstraction(t.name, t.a, walk(t.b, n + 1))
            memo[t, n] = done
        return done

    need(x.kind == "v", "only a variable can be bound")
    need(not t.loose, "a term is not closed")
    return abstraction(x.name, x.type, walk(t, 0))


def replace(t: Term, values: dict, memo: dict) -> Term:
    """``t`` with the closed term ``values[x]`` for each variable x, all at once."""
    if not t.free or (len(t.free) < 9 and not any(x in values for x in t.free)):
        return t
    if t.kind == "v":
        return values.get(t, t)
    done = memo.get(t)
    if done is None:
        if t.kind == "a":
            done = apply(replace(t.a, values, memo), replace(t.b, values, memo))
        else:
            done = abstraction(t.name, t.a, replace(t.b, values, memo))
        memo[t] = done
    return done


def retype(T: Type, values: dict) -> Type:
    """``T`` with the type ``values[A]`` for each type variable A, all at once."""
    if not T.variables:
        return T
    if T.args is None:
        return values.get(T, T)
    return type_constructor(T.name, tuple([retype(A, values) for A in T.args]))


def retype_term(t: Term, values: dict, memo: dict) -> Term:
    """``t`` with the types in it changed as in :func:`retype`."""
    if not t.variables:
        return t
    done = memo.get(t)
    if done is None:
        if t.kind == "a":
            done = apply(retype_term(t.a, values, memo), retype_term(t.b, values, memo))
        elif t.kind == "l":
            done = abstraction(t.name, retype(t.a, values), retype_term(t.b, values, memo))
        elif t.kind == "v":
            done = variable(t.name, retype(t.type, values))
        elif t.kind == "c":
            done = constant(t.name, retype(t.type, values))
        else:
            done = bound(t.a, retype(t.type, values))
        memo[t] = done
    return done


def is_instance(T: Type, general: Type, values: dict) -> bool:
    """Whether ``T`` is ``general`` with types for its type variables."""
    if general.args is None:
        return values.setdefault(general, T) is T
    return (T.args is not None and T.name == general.name and len(T.args) == len(general.args)
            and all([is_instance(A, B, values) for A, B in zip(T.args, general.args)]))


def unify(T: Type, U: Type) -> bool:
    """Whether some type is an instance of both. The type variables of the two are unrelated."""
    U = retype(U, {A: type_variable(A.name + " ") for A in U.variables})
    values: dict = {}
    todo = [(T, U)]
    while todo:
        T, U = (retype(V, values) for V in todo.pop())
        if T is U:
            continue
        if U.args is None:
            T, U = U, T
        if T.args is None:
            if T in U.variables:
                return False
            values = {A: retype(V, {T: U}) for A, V in values.items()}
            values[T] = U
        elif U.args is None or T.name != U.name or len(T.args) != len(U.args):
            return False
        else:
            todo.extend(zip(T.args, U.args))
    return True


def leaves(T: Type) -> list:
    """The type variables in ``T``, one entry for each time they occur."""
    return [T] if T.args is None else [A for B in T.args for A in leaves(B)]


def size(T: Type) -> int:
    return 1 + sum(size(A) for A in T.args or ())


def smaller(types: list, others: list) -> bool:
    """Whether ``types`` are together smaller than ``others``, whatever the type variables are."""
    return (sum(map(size, types)) < sum(map(size, others))
            and not Counter(A for T in types for A in leaves(T))
            - Counter(A for T in others for A in leaves(T)))


def parts(t: Term) -> list:
    """The function and the arguments of ``f x1 ... xn``."""
    args = []
    while t.kind == "a":
        args.append(t.b)
        t = t.a
    return [t] + args[::-1]


def inside(t: Term) -> list:
    """The terms in ``t`` and ``t`` itself, each once, in the order they are read."""
    seen: dict = {}
    todo = [t]
    while todo:
        t = todo.pop()
        if t not in seen:
            seen[t] = None
            if t.kind == "a":
                todo += [t.b, t.a]
            elif t.kind == "l":
                todo.append(t.b)
    return list(seen)


def arguments(T: Type) -> list:
    """The types A1, ..., An, B of ``A1 => ... => An => B``."""
    out = []
    while T.name == "fun" and T.args:
        out.append(T.args[0])
        T = T.args[1]
    return out + [T]


def for_all(xs: list, t: Term) -> Term:
    for x in reversed(xs):
        t = apply(constant("all", fun(fun(x.type, BOOL), BOOL)), bind(x, t))
    return t


def chain(premises: list, t: Term) -> Term:
    for p in reversed(premises):
        t = implies(p, t)
    return t


def call(f: Term, args: list) -> Term:
    for x in args:
        f = apply(f, x)
    return f


def free_in_order(t: Term) -> list:
    return [x for x in inside(t) if x.kind == "v"]


def closed(t: Term) -> Term:
    """``t`` for all values of its variables: equal for statements that differ in their names."""
    return for_all(free_in_order(t), t)


# Definitions --------------------------------------------------------------------------------

class Definitions:
    """What the constants and types stand for, as far as it is settled.

    *Why this is sound.* Take a model of what was given. It interprets a constant at every type
    without variables. We extend it by one definition after another.

    A constant or type is defined once, and only before anything that is given or defined speaks
    about it (:meth:`settle` keeps the record), so its meaning is still free. The forms that the
    methods below ask for then have a solution: a function by recursion on a finite tree, a least
    predicate closed under rules that are monotone, the finite trees that constructors build, and a
    part of a type that is not empty.

    An overloaded constant is defined at some types now and at others later, so a definition can
    use one where it has no meaning yet: ``x < y`` at type ``'a`` uses ``<=`` at ``'a``. These uses
    are *open*. They are kept with the definition, for all definitions in between. To know the
    meaning of a constant at a type, one follows them. That ends: an overloaded constant may leave
    open only uses at smaller types, and every other use was settled before. A type may leave
    nothing open. This is the criterion of Kuncar and Popescu (A consistent foundation for
    Isabelle/HOL), with a simple condition for the end.
    """

    def __init__(self) -> None:
        a = type_variable("a")
        self.constants = {"equals": fun(a, fun(a, BOOL)), "implies": fun(BOOL, fun(BOOL, BOOL)),
                          "all": fun(fun(a, BOOL), BOOL)}
        self.overloaded: set = set()
        #: constant: pairs (type, open uses) of its definitions
        self.defined: dict = {}
        #: constant: the types at which its meaning may not be chosen any more
        self.settled: dict = {name: [T] for name, T in self.constants.items()}
        self.settled_types = {"bool", "fun"}
        #: type: its constructors
        self.constructors: dict = {}

    def instance(self, name: str, T: Type) -> list:
        """The types that ``T`` puts for the type variables of an overloaded constant."""
        values: dict = {}
        need(is_instance(T, self.constants[name], values), "wrong type for " + name)
        return [values[A] for A in sorted(values, key=lambda A: A.name)]

    def settle_types(self, terms: list) -> None:
        todo = [t.a if t.kind == "l" else t.type for u in terms for t in inside(u)]
        while todo:
            T = todo.pop()
            if T.args is not None:
                self.settled_types.add(T.name)
                todo.extend(T.args)

    def uses(self, terms: list, own: Term = None) -> list:
        """The open uses of a definition with these terms. Everything else in them is settled now.
        ``own`` is the constant being defined."""
        self.settle_types(terms)
        out = []
        todo = [(t.name, t.type) for u in terms for t in inside(u) if t.kind == "c" and t is not own]
        seen = set(todo)
        while todo:
            name, T = todo.pop()
            defined = self.defined.get(name, [])
            for U, opens in defined:
                values: dict = {}
                if is_instance(T, U, values):
                    new = {(d, retype(V, values)) for d, V in opens} - seen
                    seen |= new
                    todo.extend(new)
                    break
            else:
                if name in self.overloaded and any(A.args is None for A in self.instance(name, T)):
                    out.append((name, T))
                else:
                    need(not any(unify(T, U) for U, _ in defined),
                         "%s is defined at some instances of its type here only" % name)
                    self.settle_constant(name, T)
        return out

    def settle_constant(self, name: str, T: Type) -> None:
        if not any(is_instance(T, U, {}) for U in self.settled.setdefault(name, [])):
            self.settled[name].append(T)

    def settle(self, t: Term) -> None:
        """A statement that is given speaks about everything in ``t``, and what that rests on."""
        self.settle_types([t])
        todo = [(u.name, u.type) for u in inside(t) if u.kind == "c"]
        seen = set(todo)
        while todo:
            name, T = todo.pop()
            self.settle_constant(name, T)
            new = set()
            for U, opens in self.defined.get(name, []):
                values: dict = {}
                if is_instance(T, U, values):
                    new |= {(d, retype(V, values)) for d, V in opens}
                elif unify(T, U):  # then T has more instances, and this one is among them
                    new |= set(opens)
            todo.extend(new - seen)
            seen |= new

    def fresh(self, c: Term) -> None:
        """Check that the meaning of the constant ``c`` at its type can still be chosen."""
        need(c.kind == "c", "a definition of something that is not a constant")
        if c.name not in self.overloaded:
            need(is_instance(self.constants[c.name], c.type, {}),
                 "%s is defined at a special type, but it is not overloaded" % c.name)
        need(not any(unify(c.type, U) for U, _ in self.defined.get(c.name, [])),
             "%s is defined twice" % c.name)
        need(not any(unify(c.type, U) for U in self.settled.get(c.name, [])),
             "%s was used before its definition" % c.name)

    def add(self, c: Term, opens: list) -> None:
        self.fresh(c)
        if c.name in self.overloaded:
            own = self.instance(c.name, c.type)
            for name, T in opens:
                need(smaller(self.instance(name, T), own),
                     "%s uses %s at a type that is not smaller" % (c.name, name))
        self.defined.setdefault(c.name, []).append((c.type, opens))

    def fresh_type(self, T: Type, what: str) -> None:
        """Check that ``T`` is a type without meaning, applied to different type variables."""
        need(T.args is not None and T.name not in self.settled_types,
             "%s: the type has a meaning already" % what)
        need(all(A.args is None for A in T.args) and len(set(T.args)) == len(T.args),
             "%s: the arguments of the type must be different type variables" % what)

    # The four forms. Each returns pairs: a rule, and the theorems that it needs.

    def define(self, equations: list) -> list:
        """One equation without recursion, or primitive recursion on a datatype.

        The left sides are the constant applied to patterns: variables and constructors, no
        variable twice. No two equations fit the same arguments. In every recursive call one
        argument, the same for all, is a variable from inside that argument on the left."""
        need(equations, "define: no equation")
        sides = [binary(e, "equals") for e in equations]
        c = parts(sides[0][0])[0]
        self.fresh(c)
        lefts = []
        for left, right in sides:
            f, *args = parts(left)
            need(f is c, "define: a left side starts with something else")
            names = [x for a in args for x in self.pattern(a)]
            need(len(names) == len(set(names)), "define: a variable is twice on the left")
            need(right.free <= left.free, "define: a variable is only on the right")
            need(right.variables <= c.type.variables, "define: a type variable is only on the right")
            for other in lefts:
                need(not all(map(overlap, args, other)), "define: two equations fit")
            lefts.append(args)
        calls = [(args, parts(t)[1:]) for args, (_, right) in zip(lefts, sides)
                 for t in heads(right) if parts(t)[0] is c]
        need(not calls or any(
            all(len(args) > i and len(rec) > i and rec[i].kind == "v" and rec[i] is not args[i]
                and rec[i] in args[i].free for args, rec in calls)
            for i in range(len(arguments(c.type)))), "define: the recursion may not end")
        self.add(c, self.uses(equations, c))
        return [(e, ()) for e in equations]

    def pattern(self, t: Term) -> list:
        """The variables of a pattern, one entry for each time they occur."""
        if t.kind == "v":
            return [t]
        c, *args = parts(t)
        need(c.kind == "c" and t.type.args is not None and any(
            c.name == name and is_instance(c.type, T, {})
            for name, T in self.constructors.get(t.type.name, ())),
            "define: an argument on the left is not a pattern")
        return [x for a in args for x in self.pattern(a)]

    def inductive(self, rules: list) -> list:
        """The least predicate with these rules. In each, a premise is the predicate applied to
        arguments, or does not mention it: then more in the premises gives more in the conclusion."""
        need(rules, "inductive: no rule")
        split = []
        for t in rules:
            premises = []
            while len(parts(t)) == 3 and parts(t)[0].name == "implies" and parts(t)[0].kind == "c":
                premise, t = binary(t, "implies")
                premises.append(premise)
            split.append((premises, t))
        c = parts(split[0][1])[0]
        self.fresh(c)
        types = arguments(c.type)[:-1]
        xs = [variable(" %d" % i, T) for i, T in enumerate(types)]
        C, Q = variable(" C", BOOL), variable(" Q", c.type)
        cases, steps = [], []
        for rule, (premises, end) in zip(rules, split):
            need(parts(end)[0] is c, "inductive: a rule for something else")
            need(rule.variables <= c.type.variables, "inductive: a type variable too many")
            free = free_in_order(rule)
            hyps = []
            for p in premises + [end]:
                f, *args = parts(p)
                if f is c:
                    need(len(args) == len(types), "inductive: wrong number of arguments")
                else:
                    args = [p]
                need(not any(c in inside(a) for a in args), "inductive: not of the right form")
                hyps += [p, call(Q, args)] if f is c else [p]
            values = parts(end)[1:]
            cases.append(for_all(free, chain([equals(x, v) for x, v in zip(xs, values)]
                                             + premises, C)))
            steps.append(for_all(free, chain(hyps[:-2], hyps[-1])))
        self.add(c, self.uses(rules, c))
        return ([(t, ()) for t in rules] + [(chain([call(c, xs)] + cases, C), ()),
                                            (chain(steps + [call(c, xs)], call(Q, xs)), ())])

    def datatype(self, T: Type, constructors: list) -> list:
        """The finite trees that the constructors make. An argument has type ``T`` or a type that
        does not mention it, and one constructor has no argument of type ``T``."""
        self.fresh_type(T, "datatype")
        need(len(set(constructors)) == len(constructors), "datatype: a constructor is twice there")
        trees = []
        for c in constructors:
            self.fresh(c)
            *types, result = arguments(c.type)
            need(result is T, "datatype: a constructor of another type")
            need(c.type.variables <= T.variables, "datatype: a type variable too many")
            need(all(U is T or not mentions(U, T.name) for U in types),
                 "datatype: the type is inside the type of an argument")
            trees.append((c, types))
        need(any(T not in types for _, types in trees), "datatype: there is no value")
        self.settle_types(constructors)
        self.constructors[T.name] = [(c.name, c.type) for c in constructors]
        P, x = variable(" P", fun(T, BOOL)), variable(" x", T)
        out, steps, values = [], [], []
        for c, types in trees:
            self.add(c, [])
            xs = [variable(" x%d" % i, U) for i, U in enumerate(types)]
            ys = [variable(" y%d" % i, U) for i, U in enumerate(types)]
            for value in values:
                out.append((negation(equals(value, call(c, ys))), ("negI",)))
            values.append(call(c, xs))
            if xs:
                same = equals(xs[-1], ys[-1])
                for a, b in list(zip(xs, ys))[-2::-1]:
                    same = conjunction(equals(a, b), same)
                out.append((implies(equals(call(c, xs), call(c, ys)), same),
                            ("conjI",) if len(xs) > 1 else ()))
            steps.append(for_all(xs, chain([apply(P, a) for a in xs if a.type is T],
                                           apply(P, call(c, xs)))))
        return out + [(chain(steps, apply(P, x)), ())]

    def typedef(self, to: Term, back: Term, P: Term) -> tuple:
        """A copy of the part of a type where ``P`` holds. Returns the rules, and the statement
        that the part is not empty: ``(!x. P x --> C) --> C``."""
        need(P.kind in "cl" and not P.free and not P.loose, "typedef: the predicate is not closed")
        need(P.type.name == "fun" and P.type.args and P.type.args[1] is BOOL,
             "typedef: not a predicate")
        need(to.type.name == "fun" and to.type.args, "typedef: not a map")
        U, T = to.type.args
        self.fresh_type(T, "typedef")
        need(P.type.args[0] is U and back.type is fun(T, U), "typedef: the types do not fit")
        need(not mentions(U, T.name), "typedef: the type is inside itself")
        need(P.variables <= T.variables, "typedef: a type variable too many")
        need(to is not back, "typedef: one map for two")
        need(not self.uses([P]), "typedef: the predicate uses a constant that has no definition yet")
        for c in (to, back):
            self.fresh(c)
            self.add(c, [])
        self.settled_types.add(T.name)
        a, r, C = variable(" a", T), variable(" r", U), variable(" C", BOOL)
        holds = put(P.b, r) if P.kind == "l" else apply(P, r)
        return ([(equals(apply(to, apply(back, a)), a), ()),
                 (equals(holds, equals(apply(back, apply(to, r)), r)), ())],
                implies(for_all([r], implies(holds, C)), C))


def overlap(s: Term, t: Term) -> bool:
    """Whether some value fits both patterns."""
    if s.kind == "v" or t.kind == "v":
        return True
    (f, *xs), (g, *ys) = parts(s), parts(t)
    return f is g and all(map(overlap, xs, ys))


def heads(t: Term) -> list:
    """The applications in ``t`` with all their arguments, and the constants without any."""
    out, todo = [], [t]
    while todo:
        t = todo.pop()
        f, *args = parts(t)
        out.append(t)
        todo += args
        if f.kind == "l":
            todo.append(f.b)
    return out


def mentions(T: Type, name: str) -> bool:
    return T.args is not None and (T.name == name or any(mentions(A, name) for A in T.args))


def negation(t: Term) -> Term:
    return apply(constant("neg", fun(BOOL, BOOL)), t)


def conjunction(s: Term, t: Term) -> Term:
    return call(constant("conj", fun(BOOL, fun(BOOL, BOOL))), [s, t])


_A, _B, _F = variable("A", BOOL), variable("B", BOOL), constant("false", BOOL)
#: what has to be known about ``conj`` and ``neg`` before the rules of a datatype can use them
CONNECTIVES = {"conjI": closed(implies(_A, implies(_B, conjunction(_A, _B)))),
               "negI": closed(implies(implies(_A, _F), negation(_A)))}


# Theorems -----------------------------------------------------------------------------------

class Checker:
    """What has been declared and proved so far. A theorem is a pair (hypotheses, conclusion)."""

    #: rule: what each word after it is (t a term, s an earlier step), and ``*`` for pairs
    RULES = {
        "assume": "t",         # t |- t
        "implies_intr": "ts",  # from H |- c:  H - {t} |- t --> c
        "implies_elim": "ss",  # from |- a --> c and |- a:  |- c
        "reflexive": "t",      # |- t = t
        "symmetric": "s",      # from |- a = b:  |- b = a
        "transitive": "ss",    # from |- a = b and |- b = c:  |- a = c
        "combination": "ss",   # from |- f = g and |- a = b:  |- f a = g b
        "equal_intr": "ss",    # from |- a --> b and |- b --> a:  |- a = b
        "equal_elim": "ss",    # from |- a = b and |- a:  |- b
        "beta": "t",           # |- (%x. a) b = a[b/x], for t = (%x. a) b
        "abstraction": "ts",   # from |- a = b:  |- (%t. a) = (%t. b), t a variable not in H
        "forall_intr": "ts",   # from |- a:  |- !t. a, t a variable not in H
        "forall_elim": "ts",   # from |- !x. a:  |- a[t/x]
        "inst_type": "s*",     # pairs: a type variable and the type to put for it
        "inst": "s*",          # pairs: a variable and the term to put for it
    }

    def __init__(self) -> None:
        self.arity = {"bool": 0, "fun": 2}
        self.definitions = Definitions()
        self.constants = self.definitions.constants
        self.theorems: dict = {}   # name: conclusion
        self.kinds: dict = {}      # name: KIND, for what was given
        self.rules: dict = {}      # the last definition: rule, and the theorems it needs
        self.defining: set = set() # the names of the rules of definitions
        self.rests: dict = {}      # name: the given theorems and rules that its proof uses
        self.steps = 0

    # the rules; h, k are sets of hypotheses

    def rule_assume(self, t):
        need(t.type is BOOL and not t.loose, "assume: not a statement")
        return frozenset([t]), t

    def rule_implies_intr(self, t, th):
        need(t.type is BOOL and not t.loose, "implies_intr: not a statement")
        h, c = th
        return h - {t}, implies(t, c)

    def rule_implies_elim(self, th1, th2):
        a, c = binary(th1[1], "implies")
        need(a is th2[1], "implies_elim: the premise is another one")
        return join(th1[0], th2[0]), c

    def rule_reflexive(self, t):
        need(not t.loose, "reflexive: a term is not closed")
        return NONE, equals(t, t)

    def rule_symmetric(self, th):
        a, b = binary(th[1], "equals")
        return th[0], equals(b, a)

    def rule_transitive(self, th1, th2):
        a, b = binary(th1[1], "equals")
        b2, c = binary(th2[1], "equals")
        need(b is b2, "transitive: the middle terms differ")
        return join(th1[0], th2[0]), equals(a, c)

    def rule_combination(self, th1, th2):
        f, g = binary(th1[1], "equals")
        a, b = binary(th2[1], "equals")
        return join(th1[0], th2[0]), equals(apply(f, a), apply(g, b))

    def rule_equal_intr(self, th1, th2):
        a, b = binary(th1[1], "implies")
        b2, a2 = binary(th2[1], "implies")
        need(a is a2 and b is b2, "equal_intr: not the two directions")
        return join(th1[0], th2[0]), equals(a, b)

    def rule_equal_elim(self, th1, th2):
        a, b = binary(th1[1], "equals")
        need(a is th2[1], "equal_elim: the left side is another one")
        return join(th1[0], th2[0]), b

    def rule_beta(self, t):
        need(t.kind == "a" and t.a.kind == "l" and not t.loose, "beta: not a closed redex")
        return NONE, equals(t, put(t.a.b, t.b))

    def rule_abstraction(self, x, th):
        h, c = th
        a, b = binary(c, "equals")
        need(not any(x in t.free for t in h), "abstraction: the variable is in a hypothesis")
        return h, equals(bind(x, a), bind(x, b))

    def rule_forall_intr(self, x, th):
        h, c = th
        need(not any(x in t.free for t in h), "forall_intr: the variable is in a hypothesis")
        body = bind(x, c)
        return h, apply(constant("all", fun(body.type, BOOL)), body)

    def rule_forall_elim(self, t, th):
        h, c = th
        need(c.kind == "a" and c.a.kind == "c" and c.a.name == "all" and c.b.kind == "l",
             "forall_elim: not of the form !x. a")
        need(c.b.a is t.type, "forall_elim: the types do not fit")
        return h, put(c.b.b, t)

    def rule_inst_type(self, th, pairs):
        for A, _ in pairs:
            need(A.args is None, "inst_type: not a type variable")
        values = dict(pairs)
        memo: dict = {}
        return (frozenset([retype_term(t, values, memo) for t in th[0]]),
                retype_term(th[1], values, memo))

    def rule_inst(self, th, pairs):
        for x, t in pairs:
            need(x.kind == "v" and not t.loose and x.type is t.type,
                 "inst: not a variable and a closed term of its type")
        values = dict(pairs)
        memo: dict = {}
        return (frozenset([replace(t, values, memo) for t in th[0]]),
                replace(th[1], values, memo))

    # declarations

    def declare_type(self, name: str, arity: int) -> None:
        need(name not in self.arity, "the type %s is declared twice" % name)
        self.arity[name] = arity

    def declare_constant(self, name: str, T: Type) -> None:
        need(name not in self.constants, "the constant %s is declared twice" % name)
        self.constants[name] = T

    def keep(self, name: str, t: Term, rests: frozenset) -> None:
        need(name not in self.theorems, "there are two theorems %s" % name)
        self.theorems[name], self.rests[name] = t, rests

    def given(self, kind: str, name: str, t: Term) -> None:
        need(t.type is BOOL and not t.loose, "given: not a statement")
        self.definitions.settle(t)
        self.keep(name, t, frozenset([name]))
        self.kinds[name] = kind

    def define(self, word: str, args: list, at_type, at_term) -> None:
        """One of the four kinds of definitions; ``rule`` can then keep its rules."""
        needs: tuple = ()
        if word == "typedef":
            to, back, P = map(at_term, args[:3])
            rules, part = self.definitions.typedef(to, back, P)
            need(closed(self.theorems.get(args[3], _F)) is closed(part),
                 "typedef: %s does not say that the part is not empty" % args[3])
            needs = (args[3],)
        elif word == "datatype":
            rules = self.definitions.datatype(at_type(args[0]), [at_term(a) for a in args[1:]])
        else:
            rules = getattr(self.definitions, word)([at_term(a) for a in args])
        self.rules = {closed(t): needs + more for t, more in rules}

    def rule(self, name: str, t: Term) -> None:
        need(not t.loose, "rule: a term is not closed")
        needs = self.rules.get(closed(t))
        need(needs is not None, "%s is not a rule of the definition before it" % name)
        for lemma in needs:
            need(lemma not in CONNECTIVES or closed(self.theorems.get(lemma, _F)) is CONNECTIVES[lemma],
                 "%s needs the theorem %s" % (name, lemma))
        self.keep(name, t, frozenset([name]).union(*(self.rests[lemma] for lemma in needs)))
        self.defining.add(name)

    # reading

    def read(self, lines) -> None:
        """Check a file, given as its lines."""
        types: list = []
        terms: list = []
        steps: list = []
        cited: set = set()
        rules = {name: (getattr(self, "rule_" + name), args) for name, args in self.RULES.items()}

        def at(table: list, word: str):
            i = int(word)
            need(0 <= i < len(table), "there is no number " + word)
            return table[i]

        number = 0
        try:
            for number, line in enumerate(lines, 1):
                word, *args = line.split()
                if word == "tm":
                    kind = args[0]
                    if kind == "a":
                        t = apply(at(terms, args[1]), at(terms, args[2]))
                    elif kind == "l":
                        t = abstraction(args[1], at(types, args[2]), at(terms, args[3]))
                    elif kind == "v":
                        t = variable(args[1], at(types, args[2]))
                    elif kind == "b":
                        need(int(args[1]) >= 0, "a bound variable below 0")
                        t = bound(int(args[1]), at(types, args[2]))
                    else:
                        need(kind == "c", "unknown kind of term")
                        need(args[1] in self.constants, "unknown constant " + args[1])
                        T = at(types, args[2])
                        need(is_instance(T, self.constants[args[1]], {}),
                             "the constant %s does not have this type" % args[1])
                        t = constant(args[1], T)
                    terms.append(t)
                elif word in rules:
                    rule, shape = rules[word]
                    if shape[-1] == "*":
                        table = types if word == "inst_type" else terms
                        rest = [at(table, a) for a in args[1:]]
                        need(len(rest) % 2 == 0, "a pair is not complete")
                        th = rule(at(steps, args[0]), list(zip(rest[::2], rest[1::2])))
                    else:
                        need(len(args) == len(shape), "wrong number of arguments")
                        th = rule(*[at(terms if s == "t" else steps, a)
                                    for s, a in zip(shape, args)])
                    steps.append(th)
                    self.steps += 1
                elif word == "theorem":
                    need(args[0] in self.theorems, "there is no theorem " + args[0])
                    cited.add(args[0])
                    steps.append((NONE, self.theorems[args[0]]))
                elif word == "ty":
                    if args[0] == "v":
                        types.append(type_variable(args[1]))
                    else:
                        need(args[0] == "c", "unknown kind of type")
                        need(self.arity.get(args[1]) == len(args) - 2,
                             "unknown type %s, or a wrong number of arguments" % args[1])
                        types.append(type_constructor(
                            args[1], tuple([at(types, a) for a in args[2:]])))
                elif word == "type":
                    need(int(args[1]) >= 0, "a number of arguments below 0")
                    self.declare_type(args[0], int(args[1]))
                elif word in ("const", "overload"):
                    self.declare_constant(args[0], at(types, args[1]))
                    if word == "overload":
                        self.definitions.overloaded.add(args[0])
                elif word == "given":
                    self.given(args[0], args[1], at(terms, args[2]))
                elif word in ("define", "inductive", "datatype", "typedef"):
                    self.define(word, args, lambda a: at(types, a), lambda a: at(terms, a))
                elif word == "rule":
                    self.rule(args[0], at(terms, args[1]))
                elif word == "qed":
                    need(steps, "a proof without steps")
                    h, c = steps[-1]
                    need(not h, "%s: a hypothesis is left" % args[0])
                    need(c is at(terms, args[1]), "%s: the proof is of another statement" % args[0])
                    self.keep(args[0], c, NONE.union(*(self.rests[name] for name in cited)))
                    steps, cited = [], set()
                else:
                    raise Error("unknown word " + word)
            need(not steps, "the last proof has no end")
        except (Error, ValueError, IndexError) as err:
            raise Error("line %d: %s" % (number, err)) from None


# Printing -----------------------------------------------------------------------------------

def show_type(T: Type) -> str:
    if T.args is None:
        return "'" + T.name
    if T.name == "fun":
        left = show_type(T.args[0])
        return "%s => %s" % ("(%s)" % left if T.args[0].name == "fun" and T.args[0].args else left,
                             show_type(T.args[1]))
    if not T.args:
        return T.name
    return "(%s) %s" % (", ".join(show_type(A) for A in T.args), T.name)


INFIX = {"equals": "=", "implies": "-->", "conj": "&", "disj": "|", "plus": "+", "minus": "-",
         "times": "*", "less_eq": "<=", "less": "<", "member": "Mem", "power": "^"}
BINDER = {"all": "!", "exists": "?"}


def show(t: Term, names: tuple = ()) -> str:
    """The term as text. Applications and infix signs have all their parentheses."""
    if t.kind in "vc":
        return t.name
    if t.kind == "b":
        return names[t.a] if t.a < len(names) else "#%d" % t.a
    if t.kind == "l" or t.a.kind == "c" and t.a.name in BINDER and t.b.kind == "l":
        sign, body = ("%", t) if t.kind == "l" else (BINDER[t.a.name], t.b)
        name, used = body.name, {x.name for x in body.free} | set(names)
        while name in used:
            name += "'"
        return "(%s%s::%s. %s)" % (sign, name, show_type(body.a), show(body.b, (name,) + names))
    if t.a.kind == "a" and t.a.a.kind == "c" and t.a.a.name in INFIX:
        return "(%s %s %s)" % (show(t.a.b, names), INFIX[t.a.a.name], show(t.b, names))
    parts = []
    while t.kind == "a":
        parts.append(show(t.b, names))
        t = t.a
    return "(%s)" % " ".join([show(t, names)] + parts[::-1])


def show_statement(t: Term) -> str:
    variables = ", ".join(sorted("%s :: %s" % (x.name, show_type(x.type)) for x in t.free))
    return show(t) + ("    for " + variables if variables else "")


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description="Check proofs that holpy exported.")
    parser.add_argument("files", nargs="+", metavar="FILE")
    parser.add_argument("--theorem", metavar="NAME", action="append", default=[],
                        help="report on this theorem (default: on the last one; repeatable)")
    parser.add_argument("--statements", action="store_true",
                        help="print the statement of everything that was taken without proof")
    parser.add_argument("--summary", action="store_true",
                        help="only count, and report on no theorem that --theorem does not name")
    args = parser.parse_args(argv)
    sys.setrecursionlimit(20000)
    checker = Checker()
    for file in args.files:
        try:
            with open(file, encoding="utf-8") as lines:
                checker.read(lines)
        except (Error, OSError, UnicodeDecodeError, RecursionError) as err:
            print("NOT ACCEPTED: %s: %s" % (file, err), file=sys.stderr)
            return 1
    proved = [name for name in checker.theorems
              if name not in checker.kinds and name not in checker.defining]
    print("Accepted: %d theorems proved in %d steps." % (len(proved), checker.steps))
    print("Taken without proof: %s." % (", ".join(
        "%s %d" % (kind, n) for kind, n in sorted(Counter(checker.kinds.values()).items()))
        or "nothing"))
    print("Rules of definitions, each checked to add no contradiction: %d." % len(checker.defining))
    for name in args.theorem or proved[-1:] * (not args.summary):
        if name not in checker.theorems:
            print("there is no theorem " + name, file=sys.stderr)
            return 1
        print("\n%s\n  %s" % (name, show_statement(checker.theorems[name])))
        rests = checker.rests[name] - checker.defining
        print("It rests on %d statements taken without proof:" % len(rests))
        for kind, n in sorted(Counter(checker.kinds[g] for g in rests).items()):
            members = sorted(g for g in rests if checker.kinds[g] == kind)
            if args.statements:
                print("  %s (%d)" % (kind, n))
                for g in members:
                    print("    %s\n      %s" % (g, show_statement(checker.theorems[g])))
            else:
                print("  %s (%d): %s" % (kind, n, ", ".join(members)))
        rules = sorted(checker.rests[name] & checker.defining)
        print("It uses %d rules of definitions%s" % (len(rules), ":" if args.statements else "."))
        for g in rules * args.statements:
            print("    %s\n      %s" % (g, show_statement(checker.theorems[g])))
    return 0


if __name__ == "__main__":
    sys.exit(main())
