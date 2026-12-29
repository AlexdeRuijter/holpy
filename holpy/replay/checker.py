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
and by citing one it has.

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
``given KIND NAME i``  take term i as a theorem without proof; KIND says why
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
        a = type_variable("a")
        self.constants = {"equals": fun(a, fun(a, BOOL)), "implies": fun(BOOL, fun(BOOL, BOOL)),
                          "all": fun(fun(a, BOOL), BOOL)}
        self.theorems: dict = {}   # name: conclusion
        self.kinds: dict = {}      # name: KIND, for what was given
        self.rests: dict = {}      # name: the given theorems that its proof uses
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
        self.keep(name, t, frozenset([name]))
        self.kinds[name] = kind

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
                elif word == "const":
                    self.declare_constant(args[0], at(types, args[1]))
                elif word == "given":
                    self.given(args[0], args[1], at(terms, args[2]))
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
    proved = [name for name in checker.theorems if name not in checker.kinds]
    print("Accepted: %d theorems proved in %d steps." % (len(proved), checker.steps))
    print("Taken without proof: %s." % (", ".join(
        "%s %d" % (kind, n) for kind, n in sorted(Counter(checker.kinds.values()).items()))
        or "nothing"))
    for name in args.theorem or proved[-1:] * (not args.summary):
        if name not in checker.theorems:
            print("there is no theorem " + name, file=sys.stderr)
            return 1
        print("\n%s\n  %s" % (name, show_statement(checker.theorems[name])))
        rests = checker.rests[name]
        print("It rests on %d statements taken without proof:" % len(rests))
        for kind, n in sorted(Counter(checker.kinds[g] for g in rests).items()):
            members = sorted(g for g in rests if checker.kinds[g] == kind)
            if args.statements:
                print("  %s (%d)" % (kind, n))
                for g in members:
                    print("    %s\n      %s" % (g, show_statement(checker.theorems[g])))
            else:
                print("  %s (%d): %s" % (kind, n, ", ".join(members)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
