"""Check somebody else's proof about your own network.  Needs Python, not holpy.

This file, `checker.py`, `network.py` and `reference.txt` are packed into one file by
make_receiver.py.  Get that file from a holpy release, never from the sender of a proof::

    python -I timetable-receiver.pyz my-network.json proof.txt --accept hol_light

A proof file brings its own definitions, so an accepted proof can still be about other numbers, or
about another meaning of "smallest period".  Its printed conclusion can be the same.  So the
receiver's side makes its own theory: the meaning of every word from `reference.txt`, and the
tables from the network that *you* give.  The proof file counts only if

* the checker accepts every step;
* it defines nothing in that theory differently.  It may define things of its own;
* what its conclusion takes without proof is in `reference.txt`, word for word, and you accept it;
* its conclusion is the statement that is made here.
"""

from __future__ import annotations

import argparse
import sys
import zipfile
from fractions import Fraction
from pathlib import Path
from typing import Iterable, Sequence

import checker as c
from network import Network, read_network

THEOREM = "period_is_smallest"

NAT, REAL = c.type_constructor("nat", ()), c.type_constructor("real", ())


class Refused(Exception):
    """The file is no proof of the intended result."""


class Theory(c.Checker):
    """The checker, which also remembers what each definition says."""

    def __init__(self) -> None:
        super().__init__()
        #: definition: the constants and the types that it defines
        self.made: dict[tuple, tuple[list, list]] = {}

    def define(self, word: str, args: list, at_type, at_term) -> None:
        had = {name: len(found) for name, found in self.definitions.defined.items()}
        super().define(word, args, at_type, at_term)
        types = []
        if word == "datatype":
            types = [at_type(args[0])]
            terms = [at_term(a) for a in args[1:]]
        elif word == "typedef":  # the last word only names the proof that the type has a value
            terms = [at_term(a) for a in args[:3]]
            types = [terms[0].type.args[1]]
        else:
            terms = [at_term(a) for a in args]
        constants = [c.constant(name, T) for name, found in self.definitions.defined.items()
                     for T, _ in found[had.get(name, 0):]]
        self.made[(word, *types, *map(c.closed, terms))] = constants, types


# The statement ------------------------------------------------------------------------------

def numeral(n: int, T: c.Type) -> c.Term:
    """A natural number of type ``T``, as holpy writes it: 0, 1, or binary digits."""
    if n < 2:
        return c.constant("one" if n else "zero", T)
    digits = c.constant("one", NAT)
    for digit in bin(n)[3:]:
        digits = c.apply(c.constant("bit" + digit, c.fun(NAT, NAT)), digits)
    return c.apply(c.constant("of_nat", c.fun(NAT, T)), digits)


def real(x: Fraction) -> c.Term:
    """An exact number, as check.py writes it."""
    t = numeral(abs(x.numerator), REAL)
    if x.denominator > 1:
        t = c.call(c.constant("real_divide", c.fun(REAL, c.fun(REAL, REAL))),
                   [t, numeral(x.denominator, REAL)])
    return c.apply(c.constant("uminus", c.fun(REAL, REAL)), t) if x < 0 else t


def table(name: str, values: Sequence[c.Term]) -> c.Term:
    """The equation that defines the function with these values at 0, 1, 2, ... (see check.py)."""
    T = values[0].type
    i = c.variable("i", NAT)
    less = c.constant("less", c.fun(NAT, c.fun(NAT, c.BOOL)))
    choice = c.constant("IF", c.fun(c.BOOL, c.fun(T, c.fun(T, T))))

    def choose(low: int, high: int) -> c.Term:
        if high - low == 1:
            return values[low]
        middle = (low + high) // 2
        return c.call(choice, [c.call(less, [i, numeral(middle, NAT)]),
                               choose(low, middle), choose(middle, high)])

    return c.equals(c.apply(c.constant(name, c.fun(NAT, T)), i), choose(0, len(values)))


def tables(network: Network) -> dict[str, c.Term]:
    """The four tables of a network, each as a definition."""
    rows = network.connections
    return {
        "this_start": table("this_start", [numeral(r.start, NAT) for r in rows]),
        "this_end": table("this_end", [numeral(r.end, NAT) for r in rows]),
        "this_time": table("this_time", [real(r.time) for r in rows]),
        "this_trains": table("this_trains", [numeral(r.trains, REAL) for r in rows]),
    }


def statement(network: Network, period: Fraction) -> c.Term:
    """``smallest_period m this_start this_end this_time this_trains period``"""
    args = [numeral(len(network.connections), NAT),
            *(c.constant(name, c.fun(NAT, T)) for name, T in
              [("this_start", NAT), ("this_end", NAT), ("this_time", REAL), ("this_trains", REAL)]),
            real(period)]
    T = c.BOOL
    for a in reversed(args):
        T = c.fun(a.type, T)
    return c.call(c.constant("smallest_period", T), args)


def number(t: c.Term) -> Fraction:
    """The number that :func:`real` writes as ``t``."""
    def natural(t: c.Term) -> int:
        head, *args = c.parts(t)
        if head.kind == "c" and not args and head.name in ("zero", "one"):
            return int(head.name == "one")
        if head.kind == "c" and len(args) == 1 and head.name in ("of_nat", "bit0", "bit1"):
            n = natural(args[0])
            return n if head.name == "of_nat" else 2 * n + int(head.name[3])
        raise Refused("the period in the conclusion is not a plain number")

    head, *args = c.parts(t)
    if head.kind == "c" and head.name == "uminus" and len(args) == 1:
        return -number(args[0])
    if head.kind == "c" and head.name == "real_divide" and len(args) == 2:
        top, bottom = map(natural, args)
        if bottom:
            return Fraction(top, bottom)
    return Fraction(natural(t))


# The comparison -----------------------------------------------------------------------------

def own_theory(reference: Iterable[str], network: Network) -> Theory:
    """What the words mean, and the tables of the receiver's network."""
    own = Theory()
    own.read(reference)
    for name, equation in tables(network).items():
        own.declare_constant(name, equation.a.b.a.type)
        own.define("define", [equation], None, lambda t: t)
    own.definitions.settle(statement(network, Fraction(0)))
    return own


def compare_definitions(own: Theory, sent: Theory) -> None:
    """Refuse a definition of something that the receiver's side has, unless it is the same one.

    A definition of anything else adds no contradiction (see the checker), so the conclusion does
    not depend on it."""
    for key, (constants, types) in sent.made.items():
        if key in own.made:
            continue
        for T in types:
            if T.name in own.arity:
                raise Refused(f"it defines the type {T.name} in another way")
        for t in constants:
            if t.name.startswith("this_") and t.name in own.constants:
                raise Refused(f"it is about another network: {t.name} is not the table of yours")
            if t.name not in own.constants:
                continue
            try:  # an overloaded sign may get a meaning at a type where nothing here uses it
                if t.name not in own.definitions.overloaded:
                    raise c.Error("")
                own.definitions.fresh(t)
            except c.Error:
                raise Refused(f"it defines {t.name} in another way") from None


def assumptions(own: Theory, sent: Theory) -> dict[str, str]:
    """What the conclusion takes without proof: the name and the kind that the *receiver's* side
    has for each statement.  The names in the file do not count."""
    known = {c.closed(own.theorems[name]): name for name in own.kinds}
    out = {}
    for given in sorted(sent.rests[THEOREM] - sent.defining):
        name = known.get(c.closed(sent.theorems[given]))
        if name is None:
            raise Refused("it takes a statement without proof that these tools do not know:\n"
                          f"  {given}: {c.show_statement(sent.theorems[given])}")
        out[name] = own.kinds[name]
    return out


def verify(network: Network, reference: Iterable[str], proof: Iterable[str]
           ) -> tuple[Fraction, dict[str, str], Theory]:
    """The smallest period of ``network``, if ``proof`` proves it; what that takes without proof;
    and the receiver's theory."""
    own = own_theory(reference, network)
    sent = Theory()
    try:
        sent.read(proof)
    except (c.Error, UnicodeDecodeError, RecursionError) as err:
        raise Refused(f"the checker does not accept it: {err}") from None
    conclusion = sent.theorems.get(THEOREM)
    if conclusion is None or THEOREM in sent.kinds or THEOREM in sent.defining:
        raise Refused(f"it does not prove a theorem {THEOREM}")
    compare_definitions(own, sent)
    head, *args = c.parts(conclusion)
    if head.name != "smallest_period" or len(args) != 6:
        raise Refused(f"it proves something else: {c.show_statement(conclusion)}")
    period = number(args[-1])
    if conclusion is not statement(network, period):
        raise Refused("it proves something else than the statement for your network:\n"
                      f"  {c.show_statement(conclusion)}")
    return period, assumptions(own, sent), own


def accepted(name: str, kind: str, accept: Sequence[str]) -> bool:
    """Axioms come with the logic.  Imports only count when the receiver says so."""
    return kind == "axiom" or name in accept or kind.partition(":")[2] in accept


def read_own(name: str) -> str:
    """A text file that is packed together with this one."""
    here = Path(__file__).parent
    if here.is_file():
        with zipfile.ZipFile(here) as pack:
            return pack.read(name).decode("utf-8")
    return (here / name).read_text(encoding="utf-8")


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="timetable-receiver",
        description="Check a proof of the smallest period of your own network.")
    parser.add_argument("network", help="your network, not the one that came with the proof")
    parser.add_argument("proof", help="the proof file that you received")
    parser.add_argument("--accept", action="append", default=[], metavar="NAME",
                        help="an import to take without proof: its name, or the name of the "
                             "prover, such as hol_light, for all from there (repeatable)")
    args = parser.parse_args(argv)
    sys.setrecursionlimit(20000)
    print(f"Tools: {read_own('VERSION').strip()}")
    try:
        network = read_network(args.network)
    except (OSError, ValueError, KeyError, TypeError) as err:
        print(f"Your network cannot be read: {type(err).__name__}: {err}")
        return 2
    try:
        with open(args.proof, encoding="utf-8") as proof:
            period, rests, own = verify(network, read_own("reference.txt").splitlines(), proof)
    except OSError as err:
        print(f"The proof cannot be read: {err}")
        return 2
    except Refused as err:
        # the message can have names from the file: nothing in them may steer the terminal
        print("NOT VERIFIED: " + "".join(ch if ch.isprintable() or ch == "\n" else "?"
                                         for ch in str(err)))
        return 1

    print(f"Your network, {args.network}:")
    for i, row in enumerate(network.connections):
        print(f"  {i}: {network.events[row.start]} -> {network.events[row.end]}: "
              f"time {row.time}, trains {row.trains}")
    print(f"The proof says that its smallest period is {period}:")
    print(f"  {c.show_statement(statement(network, period))}")
    for name in ("smallest_period_def", "timetable_def"):
        print(f"  {c.show_statement(own.theorems[name])}")
    print("It takes these statements without proof:")
    missing = []
    for name, kind in sorted(rests.items(), key=lambda item: (item[1], item[0])):
        fine = accepted(name, kind, args.accept)
        missing += [] if fine else [name]
        print(f"  {kind} {name}: {c.show_statement(own.theorems[name])}"
              + ("" if fine else "    NOT ACCEPTED BY YOU"))
    if missing:
        print(f"NOT VERIFIED: the proof is right, but it rests on {len(missing)} imports that you "
              "did not accept.\nSee --accept: " + ", ".join(missing))
        return 1
    print(f"VERIFIED: the smallest period of your network is {period}, if these statements hold.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
