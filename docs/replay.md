# Checking a theorem without holpy

A stored proof is checked by holpy's kernel, in the process that also runs macros, tactics and the
parser. `holpy.replay` gives a second check that does not depend on any of these. It writes the
proof as primitive steps to a text file, and a separate program checks the file.

That program is [`holpy/replay/checker.py`](../holpy/replay/checker.py): one file of about 1,000
lines. The rules of the logic take about 140 of them and the check of definitions about 400; the rest
is reading, printing and terms. It imports only Python's standard library and
shares no code with holpy. It was written from the rules of the logic, with other data structures than
the kernel, so a mistake in one is unlikely to be in the other.

## One theorem

```bash
python -m holpy.replay export ergodic.birkhoff -o birkhoff
```

makes a folder with `proof.txt`, `checker.py` and a short `README.md`. The proof file has the
theorem, everything in the library that it rests on, and nothing else. For Birkhoff's ergodic
theorem that is 394 proved theorems in 2.9 MB (0.7 MB compressed). Anyone with Python can check it,
without holpy:

```bash
cd birkhoff
python checker.py proof.txt                # 1.4 seconds
python checker.py proof.txt --statements   # also print what was taken without proof
```

If somebody else sends you such a folder, use a `checker.py` from a holpy release, not the copy in the folder. And
an accepted file shows that *some* statement is proved, with the definitions that the file brings. Whether
it is the one you mean is a second question. [`examples/timetable`](../examples/timetable/README.md) has tools that
answer it for one kind of problem: they make the statement again from the receiver's own input.

The checker prints the theorem, the names of the axioms, imports and oracle answers that it rests on, and
how many rules of definitions it uses.

## Whole theories

```bash
python -m holpy.replay library                    # the bundled library
python -m holpy.replay library mythy --path ~/my-theories --import my_macros
```

writes one file per theory, with all it imports, and checks them in order. On 2026-12-29 the checker
accepted all 4,715 stored proofs of the bundled library: 1.3 million steps in 13 seconds and 700 MB of
memory. Writing the files takes about 14 minutes of CPU time, since holpy has to expand every macro. They
are 31 MB, 7 MB compressed. CI does this for every pull request. Taken without proof are the 21 axioms and
151 imports; no proof has an oracle answer. The 408 rules of definitions are made by the checker itself.

## Definitions

A definition also adds statements without a proof. A bad one makes everything provable: `c = ~c`, or a
type with a value for each predicate on it. So the file does not state the rules of a definition as
facts. It gives the definition, and the checker makes the rules after it has checked the form:

| In a theory | In the file | What the checker asks |
|---|---|---|
| `def` | `define` | an equation `c x y = t`; `t` has no other variables or type variables, and not `c` |
| `def.ind` | `define` | constructor patterns that do not overlap; in each recursive call one fixed argument is a part of what it was |
| `def.pred` | `inductive` | a premise is the predicate applied to arguments, or does not mention it |
| `type.ind` | `datatype` | an argument has the type itself or a type without it; one constructor has no argument of the type |
| `type.def` | `typedef` | a closed predicate, and a theorem that it holds for some value |

A constant without a definition (`def.ax`) or a type without one (`type.ax`) is only declared. What is known about it are
axioms and imports, which the checker lists.

**Order.** A constant or type is defined once, and before any other definition, axiom, import or oracle
answer speaks about it. A later definition could contradict what was said.

**Overloading** makes the order harder to see, since `+` gets a definition at each type, some of them much
later. Take `q = r (0::nat)`, and later `r (n::nat) = ~q`: neither mentions itself, but together they say
`q = ~q`. The checker follows each use through all definitions in between. A use at a type where the
constant has no definition closes that type for good. A use at a type variable, such as `<=` in `x < y`, stays
open, and is looked at again at each instance; an overloaded constant may leave open only uses at smaller types. So
following the definitions always ends. That this, with definitions that do not overlap, is enough for
consistency is the theorem of Ondřej Kunčar and Andrei Popescu, *A Consistent Foundation for Isabelle/HOL*
(ITP 2015). Their theorem is about equations and type definitions. For the other three forms the checker relies on
the standard facts that such functions, least predicates and types of finite trees exist in higher-order logic with an
infinite type.

What this gives: if the axioms, imports and oracle answers are true in some model of higher-order logic, the
definitions add no contradiction to them. This is an argument on paper, written in the comments of the class
`Definitions`; it is not machine-checked.

## What an accepted file establishes

If the checker is right, the printed theorem follows from the printed statements by the rules of
higher-order logic. You do not have to trust holpy's kernel, its macros, its parser or the
export: a mistake there gives a file that is refused, or a theorem that is not the one you wanted,
which you can see because the checker prints it.

What you still trust:

- the checker and Python;
- every statement *taken without proof*. The checker names them with the reason. An `import` is
  proved in another system, an `oracle` is an answer that holpy computed;
- that a definition says what its name suggests. The checker makes sure that definitions cannot
  add a contradiction, not that `continuous` means continuous. `--statements` prints them.

`python -m holpy.trust` gives the same account from inside holpy, with the state of the certificates of
imports. The two accounts are computed separately. For the library they agree: no theorem rests, in the
checker, on an axiom, import or oracle that `holpy.trust` does not list. For 159 theorems `holpy.trust` lists
more, because it also counts steps that the stored proof makes and does not use.
