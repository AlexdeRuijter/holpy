# What you trust when holpy says "proved"

This page says what has to be right for a theorem of a holpy library to hold, and how to see it
for one theorem. Numbers are for the library as of 2026-12-29.

## Ask for one theorem

```bash
python -m holpy.trust                                  # the bundled library, summed up per theory
python -m holpy.trust --theorem ergodic.birkhoff       # one theorem, in full
python -m holpy.trust logic nat --forbid oracle        # exit code 1 if a theorem rests on an oracle
python -m holpy.trust --change nat.nat_less_eq_def_1   # what a change of this definition touches
python -m holpy.trust mythy --path ~/my-theories --import my_macros    # your own theories
```

The command replays the stored proofs, takes from the kernel's report what each proof cites with
every macro expanded, and follows the citations down to what has no proof. The whole library takes
about 14 minutes of CPU time, or 4½ minutes with four processes. With `--save FILE` a later run replays
only the theories that changed; a change in holpy itself replays everything.

| Rests on | Theorems |
|---|---|
| definitions and axioms, by kernel steps alone | 1,152 |
| also a statement that HOL Light or Lean proves | 3,605 |
| also a step that an oracle decided | 114 |
| a statement without a proof, an open step or a refused proof | 0 |

Each of the 4,871 theorems is counted once, in the lowest row that applies. The 151 imported
statements themselves are in the second row.

## The trusted base

A theorem holds if everything below is right.

**1. The rules of the logic.** `holpy/kernel/thm.py` has the 15 primitive rules (`primitive_deriv`),
and `term.py` and `type.py` have the terms, types and substitution that they use. `theory.py` runs
a proof through the rules. A `Thm` is an ordinary Python object and anyone can make one, so a theorem
is not proved because a `Thm` exists. It is proved when `Theory.check_proof` accepts its proof.

**2. The axioms.** There are 21 (item type `thm.ax`). 18 are in `logic_base` and are the logic: the
rules of the connectives and quantifiers, `classical`, `extension`, `eta_conversion`, the two rules of
`if`, and choice (`some_AX`). The others are `set.member_collect` and `set.member_ext`, which say what
a set is, and `nat.division_0`, which says what `DIV` and `MOD` are.

**3. Definitions.** A definition adds a constant or a type with its defining rules, which are taken
without a proof. `holpy/server/items.py` is trusted to accept only forms that cannot add a
contradiction: a constant equal to a closed term made of what exists already (`def`), primitive
recursion (`def.ind`), inductive predicates (`def.pred`), datatypes (`type.ind`), and a type in
bijection with a non-empty set (`type.def`). This is checked by code and tests, and a second time by
the [separate checker](replay.md#definitions), which shares no code with the loader and accepts all definitions of
the library. There is no machine-checked proof that the accepted forms are safe.

**4. Reading the statement.** The library stores statements and proofs as text. The parser and type
inference (`holpy/syntax`) are trusted to read a statement as you do. If they read it differently,
the proof is of what they read.

**5. Imports, where a theorem has them.** 151 statements are stored without a proof because HOL Light
(150) or Lean (1) proves them. `real` is a declared type whose axioms are among them, so nearly all
of analysis rests on some. For an import you trust the other prover, its axioms, and the translation: a map from holpy's
types and constants to those of the other system. For each constant in the map, the axioms or the
definition that holpy has for it are proved in the other system as well, so a constant cannot stand for
something with other properties. The report shows the state of each certificate. `verified` means that the
statement and the map are the ones that were checked, by comparing a hash. It does not run the other
prover; the release workflow does.

**6. Oracles, where a theorem has them.** A macro of level 0 is evaluated and its answer is taken. All
other macros are expanded and their steps checked, so a mistake in one can make a proof fail but
cannot prove anything false. There are 11 macros of level 0: `nat_eval`, `int_eval`, `real_eval`,
`int_const_ineq`, `real_const_eq`, `real_const_ineq`, `real_compare`, `const_inequality`, `real_norm`,
`sympy` and `z3`. The library uses two: `real_norm` in 11 proofs, and `z3` in 3 proofs of the example
theory `hoare_test_output`. For these you trust Python code of holpy, sympy or Z3.

**7. Python and the machine.**

## What is not trusted

pyproof, the tactics, `by(auto)` and the other automation, the macros that expand, and whoever or
whatever wrote the proof. They only make proofs, and the kernel checks the result.

## What this does not protect against

- **Loading is not checking.** `basic.load_theory` believes the file: a theorem is available
  whether its proof is right or not. `scripts/check_library.py`, `python -m holpy.trust` and pyproof's
  `recheck_theory` replay the proofs and compare each result with the stated theorem.
- **Code in the same process.** Macros are Python and run in the process that checks. A macro can
  change the kernel's objects, by accident or on purpose. So these checks guard against wrong
  proofs, not against hostile code. Only import macro modules that you would also run. The separate
  checker of [`holpy.replay`](replay.md) runs in a process of its own and reads only a text file.
- **The wrong statement.** A proof says nothing about whether the statement or a definition says what
  was meant.
