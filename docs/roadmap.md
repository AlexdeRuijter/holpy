# Roadmap to 1.0

What holpy 1.0 should be able to show, what is there, and what is missing. This is a plan: the order can change, and
nothing here is a promise. State: 2026-12-29, release 0.5.0 and the pull requests that were open that day.

**The aim.** Mathematics can be developed in Python, and its proofs can be handed over as files that anyone can check
without holpy.

## What is there

| Question | Answer now |
|---|---|
| Can a theorem be checked without holpy? | Yes. `python -m holpy.replay export` writes a folder with the proof and a checker in one Python file ([replay.md](replay.md)). CI checks the whole library this way for every pull request. |
| Is it clear what a theorem rests on? | Yes. `python -m holpy.trust` lists axioms, imports and oracles ([trust.md](trust.md)). |
| Can a definition add a contradiction? | The separate checker refuses the forms that can. The argument for this is on paper, not machine-checked. |
| Does the library use steps taken on trust? | No oracle step is left with #321. 151 statements are imported from HOL Light and Lean, and 3,716 of the 4,866 theorems rest on at least one. |
| Can an answer of another program be checked? | Yes, for small instances: the train network of #295. |
| What does a change cost? | Measured for definitions and for statements ([measurements.md](measurements.md)). |

## What is missing for 1.0, in the proposed order

**1. Faster arithmetic.** The train network of #295 takes 13 seconds for 10 connections and 61 for 40, almost all for
arithmetic on known numbers.
- Evaluate each claim once. It happens five times now; once would take about 14 of the 61 seconds.
- Then make a single evaluation cheaper: whole numbers over a common denominator, and shared parts evaluated once. At the present
  cost, 10,000 connections would still take about an hour.
- Goal: 1,000 connections in a few minutes, and a published curve of time against size.

**2. From an input file to a checked statement.** The separate checker shows that a printed theorem is proved. It does not show
that the theorem is about the file that the user gave. That now rests on the script that writes the statement.
- The package contains the input file and a short, separate reader, which writes the statement again from the input. The checker
  compares it with the theorem that was proved.
- What is then left to trust is that reader, and it is small enough to read.

**3. One command from an instance to a package.** `holpy.replay export` works on stored theorems, and the example of #295 checks a
proof that it does not store. One command should make the folder from an instance and its certificate, and `python checker.py`
should check it on a machine without holpy. Together with 1 and 2 this is the main demonstration of 1.0.

**4. A defined interface for extensions.** An extension is now a folder on the theory path, and its macros are Python modules that
must be imported first. Two folders with a theory of the same name hide each other. holpy reads the imports of every theory on
the path, so one theory that needs a newer holpy stops the rest from loading. An extension should:
- say its name, the holpy versions it works with, its theories and its macro modules;
- have its own name space for theories;
- fail with a clear message if something it needs is missing, and never leave a part out silently.

**5. Export of a topic.** `export` takes several theorems at once and writes what they need. For a topic it should also write
a readable list of definitions and statements, what they rest on, the examples and how to repeat the check, and a list of all
names in the package, so that the author sees what is made public.

**6. More tests of the checking itself.** One mistake in the kernel let `false` be proved until 0.5.0 (#317).
- Give the kernel and the separate checker the same wrong proof steps, made at random, and compare what they refuse.
- Change a proof and keep its statement; change a definition and keep statement and proof. Only changed statements are measured.
- Run the separate checker in the release workflow too.

**7. Smaller things that 1.0 needs.** `z3-solver` and `sympy` as optional extras; removal of the old path
`holpy.logic.pyproof`; a page on what each group of imports says and where it comes from.

## After 1.0, unless decided otherwise

- **Construct the real numbers.** `real` is a declared type, and its laws are imports. If the reals were built from the rationals and
  their laws proved, about 3,400 of the 4,866 theorems (70%) would rest on definitions and axioms alone, against 1,150 (24%) now.
  The other 1,465 also use imported facts of analysis, mostly about integrals and derivatives.
- **A machine-checked proof that the separate checker is right.** Its rules of logic are about 140 lines, so this is possible, but
  it is a research project of its own. [Candle](https://cakeml.org/itp22-candle.pdf) has such a proof for a prover like HOL Light.

## What needs other people

- Somebody outside the project who takes a package, installs nothing, runs the checker and reports what remains assumed.
- Somebody who writes an extension on a subject of their own, without a change to holpy.
- The same theorems in another prover, to compare length and effort.
