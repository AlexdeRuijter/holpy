# Checking a theorem without holpy

A stored proof is checked by holpy's kernel, in the process that also runs macros, tactics and the
parser. `holpy.replay` gives a second check that does not depend on any of these. It writes the
proof as primitive steps to a text file, and a separate program checks the file.

That program is [`holpy/replay/checker.py`](../holpy/replay/checker.py): one file of about 600
lines, half of them comments, printing and the command line. It imports only Python's standard library and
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

The checker prints the theorem, and the names of the axioms, definitions, imports and oracle answers that
it rests on.

## Whole theories

```bash
python -m holpy.replay library                    # the bundled library
python -m holpy.replay library mythy --path ~/my-theories --import my_macros
```

writes one file per theory, with all it imports, and checks them in order. On 2026-12-29 the checker
accepted all 4,720 stored proofs of the bundled library: 1.3 million steps in 13 seconds and 700 MB of
memory. Writing the files takes about 14 minutes of CPU time, since holpy has to expand every macro. They
are 31 MB, 7 MB compressed. CI does this for every pull request. Taken without proof are the 21 axioms, 408 rules of
definitions, 151 imports and 146 oracle answers.

## What an accepted file establishes

If the checker is right, the printed theorem follows from the printed statements by the rules of
higher-order logic. You do not have to trust holpy's kernel, its macros, its parser or the
export: a mistake there gives a file that is refused, or a theorem that is not the one you wanted,
which you can see because the checker prints it.

What you still trust:

- the checker and Python;
- every statement *taken without proof*. The checker names them with the reason. An `import` is
  proved in another system, an `oracle` is an answer that holpy computed;
- the **definitions**. The checker takes their defining rules as they are. It does not check that they
  are of a form that cannot add a contradiction. holpy's loader does (`docs/trust.md`).

`python -m holpy.trust` gives the same account from inside holpy, with the state of the certificates of
imports. The two accounts are computed separately. For the library they agree: no theorem rests, in the
checker, on an axiom, import or oracle that `holpy.trust` does not list. For 159 theorems `holpy.trust` lists
more, because it also counts steps that the stored proof makes and does not use.
