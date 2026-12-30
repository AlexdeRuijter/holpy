# holpy

Higher-order logic (HOL) theorem prover and proof assistant in Python.

This distribution contains the core library: kernel, logic, data types, parser,
proof state, automation, and the bundled theory library. The web IDE and the
veriT/SMT proof-reconstruction module are not part of this distribution; they
remain in the git history of the repository and of upstream HolPy.

## Status and limits

holpy 0.5.1 is an alpha release and its public API may change before 1.0. For
0.5.1 (measured 2026-12-29), 4,720 of 4,871 library theorems have a proof that replays in the
kernel, and none contains `sorry`. The other 151 are imports: HOL Light or Lean proves them, and
HolPy takes them without a proof of its own. Some proof steps are
decided by trusted oracles that expand to no kernel inferences (Z3, sympy and
numerical evaluation of real constants); see the `CHANGELOG.md` "Known issues"
section for the list and for the remaining known failures.

## Installation

```bash
pip install holpy
```

holpy 0.5.1 is an alpha release. It supports Python 3.10 to 3.13. The package
bundles its theory library, so no extra data download is needed. `z3-solver` is
a core dependency.

## Quick start

Load the bundled `logic` theory and re-check one of its stored proofs:

```python
from holpy.logic import basic, context
from holpy.server import server

basic.load_theory("logic")

data = basic.load_json_data("logic")
item = next(i for i in data["content"] if i["name"] == "conj_comm")
context.set_context(None, vars=item["vars"])
state = server.parse_proof(item["proof"])
print(state.prf.items[-1].th)
```

Output:

```text
|- A & B <--> B & A
```

The bundled theories live in `holpy/library`; the next section explains where
holpy looks for yours.

## Proofs in plain Python

`holpy.pyproof` (new in 0.2.0) reads a proof written as a Python function
and compiles it to an ordinary HolPy proof, which the kernel checks. The
function is parsed with `ast` and never executed, so it must live in a file:

```python
from __future__ import annotations   # required once a signature uses `nat`, `real`, ...

from holpy.pyproof import L, by, given, show, theorem

@theorem(theory="logic_base")
def resolution_left(A: bool, B: bool):
    given(A | B, ~A)
    show(B)
    if A:
        from_a: B = L.negE_gen       # a step: name, statement, reason
    if B:
        from_b: B                    # no reason: B is a fact in scope
    return L.disjE(from_a, from_b)   # proves the statement after show

print(resolution_left.check())   # |- A | B --> ~A --> B
```

A step is written like a typed local variable, and the statement may be left out
when a theorem applied to facts determines it (`lt = L.real_lt_le(ne)`). The
explicit form `assert P, by(...)` means the same and keeps working; use it to
draw attention to a step.

`report(module)` lists each theorem of a module as proved, conditional,
unproved or axiom, with every `sorry`, axiom, import from another prover and
oracle it rests on, and `python -m holpy.pyproof check <module>` exits
non-zero when a proof fails or has a gap. While you work on one theorem of a
long module, `check <module> --only <theorem>` compiles that proof alone, and
`--jobs 4` checks a whole module in four processes. The tutorial
[`docs/tutorial/pyproof.ipynb`](https://github.com/AlexdeRuijter/holpy/blob/v0.5.1/docs/tutorial/pyproof.ipynb) walks through the
language, and the docstring of `holpy.pyproof` holds its syntax table.

## Checking the answer of another program

[`examples/timetable`](https://github.com/AlexdeRuijter/holpy/tree/main/examples/timetable) is a
small complete example. An ordinary solver computes the smallest period at which a train network
can run, and also gives a certificate. holpy turns the certificate into a proof that the kernel
checks, so the solver need not be trusted: a wrong answer is rejected, with the reason.

## Your own theories

holpy searches for `<name>.json` theory files in this order:

1. for a user other than `master`, that user's directory,
   `holpy._paths.user_dir(username)`;
2. the directories in `HOLPY_THEORY_PATH`, split on `os.pathsep`, in order;
3. directories added with `holpy.add_theory_path()`, most recently added first
   unless `prepend=False`;
4. the bundled library, `holpy._paths.library_dir()`.

The first file with a given theory name wins, so an earlier directory shadows
the same name later on the path. Missing directories are skipped with a
warning, and a shadowed name is reported once.

Put your theory in a directory and add that directory at run time:

```python
import holpy
from holpy.logic import basic

holpy.add_theory_path("~/my-theories")   # searched before the bundled library
basic.load_theory("mythy")               # reads ~/my-theories/mythy.json
```

The same directory can be supplied from the environment:

```bash
HOLPY_THEORY_PATH=$HOME/my-theories python your_script.py
```

`HOLPY_USER_DIR` sets the data root for per-user theory directories
(`holpy._paths.user_dir(username)` for a username other than `master`; the
default `master` uses the bundled library). `HOLPY_LIBRARY_DIR` points
`holpy._paths.library_dir()` at another directory, for example a writable
checkout when you need to rewrite the bundled theories; it replaces the
bundled library location, so the built-in theories are found only if that
directory contains them or another search-path entry provides them.

`holpy.find_theory(name)` returns the file that would be loaded and raises
`FileNotFoundError` when the name is not on the path. A theory that needs extra
macros must import their Python module first.

## Proof levels

`holpy.proofs` stores and converts proofs at a chosen amount of detail.
`Level.MACRO` keeps macro-level lines and stores `th` only where checking
requires it; `Level.ANNOTATED` keeps `th` on every line. A stored proof can be
condensed, expanded, or queried:

```python
from holpy.logic import basic
from holpy.kernel import theory
from holpy.proofs import (
    Level, ProofContext, condense, condense_theory, expand, expand_theory,
    level_of,
)

basic.load_theory("logic", limit=("thm", "conj_comm"))
data = basic.load_json_data("logic")
item = next(i for i in data["content"] if i["name"] == "conj_comm")
ctx = ProofContext(vars=item["vars"], thy=theory.thy)

print(level_of(item["proof"], ctx=ctx).name)          # ANNOTATED
compact = condense(item["proof"], Level.MACRO, ctx=ctx)
print(level_of(compact, ctx=ctx).name)                # MACRO
print(expand(compact, Level.ANNOTATED, ctx=ctx)[-1]["th"])
# ⊢ A ∧ B ⟷ B ∧ A
primitive = expand(compact, Level.PRIMITIVE, ctx=ctx)
print(level_of(primitive, ctx=ctx).name)              # PRIMITIVE
```

`expand_theory(data, level)` and `condense_theory(data, level)` apply the same
operations to every theorem in a theory dictionary; `condense_theory` leaves a
theorem at `ANNOTATED` when condensing would change checking and records its
name on the result's `guard` attribute. At `Level.PRIMITIVE`, `expand` replaces
every non-oracle macro line by a `subproof` line that holds the expansion and
keeps the original rule, arguments and `prevs` in `expanded_from`; `condense`
copies the proof unchanged, and `level_of` reports `PRIMITIVE` when no
expandable macro line remains and every line has a statement. Expanding to
`PRIMITIVE` needs every stored line to print back, and a proof that cites a line
from itself cannot be expanded.

## Checking the library

`scripts/check_library.py` replays the stored proof of each theorem and reports
a per-theorem status (`ok`, `gaps`, `fail`, or `noproof`):

```bash
python scripts/check_library.py logic --out /tmp/logic_check.tsv
```

A recorded run is in `docs/library_check.tsv`; the numbers for 0.5.1 are also in the
`CHANGELOG.md` "Known issues" section. Replaying all 4,871
theorem rows for 0.5.1 (2026-12-29, Python 3.13,
`scripts/check_library.py --jobs 4`) gave `ok` 4,720, `gaps` 0, `noproof` 151
and `fail` 0. `ok` means the stored proof replays in this kernel; the 151 theorems without a
stored proof are not verified by HolPy itself but are certified imports from HOL Light or Lean.

`python -m holpy.trust --theorem realset.sup` says what one theorem rests on: the axioms, the
imports and the oracles, also through the theorems it cites.
[`docs/trust.md`](https://github.com/AlexdeRuijter/holpy/blob/v0.5.1/docs/trust.md) says exactly what has
to be trusted.

To check a theorem without holpy, `python -m holpy.replay export ergodic.birkhoff -o birkhoff`
writes it to a folder with all it rests on and a checker in one file, which needs only Python. See
[`docs/replay.md`](https://github.com/AlexdeRuijter/holpy/blob/v0.5.1/docs/replay.md).

## Experimental

`holpy.integral` (symbolic integration) is experimental in 0.5.1. Its API
may change, and three of its tests are marked as expected failures because the feature they
test is missing (`docs/integral_test_triage.md`, which also lists what its rules do not
check yet).

## Development

```bash
git clone https://github.com/AlexdeRuijter/holpy.git
cd holpy
python -m venv .venv
source .venv/bin/activate
pip install -e ".[dev]"
pytest
```

The tests can also be run with the standard library:

```bash
python -m unittest discover -s holpy -t . -p "*_test.py"
```

## Layout

* `holpy/kernel`: kernel for higher-order logic (types, terms, theorems, proofs,
  macros, theories, extensions).
* `holpy/logic`: base logic, matching, conversions, tactics, and automation.
* `holpy/data`: standard data types (nat, int, list, set, real, ...).
* `holpy/syntax`: parsing, type inference, and printing.
* `holpy/server`: proof states, tactics, and methods.
* `holpy/prover`: proof reconstruction, SMT/SAT bridges, simplex, omega.
* `holpy/integral`: symbolic integration (experimental; see above).
* `holpy/geometry`, `holpy/paraverifier`, `holpy/imperative`: additional
  application modules.
* `holpy/library`: bundled JSON theory library.
* `docs/`: tutorials and long-form documentation.
* `scripts/`: development-only utilities.

## Authors

holpy was created by **Bohua Zhan** (`bzhan@ios.ac.cn`). The kernel, logic,
data types, syntax, proof state, automation, and the original application
modules are his work; the bundled theory library originates from his project.

This repository is a fork of Bohua Zhan's holpy, used with his agreement; see
[`AUTHORS.md`](https://github.com/AlexdeRuijter/holpy/blob/v0.5.1/AUTHORS.md) and [`LICENSE`](https://github.com/AlexdeRuijter/holpy/blob/v0.5.1/LICENSE).

This distribution is maintained by **Alex de Ruijter**
(`A.L.deRuijter@tudelft.nl`), who prepared the PyPI packaging, the
`holpy.*` namespace migration, and the build/test infrastructure. See
[`AUTHORS.md`](https://github.com/AlexdeRuijter/holpy/blob/v0.5.1/AUTHORS.md) for the full attribution and contributor list.

## Documentation

* `docs/tutorial/`: notebooks introducing the backend and logic.
* `docs/integral_tutorial/`: symbolic-integration tutorial.
* `holpy/integral/README.md`: integration coverage and references.
