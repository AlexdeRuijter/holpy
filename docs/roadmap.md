# Roadmap to 1.0

What holpy 1.0 should be, what is there, and what is missing. The direction and the
order are decided; details can change while the work goes on. State: 2026-12-29, version 0.5.1.

**The aim.** Mathematics can be developed in Python, and its proofs can be handed over as files that anyone can check
without holpy.

**Who it is for.** Both groups below. They need each other: a checked answer is only as good as the theorem behind it, and somebody
has to formalize that theorem.

1. *People who compute an answer in Python and want to prove that it is correct.* The front page speaks to them, and the first example
   is a checked answer. When time is short, this route is finished first.
2. *People who want to prove their own theorems.* Their route is one click away: the pyproof tutorial and the library.

**What holpy does not promise:** to be a complete library of mathematics. The library grows where a verification or a piece of research
needs it.

**1.0 is ready when**

- somebody who does not know the project can judge how far to trust a result, and can try holpy in a few minutes;
- an answer computed in Python can be turned into a package that is checked without holpy, and it is clear that the checked
  statement is about the input that was given;
- the public interface and the format of stored proofs have a written promise;
- two simple AI agents that have only the documentation can each do one task: verify a result, and prove a small theorem (F4).

There is no date. 1.0 follows from these points.

## What is there

| Question | Answer now |
|---|---|
| Can a theorem be checked without holpy? | Yes. `python -m holpy.replay export` writes a folder with the proof and a checker in one Python file ([replay.md](replay.md)). CI checks the whole library this way for every pull request. |
| Is it clear what a theorem rests on? | Yes. `python -m holpy.trust` lists axioms, imports and oracles ([trust.md](trust.md)). |
| Can a definition add a contradiction? | The separate checker refuses the forms that can. The argument for this is on paper, not machine-checked. |
| Does the library use steps taken on trust? | No oracle step is left since #321. 151 statements are imported from HOL Light and Lean, and 3,716 of the 4,866 theorems rest on at least one. |
| Can an answer of another program be checked? | Yes, for small instances: the train network of #295. |
| What does a change cost? | Measured for definitions and for statements ([measurements.md](measurements.md)). |
| Is holpy tested? | On Linux with Python 3.10 to 3.13, and on Windows. The tests on macOS rarely run: GitHub cancels most of them. |

## The timeline

Each item is meant to become one issue.

| Phase | What it gives | Depends on |
|---|---|---|
| A. A green check means something | Nothing with a broken test or proof can be merged or published | |
| B. The rules are written down | How to report, contribute and cite, and how long a proof stays checkable | |
| C. Sessions instead of global state | Two theories can be open at once without touching each other | A1 to A3 |
| D. A stable interface | A few names that stay the same, and the `holpy` command | C |
| E. From an answer to a checked package | The main demonstration of 1.0 | D1 for the last step |
| F. The front door | README, documentation site, examples | D, E |
| G. An identity of its own | An address that belongs to the project | F |

**What can go on beside C:** all of A and B, the speed and the input of a certificate (E1 to E3), Z3 and SymPy as optional packages (D5), and new theorems.
**What waits for C:** the public interface and the command (D1, D2), extensions (D3), the one command of E4, and the README and the
documentation site, which would otherwise show an interface that is about to change.

### A. A green check means something

**A1. Require passing checks before a merge.** The rules on `main` ask for a pull request, but not for a passing check. Decided: every
merge waits for them.
- *Done when* a pull request with a failing Linux, Windows, package, library or replay job cannot be merged.
- *Cost:* a merge waits for the slowest job, now 20 to 40 minutes. A7 and A8 shorten that.
- *Depends on* A2 and A3. A maintainer has to change the setting.

**A2. Let real lint errors fail CI.** All 1,004 findings are ignored now. 32 can be mistakes: 15 redefinitions, 14 undefined
names, 3 repeated keys.
- *Done when* those 32 are repaired or explained, and a new one fails the job. The other findings can be cleaned up slowly.

**A3. Let failing tests on Windows fail CI.** The job reports success whatever the tests do. On the last run that we read, all tests passed.
- *Done when* one failing test makes the job fail.

**A4. Test macOS on a schedule.** Of the last 29 finished runs one passed; the others were cancelled, most by a newer push or for lack of machines.
- *Done when* macOS is tested once a week and before a release, and a cancelled run is not shown as a failure of `main`.

**A5. Check the library before a release.** The release workflow runs the tests and the external checkers. It does not run the library check or the
separate checker.
- *Done when* neither can be skipped, and the release has a report of what its theorems rest on.

**A6. Attack the checking itself.** Until 0.5.0 a mistake in the kernel let `false` be proved (#317).
- *Done when* CI gives the kernel and the separate checker the same wrong proof steps, made at random, and compares what they refuse; and when
  changed proofs and changed definitions are measured as changed statements are now.

**A7. Run the tests of the scripts in parallel.** In the last full run on `main` they took 21 minutes, on one core. No other job took more than 6.
- *Done when* no job takes more than about 6 minutes. This is the largest gain, so it comes before A1 if possible.

**A8. Skip theories that did not change.** The result for a theory can be kept if the theory, everything it imports and the checking code are all the
same. `holpy.trust --save` already works this way, with a hash of the three.
- *Done when* the library jobs do this in pull requests, and every release still checks everything from the start.
- *Gain:* of the last 40 merges into `main`, 17 left the checking code alone. The other 23 still need a full check.

### B. The rules are written down

**B1. A policy for mistakes in the logic: `SECURITY.md`.**
- *Done when* it says how to report one, which versions get a fix, and when a release is withdrawn from PyPI.

**B2. A policy for the format of proofs.** Somebody who publishes a paper with a holpy proof wants to check it in ten years.
- *Done when* it is written which versions read which stored proofs, exported packages carry the version of their format, and CI keeps and checks an
  old package. A package has its checker inside and needs only Python, so this can be a strong promise.

**B3. A guide for contributors: `CONTRIBUTING.md`.** With a short route of its own for adding a theorem, and templates for issues and pull requests.
- *Done when* somebody can add a theorem without asking how.

**B4. Make holpy citable.** `CITATION.cff` and a DOI through Zenodo.
- *Done when* a release has a DOI and the README shows how to cite. A maintainer has to connect Zenodo.

**B5. Tidy the repository.** Working notes in `docs/`, a Chinese README that names two branches that do not exist, old branches, GitHub releases that
are missing since 0.1.0, a description that is still that of upstream.
- *Done when* everything in `docs/` is there for a reader, and the front page of the repository is right.

### C. Sessions instead of global state

Loading a theory stores it in one place that the whole Python process shares, and every function uses whatever was loaded last. Decided: this is
replaced before the public interface is built, not after. It is the largest job here, so it goes in small steps. After each one the library
replays, all tests pass, and the old imports and theories work.

A first count, without the tests:

| Shared state | Where it is used |
|---|---|
| The current theory (`theory.thy`) | about 250 lines in 50 files, 22 of them in pyproof |
| The context: variables and definitions in scope | about 65 lines in 9 files |
| The cache of loaded theories | about 45 lines in 12 files |
| The registries of macros, methods, operators and pyproof's own tables | filled when a module is imported |

**C1. Inventory and design.** Which state exists, who reads and who changes it, and what a session holds.
- *To settle in the design:* what belongs to a session and what may stay shared (macros are Python code, theories differ); how a function gets its session; and
  the kernel. In `holpy/kernel` only `theory.py` holds the current theory and the table of macros, and `proofterm.py`
  reads both. The rules of the logic do not use them.
- *Done when* the design is a short page with the order of the steps, and the maintainer has approved it, with every change to the kernel named. No code before that.

**C2. A session object beside the old state.** It holds a theory, a context and a cache. The old names work on one default session.
- *Done when* nothing changes for existing code, and a test opens two theories next to each other. *Depends on* C1.

**C3. Move the packages, one pull request each.** From the bottom up: loading, parser and printer, logic, data and macros, server, pyproof.
- *Done when* no code in holpy reads the shared state, except through the old names, and a test refuses new uses. *Depends on* C2.
- *Watch:* pyproof has nearly half of the files that use the current theory. Also watch speed. Measure loading and checking before and after each step.

**C4. Say goodbye to the old names.** They give a warning that names the replacement, for at least one release.
- *Done when* two sessions can be used in turn, in any order, with the same results as alone, and 1.0 states whether two threads may each use one. *Depends on* C3.

### D. A stable interface

**D1. Design and build the public interface.** A few names to open a session, load a theory, find a theorem, check it, see what it rests on and export it, with types.
- *Done when* the maintainer has approved the design, and checking a stored theorem takes about four lines instead of the eight in the README. *Depends on* C2 for the
  design and C3 for the code.

**D2. The `holpy` command.** `check`, `trust`, `replay` and later the command of E4 under one name. The `python -m` commands stay.
- *Done when* they share their help, exit codes and an output for programs. *Depends on* D1.

**D3. A defined interface for extensions.** Two folders with a theory of the same name hide each other, and one theory that needs something that is
missing stops the others on the path from loading.
- *Done when* an extension states its name, the versions of holpy it works with, its theories and its macros; has its own name space; and fails with a clear
  message, without ever leaving a part out silently. *Depends on* D1.

**D4. Export a topic.** `export` takes several theorems at once and writes what they need.
- *Done when* it also writes a readable list of definitions and statements (#322 can make it), what they rest on, how to repeat the check, and all names in the package, so
  that the author sees what is made public.

**D5. Make Z3 and SymPy optional.**
- *Done when* `pip install holpy` installs neither, the library and pyproof work without them, and a step that needs one says how to get it.

**D6. Say what is stable.** Symbolic integration, geometry, and the verification of imperative and parallel programs are older applications.
- *Done when* each is marked as stable or experimental, it is decided whether they stay in the package, and the old path `holpy.logic.pyproof` is gone.

### E. From an answer to a checked package

**E1. Evaluate every number once.** The train network of #295 takes 13 seconds for 10 connections and 61 for 40, almost all for arithmetic on known
numbers, and each claim is evaluated five times.
- *Done when* it happens once. That should bring 61 seconds down to about 14.

**E2. Make a single evaluation cheaper.** Whole numbers over a common denominator, and shared parts evaluated once. With E1 alone, 10,000 connections would still
take about an hour.
- *Done when* 1,000 connections take a few minutes, and a curve of time against size is published. *Depends on* E1.

**E3. Tie the statement to the input.** The separate checker shows that the printed theorem is proved, not that it is about the file that the
user gave. That rests on the script that writes the statement.
- *Done when* a package contains the input and a short, separate reader that writes the statement again from it, and the checker compares the two. That reader is then
  what is left to trust.

**E4. One command from an instance to a package.** `holpy.replay export` works on stored theorems, and the example of #295 does not store its proof.
- *Done when* one command makes the folder from an instance and its certificate, and `python checker.py` checks it on a machine without holpy.
- *Depends on* D1 and E3. This is the first part of the public interface and of the `holpy` command.

### F. The front door

**F1. A new README.** What it is, why use it, how to try it, for the first group, with one link to the route for the second. It says clearly
that holpy is not a complete library of mathematics. The trust notice stays, short and visible.
- *Who:* the maintainer writes it, or at least part of it. Others only prepare: checked examples, current numbers and links.
- *Done when* the first example is a checked answer. *Depends on* D1. When D1 is done, remind the maintainer that this is next.

**F2. A documentation site.** Two routes, *verify an answer* and *prove your own theorem*, with getting started, a pyproof tutorial, trust and replay, what the imports say and where they come from, and a reference made from the code.
- *Done when* both routes can be followed from start to end with only the site. *Depends on* D1.

**F3. Five examples that CI runs.** The first is the train network.
- *Done when* each starts from a question that a reader understands, and shows a right and a wrong answer.

**F4. See where newcomers struggle.** Many people will use holpy through an AI agent. Give two fairly weak ones only the documentation: one verifies
a result, the other proves a small theorem.
- *Done when* both succeed without help, and what they stumbled over is repaired. Each round uses new agents and new tasks. *Depends on* E4 and F2.

### G. An identity of its own

**G1. A home that does not depend on one account.** An organization on GitHub first; a logo and a domain once there is a site to put them on.
- *Done when* the repository, PyPI and the links have moved. A transfer keeps issues and pull requests; leaving the fork network would lose them.
- *Depends on* the agreement of the author of the original HolPy.

## Not planned for 1.0

- **Construct the real numbers.** `real` is a declared type, and its laws are imports. If the reals were built from the rationals and
  their laws proved, about 3,400 of the 4,866 theorems (70%) would rest on definitions and axioms alone, against 1,150 (24%) now.
  The other 1,465 also use imported facts of analysis, mostly about integrals and derivatives.
  Decided for after 1.0. Fewer imports in the library is the longer goal; until then other provers have checked them.
- **A machine-checked proof that the separate checker is right.** Its rules of logic are about 140 lines, so this is possible, but
  it is a research project of its own. [Candle](https://cakeml.org/itp22-candle.pdf) has such a proof for a prover like HOL Light.
- **A browser for the library**, with a page for each theorem: statement, assumptions, proof. #322 and `holpy.trust` make most of the content.
- **A trial by people outside the project**: one checks a package without installing anything, another writes an extension without a change to holpy.
  Welcome at any time, and wanted before a paper.
- **The same theorems in another prover**, to compare length and effort.
- Editor support, commands such as `init` and `doctor`, a charter for governance, enhancement proposals, more repositories. These wait until more people
  work on holpy.
