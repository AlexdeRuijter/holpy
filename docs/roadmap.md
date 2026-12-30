# Roadmap to 1.0

What holpy 1.0 should be, what is there, and what is missing. The direction and the
order are decided; details can change while the work goes on. State: the main branch on 2026-12-29, a little after version 0.5.1.

**The aim.** Mathematics can be developed in Python, and its proofs can be handed over as files that anyone can check
without holpy.

**Who it is for.** The three groups below. They need each other: a checked answer is only as good as the theorem behind it, somebody
has to formalize that theorem, and a proof is worth more when others can check it.

1. *People who compute an answer in Python and want to prove that it is correct.* The front page speaks to them, and the first example
   is a checked answer. When time is short, this route is finished first.
2. *People who want to prove their own theorems.* Their route is one click away: the pyproof tutorial and the library.
3. *People who want to check a proof of somebody else.* They need only the package and Python, not holpy. Their entrance says how to check a package and what the
   answer means.

**What holpy does not promise:** to be a complete library of mathematics. The library grows where a verification or a piece of research
needs it.

**1.0 is ready when**

- somebody who does not know the project can judge how far to trust a result, and can try holpy in a few minutes;
- an answer computed in Python can be turned into a package that is checked without holpy, and it is clear that the checked
  statement is about the input that was given;
- the public interface and the format of stored proofs have a written promise;
- two simple AI agents that have only the documentation can each do one task: verify a result, and prove a small theorem (F4);
- a person outside the project has checked a package without help (F5).

There is no date. 1.0 follows from these points.

## What is there

| Question | Answer now |
|---|---|
| Can a theorem be checked without holpy? | Yes. `python -m holpy.replay export` writes a folder with the proof and a checker in one Python file ([replay.md](replay.md)). CI checks the whole library this way for every pull request. |
| Is it clear what a theorem rests on? | Yes. `python -m holpy.trust` lists axioms, imports and oracles ([trust.md](trust.md)). |
| Can a definition add a contradiction? | The separate checker refuses the forms that can. The argument for this is on paper, not machine-checked. |
| Does the library use steps taken on trust? | Not on the main branch, since #321. In 0.5.1, 114 theorems still rest on one. 151 statements are imported from HOL Light and Lean, and 3,716 of the 4,866 theorems rest on at least one. |
| Can an answer of another program be checked? | For small instances: the train network in [`examples/timetable`](../examples/timetable/README.md). Its proof can be checked without holpy, for the network of the receiver. |
| What does a change cost? | Measured for definitions and for statements ([measurements.md](measurements.md)). |
| Is holpy tested? | On Linux with Python 3.10 to 3.13, and on Windows. The tests on macOS rarely run: GitHub cancels most of them. |

## The timeline

Each item is an issue. [#365](https://github.com/AlexdeRuijter/holpy/issues/365) lists them in this order and shows what is done.

| Phase | What it gives | Depends on |
|---|---|---|
| A. A green check means something | A change that fails a check cannot be merged or published | |
| B. The rules are written down | How to report, contribute and cite, and how long a proof stays checkable | |
| C. Sessions instead of global state | Two theories can be open at once without touching each other | A1 to A3 |
| D. A stable interface | A few names that stay the same, and the `holpy` command | C |
| E. From an answer to a checked package | The main demonstration of 1.0. One trial of the whole route comes before C3 | D1 for the final command |
| F. The front door | README, documentation site, browser for the library, examples | D, E |
| G. An identity of its own | An address that belongs to the project. No release waits for it | |

**What can go on beside C:** the rest of A once A1 to A3 are done, all of B, the speed and the input of a certificate (E1 to E3), the first trial (E5), Z3 and SymPy as optional packages (D5), the browser for the library (F6), and new theorems.
**What waits for C:** the public interface and the command (D1, D2), extensions (D3), the one command of E4, and the README and most of the
documentation site, which would otherwise show an interface that is about to change. The pages on trust and on checking a package do not wait.

### A. A green check means something

**A1. Require passing checks before a merge.** The rules on `main` ask for a pull request, but not for a passing check. Decided: every
merge waits for them.
- *Done when* a pull request with a failing lint, Linux, Windows, package, scripts, library, replay or external checker job cannot be merged.
- *Cost:* a merge waits for the slowest job, now 20 to 40 minutes. A7 and A8 shorten that.
- *Depends on* A2 and A3. A maintainer has to change the setting.

**A2. Let real lint errors fail CI.** All 1,004 findings are ignored now. 32 can be mistakes: 15 redefinitions, 14 undefined
names, 3 repeated keys.
- *Done when* those 32 are repaired or explained, and a new one fails the job. The other findings can be cleaned up slowly.

**A3. Let failing tests on Windows fail CI.** The job reports success whatever the tests do. On the last run that we read, all tests passed.
- *Done when* one failing test makes the job fail.

**A4. Test macOS on a schedule.** Of the last 29 finished runs one passed; the others were cancelled, most by a newer push or for lack of machines.
- *Done when* macOS is tested once a week and before a release, and a cancelled run is not shown as a failure of `main`.

**A5. Check what is really published.** The release workflow runs the tests on an editable checkout, and only imports the built wheel and loads `real` with it. It runs
neither the library check nor the separate checker.
- *Done when* the library check, `holpy.trust` and `holpy.replay` run from the installed wheel, and from an installation built from the source archive, both in a clean
  environment outside the checkout. Nothing is published if one fails, and a passed test of the checkout is not enough.
- *Also* a report of what the theorems rest on is published with the hashes of the files that passed, and anyone can make it again from them.

**A6. Attack the checking itself.** Up to 0.5.0 the kernel could take a copied term for another one, and `false` could be proved. #317 repaired
that for 0.5.1. A green check shows that the checks passed, not that no such mistake is left.
- *Every past mistake keeps a test.* The five that we looked up have one (#257, #258, #297, #299, #317), spread over four test files. Collect them, look for older
  ones in the changelog, and make a new test part of every such repair.
- *Wrong proofs stay refused.* Keep a set of invalid proofs and definitions, and give it to the kernel and to the separate checker.
- *The two are compared* on wrong steps made at random. That does not find a mistake that both make, so the set above is needed too.
- *Done when* CI does these three, and changed proofs and definitions are measured as changed statements are now.

**A7. Run the tests of the scripts in parallel.** In the last full run on `main` they took 21 minutes, on one core. No other job took more than 6.
- *Done when* no job takes more than about 6 minutes. This is the largest gain, so it comes before A1 if possible.

**A8. Skip theories that did not change.** A result can be kept as long as nothing changed that it depends on. `holpy.trust --save` already compares the theory,
all that it imports, the sources of holpy and the macro modules. It does not compare the version of Python, of packages such as Z3 and SymPy, or
the options of the check.
- *Done when* the library jobs in pull requests skip on a comparison that includes those too, a full check without anything kept runs every week and before
  every release, and a test shows that a change of each part leads to a new check.
- *Gain:* of the last 40 merges into `main`, 17 left the checking code alone. The other 23 still need a full check.

### B. The rules are written down

These texts are short. They start from templates of good existing projects, with credit and within their licences, and say openly that holpy is a young project
and that the rules can still change.

**B1. A policy for mistakes in the logic: `SECURITY.md`.**
- *Done when* it says how to report one, which versions of holpy and Python are supported, which get a fix, and when a release is withdrawn from PyPI.

**B2. Say what stays compatible.** Somebody who publishes a paper with a holpy proof wants to check it in ten years. That is a different promise from
one about the Python interface.
- *Done when* there is one promise each for the Python interface, the command, theories and names of theorems, pyproof sources, and exported packages; packages
  carry the version of their format; and CI keeps and checks an old one. A package needs only the checker, which is one file, and Python, so that promise can be strong.

**B3. A guide for contributors: `CONTRIBUTING.md`.** With a short route of its own for adding a theorem, and templates for issues and pull requests.
- *Done when* somebody can add a theorem without asking how: statement, explanation, source, proof, name, and what it rests on. 
- *With it,* a short `GOVERNANCE.md`: who maintains holpy, who decides, who approves a change to the kernel, and that this is a first version.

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
- *Start from the user.* Write the code that a user should be able to write, before it can run: open a session, load, find, check, see what a theorem rests on, export.
- *A theorem belongs to the environment that it was proved in.* Two sessions can define the same name differently. A `Thm` is only a statement with its hypotheses
  and does not know its theory. A small trial shows where that matters now: a proof that uses a theorem of another theory is refused when it is checked, because
  the theorem is looked up by name and its statement compared. But `add_theorem` accepts a bare `Thm` from anywhere. The design says at which point this is checked, who
  owns constants, types and definitions, and how two sessions share a common base.
- *Also to settle:* what may stay shared (macros are Python code, but an extension can bring its own); how a function gets its session; and the kernel. In
  `holpy/kernel` only `theory.py` holds the current theory and the table of macros, and `proofterm.py` reads both. The rules of the logic do not use them.
- *Done when* the design is a short page with the order of the steps, and the maintainer has approved it, with every change to the kernel named. No code before that.

**C2. A session object beside the old state.** It holds a theory, a context and a cache. The old names work on one default session.
- *Done when* nothing changes for existing code, and a test opens two theories next to each other. *Depends on* C1.

**C3. Move the packages, one pull request each.** From the bottom up: loading, parser and printer, logic, data and macros, server, pyproof.
- *Done when* no code in holpy reads the shared state, except through the old names, and a test refuses new uses. *Depends on* C2 and E5.
- *Watch:* pyproof has nearly half of the files that use the current theory. Also watch speed. Measure loading and checking before and after each step.

**C4. Say goodbye to the old names.** They give a warning that names the replacement, for at least one release.
- *Done when* two sessions can be used in turn, in any order, with the same results as alone, and 1.0 states whether two threads may each use one. *Depends on* C3.

**C5. Two sessions that disagree.**
- *Done when* tests show that two sessions can define the same name differently and each checks its own proofs; that a theorem or proof of one is refused in the
  other if the definitions differ, with a clear message; that both can use the same base library; and that an export from each is right. *Depends on* C3.

### D. A stable interface

**D1. Design and build the public interface.** A few names to open a session, load a theory, find a theorem, check it, see what it rests on and export it, with types
and a small set of errors that a program can tell apart. It continues from the example code of C1.
- *Done when* the maintainer has approved the design, every task in that example code runs as written, and a test fails when a public name or its arguments
  change. *Depends on* C2 for the design and C3 for the code.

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

**E2. Make a single evaluation cheaper.** Whole numbers over a common denominator, and shared parts evaluated once. With E1 alone, 10,000 connections would take
about an hour. That is an estimate in a straight line from 40 connections, not a measurement.
- *Done when* 1,000 connections take a few minutes, and measurements against size are published: time to find the certificate, to make the proof and to check it in holpy
  and with the separate checker, the size of the package, and memory. *Depends on* E1.

**E3. Tie the statement to the input.** The separate checker shows that the printed theorem is proved, not that it is about the network that somebody
has in mind. That rests on the script that writes the statement. And `export` puts a copy of the checker in the folder. That is convenient for an archive of your own, but
whoever sends a package could also have changed the checker in it.
- *The receiver chooses what to trust.* The package is only data. The checker and the reader of the input come from a named release of holpy, not from the package. The
  receiver gives their own input and says which axioms and imports they accept. The reader writes the statement again from that input, and the checker compares, including the definitions
  that hold the numbers. The same printed conclusion is not enough: see the test in E5.
- *Done when* the answer shows the exact statement and what it assumes, and tests show that two valid proofs do not count as a check of the intended result: one for a
  different network, and one that uses an import that the receiver does not accept.
- *What is still trusted after that:* that checker, that reader and Python; the axioms and imports that the receiver accepted; that the definitions mean what their names
  suggest; and that the mathematical problem and the input describe the real one. The guide for receivers says so, as [replay.md](replay.md) does now.

**E4. One command from an instance to a package.** `holpy.replay export` works on stored theorems, and the example of #295 does not store its proof.
- *Done when* one command makes the package from an instance and its certificate, and a receiver checks it as in E3 on a machine without holpy.
- *Depends on* D1 and E3. The command becomes part of `holpy` (D2). E5 comes first, with a provisional command.

**E5. Try the whole route once, before the migration to sessions.** The train network of #295, with its speed as it is and a command that may still change: from the
network to a package, and to a newcomer who checks it with tools that they obtained separately. What goes wrong there should shape the design, not wait for it.
- *A first test.* Two networks with one event and two loops, one train on each, and times 3 and 1, or 3 and 2. The example of #295 accepts both, and prints
  exactly the same for both: the numbers are in the definition of `this_time`, not in the conclusion. A receiver who gives the first network must see its proof accepted and
  the other one refused. For this test the rows are compared in their order, as exact fractions.
- *The tools for the receiver* are one file set of a named release: the checker and the reader of a timetable. Now only the source archive has the reader. The trial uses
  exactly those files, with nothing but Python.
- *Done when* the newcomer has checked the result for the intended network, a wrong package was refused, and what we learned is in the design of C1 and D1.
- *Depends on* #295 and E3, of which #327 has a first version. C3 waits for this.

### F. The front door

**F1. A new README.** What it is, why use it, how to try it, for the first group, with one link each to the routes for the second and the third. It says clearly
that holpy is not a complete library of mathematics. The trust notice stays, short and visible.
- *Who:* the maintainer writes it, or at least part of it. Others only prepare: checked examples, current numbers and links.
- *Done when* the first example is a checked answer. *Depends on* D1.

**F2. A documentation site.** Three routes, *verify an answer*, *prove your own theorem* and *check a proof of somebody else*, with getting started, a pyproof tutorial, trust and replay, what the imports say and where they come from, and a reference made from the code.
- *Early:* the pages on what is trusted and on how to check a package. They do not depend on the interface.
- *Preview:* CI makes the pages for each pull request and keeps them as a file to download and open. That needs no domain and no organization, and nothing
  else waits for it.
- *Done when* all three routes can be followed from start to end with only the site. The rest *depends on* D1.

**F3. Five examples that CI runs.** The first is the train network.
- *Done when* each starts from a question that a reader understands, and shows a right and a wrong answer. At least two check answers of a different kind, for example
  a network and a linear optimization, with the same command (E4), so that it is clear that this is not made for one example.

**F4. See where newcomers struggle.** Many people will use holpy through an AI agent. Give two fairly weak ones only the documentation: one verifies
a result, the other proves a small theorem.
- *Done when* both succeed without help, and what they stumbled over is repaired. The tasks, the help that is allowed and what counts as success are
  written down before a round. The agents, their versions and the results are kept. A round after a repair uses new agents and new tasks. *Depends on* E4 and F2.

**F5. A person checks a package.** Checking without holpy is a promise to people, so a person tries it, not only an agent. The first time is E5, and it is repeated
with the package of E4 as soon as that is done.
- *Done when* somebody outside the project has checked a package with only the guide for receivers and the tools of a named release, can say what the answer shows and what
  is still trusted, and what was unclear is repaired.

**F6. A small browser for the library.** Static pages, made from the stored theories, that link theorems and definitions in both directions as Obsidian links notes, and have the
plain layout and the search of the SciPy documentation.
- *Done when* each theorem has a page with its statement in mathematics and as stored, the definitions it uses, what it rests on, what uses it, and the command that exports its
  proof. CI makes the pages, so they cannot fall behind. *Depends on* #322 for the mathematics; `holpy.trust` has the rest of the facts. Nothing in it needs the new interface.

### G. An identity of its own

**G1. A home that does not depend on one account.** An organization on GitHub first; a logo and a domain once there is a site to put them on.
- *Done when* the repository has moved, the right to publish on PyPI and the links follow it, and `pip install holpy` works as before. A transfer keeps issues and pull requests; leaving the fork network would lose them.
- *Depends on* the agreement of the author of the original HolPy. No release waits for this, also not 1.0.

## Not planned for 1.0

What we want later has an issue with the label [later](https://github.com/AlexdeRuijter/holpy/issues?q=is%3Aissue%20label%3Alater).

- **Construct the real numbers.** `real` is a declared type, and its laws are imports. If the reals were built from the rationals and
  their laws proved, we expect that about 3,400 of the 4,866 theorems (70%) would rest on definitions and axioms alone, against 1,150 (24%) now.
  This counts the theorems whose only imports are laws of the reals now; it assumes that all of those laws can be proved.
  The other 1,465 also use imported facts of analysis, mostly about integrals and derivatives.
  Decided for after 1.0. Fewer imports in the library is the longer goal; until then other provers have checked them.
- **A machine-checked proof that the separate checker is right.** Its rules of logic are about 140 lines, so this is possible, but
  it is a research project of its own. [Candle](https://cakeml.org/itp22-candle.pdf) has such a proof for a prover like HOL Light.
- **A general trial by people outside the project**, who verify a result, prove a theorem or write an extension. It waits until the design has settled, or
  comes earlier when somebody offers. Only the check of a package by a person (F5) is part of 1.0.
- **The same theorems in another prover**, to compare length and effort.
- Editor support, commands such as `init` and `doctor`, a longer charter for governance, enhancement proposals, more repositories, a file
  with settings per project, a fixed schedule for releases, and rules on docstrings and types for all existing code. These wait until more people
  work on holpy.
