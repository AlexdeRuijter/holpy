# Sessions: design

Status: approved on 2026-12-30, no code yet. This is item C1 of the [roadmap](roadmap.md) (#342). It settles how holpy stops keeping the loaded theory in one place for the whole
Python process.

## What a user should be able to write

The names are provisional; the public interface (D1) settles them. What each line does is the design.

```python
import holpy

s = holpy.open("real")                       # a session with the theory `real` and all it imports
s.find("?a + ?b = ?b + ?a")                  # theorems of this session, by pattern or by name
th = s["real_add_comm"]                      # one theorem: its name, its statement and its session

s.define("double x = 2 * x", type="real => real")
new = s.add("double_zero", "double 0 = 0", proof=my_proof)   # checked before it is added
new.rests_on()                               # definitions, axioms and imports below it
new.export("double_zero.jsonl")              # for the separate checker

other = holpy.open("real")                   # shares the loaded library, nothing else
other.define("double x = x + x + 0", type="real => real")    # allowed: another session
other.add("double_zero", "double 0 = 0", proof=my_proof)     # checked again, with the definition of `other`
other.check(new)                             # an error: `double_zero` is a theorem of `s`
```

There is no call that loads a theory "for everybody", and the order in which `s` and `other` are used does not matter.

## What a session holds

| In the session | Shared by all sessions |
|---|---|
| The theory: types, constants, theorems | The files of the library, once read, per search path. They are only read, never changed |
| The variables and definitions in scope when text is parsed | The macros and tactics that holpy itself brings: they are code |
| Macros, methods and pyproof tables of the extensions it was opened with | The table of operators |
| Every cache that depends on the theory | Caches that do not depend on a theory |

**The common base.** Sessions share the parsed items of the library, not a theory object. The first load of `real` takes 0.65 s, a second one 2 ms, so this
costs nothing new. Each session builds its own table of names from these items and is the only one that adds to it.

**Who owns a name.** Types, constants and definitions belong to the session. A term or a type stays a plain value without an owner: `double` in a
term means the `double` of the session that reads it. Each session checks that the names in a term exist there with a fitting type.

## Where crossing from one session to another is checked

`Thm` stays as it is: a statement with hypotheses, which does not know its theory. What a user holds is a small read-only object around it, outside the kernel:
name, statement and session. There are three rules.

1. **A theorem enters a session only with a proof, or as a stated assumption.** The public interface has `add`, which checks the proof, and `assume`, which shows up in
   `rests_on`. It takes no bare `Thm`.
2. **A theorem of one session is refused in another**, with a message that names both. The exception is a theorem that both read from the same library file, when every theory below that file is the same in both as well. The file alone is not enough: a theory that imports `vectors` and proves `is_nspace real_line` from `is_nspace_real_line` can be the same file over holpy 0.5.1 and over a later version, while `is_norm` below it means something else. Then the theorem is refused, and checking its proof again in the other session is allowed. C5 tests this case.
3. **A proof may be tried anywhere, because it is checked again there.** The checker looks up each cited theorem by name and compares its statement. So a proof carries
   over exactly when all that it cites also holds there.

Rule 3 has one hole: a macro without a proof (an *oracle*, such as `nat_eval`) is believed, and assumes the library's meaning of the names. In a trial, a
theory with only the bare names of the numerals and `+` accepted `1 + 1 = 2`. The library uses no oracle. So `add` refuses them, unless the caller names
the ones to believe; `rests_on` then shows them.

`Theory.add_theorem` and `unchecked_extend` in the kernel still take a bare `Thm`: loading needs that. They are not part of the public interface, and a test
lists which files may call them.

## How a function finds its session

The public functions are methods of a session. Inside holpy there is a *current* session, which each of these methods sets while it runs and puts back when it ends.

The alternative is a session parameter on every function. It is more explicit, but `rewr_conv` and `apply_theorem` alone are used on about 1,100 lines.
Passing the wrong session would also become a new mistake to make. The current session is kept in a `ContextVar`, so
each thread has its own. Reading it takes 15 ns instead of 10.

One session is never used by two threads at once. Whether two threads may each use their own is stated in 1.0 after C5 has tested it.

## Changes to the kernel

All are in `holpy/kernel/theory.py`. The rules, `Thm`, terms, types, the form of proofs and the stored library do not change.

| | Change | Why | Step |
|---|---|---|---|
| K1 | The global `thy` becomes a `ContextVar`, with `current()` to read it and `using(theory)` to set it for a block. `theory.thy` can still be read and assigned | One current theory for each thread, and always put back | C2 |
| K2 | `Theory.check_proof` makes its own theory the current one while it runs | Now it uses the global one for macros. In a trial, a loaded theory could not check its own proof while another was current: "proof method not found" | C2 |
| K3 | A theory can have macros of its own, looked up beside the shared ones. A name that exists already is refused | Two extensions may use the same name in two sessions | C3, data and macros |

`proofterm.py` keeps its calls to `get_theorem` and `get_macro`. If a step needs another change to the kernel, it stops and asks first.

## What uses the shared state now

Counted without the tests: lines that use the current theory, and lines that use the context.

| Package | Theory | Context | | Package | Theory | Context |
|---|---:|---:|---|---|---:|---:|
| pyproof | 111 | 12 | | syntax | 8 | 15 |
| server | 40 | 35 | | certificates | 8 | 0 |
| logic | 18 | 0 | | data | 4 | 1 |
| replay | 16 | 1 | | prover | 4 | 0 |
| proofs | 15 | 2 | | paraverifier | 4 | 2 |
| macros | 14 | 0 | | imperative, integral | 2 | 1 |

About 25 places outside the tests assign `theory.thy` and put it back by hand. `using` replaces them.

| Other state | Where | Goes to |
|---|---|---|
| Loaded files: `theory_cache`, `item_index`, the search path | `logic/basic.py`, `_paths.py` | a library object for each search path, shared |
| Context and settings for printing | `logic/context.py`, `syntax/settings.py` | the session |
| Macros, methods, automatic steps | `kernel/theory.py`, `server/method.py`, `logic/auto.py` | holpy's own are shared, those of an extension go to the session |
| pyproof's running module and its tables of domains, units, solvers and so on (12) | `pyproof/session.py`, `registries.py`, `discharge.py` | the session |
| Caches that depend on the theory: evaluation, `mp_arith` table, numerals, pinned theorems, printed terms, `auto` | `macros`, `pyproof/rewriting.py`, `pyproof/basis.py`, `syntax/pprint.py`, `logic/auto.py` | the session, and they go when it goes |
| Working tables of one proof search | `prover/proofrec.py`, `pyproof/work.py` | an object for that search |
| Results that depend only on files or classes: certificates, imports, sorts, solution sets | `pyproof/trust.py`, `imports.py`, `classes.py`, `structures.py`, `prover/sympywrapper.py` | stay shared |

Some caches are already wrong with more than one theory. The tables of numerals and of pinned theorems and that of `mp_arith` recognise a theory by its address in memory, which
Python uses again. In a trial with 50 theories, one after the other, 40 got the numerals of an earlier one. The kernel checks every proof, so this
cannot make a false theorem, but a correct proof can fail for no visible reason.

## Order of the work

After each step the library replays, all tests pass, old code works, and loading and checking are timed. More than 5% slower stops the step.

1. **C2.** K1, K2 and the session object. The old names work on a default session. A test opens two theories next to each other.
2. **C3,** one pull request each:
   1. loading, with the library object;
   2. parser and printer: context, settings, printed terms;
   3. logic;
   4. data, macros and provers, with K3;
   5. server, proofs, replay, trust report and the smaller packages; `rests_on` and `export` then also work for a theorem that is not in a file;
   6. pyproof: first the caches, then the tables, then its own session, which becomes a layer on this one.
3. **C4.** The old names warn, for at least one release. A test refuses new uses inside holpy.
4. **C5.** Two sessions that disagree: the example above, the three rules, oracles, both orders, two threads, and an export from each.

## What was decided

1. Inside holpy there is a current session, not a parameter on every function.
2. The kernel's `Thm` does not change; the session is recorded in an object around it.
3. Sessions refuse oracles unless the caller names them.
4. The kernel changes K1, K2 and K3, and no others.
