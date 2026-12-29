# Measurements

How checking grows with the library, what a changed definition costs, and which wrong statements are noticed.
Measured on 2026-12-29 on a machine with four cores, Python 3.13, on the library after 0.5.0.

## Checking time

The [separate checker](replay.md) reads every proof as primitive steps, so its times do not depend on
macros or on how holpy finds a theorem.

| | |
|---|---|
| Proved theorems | 4,720 |
| Primitive steps | 1.29 million |
| Time, all theories in one process | 13 to 15 seconds |
| Steps in a proof: median, 90%, 99%, most | 110, 729, 2,268, 16,312 |
| Longest chain of citations below a theorem: median, 90%, 99%, most | 10, 29, 43, 49 |

- **Time follows the number of steps**, with a correlation of 0.92 over the theories. Most theories take 7 to 20
  microseconds per step. `vectors` takes 52, and we have not looked into why.
- **Dependency depth costs nothing by itself.** A theorem is checked once and then cited.
- **No few proofs dominate.** The longest 1% have 13% of the steps.
- **Expanding macros is the expensive part.** Writing the steps takes holpy about 14 minutes of CPU time. Checking them
  afterwards takes 13 seconds.

`python -m holpy.replay library --keep DIR` makes the files that these numbers come from.

## Changing a definition

```bash
python -m holpy.trust --change nat.nat_less_eq_def_1 --save facts.json
```

says what a change of one definition touches, here `≤` on the natural numbers. It gives three lists:

1. **Proofs to check again** (38). These cite a rule of the definition. No other proof can break, because the
   kernel lets a proof use a definition only through its rules.
2. **Theorems that are still proved but mean something else** (210). Their statements speak of `≤`, directly or through other
   definitions, and their proofs rest on nothing that changed. No check reports these, so they have to be read.
3. **Imports and axioms that mean something else** (39). Whatever justified them was about the old definition.

With `--save` the first run takes about 4 minutes and later ones 2 seconds, until a theory or holpy changes. Over the 313
definitions of constants and types in the library:

| For one definition | Median | 90% | Most |
|---|---|---|---|
| Proofs to check again | 4 | 29 | 1,435 (`1` on the reals) |
| Theorems that rest on it | 35 | 1,160 | 3,326 |
| Statements that speak of it | 33 | 1,046 | 4,348 |
| Still proved, with another meaning | 1 | 114 | 694 |

So a mistake in a typical definition means a handful of proofs to repair, and one in a basic definition means a
large part of the library. This counts proofs, not the work of repairing one. The lists can have a few entries too many: a
theorem that only has a name like that of a definition is followed too.

## Changed statements

`scripts/mutate_statements.py` changes one thing in the statement of a theorem, keeps its proof, and records what
notices. For 78 random theorems from ten theories:

| Change | Refused | Proved |
|---|---|---|
| `<` for `≤` or the other way round | 39 | 11 |
| A constant 1 more | 33 | 10 |
| `+` for `-`, `*` for `/` and similar | 35 | 3 |
| Two sides of an inequality swapped | 48 | 2 |
| `=` for `≠` or the other way round | 41 | 0 |
| `∀` for `∃` or the other way round | 29 | 0 |
| The converse of an implication | 17 | 0 |
| Premises left out | 61 | 0 |
| **All 329** | **303** | **26** |

We read the 26 that were proved, and all are true. Most have a stronger premise (`0 < y` for `0 ≤ y`) or a weaker conclusion
(`0 ≤ n!` for `0 < n!`). An earlier random sample of 97 theorems gave the same picture: 287 changes, 9 proved, all true.

Of the 303 refusals, 261 are a step that fails, 26 a premise that the proof names and that is gone, and 16 a proof whose
steps are all right but do not show the new statement.

What this does and does not show:

- A false statement was not proved. The kernel checks every proof, so this is what it should give.
- A refusal is not a verdict that the statement is false, only that this proof does not prove it.
- A definition or statement that is wrong *and* proved is not found this way. `atn x ≤ π / 4` for `x < 1` is
  proved as readily as the sharp `atn x < π / 4`. Only a reader can say which was meant.

## Not measured

- The same theorems in upstream HolPy, Lean, Isabelle or HOL Light, with proof length and time to write them.
- How people who did not write holpy get on with it.
