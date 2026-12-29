# What comes from upstream and what this fork adds

holpy is Bohua Zhan's HolPy, continued. This page separates the two for anyone who cites or judges either one.
[`AUTHORS.md`](../AUTHORS.md) has the people.

*Upstream* is the last commit of the original project in this repository's history, `f36c1f05` of
2023-02-25. *Now* is the main branch on 2026-12-29, release 0.5.0.

## In one paragraph

The logic, the kernel with its proof rules and macros, the format of theories and proofs, the parser and printer, the
proof state, the provers and the applications (integration, geometry, program verification) are upstream's, and so are
most statements about sets, numbers and real analysis in the library. This fork adds pyproof, a language for writing proofs as
Python functions; proofs for upstream statements that had none; new theories, mainly measure and probability; the arithmetic macros that
pyproof uses; certificates for statements taken from other provers; and the packaging.

## Code

Lines of Python that `git blame` traces to upstream (ignoring white space, and following lines that moved to
another file), tests not counted:

| Part | Lines now | From upstream | What it is |
|---|---:|---:|---|
| `kernel` | 4,850 | 67% | terms, types, the proof rules, theories |
| `logic` | 3,097 | 82% | matching, conversions, basic tactics |
| `syntax` | 2,311 | 80% | parser, type inference, printer |
| `server` | 2,774 | 78% | theory items, proof state, methods |
| `data` | 4,039 | 94% | tactics for the data types |
| `prover` | 7,520 | 96% | SAT, SMT and simplex provers, Z3 |
| `integral` | 13,341 | 93% | checking of calculations with integrals |
| `geometry`, `imperative`, `paraverifier` | 3,216 | 90% | applications |
| `pyproof` | 15,845 | 0% | proofs as Python functions |
| `macros` | 7,492 | 0% | linear and polynomial arithmetic, evaluation, congruence |
| `certificates` | 1,715 | 0% | links to proofs in HOL Light and Lean |
| `proofs` | 850 | 1% | storing, expanding and condensing proofs |

The library proofs written in pyproof (`scripts/library_pyproofs`) are another 70,578 lines, all of this fork. Upstream's web
application is no longer part of the distribution; it is in the git history.

## Library

| | Upstream | Now |
|---|---:|---:|
| Theorems | 3,763 | 4,871 |
| with a stored proof | 2,176 | 4,720 |
| of these, with an open step (`sorry`) | 83 | 0 |
| Axioms | 22 | 21 |
| Constants declared without a definition | 54 | 30 |
| Types declared without a definition | 6 | 2 |

By name, 3,477 of the theorems now in the library are upstream's and 1,394 are new.

- **Statements.** 3,413 of the 3,477 are written exactly as upstream has them. The other 64 were changed; most were false or
  lacked a premise, such as `¬(n = 0)` or the continuity of a function.
- **Proofs.** 1,394 of the 3,477 had no complete stored proof upstream, and 1,322 of those have one now. 448 proofs are unchanged. Most
  others were stored again, shorter or without Z3.
- **Statements without a proof.** Upstream stored them openly without one. Now 151 are left, each with a certified proof in HOL Light or Lean.
- **Left out.** 286 upstream theorems are gone: 280 with the theories `verit` and `integral`, and 6 others.
- **New.** The new theorems are mostly in `measures` (199), `probability` (180), `ergodic` (172), `vectors` (151),
  `product_probability` (88), `transcendentals` (84), `realintegral` (80) and `metric` (72).

Many upstream statements, and many of the new ones in real analysis, follow HOL Light's library.

## Use of an AI assistant

This fork was developed with Claude (Anthropic), an AI assistant, which wrote much of the code, proofs and
documentation under the author's direction. Stored proofs are checked by HolPy's kernel. The kernel doesn't check
whether definitions and statements express what is intended. The author read most of them before merging, but not
all. The author takes full responsibility for the content.

*The author* here is the maintainer of this fork, Alex de Ruijter. Upstream's work is not meant.
[`trust.md`](trust.md) says exactly what has to be trusted for a theorem.

## How to repeat this

```bash
git blame -w -M -C -C origin/main -- FILE        # a line is upstream's if `git merge-base --is-ancestor COMMIT f36c1f05`
git show f36c1f05:library/real.json              # a theory as upstream has it
```

Counting lines says where text comes from, not how much an idea is worth. The design that everything here builds on
is upstream's.
