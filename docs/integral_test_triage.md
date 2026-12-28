# Tests of `holpy.integral` marked as expected failures

A test keeps `@unittest.expectedFailure` only where the feature it tests is missing. The reason
after the mark names that feature. A test that fails for another reason is repaired, or the code is.

## Marked tests

| Test | Missing feature |
|---|---|
| `slagle_test.testDividePolynomial` | `rules.PolynomialDivision`: divide a polynomial by a polynomial. The search in `slagle.py` calls it for every quotient, so the search stops with an `AttributeError` there. |
| `slagle_test.testElimAbs` | `rules.ElimAbs`: find where the argument of `abs` changes sign and split the integral there. `rules.SplitRegion` does the split at a point given by the user (`testElimAbsSplit`). |
| `expr_test.testReplace1` | `Expr.replace` does not see `x ^ 4` as a power of `x ^ 2`. `rules.Substitution` handles such cases by solving for x. |

## How the others were repaired

There were 59 marks (58 in `holpy/integral/tests`, one in `holpy/util/tests/poly_test.py`).

- **Outdated calls.** `Expr.normalize`, `normalize_constant`, `expand` and `TrigSimplify` are now
  `rules.FullSimplify`, `rules.ExpandPolynomial` and `rules.deriv`, with a `Context`. The table of
  integrals is applied by `DefiniteIntegralIdentity`, not by `CommonIntegral`.
- **Outdated printed form.** Results print as `x / y` and `sqrt(2) / 2`, no longer as `x * y ^ (-1)`
  and `1/2 * sqrt(2)`. An expected string was changed only after the new result had the same
  numerical value as the input. `holpy/integral/tests/numeric.py` computes that value without the
  rules under test, and the repaired tests keep the comparison.
- **Missing conditions.** `u / u = 1` needs `u != 0`. These tests now state the condition.
- **Expected results that were wrong.** `testNormalizeExp` expected 1. `testHeuristicSubstitution`
  integrated `tan(x) ^ 4` over the pole at `pi / 2`, and `testCommonIntegral` integrated
  `csc(x) ^ 2` from 0; both integrals diverge.
- **Wrong code.** Listed in `CHANGELOG.md`, with tests in `soundness_test.py`.

## Rules that refuse

These rules once gave a false value. They now leave the expression as it is, or raise an
`AssertionError`, unless their conditions follow from those of the goal
(`holpy/integral/tests/soundness_test.py`):

- `DefiniteIntegralIdentity`: the antiderivative must have a value everywhere between the bounds.
  For `INT x:[a,b]. 1 / x` give the conditions `a > 0` and `b > 0`.
- `LHopital`: the limit must have the form 0 / 0, or its denominator must go to infinity.
- `SeriesExpansionIdentity`: the argument must lie where the series converges.
- `ApplyIdentity`, `ApplyEquation`, `SeriesEvaluationIdentity`: the conditions of the identity or
  lemma must hold. `ApplyIdentity` also needs the new expression to have a value wherever the old
  one has.
- A goal proved by rewriting an earlier equation must imply the conditions of that equation.
- A finite limit is replaced by the value at the point only if the expression has a value there.
- `solve_equation`: `a / x = b` gives `x = a / b` only if `a != 0` or `b != 0`.

## Results that hold only as principal values

At a singularity, `SplitRegion` cuts out an interval that is symmetric around the point and lets it
shrink. That gives the Cauchy principal value. If the integral converges, this is its value. These
four calculations have an integral that does not converge, so their results are principal values, as
in the book they follow:

| Test | Goal |
|---|---|
| `testChapter1Practice0101` | `(INT x:[0,8]. 1/(x-2)) = log(3)` |
| `testChapter3Practice02` | `(INT x:[-oo, oo]. cos(a * x) / (b ^ 2 - x ^ 2)) = pi * (sin(a * b) / b)` |
| `testChapter3Practice03` | `(INT x:[-oo, oo]. cos(a * x) / (b ^ 4 - x ^ 4)) = pi * (exp(-a * b) + sin(a * b)) / (2 * b ^ 3)` |
| `testChapter3Practice04` | `(INT x:[0, oo]. x * sin(a * x) / (x ^ 2 - b ^ 2)) = pi / 2 * cos(a * b)` |

## What is still not checked

- `SplitRegion` does not say when its result is only a principal value (see above).
- Exchanging an integral with a limit, a derivative or a sum is always accepted.
- A function given by a definition is taken to be continuous when a limit is simplified, and
  `ExpandDefinition` does not check the conditions of the definition.
- `LHopital` assumes that the limit of the quotient of the derivatives exists.
- `check_wellformed` does not look at the body of a limit.
- Variables have no type. `n` in `(-1) ^ n` is taken to be an integer, and a proof by induction is
  accepted without the condition that the variable is one. The condition `isInt(n)` can be stated.
