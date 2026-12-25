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

## Rules that can still give a wrong answer

Found while repairing the tests, and not corrected yet:

- `DefiniteIntegralIdentity` takes the antiderivative at the bounds without checking for a
  singularity in between: it gives -2 for `INT x:[-1,1]. 1 / x ^ 2`, which diverges.
- `LHopital` does not check that the limit has an indeterminate form: it gives 1 for
  `LIM {x -> 0}. (x + 1) / (x + 2)`, which is 1/2.
- `SeriesExpansionIdentity` does not check the radius of convergence: it expands `atan(3)`.
- `ApplyIdentity`, `ApplyEquation` and `SeriesEvaluationIdentity` do not check the conditions of the
  identity or lemma.
- `check_wellformed` does not report problems inside arguments of functions, and does not check powers.
- `solve_equation` turns `a / x = b` into `x = a / b` without checking that `b` is not 0.
