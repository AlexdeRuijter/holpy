# Tests of `holpy.integral` marked as expected failures

A test keeps `@unittest.expectedFailure` only where the feature it tests is missing. The reason
after the mark names that feature. A test that fails for another reason is repaired, or the code is.

No test is marked at the moment. The last three marks were for polynomial division
(`rules.PolynomialDivision`), for splitting an integral where the argument of `abs` changes sign
(`rules.ElimAbs`), and for `Expr.replace`, which now sees `x ^ 4` as a power of `x ^ 2`.

## How the tests were repaired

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
- `DerivIntExchange`, `IntSumExchange`, `FullSimplify`: an integral changes places with a derivative,
  a sum or a limit only if a sufficient condition is found (next section).
- `SplitRegion`: at a point where its body has no finite limit, an integral is split only if it converges
  there. The principal value has a notation of its own (below).
- `ElimAbs`: all sign changes between the bounds must be known.
- A condition on a free variable is not used for an integration variable with the same name. The
  integration variable lies between the bounds only if it is known which bound is the smaller one.
- `c ^ n` for `n -> oo` goes to `oo` only if `c > 1`, and to 0 if `0 < c < 1`.
- `solve_equation`: `a / x = b` gives `x = a / b` only if `a != 0` or `b != 0`.

## Exchanging an integral with a limit, a derivative or a sum

`holpy/integral/convergence.py` looks for a reason, from bounds on how fast the body grows or decays
near the bounds of the integral:

- **Derivative:** the integral of the derivative converges uniformly in the parameter (a bound that
  does not depend on it, or Dirichlet's test for an oscillating body).
- **Limit:** the same for the body, or a bound for all large values of the parameter.
- **Sum:** finite; or terms of one sign; or an alternating or exponential series with a bound for its
  partial sums.

The conditions are sufficient, not necessary. A refusal says that no reason was found, not that the
exchange is wrong. The usual remedy is a condition on the parameter, such as `a > 0`.

These checks found two statements among the worked examples that needed a stronger condition: the
Bernoulli series identity is false for `a = 0` (now `a > 0`), and the derivative in the Frullani
integral needs `b > 0`.

## Principal values

`PV INT x:[a,b]. f` is the Cauchy principal value: an interval symmetric around each singularity is
cut out and shrinks. `INT` stands for a convergent integral. `SplitRegion` on a `PV INT` gives the
limit over the symmetric cut. A `PV INT` whose body has a value everywhere between the bounds
becomes an ordinary `INT`. Only linear substitutions are allowed in it, because others make the cut asymmetric.

Four worked examples do not converge and are stated with `PV INT`:

| Test | Goal |
|---|---|
| `testChapter1Practice0101` | `(PV INT x:[0,8]. 1/(x-2)) = log(3)` |
| `testChapter3Practice02` | `(PV INT x:[-oo, oo]. cos(a * x) / (b ^ 2 - x ^ 2)) = pi * (sin(a * b) / b)` |
| `testChapter3Practice03` | `(PV INT x:[-oo, oo]. cos(a * x) / (b ^ 4 - x ^ 4)) = pi * (exp(-a * b) + sin(a * b)) / (2 * b ^ 3)` |
| `testChapter3Practice04` | `(PV INT x:[0, oo]. x * sin(a * x) / (x ^ 2 - b ^ 2)) = pi / 2 * cos(a * b)` |

## What is still not checked

- A goal about an `INT` that does not converge is not refused as such. Only the rules above notice it.
- An integral or a sum of `f + g` is split into two parts without a check that each part converges.
- A function given by a definition is taken to be continuous when a limit is simplified, and
  `ExpandDefinition` does not check the conditions of the definition.
- `LHopital` assumes that the limit of the quotient of the derivatives exists.
- `check_wellformed` does not look at the body of a limit.
- Variables have no type. `n` in `(-1) ^ n` is taken to be an integer, and a proof by induction is
  accepted without the condition that the variable is one. The condition `isInt(n)` can be stated.
