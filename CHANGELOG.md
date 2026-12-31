# Changelog

All notable changes to holpy are documented in this file. The format is based
on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project
uses [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Changed

- **`is_norm` and `is_nspace` now mean a norm and a normed space** (library, `vectors`). Until now
  they described a seminorm: the value could be 0 on a vector that is not 0. That notion is kept
  under the names `is_seminorm` and `is_semi_nspace`, and theorems named after it are renamed in
  the same way (what `is_nspace_vec_space` stated is now `is_semi_nspace_vec_space`). To update a proof,
  replace `is_norm` by `is_seminorm` and `is_nspace` by `is_semi_nspace`; `nspace_semi` turns a
  normed space into a seminormed one. The zero function shows that the notions differ
  (`zero_seminorm_not_norm`).
- In the same way `banach_spaces` has `is_banach` next to `is_semi_banach`, and `hilbert_spaces`
  has `is_ispace` and `is_hilbert` next to `is_semi_ispace` and `is_semi_hilbert`. The real line,
  `R^J` and the square summable sequences are shown to be spaces in the strict sense; L¹ and L² of
  a measure are seminormed, since a function that is 0 almost everywhere has norm 0. The open
  mapping and closed graph theorems, the extension of a bounded linear map, the Neumann series and
  the uniqueness of the derivative now ask for a normed or Banach space instead of a separate
  condition.

### Added

- **Statistical experiments** (library, new theory `experiments`, 40 theorems). Observation
  channels, total variation, tests, risk, minimax bounds and sequential experiments. Total
  variation shrinks under every channel (`tv_channel`), Le Cam's two-point bounds
  (`le_cam_test`, `le_cam_sharp`, `le_cam_minimax`), seeing only a function of the observation
  cannot lower a minimax bound (`minimax_image`), and each of n adaptively chosen rounds adds at
  most the total variation of one round (`adaptive_gap`, `adaptive_rounds`), with examples.
- Theory `martingale_limits`: Kronecker's lemma and the law of large numbers for independent
  variables with bounded variances (almost surely and in L²); convergence of reversed martingales,
  `E(Z | G n)` for decreasing `G n`, almost surely and in L¹, and in L² for a square integrable
  `Z`; Kolmogorov's zero-one law, and that a tail variable is almost surely constant.
- The theory `martingale_l1`: the conditional expectations of an integrable variable are
  uniformly integrable; a martingale is uniformly integrable exactly when it converges in L¹,
  and then its limit closes it; uniformly integrable submartingales converge almost surely and
  in L¹; Lévy's theorem and zero-one law; and a martingale on [0, 1] with mean 1 that tends to 0
  everywhere.
- `probability`: `submartingale_convergence`, until now the one statement imported from Lean, has a
  proof. With it come the maximal inequality over the event (`kolmogorov_doob`), upcrossings
  (`upcross_held`, `upcrossings`) and the bound on their expected number (`upcross_expect`,
  `upcross_total`), the limit as an integrable random variable (`submartingale_limit`), and
  convergence of martingales and of supermartingales bounded below.
- The theory `stopping_times`: stopping times in discrete time and the events up to a stopping
  time, the first hitting time, the martingale transform, stopped martingales and submartingales,
  Doob's optional sampling theorem (for a closed martingale at any finite stopping time, and at
  bounded stopping times), its converse, and the gambler's ruin probability.
- Theory `cond_expectation`: conditional expectation for a probability. It has taking out what is known, the
  conditional convergence theorems, Jensen, Hölder, Minkowski, orthogonality and the conditional variance,
  and the formula for a countable partition.
- Theory `martingale_l2`: the basic properties of martingales, orthogonality of the increments,
  convergence of martingales bounded in L², the maximal inequalities for p = 2 and every p > 1, the
  relations between convergence in L², L¹, in probability and almost surely for a probability, the
  second Borel-Cantelli lemma, and examples of martingales.
- **Complete and Polish spaces** (library, `polish_spaces`, 123 theorems). Subspaces, products and
  countable products of metric spaces; completeness, with Banach's fixed point theorem
  (`contraction_fixpoint`) and Baire's theorem (`baire_category`); compact, sequentially compact and
  totally bounded complete sets agree, with Lebesgue's number lemma and uniform continuity on compact
  spaces; a metric space is separable exactly when it is second countable; closed and open subsets,
  products, countable products and homeomorphic images of Polish spaces are Polish.
- **Convergence in measure and in L¹** (library, `convergence_modes`): the implications between
  the modes of convergence with examples that the others fail, Egorov's theorem, Riesz's
  subsequence theorem, uniqueness of limits, sums and multiples, completeness of L¹, Cauchy in
  measure implies convergence in measure, uniform integrability with its criteria on a
  probability space, Vitali's convergence theorem, Scheffé's lemma and density of simple
  functions in L¹.
- **Square integrable functions as a Hilbert space** (library, `l2_spaces`, 35 theorems). For every
  measure the square integrable functions with the integral of the product are a Hilbert space
  (`is_semi_hilbert_l2_space`). A Cauchy sequence has a square integrable limit and a subsequence
  converges to it almost everywhere (`l2_cauchy_limit`). The functions measurable for a smaller
  sigma algebra are a complete set, the projection onto them is orthogonal (`l2_projection`), and on a
  probability it is the conditional expectation (`l2_cond_expect`). Square summable sequences are
  the case of the counting measure (`is_semi_hilbert_l2_sequences`, `l2_sequences_mem`).
- **Basic facts of topological spaces** (library, `spaces`, 113 theorems). Subspaces, closure and
  interior, continuity (composition, products, pasting, real-valued functions), Hausdorff spaces,
  compactness (images, products, the finite intersection property, attained bounds, Heine-Borel),
  second countable and separable spaces, and some facts on local compactness. `spaces` now imports
  `realanalysis`.
- **Definitions of spaces and for measure theory** (library, nine new theories). `spaces`:
  closure, continuity, Hausdorff, compact, separable, products. `polish_spaces`: complete and
  totally bounded metric spaces, Polish spaces. `banach_spaces`, `hilbert_spaces`: complete normed
  spaces and inner products, each in two forms: with a norm that is 0 only on the zero vector
  (`is_banach`, `is_hilbert`), and with a seminorm (`is_semi_banach`, `is_semi_hilbert`), so that
  L¹ and L² are covered without classes of functions. `convergence_theorems`, `convergence_modes`: almost everywhere, images and
  completions of measures, convergence in measure and in L¹, uniform integrability.
  `measure_extension`: outer measures, the extension of a premeasure, Lebesgue-Stieltjes measures.
  `product_measures`: the product as a measure on pairs. `l2_spaces`: square integrable functions.
- **Hilbert spaces** (library, `hilbert_spaces`): the Cauchy-Schwarz inequality, the projection
  onto complete convex sets and closed subspaces, the Riesz representation theorem, weak limits
  with Mazur's theorem and the compactness of bounded sequences, finite-dimensional Euclidean space
  and complete subspaces as examples, and Bessel's inequality and Parseval's identity for
  orthonormal sequences.
- **Banach spaces** (library, `banach_spaces`). Limits and Cauchy sequences in a normed space, the
  series test for completeness, the reals, R^J, closed subspaces and bounded continuous functions as
  Banach spaces, the operator norm and the space of bounded linear maps, continuity of linear maps,
  extension from a dense subspace, the uniform boundedness principle of Banach and Steinhaus, the
  open mapping theorem, the closed graph theorem and the Neumann series.
- **Extension of measures** (library, `measure_extension`, 112 theorems). Carathéodory's theorem,
  the Hahn-Kolmogorov extension of a premeasure on a semiring, uniqueness of the extension, and the
  Lebesgue-Stieltjes measure of an increasing right continuous function: its values on points and
  intervals, Borel sets are measurable, every measure on the line that is finite on bounded intervals
  arises this way, and for F x = x each set of the extension has that real measure.
- **Product measures, Tonelli and Fubini** (library, `product_measures`). The product of two
  measures is a measure on the pairs, with the expected value on rectangles, unique on the
  generated sigma-algebra, and the same in either order. For sigma-finite measures the integral of
  a nonnegative or of an integrable function on the product is the integral of its integrals over
  the slices (Tao, Theorems 1.7.15 and 1.7.21), in either order. Conversely, a function with
  measurable level sets whose iterated integral of the absolute value is finite is integrable on
  the product (Corollary 1.7.19).
- **Limits under the integral almost everywhere** (library, `convergence_theorems`, 72 theorems).
  Dominated convergence, Beppo Levi, Fatou and Markov's inequality with hypotheses that hold almost
  everywhere, series, Borel-Cantelli, absolute continuity of the integral, densities, change of
  variables under an image measure, the completion of a measure, and sigma finite measures.
- `examples/timetable`: a first practical example. A plain Python solver finds the smallest period
  of a train network, with a certificate, and holpy checks the certificate. `check.py --package`
  writes the proof for somebody without holpy. Their tools, one file that `make_receiver.py` makes,
  compare the definitions, the tables and the imports with their own network and their own choice, so
  a valid proof about another network does not count.

### Changed

- **No library theorem rests on an oracle** (library), also not when every macro is expanded. In
  0.5.1 it was 114. The last 29 `real_norm` steps, in 11 proofs about `sin`, `cos`, `rpow` and series,
  are kernel steps now, and no statement changed. The theory `hoare_test_output`, which had three
  proofs with Z3, was the output of a test and is no longer in the library; the test writes it to
  a temporary folder. A test refuses a stored step that is evaluated on trust.
- **`scripts/replace_z3.py --rule RULE`** replaces the steps of another oracle than `z3`, such as
  `real_norm`.
- **`holpy.imperative.parser.process_file` takes the folder to write to**.

## [0.5.1] - 2026-12-29

This release closes a hole in the kernel, so everyone who uses 0.5.0 or an older version should
upgrade: with a copied or unpickled term, the kernel could accept a proof of `false`. No theorem of
the bundled library used it. Checks of stored proofs are also stricter, and there are two new ways to
see for yourself what a proof is worth: a report of all it rests on, and a separate checker that
shares no code with holpy.

When upgrading from 0.5.0:

- **A stored proof that proves something else than its statement now fails**, also one that leaves a
  hypothesis. It passed before.
- The statements of the library are the same, and all other proofs stored with 0.5.0 still check.

### Added

- **Statements can be read in LaTeX** (`holpy.reader`). `python -m holpy.reader ergodic.birkhoff` writes a
  stored statement with its variables, assumptions and conclusion, and the definitions behind it, as
  Markdown, a LaTeX document or a web page. It writes what notation usually leaves out: types, the maps
  between kinds of numbers, subtraction that stops at 0. The web page lists the definitions from simple to
  complex, and a notation can link a notion to an encyclopedia. The tests change statements in one place and
  check that the LaTeX changes too. See `docs/reader.md`.
- **Proofs can be checked without holpy** (`holpy.replay`). `python -m holpy.replay export
  ergodic.birkhoff -o birkhoff` writes a theorem, with the proof of everything it rests on, to a folder
  that also has the checker: one Python file that imports only the standard library and shares no
  code with holpy. `python -m holpy.replay library` checks whole theories this way. All 4,720 stored
  proofs of the library are accepted, in 13 seconds once the files are written. CI repeats it. The
  checker also checks the form of every definition and makes its rules itself, so that a definition
  cannot add a contradiction, also through overloaded constants. See `docs/replay.md`.
- **`python -m holpy.trust` says what a theorem rests on**: axioms, imports from HOL Light and Lean
  with the state of their certificates, oracles, and anything without a proof. It replays the
  proofs and follows the citations, also those that a macro makes when it is expanded.
  `--forbid oracle` turns it into a check. `docs/trust.md` defines the trusted base. Of the 4,871
  library theorems 1,152 rest on definitions and axioms alone, 3,605 also on imports and 114 on
  an oracle.
- **`python -m holpy.trust --change THEORY.RULE` says what a change of a definition touches**: the proofs
  to check again, the theorems that stay proved but mean something else, and the imports and axioms
  whose meaning changes.
- **`scripts/mutate_statements.py`** changes one thing in a pyproof statement, keeps the proof, and
  records what notices. `docs/measurements.md` has the results, with how checking time grows.

### Changed

- **Real identities in library proofs are checked by the kernel** (library). 79 proofs used
  `real_norm`, which accepts an identity after computing both sides, without a proof. They use
  `real_ring` now, which expands to rewrites with library laws; among them is `sqrt_unique`, on
  which the facts about `sqrt` rest. 11 proofs with fractions still use `real_norm`.

### Fixed

- **The kernel could take a copied term for another one** (`holpy.kernel.term`). A term kept
  `id(self)` as an attribute, and terms with the same one were equal. A term made by
  `copy.deepcopy`, by `pickle` or by `Term(t)` had the attribute of its original. Once the
  original was gone, a new term could get the same id, and with a copy of `true` that was equal to
  `false` the kernel accepted a proof of `false`. Terms do not keep an id any more. The bundled
  library was not affected: the separate checker of `holpy.replay` accepts all its proofs.
- **A stored proof must prove its own statement** (`scripts/check_library.py`,
  `holpy.server.monitor`). Both replayed a proof without comparing its result with the statement
  it is stored under, so a valid proof of something else passed as `ok`. Now it is a `fail`. The
  library had one such theorem, `natseg_rrec` (`iterate`): its proof was of the form with `n + 1`
  for `n`. The statement is true and has a proof of its own now. pyproof's `recheck_theory`
  always made this comparison.
- **`recheck_theory` and `CompiledModule.check` refuse a proof with a hypothesis left**
  (`holpy.pyproof`). They compared only the propositions, so a stored proof of `P ⊢ P` passed as a
  proof of `P`.

### Known issues

- Library replay of all 4,871 theorem rows (`docs/library_check.tsv`, 2026-12-29, Python 3.13) gives
  `ok` 4,720, `noproof` 151, `gaps` 0 and `fail` 0, as in 0.5.0. The 151 are the certified imports
  from HOL Light and Lean.
- 114 theorems rest on a step that an oracle decided: 111 on `real_norm`, by way of 11 proofs in
  `transcendentals`, `trig_sin_cos` and `trig_series`, and 3 on `z3`, in the example
  `hoare_test_output`.
- pyproof's API may still change. The experimental `holpy.integral` and geometry issue #18 from
  earlier releases still apply.

## [0.5.0] - 2026-12-29

Every theorem of the library now has a proof that replays or a certified import: 4,720 are proved,
151 are imported from HOL Light (150) and Lean (1), and no proof contains a `sorry`. In 0.4.0,
1,000 had neither. 23 statements that were false or could not be proved are corrected.

The library also has much more mathematics. Probability has proofs of its own: monotone and
dominated convergence, products, independence, Cramér's theorem and the ergodic theorems of
Birkhoff and Kingman. New are measures that may be infinite with the Lebesgue integral,
conditional expectation and Doob's decomposition of a submartingale (`measures`), and normed
spaces with the derivative in several variables (`vectors`). `int`, `rat`, nets, topologies and
metric spaces are constructed or defined, where they were types and constants without a meaning.
No library proof uses Z3 any more, and two ways to prove `false` with a theory file are closed.
In pyproof, `by(blast)` proves first-order goals that needed `by(z3)`, and arithmetic works on int
and rat.

When upgrading from 0.4.0:

- **Proofs stored with 0.5.0 may not load in 0.4.0**: they can use macros that are new in this
  release (such as `int_linarith` and `rat_linarith`). Proofs stored with 0.4.0 still check, unless
  they cite something in this list.
- **`int` is loaded after `real`.** A theory that uses ints next to reals has to import `int`.
  `of_int` and the `real_of_int_*` theorems moved there.
- **`topology` is a type.** `is_topology` became `istopology`, `top_total_space` became `topspace`,
  and `open_empty` and `open_union` became `open_in_empty` and `open_in_union`, without the
  premise `is_topology S`.
- **The theories `verit` and `integral` are gone** (see "Removed"). A theory that imports
  `integral` imports `realintegral` instead.
- **23 library statements are corrected**, most by a new or corrected premise: 20 on calculus and
  three on int, listed under "Fixed".
- **`fubini` moved** to `product_probability`, and `hoeffding_series` and `azuma_series` moved to
  `concentration`.
- **Some theory files no longer load**: a definition that uses something not defined yet, a
  constant declared `overloaded` twice, and a datatype whose constructors do not fit it.
- **pyproof refuses a variable with the name of a constant**, such as `one` or, with
  `transcendentals`, `pi`; and `by(auto)` stops at a work limit where it ran on.

The kernel (`holpy/kernel`) is unchanged. The trusted loader (`holpy/server/items.py`) has the new
item `type.def` and the checks above.

### Added

- **Measures and the Lebesgue integral** (library, new theory `measures`). A measure
  is the family of the sets of finite measure with a real number for each; a set of infinite
  measure is not in the family. `has_lebesgue_integral` is the integral, with the lower sums of
  `probability`. Which sets are measurable follows from the family (`measurable_sets`), or is
  given as a σ-algebra of its own (`measure_on`, `has_integral_on`). `has_cond_expect` says that
  one function is the conditional expectation of another given a smaller σ-algebra.
- **Conditional expectation and martingales** (library, theory `measures`, 57 theorems, all proved
  in pyproof). A conditional expectation is unique outside a set of measure zero, linear, monotone,
  has the tower property, lets bounded known factors out, and is the expectation itself for an
  independent variable. `martingale` and `submartingale` of `probability` are characterised by it,
  and the conditional expectations of an integrable variable along a filtration form a martingale.
  An example shows that the indicator of `{1}` has no conditional expectation for counting on the
  naturals and a family with two atoms, one of them infinite.
- **Conditional expectations exist** (library, theory `measures`, all proved in pyproof, no new
  import). For a probability and a smaller σ-algebra every integrable variable has a conditional
  expectation (`cond_expect_exists`), by projection in L². With it: the conditional expectations of
  an integrable variable along a filtration form a martingale (`cond_expect_martingale_exists`),
  and a submartingale is a martingale plus a predictable increasing process
  (`doob_decomposition`), in one way up to a set of probability zero
  (`doob_decomposition_unique`).
- **Measure and integral theorems** (library, theory `measures`, 120 theorems, all proved in
  pyproof). The integral is unique, linear and monotone, agrees with `has_expect` for total mass 1
  and, on the real line, with the absolutely convergent gauge integral. Monotone and dominated
  convergence hold. The integrable functions are a normed space of the theory `vectors`. With a
  σ-algebra of your own (`has_integral_on`) the value is the same, also for a smaller σ-algebra
  for which the function is measurable. No new import, axiom or `sorry`.
- **Vectors and the derivative in several variables** (library, new theory `vectors`).
  A vector is a function to the reals, with `+` and `-` taken point by point. A space is a set of
  vectors with a norm: the real line, `R^J` for a set `J` of indices, or a space of functions. The
  norm may be 0 for a vector that is not 0. `nlimit` is the limit along a net, `has_frechet` the
  derivative within a set, `has_gradient` its form for real-valued functions on `R^J`.
- **Vector calculus theorems** (library, theory `vectors`, all proved in pyproof): the spaces
  (real line, `R^J`, functions), Cauchy-Schwarz and the norm, limits against `tendsto_real` and the
  metric, bounded linear maps, the derivative with sum, multiple, chain rule and uniqueness, its
  agreement with `has_real_derivative`, partial derivatives, the change to the convention that only
  the entries in `J` count, and as worked examples the gradients of `x · x` and of least squares.
  No new import, axiom or `sorry`.
- **The gamma function facts are proved** (library, `realgamma`). The 15 statements that had no
  proof have pyproof proofs from the imported limit and reflection formula: the Euler-Mascheroni
  limit, the recurrence, values at the naturals and poles, the pole limits, the Weierstrass and
  sine products, both Wallis products, log-convexity, the Bohr-Mollerup uniqueness theorem and
  Euler's integral over [0, 1]. No new import and no statement changed;
  `euler_original_real_integrable` moved after the import its proof uses.
- **More derivative and integral facts are proved** (library, `realderivative` and `realintegral`).
  41 statements about derivatives, differentiability and intervals, and 37 about the integral
  that had no proof have pyproof proofs, among them measurability of bounded open and compact
  sets, integrability on any subinterval, integrals over finite unions and continuous additive
  functions being linear. The fourteen facts that only the old theory `integral` had (splitting
  at a point, difference of sets, translation) are proved in `realintegral`. No statement
  changed; a few theorems moved after the lemmas their proofs use.
  `real_indefinite_integral_continuous`, for any integrable function, is proved from one new HOL
  Light import, `REAL_INDEFINITE_INTEGRAL_CONTINUOUS`.
- **Convexity, means and logarithm facts are proved** (library). All 39 statements of
  `realseries` on convex functions that had no proof, and 49 of `transcendentals`: convexity of
  exp, -log and real powers, AM-GM, Young and Hölder, log-convexity, the arctangent formulas
  for pi, and the four exp and log rewrite rules the integral checker applies. All are in
  pyproof, with no new import. `real_convex_lower_real_interval` was false as stated (for
  `b < a` the interval is empty but the segment is not) and now takes `x` in
  `real_closed_interval a b`. `exp_log_inv` and `exp_log_pow` are reworded without
  `of_nat` at type `nat`, with the same meaning. Some statements moved after the lemmas their
  proofs use.
- **Five theorems imported from HOL Light** (library): dominated convergence and integration by
  parts for absolutely integrable functions (`realintegral`), and that `gamma` is the limit of
  Gauss's product, its reflection formula and Euler's original integral for it (`realgamma`).
  They were stored without a proof.
- **The rules of proof replay are proved** (library, `smt` and `sat`). The 153 rules that replay
  of Z3 proofs and the SAT encoding apply had no proof or a proof with a gap. All are proved now,
  in pyproof, without an import of their own.
- **The rules of the integral checker are proved.** `holpy.integral` applies 68 derivative,
  differentiability, continuity and integration rules of `realderivative`, `transcendentals` and
  `realintegral` that were stored without a proof. All now have pyproof proofs. So do the
  derivative and differentiability of real powers (`has_real_derivative_rpow`,
  `has_real_derivative_rpow_right`, `real_differentiable_at_rpow`,
  `real_differentiable_at_rpow_right`), and seven helpers are new, among them
  `has_real_derivative_cot`, `has_real_derivative_sec` and `has_real_derivative_csc`.
  No statement changed; four moved after the lemmas their proofs use.
- **Nets are defined** (library, `metric`). `net`, `within`, `eventually`, `sequentially`,
  `netlimit`, `at_infinity` and `atreal` were types and constants without a meaning in HolPy.
  They are now defined as HOL Light does: a net is a family of sets closed under intersection
  with a set of points left out. 21 statements about nets and limits that had no proof are
  proved, and 11 of them were HOL Light imports. HOL Light checks each definition against its
  own, except `at_infinity`, which is about vectors there.
- **Pairs, topologies and metric spaces** (library, new theory `pair`; `topology`, `metric`): the
  type `('a, 'b) prod` with `Pair`, `pair_fst` and `pair_snd`; the type `topology` with
  `topspace` and `closed_in`; the type `metric` with `mspace`, `mdist`, `mball` and
  `mtopology`; and the real line as a topology (`euclideanreal`) and as a metric space.
- **A general limit** (library, `metric`): `limitin top f l net` is a limit into any topological
  space, `limitin_metric` is its form for a metric space, and `tendsto_real_limitin` says that
  `tendsto_real` is the case of the real line.
- **Cramér's theorem** (library, new theory `cramer`, 36 theorems) for sums of independent bounded
  variables with the same exponential moments: the mean of `n` variables is near `x` at least with
  probability `exp (-(n (R + e)))` for large `n` if `R` bounds `u x - log E exp (u X)` for all `u`
  (`cramer_lower`), and at most with probability `exp (-(n R))` if `R` is below it for some `u`
  (`cramer_upper`). Proved in HolPy, without an import or a change of measure.
- **Products of probabilities and independence** (library, new theory `product_probability`, 84
  items). The pi-lambda theorem for relations (`pi_lambda`), measurable slices (`tonelli_event`,
  `tonelli_bounded`), the product of two probabilities with its uniqueness (`joint_prob_exists`,
  `joint_prob_rectangle`, `joint_prob_only`), Fubini's theorem for bounded functions
  (`fubini_bounded`), and for independent variables the product rule for events
  (`indep_generated`) and for expectations of nonnegative functions (`expect_prod`).
- **Chernoff's bound** (library, theory `concentration`): `chernoff` for sums of independent
  variables and `chernoff_mean` for variables with the same exponential moment, proved in HolPy
  without an import.
- **Basic probability proved in HolPy** (library, theory `probability`). About 150 theorems from the
  axioms of `prob_space` alone: rules for events, union bound, continuity along increasing and
  decreasing events, limits of real sequences, measurability of sums, products, maxima, limits and
  increasing functions of variables, existence of expectations of dominated variables, Markov's
  inequality (`markov`), almost sure equality, monotone convergence, Beppo Levi's theorem and
  dominated convergence. The definition `simple_var` is a helper for these proofs.
- **Ergodic theorems** (library, new theory `ergodic`, on `probability`). Kingman's subadditive ergodic
  theorem (`kingman`): for a measure-preserving map and a subadditive cocycle `g` with
  `n * c <= E (g n)`, the averages `g n / n` converge almost surely, the limit is invariant, and its
  expectation is the limit of `E (g n) / n`. It is a constant for an ergodic map
  (`kingman_ergodic`). Birkhoff's ergodic theorem is the additive case (`birkhoff`,
  `birkhoff_ergodic`). `kingman_stationary` and `kingman_stationary_ergodic` state the theorem for a
  subadditive process `X m n` that is stationary in law. The theory also has almost sure statements
  (`almost_surely`), maps that preserve probabilities and expectations (`measure_map`), generated
  sigma-algebras and image probabilities. All 172 theorems have proofs that replay in the kernel.
- **Measures of countable unions** (library). `has_real_measure_nested_unions` and
  `has_real_measure_countable_real_negligible_unions` in `realintegral` are proved; they were
  stated without proof. Their proofs use monotone convergence
  (`real_monotone_convergence_increasing`), which is proved from one import (below). Seven
  lemmas that they need are new.
- **Countable sets are proved** (library). `nat_countable`, `countable_subset`,
  `finite_imp_countable`, `countable_image` and `countable_union_imp` in `card` have proofs;
  they were stated without proof and 22 proved theorems rested on them.
- **Three cited statements of `realanalysis` are proved**: `real_summable_cauchy`,
  `real_series_from` and `real_continuous_within_id`. The last is stored after
  `real_continuous_withinreal`, which its proof uses; no statement changed.
- **`Set[T].univ`** (pyproof): the set of all elements of `T`, for a statement like
  `countable(Set[nat].univ)` where nothing else fixes the element type of `univ`.
- **Monotone convergence is imported and proved** (library). One HOL Light statement,
  `REAL_BEPPO_LEVI_MONOTONE_CONVERGENCE_INCREASING`, is imported in exactly HOL Light's form
  as `real_beppo_levi_monotone_convergence_increasing_conj`. From it HolPy proves
  `real_beppo_levi_monotone_convergence_increasing`, `real_beppo_levi_increasing` and
  `real_monotone_convergence_increasing`; the last because two limits of the same sequence
  agree and an integral does not see a negligible set.
- **`gspec` and `setspec`** (library, `set`): the two constants behind HOL Light's set-builder
  notation `{t k | P k}`, defined as HOL Light defines `GSPEC` and `SETSPEC` and checked
  against them as obligations. A HOL Light statement that uses the notation can now be
  imported as it stands; `gspec_setspec_univ` turns `{t k | k IN (:B)}` into HolPy's
  `{y. ∃k. y = t k}`.
- **Eight gamma statements are imported or proved** (library, `realgamma`). Five are HOL
  Light theorems imported as they stand: `gamma_eq_0`, `real_differentiable_atreal_recip_gamma`,
  `gamma_half`, `euler_has_real_integral_gamma` and the new `gamma_legendre_alt`
  (`GAMMA_LEGENDRE_ALT`, with HOL Light's bracketing). From them HolPy proves
  `real_differentiable_at_gamma`, `real_continuous_atreal_gamma`, `gamma_pos_le` and
  `gamma_legendre_lt`. With this the Gaussian integral `gaussian_has_real_integral` rests on
  imports and proofs only.
- **HOL Light readings of `exp`, `sin`, `cos`, `log`, `pi`, real powers, `product` and
  `gamma`** (import certificates), which the gamma statements mention. `log`, real powers
  and `product` are defined as in HOL Light and compared by definition; `gamma` is HolPy's
  limit, which HOL Light proves (`GAMMA`). HOL Light defines `exp`, `sin` and `cos` through
  the complex functions, so they are tied by facts that HolPy proves from its series
  definitions: the derivative and the value at 0. `pi` is tied by `pi_works`. The new
  theorems `exp_unique_derivative`, `sin_cos_unique_derivative` and `pi_unique` prove that
  these facts leave no other function or number.
- **A third HOL Light session, `gamma`** (import certificates): it loads
  `Multivariate/gamma.ml` on top of the real analysis. Sessions are ordered, and a statement
  is proved in the largest one that its constants ask for.
- **A `lambda` with its type written out** (pyproof): `Fn[T, U](lambda x: ...)` and
  `Pred[T](lambda x: ...)`, for a place where the body does not say what `x` is.
- **Borel sets and the uniform law** (library, new theory `uniform_law`, 35 items). `borel_reals` is
  the least sigma-algebra on the reals with the half-lines, and `uniform_prob u v A` is the measure
  of the part of `A` in `[u, v]` divided by `v - u`. It is a probability (`uniform_space`), a bounded
  nonnegative Borel function is integrable on `[u, v]` (`uniform_integrable`), and its expectation
  is the integral divided by `v - u` (`uniform_expect`).
- **`int` is constructed** (library). It was a type without a definition, and its arithmetic
  was stated without proof. An int is now `of_nat n` or `neg_suc m` (which is `-(m + 1)`),
  with the operations defined by cases. All 184 older statements of `int` have proofs, except
  that three are corrected (see Fixed).
- **Arithmetic on int** (macros and pyproof). `int_linarith` and `int_ring` move their facts
  to the reals and are proved there, by kernel steps. In pyproof `by(linarith)`,
  `by(nlinarith)`, `by(ring)`, `by(auto)`, chains of `<=` and `<`, and side conditions work on
  int, and read facts on nat too.
- **`f(a) == f(b)` by a cited `a == b`** (pyproof). `by(e)` with an equation fact `e` now
  proves an equation whose sides differ by it.
- **`rat` is constructed** (library), as the reals that are a quotient of two ints, with
  `type.def`. It was a type without a definition and four statements without proof. They are
  proved, and `rat` gains 0, 1, negation, inverse, division, powers, an order, `rat_of_int`,
  `of_rat` and the laws of an ordered field.
- **Arithmetic on rat** (macros and pyproof). `rat_linarith` and `rat_ring` work like those of
  int. `by(linarith)`, `by(nlinarith)`, `by(ring)` and `by(auto)` read rat, `rat` joins the
  casts between `int` and `real`, and `x / y` on rat is `rat_divide`.
- **Type definitions** (trusted: `holpy/server/items.py`). A theory item `type.def` cuts a new
  type out of an existing one: given a predicate and an earlier theorem that something
  satisfies it, it adds the type, the two maps between the types and the two axioms of HOL's
  `new_type_definition`. The report of what a result rests on goes through that theorem.
- **Equations rewrite under binders** (pyproof). With `e: all(f(i) == g(i) for i in nat)`, `by(e)`
  proves that two sums over `f` and `g` are equal, or takes `all(f(i) <= c ...)` to
  `all(g(i) <= c ...)`. An equation with a condition is still only used outside a binder, and
  the error says so.
- **`by(e, h)` with an equation `h`** (pyproof): `x == y` and `f(x) == z` give `f(y) == z`. All
  cited equations were rules before, so none could be the one to arrive at. `by(auto)` also
  reasons with the equations among its facts.
- **`by(linarith)` on negations, conjunctions and casts** (pyproof). It proves `~(x == 0)`,
  `~(a <= b)` and conjunctions of comparisons, and uses facts such as `~(x == 0)`. In a claim on
  reals it reads `real(n)` for a nat `n`: `0 <= real(n)`, `real(n + 1) == real(n) + 1`, and
  `real(m) <= real(n)` from `m <= n`. `by(auto)` and the search for conditions of cited facts
  use the same.
- **`by(auto)` has a work limit** (pyproof), counted in steps, so that the outcome does not depend
  on the machine. The error names the solver that reached it and the facts it was given.
- **Types as domains** (pyproof): `all(P(g) for g in Fn[nat, real])`, and the same with `Set[real]`
  and `Pred[nat]`, without `register_domain`. `x in univ` takes the type from `x`, and a numeral
  given by keyword, `L.lemma(x=0)`, the type of the variable.
- **`python -m holpy.pyproof check MODULE --only NAME --jobs 4`**. `--only` compiles the proof of one
  theorem and takes the others as stated, also as `compile_module(module, only=[...])`; `--jobs`
  splits the proofs over processes and checks at the end that no theorems cite each other in a
  circle. A stored proof that does not read back is reported with the name of its theorem.
- **Names stay after a block** (pyproof), as in Python. A fact named inside `if` or `for` can be
  cited after the block, however deep it was bound: `a: Q(x) = ...` inside `for x in nat:`,
  `if P(x):` is then "for all x, P(x) implies Q(x)". Before, only the name of the last step
  survived, and not from a nested block. The search and the solvers do not use such a fact
  unless it is cited. The error for a fact about a chosen value says why it ends.
- **`a, b = h` takes a conjunction apart** (pyproof), and a step finds a part of a conjunction in
  scope by itself: with `h: a < b and 0 < a`, `k: a < b = h` and a lemma that needs `a < b` work.
- **`if / elif / else` with any number of branches** (pyproof).
- **`by(blast)`** (pyproof). First-order goals with quantifiers, sets, `if`, `abs` and
  arithmetic on nat, int, rat and real are proved by kernel steps, where only the oracle
  `by(z3)` could do them in one step. See `docs/z3.md`.
- **`scripts/replace_z3.py`** replaces the `z3` steps in stored proofs by kernel steps, for the
  library or for theory files elsewhere (`--dir`).
- **Limits, series and continuity proved** (library, `realanalysis`, `metric`). 91 statements
  that had no proof are proved: limits of sequences and series, convergent and alternating
  series, Cauchy products, Abel's limit theorem, continuity, uniform continuity, compactness
  and Dini's theorem. No new import. Some statements moved later in their file, unchanged, so
  that their proofs can cite what they need.

### Changed

- **Seven more imports from Lean replaced by HolPy proofs** (library): `borel_cantelli`,
  `jensen`, `doob_maximal`, `optional_stopping`, `fubini`, `hoeffding_series` and
  `azuma_series`. `concentration.hoeffding` and `concentration.azuma` are proved directly too,
  so of the probability theories only `submartingale_convergence` still needs Lean.
  `fubini` moved from `probability` to `product_probability`, `hoeffding_series` and
  `azuma_series` from `probability` to `concentration`, and `expect_psum` from
  `product_probability` to `probability`; their statements are unchanged.
- **`topology` is a type of its own** (library). It was a type without a definition, and
  `is_topology S` had to be assumed. Every value of the type is now a topology, so
  `open_empty` and `open_union` became `open_in_empty` and `open_in_union`, without that premise;
  `is_topology` became `istopology`, about a family of sets, and `top_total_space` became
  `topspace`.
- **Five imports from Lean replaced by HolPy proofs** (library): `expect_indicator`, `expect_add`,
  `expect_scale`, `expect_mono` and Fekete's lemma (`fekete`). Nothing that rests on them needs Lean for them any more.
- **`countable` is a definition** (library, `set`). It was a constant without a meaning in
  HolPy. `countable s` now says that some `f: nat ⇒ 'a` reaches every element of `s`. HOL
  Light defines `COUNTABLE s` by an injection of `s` into the naturals and proves this form
  from it (`LE_C`); the certificates check HolPy's definition against HOL Light, as an
  obligation of the constant (`set.countable_def`).
- **`gamma_pos_le` lost the space before its name** (library, `realgamma`); with the space
  no proof written in Python could cite it. Two imported statements of `realgamma`
  (`real_differentiable_atreal_recip_gamma`, `euler_has_real_integral_gamma`) are stored
  earlier, so that the statements proved from them can cite them; no statement changed.
- 56 of the 59 `holpy.integral` tests marked as expected failures run normally again and compare
  each result with a numerical value. Three keep the mark, each with the name of the missing
  feature.
- **A pyproof module's `save` writes one proof line per text line** (pyproof), like the library's
  files. The files take about a third less space.
- **`int` comes after `real`** (library). `real` no longer imports `int`; `int` imports
  `real`. `of_int` and the `real_of_int_*` theorems moved from `real` to `int`, so a theory or
  proof that uses ints next to reals must load `int`.
  `iterate` and `realset` import `rat`, so nothing changes for the theories on top of them.
- **No library proof uses Z3** (library). The 1,054 `z3` steps in 567 stored proofs are replaced
  by kernel steps, without a change to any statement. Of the 3,152 theorems that had a
  proof at that point, 2,744 rest on no oracle, before 1,270; the others use `real_norm`. The library loads and
  replays without `z3-solver`.

### Fixed

- `real_continuous_on_cases` and `real_continuous_on_cases_open` were false: they asked `f`, not
  `g`, to be continuous on the second set. They now say what HOL Light's theorems say.
- **17 wrong rules on calculus corrected** (library: `realseries`, `transcendentals`,
  `realintegral`). None of them had a proof: 15 are false, and
  `real_integral_lmul2` and `real_integral_lmul3` cannot be proved. 11 were rules that the integral checker
  (`holpy.integral.proof`) applies. It could for example show that `csc (f x)` is continuous for a
  function `f` with a jump, or give a value to the integral of `x ^ -2` over `[0, 1]`. The
  derivative and continuity rules for compositions now ask the same of the inner function;
  `real_integral_lmul2` and `real_integral_lmul3` ask that the product or quotient is integrable;
  the rules for `cos x ^ -2` and `sin x ^ -2` ask for a condition at the end points too; and
  `real_integral_real_pow_evalat` is for `0 < a`, with the new
  `real_integral_real_pow_evalat_from_0` for `0 ≤ a` and `-1 < p`. The others are the secant rules
  for convex functions, `has_real_derivative_strictly_increasing_imp`, `agm_sqrt`,
  `real_continuous_on_real_pow`, `real_derivative_rpow_right` and `real_convex_on_rpow_neg`.
- **`real_compact` has a definition** (library, `metric`): bounded and closed, which HOL Light
  proves of its own. It was a constant without a meaning.
- **`at_posinfinity` and `at_neginfinity`** (library, `metric`) were both defined as
  `at_infinity`, so a limit at plus infinity was also one at minus infinity. Each is now the net
  of its own half-lines.
- **`closed_in`** (library, `topology`) did not say that a set is closed; it is now
  the complement of an open set in the space.
- **An equation between two lambda terms rewrites** (pyproof). `fe: (lambda x: ...) ==
  (lambda x: ...) = L.extension` could be proved but not used: `by(fe, h)` and a chain
  link skipped every abstraction.
- **A polymorphic function no longer breaks the reading of a `lambda`** (pyproof).
  `lambda z: insert(z, s)` failed with `abstract_over: wrong type`. The parameter now takes
  its type from the function's other arguments, and where they do not fix it the error
  says so and names the way out.
- **A stored `compute` step checks without pyproof.** The macro was registered only when
  `holpy.pyproof` was imported, so a library proof with such a step failed when the theory
  was just loaded or replayed. Loading `nat` now registers it.
- **Wrong results in `holpy.integral`.** The 59 tests marked as expected failures hid several
  rules that gave a false value. Corrected: roots of a product with a negative coefficient
  (`(-2 * x) ^ (1/2)` lost the 2), the derivatives of `cot` and `acot`, `log(exp(pi) ^ 2)`,
  `log(x ^ 2)` for negative x, `atan(tan(x))` and `acot(cot(x))` outside the principal range,
  the sign of `sin(a) * sin(b)`, interval bounds of products, inverses and powers, and
  substitutions `u = g(x)` that used the wrong solution for x.
- **Conditions of integral identities are checked** (`holpy.integral`). `x ^ n` is integrated by
  the power rule only where `n != -1` is known, and `x != 1` no longer implies `x ^ 2 - 1 != 0`.
  A calculation that relied on this needs the extra condition.
- **Rules of `holpy.integral` refuse where they gave a false value.** A definite integral is
  evaluated only if the antiderivative has a value everywhere between the bounds
  (`INT x:[-1,1]. 1 / x ^ 2` gave -2). `LHopital` needs the form 0 / 0 or an infinite denominator,
  a series is used only where it converges, and identities, lemmas and earlier equations are used
  only under their conditions. Finite limits of the form 0 * oo are no longer 0
  (`LIM {x -> 0}. x * cot(x)` is 1), and simplifying keeps the side of a one-sided limit.
  Undefined parts inside functions and powers are reported as goals. Calculations may need extra
  conditions; `docs/integral_test_triage.md` lists what each rule asks for, four results that hold
  only as principal values, and what is still not checked.
- Four entries in the lists of integrals lacked a condition: `pi / sin(m * pi)`, `pi / (4 * cos(a))`,
  the series for `x ^ (c * x ^ a)`, and `atan(1 / x) = pi / 2 - atan(x)`, which is false for
  negative x. So did `(a ^ x) ^ y = a ^ (x * y)`.
- `holpy.util.poly` compares all factors of a monomial and their exponents, so equal polynomials
  are equal whatever order their monomials were given in.
- `holpy.integral.slagle` uses the current rules again. Dividing polynomials and eliminating
  `abs` are still missing there.
- **More printed proofs can be read back** (syntax). Where a type had to be written out, it could be
  asked for on a set or list in brackets, an `if` or an image, where it is not printed. It is now
  written on a variable inside. Expansions of stored proofs to primitive rules had such lines.
- **A definition may use only what is already defined** (trusted: `holpy/server/items.py`).
  Loading accepted a definition that used an overloaded constant at a type where it had no
  definition yet. The later definition at that type could then use the first one, so that a
  constant was defined by its own negation and `false` could be proved. `def`, `def.ind`,
  `def.pred` and `type.def` items now refuse this, also when the use goes through other
  definitions, through another instance of the constant's own type, or through a type that
  does not exist yet. A second `overloaded` declaration of a constant is refused as well: it
  forgot which instances were defined, so each could be defined again.
- **Datatypes check their constructors** (trusted: `holpy/server/items.py`). Loading accepted
  any constructor type and added its axioms. `K :: (foo => bool) => foo` was injective, which
  contradicts Cantor's theorem. Now a constructor must return the datatype, its arguments must
  be of the datatype itself or not mention it, with names that differ and no extra type
  variables, and some constructor must have no argument of the datatype.
- **`closed_in` of `topology`** (library) used `-` on sets, which has no definition. It uses
  `diff` now.
- **Three statements of `int`** (library). `sub_move_0_l` and `le_le_sub_lt` were false: they
  now say `n - m = 0 ⟷ -m = -n` (it had `-m = n`) and conclude `p ≤ q` (it had `p < q`).
  `int_power_1` had an int as exponent, for which there is no power; it says
  `m ^ (1::nat) = m`.
- **A variable with the name of a constant is refused** (pyproof), such as `one` or, with
  `transcendentals`, `pi`. It compiled, and the stored proof was then read back with the
  constant in place of the variable. A parameter of a definition may have such a name; the stored
  equation uses another one.
- **A `by(auto)` step that never ended** (pyproof). The propositional search substituted an equation
  that contains its own side, such as `n == n / m * m + n % m`, again in every branch, so its
  terms grew without bound. It also repeated the rewrites made before a case split; without them
  its largest searches take a third to a tenth of the work.
- **The `z3` step proved false statements about bound natural numbers** (oracle). A `nat` bound
  below the outermost `∀` became an integer for Z3 without `n ≥ 0`, so `∃n::nat. n < 0` was
  accepted, and `of_nat n` for a bound `n` became one fixed real number, so
  `∃x::real. ∀n::nat. of_nat n ≤ x` was. A quotient of two number terms, as in `1 / (3 * 1)`,
  was rounded to a float. All three are translated exactly now.

### Removed

- **The theory `integral`** (library). It stated 135 facts about an undefined integral, almost all
  without a proof, and only `realanalysis` imported it. `realintegral` has the same facts about
  `has_real_integral`; six of the old ones were false for `b < a`. `indicator` moved to
  `realintegral`. Three statements of `realanalysis` about the undefined net `at` are gone too:
  `reallim_within_le`, `reallim_within` and `reallim_at`; use the versions with `atreal`.
- **The theory `verit`** (library). It held 145 rules for replaying proofs of the veriT solver, 139
  of them without a proof. The code that replays such proofs is not part of this distribution, so
  nothing used them. Replay of Z3 proofs uses `smt`.

### Known issues

- Library replay of all 4,871 theorem rows (`docs/library_check.tsv`, 2026-12-29, Python 3.13) gives
  `ok` 4,720, `noproof` 151, `gaps` 0 and `fail` 0. The test suite passes on Python 3.10 to 3.13.
- The 151 statements without a stored proof are the certified imports: HOL Light or Lean proves them,
  and the release workflow checks that again. `submartingale_convergence` is the one from Lean.
- pyproof's API may still change. The trusted oracle macros, the experimental
  `holpy.integral`, and geometry issue #18 from earlier releases still apply.

## [0.4.0] - 2026-12-25

This release proves much more of the library and corrects what was false in it. 517
theorems that had no proof, a `sorry` or a failing proof in 0.3.0 now have proofs that
replay, no stored proof fails any more, and 4 still contain a `sorry` (60 in 0.3.0). exp,
sin and cos are proved from their series, and the chain rule, the intermediate value
theorem and Taylor's theorem have proofs. 36 statements that were false or did not say what
they should are corrected. Statements can now also come from Lean's Mathlib, checked before
every release like the HOL Light ones; the new theories `probability` and `concentration`
rest on them. pyproof reads more like Python, stores much shorter proofs, and can evaluate
concrete claims with `by(compute)`. The library's own proofs are stored in that shorter
form too: its files take 15 MB instead of 52 MB.

When upgrading from 0.3.0:

- **Proofs stored with 0.4.0 may not load in 0.3.0.** pyproof now writes steps with macros
  that are new in this release (`real_poly_cert`, `congruence`, `compute`). Proofs stored
  with 0.3.0 still check.
- **36 library statements changed**, most by a new or corrected premise; they are listed under
  "Fixed". A proof that cites one of them may need the extra premise.
- **Statements about exp, sin, cos, log, pi, roots and real powers moved** from
  `realanalysis`, `realderivative` and `realseries` to `transcendentals`, which now comes
  after them. A theory that uses them has to import `transcendentals`. No theorem was
  removed or renamed.
- **A theory that declares a constant instance or a type twice no longer loads.**

The kernel changes are that last check and faster hashing, comparison and type computation
with the same results.

### Added

- **Imports from Lean's Mathlib** (library). A library statement can be proved in Lean, checked by a
  separate audit, and used in HolPy without Lean. Reports list it under `import:mathlib` (a theorem
  Mathlib has) or `import:lean` (a Lean proof of ours), never as proved. Only the
  constants in `library/meta/lean_constants.json` can be used; each entry has the constant's exact
  Lean definition and the HolPy definitions and axioms that were proved for it.
- **Theory `probability`** (library): `prob_space`, limits of real sequences (`seq_lim`), partial
  sums, and two imports from Lean: Fekete's lemma and the first Borel–Cantelli lemma.
- **Expectation, independence and martingales** (library, theory `probability`). `has_expect M P X m`
  is defined by lower sums and proved in Lean to be Mathlib's integral; `indep`, `filtration`,
  `martingale`, `submartingale` and `joint_event` are likewise proved equal to Mathlib's notions.
  Imported from Lean: linearity and monotonicity of expectation, Jensen's inequality, Hoeffding's
  and Azuma's inequalities, optional stopping at a bounded time, Doob's maximal inequality, the
  submartingale convergence theorem and Fubini's theorem. The new theory `concentration` proves the
  forms of Hoeffding's and Azuma's inequalities with `exp` in HolPy.
- **Facts about negligible sets are certified HOL Light imports** (library). HolPy and HOL Light
  define a negligible set of reals differently, so the constant is tied to HOL Light's by a
  theorem instead of its definition: HolPy proves `real_negligible_measure_0` (a set is
  negligible exactly when it has measure 0), and HOL Light certifies the same statement
  (`HAS_REAL_MEASURE_0`). `Union` is tied in the same way, by `member_Union`. Both are stored
  before every import that mentions the constant. New imports: `has_real_integral_spike_conj`
  (`HAS_REAL_INTEGRAL_SPIKE`), `real_negligible_sing` (`REAL_NEGLIGIBLE_SING`), and
  `has_real_measure_real_negligible_unions_conj`, `_unions_image_conj` and
  `_unions_image_strong_conj` (`HAS_REAL_MEASURE_REAL_NEGLIGIBLE_UNIONS`, `_IMAGE`,
  `_IMAGE_STRONG`). `has_real_integral_spike`, `has_real_integral_negligible` and the three
  statements about unions are proved from them. Proved theorems that rest on a statement that is
  neither proved nor a certified import: 113 to 54. 262 statements are certified. Over the whole
  library: ok 2,794, without proof 1,184, `sorry` 8, failing 1. No statement was changed.
- **Four integral and measure facts are certified HOL Light imports** (library).
  `has_real_integral_alt_conj` (`HAS_REAL_INTEGRAL_ALT`), `has_real_integral_affinity_conj`
  (`HAS_REAL_INTEGRAL_AFFINITY`), `has_real_measure_real_interval_conj`
  (`HAS_REAL_MEASURE_REAL_INTERVAL`) and `real_open_set_rational_conj`
  (`REAL_OPEN_SET_RATIONAL`). `has_real_integral_alt`, `has_real_integral_affinity`,
  `has_real_measure_real_interval1` and `_interval2`, and `real_open_set_rational` are proved
  from them. `real_integral_spike`, `real_negligible_translation` and `_rev`, and
  `has_real_measure_translation_eq` are proved without an import of their own. 255 statements
  are certified. Over the whole library: ok 2,788, without proof 1,185, `sorry` 8, failing 1.
  No statement was changed.
- **Three facts about nets are certified HOL Light imports** (library). Nets have no definition
  in HolPy, so these can only come from outside: `eventually_and` (`EVENTUALLY_AND`),
  `eventually_atreal_conj` (`EVENTUALLY_ATREAL`) and `real_continuous_withinreal1_conj`
  (`real_continuous_withinreal`). `eventually_atreal`, `real_continuous_withinreal1` and
  `eventually_forall` are proved from them, and `eventually_withinreal` and
  `reallim_sequentially_within` without a new import of their own. Proved theorems that rest on
  a statement that is neither proved nor a certified import: 728 to 124. 250 statements are
  certified. Over the whole library: ok 2,779, without proof 1,190, `sorry` 8, failing 1. No
  statement was changed.
- **Chain rule, intermediate value theorem, Taylor's theorem and the inverse trigonometric
  functions are proved** (library). 132 statements of `realanalysis`, `realderivative`,
  `realseries` and `transcendentals` that had no proof now have one, written in pyproof, and 28
  helper lemmas are new. Among them `real_diff_chain_within`,
  `has_real_derivative_transform_within`, `real_ivt_increasing`, `real_ivt_decreasing`,
  `has_real_derivative_inverse_strong`, `real_taylor`, `real_series_comparison_uniform`,
  `sin_asn`, `asn_bounds`, the derivatives of asn and acs, and continuity of real powers. Many
  of the proofs rest on `eventually_and`, `eventually_atreal` and `eventually_withinreal`, which
  are stored without proof: nets have no definition in the library. Over the whole library:
  ok 2,774, without proof 1,192, `sorry` 9, failing 1. No statement was changed.
- **exp, sin and cos are proved from their series** (library). `exp_sums`, `cos_sums` and
  `sin_sums` link the definitions to `real_sums`; from them follow `real_exp_0`,
  `real_exp_add`, the derivatives of exp, sin and cos, `sin_circle`, `sin_add`, `cos_add`,
  `sin_neg`, `cos_neg`, `sin_nearzero`, the derivatives of log and atn, and `sin_series` and
  `cos_series`. All 15 stored proofs in `transcendentals` that failed to replay and 12 with a
  `sorry` are replaced by pyproof proofs. Over the whole library: ok 2,614, without proof
  1,324, `sorry` 9, failing 1 (`sum_pos_lt`, which is false as stated).
- **278 more library theorems replay cleanly** (library). Proofs written in pyproof
  (`scripts/library_pyproofs/`) replace missing, `sorry` and failing proofs in `logic`, `hoare`,
  `gcl`, `set`, `card`, `topology`, `misc`, `metric`, `realset`, `real`, `floor`, `sums`, `gcd`,
  `prime`, `interval_arith`, `realintegral`, `realanalysis`, `realderivative`, `realseries`,
  `realgamma` and the `trig_*` theories; 30 of them are new helper lemmas. Over the whole
  library: ok 2,212 to 2,490, without proof 1,550 to 1,360, `sorry` 60 to 23, failing 37 to 16.
  No statement was changed. Statements found false were left without proof.
- **Proofs that read more like Python** (pyproof). All additions; existing proofs compile as
  before.
  - Names come from ordinary assignments: `h1, h2 = given(P, Q)` names hypotheses, and
    `N, near = choose(ev)` names the chosen value and the fact about it. `choose` also takes a
    reason that states its fact, `choose(L.has_limit_D1(h, pos))`.
  - Local names for formulas: `gap = abs(x - y) / 2`, `def near(n): return abs(f(n) - x) < e`.
    They are abbreviations: the stored proof contains the formula itself.
  - `holpy.pyproof.library`: constants and types of a theory can be imported
    (`from holpy.pyproof.library import has_limit`), so a proof file no longer has to switch
    off the linter's undefined-name check.
  - A reason names its facts the same way everywhere: `linarith(h1, near(n))` is
    `by(linarith, h1, near(n))`, and `L.lemma(h)` with a fact `h` now also works in
    `assert ..., by(...)` and as the reason of one link of a chain.
  - `chain((a <= b, reason), (... == c, reason))` writes a calculation with each step next to
    its reason; `...` is the right side of the step before. `assert a <= b == c, by(r1, r2)`
    keeps working.
  - `by(reason, witness=t)` proves the instance by `reason`, and `by(witness=t)` also finds an
    instance of a fact in scope. `linarith` proves `False` from contradictory facts.
  - `scripts/library_pyproofs/limits.py` is rewritten in this style.
- **Smaller stored proofs from pyproof.** Same statements, same proof language, kernel
  unchanged; only what the compiler writes is shorter.
  - Non-linear real arithmetic (`by(nlinarith)`, `by(arith)`, and `by(linarith)` on products)
    is one line of the new macro `real_poly_cert`, which records which facts and products of
    facts to add up. Checking replays that sum and searches for nothing. Before, every
    pairwise product was multiplied out in the stored proof, used or not.
  - `by(ring)` over the reals is one `real_ring` line; the macro now also expands numeral
    powers.
  - A last pass (`holpy.pyproof.compress`) derives equational steps by the new macro
    `congruence`, and uses `rewrite_fact`, `intros` and `apply_fact`, where that leaves fewer
    lines. `optimise.objective("peephole")` or `"kernel"` switches it off.
  - All these macros expand to kernel steps; none is an oracle.
- **Fewer kernel steps in arithmetic proofs** (macros). `real_linarith`, `real_poly_cert`,
  `real_ring`, `nat_linarith` and `mp_arith` expand to shorter proofs, so proofs that are already
  stored check faster too. Over the library: 760,000 to 430,000 kernel steps.
  - `holpy.macros.polynorm` brings linear and polynomial terms to normal form by merging sorted
    sums. A contradiction is found by adding the facts used and normalising once, instead of
    normalising after every fact. Facts the search did not use are no longer in the expansion.
  - `congruence` also works under binders, and the last pass of the compiler shortens equations
    under binders and instances of theorems.
  - A test keeps the theorems these macros cite free of z3 and `sorry`.
- **`compute`: checked computation on concrete values** (macro and pyproof). `by(compute)`
  proves a closed claim by evaluating it: exact rational arithmetic, `if`, bounded
  quantifiers (`all(... for i in range(5))`), sums over a range, datatypes and any function
  with defining equations. The kernel expands the step to primitive steps, so nothing is
  evaluated on trust, unlike `real_eval` and `nat_eval`. A false claim is reported with the
  values where it fails; a theory adds evaluation rules with the attribute `compute_row`.
  `holpy.macros.compute.max_steps(n)` limits the work.
- **A gap reached only through automation is reported** (pyproof). A theorem whose automated
  step cites an unproved theorem of the same module is now `conditional`; before, only
  theorems named in the proof counted.
- **Proofs for the quotient rules of `real`** (library): `real_divide_1`, `real_divide_eq`,
  `real_divide_add`, `real_divide_add_same` and `real_divide_mult` had none. New theorems:
  `real.real_neg_divide`, `nat.all_less_0`, `nat.all_between_one`,
  `nat.all_between_join`, `sums.nsum_less_0` and `sums.sum_less_0`.
- **`from_` for the constant `from`** (pyproof). A HolPy constant whose name is a Python
  keyword is written with a trailing underscore, as PEP 8 suggests: `real_sums(f, l, from_(0))`.
  The "not a constant" error suggests that spelling.
- **Ratio test, series comparison and `0 < 1` as certified HOL Light imports** (library).
  `real_series_ratio`, `real_series_comparison` and `real_summable_comparison` are now proved
  in pyproof from HOL Light's statements, which are imported as they stand
  (`REAL_SERIES_RATIO`, `REAL_SERIES_COMPARISON`, `REAL_SUMMABLE_COMPARISON`, as `_conj`
  companions). `real.real_lt_01` imports `REAL_LT_01`. 247 statements are certified.

### Changed

- **HOL Light certificates run in native code** when `HOLLIGHT_NATIVE=1` is set
  (`holpy.certificates.native`): re-checking all of them takes about 3 minutes instead of 15,
  after a one-time compile of about 5 minutes. CI on pull requests uses it; a release is still
  checked from HOL Light's sources.
- **A constant or type can be declared only once** (kernel). An overloaded constant such as `+`
  has one instance per type; a theory could declare or define an instance a second time, for
  example real `+` by `x + y = 0`, which contradicts its axioms. A second declaration of a type
  was accepted too. Both are now refused. No theory in the library did this.
- **Library proof sources for more theories** (scripts). `scripts/prove_library_gaps.py` lists
  one pyproof module per theory, 26 theories now. A module can declare the helper theorems it
  adds in its own `NEW` list, and the script writes their statements into the theory file
  before it compiles the proofs, so one run adds and proves a helper. `--theory THEORY ...`
  limits a run to the named theories.
- **Five theorems about inverses no longer use an oracle** (library). `real_mul_linv_uniq`,
  `real_lt_inv`, `real_inv_1` and `real_inv_mul` had z3 steps and `real_div_1` a `real_norm`
  step; all are now proved in pyproof.
- **`transcendentals` now comes after `realseries`** (library). It imports `realseries`, and
  `realintegral` imports it; `realanalysis` and `realderivative` no longer import it. The 165
  statements about exp, sin, cos, log, pi, roots and real powers that sat in `realanalysis` (3),
  `realderivative` (124) and `realseries` (38) moved into it unchanged, with their proofs, at its end. `has_real_derivative_exp` (no proof yet) sits right after the
  definition of `exp`, and `has_real_derivative_sin/cos` right after that of `sin`. So
  the transcendental functions can be proved with derivatives and series, as HOL Light's
  `transc.ml` does, and the theory holds their definitions, derivatives and identities together.
- **Stored pyproof proofs in `floor` and `realintegral` refreshed** (library). They had been
  stored by an older pyproof compiler, so `scripts/prove_library_gaps.py` rewrote them on every
  run. A second run now changes nothing.
- **Checking proofs takes about a fifth less time**, with identical results. Reading a
  statement no longer runs one parser step per operator priority (`holpy.syntax.lalr_driver`,
  same tables and errors as Lark's loop), rewriting skips rules whose head cannot match, and
  types are shared instead of copied when a substitution changes nothing. The test suite runs
  in parallel with `pytest -n auto --dist loadfile` (`pytest-xdist`, a new dev dependency).
- **The library's proofs are stored in less than half the lines** (library). 121,775 to 56,890
  proof lines, and the theory files take 15 instead of 52 MB. No statement was changed. The
  pyproof sources were recompiled, and every other proof went through the compiler's last pass
  with the new `scripts/shorten_proofs.py`, which also works on theories outside the library
  (`--dir`). It keeps a shorter proof only if the kernel checks it and its expansion to
  primitive rules (`holpy.proofs.expand(..., Level.PRIMITIVE)`) is printed, read back and
  checked without any macro that is not an oracle. Theory files are written with one proof line
  per text line, also by `prove_library_gaps.py`, `check_theory(rewrite=True)` and `JSONTheory`.

### Fixed

- **`auto` no longer answers from another theory** (`holpy/logic/auto.py`). `auto.solve` and
  `auto.norm` remembered what they found for a term in one table for the whole process. The
  answer depends on the theory in force, since a rule applies only where its theorem exists:
  `real_inverse 2` becomes `1 / 2` in `transcendentals` and stays as it is in `real`. After a
  switch of theory `auto` could give the answer of the earlier one, which is a wrong normal
  form, or a proof that cites a theorem the theory in force does not have. What `auto`
  remembers now belongs to one theory, and is dropped when that theory gains an item or a
  procedure is registered. Replaying the library gives the same result in the same time.
- **A theory folder named in `HOLPY_THEORY_PATH` after the first load is found**
  (`holpy/logic/basic.py`). The loader read its list of theories once, so a later change of
  the variable in a running program had no effect on it. It now reads the list again when the
  search path differs from the one it used; `basic.ensure_metadata` is the new entry point.
- **Tests no longer depend on the order they run in.** The two faults above showed only as
  tests that passed or failed by what ran before them in the same process: an interval test
  after a pyproof division test, and a theory path test after any test that loads a theory.
  A third was in the tests themselves. The theory in force and the parsing context are global,
  so a test module that set neither started from what the module before it left behind. A
  fixture in the new `conftest.py` starts every test module as a new process does, with no
  theory and an empty context. Inside the Lean test file one test left another theory in
  force; every test of that class now starts in its theory. Checked by running all tests
  reversed, shuffled test by test and shuffled file by file, and each test file alone in
  plain, reversed and shuffled order.
- **Twelve false interval rules are corrected and proved, and the integral prover no longer
  derives false bounds from them** (library, `holpy/integral/inequality.py`). The rules were
  stored without proof and failed at boundary values, so `get_bounds_proof` returned false
  theorems such as `x ∈ (1, 2) ⊢ 0 * x ∈ (0, 0)`. The corrected premises are
  - `c > 0` for `mult_interval_pos_pos_lopen_ropen`, `mult_interval_pos_open`,
    `mult_interval_pos_lopen` and `mult_interval_pos_ropen`;
  - `¬(n = 0)` for `nat_power_interval_pos_open`, `nat_power_interval_pos_lopen`,
    `nat_power_interval_pos_ropen` and `nat_power_interval_neg_even_open`;
  - `p > 0` for `real_power_interval_pos_open`;
  - `a > 0` for `real_power_interval_neg_open`, `real_power_interval_neg_lopen` and
    `log_interval_open`.

  With a factor or exponent 0 the bounds are now closed (`0 * x ∈ [0, 0]`, `x ^ 0 ∈ [1, 1]`).
  `log x` and `x ^ p` with `p < 0` get no bounds on an interval that starts at 0, where they
  are unbounded. New rules: `real_interval_lopen_subset_closed`,
  `real_interval_ropen_subset_closed`, `mult_interval_nonneg_lopen_ropen`.
- **Six statements that were false or could not be proved are corrected** (library), and each
  corrected version is proved. The first five allowed a proof of `false`.
  - `sum_pos_lt` (`sums`): the strict element must be in the set, `∃x. x ∈ s ∧ 0 < f x`; it
    was `∃x. x ∈ s ⟶ 0 < f x`, which gave `0 < 0` for the empty set.
  - `finite_induct_delete` (`set`): likewise `∃x. x ∈ s1 ∧ (P (delete s1 x) ⟶ P s1)`.
  - `real_gt_neg_lt` (`real`): `x > y ⟷ ¬(x ≤ y)`, not `¬(x < y)`.
  - `acs_asn_sqrt_neg` (`transcendentals`): `acs x = pi - asn (sqrt (1 - x ^ 2))`; the `pi`
    was missing.
  - `real_log_convex_on` (`transcendentals`): the right side is `real_convex_on (log ∘ f) s`,
    not `real_log_convex_on (log ∘ f) s`.
  - `log_ge_zero` (`transcendentals`): new premise `0 < x`, since `log x` is unspecified for
    `x ≤ 0`.
- **17 wrong statements in the analysis theories are corrected** (library), 14 of them with a
  proof; they now agree with HOL Light where it has the same statement.
  - `real_integration_by_parts_simple_evalat`, `real_integral_substitution_simple_incr` and
    `real_integral_substitution_simple_decr` did not ask for continuity up to the end points.
    The integral code (`holpy/integral/proof.py`) could prove 0 = 1 with each of them, for
    example by parts on [0, 1] with u = 1 and v = x / x. By parts now also asks that
    `u x * real_derivative v x` is integrable, and the code proves the new premises.
  - `real_monotone_convergence_increasing`, `real_monotone_convergence_decreasing`,
    `real_beppo_levi_increasing`, `real_beppo_levi_decreasing`,
    `real_beppo_levi_monotone_convergence_increasing`,
    `real_beppo_levi_monotone_convergence_decreasing` and `real_series_dirichlet` had a
    boundedness premise about the wrong set (`{y. ∀k. y = ...}` for `{y. ∃k. y = ...}`), which
    is nearly always true. `real_summable_imp_real_sums_bounded` and
    `bounded_partial_real_sums` used the same set: true but empty statements, now the intended
    ones. The three `_increasing` statements have no proof; the `_decreasing` ones follow from
    them.
  - `real_abel_lemma` needs `r < r0`, `real_differentiable_on_sqrt_compose` a differentiable
    `f`, and `real_differentiable_bound` differentiability as a requirement.
    `real_measure_unions_le` and `real_measure_unions_le_image` conclude `≤`, not `=`.
- **Nine true statements are stored after the facts they follow from, and proved** (library).
  Each stood before the facts its proof needs, so it could not be proved where it was. The
  statements are unchanged. `eventually_imp_within` now follows `eventually_mono` (with
  `nontrivial_limit_within`, which cites it), `real_gt_mul` follows `real_lt_mul`,
  `real_ge_divide` follows `real_lt_inv`, `real_continuous_withinreal` follows
  `real_continuous_within_tendsto`, `real_continuous_attains_sup` follows
  `real_continuous_attains_inf`, and `has_real_integral_const` with the seven theorems that
  rest on it follows `real_fundamental_theorem_of_calculus`. `atn_sqrt_3`, `atn_inv_sqrt_3`
  and `pow_2_sqrt_abs_alt` follow `rpow_sqrt`; the last one moves from `real` to
  `transcendentals`, where the real power is defined.
- **`log_gt_zero` gets the premise `0 < x`** (library), like `log_ge_zero`, and is proved:
  `0 < x ⟶ (log x > 0 ⟷ x > 1)`. Without the premise it could not be proved, because `log x`
  is unspecified for `x ≤ 0`.

  Over the whole library, with all corrections above: ok 2,800 to 2,874, without proof 1,197
  to 1,160, `sorry` 8 to 4, failing 1 to 0.
- **Every proof expanded to primitive rules can be read back** (proofs). For about 40 library
  proofs the printed expansion could not be parsed: a variable name used at two types, or a
  type that would have to be printed on an operator symbol. Types are now printed where a proof
  line needs them.
- **The tutorial installs HolPy from the checkout that holds it** (docs, #191). Its first cell
  installed an old development branch, so the next cell failed in a clean environment (#173).
- **A release is blocked when no tests run** (workflows). The test jobs piped pytest into `tee`,
  which hid its exit code, so an empty test run could pass. pytest's exit code now decides, in
  the release and in CI on Linux. CI's check of the built wheel imported the checkout; it now
  imports the installed wheel.

### Known issues

- Measured on this release's branch (2026-12-25, Python 3.13): the test suite gives 1,529
  passed, 6 skipped and 59 xfailed, with no failures. Library replay of all
  4,038 theorem rows (`docs/library_check.tsv`) gives `ok` 2,874, `noproof` 1,160, `gaps`
  4 and `fail` 0.
- Of the 1,160 statements without a stored proof, 164 are certified imports (151 from HOL
  Light, 13 from Lean) and 289 are proof reconstruction rules of `smt`, `verit` and `sat`,
  not theorems. Most of the rest are in `integral` (132) and in the analysis theories from
  `realanalysis` to `realgamma` (374).
- `int` (181 statements) and `rat` are still declared types with no defining axioms. Their
  construction was planned for this release and has moved to a later one.
- The 4 theorems with a `sorry` are `realanalysis.reallim_within_le`, `smt.r003`, `smt.r004`
  and `verit.verit_round_lia_gcd`.
- pyproof's API may still change. The trusted oracle macros, the experimental
  `holpy.integral`, and geometry issue #18 from earlier releases still apply.

## [0.3.0] - 2026-12-17

This release makes the library more trustworthy and pyproof easier to write in. Loading a
theory now refuses definitions, recursive functions and inductive predicates that would
make it inconsistent; the kernel refuses a second statement under a theorem name; and the
statements HolPy takes from HOL Light carry certificates that HOL Light re-proves before
every release. 110 library theorems that had no proof, a `sorry` or a failing proof in
0.2.0 now have proofs that replay (among them the foundations `logic_base.trivial`, `someI`, `nat.not_le` and
`set.finite_recursion` that most other proofs rest on), and 111 more are certified HOL
Light imports. pyproof gains bindings as steps, the statement in the signature,
`by(arith)`, `by(nlinarith)`, a propositional `by(auto)`, numeric casts, and errors that
say where, what and why. It moved to `holpy.pyproof`. The only kernel changes are the
theorem-name rule (#132) and a distinct-step count in proof reports (#134).

### Added

- **`by(arith)` and hint terms** (pyproof). `by(arith)` proves real claims that need a
  little logic around arithmetic: claims that are iffs, negations, conjunctions or
  implications of comparisons (`(a == b) | (a < b) | (b < a)`,
  `(abs(x) <= b) == ((-b <= x) & (x <= b))`), case splits on `abs`, `max`, `min`,
  disequalities and disjunctive facts, defining equations `x == t` substituted into the
  other facts, quotients `p / q` with a denominator of known sign (`1 / a > 0` from
  `a > 0`, `x / y * y == x`) and `sqrt t` with `0 <= t` (`sqrt(x) * sqrt(x) == x`). Each
  case is closed by `real_linarith` on ring normal forms, with pairwise products of the
  facts where something is non-linear; every step is kernel-checked and no oracle is used.
  `by(auto)` tries it before `nlinarith`, and leaves claims with more `abs`/`max`/`min`
  terms than `linarith` splits on to it. A hint term, `by(nlinarith, x - y)`, adds the fact
  `0 <= (x - y) * (x - y)` (also for `arith` and `auto`), so `2*x*y <= x*x + y*y` and
  `x + 1/x >= 2` (hint `x - 1`) close in one line; a failure names the hints that were
  tried, and a failure without hints suggests one. Not yet handled: defining equations with
  fractional coefficients (`x == (b + c - a) / 2`) inside products.
- **`x if c else y` is the term `if c then x else y`** (pyproof). Python's conditional
  expression was refused; it now reads as HolPy's `IF`, with a numeral branch taking the
  other branch's type. Stored statements with an `if` term, such as
  `closed_real_segment_interval`, can be written as they read.
- **A named ∀ fact takes arguments, `h(a, b, x)`** (pyproof). As `L.lemma(a, b)` does for
  a library theorem, `h(a, b, x)` instantiates the fact `h: ∀a1 b1 c1. ...` at its leading
  binders, as a binding (`k = h(a, b, x)`), a reason (`by(h(a, b, x))`, `return h(...)`)
  or a partial instance. The premises left are found in scope. Before, a fact whose
  instance the claim does not fix completely (`x in s` from
  `∀a1 b1 c1. a1 ∈ s ⟶ b1 ∈ s ⟶ a1 ≤ c1 ⟶ c1 ≤ b1 ⟶ c1 ∈ s`) could not be used. A lemma
  instance that states the claim exactly, a ∀ claim included, is now accepted as it is.
- **An equation fact rewrites a plain claim, `by(e, h)`** (pyproof). With `e: a == n0` and
  `h: integer(n0)`, `assert integer(a), by(e, h)` holds: the cited equation rewrites the
  claim, in the direction that applies, until it is a cited fact or a fact in scope (or
  rewrites the cited fact into the claim). Before, an equation fact rewrote only inside a
  `==` link of a chain, and agents wrote `integer(n0) == integer(a) == integer(a)` to get
  there.
- **Facts match claims up to `~A` / `A ⟶ false` and eta** (pyproof). `~(x < y)` and
  `implies(x < y, False)` state the same (`negI`/`negE`), and so do `lambda b: f(b)` and
  `f` (`eta_conversion`); a fact in one form now proves a claim in the other, also inside a
  larger term, by kernel-checked conversions (`holpy/pyproof/defeq.py`), in `by(h)`,
  `k: P = h`, a step without reason and `by(P)`.
- **Numeric casts nat ⊂ int ⊂ real** (pyproof). A narrower value next to a wider one is
  cast up without being asked, at the leaves of the arithmetic: `x <= m - 1` with
  `x: real`, `m: nat` reads as `x <= of_nat m - 1` (real subtraction), and `f(n + 1)` with
  `f: Fn[real, real]` as `f (of_nat n + 1)`. `real(e)` and `int(e)` cast the whole value
  (`real(m - 1)` is `of_nat (m - 1)`, nat subtraction) and type a numeral (`real(0)` is
  `(0::real)`, which `real_of_nat_minus` needs). Casting down is never automatic, and
  `int(x)` of a real is an error asking for `floor`, `ceil` or `round`. A chain such as
  `x <= n == 2` (x real, n nat) is now cast instead of reported as a type mismatch.

- **The statement in the signature, and facts passed for hypotheses** (pyproof).
  `def f(x: real, y: real, *, h: x < y) -> x <= y:` states what `given(h=x < y)` and
  `show(x <= y)` state: parameters after `*` are named hypotheses, `->` is the conclusion.
  `h: x < y = auto` may spell out that a call can leave `h` out. A call of a theorem
  (another one of the module, or itself as an induction hypothesis) may pass a fact for a
  named hypothesis, `f(a, b, h=ab)`; that fact is then the one used. Left out, the
  hypothesis is searched among the facts in scope as before. The two failures are
  separate errors: a hypothesis that was not given and could not be found (with what was
  needed and the facts in scope), and a given fact that does not state the hypothesis
  (with both statements). Names from `given(h=...)` can be passed the same way, and
  `CompiledTheorem.hyps` lists them. `given`/`show` are unchanged.
- **111 more library statements are certified HOL Light imports** (real arithmetic,
  limits, series, continuity, derivatives, integrals and measure in `real`, `floor`,
  `metric`, `realanalysis`, `realderivative`, `realintegral`, `realseries`). Each is a
  statement other proofs cite that was stored without proof. 64 are HOL Light theorems as
  they stand; 47 chain their premises where HOL Light joins them with a conjunction, and
  get a `<name>_conj` import that is HOL Light's statement plus a stored proof of the
  chained form from it. `real_sgn_sqrt` is now the import `REAL_SGN_SQRT` instead of a
  proof with a `sorry`.
- **The HOL Light map covers nat arithmetic, numerals, sets and real analysis**: numerals
  are read as HOL Light writes them (`NUMERAL (BIT0 (BIT1 _0))`), `{x. P x}` as `{x | P x}`,
  and `real_closed_interval a b` as `real_interval[a,b]`. Every newly mapped constant has
  its HolPy definition checked in HOL Light. Statements about analysis are certified in a
  second HOL Light session that loads `Multivariate/realanalysis.ml` (about 15 minutes);
  certificates record that session as their `context`. `exp`, `sin`, `cos` and the other
  transcendental functions stay unmapped: HolPy defines them by power series, which no
  HOL Light theorem states in that form.
- **`by(nlinarith)` for non-linear real inequalities** (`holpy.pyproof.nonlinear`). As
  Lean's `nlinarith`: the facts and the negated claim, and `0 <= t*t` for each square
  written in them, are multiplied in pairs (`real_le_mul`, `real_lt_mul`), everything is
  multiplied out to `by(ring)`'s normal form, and `real_linarith` refutes. `power(x, 2) >= 0`,
  `x*y <= x*x + y*y`, `0 <= x, x <= y ⊢ x*x <= y*y` are one step. Kernel steps only; at most
  8 facts and squares are multiplied. `by(auto)` tries it last, for real claims or facts
  with a product. `by(linarith)` now also multiplies out products in its facts when the
  plain linear proof fails (`0 <= (x - y)*(x - y)` gives `2*x*y <= x*x + y*y`).
- **Simplex certificate search in `real_linarith`.** Above 16 facts, or when Fourier–Motzkin
  elimination exceeds its row bound, the Farkas certificate is found by an exact-fraction
  simplex (Bland's rule). The certificate is replayed in the kernel as before, so nothing
  new is trusted; it lets `by(linarith)`/`by(nlinarith)` handle many facts.
- **Propositional solver `taut` in `by(auto)`, and `by(auto, L.a, L.b)`**
  (`holpy.pyproof.taut`). A classical tableau over the facts in scope: iff, negation,
  case splits on disjunctions, implications and iffs, and ground equations substituted
  into literals, bounded at 256 branches. It builds kernel proofs from `logic_base` rules,
  so it is not trusted. `by(auto, L.a, L.b)` adds instances of the lemmas, found by
  matching their atoms against the claim and the facts (bounded), and names them in
  `uses`. `¬(A ⟶ B) ⟷ A ∧ ¬B` and `x ≤ y ⟷ x < y ∨ x = y` (with `L.real_lt_le`,
  `L.real_le_refl`) are now one line each.
- **Steps as bindings in pyproof** (`holpy.pyproof.bindings`). A step can be written the
  way a local variable is: `lt: x < y = L.real_lt_le(ne)` (name, statement, reason) is
  `assert x < y, by(L.real_lt_le, ne, name="lt")`. The statement may be left out when the
  lemma applied to the given facts determines it, `lt = L.real_lt_le(ne)`; if the facts
  leave part of it open, the error shows what the lemma concludes and asks for the
  statement. `return reason` proves the statement being shown (at the end of the theorem,
  of a `match` case, or of both branches of a final `if/else`). A lemma's arguments are
  values (they fill its variables) or facts (its premises); calls nest, as in
  `L.conjD1(L.real_lt_le(x < y))`. A name bound by the last step of an `if` block names
  the block's fact afterwards. Every form is read into the `assert` step it abbreviates:
  `assert P, by(...)` is unchanged and sources written for 0.2.0 compile as before.
- **`by(z3, facts...)` in pyproof** (`holpy.pyproof.z3_resolver`). Before, naming
  `by(z3)` always raised "not implemented". The step asks Z3 (10 s limit) and stores one
  `z3` line. It is an oracle: never used by `by(auto)`, listed in
  `CompiledTheorem.oracles` and `oracle_steps`, shown in the report under the trust group
  `oracle:z3` with its line, named in the verdict, and a problem for
  `python -m holpy.pyproof check --no-assumptions`. A false claim shows Z3's
  counterexample; without `z3-solver` the error says how to install it.
- **`mp_arith` multiplies through by a nonnegative factor** (plan token `P`,
  `holpy.macros.mp_arith.field.refute_products`). A real leaf with a product of two
  terms that are not numerals, such as `of_nat k * r ≤ of_nat k * s` from `r ≤ s`, is
  closed by multiplying the literals by the factors that are nonnegative by the linear
  facts (a cast `of_nat n` always is), then linear arithmetic. Kernel-expanded, no
  oracle. When no factor has a known sign the failure says so.
- **`by(mp_arith, facts...)` in pyproof** (`holpy.pyproof.mp_arith_resolver`), registered
  by default like `by(linarith)`. It stores one `mp_arith_plan` step, which the kernel
  replays and expands; it is not an oracle. The cited facts are tried alone first. If
  they do not suffice, the quantifier-free facts in scope that share a variable with the
  claim are added (the hypotheses of the enclosing `if`, `for` and `match` blocks, the
  `given` facts, earlier steps); those the step does not need are dropped again, and the
  ones it uses are listed in the theorem's `uses`. A library can add facts of its own
  kind by registering a resolver that calls `mp_arith_resolver.resolve(..., more=...)`.

- **Import certificates for HOL Light** (`holpy.certificates`, #135). A certificate
  records that HOL Light, at a pinned commit, proved the HOL Light reading of one HolPy
  statement; the package ships one hash per statement (`meta/hol_light_certificates.json`)
  and the constant map (`meta/hol_light_map.json`), and the trust report calls an import
  verified only while the hash still matches. The release workflow re-proves every
  certified import in HOL Light before building (#141, `external-checkers.yml`, also run in
  CI). `The` is now defined as `The P = Some P` in `logic_base` instead of being a constant
  with its own axiom, and seven library statements with a conjunction of premises in HOL
  Light get a `<name>_conj` import plus a stored proof of the chained form.
- **Rule induction for inductive predicates** (#129): a `def.pred` item also generates
  `<name>_rule_induct`, so `finite_induct` and similar no longer need a `sorry`.
- **pyproof reports what automation cites, by tactic** (`holpy.pyproof.basis`, #164): each
  tactic declares a basis of library theorems; the report lists every theorem a
  `by(linarith)` or `by(auto)` step cites through its macros and flags those outside the
  basis. Report only, nothing is refused.
- **A re-proof of a stored theorem compiles in place** (#161): a `@theorem` with the name
  and statement of a stored theorem is compiled in its theory cut off just before it, so
  automation cannot read ahead; `CompiledTheorem.reproves` names the theory.
- **Ordinary-variable instances in stored proofs**, `{n := m + 1}` (#131): the printer and
  parser now keep them, so such `substitution` steps re-check instead of failing.
- `holpy.logic.logic.subst_var` substitutes ordinary variables by name (#133).
- Proof reports count distinct steps next to the raw step count (`Distinct:` line,
  `distinct_steps` in JSON, #134).
- Library lemmas and macros that proofs needed (#130): `apply_theorem` up to beta, set
  lemmas for `image f {x. P x}`, strong and measure induction on `nat`, `m + 1` forms of
  the `nat` rules, the `real_ring` macro, `forall_elim_list`, and the notation
  `{f x for x. P x}`.

### Changed

- **Foundation theorems proved** (#145-#147, #150, #151, #154): `logic_base.trivial` (whose
  stored proof cited itself and failed, with 1,803 proofs citing it), `someI`, `some_the`,
  21 statements of `logic`/`logic_base`/`nat`, set and iterate facts (`member_delete`,
  `card_image_inj`, `iterate_insert_gen`, `set.finite_recursion`), five `real` facts, and
  the three `limits` sorries `has_limit_unique`, `has_limit_D2`, `has_limit_add`. Most are
  written in pyproof (`scripts/foundation_proofs.py`, `scripts/library_pyproofs/`) and
  stored as the kernel proofs pyproof compiles, re-checked in place.
- **A theorem name keeps one statement** (kernel, #132): `Theory.add_theorem` raises
  `TheoryException` when the name already holds a different statement, instead of
  replacing it silently. Registering the same statement again is still allowed.
- **17 more library theorems have stored proofs, written in pyproof** (PRs #169, #170,
  #172, #174, #175, #176, #177): `real_eqI_from_lt_gt`, the `floor` basics (`floor_unique`,
  `real_floor_eq`, `real_frac_eq_0`), four limit and continuity characterisations in
  `realanalysis`, `real_derivative_add`, three `realseries` statements about segments and
  convexity, four negligible-set facts and `real_fundamental_theorem_of_calculus_interior`
  in `realintegral`. Their sources are in `scripts/library_pyproofs/<theory>.py`;
  `prove_library_gaps.py` now also stores a complete proof that cites library theorems
  stored without proof (reported as conditional), but still refuses a proof with its own
  gap or oracle step.
- **`infsum` is defined** (PR #169): it was a constant with no defining axiom, and is now
  the limit of the partial sums over `s ∩ {0..n}`, at type `nat set ⇒ (nat ⇒ real) ⇒ real`.
  Three wrong statements are corrected: `sin_atn` now reads
  `sin (atn x) = x / sqrt (1 + x ^ 2)`, and `log_le_zero` / `log_lt_zero` gain the premise
  `0 < x`.

- **pyproof: a conditional fact is a reason.** With `ha` stating `A ⟶ C` and `A` cited or
  in scope, `c: C = ha` (or `return ha`, `by(ha, a)`) now closes `C`; before, only a fact
  equal to the claim or a ∀ fact with the claim as an instance did. A step
  `assert P, by(..., name="k")` at the end of an `if` block now hands `k` back like a
  binding does. `k = auto`, `k = L.lemma` and `k = by(...)` get an error that says to write
  the statement.
  `register_auto_solver` and `register_intro` are exported from `holpy.pyproof`.
- **pyproof documentation teaches bindings first.** The tutorial notebook, the README
  example, the syntax notes of `holpy.pyproof` and the order structures in
  `holpy/pyproof/orders.py` write steps as `name: statement = reason` and end proofs with
  `return`. `assert P, by(...)` is unchanged and documented as the explicit form of a
  step, for drawing attention to it. An error on a `return` step quotes the statement as
  written in `show(...)`.
- **pyproof error messages say where, what and why, without compiler internals.**
  `python -m holpy.pyproof check` prints the whole message of a failure (it printed only
  its first line, so "needed/given" details were lost). A failing `.check()` or
  `compile_source` no longer shows the compiler's own stack frames (set
  `HOLPY_PYPROOF_TRACEBACK=1` to keep them); the error is `holpy.pyproof.PyProofError`.
  Messages that were misleading or noisy now name the cause: `k = auto` / `k = by(...)`
  without a statement, a name bound inside an ended block, a misspelt fact, tactic or
  lemma (with the nearest of each), a lemma whose conclusion from the given facts is
  another statement (claim and result side by side), an unknown keyword of `by()`, a fact
  used where a value is expected, `**`, `//` and `%` (with the spelling to use), a
  constant missing from the theory, a proof that ends without its claim. Parser grammar
  dumps and the parser's stray "When parsing" print are gone; `by(auto)` lists each
  solver's reason without exception class names; `by(linarith)` lists the facts it was
  given; `by(ring)` shows both normal forms when the sides differ. Kernel rejections keep
  their exception names. A fact given to a lemma that does not use it (`by(L.lemma, h, g)`
  with only `h` a premise) is accepted with a `PyProofWarning` at its line, listed in
  `CompiledTheorem.warnings` and by `check`.
- **pyproof moved to its own package**, `holpy.pyproof` (was `holpy.logic.pyproof`):
  it is a front end that compiles to proofs, not part of the logic. Its tests moved
  to `holpy/pyproof/tests/` and the examples to `holpy.pyproof.example`. Only imports
  changed; no file under `holpy/kernel` or `holpy/logic` changed behaviour. The old
  import path still works through a shim that raises a `DeprecationWarning` and
  forwards `import`, submodules and `python -m holpy.logic.pyproof`; it will be
  removed in a later release.

### Deprecated

- `holpy.logic.pyproof`: use `holpy.pyproof`. The old path forwards with a
  `DeprecationWarning` and will be removed in 1.0.

### Fixed

- **Loading refuses items that would make a theory inconsistent** (item loading,
  `holpy/server/items.py`). A `def` may not mention itself or a type variable its type
  lacks (#126); `def.ind` equations must be primitive recursive (#127); `def.pred` rules
  must be positive (#128); and the distinctness axioms of a datatype rename the
  constructor arguments apart (#148), so `¬(Seq c1 c2 = Cond b c1 c2)` no longer stands
  for the weaker statement with shared arguments. Every bundled theory still loads.
- **The test suite no longer depends on test order or worker count** (#145, #160): the
  Z3 `der` proof step is reconstructed (`testRecSolveSet`), modules load their theory per
  test, `settings.unicode` is pinned for pyproof tests, and `levels.expand` prints in the
  theorem's context. `docs/test_baseline.txt` is empty.
- **`power(...)` under `/` in pyproof.** `power(x, 2) / y` failed with "cannot parse
  arithmetic": pyproof handed every `/` to HolPy's term parser as text, and that parser
  does not read the call `power(x, 2)`. pyproof now reads both operands itself and
  applies the type's division (`real_divide` on real), so any term may appear on either
  side. Divisions of numerals (`1/2`) are read as before. `x / 2` on nat now says that
  nat has no `/` instead of "Unable to unify real with nat".
- **`geometry.expr.Circle.__eq__` no longer raises on a non-Circle** (#17). `c == 3` or
  `c == None` raised `AttributeError`; it now returns `False`.
- **pyproof types terms from their context instead of crashing** (pyproof). A `lambda`
  argument of a polymorphic constant is typed after the arguments that fix its type
  (`image(lambda y: y + a, s)`, `tendsto_real(lambda b: ..., l, within(atreal(x), s))`), or
  from its body when nothing else does (`The(lambda y: y == x)`); before, these stopped
  with the kernel's `TermException: abstract_over: wrong type`. Numerals and polymorphic
  constants take the type their place expects: `a <= of_nat(m) - 1` with `a: real`,
  `f(of_nat(n) + 1)` with `f: Fn[real, real]`, a lemma argument (`L.lemma(a, b, 1)` fills
  a real variable with `(1::real)`; an argument of the wrong type is now an error naming
  both types instead of `InvalidDerivationException: substitution`), and `by(witness=t)`.
  Any kernel exception left while reading a term is reported as `file:line: cannot read
  ...` at the innermost expression.
- **`>=` and `>` match library statements without the author's help** (pyproof). pyproof
  keeps comparisons as `<=`/`<` (`a >= b` is `b <= a`, also when written
  `greater_eq(a, b)`), while some library statements use the constants `≥`/`>`. It now
  bridges the two itself with kernel-checked rewriting by `greater_eq_def`/`greater_def`
  (`holpy/pyproof/normal.py`): a cited library theorem is brought into the `<=` form, so
  `L.real_ge_add` applies to facts `0 <= x`; and a re-proof of a stored statement is
  compared in that form and its theorem converted back to the stored statement, so
  `real_summable_comparison` can be stated with `i >= N` or `N <= i`.

- **Re-proof errors say how the statements differ** (pyproof). "the theory already has a
  theorem of this name with another statement" now prints the statement the proof states,
  the stored one and where they first differ, with a hint for the differences pyproof's
  syntax causes (`>=` is read as a flipped `<=`, so write `greater_eq(a, b)`; `IF(c, x, y)`
  for an `if` term; numerals read as nat). When the proof's statement does not even read,
  the error says so and gives the reason, which the old message hid. Citing
  `L.name` inside the re-proof of `name` points at `L.name_def` when `name` is also a
  definition, and so does a reason `name(...)` inside a theorem named like a constant.
- **`else:` holding an `if` is an `if/else`** (pyproof). Python's AST has the same shape
  for `elif B:` and `else:` with a nested `if B:`; pyproof took both for `elif` and
  refused a nested `if/else` in the `else` branch as a three-way `elif`. The column tells
  them apart now. A real three-way `elif` says to nest the third case.
- **pyproof's syntax table documents what works but was undocumented** (pyproof docs):
  `Set[T]` and nested `Fn` annotations, `greater_eq(a, b)` for stored `≥` statements,
  `IF(c, x, y)`, `The(lambda x: ...)`, `nat_interval(m, n)` for `{m..n}`, set-builder
  sets, `L.c_def` for a definition's equation, nested `choose`, the one-fact rule of
  `witness=`, nested `if` blocks versus `if A and B`, how numerals get their type, and what
  rewrites what (equation facts only in chain links, nothing under binders, one lemma per
  `by`). Proof agents had to find each of these in the source.

- **`by(auto)` and `by(ring)` on powers with a numeral exponent.** `by(auto)` failed on
  `power(x, 2) == x * x` with "Cannot solve x ^ 2 = x ^ 2": the normaliser of
  `auto.solve` brought both sides to the same term, but no procedure closed an equation
  by reflexivity; `auto.solve` now does. `by(ring)` (nat and real) treated `x ^ 2` as an
  atom unrelated to `x * x`; it now writes `x ^ k` for a numeral `k <= 32` as a product
  by the defining equations of `^` before normalising, so `power(n + 1, 2) == n*n + 2*n + 1`
  closes on nat too. Both build primitive kernel steps. `by(auto)` now also refuses an
  `auto.solve` proof that rests on a trusted evaluating macro (`nat_eval`, used by the nat
  normaliser for numerals) and goes on to the next solver, so no new trust enters.

- **Z3 no longer drops a goal it cannot read without saying so** (#32).
  `z3wrapper.solve` raises `Z3Exception` naming the term when the conclusion cannot be
  translated (unless the hypotheses alone are contradictory), instead of returning a
  silent `False`. Hypotheses that cannot be translated are still left out (sound) and
  are now listed through the new `dropped` argument of `solve`/`solve_core`, in the `z3`
  macro's failure message and in `by(z3)` errors. `paraverifier` no longer reports a
  subgoal as verified when Z3 is not installed; it raises.
- **A stored `z3` line is no longer accepted unchecked when Z3 is missing.** The `z3`
  macro printed "Warning: Z3 is not installed" and returned the claim as a theorem; it
  now raises `Z3Exception`. (`z3wrapper.check_z3 = False` still skips the check on
  purpose.)

### Known issues

- Measured on this release's branch (2026-12-17, Python 3.11): the test suite gives 1397
  passed, 2 skipped and 59 xfailed, with no failures. Library replay of all 3,847 theorem
  rows (`docs/library_check.tsv`) gives `ok` 2193, `gaps` 60, `noproof` 1557 and `fail`
  37.
- `int` (181 statements) and `rat` are declared types with no defining axioms; their
  construction is planned for 0.4.0. The `smt`, `verit` and `sat` theories hold proof
  reconstruction rule schemas, not proved theorems.
- Statements in analysis still stored without proof include `exp`/`sin`/`cos` facts in
  `transcendentals` (which comes before the derivative theories) and the 8 `gamma`
  statements.
- pyproof's API may still change. The trusted oracle macros, the experimental
  `holpy.integral`, and geometry issue #18 from earlier releases still apply.

## [0.2.0] - 2026-12-15

The main addition is `holpy.logic.pyproof`, a proof language written as plain
Python. Its proofs compile to ordinary HolPy proofs that the unchanged kernel
checks, and every step that the kernel does not check (a `sorry`, an axiom, an
import from another prover, an oracle) is listed in the report, grouped by
source. No file under `holpy/kernel` changed in this release.

### Added

- **pyproof, a plain-Python proof language** (`holpy.logic.pyproof`, PRs #79-#87,
  #90-#93, #95-#120). A proof is a Python function decorated with `@theorem`
  whose source is read with `ast` and never executed. Hypotheses are `given(...)`,
  the goal is `show(...)`, and each step is `assert claim, by(reason)`. The
  result is a `ProofTerm`, exported to the normal linear proof format and checked
  by `theory.check_proof`. Errors are reported as `file:line` with the failing
  step or chain link named, and a keep-going mode continues past a failed step.
  The package docstring holds a syntax table. PRs #110-#120 reached `main`
  together with the tutorial through PR #124.
  - Steps: library lemmas cited as `L.name` with premises found among the facts
    in scope, bounded premise discharge (facts, ∀/⟶ instances, side-condition
    lemmas), rewriting in both directions with conditional equations, mixed
    `==`/`<=`/`<` chains with one reason per link and a transitivity registry,
    `if`/`elif`/`else` case splits, `for` blocks for ∀ (including `range(n)`),
    ∃ introduction (`by(witness=t)`) and elimination (`choose`), `all`/`any`
    generators, lambdas and functions as values, and `match` as case analysis on
    a datatype (`nat`, `list`, `ereal`).
  - Induction: structural induction by `match` with a self-call, strong
    induction with `decreasing(measure)`, and `by(induct(x))` /
    `by(induct(L.rule, x))` (PRs #103-#106).
  - Automation, all expanded to kernel steps: `by(auto)` dispatches through a
    solver registry (simp, propositional `auto.solve`, ring, linarith, an
    instance solver for quantified facts) and records which solver closed each
    step; `by(linarith)` on `nat` and `real` including `abs`, `max`, `min` and
    nat subtraction; `by(ring)` on `real` with numeral coefficients (PRs #102,
    #107, #112, #118). A premise that is a nat or real comparison not among the
    facts is proved by linear arithmetic from the comparisons in scope, and the
    facts it used are recorded (PR #94).
  - Types and structures: `TypeVar`, `Pred[T]`, `Fn[T, U]`; sorts (classes with
    shapes such as `Mat[n, n]`, operator stubs, invariants cited with `inv(...)`,
    closure lemmas and inheritance); structure classes with axioms, inheritance,
    concrete and derived instances (`of=`), and generic theorems specialised at
    an instance; an order library (`Preorder`, `PartialOrder`, `TotalOrder`)
    (PRs #97-#101); sets (`Set[T]`, `in`, comprehensions, `| & - <=`) and set
    aggregates (PR #95).
  - Analysis notation: `eventually(...)` for sequences, and `limit`, `sup`, `inf`
    read as registered relations (`has_limit`, `has_sup`, `has_inf` on `real`),
    never as values (PRs #113, #117).
  - Definitions and modules: `@definition`, recursive definitions by `match`
    saved as `fun` items (PR #115), `compile_module(...).save(dir)` writing a
    HolPy theory file, `recheck_theory(name)`, and `source_of` / `item_of` with a
    `source` provenance field on saved items (ignored by the kernel).
  - Trust reporting: `report(module)` lists each theorem as proved, conditional,
    unproved or axiom, with what it rests on. Gaps have kinds: `by(sorry)` (a
    proof is owed), a statement with body `...` (unproved), `by(axiom)` (a whole
    statement with no proof intended, PR #120), and named imports from another
    prover such as `by(hol_light("NAME"))` (PR #119). Library theorems a proof
    rests on that have no proof or an oracle proof are listed per source (PR
    #114), using the new table `holpy/library/meta/imports.json` of library
    statements taken from HOL Light.
  - Size: size statistics in the module report (PR #102), `compare_sizes`
    against stored library proofs (PR #107), a size optimiser that can be
    switched off (PR #108), and the smallest stored proof as the default
    objective (PR #111).
  - `python -m holpy.logic.pyproof check <module>` for CI: exits non-zero when an
    item does not compile, a step fails, or (unless `--allow-unproved`) a theorem
    has a gap; `--no-assumptions` also fails on unproved library dependencies.
- **Tutorial** `docs/tutorial/pyproof.ipynb` (PR #89): from a three-step
  propositional proof through case splits, chains, quantifiers, induction, sets,
  structures and sorts to Cauchy-Schwarz on vectors and the max-plus lemma
  `xsol_greatest`. A test runs its cells and compares them with the stored
  outputs.
- **`mp_arith`**, a decision procedure for linear arithmetic over definitions
  (PR #94): it derives a rewrite table from the stored datatype and function
  definitions (and from equations marked `mp_arith_row`), splits on
  constructors, disjunctions, `IF`, `max`/`min` and disequalities, clears
  positive denominators, and closes each branch with a Farkas certificate. The
  macros `mp_arith`, `mp_arith_plan` (replays a saved plan without searching)
  and `real_linarith_cert` (replays given Farkas multipliers) are level 1: they
  expand to kernel steps and nothing is trusted. Failures are reported as
  counterexample, possible counterexample, budget, too large or out of fragment.
- `scripts/prove_library_gaps.py`, which builds library proofs from preceding
  theorems, checks them as the loader does and stores them.

### Changed

- **Library proofs** (PR #94): 22 theorems in `logic` and `real` that had no
  proof, a `sorry` or a single `z3` step now have kernel-checked proofs from
  earlier theorems (among them `de_morgan_thm1`, `real_le_add2`, `real_le_max`,
  `real_min_le`); the max/min lemmas now rest only on the order facts of `real`.
- The eight ordered-field axioms of `real` (`real_add_assoc`, `real_add_comm`,
  `real_add_lid`, `real_add_linv`, `real_mult_assoc`, `real_le_refl`,
  `real_le_antisym`, `real_le_total`) are stored without a proof, like the other
  axioms imported from HOL Light's construction of the reals. Their stored proof
  was a single `z3` step, so the library reported them as proved with an oracle
  (PR #94).
- `sympy` and `z3` are imported on first use (PR #116). Loading a theory no
  longer pulls in sympy, mpmath and z3, which saves about 40 MB and 0.2 s for a
  proof that uses none of them. `holpy.prover.z3wrapper.z3` is now a lazy module
  proxy; `z3_loaded` still says whether z3 is installed.
- `first_order_match` matches a schematic head applied to repeated arguments,
  such as `?f ?x ?x`, argument by argument (PR #97).

### Fixed

- `semiring_norm` no longer rejects the second distributivity law of the same
  operations (PR #102).

### Known issues

- Measured on `main` at `1c651a8` (2026-12-15, Python 3.13): the test suite gives
  1 failed, 1115 passed, 1 skipped and 59 xfailed; the failure is the baseline
  entry `proofrec_test.py::ProofrecTest::testRecSolveSet`, and
  `compare_test_baseline.py` exits 0. Library replay of all 3,763 theorem rows
  (`docs/library_check.tsv`) gives `ok` 2053, `gaps` 78, `noproof` 1584 and
  `fail` 48; a fresh run differs only in the Z3-brittle `set.nat_finite`.
- pyproof is new and its API may change. Not supported yet: three-way `elif`,
  oracle steps (`by(z3)` raises an error), and a script that checks the
  `by(hol_light(...))` imports against HOL Light; imports are listed per source
  but never counted as proved.
- The other known issues of 0.1.0 below still apply: the trusted oracle
  macros, the experimental `holpy.integral`, `Level.PRIMITIVE` on
  self-citing proofs, and geometry issues #17 and #18.

## [0.1.0] - 2026-11-13

First alpha release. The public API may change before 1.0.

### Added

- PyPI packaging for `holpy` 0.1.0: hatchling build, Python `>=3.10`, core
  dependencies `lark>=1.1`, `sympy>=1.9` and `z3-solver>=4.12`, and a wheel that
  ships `holpy/library/*.json` and excludes the test packages.
- GitHub Actions CI (`.github/workflows/ci.yml`) with lint, pytest on Python
  3.10–3.13, a Windows/macOS matrix job and a wheel build/install smoke test (PR #24);
  the library job at both ends of the supported Z3 range is PR #39.
  `scripts/compare_test_baseline.py` and `docs/test_baseline.txt` fail CI when a
  test that is not a recorded baseline failure fails or errors.
- Theory search path: `holpy.theory_path()`, `holpy.add_theory_path()` and
  `holpy.find_theory()`, exported from `holpy` (PR #15). `HOLPY_THEORY_PATH`
  adds directories searched before the bundled library; `HOLPY_USER_DIR`
  overrides the user data root; `HOLPY_LIBRARY_DIR` still selects a writable
  library checkout. The first file with a theory name wins, shadowing is
  logged once, and adding a path clears the loader caches.
- `holpy.proofs` with `Level`, `ProofContext`, `expand`, `condense`,
  `level_of`, `oracles`, `expand_theory` and `condense_theory` (PR #47; `PRIMITIVE` in PR #50).
  `MACRO` drops `th` where checking does not need it; `ANNOTATED` fills in
  missing `th`; `PRIMITIVE` replaces every non-oracle macro line by a
  `subproof` line holding its expansion, keeping the original rule, arguments
  and `prevs` in `expanded_from` (`expand`), copies the proof at `condense`,
  and is returned by `level_of` when no expandable macro line remains and every
  line has a statement. The `*_theory` functions set `proof_level` and support
  `steps="keep"|"drop"`.
- A canonical theory JSON writer, `holpy.proofs.dumps_theory` and
  `write_theory` (PR #27), and the macro contract test in
  `holpy/macros/tests/macros_contract_test.py`: every non-oracle macro expands,
  every oracle has level 0, argument signatures round-trip, and the expansion
  graph is acyclic (PR #48).
- `scripts/check_library.py` and its checked-in baseline
  `docs/library_check.tsv`: replay every stored certificate in a fresh process
  per theory, report `ok`/`fail`/`gaps`/`noproof`, bound each Z3 call
  (`--z3-timeout`, default 60 s), compare TSVs, and allow the Z3-brittle
  theorems in `scripts/z3_brittle.txt` (PR #62 parses each proof once and
  defaults `--jobs` to one less than the CPU count). `scripts/bench_kernel.py`
  times the kernel checking phase on its own (PR #61). The compiled lark
  grammars are cached in `holpy._paths.cache_dir()`, which follows
  `HOLPY_USER_DIR` (PR #65).
- Z3 triage material under `docs/triage/` and `docs/z3.md`.
- New expandable macros from PR #2: `induct`, `real_linarith`, `nat_linarith`,
  `exI_list`, `conj_intro`, `conj_elim`, `contr`, `cases`, `semiring_norm`,
  `transfer`. `holpy.data.real` loads `interval_arith` lazily (PR #14, #51).

### Fixed

- Kernel issue #3 (PR #54): `Term.occurs_var` treats a schematic variable as
  occurring in itself, so `forall_intr` and `abstraction` cannot quantify over
  a schematic variable that is free in the hypotheses. Kernel issue #5 (PR
  #55): `Theory.checked_extend` rejects and does not register a proof whose
  result does not prove the stated theorem.
- Kernel issue #4 (PR #56): the `substitution` primitive rule rejects an open
  or ill-typed value with `InvalidDerivationException`, which `check_proof`
  raises as `CheckProofException`; the reproduction in
  `holpy/kernel/tests/soundness_test.py` now raises instead of deriving an
  unsound equality. `Term.subst` itself still substitutes its values unchecked,
  as its docstring says, for non-kernel callers that do not need those
  guarantees.
- Kernel issue #6 (PR #59): `check_proof` validates the constants and types of
  primitive-rule arguments against the theory, and a final-theorem guard
  validates the final statement's constants, so the Issue #6 reproduction in
  `holpy/kernel/tests/soundness_test.py` raises `CheckProofException`. Statements
  taken from `theorem` lines and from macro evaluation are trusted per line; the
  final theorem is checked once at the end.
- Checker exception hygiene (PR #74): a bad primitive-rule call raises
  `CheckProofException` instead of `AttributeError`, and an ill-typed
  `forall_elim` argument is reported as `InvalidDerivationException`; a
  `TypeError` raised inside a rule is no longer swallowed.
- `rewr_conv` rejects ill-typed bare-variable matches instead of attempting an
  invalid substitution (PR #37), `implies`/`all` matching no longer raises
  `MatchException` in the prime and gcd proofs, and `intros` moves the binders
  of nested existentials into the antecedent with `exE` (PR #40).
- `apply_theorem`/`apply_theorem_for` proof arguments now print and parse their
  type instantiation, and 16 stored library proof lines were restored to the
  round-tripping form (PR #45). This also makes the conclusion-only type
  variable proofs in `card`, `iterate`, `products`, `set` and `sums` check.
- The printer parenthesises `of_nat 0`, `of_nat 1` and negative zero, so the
  affected library statements print back to the stored text (PR #71), and
  `parse_proof` scopes a subproof's variable declarations to that subproof (PR
  #70).
- `Monomial.__le__` returns a real `bool` (PR #25), and imperative
  `ArrayElt.convert_hol` and `Field.convert_hol` convert their subexpressions
  through the methods (PR #60).
- Z3 5.x compatibility: proof generation is no longer enabled globally with
  `z3.set_param(proof=True)`; `solve_and_proof` uses a private
  `z3.Context(proof=True)`, and `z3wrapper.solve` no longer generates proofs.
  `Suc x` is translated to `x + 1`. The `z3-solver` upper bound was removed and
  CI checks 5.3.2.0 and the newest release (see `docs/z3.md`). Code that relied
  on the global setting must use `solve_and_proof`.

### Changed

- The distribution is now the single `holpy.*` package. The old top-level web IDE
  (`app`), `smt`, `sat` and `holsmt` packages and their Flask dependencies are
  no longer part of the tree and are not importable. Z3 proof reconstruction
  (`holpy/prover/proofrec.py`) and the SAT solver (`holpy/prover/sat.py`) remain.
- `holpy.integral` is explicitly experimental in 0.1.0 (see `README.md`).
- `simplex_macro`, `integer_simplex` and `real_eq_comparison` now expand and
  have level `None` instead of being trusted level-0 oracles (PR #74).
- Theory lookup is path-based: `basic.load_metadata` scans the theory search
  path, `basic.user_file` returns the first matching file (or today's default
  path when the name is not found), and a rewrite writes back to the file that
  was read. A theory that is shadowed by an earlier directory logs one warning.
- A proof line without a `th` key now means "no stated theorem" rather than
  raising `KeyError` (`holpy/syntax/parser.py`).
- CI splits the Windows and macOS jobs and skips the macOS job while GitHub
  reports an Actions or macOS incident; superseded runs are cancelled (PR #72).

### Known issues

- Library replay (`scripts/check_library.py --jobs 1`, all 3,763 theorem rows)
  on `main` at `880edb89` (measured 2026-11-13, Python 3.14.4) gives `ok` 2047, `gaps` 81, `noproof` 1587 and `fail`
  48. `ok` means the stored proof replays in this kernel, not that the library
  is verified: 1,587 of the 3,763 theorems have no stored proof at all and are
  therefore not verified, 48 fail to replay, and `gaps` rows check but contain
  `sorry`. The checked-in `docs/library_check.tsv` (ok 1988, fail 107)
  predates several fixes.
- The test suite on `main` at `880edb89` (measured 2026-11-13, Python 3.14.4) gives 1 failed,
  790 passed, 1 skipped and 59 xfailed. The failure is
  `proofrec_test.py::ProofrecTest::testRecSolveSet` (`NotImplementedError`),
  the only entry in `docs/test_baseline.txt`; `compare_test_baseline.py` exits 0.
- Z3 answers are not deterministic for a few theorems: `set.nat_finite` and
  `realderivative.lhospital` can change status with the Z3 version, platform or
  process, and are listed in `scripts/z3_brittle.txt` (see `docs/z3.md`).
- **Trusted components.** Z3 and `holpy.integral` use numerical or trusted
  components. Eleven level-0 macros are oracles, not expanded to kernel
  inferences (`holpy.proofs.levels.ORACLES`): `const_inequality`,
  `int_const_ineq`, `int_eval`, `nat_eval`, `real_compare`, `real_const_eq`,
  `real_const_ineq`, `real_eval`, `real_norm`, `sympy` and `z3`.
  `const_inequality` in particular is an unverified floating-point oracle with
  no error bound: it compares values from `eval_hol_expr`, which falls back to
  `real_approx_eval` (`int`/`float` arithmetic) when exact evaluation fails.
  `holpy.integral` decides inequalities through those numerical paths and calls
  `sympy` directly.
- `holpy.integral` is experimental in 0.1.0: its tests mark 58 tests
  `@unittest.expectedFailure`, and its API may change.
- `Level.PRIMITIVE` needs each stored proof to print back; `nat_MAX` and
  `div_le` fail before expansion because a stored line cites itself.
- Open geometry issues #17 and #18 (`holpy/geometry/expr.py`): `Circle.__eq__`
  reads `other.center` before its `isinstance` check, and `Fact.__init__`
  ignores `tail` (always `False`).

[Unreleased]: https://github.com/AlexdeRuijter/holpy/compare/v0.5.1...HEAD
[0.5.1]: https://github.com/AlexdeRuijter/holpy/compare/v0.5.0...v0.5.1
[0.5.0]: https://github.com/AlexdeRuijter/holpy/compare/v0.4.0...v0.5.0
[0.4.0]: https://github.com/AlexdeRuijter/holpy/compare/v0.3.0...v0.4.0
[0.3.0]: https://github.com/AlexdeRuijter/holpy/compare/v0.2.0...v0.3.0
[0.2.0]: https://github.com/AlexdeRuijter/holpy/compare/v0.1.0...v0.2.0
[0.1.0]: https://github.com/AlexdeRuijter/holpy/releases/tag/v0.1.0
