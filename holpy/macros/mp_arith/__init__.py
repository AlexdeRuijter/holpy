"""``mp_arith``: decision procedure for scalar max-plus arithmetic.

Phase 1 (this package today) is the search alone, run on a Python shadow of
the HOL terms, with no proof terms: :mod:`holpy.macros.mp_arith.shadow`
converts terms and derives the rewrite table from the theory's stored
datatype and function definitions, and :mod:`holpy.macros.mp_arith.search`
splits, simplifies and closes the real leaves with exact Fourier-Motzkin
elimination, returning a replayable plan (splits and Farkas multipliers)
or a counterexample. The kernel-checked macro is phase 2.
"""
