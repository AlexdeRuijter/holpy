"""``by(compute)``: prove a claim about concrete values by evaluating it.

The claim has no free variables (or only ones whose value does not matter) and evaluates to
true with the defining equations in the theory, including the ``@definition`` items of the
module: exact rational arithmetic, ``if``, bounded ``for ... in range(n)``, ``max`` and
the sums ``sum {i. i < n} f``.  The step is stored as one ``compute`` line; the kernel expands it
to primitive steps (:mod:`holpy.macros.compute`), so it is not an oracle::

    @theorem(theory="real")
    def squares_below_five():
        show(all(i * i <= 16 for i in range(5)))
        assert all(i * i <= 16 for i in range(5)), by(compute)

``by(auto)`` does not try it, since evaluating a claim can take long: name it.
"""

from __future__ import annotations

import ast

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Term
from holpy.macros.compute import ComputeFailure, compute_step
from holpy.pyproof.errors import PyProofError
from holpy.pyproof.registries import register_resolver


@register_resolver("compute")
def _resolve_compute(c: object, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                     facts: list[ProofTerm]) -> ProofTerm:
    """``by(compute)``: evaluate the claim in the kernel."""
    where = c.loc(st) if hasattr(c, "loc") else f"line {st.lineno}"  # type: ignore[attr-defined]
    if cited:
        raise PyProofError(f"{where}: by(compute) takes no facts: it evaluates the claim with "
                           "the definitions of the theory. Rewrite with the fact in a step before")
    try:
        return compute_step(claim)
    except ComputeFailure as err:
        raise PyProofError(f"{where}: cannot show `{ast.unparse(st.test)}`\n  {err}") from None


__all__ = ["_resolve_compute"]
