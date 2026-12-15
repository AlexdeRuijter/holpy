"""``by(z3)``: hand a step to the SMT solver Z3 (an oracle).

The step is stored as one ``z3`` macro line whose claim the kernel does not re-derive: a
replay asks Z3 again.  It is therefore an oracle: ``by(auto)`` never uses it, it must be
named in the source, and every theorem that uses it lists ``z3`` in
``CompiledTheorem.oracles``, in the module report and in the trust verdict.

Z3 (``pip install z3-solver``) is imported lazily: nothing here imports it until a ``by(z3)``
step is compiled; without it that step fails with a :class:`PyProofError` that says so.

Facts: the facts named in ``by(z3, h1, h2)``, or else every fact in scope.  Facts that
Z3 cannot read (sets of sets, higher-order terms, ...) are left out of the query; if the
step then fails, or the claim itself cannot be read, the error lists what was left out.
"""

from __future__ import annotations

import ast

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Implies, Term
from holpy.pyproof.errors import PyProofError
from holpy.pyproof.registries import register_resolver

#: Time Z3 may take for one ``by(z3)`` step, in milliseconds (``None``: no limit).
TIMEOUT_MS: int | None = 10_000

INSTALL_HINT = ("by(z3) needs the Z3 solver (package z3-solver), which is not installed; "
                "install it with `pip install z3-solver`")


def z3_available() -> bool:
    """Whether the ``z3`` module can be imported (without importing it)."""
    from holpy.prover import z3wrapper
    return z3wrapper.z3_loaded


def _query(goal: Term) -> tuple[str, str, list[tuple[str, Term, str]]]:
    """Ask Z3 whether ``goal`` is valid: ``"unsat"`` means proved; otherwise the answer
    (``sat``/``unknown``) and a model or Z3's reason.  Also the parts of the goal Z3
    could not read, which were left out of the query."""
    from holpy.prover import z3wrapper
    z3 = z3wrapper.z3
    s = z3.Solver()
    if TIMEOUT_MS is not None:
        s.set("timeout", TIMEOUT_MS)
    dropped: list[tuple[str, Term, str]] = []
    s = z3wrapper.solve_core(s, goal, dropped=dropped)
    res = str(s.check())
    if res == "sat":
        return res, str(s.model()), dropped
    if res == "unknown":
        return res, s.reason_unknown(), dropped
    return res, "", dropped


@register_resolver("z3", oracle=True)
def _resolve_z3(c, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                facts: list[ProofTerm]) -> ProofTerm:
    """``by(z3, facts...)``: the claim follows from the facts by Z3 (oracle step)."""
    where = c.loc(st) if hasattr(c, "loc") else f"line {st.lineno}"
    if not z3_available():
        raise PyProofError(f"{where}: {INSTALL_HINT}")
    used = list(cited or facts)
    goal = Implies(*([f.prop for f in used] + [claim]))
    try:
        res, detail, dropped = _query(goal)
    except Exception as err:  # z3 raised on the query itself
        raise PyProofError(f"{where}: by(z3) could not pose `{ast.unparse(st.test)}` to Z3: "
                           f"{type(err).__name__} {err}") from None
    if res != "unsat":
        shown = "\n".join(f"    - {f.prop}" for f in used) or "    (none)"
        left = "".join(f"\n  left out ({role} Z3 cannot read): {u}: {err}"
                       for role, u, err in dropped)
        if any(role == "conclusion" for role, _, _ in dropped):
            what = "Z3 cannot read the claim"
        else:
            what = {"sat": "Z3 found a counterexample: ",
                    "unknown": "Z3 gave up: "}[res] + detail
        raise PyProofError(f"{where}: by(z3) did not prove `{ast.unparse(st.test)}`: "
                           f"{what}{left}\n  facts given to Z3:\n{shown}")
    return ProofTerm("z3", args=claim, prevs=used)


__all__ = ["INSTALL_HINT", "TIMEOUT_MS", "z3_available"]
