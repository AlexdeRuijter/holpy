"""Errors and results of the plain-Python proof front end."""

from __future__ import annotations

from dataclasses import dataclass, field

from holpy.kernel import theory
from holpy.kernel.proof import ItemID, Proof
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.kernel.term import Term, Var
from holpy.kernel.thm import Thm


class PyProofError(Exception):
    """A step of a plain-Python proof failed; the message explains how."""


@dataclass
class Gap:
    """A failed step that was kept as a gap in keep-going mode."""
    lineno: int
    claim: Term
    message: str
    kind: str = "failed"  # "failed" (keep-going), "sorry" (by(sorry)) or "unproved" (statement only)


@dataclass
class CompiledTheorem:
    """Result of compiling a plain-Python proof.

    Attributes
    ----------
    name : str
        Function name.
    prop : Term
        The statement, built from ``given`` and ``show``.
    pt : ProofTerm
        Proof term of ``prop`` (contains ``sorry`` nodes iff there are gaps).
    steps : int
        Number of source-level steps (``assert`` statements).
    gaps : list of Gap
        Failed steps (keep-going mode only).
    params : list of Var
        The statement's parameters, in order (to cite the theorem as a lemma).
    cites : list of str
        Theorems of the same module this one cites.
    rests_on : list of str
        Cited theorems that are themselves conditional or unproved.
    oracles : set of str
        Names of oracle resolvers used; empty when the kernel checks everything.
    auto_steps : list of (line, solver)
        The solver that closed each ``by(auto)`` step.
    uses : list of str
        Premises the search discharged, and with which fact or side-condition lemma.
    """
    name: str
    prop: Term
    pt: ProofTerm
    steps: int
    gaps: list[Gap] = field(default_factory=list)
    oracles: set[str] = field(default_factory=set)
    uses: list[str] = field(default_factory=list)
    params: list[Var] = field(default_factory=list)
    cites: list[str] = field(default_factory=list)
    rests_on: list[str] = field(default_factory=list)
    auto_steps: list[tuple[int, str]] = field(default_factory=list)  # (line, solver) of by(auto)

    @property
    def conditional(self) -> bool:
        """True when the result depends on unproven gaps or on a conditional theorem."""
        return bool(self.gaps) or bool(self.rests_on)

    @property
    def status(self) -> str:
        """``"proved"``, ``"conditional"`` (gaps or conditional dependencies) or
        ``"unproved"`` (a statement without proof)."""
        if any(g.kind == "unproved" for g in self.gaps):
            return "unproved"
        return "conditional" if self.conditional else "proved"

    def export(self) -> Proof:
        """Export the proof term to HolPy's linear proof format."""
        return self.pt.export(prefix=ItemID(0), subproof=False)

    def check(self, rpt: ProofReport | None = None) -> Thm:
        """Check with the kernel; gaps are allowed only in conditional results.

        ``rpt`` (a :class:`ProofReport`) records which macros were *evaluated* (trusted
        at level 1) rather than expanded to primitive steps; for proofs from this front
        end ``rpt.macros_eval`` should be empty.
        """
        return theory.check_proof(self.export(), rpt, no_gaps=not self.conditional)
