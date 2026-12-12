"""Errors and results of the plain-Python proof front end."""

from __future__ import annotations

from dataclasses import dataclass, field

from holpy.kernel import theory
from holpy.kernel.proof import ItemID, Proof
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.kernel.term import (Term)
from holpy.kernel.thm import Thm


class PyProofError(Exception):
    """A step of a plain-Python proof failed; the message explains how."""


@dataclass
class Gap:
    """A failed step that was kept as a gap in keep-going mode."""
    lineno: int
    claim: Term
    message: str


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
    oracles : set of str
        Names of oracle resolvers used; empty when the kernel checks everything.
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

    @property
    def conditional(self) -> bool:
        """True when the result depends on unproven gaps."""
        return bool(self.gaps)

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
