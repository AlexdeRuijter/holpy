"""Errors and results of the plain-Python proof front end."""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Any, Iterable

from holpy.kernel import theory
from holpy.kernel.proof import ItemID, Proof
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.kernel.term import Term, Var
from holpy.kernel.thm import Thm


class PyProofError(Exception):
    """A step of a plain-Python proof failed; the message explains how."""

    #: The step cannot be repaired by searching further (its reason states something else).
    final = False


class PyProofWarning(UserWarning):
    """A proof that is accepted but likely contains a slip (for example a fact given to a
    lemma that does not use it)."""


PyProofError.__module__ = "holpy.pyproof"
PyProofWarning.__module__ = "holpy.pyproof"  # how a traceback names it: where users import it

_LOCATION = re.compile(r"^\S+:\d+: ")
_FAILED_ON = re.compile(r"^by\(\w+\) failed on `[^`]*`: ")


def cause(err: BaseException) -> str:
    """Why a solver or tactic failed, for a line inside another error's message, which
    already says where: the solver's own reason without a repeated location. An
    exception of Python itself (``KeyError``...) is an unexpected failure, so its kind is
    kept; HolPy's own exceptions are known ways for a solver to fail, so only the reason
    is shown."""
    msg = str(err).strip()
    if isinstance(err, PyProofError):
        return _FAILED_ON.sub("", _LOCATION.sub("", msg))
    if type(err).__module__ == "builtins" or not msg:
        return f"{type(err).__name__}: {msg}".rstrip(": ")
    return msg


@dataclass
class Gap:
    """A failed step that was kept as a gap in keep-going mode."""
    lineno: int
    claim: Term
    message: str
    kind: str = "failed"  # "failed" (keep-going), "sorry", "import" (by(hol_light(...))), "axiom", "unproved" or "stated" (compile_module(only=...))
    #: for kind "import": the source, the name there, file, commit, ``verified`` and the
    #: (empty) certificate; see :mod:`holpy.pyproof.imports`
    info: dict[str, Any] = field(default_factory=dict)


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
    oracle_steps : list of (line, oracle)
        Each step an oracle decided (``by(z3)``), with its source line.
    uses : list of str
        Premises the search discharged, and with which fact or side-condition lemma.
    reproves : str
        For a re-proof of a stored library theorem (same name and statement): the theory
        file that stores it. Such a proof is compiled in that file cut off just before the
        theorem, and is stored back there rather than exported in a new theory.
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
    oracle_steps: list[tuple[int, str]] = field(default_factory=list)  # (line, oracle)
    #: per resolver step, the library theorems its proof cites that the source does not
    #: name, by tactic, and those outside the tactic's declared basis (basis.StepCites)
    automation: list[Any] = field(default_factory=list)
    reproves: str = ""
    #: named hypotheses (``given(h=...)`` or ``*, h: P`` in the signature), over ``params``:
    #: a call of the theorem may pass a fact for one by keyword, ``thm(u, v, h=fact)``
    hyps: dict[str, Term] = field(default_factory=dict)
    #: (line, message) of each warning: accepted, but likely a slip (see PyProofWarning)
    warnings: list[tuple[int, str]] = field(default_factory=list)

    @property
    def is_axiom(self) -> bool:
        """True for a statement declared with ``by(axiom)``: no proof is intended."""
        return bool(self.gaps) and all(g.kind == "axiom" for g in self.gaps)

    @property
    def is_stated(self) -> bool:
        """True when the theorem has a proof that this run did not compile
        (``compile_module(only=...)``)."""
        return any(g.kind == "stated" for g in self.gaps)

    @property
    def conditional(self) -> bool:
        """True when the result depends on unproven gaps or on a conditional theorem. An
        axiom is not conditional (nothing is owed); it has its own status, and so has a
        theorem that this run takes as stated."""
        return (bool(self.gaps) and not self.is_axiom and not self.is_stated) \
            or bool(self.rests_on)

    def rests_by_source(self) -> dict[str, list[dict[str, Any]]]:
        """What this result rests on, grouped by source: its own gaps and the library
        statements it cites (see :mod:`holpy.pyproof.trust`)."""
        from holpy.pyproof.trust import groups_of
        return groups_of(self.gaps, self.assumptions(), self.oracle_steps)

    @property
    def status(self) -> str:
        """``"proved"``, ``"conditional"`` (gaps or conditional dependencies),
        ``"unproved"`` (a statement without proof), ``"axiom"`` (declared, no proof) or
        ``"stated"`` (its proof was left out of this run)."""
        if self.is_axiom:
            return "axiom"
        if self.is_stated:
            return "stated"
        if any(g.kind == "unproved" for g in self.gaps):
            return "unproved"
        return "conditional" if self.conditional else "proved"

    def assumptions(self, exclude: Iterable[str] = ()) -> tuple[Any, ...]:
        """Library theorems this proof rests on that the library does not fully prove
        (stored without a proof, with a ``sorry``, or with an oracle step), through
        everything the kernel applies when it checks the proof, macros expanded, and
        through the stored proofs of those theorems. ``exclude`` leaves out theorems of the
        module being compiled, which carry their own status. Empty for a self-contained
        proof. See :mod:`holpy.pyproof.inherited`."""
        from holpy.pyproof.inherited import inherited_of
        rpt = ProofReport()
        try:
            self.check(rpt)
        except Exception:  # a proof the kernel rejects has nothing to report here
            return ()
        return inherited_of(rpt.th_names, exclude=exclude)

    def export(self) -> Proof:
        """Export the proof term to HolPy's linear proof format."""
        return self.pt.export(prefix=ItemID(0), subproof=False)

    def check(self, rpt: ProofReport | None = None) -> Thm:
        """Check with the kernel; gaps are allowed only in conditional results.

        ``rpt`` (a :class:`ProofReport`) records which macros were *evaluated* (trusted
        at level 1) rather than expanded to primitive steps; for proofs from this front
        end ``rpt.macros_eval`` should be empty.
        """
        return theory.check_proof(self.export(), rpt, no_gaps=not (
            self.conditional or self.is_axiom or self.is_stated))
