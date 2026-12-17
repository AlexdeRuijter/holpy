"""Matching up to two equivalences an author should never have to spell out.

``~A`` and ``A ⟶ false`` state the same (``negI``/``negE``), and ``λx. f x`` is ``f``
(``eta_conversion``). The library stores some statements in one form and pyproof writes
the other, so a fact and a claim that differ only in these forms are matched: both are
brought to one form (``A ⟶ false``, eta-short) by kernel-checked conversions, and the
fact is converted into the claim.
"""

from __future__ import annotations

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Implies, Term, false
from holpy.logic import logic
from holpy.logic.conv import Conv, ConvException, every_conv, rewr_conv, top_conv, try_conv


class neg_unfold_conv(Conv):
    """``~A = (A ⟶ false)``, from ``negE`` and ``negI``."""

    def get_proof_term(self, t: Term) -> ProofTerm:
        if not t.is_not():
            raise ConvException("neg_unfold_conv")
        A = t.arg
        imp = Implies(A, false)
        to = logic.apply_theorem("negE", ProofTerm.assume(t)).implies_intr(t)  # ~A ⟶ (A ⟶ false)
        fro = logic.apply_theorem("negI", ProofTerm.assume(imp)).implies_intr(imp)
        return logic.apply_theorem("iffI", to, fro)


def _has(t: Term, pred) -> bool:  # type: ignore[no-untyped-def]
    if pred(t):
        return True
    if t.is_comb():
        return _has(t.fun, pred) or _has(t.arg, pred)
    if t.is_abs():
        return _has(t.body, pred)
    return False


def normal_eq(t: Term) -> ProofTerm | None:
    """``|- t = t'`` with ``t'`` in the common form, or None if ``t`` already is."""
    if not _has(t, lambda u: u.is_not() or u.is_abs()):
        return None
    cv = every_conv(top_conv(try_conv(neg_unfold_conv())),
                    top_conv(try_conv(rewr_conv("eta_conversion"))))
    try:
        eq = cv.get_proof_term(t)
    except Exception:
        return None
    return None if eq.prop.rhs == t else eq


def convert(f: ProofTerm, claim: Term) -> ProofTerm | None:
    """The fact ``f`` as a proof of ``claim``, when the two state the same up to ``~A`` /
    ``A ⟶ false`` and eta; else None."""
    ef, ec = normal_eq(f.prop), normal_eq(claim)
    if ef is None and ec is None:
        return None
    nf = ef.prop.rhs if ef is not None else f.prop
    nc = ec.prop.rhs if ec is not None else claim
    if nf != nc:
        return None
    g = ef.equal_elim(f) if ef is not None else f
    return ec.symmetric().equal_elim(g) if ec is not None else g
