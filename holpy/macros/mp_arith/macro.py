"""The ``mp_arith`` and ``mp_arith_plan`` macros.

``mp_arith goal``
    Decide a scalar goal over a datatype such as ``ereal`` from the previous
    facts.  The search runs first on the Python shadow, where a failure is
    cheap and comes with a diagnosis; then the kernel engine builds the proof
    term.

``mp_arith_plan plan, goal``
    The same proof with the search already done: ``plan`` is the string a
    successful ``mp_arith`` produced (see :func:`prove` and
    :func:`mp_arith_step`).  It starts with ``auto-generated``: it is the
    record of a search, not something to read for insight or to write by
    hand.  This is the form to save in a theory file.

Both are level 1: the kernel expands them to primitive steps, theorems and
the linear-arithmetic replay.  Their ``eval`` only runs the shadow search.

A failure is a :class:`MpArithFailure` with one of these kinds:

``counterexample``
    The goal is false; the message gives values that falsify it.  With
    opaque atoms (``A i j``, ``mu n A``, non-linear subterms) the values
    falsify the goal only as far as the procedure sees it, since it knows
    nothing about them; the kind is then ``possible_counterexample``.
``budget``
    More arithmetic leaves than the budget.  The message gives the number
    the search needed when it finished.
``too_large``
    Fourier-Motzkin elimination grew above its row limit on one leaf.
``out_of_fragment``
    The goal uses ``∃``, an inner ``∀``, a ``λ``, or a function applied to
    arguments none of its defining equations matches (a symbolic exponent).
"""

from __future__ import annotations

from contextlib import contextmanager
from dataclasses import dataclass
from typing import List, Optional, Tuple

from holpy.kernel import theory
from holpy.kernel.macro import Macro
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Term
from holpy.kernel.theory import register_macro
from holpy.kernel.thm import Thm
from holpy.macros.mp_arith import kernel as K
from holpy.macros.mp_arith.search import Result, decide, goal_from_sequent
from holpy.macros.mp_arith.shadow import OutOfFragment, Table

PLAN_PREFIX = "auto-generated " + K.PLAN_VERSION + ":"


@dataclass
class Settings:
    """User settings of ``mp_arith``.

    Attributes
    ----------
    budget : int
        Most arithmetic leaves one call may close.  Each leaf is one Farkas
        refutation replayed in the kernel.
    search_limit : int
        Leaves after which the shadow search itself gives up, so that a
        budget failure can still report how many leaves were needed.
    time_limit : float
        Seconds after which the shadow search gives up.
    exact_count_limit : int
        On a budget failure the kernel run is finished without a budget to
        report the exact number of leaves, unless the shadow search needed
        more leaves than this (the report is then its estimate).
    """

    budget: int = 64
    search_limit: int = 20000
    time_limit: float = 20.0
    exact_count_limit: int = 1000


settings = Settings()


@contextmanager
def budget(n: int):
    """Run a block with another leaf budget: ``with mp_arith.budget(512): ...``."""
    old = settings.budget
    settings.budget = n
    try:
        yield
    finally:
        settings.budget = old


class MpArithFailure(Exception):
    """``mp_arith`` did not prove its goal.

    Attributes
    ----------
    kind : str
        ``counterexample``, ``possible_counterexample``, ``budget``,
        ``too_large`` or ``out_of_fragment``.
    counterexample : dict or None
        Constructor choices and rational values falsifying the goal.
    leaves_needed : int or None
        For ``budget``: leaves of the finished search.
    """

    def __init__(self, kind: str, message: str, counterexample=None, leaves_needed=None):
        super().__init__("mp_arith [%s]: %s" % (kind, message))
        self.kind = kind
        self.counterexample = counterexample
        self.leaves_needed = leaves_needed


_table_cache: dict = {}


def table_for_theory() -> Table:
    """The table derived from the current theory (cached until the theory grows)."""
    thy = theory.thy
    key = (id(thy), len(thy.data["theorems"]))
    tab = _table_cache.get("tab")
    if tab is None or _table_cache.get("key") != key:
        tab = Table.from_theory(thy)
        _table_cache["tab"], _table_cache["key"] = tab, key
    return tab


def _show_cex(cex: dict) -> str:
    parts = ["%s = %s" % (k, v) for k, v in cex.get("assignment", {}).items()]
    return ", ".join(parts) if parts else "(no variables)"


def search(goal: Term, props: List[Term], table: Table, name: str = "goal") -> Result:
    """Run the shadow search; raise :class:`MpArithFailure` unless it finds a plan."""
    try:
        g = goal_from_sequent(name, props, goal, table)
    except OutOfFragment as e:
        raise MpArithFailure("out_of_fragment", "the goal contains %s" % e)
    res = decide(g, table, budget=settings.search_limit, time_limit=settings.time_limit)
    if res.status == "proved":
        return res
    if res.status in ("counterexample", "possible_counterexample"):
        msg = "the goal fails for " + _show_cex(res.counterexample)
        if res.status == "possible_counterexample":
            msg += " (the procedure knows nothing about the opaque terms"
            msg += "; " + res.reason + ")" if res.reason else ")"
        raise MpArithFailure(res.status, msg, counterexample=res.counterexample)
    if res.status == "budget":
        raise MpArithFailure("budget", "the search stopped after %d leaves (%s)" % (res.stats.leaves, res.reason))
    raise MpArithFailure(res.status, res.reason)


def prove(goal: Term, pts: List[ProofTerm], *, plan: Optional[str] = None,
          budget: Optional[int] = None) -> Tuple[ProofTerm, str]:
    """Build the proof term of ``goal`` from the facts.

    Parameters
    ----------
    goal : Term
        The statement; outer ``∀`` are allowed.
    pts : list of ProofTerm
        Facts in scope.
    plan : str, optional
        A saved plan.  With it no search is done.
    budget : int, optional
        Leaf budget for this call; ``settings.budget`` otherwise.

    Returns
    -------
    (ProofTerm, str)
        The expanded proof and its plan.
    """
    table = table_for_theory()
    pts = list(pts)
    if plan is not None:
        if not plan.startswith(PLAN_PREFIX):
            raise K.PlanMismatch("mp_arith: plan does not start with %r" % PLAN_PREFIX)
        eng = K.Engine(table, plan=plan[len(PLAN_PREFIX):].split())
        return K.prove_goal(eng, goal, pts), plan
    limit = settings.budget if budget is None else budget
    doubt = None
    try:
        res = search(goal, [pt.prop for pt in pts], table)
    except MpArithFailure as e:
        # The search treats a product or a quotient of two terms as an unknown.  Where that
        # is all that stops it, the kernel engine has the last word: it can clear
        # denominators that are positive terms.  If it fails too, the search's diagnosis stands.
        if e.kind != "possible_counterexample" or "non-linear" not in str(e):
            raise
        res, doubt = None, e
    eng = K.Engine(table, budget=limit)
    try:
        pt = K.prove_goal(eng, goal, pts)
    except K.BudgetExceeded:
        if res is None:
            raise MpArithFailure("budget", "more than %d leaves. Raise the budget "
                                 "(mp_arith.settings.budget, or budget=...) to accept it" % limit)
        needed, how = res.stats.leaves, "about %d" % res.stats.leaves
        if res.stats.leaves <= settings.exact_count_limit:
            # finish the kernel run once without a budget, to report the exact number
            full = K.Engine(table)
            K.prove_goal(full, goal, pts)
            needed, how = full.leaves, str(full.leaves)
        raise MpArithFailure(
            "budget", "more than %d leaves; the goal needs %s. Raise the budget "
            "(mp_arith.settings.budget, or budget=...) to accept it" % (limit, how),
            leaves_needed=needed)
    except K.NoProof as e:
        if doubt is not None:
            if eng.notes:  # say why the division or product step did not help
                doubt = MpArithFailure(doubt.kind, str(doubt).split(": ", 1)[-1] + "; " + eng.notes[-1],
                                       counterexample=getattr(doubt, "counterexample", None))
            raise doubt
        raise MpArithFailure(
            "out_of_fragment", "the search closes this goal with facts the kernel engine does not "
            "use (nat arithmetic beyond comparing numerals): " + str(e))
    return pt, PLAN_PREFIX + " " + " ".join(eng.log)


def mp_arith_step(goal: Term, pts: List[ProofTerm], *, budget: Optional[int] = None) -> ProofTerm:
    """One ``mp_arith_plan`` proof step for ``goal``: search now, save the plan."""
    pt, plan = prove(goal, pts, budget=budget)
    return ProofTerm("mp_arith_plan", (plan, goal), list(pts), th=pt.th)


def _eval(goal: Term, prevs: List[Thm]) -> Thm:
    try:
        search(goal, [th.prop for th in prevs], table_for_theory())
    except MpArithFailure as e:
        if e.kind != "possible_counterexample" or "non-linear" not in str(e):
            raise
        prove(goal, [ProofTerm.sorry(th) for th in prevs])  # the kernel engine decides
    return Thm(goal, *(th.hyps for th in prevs))


@register_macro("mp_arith")
class MpArithMacro(Macro):
    """``mp_arith goal``: search, then prove in the kernel."""

    def __init__(self) -> None:
        self.level = 1
        self.sig = Term
        self.limit = None

    def eval(self, goal: Term, prevs) -> Thm:
        return _eval(goal, list(prevs))

    def get_proof_term(self, goal: Term, pts) -> ProofTerm:
        return prove(goal, list(pts))[0]


@register_macro("mp_arith_plan")
class MpArithPlanMacro(Macro):
    """``mp_arith_plan plan, goal``: replay a saved, auto-generated plan."""

    def __init__(self) -> None:
        self.level = 1
        self.sig = Tuple[str, Term]
        self.limit = None

    def eval(self, args, prevs) -> Thm:
        _, goal = args
        return _eval(goal, list(prevs))

    def get_proof_term(self, args, pts) -> ProofTerm:
        plan, goal = args
        return prove(goal, list(pts), plan=plan)[0]
