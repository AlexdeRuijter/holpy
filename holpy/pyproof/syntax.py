"""Names that exist only so proof sources import and lint cleanly; never executed."""

from __future__ import annotations

from typing import Any, Callable


ORACLES = {"z3"}


class _Lemmas:
    """Lazy namespace: ``L.disjE`` is just the lemma name (the source is never run)."""

    def __getattr__(self, name: str) -> str:
        return name


L = _Lemmas()
lemmas = L


def _stub(name: str) -> Callable[..., Any]:
    def f(*args: Any, **kwargs: Any) -> Any:
        raise RuntimeError(f"{name}(...) is proof syntax, not executable Python")
    f.__name__ = name
    return f

given = _stub("given")
show = _stub("show")
by = _stub("by")
implies = _stub("implies")


class _TypeForm:
    """``Pred[T]`` and ``Fn[T, U]`` in annotations; never evaluated by the compiler."""

    def __init__(self, name: str):
        self.name = name

    def __getitem__(self, item: Any) -> Any:
        return self


#: ``Pred[T]`` is ``T ⇒ bool``; ``Fn[T, U, V]`` is ``T ⇒ U ⇒ V``.
Pred = _TypeForm("Pred")
Fn = _TypeForm("Fn")
choose = _stub("choose")
chain = _stub("chain")  # `chain((a <= b, r1), (... == c, r2))`: a calculation, each step with its reason

auto = _stub("auto")  # `by(auto)`: the elementary solvers; a name only for editors/linters
linarith = _stub("linarith")  # `by(linarith, facts...)`: linear arithmetic on nat or real
nlinarith = _stub("nlinarith")  # `by(nlinarith, facts...)`: linarith with products of facts (real)
arith = _stub("arith")  # `by(arith, facts..., hints...)`: real arithmetic with case splits, quotients, roots
ring = _stub("ring")  # `by(ring)`: equations of nat or real by normalisation
mp_arith = _stub("mp_arith")  # `by(mp_arith, facts...)`: case split on constructors + real arithmetic
blast = _stub("blast")  # `by(blast)`: quantifiers, sets and arithmetic by a kernel-checked search
compute = _stub("compute")  # `by(compute)`: evaluate a claim about concrete values
simp = _stub("simp")  # `by(simp)`: the registered unfolding equivalences

inv = _stub("inv")  # `by(inv(xs))`: the invariant facts of a sorted value

induct = _stub("induct")  # `by(induct(x))`, `by(induct(L.rule, x))`: apply an induction rule
decreasing = _stub("decreasing")  # `decreasing(m(args))`: strong induction on a nat measure
axiom = _stub("axiom")  # `by(axiom)`: the whole statement is an axiom, no proof intended
sorry = _stub("sorry")  # `by(sorry)`: a deliberate gap; the theorem becomes conditional
limit = _stub("limit")  # `limit(u(n) for n in nat) == l`: a registered relation, never a value
eventually = _stub("eventually")  # `eventually(P(n) for n in nat)`: ∃N. ∀n. N ≤ n ⟶ P n
