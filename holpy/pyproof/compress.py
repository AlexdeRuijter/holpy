"""Fewer stored lines: replace parts of a finished proof by macro lines.

:func:`compress` works on the proof as it would be stored, one line per proved sequent. For
each line it tries a few rewrites that derive the same sequent from lines further down,

* an equational derivation (``reflexive``, ``symmetric``, ``transitive``, ``combination``,
  ``beta_conv``, ``equal_elim`` and rewriting with proved equations) as one ``congruence``;
* rewriting with a library theorem as one ``rewrite_fact``;
* a run of ``implies_intr`` and ``forall_intr`` as one ``intros``;
* using a proved ``∀``/``⟶`` statement as one ``apply_fact``;
* arithmetic by contradiction as arithmetic that proves the claim itself, without the facts
  it does not need,

and keeps a rewrite when the proof gets shorter by it: when more lines are no longer used than
are added. Lines that other parts of the proof use stay, so a rewrite that only repeats shared
work is not taken. Every new line is built by its macro, which must give the same sequent, and
the kernel checks the result; the pass is untrusted.
"""

from __future__ import annotations

from typing import Callable, Iterator

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import false
from holpy.kernel.thm import primitive_deriv

#: Rules that ``congruence`` replaces.
_EQUATIONAL = ("reflexive", "symmetric", "transitive", "combination", "beta_conv",
               "abstraction")
#: Rules that rewrite a fact (their last premise) with equations (the others).
_REWRITES = ("equal_elim", "rewrite_fact_with_prev")
_ARITH = ("real_linarith", "nat_linarith", "int_linarith", "rat_linarith")
_LEAVES = ("atom", "sorry", "variable")


def _applied(p: ProofTerm) -> str | None:
    """The theorem a line applies, if it is a theorem application."""
    if p.rule == "apply_theorem":
        return p.args
    if p.rule == "apply_theorem_for":
        return p.args[0]
    return None


def _key(p: ProofTerm) -> tuple:
    """The sequent of a line. Equal theorems may list their hypotheses in another order, and
    then differ in hash, so a theorem itself is not a usable key."""
    return frozenset(p.th.hyps), p.th.prop


class _Graph:
    """A proof with one node per sequent (:func:`_key`), and how often each is used."""

    def __init__(self, root: ProofTerm) -> None:
        self.node: dict = {}  # sequent -> the proof term whose rule and arguments prove it
        self.prevs: dict = {}  # sequent -> sequents of the premises
        self.uses: dict = {}  # sequent -> number of premises (of lines in use) it is
        self.root = _key(root)
        # Premises first: of two proofs of one sequent, one inside the other, the inner one
        # is kept (keeping the outer one would make a line depend on itself).
        lines: dict = {}
        visited: set[int] = set()
        todo = [(root, False)]
        while todo:
            p, ready = todo.pop()
            if ready:
                lines.setdefault(_key(p), p)
            elif id(p) not in visited:
                visited.add(id(p))
                todo.append((p, True))
                todo += [(q, False) for q in p.prevs]
        self.given = len(visited)  # how many proof terms there were
        self.uses[self.root] = 1
        keys = [self.root]
        while keys:
            k = keys.pop()
            if k in self.node:
                continue
            self.node[k] = lines[k]
            self.prevs[k] = [_key(q) for q in lines[k].prevs]
            for q in self.prevs[k]:
                self.uses[q] = self.uses.get(q, 0) + 1
                keys.append(q)

    def acquire(self, p: ProofTerm) -> None:
        """Enter the new line ``p`` and what it needs, where missing."""
        todo = [p]
        while todo:
            p = todo.pop()
            if _key(p) in self.node:
                continue
            self.node[_key(p)] = p
            self.uses.setdefault(_key(p), 0)
            self.prevs[_key(p)] = [_key(q) for q in p.prevs]
            for q in p.prevs:
                self.uses[_key(q)] = self.uses.get(_key(q), 0) + 1
                todo.append(q)

    def release(self, th) -> None:
        """One use of ``th`` less; a line without uses goes, and its uses with it."""
        todo = [th]
        while todo:
            th = todo.pop()
            self.uses[th] -= 1
            if self.uses[th] == 0:
                del self.node[th], self.uses[th]
                todo += self.prevs.pop(th)

    def premises(self, p: ProofTerm) -> list[ProofTerm]:
        """The current lines of the premises of the line ``p`` (``p.prevs`` may hold older
        proofs of the same sequents)."""
        return [self.node[q] for q in self.prevs[_key(p)]]

    def replace(self, new: ProofTerm, even: bool = False) -> bool:
        """Derive ``new.th`` by the line ``new`` if that makes the proof shorter (or, with
        ``even``, not longer)."""
        th = _key(new)
        old, old_prevs, before = self.node[th], self.prevs[th], len(self.node)
        saved = dict(self.node), dict(self.prevs), dict(self.uses)
        self.node[th], self.prevs[th] = new, [_key(q) for q in new.prevs]
        for q in new.prevs:
            self.acquire(q)
            self.uses[_key(q)] += 1
        for q in old_prevs:
            self.release(q)
        if len(self.node) < before + even:
            return True
        self.node, self.prevs, self.uses = saved
        assert self.node[th] is old
        return False

    def build(self) -> ProofTerm:
        done: dict = {}
        todo = [(self.root, False)]
        while todo:
            th, ready = todo.pop()
            if th in done:
                continue
            p = self.node[th]
            if not ready:
                todo.append((th, True))
                todo += [(q, False) for q in self.prevs[th]]
                continue
            prevs = [done[q] for q in self.prevs[th]]
            if p.rule in _LEAVES or all(a is b for a, b in zip(prevs, p.prevs)):
                done[th] = p
            elif p.rule in primitive_deriv:
                done[th] = ProofTerm(p.rule, p.args, prevs)
            else:
                done[th] = ProofTerm(p.rule, p.args, prevs, th=p.th)
        return done[self.root]


# --------------------------------------------------------------------------- the rewrites
#
# Each yields functions that build a candidate line for the sequent of ``p``; one that does
# not apply raises or gives another sequent, and is dropped.

_Candidates = Iterator[Callable[[], "ProofTerm | None"]]


def _is_equational(p: ProofTerm, binders: bool = True) -> bool:
    """Whether the line derives an equation from equations alone; ``binders`` says whether an
    equation of two abstractions counts."""
    if p.rule == "abstraction" and not binders:
        return False
    return p.rule in _EQUATIONAL or (p.rule == "congruence" and p.prop.is_equals()
                                     and all(q.prop.is_equals() for q in p.prevs))


def _is_rewrite(g: _Graph, p: ProofTerm) -> bool:
    """Whether the line takes its last premise to an equal statement by the others."""
    return (p.rule in _REWRITES and len(g.prevs[_key(p)]) == 2) or \
        (p.rule == "congruence" and not _is_equational(p))


def _equations(g: _Graph, p: ProofTerm, out: list[ProofTerm], seen: set, binders: bool) -> None:
    """The lines an equational derivation starts from, in order."""
    todo = [p]
    while todo:
        p = todo.pop()
        if _key(p) in seen:
            continue
        seen.add(_key(p))
        if _is_equational(p, binders):
            todo += reversed(g.premises(p))
        else:
            out.append(p)


def _congruence(g: _Graph, p: ProofTerm) -> _Candidates:
    for binders in (True, False):  # an equation used under a binder may not be usable there
        if _is_equational(p, binders) and p.rule not in ("reflexive", "beta_conv"):
            leaves: list[ProofTerm] = []
            _equations(g, p, leaves, set(), binders)
            yield lambda leaves=leaves: ProofTerm("congruence", p.prop, leaves)
        chain: list[list[ProofTerm]] = []
        eqs: list[ProofTerm] = []
        seen: set = set()
        fact = p
        while _is_rewrite(g, fact):  # successive rewrites of one fact
            *rules, fact = g.premises(fact)
            for eq in rules:
                _equations(g, eq, eqs, seen, binders)
            chain.append(eqs + [fact])
        for prevs in reversed(chain):
            yield lambda prevs=prevs: ProofTerm("congruence", p.prop, prevs)


def _rewrite_fact(g: _Graph, p: ProofTerm) -> _Candidates:
    """Rewriting with an instance of a library equation."""
    if p.rule not in _REWRITES or len(g.prevs[_key(p)]) != 2:
        return
    eq, fact = g.premises(p)
    while eq.rule == "symmetric":
        eq = g.premises(eq)[0]
    name, prems = _applied(eq), g.premises(eq)
    if eq.rule == "substitution" and prems[0].rule == "theorem":
        name, prems = prems[0].args, []
    if name is None:
        return
    for rule in ("rewrite_fact", "rewrite_fact_sym"):
        yield lambda rule=rule: ProofTerm(rule, name, [fact] + prems)


def _intros(g: _Graph, p: ProofTerm) -> _Candidates:
    intros: list[ProofTerm] = []
    body = p
    while body.rule in ("implies_intr", "forall_intr"):
        x = body.args
        if body.rule == "implies_intr":
            intros.append(ProofTerm.assume(x))
        elif x.is_var():
            intros.append(ProofTerm.variable(x.name, x.T))
        else:
            break
        body = g.premises(body)[0]
        if len(intros) > 1:
            yield lambda n=len(intros), body=body: ProofTerm("intros", None, intros[:n] + [body])


def _apply_fact(g: _Graph, p: ProofTerm) -> _Candidates:
    """``forall_elim`` and ``implies_elim`` steps on a proved statement."""
    if p.rule not in ("implies_elim", "forall_elim"):
        return
    fact, prems, terms = p, [], []
    while fact.rule in ("implies_elim", "forall_elim"):
        if fact.rule == "implies_elim":
            fact, a = g.premises(fact)
            prems.insert(0, a)
        else:
            terms.insert(0, fact.args)
            fact = g.premises(fact)[0]
    if prems:
        yield lambda: ProofTerm("apply_fact", None, [fact] + prems)
    if terms:
        yield lambda: ProofTerm("apply_fact_for", terms, [fact] + prems)


def _instance(g: _Graph, p: ProofTerm) -> tuple | None:
    """``(name, instantiation)`` if the line is an instance of a theorem, up to beta."""
    while p.rule == "congruence" and len(g.prevs[_key(p)]) == 1:
        p = g.premises(p)[0]
    if p.rule == "apply_theorem_for" and not g.prevs[_key(p)]:
        return p.args
    if p.rule == "substitution":
        root = g.premises(p)[0]
        if root.rule == "subst_type":
            root = g.premises(root)[0]
        if root.rule == "theorem":
            return root.args, p.args
    return None


def _theorem_instance(g: _Graph, p: ProofTerm) -> _Candidates:
    """An instance of a theorem, or its use on proved premises, as one line. The line for the
    theorem itself goes with its last instance."""
    prems: list[ProofTerm] = []
    if p.rule == "apply_fact":
        p, *prems = g.premises(p)
    else:
        while p.rule == "implies_elim":
            p, a = g.premises(p)
            prems.insert(0, a)
    args = _instance(g, p)
    if args is not None and (prems or p.rule != "apply_theorem_for"):
        yield lambda: ProofTerm("apply_theorem_for", args, prems)


def _by_contradiction(g: _Graph, p: ProofTerm) -> _Candidates:
    """``G`` from arithmetic that refutes ``¬G``; ``¬A`` from arithmetic that refutes ``A``."""
    name = _applied(p)
    if name not in ("contradiction", "negI") or len(g.prevs[_key(p)]) != 1:
        return
    intro = g.premises(p)[0]
    if intro.rule != "implies_intr":
        return
    hyp, bot = intro.args, g.premises(intro)[0]
    if name == "contradiction":
        if _applied(bot) != "falseE" or len(g.prevs[_key(bot)]) != 1:
            return
        bot = g.premises(bot)[0]
    if bot.prop != false:
        return
    if bot.rule == "real_poly_cert":
        from holpy.macros.polyarith import assume_last
        yield lambda: assume_last(ProofTerm(bot.rule, bot.args, g.premises(bot), th=bot.th),
                                  p.prop)
    elif bot.rule in _ARITH and name == "contradiction":
        yield lambda: ProofTerm(bot.rule, p.prop, [q for q in g.premises(bot)
                                                   if not (q.rule == "assume" and q.prop == hyp)])


def _fewer_facts(g: _Graph, p: ProofTerm) -> _Candidates:
    """Linear arithmetic without one of its facts."""
    if p.rule in _ARITH:
        prevs = g.premises(p)
        for i in range(len(prevs)):
            yield lambda i=i: ProofTerm(p.rule, p.args, prevs[:i] + prevs[i + 1:])


_REWRITERS = (_by_contradiction, _fewer_facts, _theorem_instance, _rewrite_fact, _congruence,
              _apply_fact, _intros)


def compress(pt: ProofTerm) -> ProofTerm:
    """``pt`` with fewer lines (see the module docstring); ``pt`` itself if none was found."""
    g = _Graph(pt)
    while _pass(g):  # a shorter line can stop sharing that kept another from being shortened
        pass
    return g.build() if len(g.node) < g.given else pt


def _pass(g: _Graph) -> bool:
    """Try every line once, from the conclusion down. Whether the proof got shorter."""
    size = len(g.node)
    todo, seen = [g.root], set()
    while todo:
        th = todo.pop()
        if th in seen or th not in g.node:
            continue
        seen.add(th)
        while _shorten(g, th):
            pass
        todo += reversed(g.prevs[th])
    return len(g.node) < size


def _shorten(g: _Graph, th: tuple) -> bool:
    """Take the first rewrite of the line for ``th`` that shortens the proof."""
    for rewriter in _REWRITERS:
        for make in list(rewriter(g, g.node[th])):
            try:
                new = make()
            except Exception:  # the macro does not apply here
                continue
            if new is None or _key(new) != th:
                continue
            new.th = g.node[th].th  # the same sequent, with the names of its bound variables
            if g.replace(new, even=rewriter is _theorem_instance):
                return True
    return False
