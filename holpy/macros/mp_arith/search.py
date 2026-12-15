"""Search half of ``mp_arith``: decide a scalar max-plus goal on the shadow.

Procedure (design doc as corrected by the independent review):

1. **Prune.** A fact ``¬(x = C)`` with ``C`` a nullary constructor removes
   that constructor from the split of atom ``x``.
2. **Split.** Pick a stuck atom of a datatype type (a variable, an opaque
   subterm, or an application no row reduces) and branch on its
   constructors, with fresh variables for constructor arguments. Repeat until
   no atom is left. Every branch is normalised with the table.
3. **Boolean layer.** In each branch the facts and the negated goal are put
   in negation normal form and expanded by a tableau (∧ adds, ∨ branches,
   ⟷ and ``IF`` are expanded). A branch with ``p`` and ``¬p`` closes with no
   arithmetic.
4. **Max and min.** At a tableau leaf, ``max a b ≤ c`` (and the mirrored
   shapes for ``min``) become two literals without a split; ``c ≤ max a b``
   becomes a disjunction; any other ``max``/``min`` term is split on the
   order of its arguments and rewritten.
5. **Disequalities.** ``a ≠ b`` is first dropped; only when the leaf is not
   refuted without it is it split into ``a < b ∨ b < a``.
6. **Close.** Each leaf goes to exact Fourier-Motzkin elimination, which
   returns Farkas multipliers or, when no contradiction exists, a rational
   model by back-substitution.

The result carries a *plan*: per leaf, the constructor choices, the order
splits, and the Farkas multipliers. Phase 2 replays it in the kernel.
"""

from __future__ import annotations

import time
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Dict, List, Optional

from holpy.macros.mp_arith.shadow import (
    BOOL, FALSE, NAT, NUM_TYPES, REAL, TRUE, Normaliser, OutOfFragment, Table, app, from_hol,
    mk_cmp, mk_eq, mk_not, replace, show, subterms, ty_of)

MAX_ROWS = 4000  # same limit as holpy.macros.linarith


def _unparen(s: str) -> str:
    """Drop one pair of parentheses that encloses the whole string."""
    if not (s.startswith("(") and s.endswith(")")):
        return s
    depth = 0
    for k, ch in enumerate(s):
        depth += ch == "("
        depth -= ch == ")"
        if depth == 0 and k < len(s) - 1:
            return s
    return s[1:-1]


class Budget(Exception):
    """The leaf budget was exhausted."""


class TooLarge(Exception):
    """Fourier-Motzkin exceeded MAX_ROWS rows."""


# ---------------------------------------------------------------------------
# Goals
# ---------------------------------------------------------------------------


@dataclass
class Goal:
    """A sequent ``facts ⊢ concl`` on the shadow."""

    name: str
    facts: List[tuple]
    concl: tuple
    dropped_facts: List[str] = field(default_factory=list)


def _strip_hyps(t, facts):
    """Move antecedents of ``⟶`` (split at ``∧``) into ``facts``."""
    while t.is_implies():
        facts.extend(t.arg1.strip_conj())
        t = t.arg
    return t


def goal_from_statement(name: str, prop, table: Table) -> Goal:
    """Goal for a theorem statement ``∀x. H1 ⟶ ... ⟶ C`` (∀ only at the top)."""
    from holpy.kernel.term import Var

    while prop.is_forall():
        prop = prop.arg.subst_bound(Var(prop.arg.var_name, prop.arg.var_T))
    hyps: list = []
    concl = _strip_hyps(prop, hyps)
    return goal_from_sequent(name, hyps, concl, table)


def goal_from_sequent(name: str, hyps, concl, table: Table) -> Goal:
    """Goal for ``hyps ⊢ concl``; facts outside the fragment are dropped, not fatal."""
    from holpy.kernel.term import Var

    while concl.is_forall():
        concl = concl.arg.subst_bound(Var(concl.arg.var_name, concl.arg.var_T))
    more: list = []
    concl = _strip_hyps(concl, more)
    facts, dropped = [], []
    for h in list(hyps) + more:
        for c in h.strip_conj():
            try:
                facts.append(from_hol(c, table))
            except OutOfFragment:
                dropped.append(str(c))
    return Goal(name, facts, from_hol(concl, table), dropped)


# ---------------------------------------------------------------------------
# Result
# ---------------------------------------------------------------------------


@dataclass
class Stats:
    atoms: int = 0  # distinct datatype atoms split anywhere in the search
    pruned: int = 0  # atoms with a constructor removed by a fact
    opaque_atoms: int = 0  # atoms that are compound terms (A i j, mu n A, ...)
    branches: int = 0  # complete constructor assignments
    closed_by_simp: int = 0  # branches closed by rewriting alone
    if_splits: int = 0  # case splits on the condition of an IF
    max_terms: int = 0  # most distinct real max/min terms in one branch
    max_splits: int = 0  # order splits made for max/min (general rule)
    max_shortcuts: int = 0  # max/min literals handled without a split
    disj_splits: int = 0  # tableau branchings on ∨ (incl. c ≤ max a b)
    ne_splits: int = 0  # disequalities split into < or >
    prop_closures: int = 0  # tableau leaves closed by p, ¬p
    leaves: int = 0  # Fourier-Motzkin refutations in the plan
    fm_calls: int = 0  # all FM calls made by the search (incl. failed tries)
    fm_rows_max: int = 0
    nonlinear_atoms: int = 0
    rows_used: int = 0
    seconds: float = 0.0


@dataclass
class Result:
    status: str  # proved | counterexample | possible_counterexample | budget | too_large | out_of_fragment
    stats: Stats
    plan: List[dict] = field(default_factory=list)
    counterexample: Optional[Dict[str, str]] = None
    reason: str = ""


# ---------------------------------------------------------------------------
# Fourier-Motzkin with Farkas multipliers and back-substitution
# ---------------------------------------------------------------------------


class NonLinear(Exception):
    pass


def linearize(t, opaque: Dict[str, tuple]):
    """Return ``(coeffs, const)`` for a numeric term; non-linear parts become variables."""
    k = t[0]
    if k == "n":
        return {}, t[1]
    if k == "v":
        return {t[1]: Fraction(1)}, Fraction(0)
    if k == "a":
        name, args = t[1], t[3]
        if name == "plus":
            return _lin_add(linearize(args[0], opaque), linearize(args[1], opaque), 1)
        if name == "minus":
            if t[4] == NAT:
                return _opaque(t, opaque)
            return _lin_add(linearize(args[0], opaque), linearize(args[1], opaque), -1)
        if name == "uminus":
            c, d = linearize(args[0], opaque)
            return {v: -a for v, a in c.items()}, -d
        if name == "times":
            l1, l2 = linearize(args[0], opaque), linearize(args[1], opaque)
            if not l1[0]:
                return _lin_scale(l2, l1[1])
            if not l2[0]:
                return _lin_scale(l1, l2[1])
            return _opaque(t, opaque)
        if name == "real_divide":
            l2 = linearize(args[1], opaque)
            if not l2[0] and l2[1] != 0:
                return _lin_scale(linearize(args[0], opaque), 1 / l2[1])
            return _opaque(t, opaque)
        if name in ("of_nat", "of_int"):
            return linearize(args[0], opaque)
        if name == "Suc":
            c, d = linearize(args[0], opaque)
            return c, d + 1
    return _opaque(t, opaque)


def _opaque(t, opaque):
    key = "⟨" + show(t) + "⟩"
    opaque[key] = t
    return {key: Fraction(1)}, Fraction(0)


def _lin_add(a, b, sign):
    c = dict(a[0])
    for v, x in b[0].items():
        c[v] = c.get(v, 0) + sign * x
        if c[v] == 0:
            del c[v]
    return c, a[1] + sign * b[1]


def _lin_scale(a, k):
    if k == 0:
        return {}, Fraction(0)
    return {v: x * k for v, x in a[0].items()}, a[1] * k


@dataclass
class FMOutcome:
    refuted: bool
    farkas: Optional[Dict[int, Fraction]] = None  # literal index -> multiplier
    model: Optional[Dict[str, Fraction]] = None
    rows_max: int = 0


def fourier_motzkin(lits, nat_vars=()) -> FMOutcome:
    """Refute a conjunction of linear literals ``(op, coeffs, const)``.

    ``op`` is ``'le'`` (Σ ≤ 0), ``'lt'`` (Σ < 0) or ``'eq'`` (Σ = 0).
    Variables named in ``nat_vars`` get the extra fact ``-x ≤ 0`` (index -1-k).
    Returns Farkas multipliers per literal index (signed for equalities)
    or a rational model.
    """
    rows = []
    for i, (op, c, d) in enumerate(lits):
        if op in ("le", "lt"):
            rows.append((dict(c), d, op == "lt", {i: Fraction(1)}))
        else:
            rows.append((dict(c), d, False, {i: Fraction(1)}))
            rows.append(({v: -a for v, a in c.items()}, -d, False, {i: Fraction(-1)}))
    for k, v in enumerate(sorted(nat_vars)):
        rows.append(({v: Fraction(-1)}, Fraction(0), False, {-1 - k: Fraction(1)}))
    stages = []
    rows_max = len(rows)
    while True:
        for c, d, strict, combo in rows:
            if not c and (d > 0 or (d == 0 and strict)):
                return FMOutcome(True, farkas=combo, rows_max=rows_max)
        rows = [r for r in rows if r[0]]
        vars_ = set()
        for r in rows:
            vars_.update(r[0])
        if not vars_:
            break
        best = None
        for v in sorted(vars_):
            pos = sum(1 for r in rows if r[0].get(v, 0) > 0)
            neg = sum(1 for r in rows if r[0].get(v, 0) < 0)
            score = pos * neg - pos - neg
            if best is None or score < best[0]:
                best = (score, v)
        v = best[1]
        with_v = [r for r in rows if v in r[0]]
        stages.append((v, with_v))
        pos = [r for r in with_v if r[0][v] > 0]
        neg = [r for r in with_v if r[0][v] < 0]
        new = [r for r in rows if v not in r[0]]
        seen = set()
        for p in pos:
            for n in neg:
                lp, ln = -n[0][v], p[0][v]
                c = {}
                for w in set(p[0]) | set(n[0]):
                    x = lp * p[0].get(w, 0) + ln * n[0].get(w, 0)
                    if x != 0:
                        c[w] = x
                d = lp * p[1] + ln * n[1]
                strict = p[2] or n[2]
                combo = dict()
                for key, x in p[3].items():
                    combo[key] = combo.get(key, 0) + lp * x
                for key, x in n[3].items():
                    combo[key] = combo.get(key, 0) + ln * x
                if not c and d < 0 or (not c and d == 0 and not strict):
                    continue
                sig = (tuple(sorted(c.items())), d, strict)
                if sig in seen:
                    continue
                seen.add(sig)
                new.append((c, d, strict, combo))
        rows = new
        rows_max = max(rows_max, len(rows))
        if len(rows) > MAX_ROWS:
            raise TooLarge(len(rows))
    # satisfiable: back-substitute
    model: Dict[str, Fraction] = {}
    for v, with_v in reversed(stages):
        lo, lo_strict, hi, hi_strict = None, False, None, False
        for c, d, strict, _ in with_v:
            a = c[v]
            rest = d + sum(x * model.get(w, Fraction(0)) for w, x in c.items() if w != v)
            bound = -rest / a
            if a > 0:  # v <= bound
                if hi is None or bound < hi or (bound == hi and strict):
                    hi, hi_strict = bound, strict
            else:  # v >= bound
                if lo is None or bound > lo or (bound == lo and strict):
                    lo, lo_strict = bound, strict
        if lo is not None and hi is not None:
            val = (lo + hi) / 2 if (lo_strict or hi_strict) else lo
        elif lo is not None:
            val = lo + 1 if lo_strict else lo
        elif hi is not None:
            val = hi - 1 if hi_strict else hi
        else:
            val = Fraction(0)
        model[v] = val
    return FMOutcome(False, model=model, rows_max=rows_max)


def check_farkas(lits, farkas, nat_vars=()) -> bool:
    """Independent check that the multipliers combine the literals to ``0 < 0`` or ``c ≤ 0`` with ``c > 0``."""
    nat = sorted(nat_vars)
    tot: Dict[str, Fraction] = {}
    const = Fraction(0)
    strict = False
    for i, lam in farkas.items():
        if lam == 0:
            continue
        if i >= 0:
            op, c, d = lits[i]
            if op != "eq" and lam < 0:
                return False
            if op == "lt":
                strict = True
        else:
            c, d = {nat[-1 - i]: Fraction(-1)}, Fraction(0)
            if lam < 0:
                return False
        for v, a in c.items():
            tot[v] = tot.get(v, 0) + lam * a
        const += lam * d
    if any(x != 0 for x in tot.values()):
        return False
    return const > 0 or (const == 0 and strict)


# ---------------------------------------------------------------------------
# The search
# ---------------------------------------------------------------------------


def _is_maxmin(t):
    return t[0] == "a" and t[1] in ("max", "min") and t[4] in NUM_TYPES


class Search:
    def __init__(self, table: Table, *, budget: int = 4096, time_limit: float = 60.0,
                 ne_first: bool = False):
        self.table = table
        self.norm = Normaliser(table)
        self.budget = budget
        self.time_limit = time_limit
        self.ne_first = ne_first

    # -- entry point ----------------------------------------------------------
    def run(self, goal: Goal) -> Result:
        st = Stats()
        self.st = st
        self.plan: List[dict] = []
        self.cex = None
        self.cex_possible = False
        self.t0 = time.time()
        self.atoms_seen: Dict[tuple, bool] = {}
        self.stuck: set = set()
        status, reason = "proved", ""
        try:
            facts = [self.norm(f) for f in goal.facts]
            concl = self.norm(goal.concl)
            excluded = self._prune(facts)
            st.pruned = len(excluded)
            self._split(facts, concl, excluded, {}, ())
            if self.cex is not None:
                status = "possible_counterexample" if self.cex_possible else "counterexample"
                if status == "counterexample" and not self._verify_cex(goal):
                    status, reason = "possible_counterexample", "model did not evaluate the goal to false"
        except Budget:
            status, reason = "budget", f"more than {self.budget} leaves"
        except TooLarge as e:
            status, reason = "too_large", f"Fourier-Motzkin above {MAX_ROWS} rows ({e})"
        except _Timeout:
            status, reason = "budget", f"time limit {self.time_limit}s"
        if self.stuck and status != "proved":
            status = "out_of_fragment"
            reason = "no table row applies to " + ", ".join(sorted(self.stuck))
        st.atoms = len(self.atoms_seen)
        st.opaque_atoms = sum(1 for a, opq in self.atoms_seen.items() if opq)
        st.rows_used = len(self.norm.rows_used)
        st.seconds = round(time.time() - self.t0, 4)
        if st.nonlinear_atoms and status not in ("proved", "out_of_fragment"):
            reason = (reason + "; " if reason else "") + f"{st.nonlinear_atoms} non-linear subterms kept opaque"
        if goal.dropped_facts and status != "proved":
            reason = (reason + "; " if reason else "") + f"{len(goal.dropped_facts)} facts outside the fragment dropped"
        return Result(status, st, self.plan, self.cex, reason)

    def _assignment(self, subst, model) -> Dict[str, str]:
        """Readable counterexample: each split atom as a constructor term with values filled in."""
        fresh = set()

        def put(t):
            if t[0] == "v" and t[2] in NUM_TYPES:
                fresh.add(t[1])
                return ("n", model.get(t[1], Fraction(0)), t[2])
            if t[0] == "a":
                return ("a", t[1], t[2], tuple(put(a) for a in t[3]), t[4])
            return t

        res = {}
        for atom, cterm in subst:
            if atom[0] == "v" or ty_of(atom) != BOOL:
                res[_unparen(show(atom))] = show(put(cterm))
            else:
                res[show(atom)] = show(cterm)
        for k, v in sorted(model.items()):
            if k not in fresh:
                res[k] = str(v)
        return res

    def _verify_cex(self, goal) -> bool:
        """Evaluate the goal under the model; True when it comes out false."""
        subst, model = self.cex_subst
        fs = [self.norm(f) for f in goal.facts]
        c = self.norm(goal.concl)
        for atom, cterm in subst:
            fs = [self.norm(replace(f, atom, cterm)) for f in fs]
            c = self.norm(replace(c, atom, cterm))

        def put(t):
            if t[0] == "v" and t[2] in NUM_TYPES:
                return ("n", model.get(t[1], Fraction(0)), t[2])
            if t[0] == "a":
                return ("a", t[1], t[2], tuple(put(a) for a in t[3]), t[4])
            return t

        fs = [self.norm(put(f)) for f in fs]
        c = self.norm(put(c))
        return all(f == TRUE for f in fs) and c == FALSE

    # -- step 1: pruning ------------------------------------------------------
    def _prune(self, facts):
        excluded: Dict[tuple, set] = {}
        for f in facts:
            if f[0] == "a" and f[1] == "neg":
                e = f[3][0]
                if e[0] == "a" and e[1] == "equals":
                    x, y = e[3]
                    for a, b in ((x, y), (y, x)):
                        if self.table.is_target(ty_of(a)) and a[0] == "v" and b[0] == "c" \
                                and self.table.is_constr_term(b):
                            excluded.setdefault(a, set()).add(b[1])
        return excluded

    # -- step 2: splitting ----------------------------------------------------
    def _find_atom(self, t):
        """Innermost stuck datatype-typed subterm, or None."""
        tab = self.table
        if t[0] == "a":
            for a in t[3]:
                r = self._find_atom(a)
                if r is not None:
                    return r
            if tab.is_target(t[4]) and not tab.is_constr_term(t):
                return t
            return None
        if t[0] == "v" and tab.is_target(t[2]):
            return t
        if t[0] == "c" and tab.is_target(t[2]) and not tab.is_constr_term(t):
            return t
        return None

    def _split(self, facts, concl, excluded, assign, subst):
        self._tick()
        atom = None
        for f in facts + [concl]:
            atom = self._find_atom(f)
            if atom is not None:
                break
        if atom is None:
            self._branch(facts, concl, assign, subst)
            return
        if atom[0] == "a" and atom[1] == "IF":
            c, x, y = atom[3]
            self.st.if_splits += 1
            for k, (fact, val) in enumerate(((c, x), (mk_not(c), y))):
                nf = [self.norm(replace(f, atom, val)) for f in facts] + [self.norm(fact)]
                nc = self.norm(replace(concl, atom, val))
                a2 = dict(assign)
                a2[show(c)] = "true" if k == 0 else "false"
                self._split(nf, nc, excluded, a2, subst + ((c, TRUE if k == 0 else FALSE),))
            return
        if atom not in self.atoms_seen:
            self.atoms_seen[atom] = atom[0] != "v" or " " in atom[1]
            if atom[0] == "a" and (atom[1], atom[2]) in self.table.rows:
                self.stuck.add(show(atom))
        T = ty_of(atom)
        for cname, cfty, argTs in self.table.datatypes[T]:
            if cname in excluded.get(atom, ()):
                continue
            base = show(atom).strip("()")
            if not argTs:
                cterm = ("c", cname, T)
            else:
                vs = [("v", f"{base}'{i + 1 if len(argTs) > 1 else ''}", aT) for i, aT in enumerate(argTs)]
                cterm = app(cname, cfty, vs, T)
            nf = [self.norm(replace(f, atom, cterm)) for f in facts]
            nc = self.norm(replace(concl, atom, cterm))
            a2 = dict(assign)
            a2[show(atom)] = show(cterm)
            self._split(nf, nc, excluded, a2, subst + ((atom, cterm),))

    # -- step 3: Boolean layer --------------------------------------------------
    def _branch(self, facts, concl, assign, subst):
        st = self.st
        st.branches += 1
        if concl == TRUE or FALSE in facts:
            st.closed_by_simp += 1
            return
        mm = set()
        for f in facts + [concl]:
            for s in subterms(f):
                if _is_maxmin(s):
                    mm.add(s)
        st.max_terms = max(st.max_terms, len(mm))
        todo = [f for f in facts if f != TRUE] + [self.norm(mk_not(concl))]
        self._tableau(todo, [], {"branch": assign, "subst": subst, "choices": []})

    def _nnf(self, t, pos=True):
        """Yield ('and'|'or', parts) or ('lit', literal, polarity)."""
        if t[0] == "a":
            name, args = t[1], t[3]
            if name == "neg":
                return self._nnf(args[0], not pos)
            if name == "conj":
                return ("and" if pos else "or", [(args[0], pos), (args[1], pos)])
            if name == "disj":
                return ("or" if pos else "and", [(args[0], pos), (args[1], pos)])
            if name == "implies":
                return ("or" if pos else "and", [(args[0], not pos), (args[1], pos)])
            if name == "equals" and ty_of(args[0]) == BOOL:
                a, b = args
                if pos:
                    return ("or", [(app("conj", "", (a, b), BOOL), True),
                                   (app("conj", "", (mk_not(a), mk_not(b)), BOOL), True)])
                return ("or", [(app("conj", "", (a, mk_not(b)), BOOL), True),
                               (app("conj", "", (mk_not(a), b), BOOL), True)])
            if name == "IF" and t[4] == BOOL:
                c, a, b = args
                f = app("conj", "", (c, a), BOOL), app("conj", "", (mk_not(c), b), BOOL)
                return ("or", [(f[0], pos), (f[1], pos)]) if pos else \
                    ("and", [(app("implies", "", (c, mk_not(a)), BOOL), True),
                             (app("implies", "", (mk_not(c), mk_not(b)), BOOL), True)])
        if t == TRUE:
            return ("and", []) if pos else ("or", [])
        if t == FALSE:
            return ("or", []) if pos else ("and", [])
        return ("lit", t, pos)

    def _tableau(self, todo, lits, path):
        self._tick()
        while todo:
            f = todo.pop()
            pos = True
            if isinstance(f, tuple) and len(f) == 2 and isinstance(f[1], bool):
                f, pos = f
            n = self._nnf(f, pos)
            if n[0] == "lit":
                lits = lits + [(n[1], n[2])]
            elif n[0] == "and":
                todo = todo + list(n[1])
            else:
                parts = n[1]
                if not parts:
                    return  # closed (false branch)
                if len(parts) > 1:
                    self.st.disj_splits += 1
                for k, p in enumerate(parts):
                    self._tableau(todo + [p], lits, _choose(path, f"∨{k}"))
                return
        self._leaf(lits, path)

    # -- steps 4-6: arithmetic ------------------------------------------------
    def _leaf(self, lits, path):
        st = self.st
        pos_atoms = {t for t, p in lits if p}
        if any((not p) and t in pos_atoms for t, p in lits):
            st.prop_closures += 1
            return
        arith = []  # (op, lhs, rhs) with op in le, lt, eq, ne
        for t, p in lits:
            if t[0] == "a" and t[1] in ("less_eq", "less") and ty_of(t[3][0]) in NUM_TYPES:
                x, y = t[3]
                if t[1] == "less_eq":
                    arith.append(("le", x, y) if p else ("lt", y, x))
                else:
                    arith.append(("lt", x, y) if p else ("le", y, x))
            elif t[0] == "a" and t[1] == "equals" and ty_of(t[3][0]) in NUM_TYPES:
                arith.append(("eq" if p else "ne",) + tuple(t[3]))
            # other literals (opaque propositions) carry no arithmetic
        self._arith(arith, path)

    def _arith(self, arith, path, decided=()):
        """Close a conjunction of arithmetic literals, splitting max/min and ≠ lazily.

        Every max/min term is an opaque variable bounded by its arguments
        (``a ≤ max a b``, ``b ≤ max a b``; ``min a b ≤ a``, ``min a b ≤ b``).
        Only when that does not refute the leaf is one term split on the order
        of its arguments (``a ≤ b ∧ max a b = b`` or ``b < a ∧ max a b = a``).
        Disequalities are dropped first and split only when still needed.
        """
        self._tick()
        st = self.st
        mm = []
        for op, x, y in arith:
            for s in list(subterms(x)) + list(subterms(y)):
                if _is_maxmin(s) and s not in mm:
                    mm.append(s)
        bounds = []
        for m in mm:
            a, b = m[3]
            if m[1] == "max":
                bounds += [("le", a, m), ("le", b, m)]
            else:
                bounds += [("le", m, a), ("le", m, b)]
        base = [l for l in arith if l[0] != "ne"]
        nes = [l for l in arith if l[0] == "ne"]
        for op, x, y in nes:
            if _same_linear(x, y):
                st.prop_closures += 1
                return
        open_mm = [m for m in mm if m not in decided]
        final = not open_mm and not nes
        if self._close(base + bounds, path, final=final):
            if mm and not decided:
                st.max_shortcuts += 1
            return
        if final:
            return
        if nes and self.ne_first:
            open_mm = []
        if open_mm:
            m = open_mm[0]
            a, b = m[3]
            st.max_splits += 1
            pick = (b, a) if m[1] == "max" else (a, b)
            for k, (cond, val) in enumerate(((("le", a, b), pick[0]), (("lt", b, a), pick[1]))):
                new = [(o, self.norm(replace(p, m, val)), self.norm(replace(q, m, val)))
                       for o, p, q in arith]
                self._arith(new + [cond], _choose(path, f"{show(m)}:{k}"), decided)
            return
        op, x, y = nes[0]
        others = [l for l in arith if l is not nes[0]]
        st.ne_splits += 1
        for k, alt in enumerate((("lt", x, y), ("lt", y, x))):
            self._arith(others + [alt], _choose(path, f"≠{k}"), decided)

    def _close(self, arith, path, final):
        st = self.st
        opaque: Dict[str, tuple] = {}
        lits, nat_vars = [], set()
        for op, x, y in arith:
            c, d = _lin_add(linearize(x, opaque), linearize(y, opaque), -1)
            lits.append((op, c, d))
            for s in list(subterms(x)) + list(subterms(y)):
                if s[0] == "v" and s[2] == NAT:
                    nat_vars.add(s[1])
        st.nonlinear_atoms = max(st.nonlinear_atoms, len(opaque))
        st.fm_calls += 1
        out = fourier_motzkin(lits, nat_vars)
        st.fm_rows_max = max(st.fm_rows_max, out.rows_max)
        if out.refuted:
            assert check_farkas(lits, out.farkas, nat_vars), "bad Farkas certificate"
            st.leaves += 1
            if st.leaves > self.budget:
                raise Budget()
            self.plan.append({
                "branch": path["branch"],
                "choices": list(path["choices"]),
                "literals": [f"{show(x)} {_OPS[op]} {show(y)}" for op, x, y in arith],
                "farkas": {(str(i) if i >= 0 else f"nat{-1 - i}"): str(v)
                           for i, v in sorted(out.farkas.items()) if v != 0},
            })
            return True
        if final and self.cex is None:
            model = {k: str(v) for k, v in sorted(out.model.items())}
            self.cex = {"branch": dict(path["branch"]), "choices": list(path["choices"]), "values": model}
            self.cex_subst = (path["subst"], dict(out.model))
            self.cex["assignment"] = self._assignment(path["subst"], out.model)
            self.cex_possible = bool(opaque) or any(self.atoms_seen.values())
        return False

    def _tick(self):
        if time.time() - self.t0 > self.time_limit:
            raise _Timeout()


def _same_linear(x, y) -> bool:
    opaque: Dict[str, tuple] = {}
    c, d = _lin_add(linearize(x, opaque), linearize(y, opaque), -1)
    return not c and d == 0


class _Timeout(Exception):
    pass


_OPS = {"le": "≤", "lt": "<", "eq": "=", "ne": "≠"}


def _choose(path, c):
    return {"branch": path["branch"], "subst": path["subst"], "choices": path["choices"] + [c]}


def decide(goal: Goal, table: Table, **kw) -> Result:
    """Run the search on one goal."""
    return Search(table, **kw).run(goal)


__all__ = ["Goal", "Result", "Stats", "Search", "decide", "goal_from_statement", "goal_from_sequent",
           "fourier_motzkin", "check_farkas", "linearize", "OutOfFragment", "REAL", "mk_eq", "mk_cmp"]
