# ruff: noqa: F722, F821, F841
"""Proofs of ``realset`` theorems: ``has_inf s l`` against the ``inf`` of the library."""

from __future__ import annotations

from holpy.pyproof import L, auto, by, choose, linarith, show, theorem

# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []


@theorem(theory="realset")
def has_inf_inf(s: Set[real], l: real):
    show(has_inf(s, l) == ((s != set()) & (any(all(b <= x for x in s) for b in real) & (inf(s) == l))))
    if has_inf(s, l):
        h: all(all(c <= x for x in s) == (c <= l) for c in real) = L.has_inf_def
        hl: all(l <= x for x in s) == (l <= l) = h
        refl: l <= l = L.real_le_refl
        low: all(l <= x for x in s) = by(auto)
        bdd: any(all(b <= x for x in s) for b in real) = by(witness=l)
        if s == set():
            for x in s:
                none: x not in Set[real]() = L.member_empty
                same: (x in s) == (x in Set[real]()) = auto
                above: l + 1 <= x = auto
            hc: all(l + 1 <= x for x in s) == (l + 1 <= l) = h
            bad: l + 1 <= l = by(auto)
            gt: l < l + 1 = linarith
            ngt: ~(l + 1 <= l) = L.real_less_def
            no: False = auto
        ne: s != set() = L.negI
        both: all(inf(s) <= x for x in s) & all(implies(all(b <= x for x in s), b <= inf(s)) for b in real) = L.inf
        i1: all(inf(s) <= x for x in s) = L.conjD1
        i2: all(implies(all(b <= x for x in s), b <= inf(s)) for b in real) = L.conjD2
        hi: all(inf(s) <= x for x in s) == (inf(s) <= l) = h
        le: inf(s) <= l = by(auto)
        ge: l <= inf(s) = i2
        eq: inf(s) == l = linarith
        res: (s != set()) & (any(all(b <= x for x in s) for b in real) & (inf(s) == l)) = auto
    if (s != set()) & (any(all(b <= x for x in s) for b in real) & (inf(s) == l)):
        ne2: s != set() = auto
        bdd2: any(all(b <= x for x in s) for b in real) = auto
        eq2: inf(s) == l = auto
        both2: all(inf(s) <= x for x in s) & all(implies(all(b <= x for x in s), b <= inf(s)) for b in real) = L.inf
        j1: all(inf(s) <= x for x in s) = L.conjD1
        j2: all(implies(all(b <= x for x in s), b <= inf(s)) for b in real) = L.conjD2
        for c in real:
            if all(c <= x for x in s):
                k1: c <= inf(s) = j2
                k2: c <= l = linarith
            if c <= l:
                for x in s:
                    k3: inf(s) <= x = j1
                    k4: c <= x = linarith
            k5: all(c <= x for x in s) == (c <= l) = L.iffI
        hdef: has_inf(s, l) = L.has_inf_def
    return auto


@theorem(theory="realset")
def inf_exists(s: Set[real]):
    show(any(has_inf(s, l) for l in real) == ((s != set()) & any(all(b <= x for x in s) for b in real)))
    if any(has_inf(s, l) for l in real):
        hyp: any(has_inf(s, l) for l in real)
        l = choose(hyp)
        h: (s != set()) & (any(all(b <= x for x in s) for b in real) & (inf(s) == l)) = L.has_inf_inf
        res: (s != set()) & any(all(b <= x for x in s) for b in real) = auto
    if (s != set()) & any(all(b <= x for x in s) for b in real):
        refl: inf(s) == inf(s) = auto
        g: (s != set()) & (any(all(b <= x for x in s) for b in real) & (inf(s) == inf(s))) = auto
        hi: has_inf(s, inf(s)) = L.has_inf_inf
        ex: any(has_inf(s, l) for l in real) = by(witness=inf(s))
    return auto


@theorem(theory="realset")
def has_inf(s: Set[real], l: real):
    show(has_inf(s, l) == ((s != set()) & (all(l <= x for x in s) & all(any((x in s) & (x < c) for x in real) for c in real if l < c))))
    if has_inf(s, l):
        h: (s != set()) & (any(all(b <= x for x in s) for b in real) & (inf(s) == l)) = L.has_inf_inf
        ne: s != set() = auto
        for x in s:
            low: l <= x = L.has_inf_lbound
        for c in real:
            if l < c:
                near: any((x in s) & (x < c) for x in real) = L.has_inf_approach
        res: (s != set()) & (all(l <= x for x in s) & all(any((x in s) & (x < c) for x in real) for c in real if l < c)) = auto
    if (s != set()) & (all(l <= x for x in s) & all(any((x in s) & (x < c) for x in real) for c in real if l < c)):
        low2: all(l <= x for x in s) = auto
        near2: all(any((x in s) & (x < c) for x in real) for c in real if l < c) = auto
        for c in real:
            if all(c <= x for x in s):
                if l < c:
                    ex: any((x in s) & (x < c) for x in real) = near2
                    x0 = choose(ex)
                    k1: c <= x0 = auto
                    k2: c <= l = linarith
                else:
                    k2: c <= l = linarith
            if c <= l:
                for x in s:
                    k3: l <= x = low2
                    k4: c <= x = linarith
            k5: all(c <= x for x in s) == (c <= l) = L.iffI
        hdef: has_inf(s, l) = L.has_inf_def
    return auto
