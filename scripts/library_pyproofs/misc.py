# ruff: noqa: F722, F821, F841
"""Proofs of ``misc`` theorems."""

from __future__ import annotations

from holpy.kernel.type import NatType, TFun
from holpy.pyproof import L, auto, by, choose, given, linarith, show, theorem
from holpy.pyproof.registries import Domain, register_domain



@register_domain("sequences")
def _sequences(_compiler, _node):
    """``r in sequences``: ``r`` ranges over ``nat ⇒ nat`` (index sequences)."""
    return Domain(TFun(NatType, NatType))


# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = [
    ("monotone_bigger", {
        "name": "infinite_least_above", "ty": "thm", "vars": {"N": "nat", "s": "nat set"},
        "prop": "infinite s ⟶ (∃x. x ∈ s ∧ N ≤ x ∧ (∀y. y ∈ s ⟶ N ≤ y ⟶ x ≤ y))"}),
    ("infinite_least_above", {
        "name": "infinite_nth_exists", "ty": "thm", "vars": {"n": "nat", "s": "nat set"},
        "prop": "infinite s ⟶ (∃x. x ∈ s ∧ card {y. y ∈ s ∧ y < x} = n)"}),
    ("infinite_enumerate_eq_alt", {
        "name": "running_max_exists", "ty": "thm",
        "vars": {"N": "nat", "n": "nat", "s": "nat ⇒ real"},
        "prop": "∃j. N ≤ j ∧ j ≤ N + n ∧ (∀k. N ≤ k ⟶ k ≤ N + n ⟶ s k ≤ s j)"}),
]


@theorem(theory="misc")
def abs_sqare_lt_1(x: real):
    show((power(x, 2) < 1) == (abs(x) < 1))
    one: power(real(1), 2) == 1 = L.real_pow_one
    unit: abs(real(1)) == 1 = linarith
    sq: (abs(x) < abs(real(1))) == (power(x, 2) < power(real(1), 2)) = L.real_lt_square_abs
    chain: (power(x, 2) < 1) == (power(x, 2) < power(real(1), 2)) == (abs(x) < abs(real(1))) == (abs(x) < 1) = by(one, sq, unit)


@theorem(theory="misc")
def infinite_least_above(s: Set[nat], N: nat):
    given(hs=infinite(s))
    show(any((x in s) & ((N <= x) & all(implies(y in s, implies(N <= y, x <= y)) for y in nat)) for x in nat))
    unbounded: all(any((N <= n) & (n in s) for n in nat) for N in nat) = L.nat_infinite_eq
    ex: any((N <= n) & (n in s) for n in nat) = unbounded
    first: any(((N <= n) & (n in s)) & all(implies(m < n, ~((N <= m) & (m in s))) for m in nat) for n in nat) = by(L.nat_WOP(P=lambda n: (N <= n) & (n in s)), ex)
    x = choose(first)
    below: all(implies(m < x, ~((N <= m) & (m in s))) for m in nat) = auto
    for y in nat:
        if y in s:
            if N <= y:
                if y < x:
                    no: ~((N <= y) & (y in s)) = below
                    le: x <= y = auto
                else:
                    le: x <= y = linarith
    least: (x in s) & ((N <= x) & all(implies(y in s, implies(N <= y, x <= y)) for y in nat)) = auto
    return by(witness=x)


@theorem(theory="misc")
def infinite_nth_exists(s: Set[nat], n: nat):
    given(hs=infinite(s))
    show(any((x in s) & (card({y for y in nat if (y in s) & (y < x)}) == n) for x in nat))
    match n:
        case 0:
            ex: any((x in s) & ((0 <= x) & all(implies(y in s, implies(0 <= y, x <= y)) for y in nat)) for x in nat) = infinite_least_above
            x = choose(ex)
            low: all(implies(y in s, implies(0 <= y, x <= y)) for y in nat) = auto
            for y in {y for y in nat if (y in s) & (y < x)}:
                mc: (y in {y for y in nat if (y in s) & (y < x)}) == ((y in s) & (y < x)) = L.member_collect
                ys: y in s = auto
                lt: y < x = auto
                nonneg: 0 <= y = linarith
                le: x <= y = low
                nle: ~(x <= y) = by(L.not_le, lt)
                bad: y in Set[nat]() = auto
            sub: {y for y in nat if (y in s) & (y < x)} <= Set[nat]() = L.subsetI
            sub2: Set[nat]() <= {y for y in nat if (y in s) & (y < x)} = L.subset_empty
            eq: {y for y in nat if (y in s) & (y < x)} == Set[nat]() = L.subset_antisym
            size: card({y for y in nat if (y in s) & (y < x)}) == card(Set[nat]()) == 0 = by(eq, L.card_empty)
            both: (x in s) & (card({y for y in nat if (y in s) & (y < x)}) == 0) = auto
            return by(witness=x)
        case Suc(m):
            ih = infinite_nth_exists(s, m)
            x = choose(ih)
            xs: x in s = auto
            hx: card({y for y in nat if (y in s) & (y < x)}) == m = auto
            ex: any((z in s) & ((x + 1 <= z) & all(implies(y in s, implies(x + 1 <= y, z <= y)) for y in nat)) for z in nat) = infinite_least_above
            z = choose(ex)
            zs: z in s = auto
            xz: x + 1 <= z = auto
            low: all(implies(y in s, implies(x + 1 <= y, z <= y)) for y in nat) = auto
            for y in nat:
                if (y in s) & (y < z):
                    ys: y in s = auto
                    yz: y < z = auto
                    if y <= x:
                        cases: (y < x) | (y == x) = L.le_lt
                        i1: (y == x) | ((y in s) & (y < x)) = auto
                    else:
                        y1: x + 1 <= y = linarith
                        zy: z <= y = low
                        nzy: ~(z <= y) = by(L.not_le, yz)
                        i1: (y == x) | ((y in s) & (y < x)) = auto
                if (y == x) | ((y in s) & (y < x)):
                    if y == x:
                        e: y == x
                        ys: y in s = by(e, xs)
                        yz: y < z = linarith
                        i2: (y in s) & (y < z) = auto
                    elif (y in s) & (y < x):
                        yx: y < x = auto
                        yz: y < z = linarith
                        i2: (y in s) & (y < z) = auto
                d1: (y in {y for y in nat if (y in s) & (y < z)}) == ((y in s) & (y < z)) = L.member_collect
                d2: (y in {y for y in nat if (y in s) & (y < x)}) == ((y in s) & (y < x)) = L.member_collect
                d3: (y in insert(x, {y for y in nat if (y in s) & (y < x)})) == ((y == x) | (y in {y for y in nat if (y in s) & (y < x)})) = L.member_insert
                mem: (y in {y for y in nat if (y in s) & (y < z)}) == (y in insert(x, {y for y in nat if (y in s) & (y < x)})) = auto
            eq: {y for y in nat if (y in s) & (y < z)} == insert(x, {y for y in nat if (y in s) & (y < x)}) = L.member_ext
            for y in {y for y in nat if (y in s) & (y < x)}:
                mc: (y in {y for y in nat if (y in s) & (y < x)}) == ((y in s) & (y < x)) = L.member_collect
                yl: y < x = auto
                mm: y in {y for y in nat if y < x} = L.member_collect
            sub: {y for y in nat if (y in s) & (y < x)} <= {y for y in nat if y < x} = L.subsetI
            fin0: finite({y for y in nat if y < x}) = L.finite_natseg_lt
            fin: finite({y for y in nat if (y in s) & (y < x)}) = L.finite_subset
            if x in {y for y in nat if (y in s) & (y < x)}:
                mx: (x in {y for y in nat if (y in s) & (y < x)}) == ((x in s) & (x < x)) = L.member_collect
                lt: x < x = auto
                nlt: ~(x < x) = by(L.not_lt, L.less_eq_refl)
                f: False = auto
            new: ~(x in {y for y in nat if (y in s) & (y < x)}) = auto
            size: (card({y for y in nat if (y in s) & (y < z)}) == card(insert(x, {y for y in nat if (y in s) & (y < x)}))
                   == IF(x in {y for y in nat if (y in s) & (y < x)}, card({y for y in nat if (y in s) & (y < x)}), Suc(card({y for y in nat if (y in s) & (y < x)})))
                   == Suc(card({y for y in nat if (y in s) & (y < x)})) == Suc(m) == m + 1) = by(eq, L.card_insert, L.if_not_P, hx, auto)
            both: (z in s) & (card({y for y in nat if (y in s) & (y < z)}) == m + 1) = auto
            return by(witness=z)


@theorem(theory="misc")
def infinite_enumerate_weak(s: Set[nat]):
    given(hs=infinite(s))
    show(any(all(all(r(m) < r(n) for n in nat if m < n) for m in nat) & all(r(n) in s for n in nat) for r in sequences))
    for n in nat:
        nth: any((x in s) & (card({y for y in nat if (y in s) & (y < x)}) == n) for x in nat) = infinite_nth_exists
    nths: all(any((x in s) & (card({y for y in nat if (y in s) & (y < x)}) == n) for x in nat) for n in nat)
    pick = L.skolem_thm(nths)
    r = choose(pick)
    for n in nat:
        both: (r(n) in s) & (card({y for y in nat if (y in s) & (y < r(n))}) == n) = auto
        mem: r(n) in s = auto
    for n in nat:
        both2: (r(n) in s) & (card({y for y in nat if (y in s) & (y < r(n))}) == n) = auto
        size: card({y for y in nat if (y in s) & (y < r(n))}) == n = auto
    for m in nat:
        for n in nat:
            if m < n:
                if r(m) < r(n):
                    lt: r(m) < r(n)
                else:
                    le: r(n) <= r(m) = linarith
                    for y in {y for y in nat if (y in s) & (y < r(n))}:
                        c1: (y in {y for y in nat if (y in s) & (y < r(n))}) == ((y in s) & (y < r(n))) = L.member_collect
                        c2: (y in {y for y in nat if (y in s) & (y < r(m))}) == ((y in s) & (y < r(m))) = L.member_collect
                        y1: y < r(n) = auto
                        y2: y < r(m) = linarith
                        ym: y in {y for y in nat if (y in s) & (y < r(m))} = auto
                    sub: {y for y in nat if (y in s) & (y < r(n))} <= {y for y in nat if (y in s) & (y < r(m))} = L.subsetI
                    for y in {y for y in nat if (y in s) & (y < r(m))}:
                        c3: (y in {y for y in nat if (y in s) & (y < r(m))}) == ((y in s) & (y < r(m))) = L.member_collect
                        y3: y < r(m) = auto
                        y4: y in {y for y in nat if y < r(m)} = L.member_collect
                    sub2: {y for y in nat if (y in s) & (y < r(m))} <= {y for y in nat if y < r(m)} = L.subsetI
                    fin0: finite({y for y in nat if y < r(m)}) = L.finite_natseg_lt
                    fin: finite({y for y in nat if (y in s) & (y < r(m))}) = L.finite_subset
                    cards: card({y for y in nat if (y in s) & (y < r(n))}) <= card({y for y in nat if (y in s) & (y < r(m))}) = L.card_subset
                    cn: card({y for y in nat if (y in s) & (y < r(n))}) == n = size
                    cm: card({y for y in nat if (y in s) & (y < r(m))}) == m = size
                    lt: r(m) < r(n) = linarith
    res: all(all(r(m) < r(n) for n in nat if m < n) for m in nat) & all(r(n) in s for n in nat) = auto
    return by(witness=r)


@theorem(theory="misc")
def infinite_enumerate_eq_alt(s: Set[nat]):
    show(infinite(s) == any(all(all(r(m) < r(n) for n in nat if m < n) for m in nat) & all(r(n) in s for n in nat) for r in sequences))
    if infinite(s):
        fwd: any(all(all(r(m) < r(n) for n in nat if m < n) for m in nat) & all(r(n) in s for n in nat) for r in sequences) = L.infinite_enumerate_weak
    if any(all(all(r(m) < r(n) for n in nat if m < n) for m in nat) & all(r(n) in s for n in nat) for r in sequences):
        hyp: any(all(all(r(m) < r(n) for n in nat if m < n) for m in nat) & all(r(n) in s for n in nat) for r in sequences)
        r = choose(hyp)
        inc: all(all(r(m) < r(n) for n in nat if m < n) for m in nat) = L.conjD1
        mem: all(r(n) in s for n in nat) = L.conjD2
        for N in nat:
            bigger: all(n <= r(n) for n in nat) = L.monotone_bigger
            big: N <= r(N) = bigger
            ins: r(N) in s = mem
            both: (N <= r(N)) & (r(N) in s) = auto
            ex: any((N <= n) & (n in s) for n in nat) = by(witness=r(N))
        bwd: infinite(s) = L.nat_infinite_eq
    return auto


@theorem(theory="misc")
def running_max_exists(s: Fn[nat, real], N: nat, n: nat):
    show(any((N <= j) & ((j <= N + n) & all(implies(N <= k, implies(k <= N + n, s(k) <= s(j))) for k in nat)) for j in nat))
    match n:
        case 0:
            for k in nat:
                if N <= k:
                    if k <= N + 0:
                        e: k == N = linarith
                        le: s(k) <= s(N) = by(e, L.real_le_refl)
            b1: N <= N = linarith
            b2: N <= N + 0 = linarith
            both: (N <= N) & ((N <= N + 0) & all(implies(N <= k, implies(k <= N + 0, s(k) <= s(N))) for k in nat)) = auto
            return by(witness=N)
        case Suc(m):
            ih = running_max_exists(s, N, m)
            j = choose(ih)
            jN: N <= j = auto
            jm: j <= N + m = auto
            mx: all(implies(N <= k, implies(k <= N + m, s(k) <= s(j))) for k in nat) = auto
            if s(N + (m + 1)) <= s(j):
                last: s(N + (m + 1)) <= s(j)
                for k in nat:
                    if N <= k:
                        if k <= N + (m + 1):
                            if k <= N + m:
                                le: s(k) <= s(j) = mx
                            else:
                                e: k == N + (m + 1) = linarith
                                le: s(k) <= s(j) = by(e, last)
                j2: j <= N + (m + 1) = linarith
                all1: (N <= j) & ((j <= N + (m + 1)) & all(implies(N <= k, implies(k <= N + (m + 1), s(k) <= s(j))) for k in nat)) = auto
                res: any((N <= j) & ((j <= N + (m + 1)) & all(implies(N <= k, implies(k <= N + (m + 1), s(k) <= s(j))) for k in nat)) for j in nat) = by(witness=j)
            else:
                for k in nat:
                    if N <= k:
                        if k <= N + (m + 1):
                            if k <= N + m:
                                l0: s(k) <= s(j) = mx
                                le: s(k) <= s(N + (m + 1)) = linarith
                            else:
                                e: k == N + (m + 1) = linarith
                                le: s(k) <= s(N + (m + 1)) = by(e, L.real_le_refl)
                b3: N <= N + (m + 1) = linarith
                b4: N + (m + 1) <= N + (m + 1) = linarith
                all2: (N <= N + (m + 1)) & ((N + (m + 1) <= N + (m + 1)) & all(implies(N <= k, implies(k <= N + (m + 1), s(k) <= s(N + (m + 1)))) for k in nat)) = auto
                res: any((N <= j) & ((j <= N + (m + 1)) & all(implies(N <= k, implies(k <= N + (m + 1), s(k) <= s(j))) for k in nat)) for j in nat) = by(witness=N + (m + 1))


@theorem(theory="misc")
def monotone_subsequence(s: Fn[nat, real]):
    show(any(all(all(r(m) < r(n) for n in nat if m < n) for m in nat) & (all(all(s(r(m)) <= s(r(n)) for n in nat if m < n) for m in nat) | all(all(s(r(n)) <= s(r(m)) for n in nat if m < n) for m in nat)) for r in sequences))
    # peaks: positions no later term exceeds
    if infinite({p for p in nat if all(s(n) <= s(p) for n in nat if p < n)}):
        en: any(all(all(r(m) < r(n) for n in nat if m < n) for m in nat) & all(r(n) in {p for p in nat if all(s(n) <= s(p) for n in nat if p < n)} for n in nat) for r in sequences) = L.infinite_enumerate_weak
        r = choose(en)
        inc: all(all(r(m) < r(n) for n in nat if m < n) for m in nat) = L.conjD1
        mem: all(r(n) in {p for p in nat if all(s(n) <= s(p) for n in nat if p < n)} for n in nat) = L.conjD2
        for m in nat:
            for n in nat:
                if m < n:
                    lt: r(m) < r(n) = inc
                    mm: r(m) in {p for p in nat if all(s(n) <= s(p) for n in nat if p < n)} = mem
                    mc: (r(m) in {p for p in nat if all(s(n) <= s(p) for n in nat if p < n)}) == all(s(n) <= s(r(m)) for n in nat if r(m) < n) = L.member_collect
                    pk: all(s(n) <= s(r(m)) for n in nat if r(m) < n) = auto
                    le: s(r(n)) <= s(r(m)) = pk
        both: all(all(r(m) < r(n) for n in nat if m < n) for m in nat) & (all(all(s(r(m)) <= s(r(n)) for n in nat if m < n) for m in nat) | all(all(s(r(n)) <= s(r(m)) for n in nat if m < n) for m in nat)) = auto
        return by(witness=r)
    else:
        # finitely many peaks: beyond N no position is a peak, and the running records are infinite
        fin: finite({p for p in nat if all(s(n) <= s(p) for n in nat if p < n)}) = by(auto, L.infinite_def)
        bd: any(all(implies(p in {p for p in nat if all(s(n) <= s(p) for n in nat if p < n)}, p <= a) for p in nat) for a in nat) = L.nat_finite
        a = choose(bd)
        for j in nat:
            if a < j:
                mc: (j in {p for p in nat if all(s(n) <= s(p) for n in nat if p < n)}) == all(s(n) <= s(j) for n in nat if j < n) = L.member_collect
                if all(s(n) <= s(j) for n in nat if j < n):
                    jin: j in {p for p in nat if all(s(n) <= s(p) for n in nat if p < n)} = auto
                    ja: j <= a = auto
                    nja: ~(j <= a) = by(L.not_le, a < j)
                    f: False = auto
                np: ~all(s(n) <= s(j) for n in nat if j < n) = auto
                if any((j < n) & (s(j) < s(n)) for n in nat):
                    up: any((j < n) & (s(j) < s(n)) for n in nat)
                else:
                    for n in nat:
                        if j < n:
                            if s(j) < s(n):
                                pr: (j < n) & (s(j) < s(n)) = auto
                                exn: any((j < n) & (s(j) < s(n)) for n in nat) = by(witness=n)
                                le: s(n) <= s(j) = auto
                            else:
                                le: s(n) <= s(j) = linarith
                    up: any((j < n) & (s(j) < s(n)) for n in nat) = auto
        beyond: all(implies(a < j, any((j < n) & (s(j) < s(n)) for n in nat)) for j in nat)
        for M in nat:
            mx: any((a + 1 <= j) & ((j <= a + 1 + M) & all(implies(a + 1 <= k, implies(k <= a + 1 + M, s(k) <= s(j))) for k in nat)) for j in nat) = running_max_exists
            j = choose(mx)
            aj: a < j = linarith
            top: all(implies(a + 1 <= k, implies(k <= a + 1 + M, s(k) <= s(j))) for k in nat) = auto
            up2: any((j < n) & (s(j) < s(n)) for n in nat) = beyond
            least: any(((j < n) & (s(j) < s(n))) & all(implies(k < n, ~((j < k) & (s(j) < s(k)))) for k in nat) for n in nat) = by(L.nat_WOP(P=lambda n: (j < n) & (s(j) < s(n))), up2)
            i = choose(least)
            ji: j < i = auto
            si: s(j) < s(i) = auto
            first: all(implies(k < i, ~((j < k) & (s(j) < s(k)))) for k in nat) = auto
            for k in nat:
                if a < k:
                    if k < i:
                        a1: a + 1 <= k = linarith
                        if k <= a + 1 + M:
                            t1: s(k) <= s(j) = top
                            le: s(k) <= s(i) = linarith
                        else:
                            jk: j < k = linarith
                            nk: ~((j < k) & (s(j) < s(k))) = first
                            if s(k) <= s(j):
                                le: s(k) <= s(i) = linarith
                            else:
                                sj: s(j) < s(k) = linarith
                                le: s(k) <= s(i) = auto
            ai: a < i = linarith
            if i <= a + 1 + M:
                a2: a + 1 <= i = linarith
                t2: s(i) <= s(j) = top
                nt2: ~(s(i) <= s(j)) = by(L.real_not_leq, si)
                Mi: M <= i = auto
            else:
                Mi: M <= i = linarith
            rec: (a < i) & all(implies(a < k, implies(k < i, s(k) <= s(i))) for k in nat) = auto
            iin: i in {i for i in nat if (a < i) & all(implies(a < k, implies(k < i, s(k) <= s(i))) for k in nat)} = L.member_collect
            pr2: (M <= i) & (i in {i for i in nat if (a < i) & all(implies(a < k, implies(k < i, s(k) <= s(i))) for k in nat)}) = auto
            unb: any((M <= i) & (i in {i for i in nat if (a < i) & all(implies(a < k, implies(k < i, s(k) <= s(i))) for k in nat)}) for i in nat) = by(witness=i)
        infr: infinite({i for i in nat if (a < i) & all(implies(a < k, implies(k < i, s(k) <= s(i))) for k in nat)}) = L.nat_infinite_eq
        en: any(all(all(r(m) < r(n) for n in nat if m < n) for m in nat) & all(r(n) in {i for i in nat if (a < i) & all(implies(a < k, implies(k < i, s(k) <= s(i))) for k in nat)} for n in nat) for r in sequences) = L.infinite_enumerate_weak
        r = choose(en)
        inc: all(all(r(m) < r(n) for n in nat if m < n) for m in nat) = L.conjD1
        mem: all(r(n) in {i for i in nat if (a < i) & all(implies(a < k, implies(k < i, s(k) <= s(i))) for k in nat)} for n in nat) = L.conjD2
        for n in nat:
            mm: r(n) in {i for i in nat if (a < i) & all(implies(a < k, implies(k < i, s(k) <= s(i))) for k in nat)} = mem
            mc: (r(n) in {i for i in nat if (a < i) & all(implies(a < k, implies(k < i, s(k) <= s(i))) for k in nat)}) == ((a < r(n)) & all(implies(a < k, implies(k < r(n), s(k) <= s(r(n)))) for k in nat)) = L.member_collect
            rec2: (a < r(n)) & all(implies(a < k, implies(k < r(n), s(k) <= s(r(n)))) for k in nat) = auto
        recs: all((a < r(n)) & all(implies(a < k, implies(k < r(n), s(k) <= s(r(n)))) for k in nat) for n in nat)
        for m in nat:
            for n in nat:
                if m < n:
                    lt: r(m) < r(n) = inc
                    rm: (a < r(m)) & all(implies(a < k, implies(k < r(m), s(k) <= s(r(m)))) for k in nat) = recs
                    rn: (a < r(n)) & all(implies(a < k, implies(k < r(n), s(k) <= s(r(n)))) for k in nat) = recs
                    am: a < r(m) = L.conjD1(rm)
                    rk: all(implies(a < k, implies(k < r(n), s(k) <= s(r(n)))) for k in nat) = L.conjD2(rn)
                    le: s(r(m)) <= s(r(n)) = rk
        both: all(all(r(m) < r(n) for n in nat if m < n) for m in nat) & (all(all(s(r(m)) <= s(r(n)) for n in nat if m < n) for m in nat) | all(all(s(r(n)) <= s(r(m)) for n in nat if m < n) for m in nat)) = auto
        return by(witness=r)


@theorem(theory="misc")
def convergent_bounded_increasing(s: Fn[nat, real], b: real):
    given(mono=all(all(s(m) <= s(n) for n in nat if m <= n) for m in nat), bd=all(abs(s(n)) <= b for n in nat))
    show(any(all(implies(0 < e, any(all(implies(N <= n, abs(s(n) - l) < e) for n in nat) for N in nat)) for e in real) for l in real))
    for n in nat:
        same: s(n) == s(n) = auto
        ex: any(s(n) == s(k) for k in nat) = by(witness=n)
        mem: s(n) in {x for x in real if any(x == s(k) for k in nat)} = L.member_collect
    for x in {x for x in real if any(x == s(k) for k in nat)}:
        mc: (x in {x for x in real if any(x == s(k) for k in nat)}) == any(x == s(k) for k in nat) = L.member_collect
        ex2: any(x == s(k) for k in nat) = auto
        k = choose(ex2)
        bk: abs(s(k)) <= b = bd
        ub: x <= b = linarith
    bounded: any(all(x <= b for x in {x for x in real if any(x == s(k) for k in nat)}) for b in real) = by(witness=b)
    s0: s(0) in {x for x in real if any(x == s(k) for k in nat)} = mem
    if {x for x in real if any(x == s(k) for k in nat)} == set():
        bad: s(0) in Set[real]() = by({x for x in real if any(x == s(k) for k in nat)} == set(), s0)
        no: ~(s(0) in Set[real]()) = L.member_empty
        f: False = auto
    ne: {x for x in real if any(x == s(k) for k in nat)} != set() = L.negI
    lub: all(x <= sup({x for x in real if any(x == s(k) for k in nat)}) for x in {x for x in real if any(x == s(k) for k in nat)}) & all(implies(all(x <= b for x in {x for x in real if any(x == s(k) for k in nat)}), sup({x for x in real if any(x == s(k) for k in nat)}) <= b) for b in real) = L.sup
    above: all(x <= sup({x for x in real if any(x == s(k) for k in nat)}) for x in {x for x in real if any(x == s(k) for k in nat)}) = L.conjD1
    for e in real:
        if 0 < e:
            c: sup({x for x in real if any(x == s(k) for k in nat)}) - e < sup({x for x in real if any(x == s(k) for k in nat)}) = linarith
            near: any((x in {x for x in real if any(x == s(k) for k in nat)}) & (sup({x for x in real if any(x == s(k) for k in nat)}) - e < x) for x in real) = L.sup_approach
            x = choose(near)
            xin: x in {x for x in real if any(x == s(k) for k in nat)} = auto
            xl: sup({x for x in real if any(x == s(k) for k in nat)}) - e < x = auto
            mc: (x in {x for x in real if any(x == s(k) for k in nat)}) == any(x == s(k) for k in nat) = L.member_collect
            ex3: any(x == s(k) for k in nat) = auto
            N = choose(ex3)
            for n in nat:
                if N <= n:
                    up: s(N) <= s(n) = mono
                    sn: s(n) in {x for x in real if any(x == s(k) for k in nat)} = mem
                    lo: s(n) <= sup({x for x in real if any(x == s(k) for k in nat)}) = above
                    close: abs(s(n) - sup({x for x in real if any(x == s(k) for k in nat)})) < e = linarith
            res: any(all(implies(N <= n, abs(s(n) - sup({x for x in real if any(x == s(k) for k in nat)})) < e) for n in nat) for N in nat) = by(witness=N)
    return by(witness=sup({x for x in real if any(x == s(k) for k in nat)}))
