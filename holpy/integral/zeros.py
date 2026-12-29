"""Polynomials in one variable, and all zeros of an expression in an interval."""

import math
from fractions import Fraction
from typing import List, Optional

from holpy.integral import expr
from holpy.integral.conditions import Conditions
from holpy.integral.expr import Const, Expr, Fun, NEG_INF, POS_INF, Var

ZERO, ONE = Const(0), Const(1)

# Highest degree for which coefficients are computed
MAX_DEGREE = 50


def coefficients(e: Expr, var: str, conds: Conditions) -> Optional[List[Expr]]:
    """The coefficients c with e = c[0] + c[1] * var + c[2] * var ^ 2 + ..., without zeros at the end.

    The coefficients do not contain var. The result is None if e is not written as a polynomial.
    """
    from holpy.integral.poly import normalize

    def trim(c: List[Expr]) -> List[Expr]:
        c = [normalize(a, conds) for a in c]
        while c and c[-1] == ZERO:
            c.pop()
        return c

    def add(a: List[Expr], b: List[Expr]) -> List[Expr]:
        n = max(len(a), len(b))
        a, b = a + [ZERO] * (n - len(a)), b + [ZERO] * (n - len(b))
        return trim([x + y for x, y in zip(a, b)])

    def mul(a: List[Expr], b: List[Expr]) -> List[Expr]:
        res = [ZERO] * max(len(a) + len(b) - 1, 0)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                res[i + j] = res[i + j] + x * y
        return trim(res)

    def rec(e: Expr) -> Optional[List[Expr]]:
        if not e.contains_var(var):
            return trim([e])
        if e.is_var():
            return [ZERO, ONE]
        if e.is_uminus():
            a = rec(e.args[0])
            return None if a is None else trim([-x for x in a])
        if e.is_plus() or e.is_minus() or e.is_times():
            a, b = rec(e.args[0]), rec(e.args[1])
            if a is None or b is None or len(a) + len(b) > MAX_DEGREE:
                return None
            if e.is_times():
                return mul(a, b)
            return add(a, b if e.is_plus() else [-x for x in b])
        if e.is_divides() and not e.args[1].contains_var(var):
            a = rec(e.args[0])
            return None if a is None else trim([x / e.args[1] for x in a])
        if e.is_power() and e.args[1].is_const() and e.args[1].val == int(e.args[1].val) and e.args[1].val > 0:
            a = rec(e.args[0])
            n = int(e.args[1].val)
            if a is None or len(a) * n > MAX_DEGREE:
                return None
            res = [ONE]
            for _ in range(n):
                res = mul(res, a)
            return res
        return None

    return rec(e)


def from_coefficients(c: List[Expr], var: str) -> Expr:
    res = ZERO
    for i, a in enumerate(c):
        if a != ZERO:
            term = a if i == 0 else a * (Var(var) if i == 1 else Var(var) ^ Const(i))
            res = term if res == ZERO else res + term
    return res


def divide(num: List[Expr], denom: List[Expr], conds: Conditions):
    """Quotient and remainder of two polynomials. The last coefficient of denom must not be 0."""
    from holpy.integral.poly import normalize
    rest, quotient = list(num), [ZERO] * max(len(num) - len(denom) + 1, 0)
    for i in reversed(range(len(quotient))):
        q = normalize(rest[i + len(denom) - 1] / denom[-1], conds)
        quotient[i] = q
        for j, d in enumerate(denom):
            rest[i + j] = normalize(rest[i + j] - q * d, conds)
    while rest and rest[-1] == ZERO:
        rest.pop()
    return quotient, rest


def polynomial_zeros(c: List[Expr], conds: Conditions) -> Optional[List[Expr]]:
    """All real zeros of the polynomial with coefficients c, which must be numbers. None if not found."""
    from holpy.integral.poly import normalize

    def sqrt(e: Expr) -> Expr:
        return normalize(Fun('sqrt', e), conds)

    def rational(e: Expr) -> Optional[Fraction]:
        if e.is_uminus() and e.args[0].is_const():
            return -Fraction(e.args[0].val)
        return Fraction(e.val) if e.is_const() else None

    if len(c) == 0 or not all(a.is_evaluable() for a in c):
        return None
    if len(c) == 1:
        return []
    if c[0] == ZERO:
        rest = polynomial_zeros(c[1:], conds)
        return None if rest is None else [ZERO] + rest
    if len(c) == 2:
        return [normalize(-c[0] / c[1], conds)]
    if len(c) == 3:
        disc = normalize(c[1] ^ Const(2), conds) if c[1] != ZERO else ZERO
        disc = normalize(disc - 4 * c[0] * c[2], conds)
        if disc == ZERO:
            return [normalize(-c[1] / (2 * c[2]), conds)]
        value = expr.eval_expr(disc)
        if abs(value) < 1e-12:
            return None
        return [] if value < 0 else [normalize((s * sqrt(disc) - c[1]) / (2 * c[2]), conds)
                                     for s in (Const(-1), ONE)]
    if all(a == ZERO for a in c[1::2]):
        squares = polynomial_zeros(c[::2], conds)
        if squares is None:
            return None
        res = []
        for t in squares:
            if t == ZERO:
                res.append(ZERO)
            elif expr.eval_expr(t) > 0:
                res += [normalize(-sqrt(t), conds), sqrt(t)]
        return res
    # Split off a rational zero p / q: p divides the first and q the last coefficient
    fractions = [rational(a) for a in c]
    if any(a is None for a in fractions):
        return None
    scale = math.lcm(*(a.denominator for a in fractions))
    first, last = abs(int(fractions[0] * scale)), abs(int(fractions[-1] * scale))
    if max(first, last) > 10 ** 5:
        return None
    for p in (p for p in range(1, first + 1) if first % p == 0):
        for q in (q for q in range(1, last + 1) if last % q == 0):
            for x in (Fraction(p, q), Fraction(-p, q)):
                if sum(a * x ** i for i, a in enumerate(fractions)) == 0:
                    quotient, _ = divide(c, [Const(-x), ONE], conds)
                    rest = polynomial_zeros(quotient, conds)
                    return None if rest is None else [Const(x)] + rest
    return None


def zeros(f: Expr, var: str, lower: Expr, upper: Expr, conds: Conditions) -> Optional[List[Expr]]:
    """All zeros of f strictly between the numbers lower and upper, in increasing order.

    None if they are not known to be all found.
    """
    from holpy.integral.poly import normalize
    if not (lower.is_evaluable() and upper.is_evaluable()):
        return None
    low, high = expr.eval_expr(lower), expr.eval_expr(upper)

    def linear_zeros(u: Expr, offset: Expr) -> Optional[List[Expr]]:
        """Zeros of u - (offset + k * pi) for the integers k, where u is linear in var."""
        c = coefficients(u, var, conds)
        if c is None or len(c) != 2 or not all(a.is_evaluable() for a in c) or \
                math.isinf(low) or math.isinf(high):
            return None
        a, b, d = (expr.eval_expr(t) for t in (c[1], c[0], offset))
        ends = sorted((t * a + b - d) / math.pi for t in (low, high))
        if ends[1] - ends[0] > 1000:
            return None
        return [normalize((offset + Const(k) * expr.pi - c[0]) / c[1], conds)
                for k in range(math.floor(ends[0]), math.ceil(ends[1]) + 1)]

    def rec(f: Expr) -> Optional[List[Expr]]:
        if not f.contains_var(var):
            return [] if conds.is_nonzero(f) else None
        c = coefficients(f, var, conds)
        if c is not None:
            return polynomial_zeros(c, conds)
        if f.is_uminus():
            return rec(f.args[0])
        if f.is_times():
            a, b = rec(f.args[0]), rec(f.args[1])
            return None if a is None or b is None else a + b
        if f.is_divides():
            return rec(f.args[0])
        if f.is_power() and f.args[1].is_const():
            return rec(f.args[0]) if f.args[1].val > 0 else []
        if f.is_fun() and len(f.args) == 1:
            u, = f.args
            if f.func_name in ('sin', 'tan'):
                return linear_zeros(u, ZERO)
            if f.func_name in ('cos', 'cot'):
                return linear_zeros(u, expr.pi / 2)
            if f.func_name in ('exp', 'sec', 'csc'):
                return []
            if f.func_name == 'log':
                return rec(u - 1)
            if f.func_name in ('abs', 'sqrt', 'atan', 'asin'):
                return rec(u)
        if f.is_plus() or f.is_minus():
            # g(u) + d = 0 for an increasing function g
            a, b = f.args
            if a.contains_var(var) and not b.contains_var(var):
                g, d = a, b if f.is_plus() else -b
            elif b.contains_var(var) and not a.contains_var(var):
                g, d = b, a if f.is_plus() else -a
            else:
                return None
            if g.is_uminus():
                g, d = g.args[0], -d
            value = normalize(-d, conds)
            if g.is_fun() and value.is_evaluable():
                if g.func_name == 'log':
                    return rec(g.args[0] - expr.exp(value))
                if g.func_name == 'exp' and conds.is_positive(value):
                    return rec(g.args[0] - expr.log(value))
                if g.func_name == 'exp' and conds.is_not_positive(value):
                    return []
        return None

    found = rec(f)
    if found is None:
        return None
    res = []
    for x in found:
        if not x.is_evaluable():
            return None
        if any(normalize(x - y, conds) == ZERO for y in res):
            continue
        value = expr.eval_expr(x)
        for end, bound in ((low, lower), (high, upper)):
            if abs(value - end) < 1e-9 and normalize(x - bound, conds) != ZERO:
                return None
        if low + 1e-9 < value < high - 1e-9:
            res.append(x)
    return sorted(res, key=expr.eval_expr)


def sign_between(f: Expr, var: str, lower: Expr, upper: Expr) -> Optional[int]:
    """Sign of f between two numbers, where f is continuous without zeros. None if it is not clear."""
    low, high = expr.eval_expr(lower), expr.eval_expr(upper)
    if lower == NEG_INF:
        x = min(high, 0) - 1
    elif upper == POS_INF:
        x = max(low, 0) + 1
    else:
        x = (low + high) / 2
    x = Fraction(x).limit_denominator(10 ** 9)
    if not low < x < high:
        return None
    value = expr.eval_expr(f.subst(var, Const(x)))
    if isinstance(value, complex) or abs(value) < 1e-9:
        return None
    return 1 if value > 0 else -1
