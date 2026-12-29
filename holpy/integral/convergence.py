"""Uniform convergence of integrals and series.

An integral may be exchanged with a limit, a derivative or a sum only under conditions. This module
decides sufficient conditions, from the expressions alone and without numerical sampling:

- *Limit and value at a point.* If f(x, p) is continuous for x between the bounds and p in a set P,
  and INT x. f(x, p) converges uniformly for p in every compact part of P, then the integral is a
  continuous function of p on P.
- *Derivative.* If moreover the integral of D p. f(x, p) converges uniformly in the same way and P is
  open, then the derivative of the integral is the integral of the derivative.
- *Sum.* The sum and the integral can be exchanged if the terms have one sign (Tonelli), if the
  partial sums have an integrable bound (dominated convergence), or if the sum is finite.

Uniform convergence is shown at each end of the integral by a bound C * s ^ p * L ^ q, where s is the
distance to the end (or 1 / x at infinity) and L = abs(log(s)), and at infinity also by Dirichlet's
test for sin and cos. C may depend on the compact part of P, but not on the parameter itself.

Everything here errs on one side: NotKnown is raised whenever a condition is not established, also
when the exchange is in fact valid.
"""

from fractions import Fraction
from typing import Iterator, List, NamedTuple, Optional, Tuple

from holpy.integral import expr
from holpy.integral.conditions import Conditions
from holpy.integral.expr import Const, Expr, Fun, NEG_INF, Op, POS_INF, Var


class NotKnown(Exception):
    """A condition that is needed does not follow from what is known."""


# Functions that are continuous, with all their derivatives, where undefined_parts finds no problem.
# (sqrt, asin and acos have derivatives inside their domain only; abs has none at 0.)
CONTINUOUS_FUNCS = ('sin', 'cos', 'tan', 'cot', 'sec', 'csc', 'exp', 'log', 'sqrt', 'abs',
                    'asin', 'acos', 'atan')

# Size of the neighbourhoods. Convergence at an end and limits depend only on values near the point,
# so any positive number is correct here.
EPS = Const(Fraction(1, 1000))

ZERO, ONE = Const(0), Const(1)

# Name of the parameter in which convergence has to be uniform. Other free variables are fixed.
PARAM = "_t"


def _normalize(e: Expr, conds: Conditions) -> Expr:
    from holpy.integral.poly import normalize
    return normalize(e, conds)


def _deriv(var: str, e: Expr, conds: Conditions) -> Expr:
    from holpy.integral.context import Context
    from holpy.integral.rules import deriv
    ctx = Context()
    ctx.extend_condition(conds)
    return deriv(var, e, ctx)


def without(conds: Conditions, *names: str) -> Conditions:
    """The conditions that do not mention the given variables."""
    return Conditions(c for c in conds.data if not any(c.contains_var(name) for name in names))


def extend(conds: Conditions, *new: Expr) -> Conditions:
    res = Conditions(conds)
    for cond in new:
        res.add_condition(cond)
    return res


def factors(e: Expr) -> Tuple[List[Expr], List[Expr]]:
    return expr.decompose_expr_factor(e)


def product(es: List[Expr]) -> Expr:
    res = None
    for e in es:
        res = e if res is None else res * e
    return ONE if res is None else res


def is_defined(e: Expr, names: Tuple[str, ...], conds: Conditions) -> bool:
    """Whether e has a value under conds and is continuous in the variables names."""
    from holpy.integral.rules import undefined_parts

    def rec(e: Expr) -> bool:
        if not any(e.contains_var(name) for name in names):
            return not e.is_inf()
        if e.is_var():
            return True
        if e.is_op():
            return e.op in ('+', '-', '*', '/', '^') and all(rec(arg) for arg in e.args)
        return e.is_fun() and e.func_name in CONTINUOUS_FUNCS and all(rec(arg) for arg in e.args)

    return rec(e) and not undefined_parts(e, conds)


def sign(e: Expr, conds: Conditions) -> Optional[int]:
    """1 if e >= 0 follows from conds, -1 if e <= 0 does, None if neither is known."""
    if conds.is_not_negative(e):
        return 1
    if conds.is_not_positive(e):
        return -1
    if e.is_op():
        if e.is_uminus():
            s = sign(e.args[0], conds)
            return None if s is None else -s
        if e.is_plus() or e.is_minus():
            s, t = sign(e.args[0], conds), sign(e.args[1], conds)
            if e.is_minus() and t is not None:
                t = -t
            return s if s == t else None
        if e.is_times() or e.is_divides():
            s, t = sign(e.args[0], conds), sign(e.args[1], conds)
            return None if s is None or t is None else s * t
        if e.is_power():
            if sign(e.args[0], conds) == 1:
                return 1
            if e.args[1].is_const() and e.args[1].val == int(e.args[1].val):
                return 1 if e.args[1].val % 2 == 0 else sign(e.args[0], conds)
    if e.is_fun() and e.func_name in ('exp', 'abs', 'sqrt'):
        return 1
    if e.is_fun() and e.func_name == 'atan':
        return sign(e.args[0], conds)
    return None


class Order(NamedTuple):
    """Size of an expression f as s goes to 0 from above, for the parameters in a compact set.

    upper: abs(f) <= C * sum of s ^ p * L ^ q over the pairs (p, q), where L = abs(log(s)).
        None stands for a bound by every power of s. The empty list means f = 0.
    lower: abs(f) >= c * s ^ p * L ^ q with c > 0, or None if there is no such bound.
    sign: 1 if f >= 0 for small s, -1 if f <= 0, None if not known.
    """
    upper: Optional[List[Tuple[Expr, Fraction]]]
    lower: Optional[Tuple[Expr, Fraction]]
    sign: Optional[int]


BOUNDED = (ZERO, Fraction(0))


class Asymptotics:
    """Order of expressions in the variable s as s goes to 0 from above."""

    def __init__(self, s: str, conds: Conditions):
        self.s = s
        self.conds = extend(conds, Op(">", Var(s), ZERO), Op("<", Var(s), EPS))

    def norm(self, e: Expr) -> Expr:
        return _normalize(e, self.conds)

    def positive(self, p: Expr) -> bool:
        return self.conds.is_positive(p)

    def smaller(self, a, b) -> bool:
        """Whether s ^ p * L ^ q goes to 0 faster for a = (p, q) than for b."""
        diff = self.norm(a[0] - b[0])
        return diff == ZERO and a[1] < b[1] or self.positive(diff)

    def goes_to_zero(self, order: Order) -> bool:
        return order.upper is None or \
            all(self.positive(p) or p == ZERO and q < 0 for p, q in order.upper)

    def is_bounded(self, order: Order) -> bool:
        return order.upper is None or all(
            self.positive(p) or q <= 0 and self.conds.is_not_negative(p) for p, q in order.upper)

    def goes_to_infinity(self, order: Order) -> bool:
        return order.lower is not None and self.positive(self.norm(-order.lower[0]))

    def order(self, e: Expr) -> Order:
        res = self._order(e)
        if res.sign is None:
            res = res._replace(sign=sign(e, self.conds))
        return res

    def _order(self, e: Expr) -> Order:
        if not e.contains_var(self.s):
            if e.is_inf():
                raise NotKnown("%s is not finite" % e)
            if self.norm(e) == ZERO:
                return Order([], None, 1)
            return Order([BOUNDED], BOUNDED if self.conds.is_nonzero(e) else None, None)
        if e.is_var():
            return Order([(ONE, Fraction(0))], (ONE, Fraction(0)), 1)
        if e.is_op():
            if e.is_uminus():
                return self.negate(self.order(e.args[0]))
            if e.is_plus() or e.is_minus():
                return self.order_sum(e)
            if e.is_times():
                return self.times(self.order(e.args[0]), self.order(e.args[1]))
            if e.is_divides():
                return self.times(self.order(e.args[0]), self.power(self.order(e.args[1]), Const(-1), e.args[1]))
            if e.is_power():
                if e.args[1].contains_var(self.s):
                    return self.order(expr.exp(e.args[1] * expr.log(e.args[0])))
                return self.power(self.order(e.args[0]), e.args[1], e.args[0])
        if e.is_fun() and len(e.args) == 1:
            return self.order_fun(e)
        raise NotKnown("no bound for %s" % e)

    @staticmethod
    def negate(a: Order) -> Order:
        return a._replace(sign=None if a.sign is None else -a.sign)

    def times(self, a: Order, b: Order) -> Order:
        def mul(x, y):
            return self.norm(x[0] + y[0]), x[1] + y[1]
        s = None if a.sign is None or b.sign is None else a.sign * b.sign
        if a.upper == [] or b.upper == []:
            return Order([], None, 1)
        upper = None if a.upper is None or b.upper is None else \
            [mul(x, y) for x in a.upper for y in b.upper]
        lower = None if a.lower is None or b.lower is None else mul(a.lower, b.lower)
        return Order(upper, lower, s)

    def power(self, a: Order, r: Expr, base: Expr) -> Order:
        """Order of base ^ r, where a is the order of base and r does not contain s."""
        def raised(x):
            if x[1] == 0:
                return self.norm(x[0] * r), Fraction(0)
            if not r.is_const():
                raise NotKnown("no bound for the power %s of a logarithm" % r)
            return self.norm(x[0] * r), x[1] * Fraction(r.val)

        r = self.norm(r)
        if r.is_uminus() and r.args[0].is_const():
            r = Const(-r.args[0].val)
        if r == ZERO:
            return Order([BOUNDED], BOUNDED, 1)
        # Bounds on both sides that agree carry over to every power
        exact = a.lower is not None and a.upper == [a.lower]
        if exact:
            upper, lower = [raised(a.lower)], raised(a.lower)
        elif self.conds.is_not_negative(r):
            upper = [raised(x) for x in a.upper] if a.upper is not None else None
            if upper is None and not self.positive(r):
                raise NotKnown("no bound for %s ^ %s" % (base, r))
            lower = raised(a.lower) if a.lower is not None else None
        elif self.conds.is_not_positive(r):
            if a.lower is None:
                raise NotKnown("%s is not known to stay away from 0" % base)
            upper = [raised(a.lower)]
            lower = raised(a.upper[0]) if a.upper is not None and len(a.upper) == 1 else None
        else:
            raise NotKnown("the sign of the exponent %s is not known" % r)
        if a.sign == 1:
            s = 1
        elif r.is_const() and r.val == int(r.val):
            s = 1 if r.val % 2 == 0 else a.sign
        else:
            s = None
        return Order(upper, lower, s)

    def order_sum(self, e: Expr) -> Order:
        a, b = (self.rewrite_atan(arg) for arg in e.args)
        e = Op(e.op, a, b)
        taylor = self.taylor(e)
        if taylor is not None and taylor.lower is not None:
            return taylor
        try:
            oa, ob = self.order(a), self.order(b)
        except NotKnown:
            if taylor is None:
                raise
            return taylor
        if e.is_minus():
            ob = self.negate(ob)
        upper = (oa.upper or []) + [x for x in ob.upper or [] if x not in (oa.upper or [])]
        if oa.upper is None and ob.upper is None:
            upper = None
        elif oa.upper is None and not upper or ob.upper is None and not upper:
            upper = None

        def dominates(x: Order, y: Order) -> bool:
            return x.lower is not None and (y.upper is None or all(self.smaller(t, x.lower) for t in y.upper))

        if dominates(oa, ob):
            res = Order(upper, oa.lower, oa.sign)
        elif dominates(ob, oa):
            res = Order(upper, ob.lower, ob.sign)
        elif oa.sign is not None and oa.sign == ob.sign:
            res = Order(upper, oa.lower or ob.lower, oa.sign)
        else:
            res = Order(upper, None, None)
        if res.lower is not None and upper is not None:
            # Drop terms that the lower bound shows to be of no more than the same size
            rest = [x for x in upper if x != res.lower and not self.smaller(x, res.lower)]
            if len(rest) < len(upper):
                res = res._replace(upper=[res.lower] + rest)
        if taylor is not None and res.lower is None and taylor.upper != [BOUNDED]:
            return taylor
        return res

    def rewrite_atan(self, e: Expr) -> Expr:
        """atan(u) = pi / 2 - atan(1 / u) for u > 0 turns a limit at infinity into a value at 0."""
        if e.is_uminus():
            return -self.rewrite_atan(e.args[0])
        if e.is_op() and e.op in ('+', '-'):
            return Op(e.op, *(self.rewrite_atan(arg) for arg in e.args))
        if e.is_fun() and e.func_name == 'atan' and e.contains_var(self.s):
            order = self.order(e.args[0])
            if order.sign is not None and self.goes_to_infinity(order):
                return Const(order.sign) * (expr.pi / 2) - Fun('atan', self.norm(1 / e.args[0]))
        return e

    def order_fun(self, e: Expr) -> Order:
        name, (u,) = e.func_name, e.args
        zero = Fraction(0)
        if name == 'abs':
            return self.order(u)._replace(sign=1)
        if name == 'sqrt':
            return self.power(self.order(u), Const(Fraction(1, 2)), u)._replace(sign=1)
        if name == 'exp':
            powers, rest = self.split_exponent(u)
            if powers:
                # exp(r * log(w) + rest) = w ^ r * exp(rest)
                res = self.order(expr.exp(rest)) if rest is not None else Order([BOUNDED], BOUNDED, 1)
                for w, r in powers:
                    res = self.times(res, self.power(self.order(w), r, w))
                return res._replace(sign=1)
            order = self.order(u)
            if self.is_bounded(order):
                return Order([BOUNDED], BOUNDED, 1)
            if order.sign == -1:
                # exp(-c / s ^ p) goes to 0 faster than every power of s
                return Order(None if self.goes_to_infinity(order) else [BOUNDED], None, 1)
            raise NotKnown("exp(%s) may be unbounded" % u)
        if name == 'log':
            if u.is_power() and sign(u.args[0], self.conds) == 1:
                return self.order(u.args[1] * expr.log(u.args[0]))
            taylor = self.taylor(e)
            if taylor is not None:
                return taylor
            order = self.order(u)
            if order.upper is None or order.lower is None:
                raise NotKnown("no bound for %s" % e)
            p, _ = order.lower
            if order.upper == [order.lower] and (self.positive(p) or self.positive(self.norm(-p))):
                return Order([(ZERO, Fraction(1))], (ZERO, Fraction(1)), -1 if self.positive(p) else 1)
            return Order([(ZERO, Fraction(1)), BOUNDED], None, None)
        if name in ('sin', 'atan'):
            order = self.order(u)
            if self.goes_to_zero(order):
                return order
            if name == 'atan':
                away = order.lower is not None and order.lower[1] >= zero and \
                    self.conds.is_not_positive(order.lower[0])
                return Order([BOUNDED], BOUNDED if away else None, order.sign)
            taylor = self.taylor(e)
            return taylor if taylor is not None else Order([BOUNDED], None, None)
        if name == 'cos':
            order = self.order(u)
            if self.goes_to_zero(order):
                return Order([BOUNDED], BOUNDED, 1)
            taylor = self.taylor(e)
            return taylor if taylor is not None else Order([BOUNDED], None, None)
        if name == 'tan':
            return self.order(expr.sin(u) / expr.cos(u))
        if name == 'cot':
            return self.order(expr.cos(u) / expr.sin(u))
        if name == 'sec':
            return self.order(1 / expr.cos(u))
        if name == 'csc':
            return self.order(1 / expr.sin(u))
        if name in ('asin', 'acos') and self.at_zero(e) is not None:
            return Order([BOUNDED], None, None)
        raise NotKnown("no bound for %s" % e)

    def split_exponent(self, u: Expr) -> Tuple[List[Tuple[Expr, Expr]], Optional[Expr]]:
        """Write u as a sum of r * log(w), where r does not contain s, and a rest without such terms."""
        powers, rest = [], []

        def rec(e: Expr, positive: bool):
            if e.is_uminus():
                return rec(e.args[0], not positive)
            if e.is_plus() or e.is_minus():
                rec(e.args[0], positive)
                return rec(e.args[1], positive if e.is_plus() else not positive)
            num, denom = factors(e)
            varying = [g for g in num + denom if g.contains_var(self.s)]
            if len(varying) == 1 and varying[0] in num and varying[0].is_fun() and varying[0].func_name == 'log':
                r = product([g for g in num if g != varying[0]])
                if denom:
                    r = r / product(denom)
                powers.append((varying[0].args[0], r if positive else -r))
            else:
                rest.append(e if positive else -e)

        rec(u, True)
        total = None
        for e in rest:
            total = e if total is None else total + e
        return powers, total

    def at_zero(self, e: Expr) -> Optional[Expr]:
        """Value of e at s = 0, if e is continuous there for all parameters."""
        names = tuple(e.get_vars())
        conds = without(self.conds, self.s)
        try:
            value = e.subst(self.s, ZERO)
            if not is_defined(e, names, self.conds) or not is_defined(value, names, conds):
                return None
            return _normalize(value, conds)
        except (ArithmeticError, AssertionError, NotImplementedError, ValueError, TypeError):
            return None

    def taylor(self, e: Expr) -> Optional[Order]:
        """Order from the first derivative that is not 0 at s = 0.

        If the derivatives below k are 0 at s = 0 and derivative k is continuous up to s = 0, then
        abs(e) <= C * s ^ k. If derivative k is not 0 at s = 0, e has that size and its sign.
        """
        conds = without(self.conds, self.s)
        res = None
        for k in range(5):
            try:
                e = self.norm(e if k == 0 else _deriv(self.s, e, self.conds))
            except (ArithmeticError, AssertionError, NotImplementedError, ValueError, TypeError):
                return res
            value = self.at_zero(e)
            if value is None:
                return res
            size = (Const(k), Fraction(0))
            if value != ZERO:
                if conds.is_nonzero(value):
                    return Order([size], size, sign(value, conds))
                return Order([size], None, None)
            res = Order([size], None, None)
            if e == ZERO:
                return Order([], None, 1)
        return res


def ends(var: str, lower: Expr, upper: Expr) -> Iterator[Tuple[Expr, bool]]:
    """The substitutions x = x(s) that take the ends of the interval to s = 0.

    The second component is whether the end is infinite.
    """
    s = Var("_s")
    for end, side in ((lower, 1), (upper, -1)):
        if end == POS_INF:
            yield 1 / s, True
        elif end == NEG_INF:
            yield -1 / s, True
        else:
            yield (end + s if side == 1 else end - s) if end != ZERO else (s if side == 1 else -s), False


def check_end(f: Expr, var: str, point: Expr, infinite: bool, conds: Conditions, absolute: bool = True):
    """Check that the integral of f converges uniformly at one end, where var = point(s).

    Raises NotKnown otherwise.
    """
    conds = without(conds, var)
    asym = Asymptotics("_s", conds)
    try:
        upper = asym.order(f.subst(var, point)).upper
        # dx = ds at a finite end, dx = ds / s ^ 2 at infinity
        limit = ONE if infinite else Const(-1)
        for p, q in upper or []:
            diff = asym.norm(p - limit)
            if not (asym.positive(diff) or diff == ZERO and q < -1):
                raise NotKnown("the integral of %s is not known to converge at %s" % (
                    f, "infinity" if infinite else "a bound"))
        return
    except NotKnown:
        if absolute or not infinite:
            raise
        if f.is_uminus():
            return check_end(f.args[0], var, point, infinite, conds, False)
        if f.is_plus() or f.is_minus():
            for arg in f.args:
                check_end(arg, var, point, infinite, conds, False)
            return
        check_oscillating(f, var, point, conds)


def check_oscillating(f: Expr, var: str, point: Expr, conds: Conditions):
    """Dirichlet's test: f = h * sin(k * x + d) or h * cos(k * x + d) at infinity, where k != 0.

    The integrals of sin(k * x + d) are bounded by 2 / abs(k). It is enough that h goes to 0
    uniformly, and that h is monotone or the integral of its derivative converges absolutely.
    """
    from holpy.integral.solve import extract_linear
    num, denom = factors(f)
    for i, trig in enumerate(num):
        if not (trig.is_fun() and trig.func_name in ('sin', 'cos') and trig.contains_var(var)):
            continue
        linear = extract_linear(trig.args[0], var)
        if linear is None:
            continue
        k = _normalize(linear[0], conds)
        if not conds.is_nonzero(k):
            if k.is_var() and k.name != PARAM and not any(c.contains_var(k.name) for c in conds.data):
                # Nothing is known about k: the case k = 0 is a different integral
                check_end(f.subst(k.name, ZERO), var, point, True, conds, False)
                check_end(f, var, point, True, extend(conds, Op("!=", k, ZERO)), False)
                return
            continue
        h = product(num[:i] + num[i + 1:])
        if denom:
            h = h / product(denom)
        asym = Asymptotics("_s", conds)
        try:
            if not asym.goes_to_zero(asym.order(h.subst(var, point))):
                continue
            large = Op(">", Var(var), 1 / EPS) if point == 1 / Var("_s") else Op("<", Var(var), -1 / EPS)
            large = Op(large.op, large.args[0], _normalize(large.args[1], Conditions()))
            dh = _deriv(var, h, extend(conds, large))
            if sign(dh, extend(conds, large)) is None:
                check_end(dh, var, point, True, conds)
            return
        except NotKnown:
            continue
    raise NotKnown("the integral of %s is not known to converge at infinity" % f)


def interior(var: str, lower: Expr, upper: Expr, conds: Conditions) -> Conditions:
    """conds, with var between the bounds instead of what conds says about var."""
    conds = without(conds, var)
    res = Conditions(conds)
    for op, bound, inf in ((">", lower, NEG_INF), ("<", upper, POS_INF)):
        if bound == inf:
            continue
        res.add_condition(Op(op, Var(var), bound))
        if not bound.is_evaluable():
            # Say as well what follows for var alone, such as var > 0 for the lower bound 1 / c
            values = conds.get_bounds_for_expr(bound)
            number = values.start if op == ">" else values.end
            if not number.is_inf():
                res.add_condition(Op(op, Var(var), number))
    return res


def check_uniform(f: Expr, var: str, lower: Expr, upper: Expr, conds: Conditions, *, absolute: bool = False):
    """Check that INT var:[lower, upper]. f converges, uniformly in the other variables.

    The other variables range over compact parts of the set given by conds. Raises NotKnown if this
    does not follow. With absolute=True the convergence must be absolute.
    """
    conds = without(conds, var)
    if lower == POS_INF or upper == NEG_INF:
        lower, upper = upper, lower
    if not lower.is_inf() and not upper.is_inf() and not conds.is_not_less(upper, lower):
        if not conds.is_not_less(lower, upper):
            if is_defined(f, tuple(f.get_vars()), conds):
                # Continuous for every value of var
                return
            raise NotKnown("it is not known which of the bounds %s and %s is larger" % (lower, upper))
        lower, upper = upper, lower
    if not is_defined(f, tuple(f.get_vars()), interior(var, lower, upper, conds)):
        raise NotKnown("%s is not known to be continuous for %s between %s and %s" % (f, var, lower, upper))
    for point, infinite in ends(var, lower, upper):
        check_end(f, var, point, infinite, conds, absolute)


def open_conditions(conds: Conditions, param: str) -> Conditions:
    """Conditions that hold near every value of param that satisfies conds."""
    res = Conditions()
    for c in conds.data:
        if c.contains_var(param):
            if c.is_op() and c.op == '>=':
                c = Op('>', c.args[0], _normalize(c.args[1] - EPS, Conditions()))
            elif c.is_op() and c.op == '<=':
                c = Op('<', c.args[0], _normalize(c.args[1] + EPS, Conditions()))
            elif not (c.is_op() and c.op in ('<', '>', '!=')):
                continue
        res.add_condition(c)
    return res


def check_deriv_integral(e: Expr, param: str, conds: Conditions):
    """Check that D param. e = INT (D param. body), where e is an integral with constant bounds."""
    if not e.body.contains_var(param):
        return
    if e.lower.contains_var(param) or e.upper.contains_var(param):
        raise NotKnown("the bounds of %s depend on %s" % (e, param))
    conds = without(open_conditions(conds, param), e.var)
    e = e.subst(param, Var(PARAM))
    conds = Conditions(c.subst(param, Var(PARAM)) for c in conds.data)
    param = PARAM
    inner = interior(e.var, e.lower, e.upper, conds)
    check_uniform(e.body, e.var, e.lower, e.upper, conds)
    check_uniform(_deriv(param, e.body, inner), e.var, e.lower, e.upper, conds)


def near_point(f: Expr, param: str, lim: Expr, drt: Optional[str], conds: Conditions) -> Tuple[Expr, Conditions]:
    """f with param = lim + t, and conditions that say that t is close to 0."""
    t = Var(PARAM)
    conds = without(conds, param)
    if drt != '-':
        conds.add_condition(Op("<", t, EPS))
    if drt != '+':
        conds.add_condition(Op(">", t, Const(-EPS.val)))
    if drt is not None:
        conds.add_condition(Op(">=" if drt == '+' else "<=", t, ZERO))
    return f.subst(param, t if lim == ZERO else lim + t), conds


def check_continuous(e: Expr, param: str, lim: Expr, drt: Optional[str], conds: Conditions):
    """Check that the integral or series e is a continuous function of param at the point lim."""
    e, conds = near_point(e, param, lim, drt, conds)
    if e.is_pv_integral():
        raise NotKnown("%s is a principal value" % e)
    if e.is_summation():
        return check_power_series(e, PARAM, conds)
    for bound in (e.lower, e.upper):
        if bound.contains_var(PARAM):
            if e.body.contains_var(PARAM):
                raise NotKnown("bounds and body of the integral depend on %s" % param)
            # A convergent integral is continuous in its bounds
            if not is_defined(bound, (PARAM,), conds):
                raise NotKnown("the bound %s is not known to be continuous" % bound)
    if e.body.contains_var(PARAM):
        check_uniform(e.body, e.var, e.lower, e.upper, conds)


def check_limit_infinity(e: Expr, param: str, conds: Conditions):
    """Check that the limit of the integral e as param goes to oo is the integral of the limits."""
    if e.lower.contains_var(param) or e.upper.contains_var(param):
        raise NotKnown("bounds and body of the integral depend on %s" % param)
    conds = without(conds, param, e.var)
    t = Var(PARAM)
    # With param = 1 / t the limit may become a value at t = 0
    near = extend(conds, Op(">", t, ZERO), Op("<", t, EPS))
    inner = interior(e.var, e.lower, e.upper, near)
    try:
        body = _normalize(e.body.subst(param, 1 / t), inner)
        return check_uniform(body, e.var, e.lower, e.upper, extend(conds, Op(">=", t, ZERO), Op("<", t, EPS)))
    except (NotKnown, ArithmeticError, NotImplementedError):
        pass
    # Dominated convergence
    large = extend(conds, Op(">", Var(param), ONE))
    inner = interior(e.var, e.lower, e.upper, large)
    if not is_defined(e.body, tuple(e.body.get_vars()), inner):
        raise NotKnown("%s is not known to be continuous" % e.body)
    check_uniform(majorant(e.body, param, inner), e.var, e.lower, e.upper, conds, absolute=True)


def majorant(f: Expr, param: str, conds: Conditions) -> Expr:
    """An expression without param that is at least abs(f) for param > 1."""
    if not f.contains_var(param):
        return Fun('abs', f)
    if f.is_uminus():
        return majorant(f.args[0], param, conds)
    if f.is_plus() or f.is_minus():
        return majorant(f.args[0], param, conds) + majorant(f.args[1], param, conds)
    if f.is_times():
        return majorant(f.args[0], param, conds) * majorant(f.args[1], param, conds)
    if f.is_divides() and not f.args[1].contains_var(param):
        return majorant(f.args[0], param, conds) / Fun('abs', f.args[1])
    if f.is_fun() and f.func_name in ('sin', 'cos'):
        return ONE
    if f.is_fun() and f.func_name == 'atan':
        return expr.pi / 2
    s = sign(f, conds)
    if s is not None:
        change = sign(_deriv(param, f, conds), conds)
        if f.is_fun() and f.func_name == 'exp':
            change = sign(_deriv(param, f.args[0], conds), conds)
        if change is not None and change == -s:
            # abs(f) is decreasing
            return Fun('abs', f.subst(param, ONE))
        if f.is_divides():
            return majorant(f.args[0], param, conds) * majorant(1 / f.args[1], param, conds) \
                if f.args[0] != ONE else _fail(f)
    return _fail(f)


def _fail(f: Expr):
    raise NotKnown("no bound for %s that holds for all values of the parameter" % f)


def index_conditions(e: Expr, conds: Conditions) -> Conditions:
    """conds, with the index of the summation e between its bounds."""
    n = Var(e.index_var)
    res = extend(without(conds, e.index_var), expr.is_int(n), Op(">=", n, e.lower))
    if e.upper != POS_INF:
        res.add_condition(Op("<=", n, e.upper))
    return res


def linear_in(e: Expr, var: str, conds: Conditions) -> Optional[Tuple[Expr, Expr]]:
    from holpy.integral.solve import extract_linear
    res = extract_linear(e, var)
    return None if res is None else (_normalize(res[0], conds), _normalize(res[1], conds))


def is_positive_int(e: Expr) -> bool:
    return e.is_const() and e.val > 0 and e.val == int(e.val)


def is_alternating(f: Expr, index: str, conds: Conditions) -> bool:
    """Whether f = (-1) ^ (k * n + d) for the index n, where k is odd."""
    if not (f.is_power() and f.args[0] == Const(-1)):
        return False
    linear = linear_in(f.args[1], index, conds)
    if linear is None:
        return False
    k = linear[0].args[0] if linear[0].is_uminus() else linear[0]
    return is_positive_int(k) and k.val % 2 == 1 and conds.is_integer(linear[1])


def check_int_sum(e: Expr, conds: Conditions):
    """Check that INT x. SUM(n, f) = SUM(n, INT x. f), where e is the integral on the left."""
    s, x, n = e.body, e.var, e.body.index_var
    if s.lower.is_inf() or s.lower.contains_var(x) or s.upper.contains_var(x):
        raise NotKnown("the range of the sum is not fixed")
    f = s.body
    outer = index_conditions(s, without(conds, x))
    if s.upper != POS_INF:
        return check_uniform(f, x, e.lower, e.upper, outer)
    lower, upper = e.lower, e.upper
    if lower == POS_INF or upper == NEG_INF or not lower.is_inf() and not upper.is_inf() and \
            not outer.is_not_less(upper, lower):
        raise NotKnown("%s is not known to be at most %s" % (lower, upper))
    inner = interior(x, lower, upper, outer)
    if not is_defined(f, (x,), inner):
        raise NotKnown("%s is not known to be continuous for %s between %s and %s" % (f, x, lower, upper))

    # Terms of one sign (Tonelli). Both sides may be infinite.
    if sign(f, inner) is not None:
        return
    for check in (check_alternating, check_exponential):
        try:
            return check(f, n, s.lower, x, lower, upper, inner, without(conds, x))
        except NotKnown:
            pass
    raise NotKnown("the terms %s have no known sign, and the partial sums have no known bound" % f)


def check_alternating(f, n, start, x, lower, upper, inner, conds):
    """f = (-1) ^ n * c * v(n) with v >= 0 decreasing to 0: the partial sums are at most c * v(start)."""
    num, denom = factors(f)
    signs = [g for g in num if is_alternating(g, n, inner)]
    if len(signs) % 2 == 0:
        raise NotKnown("not an alternating sum")
    vanishes = False
    for g, is_denom in [(g, False) for g in num if g not in signs] + [(g, True) for g in denom]:
        if not g.contains_var(n):
            continue
        change = sign(_deriv(n, g, inner), inner)
        if sign(g, inner) != 1 or change != (1 if is_denom else -1):
            raise NotKnown("%s is not known to be monotone in %s" % (g, n))
        linear = linear_in(g if is_denom else g.args[1] if g.is_power() else g, n, inner)
        if is_denom:
            vanishes |= linear is not None and inner.is_positive(linear[0])
        elif g.is_power() and not g.args[0].contains_var(n) and linear is not None:
            # w ^ (k * n + d) with 0 <= w < 1 and k > 0
            vanishes |= inner.is_positive(linear[0]) and inner.is_less(g.args[0], ONE)
    if not vanishes:
        raise NotKnown("the terms are not known to go to 0")
    bound = product([g for g in num if g not in signs])
    if denom:
        bound = bound / product(denom)
    check_uniform(bound.subst(n, start), x, lower, upper, conds, absolute=True)


def check_exponential(f, n, start, x, lower, upper, inner, conds):
    """f = c * g ^ n / factorial(n): the partial sums are at most abs(c) * exp(abs(g))."""
    num, denom = factors(f)
    if expr.factorial(Var(n)) not in denom:
        raise NotKnown("not an exponential series")
    denom = [d for d in denom if d != expr.factorial(Var(n))]
    if any(d.contains_var(n) for d in denom):
        raise NotKnown("not an exponential series")
    const, bases = [], []
    for g in num:
        if not g.contains_var(n) or is_alternating(g, n, inner):
            const += [g] if not g.contains_var(n) else []
        elif g.is_power() and g.args[1] == Var(n) and not g.args[0].contains_var(n):
            bases.append(g.args[0])
        else:
            raise NotKnown("not an exponential series")
    bound = product(const) * expr.exp(Fun('abs', product(bases)))
    if denom:
        bound = bound / product(denom)
    check_uniform(bound, x, lower, upper, conds, absolute=True)


def check_power_series(e: Expr, param: str, conds: Conditions):
    """Check that the series e and its derivative converge uniformly for param in compact sets.

    The terms must be c(n) * w(param) ^ (k * n + d) with abs(w) < 1, where c grows no faster than a
    power of n, or have a factor 1 / factorial(n), which makes any w possible.
    """
    if e.lower.contains_var(param) or e.upper.contains_var(param):
        raise NotKnown("the range of the sum depends on %s" % param)
    if not e.body.contains_var(param):
        return
    if e.lower.is_inf():
        raise NotKnown("the sum has no first term")
    n = e.index_var
    inner = index_conditions(e, conds)
    for f in (e.body, _deriv(param, e.body, inner)):
        if not is_defined(f, (param,), inner):
            raise NotKnown("%s is not known to be continuous in %s" % (f, param))
    if e.upper != POS_INF:
        return

    num, denom = factors(e.body)
    factorial = False
    for d in denom:
        if d.is_fun() and d.func_name == 'factorial':
            linear = linear_in(d.args[0], n, inner)
            factorial |= linear is not None and is_positive_int(linear[0])

    def is_polynomial(g: Expr) -> bool:
        if g.is_var() or not g.contains_var(n):
            return True
        if g.is_op() and g.op in ('+', '-', '*'):
            return all(is_polynomial(arg) for arg in g.args)
        return g.is_power() and is_positive_int(g.args[1]) and is_polynomial(g.args[0])

    for g, is_denom in [(g, False) for g in num] + [(g, True) for g in denom]:
        if not g.contains_var(n) or is_alternating(g, n, inner):
            continue
        if not g.contains_var(param):
            if is_polynomial(g) and (not is_denom or linear_in(g, n, inner) is not None):
                continue
            if is_denom and g.is_fun() and g.func_name == 'factorial':
                continue
        if g.is_power() and not g.args[0].contains_var(n) and not is_denom:
            w, linear = g.args[0], linear_in(g.args[1], n, inner)
            if linear is not None and is_positive_int(linear[0]):
                if factorial or inner.is_less(w, ONE) and inner.is_greater(w, Const(-1)):
                    continue
        raise NotKnown("the series %s is not known to converge uniformly in %s" % (e, param))
