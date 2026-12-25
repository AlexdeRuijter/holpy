"""Numerical value of an expression, computed without the rules under test.

The tests of the integral package compare printed expressions. A changed printed form can hide a
changed value, so tests of rules that should keep the value also compare the two sides here.
"""

import mpmath

from holpy.integral.expr import NEG_INF, POS_INF, Expr

FUNCTIONS = {
    "sin": mpmath.sin, "cos": mpmath.cos, "tan": mpmath.tan,
    "cot": mpmath.cot, "sec": mpmath.sec, "csc": mpmath.csc,
    "asin": mpmath.asin, "acos": mpmath.acos, "atan": mpmath.atan,
    # acot takes values in (0, pi), as in expr.inverse_trig_table
    "acot": lambda x: mpmath.pi / 2 - mpmath.atan(x),
    "acsc": mpmath.acsc, "asec": mpmath.asec,
    "sinh": mpmath.sinh, "cosh": mpmath.cosh,
    "exp": mpmath.exp, "log": mpmath.log, "abs": abs,
    "factorial": mpmath.factorial, "Gamma": mpmath.gamma, "binom": mpmath.binomial,
}


def _power(a, b):
    """Real power: a negative base has a real root where the denominator of b is odd."""
    if isinstance(a, mpmath.mpc) or a >= 0 or b == int(b):
        return mpmath.power(a, b)
    for q in range(3, 20, 2):
        p = b * q
        if abs(p - mpmath.nint(p)) < 1e-12:
            root = -mpmath.power(-a, mpmath.mpf(1) / q)
            return root ** int(mpmath.nint(p))
    raise ValueError("no real value: (%s) ^ (%s)" % (a, b))


def value(e: Expr, env=None):
    """Value of e, where env gives a number for each free variable.

    Integrals are computed by quadrature and derivatives by finite differences. Raises an error where
    the value is not a real number.
    """
    env = env or {}

    def at(var, x):
        return {**env, var: x}

    if e.is_const():
        return mpmath.mpf(e.val.numerator) / e.val.denominator
    if e == POS_INF:
        return mpmath.inf
    if e == NEG_INF:
        return -mpmath.inf
    if e.is_var():
        return mpmath.mpf(env[e.name])
    if e.is_op():
        args = [value(arg, env) for arg in e.args]
        if len(args) == 1:
            return -args[0]
        a, b = args
        return {"+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b,
                "/": lambda: a / b, "^": lambda: _power(a, b)}[e.op]()
    if e.is_fun():
        if e.func_name == "pi":
            return +mpmath.pi
        args = [value(arg, env) for arg in e.args]
        if e.func_name == "sqrt":
            return _real(mpmath.sqrt(args[0]))
        return _real(FUNCTIONS[e.func_name](*args))
    if e.is_integral():
        limits = [value(e.lower, env), value(e.upper, env)]
        return mpmath.quad(lambda x: value(e.body, at(e.var, x)), limits)
    if e.is_evalat():
        return value(e.body, at(e.var, value(e.upper, env))) - \
            value(e.body, at(e.var, value(e.lower, env)))
    if e.is_deriv():
        return mpmath.diff(lambda x: value(e.body, at(e.var, x)), env[e.var])
    if e.is_summation():
        lower, upper = value(e.lower, env), value(e.upper, env)
        return mpmath.nsum(lambda k: value(e.body, at(e.index_var, k)), [lower, upper])
    raise NotImplementedError("value: %s" % e)


def _real(x):
    if isinstance(x, mpmath.mpc) and x.imag != 0:
        raise ValueError("not a real number: %s" % x)
    return x.real if isinstance(x, mpmath.mpc) else x


def same_value(e1: Expr, e2: Expr, env=None, tol=1e-8) -> bool:
    """Whether e1 and e2 have the same value for the numbers in env."""
    a, b = value(e1, env), value(e2, env)
    return a == b or abs(a - b) <= tol * max(1, abs(a), abs(b))
