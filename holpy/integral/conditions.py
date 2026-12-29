"""Conditions"""

from typing import Optional, Dict, List

from holpy.integral import expr
from holpy.integral.expr import Expr
from holpy.integral import latex
from holpy.integral import interval
from holpy.integral.interval import Interval


def bounds_conditions(e: Expr, conds: "Conditions") -> List[Expr]:
    """Conditions on the variable of the definite integral e that hold between the bounds.

    There are none if it is not known which of the bounds is the smaller one.
    """
    lower, upper = e.lower, e.upper
    if not (lower == expr.NEG_INF or upper == expr.POS_INF or conds.is_not_less(upper, lower)):
        if not (lower == expr.POS_INF or upper == expr.NEG_INF or conds.is_not_less(lower, upper)):
            return []
        lower, upper = upper, lower
    return [expr.Op(">", expr.Var(e.var), lower), expr.Op("<", expr.Var(e.var), upper)]


def limit_condition(e: Expr) -> Expr:
    """Condition on the variable of the limit e that holds near the limit point.

    The value at the point itself does not matter for the limit.
    """
    var = expr.Var(e.var)
    if e.lim == expr.POS_INF:
        return expr.Op(">", var, expr.Const(0))
    if e.lim == expr.NEG_INF:
        return expr.Op("<", var, expr.Const(0))
    return expr.Op({"+": ">", "-": "<", None: "!="}[e.drt], var, e.lim)


class Conditions:
    """A condition is represented by a list of boolean expressions."""
    def __init__(self, conds=None):
        self.data: List[Expr] = list()
        if isinstance(conds, Conditions):
            self.data.extend(conds.data)
        elif conds is not None:
            self.data.extend(conds)

    def __hash__(self):
        return hash(tuple(self.data))

    def __str__(self):
        return ", ".join(str(cond) for cond in self.data)

    def add_condition(self, cond: Expr):
        assert isinstance(cond, Expr)
        self.data.append(cond)

    def extend(self, other: "Conditions"):
        self.data.extend(other.data)

    def __eq__(self, other):
        return isinstance(other, Conditions) and self.data == other.data

    def export(self):
        res = list()
        for cond in self.data:
            res.append({
                "cond": str(cond),
                "latex_cond": latex.convert_expr(cond)
            })
        return res

    def get_bounds(self) -> Dict[Expr, Interval]:
        """Convert conditions into a dictionary from variables to intervals."""
        bounds: Dict[Expr, Interval] = dict()
        for cond in self.data:
            res = Interval.from_condition(cond)
            if res:
                x, interval = res
                if x in bounds:
                    bounds[x] = bounds[x].intersection(interval)
                else:
                    bounds[x] = interval
        return bounds

    def get_bounds_for_expr(self, e: Expr) -> Optional[Interval]:
        bounds = self.get_bounds()
        res = interval.get_bounds_for_expr(e, bounds)
        return res
    
    def check_condition(self, cond: Expr) -> bool:
        """Return whether conditions imply cond."""
        if cond in self.data:
            return True
        if cond.is_not_equals():
            return self.is_not_equal(cond.args[0], cond.args[1])
        if cond.is_fun() and cond.func_name == 'isInt':
            return self.is_integer(cond.args[0])
        res = Interval.from_condition(cond)
        if res:
            e, interval = res
            interval2 = self.get_bounds_for_expr(e)
            if interval2.contained_in(interval):
                return True
        for op, check in (('>', self.is_greater), ('<', self.is_less),
                          ('>=', self.is_not_less), ('<=', self.is_not_greater)):
            if cond.is_op() and cond.op == op:
                return check(cond.args[0], cond.args[1])
        return False

    def is_positive(self, e: Expr) -> bool:
        """Return whether conditions imply e is positive."""
        if e.is_op():
            if e.op in ['*', '/']:
                if all(self.is_positive(arg) for arg in e.args):
                    return True
            elif e.op == '+':
                if all(self.is_not_negative(arg) for arg in e.args) and any(self.is_positive(arg) for arg in e.args):
                    return True
            elif e.op == '^':
                if e.args[1].is_evaluable():
                    tmp = expr.eval_expr(e.args[1])
                    if self.is_nonzero(e.args[0]) and tmp == int(tmp) and tmp % 2 == 0:
                        return True
                elif self.is_positive(e.args[0]):
                    return True
        elif e.is_fun():
            if e.func_name == 'abs':
                if self.is_nonzero(e.args[0]):
                    return True
            elif e.func_name == 'cosh':
                return True
        interval = self.get_bounds_for_expr(e)
        if interval is None:
            return False
        else:
            return interval.contained_in(Interval.open(expr.Const(0), expr.POS_INF))
    
    def is_not_negative(self, e: Expr) -> bool:
        """Return whether conditions imply e is not negative."""
        if self.is_positive(e):
            return True
        if e.is_op():
            if e.op in ['+', '*']:
                if all(self.is_not_negative(arg) for arg in e.args):
                    return True
            elif e.op == '^':
                if e.args[1].is_evaluable():
                    tmp = expr.eval_expr(e.args[1])
                    if tmp == int(tmp) and tmp > 0 and tmp % 2 == 0:
                        return True
        interval = self.get_bounds_for_expr(e)
        if interval is None:
            return False
        else:
            return interval.contained_in(Interval.ropen(expr.Const(0), expr.POS_INF))

    def is_negative(self, e: Expr) -> bool:
        """Return whether conditions imply e is negative."""
        interval = self.get_bounds_for_expr(e)
        if interval is None:
            return False
        else:
            return interval.contained_in(Interval.open(expr.NEG_INF, expr.Const(0)))

    def is_not_positive(self, e: Expr) -> bool:
        """Return whether conditions imply e is not positive."""
        interval = self.get_bounds_for_expr(e)
        if interval is None:
            return False
        else:
            return interval.contained_in(Interval.lopen(expr.NEG_INF, expr.Const(0)))

    def is_nonzero(self, e: Expr) -> bool:
        """Return whether conditions imply e is nonzero."""
        if e.is_const():
            return e != expr.Const(0)
        elif e.is_op():
            if e.is_times():
                return self.is_nonzero(e.args[0]) and self.is_nonzero(e.args[1])
            elif e.is_power():
                if self.is_nonzero(e.args[0]):
                    return True
        elif e.is_fun():
            if e.func_name == 'sqrt':
                if self.is_positive(e.args[0]):
                    return True
                else:
                    return False
            elif e.func_name == 'log':
                if self.is_positive(e.args[0]) and self.is_not_equal(e.args[0], expr.Const(1)):
                    return True
            elif e.func_name in ['cosh', 'exp', 'pi', 'G', 'Gamma', 'sec', 'csc']:
                # Gamma, sec and csc have no zeros where they are defined
                return True
            elif e.func_name == 'abs':
                if self.is_nonzero(e.args[0]):
                    return True
        for cond in self.data:
            if cond.is_not_equals():
                if cond.args[0] == e and cond.args[1] == expr.Const(0):
                    return True
                elif self._is_multiple_of_difference(e, cond.args[0], cond.args[1]):
                    return True
        if self.is_positive(e):
            return True
        if self.is_negative(e):
            return True
        return False

    def _is_multiple_of_difference(self, e: Expr, a: Expr, b: Expr) -> bool:
        """Whether e = c * (a - b) for a number c other than 0.

        It is not enough that e is 0 where a = b: x ^ 2 - 1 is 0 at x = 1, but also at x = -1.
        """
        from holpy.integral.poly import normalize
        from holpy.integral.solve import extract_linear
        var = expr.Var("_v")
        linear = extract_linear(e.replace(a, var), var.name)
        if linear is None:
            return False
        c = normalize(linear[0], self)
        return c.is_const() and c.val != 0 and \
            normalize(e.replace(a, b), self) == expr.Const(0)

    def is_integer(self, e: Expr) -> bool:
        """Return whether conditions imply e is an integer.

        A variable is an integer if there is a condition isInt(x), such as for the index of a
        summation.
        """
        if expr.is_int(e) in self.data:
            return True
        if e.is_const():
            return e.val == int(e.val)
        if e.is_plus() or e.is_minus() or e.is_uminus() or e.is_times():
            return all(self.is_integer(arg) for arg in e.args)
        return False

    def is_greater(self, e1: Expr, e2: Expr) -> bool:
        return self.is_positive(e1 if e2 == expr.Const(0) else e1 - e2)

    def is_less(self, e1: Expr, e2:Expr) -> bool:
        return self.is_negative(e1 if e2 == expr.Const(0) else e1 - e2)

    def is_not_less(self, e1:Expr, e2:Expr):
        return self.is_not_negative(e1 if e2 == expr.Const(0) else e1 - e2)

    def is_not_greater(self, e1:Expr, e2:Expr):
        return self.is_not_positive(e1 if e2 == expr.Const(0) else e1 - e2)

    def is_not_equal(self, e1: Expr, e2: Expr):
        if e2 == expr.Const(0):
            return self.is_nonzero(e1)
        return self.is_nonzero(e1 - e2)