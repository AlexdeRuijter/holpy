# Author: Bohua Zhan

import importlib
import importlib.util
import logging
from fractions import Fraction

logger = logging.getLogger(__name__)


class _LazyModule:
    """Stands for a module that is imported when first used: z3 costs about 15 MB and
    10 ms, and a proof that has no z3 step never needs it, though loading a theory has to
    register the macro."""

    def __init__(self, name: str):
        self._name = name
        self._module = None

    def __getattr__(self, attr):
        if self._module is None:
            self._module = importlib.import_module(self._name)
        return getattr(self._module, attr)


# Do not call z3.set_param(proof=True) when z3 is imported.  Proof generation is a global
# Z3 setting, so it would apply to every query in the process, but only
# solve_and_proof needs proofs (it uses its own z3.Context(proof=True)).
# With z3-solver 5.3.3.0 proof mode also makes quantified queries return
# `unknown` depending on the random seed.  See docs/z3.md.
z3_loaded = importlib.util.find_spec("z3") is not None
z3 = _LazyModule("z3")

# Whether to check using z3.
check_z3 = True

from holpy.kernel.type import TFun, BoolType, NatType, IntType, RealType
from holpy.kernel import term
from holpy.kernel.term import Term, Var, BoolType, Implies, true, false
from holpy.kernel.thm import Thm
from holpy.kernel.macro import Macro
from holpy.kernel.theory import register_macro
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel import theory
from holpy.logic import logic
from holpy.logic import conv
from holpy.data import nat
from holpy.data import set as hol_set
from holpy.syntax import pprint, settings
from holpy.server.method import Method, register_method
from holpy.prover import fologic
from holpy.util import name


class Z3Exception(Exception):
    def __init__(self, err):
        self.err = err

    def __str__(self):
        return self.err


def convert_type(T, ctx):
    if T.is_tvar():
        return z3.DeclareSort(T.name, ctx)
    if T == NatType or T == IntType:
        return z3.IntSort(ctx)
    elif T == BoolType:
        return z3.BoolSort(ctx)
    elif T == RealType:
        return z3.RealSort(ctx)
    elif T.is_fun():
        domainT = convert_type(T.domain_type(), ctx)
        rangeT = convert_type(T.range_type(), ctx)
        if isinstance(domainT, tuple):
            raise Z3Exception("convert: unsupported type " + repr(T))
        if isinstance(rangeT, tuple):
            return tuple([domainT] + list(rangeT))
        else:
            return (domainT, rangeT)
    elif T.is_tconst() and T.name == 'set':
        domainT = convert_type(T.args[0], ctx)
        if isinstance(domainT, tuple):
            raise Z3Exception("convert: unsupported type " + repr(T))
        return (domainT, convert_type(BoolType, ctx))
    else:
        raise Z3Exception("convert: unsupported type " + repr(T))

def convert_const(name, T, ctx):
    z3_T = convert_type(T, ctx)
    if isinstance(z3_T, tuple):
        return z3.Function(name, *z3_T)
    else:
        return z3.Const(name, z3_T)

def _and(a, b, ctx):
    return z3.And(a, b) if ctx is None else z3.And(a, b, ctx)

def convert(t, var_names, assms, to_real, ctx):
    """Convert term t to Z3 input.

    A natural number becomes a Z3 integer, so ``n >= 0`` has to be said each time: in ``assms``
    for a free variable and for a term ``f t`` without bound variables, and at the quantifier
    for a bound variable. Without it Z3 looks for ``n`` among the negative numbers too, and
    proves ``∃n::nat. n < 0``.
    """
    bound = set()

    def quantified(t):
        """The variable and the body of a quantified term, and the bound on a natural number."""
        nm = name.get_variant_name(t.arg.var_name, var_names)
        var_names.append(nm)
        bound.add(nm)
        z3_v = convert_const(nm, t.arg.var_T, ctx)
        return z3_v, rec(t.arg.subst_bound(Var(nm, t.arg.var_T))), (
            z3_v >= 0 if t.arg.var_T == NatType else None)

    def rec(t):
        if t.is_var():
            z3_t = convert_const(t.name, t.T, ctx)
            if t.T == NatType and t.name not in assms and t.name not in bound:
                assms[t.name] = z3_t >= 0
            return z3_t
        elif t.is_forall():
            z3_v, body, low = quantified(t)
            return z3.ForAll(z3_v, body if low is None else z3.Implies(low, body))
        elif t.is_exists():
            z3_v, body, low = quantified(t)
            return z3.Exists(z3_v, body if low is None else _and(low, body, ctx))
        elif t.is_number():
            return t.dest_number()
        elif t.is_implies():
            return z3.Implies(rec(t.arg1), rec(t.arg))
        elif t.is_equals():
            return rec(t.arg1) == rec(t.arg)
        elif t.is_conj():
            return _and(rec(t.arg1), rec(t.arg), ctx)
        elif t.is_disj():
            return z3.Or(rec(t.arg1), rec(t.arg)) if ctx is None else z3.Or(rec(t.arg1), rec(t.arg), ctx)
        elif logic.is_if(t):
            b, t1, t2 = t.args
            return z3.If(rec(b), rec(t1), rec(t2), ctx)
        elif logic.is_xor(t):
            t1, t2 = t.args
            return z3.Or(z3.And(rec(t1), z3.Not(rec(t2))), z3.And(z3.Not(rec(t1)), rec(t2)), ctx)
        elif t.is_not():
            return z3.Not(rec(t.arg), ctx)
        elif t.is_plus():
            return rec(t.arg1) + rec(t.arg)
        elif t.is_minus():
            m, n = rec(t.arg1), rec(t.arg)
            if t.arg1.get_type() == NatType:
                return z3.If(m >= n, m - n, 0, ctx)
            return m - n
        elif t.is_uminus():
            return -rec(t.arg)
        elif t.is_times():
            return rec(t.arg1) * rec(t.arg)
        elif t.is_less_eq():
            return rec(t.arg1) <= rec(t.arg)
        elif t.is_less():
            return rec(t.arg1) < rec(t.arg)
        elif t.is_greater_eq():
            return rec(t.arg1) >= rec(t.arg)
        elif t.is_greater():
            return rec(t.arg1) > rec(t.arg)
        elif t.is_divides():
            a, b = rec(t.arg1), rec(t.arg)
            if isinstance(a, (int, Fraction)) and isinstance(b, (int, Fraction)):
                # Python would divide to a float, which is another number
                a = z3.RealVal(a, ctx)
            return a / b
        elif t.is_comb('of_nat', 1):
            if t.get_type() == RealType:
                # one real number stands for n: not for a bound n, which has many values
                if t.arg.is_var() and t.arg.name not in bound:
                    if t.arg.name not in to_real:
                        nm = name.get_variant_name("r" + t.arg.name, var_names)
                        var_names.append(nm)
                        to_real[t.arg.name] = nm
                        z3_t = convert_const(nm, RealType, ctx)
                        assms[nm] = z3_t >= 0
                        return z3_t
                    else:
                        return convert_const(to_real[t.arg.name], RealType, ctx)
                return z3.ToReal(rec(t.arg))
            else:
                raise Z3Exception("convert: unsupported of_nat " + repr(t))
        elif t.is_comb('Suc', 1):
            return rec(t.arg) + 1
        elif t.is_comb('max', 2):
            a, b = rec(t.arg1), rec(t.arg)
            return z3.If(a >= b, a, b, ctx)
        elif t.is_comb('min', 2):
            a, b = rec(t.arg1), rec(t.arg)
            return z3.If(a <= b, a, b, ctx)
        elif t.is_comb('abs', 1):
            a = rec(t.arg)
            return z3.If(a >= 0, a, -a, ctx)
        elif t.is_comb('member', 2):
            a, S = rec(t.arg1), rec(t.arg)
            return S(a)
        elif t.is_comb():
            z3_t = rec(t.fun)(rec(t.arg))
            if t.get_type() == NatType and not any(v.name in bound for v in t.get_vars()):
                assms[str(t)] = z3_t >= 0
            return z3_t
        elif t.is_const():
            if t == true:
                return z3.BoolVal(True, ctx)
            elif t == false:
                return z3.BoolVal(False, ctx)
            else:
                raise Z3Exception("convert: unsupported constant " + repr(t))
        else:
            raise Z3Exception("convert: unsupported operation " + repr(t))

    return rec(t)


norm_thms = [
    'member_empty_simp',
    'member_insert',
    'member_univ_simp',
    'member_collect',
    'member_union_iff',
    'member_inter_iff',
    'set_equal_iff',
    'subset_def',
    'diff_def',
    ('real_zero_def', True),
    ('real_one_def', True),
    ('real_of_nat_add', True),
    ('real_of_nat_mul', True),
    'real_of_nat_minus',
    'real_inverse_divide',
    'real_open_interval_def',
    'real_closed_interval_def',
]

def norm_term(t):
    # Collect list of theorems that can be used.
    cvs = []
    for th_name in norm_thms:
        if isinstance(th_name, str) and theory.thy.has_theorem(th_name):
            cvs.append(conv.try_conv(conv.rewr_conv(th_name)))
        elif theory.thy.has_theorem(th_name[0]):
            cvs.append(conv.try_conv(conv.rewr_conv(th_name[0], sym=True)))
    cvs.append(conv.try_conv(conv.beta_conv()))
    cv = conv.top_conv(conv.every_conv(*cvs))
    while True:
        rhs = cv.eval(t).rhs
        if rhs == t:
            break
        else:
            t = rhs
    return fologic.simplify(t)

def solve_core(s, t, debug=False, dropped=None):
    """Add the negation of goal ``t`` (hypotheses and conclusion) to solver ``s``.

    A hypothesis that cannot be translated is left out (sound: fewer premises), and
    so is an untranslatable conclusion, which leaves only the hypotheses: ``s`` is
    then unsatisfiable only if they contradict each other.  Every term left out is
    appended to ``dropped`` (when a list is given) as ``(role, term, error)`` with
    ``role`` ``"hypothesis"`` or ``"conclusion"``, and logged at debug level; callers
    use it to explain a failure (see :func:`solve`).
    """
    # First strip foralls from t.
    t = norm_term(t)
    new_names = logic.get_forall_names(t, svar=False)
    _, As, C = logic.strip_all_implies(t, new_names, svar=False)

    def print_debug(*args):
        if debug:
            print(*args)

    def drop(role, u, e):
        print_debug(e)
        logger.debug("z3: %s left out: %s (%s)", role, u, e)
        if dropped is not None:
            dropped.append((role, u, str(e)))

    var_names = [v.name for v in term.get_vars(As + [C])]
    assms = dict()
    to_real = dict()
    for A in As:
        try:
            z3_A = convert(A, var_names, assms, to_real, s.ctx)
            print_debug('A', z3_A)
            s.add(z3_A)
        except Z3Exception as e:
            drop("hypothesis", A, e)
    try:
        z3_C = convert(C, var_names, assms, to_real, s.ctx)
        print_debug('C', z3_C)
        s.add(z3.Not(z3_C))
    except Z3Exception as e:
        drop("conclusion", C, e)

    for nm, A in assms.items():
        print_debug('A', A)
        s.add(A)
    
    return s

def _untranslated(dropped):
    """Error text for the terms :func:`solve_core` left out."""
    return "; ".join(f"{role} `{u}`: {err}" for role, u, err in dropped)

def solve(t, debug=False, dropped=None):
    """Solve the given goal using Z3.

    Returns True if Z3 proves the goal.  Runs in Z3's default context with
    proof generation off; use solve_and_proof when a proof is needed.

    Raises Z3Exception when the conclusion cannot be translated and the
    hypotheses alone are not contradictory: the answer would otherwise be a
    silent ``False``.  Hypotheses that cannot be translated are left out; pass a
    list as ``dropped`` to receive them (see :func:`solve_core`).
    """
    dropped = [] if dropped is None else dropped
    s = solve_core(z3.Solver(), t, debug, dropped)
    if str(s.check()) == 'unsat':
        return True
    if any(role == "conclusion" for role, _, _ in dropped):
        raise Z3Exception("Z3: cannot translate the goal: " + _untranslated(dropped))
    return False
 

def solve_and_proof(t, debug=False):
    """Solve the given goal using Z3 and get proof.

    Proof generation is enabled only in the private context created here
    (z3.Context(proof=True)); it is not a global setting of holpy.  The
    returned proof and assertions belong to that context, so they cannot be
    mixed with terms of Z3's default context.  See docs/z3.md.
    """
    dropped = []
    s = solve_core(z3.Solver(ctx=z3.Context(proof=True)), t, debug, dropped)
    assert str(s.check()) == 'unsat', (
        "Z3: not solved" + (" (left out: " + _untranslated(dropped) + ")" if dropped else ""))
    return s.proof(), s.assertions()

@register_macro('z3')
class Z3Macro(Macro):
    """Macro invoking SMT solver Z3."""
    def __init__(self):
        self.level = 0  # No expand implemented for Z3.
        self.sig = Term
        self.limit = None

    def eval(self, args, prevs):
        if check_z3:
            if not z3_loaded:
                # Accepting the step unchecked would turn every z3 line into an axiom.
                raise Z3Exception("Z3: a proof step uses the z3 oracle, but the Z3 solver "
                                  "is not installed (pip install z3-solver)")
            assms = [prev.prop for prev in prevs]
            dropped = []
            assert solve(Implies(*(assms + [args])), dropped=dropped), (
                "Z3: not solved" + (" (left out: " + _untranslated(dropped) + ")"
                                    if dropped else ""))

        return Thm(args, *(th.hyps for th in prevs))

    def expand(self, prefix, args, prevs):
        raise NotImplementedError

def apply_z3(t):
    return ProofTerm('z3', args=t)


@register_method('z3')
class Z3Method(Method):
    """Method invoking SMT solver Z3."""
    def __init__(self):
        self.sig = []
        self.limit = None
        self.no_order = True

    def search(self, state, id, prevs, data=None):
        # if data:
        #     return [data]

        # return [{}]
        return []

    def display_step(self, state, data):
        return pprint.N("Apply Z3")

    def apply(self, state, id, data, prevs):
        assert z3_loaded, "Z3 method: not installed"
        prev_ths = [state.get_proof_item(prev).th for prev in prevs]
        assms = [prev.prop for prev in prev_ths]

        cur_item = state.get_proof_item(id)
        assert cur_item.rule == "sorry", "introduction: id is not a gap"
        goal = cur_item.th.prop

        if check_z3:
            assert solve(Implies(*(assms + [goal]))), "Z3 method: not solved"
        state.set_line(id, 'z3', args=goal, prevs=prevs)
