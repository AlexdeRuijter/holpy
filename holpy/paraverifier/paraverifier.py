# Author: Bohua Zhan

"""Translation and verification support for parametrized systems.

`load_system` loads an existing ``gcl`` theory and registers the state
constants, and ``ParaSystem`` builds and verifies subgoals for
parametrized-system verification.
"""

from __future__ import annotations

import os
import json
from typing import Any

from holpy.kernel.type import TFun, BoolType, NatType
from holpy.kernel.term import Term, Var, Const, And, Implies, Eq, Nat, Inst
from holpy.kernel.thm import Thm
from holpy.kernel import theory
from holpy.kernel import extension
from holpy.logic import basic
from holpy.logic import logic
from holpy.logic.logic import apply_theorem
from holpy.logic.conv import rewr_conv
from holpy.kernel.proofterm import ProofTerm
from holpy.prover import z3wrapper
from holpy.syntax import parser
from holpy.server import items
from holpy.logic import context
from holpy.paraverifier import gcl


GUARD, PRE, INV = range(3)

def convert_hint_type(s: str) -> int:
    """Map a textual hint kind to ``GUARD``, ``PRE``, or ``INV``."""
    if s == "GUARD":
        return GUARD
    elif s == "PRE":
        return PRE
    elif s == "INV":
        return INV
    else:
        raise NotImplementedError

class ParaSystem():
    """Describes a parametrized system.

    Fields:
    - name (str): system name.
    - vars (list[Term]): variables.
    - states (list[Term]): distinct states.
    - rules (list[tuple[Var | list[Var], Term, dict]]): transition rules.
    - invs (list[tuple[list[Term], Term]]): invariants.
    """
    def __init__(self, name: str, vars: list[Term], states: list[Term],
                 rules: list[tuple[Var | list[Var], Term, dict]],
                 invs: list[tuple[list[Term], Term]]):
        self.name = name
        self.vars = vars
        self.states = states
        self.rules = rules
        self.invs = invs

        # var_map used in gcl library
        self.var_map = dict()
        for i, v in enumerate(self.vars):
            self.var_map[v] = i

        # state_map
        self.state_map = dict()
        for i, state in enumerate(self.states):
            self.state_map[state] = i

    def __str__(self):
        res = "Variables: " + ", ".join(v.name for v in self.vars) + "\n"

        res += "States: " + ", ".join(v.name for v in self.states) + "\n"

        res += "Number of rules: %d\n" % len(self.rules)
        for i, rule in enumerate(self.rules):
            _, guard, assigns = rule
            assigns_str = ", ".join("%s := %s" % (str(k), str(v)) for k, v in assigns.items())
            res += "%d: [%s] %s" % (i, guard, assigns_str) + "\n"

        res += "Number of invariants: %d\n" % len(self.invs)
        for i, inv in enumerate(self.invs):
            _, inv_term = inv
            res += "%d: %s" % (i, inv_term) + "\n"

        return res

    def replace_states(self, t: Term) -> Term:
        """Replace states by their corresponding numbers."""
        if t in self.states:
            return Nat(self.state_map[t])
        elif t.is_comb():
            return self.replace_states(t.fun)(self.replace_states(t.arg))
        else:
            return t

    def get_subgoal(self, inv_id: int, rule_id: int, case_id: int, hint: Any):
        """Obtain the subgoal for the given case and hint.

        inv_id: index of the invariant to be shown at the end of the
                transition.
        rule_id: index of the transition rule.
        case_id: index of the case. The cases are as follows:
            - 0 to n-1: parameter in rule equals i'th parameter in inv.
            - n: parameter in rule does not equal any parameter in inv.
        hint: either:
            - GUARD: invariant is implied by the guard.
            - PRE: invariant is implied by the same invariant in the
                   previous state.
            - INV, i, inst:
                Invariant is implied by the guard and a different
                invariant i in the previous state. inst is a list specifying
                how to instantiate the invariant.

        """
        rule_var, guard, assigns = self.rules[rule_id]
        inv_vars, inv = self.invs[inv_id]
        assert case_id >= 0 and case_id <= len(inv_vars), \
               "get_subgoal: unexpected case_id."

        # Obtain invariant on the updated state.
        def subst(t):
            if t.is_comb() and t.fun in self.vars and t.arg in inv_vars:
                # Substitution for a parameterized variable
                if case_id < len(inv_vars) and inv_vars[case_id] == t.arg and \
                   t.fun(rule_var) in assigns:
                    return assigns[t.fun(rule_var)]
                elif t.fun in assigns:
                    return assigns[t.fun](t.arg)
                else:
                    return t
            elif t.is_var():
                # Substitution for a non-parameterized variable
                if t in assigns:
                    return assigns[t]
                else:
                    return t
            elif t.is_const():
                return t
            elif t.is_comb():
                return subst(t.fun)(subst(t.arg))
            else:
                raise NotImplementedError

        inv_after = subst(inv)
        if hint == GUARD:
            return Implies(guard, inv_after)
        elif hint == PRE:
            return Implies(inv, inv_after)
        else:
            hint_ty, hint_inv_id, subst_vars = hint
            if hint_ty == INV:
                inv_vars, inv = self.invs[hint_inv_id]
                inv_var_nms = [v.name for v in inv_vars]
                subst = Inst((nm, Var(subst_var, NatType)) for nm, subst_var in zip(inv_var_nms, subst_vars))
                inv_subst = inv.subst(subst)
                return Implies(inv_subst, guard, inv_after)

    def verify_subgoal(self, inv_id: int, rule_id: int, case_id: int, hint: Any):
        """Verify the subgoal from the given hints.

        In addition to the assumptions given in get_subgoal, we need
        some additional assumptions, including distinctness of states.

        """
        goal = self.get_subgoal(inv_id, rule_id, case_id, hint)
        goal = self.replace_states(goal)
        if not z3wrapper.z3_loaded:  # never report a subgoal as verified unchecked
            raise z3wrapper.Z3Exception("paraverifier: the Z3 solver is not installed "
                                        "(pip install z3-solver)")
        ans = z3wrapper.solve(goal)
        return goal, ans

    def add_invariant(self):
        """Add the invariant for the system in GCL."""
        s = Var("s", gcl.stateT)
        invC = Const("inv", TFun(gcl.stateT, BoolType))
        inv_rhs = And(*[gcl.convert_term(self.var_map, s, t) for _, t in self.invs])
        prop = Eq(invC(s), inv_rhs)

        exts = [
            extension.Constant("inv", TFun(gcl.stateT, BoolType)),
            extension.Theorem("inv_def", Thm(prop))
        ]
        theory.thy.unchecked_extend(exts)
        # print(printer.print_extensions(exts))

    def add_semantics(self):
        """Add the semantics of the system in GCL."""
        transC = Const("trans", TFun(gcl.stateT, gcl.stateT, BoolType))
        s = Var("s", gcl.stateT)
        rules = []
        for i, (_, guard, assign) in enumerate(self.rules):
            t = gcl.convert_term(self.var_map, s, guard)
            t2 = gcl.mk_assign(self.var_map, s, assign)
            rules.append({'name': "trans_rule" + str(i), 'prop': Implies(t, transC(s, t2))})

        item = items.Inductive()
        item.name = 'trans'
        item.cname = 'trans'
        item.type = TFun(gcl.stateT, gcl.stateT, BoolType)
        item.rules = rules
        exts = item.get_extension()
        theory.thy.unchecked_extend(exts)
        # print(printer.print_extensions(exts))

    def get_proof(self):
        """Incomplete: builds proof terms for the transition cases and returns nothing."""
        invC = Const("inv", TFun(gcl.stateT, BoolType))
        transC = Const("trans", TFun(gcl.stateT, gcl.stateT, BoolType))
        s1 = Var("s1", gcl.stateT)
        s2 = Var("s2", gcl.stateT)
        prop = Thm(Implies(invC(s1), transC(s1,s2), invC(s2)))  # noqa: F841
        # print(printer.print_thm(prop))

        trans_pt = ProofTerm.assume(transC(s1,s2))  # noqa: F841
        # print(printer.print_thm(trans_pt.th))
        P = Implies(invC(s1), invC(s2))
        ind_pt = apply_theorem("trans_cases", inst=Inst(a1=s1, a2=s2, P=P))
        # print(printer.print_thm(ind_pt.th))

        ind_As, ind_C = ind_pt.prop.strip_implies()
        for ind_A in ind_As[1:-1]:
            # print("ind_A: ", ind_A)
            vars, As, C = logic.strip_all_implies(ind_A, ["s", "k"])
            # for A in As:
            #     print("A: ", A)
            # print("C: ", C)
            eq1 = ProofTerm.assume(As[0])
            eq2 = ProofTerm.assume(As[1])
            guard = ProofTerm.assume(As[2])  # noqa: F841
            inv_pre = ProofTerm.assume(As[3]).on_arg(rewr_conv(eq1)).on_prop(rewr_conv("inv_def"))  # noqa: F841
            C_goal = ProofTerm.assume(C).on_arg(rewr_conv(eq2)).on_prop(rewr_conv("inv_def"))  # noqa: F841
            # for t in inv_pre.prop.strip_conj():
            #     print("inv_pre: ", t)
            # for t in C_goal.prop.strip_conj():
            #     print("C_goal: ", t)


def load_system(filename: str) -> ParaSystem:
    """Load a parametrized system from ``examples/<filename>.json``.

    Side effects: replaces the current theory with ``gcl`` (via
    ``basic.load_theory``), and registers each state with a term
    signature and a ``<state>_def`` theorem.
    """
    dn = os.path.dirname(os.path.realpath(__file__))
    with open(os.path.join(dn, 'examples/' + filename + '.json'), encoding='utf-8') as a:
        data = json.load(a)

    basic.load_theory('gcl')

    name = data['name']
    vars = []
    for nm, str_T in data['vars'].items():
        T = parser.parse_type(str_T)
        vars.append(Var(nm, T))

    for i, nm in enumerate(data['states']):
        theory.thy.add_term_sig(nm, NatType)
        theory.thy.add_theorem(nm + "_def", Thm(Eq(Const(nm, NatType), Nat(i))))

    states = [Const(nm, NatType) for nm in data['states']]

    rules = []
    for rule in data['rules']:
        if isinstance(rule['var'], str):
            rule_var = Var(rule['var'], NatType)
            cur_vars = {v.name: v.T for v in vars + [rule_var]}
        else:
            assert isinstance(rule['var'], list)
            rule_var = [Var(nm, NatType) for nm in rule['var']]
            cur_vars = {v.name: v.T for v in vars + rule_var}

        with context.fresh_context(vars=cur_vars):
            guard = parser.parse_term(rule['guard'])
            assign = dict()
            for k, v in rule['assign'].items():
                assign[parser.parse_term(k)] = parser.parse_term(v)
            rules.append((rule_var, guard, assign))

    invs = []
    for inv in data['invs']:
        inv_vars = [Var(nm, NatType) for nm in inv['vars']]
        with context.fresh_context(vars={v.name: v.T for v in vars + inv_vars}):
            prop = parser.parse_term(inv['prop'])
        invs.append((inv_vars, prop))

    return ParaSystem(name, vars, states, rules, invs)

def load_hints(filename: str) -> list[Any]:
    """Load verification hints from ``examples/<filename>.txt``.

    Returns a list where each hint is either
    ``(inv_id, rule_id, case_id, kind)`` or
    ``(inv_id, rule_id, case_id, (kind, int, list[str]))``.
    """
    dn = os.path.dirname(os.path.realpath(__file__))
    with open(os.path.join(dn, 'examples/' + filename + '.txt'), encoding='utf-8') as a:
        lines = a.readlines()

    hints = []
    for line in lines:
        args = [s.strip() for s in line.split(",")]
        inv_id, rule_id, case_id = int(args[0]), int(args[1]), int(args[2])
        if len(args) == 4:
            hints.append((inv_id, rule_id, case_id, convert_hint_type(args[3])))
        else:
            hints.append((inv_id, rule_id, case_id, (convert_hint_type(args[3]), int(args[4]), args[5:])))

    return hints
