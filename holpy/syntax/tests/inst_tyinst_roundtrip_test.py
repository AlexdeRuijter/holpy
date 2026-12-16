import unittest
from holpy.logic import basic, context
from holpy.kernel.term import Inst, TyInst
from holpy.kernel.type import TVar, NatType, BoolType
from holpy.syntax import printer, parser
from holpy.syntax.settings import global_setting

basic.load_theory('logic')

class InstTyinstRoundtripTest(unittest.TestCase):
    def setUp(self):
        # Reload per test: the theory is process-wide and other test
        # modules load theirs after this one is imported.
        basic.load_theory('logic')

    def test_roundtrip_term_only(self):
        from holpy.kernel.term import Const
        inst = Inst({'x': Const('true', BoolType)})
        s = printer.print_str_args('rule', inst, None)
        parsed = parser.parse_inst(str(s))
        self.assertEqual(dict(inst.items()), dict(parsed.items()))
        self.assertTrue(not parsed.tyinst)

    def test_roundtrip_type_only(self):
        inst = Inst()
        inst.tyinst = TyInst({'a': NatType})
        s = printer.print_str_args('rule', inst, None)
        parsed = parser.parse_inst(str(s))
        self.assertTrue(not parsed.items())
        self.assertEqual(str(inst.tyinst), str(parsed.tyinst))

    def test_roundtrip_both(self):
        from holpy.kernel.term import Const
        inst = Inst({'x': Const('true', BoolType)})
        inst.tyinst = TyInst({'a': NatType})
        s = printer.print_str_args('rule', inst, None)
        parsed = parser.parse_inst(str(s))
        self.assertEqual(dict(inst.items()), dict(parsed.items()))
        self.assertEqual(str(inst.tyinst), str(parsed.tyinst))

    def test_apply_theorem_for_finite_empty_tyinst(self):
        # Ensure apply_theorem_for with a type instantiation survives roundtrip
        from holpy.kernel.term import Inst, TyInst
        basic.load_theory('logic')
        # Construct an Inst with only a type variable mapping
        inst = Inst()
        inst.tyinst = TyInst({'a': TVar('b')})
        s = printer.print_str_args('apply_theorem_for', ("finite_empty", inst), None)
        # The printed args is a tuple representation; extract the braces part for parsing
        args_str = str(s)
        self.assertIn("'a", args_str)
        start = args_str.find('{')
        end = args_str.rfind('}')
        self.assertGreaterEqual(start, 0)
        self.assertGreaterEqual(end, 0)
        inst_part = args_str[start:end+1]
        parsed_inst = parser.parse_inst(inst_part)
        self.assertEqual(str(inst.tyinst), str(parsed_inst.tyinst))

    def test_roundtrip_var_inst(self):
        # Instances of ordinary variables print as `x := t` and parse back
        # (the printer used to drop them, so a stored `substitution` step
        # failed its re-check).
        from holpy.kernel.term import Const, Var
        inst = Inst({'x': Const('true', BoolType)})
        inst.tyinst = TyInst({'a': NatType})
        inst.var_inst = {'y': Var('z', BoolType), 'b': Const('false', BoolType)}
        with global_setting(unicode=False):
            s = str(printer.print_str_args('substitution', inst, None))
        self.assertEqual(s, "{'a: nat, x: true, b := false, y := z}")
        context.set_context('logic', vars={'z': 'bool'})
        parsed = parser.parse_inst(s)
        self.assertEqual(dict(inst.items()), dict(parsed.items()))
        self.assertEqual(inst.tyinst, parsed.tyinst)
        self.assertEqual(inst.var_inst, parsed.var_inst)

    def test_roundtrip_var_inst_only(self):
        from holpy.kernel.term import Var
        inst = Inst()
        inst.var_inst = {'y': Var('z', BoolType)}
        s = str(printer.print_str_args('substitution', inst, None))
        self.assertEqual(s, "{y := z}")
        context.set_context('logic', vars={'z': 'bool'})
        parsed = parser.parse_inst(s)
        self.assertFalse(parsed.items())
        self.assertEqual(inst.var_inst, parsed.var_inst)

    def test_stored_substitution_rechecks(self):
        # A proof with an ordinary-variable substitution, exported to its stored
        # form (strings) and read back, proves the same theorem.
        from holpy.kernel import theory
        from holpy.kernel.proofterm import ProofTerm
        from holpy.kernel.term import Var, Eq
        from holpy.kernel.proof import Proof
        context.set_context('logic', vars={'y': 'bool', 'z': 'bool'})
        y, z = Var('y', BoolType), Var('z', BoolType)
        inst = Inst()
        inst.var_inst = {'y': z}
        pt = ProofTerm.reflexive(y).substitution(inst)
        self.assertEqual(pt.prop, Eq(z, z))
        stored = sum([printer.export_proof_item(item) for item in pt.export().items], [])
        self.assertIn("{y := z}", [line['args'] for line in stored])
        prf = Proof()
        prf.items = [parser.parse_proof_rule(line) for line in stored]
        self.assertEqual(theory.thy.check_proof(prf), pt.th)

if __name__ == '__main__':
    unittest.main()
