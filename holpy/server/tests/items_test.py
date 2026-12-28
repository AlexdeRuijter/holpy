"""Unit test for items module."""

import unittest

from holpy.kernel import theory
from holpy.kernel.thm import Thm
from holpy.logic import basic
from holpy.server import items
from holpy.syntax import parser, printer
from holpy.syntax.settings import global_setting


class ItemsTest(unittest.TestCase):
    def setUp(self):
        # Error messages print types, in whatever form an earlier test may have left.
        settings = global_setting(unicode=False, highlight=False)
        settings.__enter__()
        self.addCleanup(settings.__exit__, None, None, None)

    def testDatatypeNat(self):
        basic.load_theory('logic_base')
        nat_item = items.parse_item({
            "args": [],
            "constrs": [
                {"args": [], "name": "zero", "type": "nat"},
                {"args": ["n"], "name": "Suc", "type": "nat => nat"}
            ],
            "name": "nat",
            "ty": "type.ind"
        })
        self.assertIsNone(nat_item.error)
        ext = nat_item.get_extension()
        theory.thy.unchecked_extend(ext)
        ext_output = [
            "Type nat 0",
            "Constant zero :: nat",
            "Constant Suc :: nat => nat",
            "Theorem nat_zero_Suc_neq: ~(0 = Suc n)",
            "Theorem nat_Suc_inject: Suc n = Suc n1 --> n = n1",
            "Theorem nat_induct: P 0 --> (!n. P n --> P (Suc n)) --> P x",
            "Attribute nat_induct [var_induct]"
        ]

        with global_setting(unicode=False):
            self.assertEqual(printer.print_extensions(ext), '\n'.join(ext_output))

    def testDatatypeList(self):
        basic.load_theory('logic_base')
        list_item = items.parse_item({
            "args": ["a"],
            "constrs": [
                {"args": [], "name": "nil", "type": "'a list"},
                {"args": ["x", "xs"], "name": "cons", "type": "'a => 'a list => 'a list"}
            ],
            "name": "list",
            "ty": "type.ind"
        })
        self.assertIsNone(list_item.error)
        ext = list_item.get_extension()
        theory.thy.unchecked_extend(ext)
        ext_output = [
            "Type list 1",
            "Constant nil :: 'a list",
            "Constant cons :: 'a => 'a list => 'a list",
            "Theorem list_nil_cons_neq: ~([] = x # xs)",
            "Theorem list_cons_inject: x # xs = x1 # xs1 --> x = x1 & xs = xs1",
            "Theorem list_induct: P [] --> (!x1. !xs. P xs --> P (x1 # xs)) --> P x",
            "Attribute list_induct [var_induct]"
        ]

        with global_setting(unicode=False):
            self.assertEqual(printer.print_extensions(ext), '\n'.join(ext_output))

    def testDatatypeProd(self):
        basic.load_theory('logic_base')
        prod_item = items.parse_item({
            "args": ["a", "b"],
            "constrs": [
                {"args": ["a", "b"], "name": "Pair", "type": "'a => 'b => ('a, 'b) prod"}
            ],
            "name": "prod",
            "ty": "type.ind"
        })
        self.assertIsNone(prod_item.error)
        ext = prod_item.get_extension()
        theory.thy.unchecked_extend(ext)
        ext_output = [
            "Type prod 2",
            "Constant Pair :: 'a => 'b => ('a, 'b) prod",
            "Theorem prod_Pair_inject: Pair a b = Pair a1 b1 --> a = a1 & b = b1",
            "Theorem prod_induct: (!a. !b. P (Pair a b)) --> P x",
            "Attribute prod_induct [var_induct]"
        ]

        with global_setting(unicode=False):
            self.assertEqual(printer.print_extensions(ext), '\n'.join(ext_output))

    def testFunPlus(self):
        basic.load_theory('nat', limit=('def', 'one'))
        plus_item = items.parse_item({
            "name": "plus",
            "rules": [
                {"prop": "0 + n = n"},
                {"prop": "Suc m + n = Suc (m + n)"}
            ],
            "ty": "def.ind",
            "type": "nat ⇒ nat ⇒ nat"
        })
        self.assertIsNone(plus_item.error)
        ext = plus_item.get_extension()
        theory.thy.unchecked_extend(ext)
        ext_output = [
            "Constant plus :: nat => nat => nat",
            "Theorem plus_def_1: 0 + n = n",
            "Attribute plus_def_1 [hint_rewrite]",
            "Theorem plus_def_2: Suc m + n = Suc (m + n)",
            "Attribute plus_def_2 [hint_rewrite]"
        ]

        with global_setting(unicode=False):
            self.assertEqual(printer.print_extensions(ext), '\n'.join(ext_output))

    def testPredEven(self):
        basic.load_theory('nat', limit=('def', 'one'))
        even_item = items.parse_item({
            "name": "even",
            "rules": [
                {"name": "even_zero", "prop": "even 0"},
                {"name": "even_Suc", "prop": "even n --> even (Suc (Suc n))"}
            ],
            "ty": "def.pred",
            "type": "nat => bool"
        })
        self.assertIsNone(even_item.error)
        ext = even_item.get_extension()
        theory.thy.unchecked_extend(ext)
        ext_output = [
            "Constant even :: nat => bool",
            "Theorem even_zero: even 0",
            "Attribute even_zero [hint_backward]",
            "Theorem even_Suc: even n --> even (Suc (Suc n))",
            "Attribute even_Suc [hint_backward]",
            "Theorem even_cases: even _a1 --> (_a1 = 0 --> P) --> (!n. _a1 = Suc (Suc n) --> even n --> P) --> P",
            "Theorem even_rule_induct: P 0 --> (!n. even n --> P n --> P (Suc (Suc n))) --> even _a1 --> P _a1"
        ]

        with global_setting(unicode=False):
            self.assertEqual(printer.print_extensions(ext), '\n'.join(ext_output))

    def parsePred(self, type, *props):
        """Parse a def.pred item named p in theory nat; return its error as a string."""
        basic.load_theory('nat')
        item = items.parse_item({
            "name": "p", "ty": "def.pred", "type": type,
            "rules": [{"name": "p_%d" % i, "prop": prop} for i, prop in enumerate(props)]})
        return str(item.error)

    def testPredAcceptsSideConditions(self):
        self.assertEqual(self.parsePred(
            "nat => nat => bool", "p 0 n", "m < n --> p m n --> ~(m = 0) --> p (Suc m) n"), "None")

    def testPredRejectsNonPositive(self):
        for prop in ["~(p n) --> p n",
                     "(p n --> false) --> p n",
                     "(!m. p m) --> p n",
                     "p (if p 0 then 0 else 1) --> p n"]:
            self.assertRegex(self.parsePred("nat => bool", prop),
                             "a premise must be|occurs in an argument")

    def testPredRejectsExtraTypeVariable(self):
        self.assertIn("type variables not in", self.parsePred(
            "nat => bool", "(!x::'a. !y. x = y) --> p n"))

    def testPredRejectsReservedNames(self):
        self.assertIn("reserved variable name", self.parsePred("nat => bool", "p P"))
        self.assertIn("wrong number of arguments", self.parsePred("nat => nat => bool", "p n"))

    def testDatatypeDistinctnessSharedArgNames(self):
        basic.load_theory('logic_base')
        item = items.parse_item({
            "ty": "type.ind", "name": "t2", "args": [], "constrs": [
                {"name": "A", "args": ["x", "y"], "type": "bool => bool => t2"},
                {"name": "B", "args": ["x", "x1"], "type": "bool => bool => t2"}]})
        self.assertIsNone(item.error)
        theory.thy.unchecked_extend(item.get_extension())
        with global_setting(unicode=False):
            self.assertEqual(str(theory.thy.get_theorem("t2_A_B_neq", svar=False)),
                             "|- ~(A x y = B x1 x11)")

    def testDatatypeRejectsUnsoundConstructors(self):
        """Each of these would add axioms that no type satisfies."""
        base = ("nil2", "'a foo", [])
        for error, *constrs in [
                # An injection of the predicates on foo into foo contradicts Cantor's theorem.
                ("inside the argument type 'a foo => bool", base, ("K", "('a foo => bool) => 'a foo", ["f"])),
                ("inside the argument type nat foo", base, ("K", "nat foo => 'a foo", ["x"])),
                ("must return 'a foo, not bool", base, ("K", "nat => bool", ["n"])),
                ("not arguments of the type: 'b", base, ("K", "'b => 'a foo", ["x"])),
                ("one name for each argument", base, ("K", "nat => nat => 'a foo", ["n", "n"])),
                ("one name for each argument", base, ("K", "nat => 'a foo", [])),
                ("no argument of the type itself", ("K", "'a foo => 'a foo", ["x"])),
                ("no argument of the type itself",)]:
            with self.subTest(error, constrs=constrs):
                basic.load_theory("nat")
                item = items.parse_item({"ty": "type.ind", "name": "foo", "args": ["a"], "constrs": [
                    {"name": name, "type": T, "args": args} for name, T, args in constrs]})
                self.assertIn(error, str(item.error))

    def testDefinitionRejectsSelfReference(self):
        basic.load_theory('logic_base')
        item = items.parse_item({
            "name": "badc", "prop": "badc <--> ~badc", "ty": "def", "type": "bool"})
        self.assertIn("occurs in its own definition", str(item.error))

    def testDefinitionRejectsSelfReferenceAtInstance(self):
        basic.load_theory('nat')
        item = items.parse_item({
            "name": "badp", "prop": "badp x <--> ~(badp (0::nat))", "ty": "def",
            "type": "'a => bool"})
        # The constant has its declared type while its definition is read, so a
        # use at another instance does not even type-check.
        self.assertIsNotNone(item.error)

    def testSecondDefinitionIsRefused(self):
        """Real addition is declared with axioms, so a definition would contradict them."""
        basic.load_theory("real")
        for data in (
                {"ty": "def", "name": "plus", "type": "real => real => real", "prop": "x + y = 0"},
                {"ty": "type.ax", "name": "real", "args": []}):
            item = items.parse_item(data)
            self.assertIsNone(item.error)
            with self.assertRaisesRegex(theory.TheoryException, "already exists"):
                theory.thy.unchecked_extend(item.get_extension())
        item = items.parse_item({"ty": "type.ind", "name": "real", "args": [], "constrs": []})
        self.assertRegex(str(item.error), "real already exists")

    def loadItems(self, *data, theory_name="list"):
        """Add the items to the theory as the loader does, up to the first one it refuses.

        Return the position of that item and its error, or None if all are accepted.
        """
        basic.load_theory(theory_name)
        for i, item_data in enumerate(data):
            item = items.parse_item(item_data)
            if item.error:
                return i, str(item.error)
            theory.thy.unchecked_extend(item.get_extension())
        return None

    def overloaded(self, name, T):
        return {"ty": "def.ax", "name": name, "type": T, "overloaded": True}

    def definition(self, name, T, prop):
        return {"ty": "def", "name": name, "type": T, "prop": prop}

    def assertRefused(self, pos, error, *data):
        res = self.loadItems(*data)
        self.assertIsNotNone(res, "all items were accepted")
        self.assertEqual(res[0], pos)
        self.assertIn(error, res[1])

    def testUseBeforeDefinitionIsRefused(self):
        """With all three items loaded, c <--> ~d and d <--> c prove false."""
        self.assertRefused(
            1, "Definition d: rests on c :: bool, which is not defined yet",
            self.overloaded("c", "'a"),
            self.definition("d", "bool", "d <--> (c::bool)"),
            self.definition("c", "bool", "(c::bool) <--> ~d"))

    def testSecondOverloadedDeclarationIsRefused(self):
        """It would allow a second definition of addition on nat."""
        self.assertRefused(0, "Constant plus already exists",
                           self.overloaded("plus", "bool => bool => bool"))

    def testUseBeforeDefinitionThroughGenericConstantIsRefused(self):
        """A constant defined for all types can use c at the type where c is defined later."""
        overloaded = self.overloaded("c", "'a => bool")
        generic = self.definition("d", "'a => bool", "d (x::'a) <--> (c::'a => bool) x")
        self.assertRefused(
            2, "Definition c: rests on c :: nat => bool, which is being defined",
            overloaded, generic,
            self.definition("c", "nat => bool", "(c::nat => bool) n <--> ~((d::nat => bool) n)"))
        self.assertRefused(
            2, "Definition e: rests on c :: nat => bool, which is not defined yet",
            overloaded, generic, self.definition("e", "nat => bool", "e n <--> d (n::nat)"))
        self.assertIsNone(self.loadItems(
            overloaded, generic,
            self.definition("c", "nat => bool", "(c::nat => bool) n <--> n = 0"),
            self.definition("e", "nat => bool", "e n <--> d (n::nat)"),
            self.definition("c", "bool => bool", "(c::bool => bool) b <--> d (0::nat)")))

    def testDefinitionAtOwnInstanceIsRefused(self):
        """c at 'a list may not use c at nat list, which is one of its instances."""
        overloaded = self.overloaded("c", "'a => bool")
        use = "~(!y::nat list. (c::nat list => bool) y)"
        error = "c: rests on c :: nat list => bool, which is being defined"
        lhs = "(c::'a list => bool) "
        self.assertRefused(1, "Definition " + error, overloaded, self.definition(
            "c", "'a list => bool", lhs + "x <--> " + use))
        self.assertRefused(1, "Fun " + error, overloaded, {
            "ty": "def.ind", "name": "c", "type": "'a list => bool",
            "rules": [{"prop": lhs + "[] <--> " + use}, {"prop": lhs + "(a # x) <--> true"}]})
        self.assertRefused(1, "Inductive " + error, overloaded, {
            "ty": "def.pred", "name": "c", "type": "'a list => bool",
            "rules": [{"name": "c_intro", "prop": use + " --> " + lhs + "x"}]})
        # At the type of the elements the recursion ends.
        self.assertIsNone(self.loadItems(overloaded, {
            "ty": "def.ind", "name": "c", "type": "'a list => bool", "rules": [
                {"prop": lhs + "[] <--> true"},
                {"prop": lhs + "(a # x) <--> (c::'a => bool) a & " + lhs + "x"}]}))

    def testGrowingRecursionThroughTypesIsRefused(self):
        """c at ('a list, 'b list) uses c at ('b, 'a list list), whose instances come back to it."""
        overloaded = self.overloaded("c", "'a => 'b => bool")
        T = "'a list => 'b list => bool"
        self.assertRefused(
            1, "whose definition could rest on this one in turn", overloaded,
            self.definition("c", T, "(c::%s) x y <--> ~(!u::'b. !v::'a list list. "
                                    "(c::'b => 'a list list => bool) u v)" % T))
        self.assertIsNone(self.loadItems(overloaded, self.definition(
            "c", T, "(c::%s) x y <--> ~(!u::'b. !v::'a. (c::'b => 'a => bool) u v)" % T)))

    def testUseOfPartlyDefinedInstanceIsRefused(self):
        """c is defined at nat list only, so its use at 'a list may mean anything."""
        self.assertRefused(
            2, "c is defined at nat list => bool, not at all of 'a list => bool",
            self.overloaded("c", "'a => bool"),
            self.definition("c", "nat list => bool", "(c::nat list => bool) x <--> x = []"),
            self.definition("d", "'a list => bool", "d x <--> (c::'a list => bool) x"))

    def testUseOfUnknownTypeIsRefused(self):
        """A type could otherwise be defined later from what is defined here."""
        self.assertRefused(0, "Unknown type later", self.definition(
            "d", "bool", "d <--> (!x::later. !y. x = y)"))

    def testTypedefRejectsConstantWithoutDefinition(self):
        """A type is fixed once defined, so no constant it rests on may get a definition later."""
        basic.load_theory("nat")
        theory.thy.unchecked_extend(items.parse_item(
            self.overloaded("c", "'a => bool")).get_extension())
        theory.thy.unchecked_extend(items.parse_item(self.definition(
            "d", "'a => bool", "d (x::'a) <--> (!y::'a. (c::'a => bool) y)")).get_extension())
        for pred, args, rep_type, error in [
                ("%n::nat. n = 0 | d (0::nat)", [], "nat", "c :: nat => bool, which is not defined yet"),
                ("%x::'a. d x --> d x", ["a"], "'a",
                 "c :: 'a => bool, which has no definition yet at some types")]:
            theory.thy.add_theorem("w%d" % len(args), Thm(parser.parse_term(
                "?" + pred[1:])))
            item = items.parse_item({
                "ty": "type.def", "name": "small", "args": args, "rep_type": rep_type,
                "pred": pred, "witness": "w%d" % len(args), "abs": "f", "rep": "g"})
            with self.subTest(pred):
                self.assertIn(error, str(item.error))

    def testDefinitionRejectsExtraTypeVariable(self):
        basic.load_theory('logic_base')
        item = items.parse_item({
            "name": "badt", "prop": "badt <--> (!x::'a. !y. x = y)", "ty": "def",
            "type": "bool"})
        self.assertIn("type variables in rhs", str(item.error))

    def testDefinitionAcceptsPolymorphic(self):
        basic.load_theory('logic_base')
        item = items.parse_item({
            "name": "all_eq", "prop": "all_eq x <--> (!y. x = y)", "ty": "def",
            "type": "'a => bool"})
        self.assertIsNone(item.error)

    def parseTypedef(self, pred, witness_prop, *, args=(), rep_type="nat", name="small", **other):
        """Parse a type.def item in theory nat whose witness states witness_prop."""
        basic.load_theory('nat')
        theory.thy.add_theorem("small_ex", Thm(parser.parse_term(witness_prop)))
        return items.parse_item({
            "ty": "type.def", "name": name, "args": list(args), "rep_type": rep_type,
            "pred": pred, "witness": "small_ex", "abs": "Abs_" + name, "rep": "Rep_" + name,
            **other})

    def testTypedef(self):
        item = self.parseTypedef("%n::nat. n <= 2", "?n::nat. n <= 2")
        self.assertIsNone(item.error)
        self.assertFalse(theory.thy.has_type_sig("small"))
        theory.thy.unchecked_extend(item.get_extension())
        with global_setting(unicode=False, highlight=False):
            self.assertEqual(str(theory.thy.get_theorem("small_abs_rep", svar=False)),
                             "|- Abs_small (Rep_small a) = a")
            self.assertEqual(str(theory.thy.get_theorem("small_rep_abs", svar=False)),
                             "|- r <= 2 <--> Rep_small (Abs_small r) = r")

    def testTypedefTypeArgument(self):
        item = self.parseTypedef("%s::'a => bool. s = s", "?s::'a => bool. s = s",
                                 args=["a"], rep_type="'a => bool")
        self.assertIsNone(item.error)
        theory.thy.unchecked_extend(item.get_extension())
        with global_setting(unicode=False, highlight=False):
            self.assertEqual(str(theory.thy.get_term_sig("Abs_small")),
                             "('a => bool) => 'a small")

    def testTypedefRoundTrip(self):
        item = self.parseTypedef("%n::nat. n <= 2", "?n::nat. n <= 2")
        self.assertEqual(items.parse_item(item.export_json()), item)
        with global_setting(unicode=True, highlight=False):
            self.assertEqual(items.parse_edit(item.get_display()), item)

    def testTypedefRejects(self):
        two = "?n::nat. n <= 2"
        for error, item in [
                ("must state", self.parseTypedef("%n::nat. n = 0", two)),
                ("no theorem", self.parseTypedef("%n::nat. n <= 2", two, witness="nothing")),
                ("free variables", self.parseTypedef("%n::nat. n <= m", "?n::nat. n <= m")),
                ("predicate has type", self.parseTypedef("%n::nat. n + 1", two)),
                ("not arguments of the type", self.parseTypedef(
                    "%s::'a => bool. s = s", "?s::'a => bool. s = s", rep_type="'a => bool")),
                ("not arguments of the type", self.parseTypedef(
                    "%n::nat. (!x::'a. !y. x = y)", "?n::nat. (!x::'a. !y. x = y)")),
                ("must be distinct", self.parseTypedef("%n::nat. n <= 2", two, args=["a", "a"])),
                ("type already exists", self.parseTypedef("%n::nat. n <= 2", two, name="nat")),
                ("constant Suc already exists", self.parseTypedef("%n::nat. n <= 2", two, abs="Suc")),
                ("different names", self.parseTypedef("%n::nat. n <= 2", two, abs="f", rep="f")),
                ("rests on plus :: bool => bool => bool, which is not defined yet", self.parseTypedef(
                    "%b::bool. b + b", "?b::bool. b + b", rep_type="bool"))]:
            with self.subTest(error):
                self.assertIn(error, str(item.error))

    def testTypedefRejectsWitnessWithHypothesis(self):
        basic.load_theory('nat')
        prop = parser.parse_term("?n::nat. n < 0")
        theory.thy.add_theorem("none", Thm(prop, prop))
        item = items.parse_item({
            "ty": "type.def", "name": "none", "args": [], "rep_type": "nat",
            "pred": "%n::nat. n < 0", "witness": "none", "abs": "f", "rep": "g"})
        self.assertIn("must state", str(item.error))

    def parseFun(self, type, *props):
        """Parse a def.ind item named f in theory list; return its error as a string."""
        basic.load_theory('list')
        item = items.parse_item({
            "name": "f", "rules": [{"prop": prop} for prop in props], "ty": "def.ind",
            "type": type})
        return str(item.error)

    def testFunAcceptsPrimitiveRecursion(self):
        self.assertEqual(self.parseFun("nat => nat", "f 0 = 1", "f (Suc n) = f n + f n"), "None")
        # patterns on two arguments, recursion on either
        self.assertEqual(self.parseFun(
            "nat list => nat => nat", "f (x # xs) 0 = x", "f (x # xs) (Suc n) = f xs n"), "None")
        # a part two constructors deep, and a call under a binder
        self.assertEqual(self.parseFun(
            "nat => bool", "f 0 <--> true", "f (Suc 0) <--> false",
            "f (Suc (Suc n)) <--> (!m::nat. f n)"), "None")
        # no recursion at all
        self.assertEqual(self.parseFun("nat => nat => nat", "f m n = m + n"), "None")

    def testFunRejectsNonTerminating(self):
        for props in [("f n = Suc (f n)",),
                      ("f 0 = 0", "f (Suc n) = f (Suc n)"),
                      ("f 0 = 0", "f (Suc n) = f (n + 1)"),
                      ("f 0 = 0", "f (Suc n) = f (f n)")]:
            self.assertIn("recursive calls must be", self.parseFun("nat => nat", *props))
        # each call decreases some argument, but not the same one
        self.assertIn("recursive calls must be", self.parseFun(
            "nat => nat => nat", "f 0 n = 0", "f (Suc m) 0 = 0",
            "f (Suc m) (Suc n) = f m (Suc (Suc n)) + f (Suc (Suc m)) n"))

    def testFunRejectsOverlap(self):
        self.assertIn("two rules apply", self.parseFun("nat => nat", "f n = 0", "f 0 = 1"))
        self.assertIn("two rules apply", self.parseFun(
            "nat => nat => nat", "f 0 = (%n. 0)", "f m n = 1"))

    def testFunRejectsNonPattern(self):
        self.assertIn("constructor patterns", self.parseFun("nat => nat", "f (m + n) = m"))
        self.assertIn("must be distinct", self.parseFun("nat => nat => nat", "f n n = 0"))

    def testFunRejectsExtraTypeVariable(self):
        self.assertIn("type variables in rhs", self.parseFun(
            "nat => bool", "f n <--> (!x::'a. !y. x = y)"))


if __name__ == "__main__":
    unittest.main()
