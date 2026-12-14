"""``eventually(P(n) for n in nat)`` and the instance solver."""

import unittest

from holpy.logic.pyproof import PyProofError, compile_source


def build(src: str):
    return compile_source(src, filename="t.py", theory_name="real")


class EventuallyTest(unittest.TestCase):
    def test_reads_as_exists_forall(self) -> None:
        ct = build('''
def f(P: Pred[nat]):
    show(eventually(P(n) for n in nat))
    ...
''')
        self.assertEqual(str(ct.prop), "?N. !n. N <= n --> P n")

    def test_for_block_proves_it(self) -> None:
        ct = build('''
def f(u: Fn[nat, real], v: Fn[nat, real]):
    given(all(u(n) <= v(n) for n in nat))
    show(eventually(u(n) <= v(n) for n in nat))
    for n in nat:
        assert u(n) <= v(n), by(auto)
''')
        self.assertEqual(ct.check().hyps, ())

    def test_two_facts_combine(self) -> None:
        ct = build('''
def f(P: Pred[nat], Q: Pred[nat]):
    given(a=eventually(P(n) for n in nat), b=eventually(Q(n) for n in nat))
    show(eventually(P(n) and Q(n) for n in nat))
    assert eventually(P(n) and Q(n) for n in nat), by(auto)
''')
        self.assertEqual(ct.check().hyps, ())
        self.assertIn("eventually", [s for _, s in ct.auto_steps])

    def test_three_parts_and_a_forall_fact(self) -> None:
        ct = build('''
def f(P: Pred[nat], Q: Pred[nat], R: Pred[nat]):
    given(a=eventually(P(n) for n in nat), b=eventually(Q(n) for n in nat),
          c=all(R(n) for n in nat))
    show(eventually(P(n) and (Q(n) and R(n)) for n in nat))
    assert eventually(P(n) and (Q(n) and R(n)) for n in nat), by(auto)
''')
        self.assertEqual(ct.check().hyps, ())

    def test_choose_unpacks_it_and_auto_instantiates(self) -> None:
        ct = build('''
def f(P: Pred[nat]):
    given(a=eventually(P(n) for n in nat))
    show(any(P(k) for k in nat))
    N = choose(a)
    assert P(N + 1), by(auto)
    assert any(P(k) for k in nat), by(witness=N + 1)
''')
        self.assertEqual(ct.check().hyps, ())

    def test_choose_on_a_written_out_exists_forall(self) -> None:
        ct = build('''
def f(P: Pred[nat]):
    given(h=any(all(P(n) for n in nat if N <= n) for N in nat))
    show(any(P(k) for k in nat))
    N = choose(h)
    assert P(N), by(auto)
    assert any(P(k) for k in nat), by(witness=N)
''')
        self.assertEqual(ct.check().hyps, ())

    def test_unrelated_facts_do_not_prove_it(self) -> None:
        with self.assertRaises(PyProofError):
            build('''
def f(P: Pred[nat], Q: Pred[nat]):
    given(a=eventually(P(n) for n in nat))
    show(eventually(P(n) and Q(n) for n in nat))
    assert eventually(P(n) and Q(n) for n in nat), by(auto)
''')

    def test_theory_metric_keeps_its_own_constant_out_of_the_way(self) -> None:
        # `metric` has a constant `eventually` on nets; the surface word still reads the
        # generator form
        ct = compile_source('''
def f(P: Pred[nat]):
    given(all(P(n) for n in nat))
    show(eventually(P(n) for n in nat))
    for n in nat:
        assert P(n), by(auto)
''', filename="t.py", theory_name="metric")
        self.assertEqual(str(ct.prop.arg), "?N. !n. N <= n --> P n")
        self.assertEqual(ct.check().hyps, ())

    def test_only_nat_generators(self) -> None:
        with self.assertRaises(PyProofError):
            build('''
def f(P: Pred[nat]):
    show(eventually(P(n) for n in range(3)))
    ...
''')


class InstanceSolverTest(unittest.TestCase):
    def test_condition_by_arithmetic(self) -> None:
        ct = build('''
def f(P: Pred[nat], m: nat):
    given(h=all(P(n) for n in nat if m <= n))
    show(P(m + 2))
    assert P(m + 2), by(auto)
''')
        self.assertEqual(ct.check().hyps, ())

    def test_unprovable_condition_is_refused(self) -> None:
        with self.assertRaises(PyProofError):
            build('''
def f(P: Pred[nat], m: nat):
    given(h=all(P(n) for n in nat if m + 1 <= n))
    show(P(m))
    assert P(m), by(auto)
''')


if __name__ == "__main__":
    unittest.main()
