"""The instance solver and ``by(linarith)`` on the shapes quantified facts really have."""

import unittest

from holpy.logic.pyproof import compile_source


def build(src: str, theory: str = "real"):
    ct = compile_source(src, filename="t.py", theory_name=theory)
    ct.check()
    return ct


class InstanceSolverTest(unittest.TestCase):
    def test_iff_fact_works_in_both_directions(self) -> None:
        ct = build('''
def f(P: Pred[nat], Q: Pred[nat], n: nat):
    given(all(P(m) == Q(m) for m in nat), Q(n))
    show(P(n))
    assert P(n), by(auto)
''')
        self.assertIn("instance", [s for _, s in ct.auto_steps])

    def test_conjunction_fact_is_split_for_instances_and_arithmetic(self) -> None:
        ct = build('''
def f(u: Fn[nat, real], m: nat, j: nat):
    given(j <= m, h=any((k <= m) & all(u(i) <= u(k) for i in nat if i <= m) for k in nat))
    show(any(u(j) <= u(k) for k in nat))
    k = choose(h)
    assert k <= m + 1, by(linarith)
    assert u(j) <= u(k), by(auto)
    assert any(u(j) <= u(k2) for k2 in nat), by(witness=k)
''')
        self.assertEqual(ct.gaps, [])

    def test_forall_after_premise_is_flattened_and_conditions_come_from_scope(self) -> None:
        ct = build('''
def f(F: Fn[Fn[nat, real], Fn[nat, real]], n: nat, k: nat, a: Fn[nat, real], b: Fn[nat, real]):
    given(all(all(F(x)(i) <= F(y)(i) for i in nat if i <= n)
              for x in type(a) for y in type(a) if all(x(j) <= y(j) for j in nat if j <= n)),
          all(a(j) <= b(j) for j in nat if j <= n), k <= n)
    show(F(a)(k) <= F(b)(k))
    assert F(a)(k) <= F(b)(k), by(auto)
''')
        self.assertEqual(ct.gaps, [])

    def test_a_forall_claim_is_an_instance_of_a_forall_fact(self) -> None:
        ct = build('''
def f(P: Pred[nat], Q: Pred[nat], R: Pred[nat]):
    given(all(R(m) for m in nat if P(m)), all(P(m) for m in nat if Q(m)))
    show(all(R(m) for m in nat if Q(m)))
    for m in nat:
        if Q(m):
            assert P(m), by(auto)
            assert R(m), by(auto)
''')
        self.assertEqual(ct.gaps, [])

    def test_a_claim_that_is_itself_quantified_is_proved_by_instance(self) -> None:
        ct = build('''
def f(P: Pred[nat], R: Fn[nat, nat, bool], n: nat):
    given(all(all(R(k, m) for m in nat if m <= k) for k in nat if P(k)), P(n))
    show(all(R(n, m) for m in nat if m <= n))
    assert all(R(n, m) for m in nat if m <= n), by(auto)
''')
        self.assertIn("instance", [s for _, s in ct.auto_steps])


if __name__ == "__main__":
    unittest.main()
