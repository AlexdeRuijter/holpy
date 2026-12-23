# ruff: noqa: F821
"""Proofs of the ``transcendentals`` helpers that connect ``infsum`` to ``real_sums``."""

from __future__ import annotations

from holpy.pyproof import L, by, given, show, theorem


@theorem(theory="transcendentals")
def real_sums_eventually(f: Fn[nat, real], l: real, s: Set[nat]):
    show(real_sums(f, l, s) == all(implies(0 < e, eventually(lambda n: abs(sum(s & nat_interval(0, n), f) - l) < e, sequentially)) for e in real))
    assert real_sums(f, l, s) == all(implies(0 < e, eventually(lambda n: abs(sum(s & nat_interval(0, n), f) - l) < e, sequentially)) for e in real), by(L.real_sums_def, L.tendsto_real_def)


@theorem(theory="transcendentals")
def infsum_unique(f: Fn[nat, real], l: real, s: Set[nat]):
    given(h=real_sums(f, l, s))
    show(infsum(s, f) == l)
    hl: all(implies(0 < e, eventually(lambda n: abs(sum(s & nat_interval(0, n), f) - l) < e, sequentially)) for e in real) = by(L.real_sums_eventually, h)
    for x in real:
        if all(implies(0 < e, eventually(lambda n: abs(sum(s & nat_interval(0, n), f) - x) < e, sequentially)) for e in real):
            hx: real_sums(f, x, s) = by(L.real_sums_eventually)
            assert x == l, by(L.real_series_unique, hx, h)
    hu: all(implies(all(implies(0 < e, eventually(lambda n: abs(sum(s & nat_interval(0, n), f) - x) < e, sequentially)) for e in real), x == l) for x in real) = by(auto)
    assert infsum(s, f) == l, by(L.infsum_def, L.the_equality, hl, hu)




@theorem(theory="transcendentals")
def cos_asn(x: real):
    given(h1=-1 <= x, h2=x <= 1)
    show(cos(asn(x)) == sqrt(1 - power(x, 2)))
    assert -(pi / 2) <= asn(x) and asn(x) <= pi / 2, by(L.asn_bounds, h1, h2)
    assert -(pi / 2) <= asn(x), by(auto, name="lo")
    assert asn(x) <= pi / 2, by(auto, name="hi")
    assert 0 <= cos(asn(x)), by(L.cos_pos_pi_le, lo, hi)
    assert sin(asn(x)) == x, by(L.sin_asn, h1, h2)
    assert power(cos(asn(x)), 2) == 1 - power(sin(asn(x)), 2), by(L.sin_circle3)
    assert power(sin(asn(x)), 2) == power(x, 2), by(auto, name="hsq")
    assert power(cos(asn(x)), 2) == 1 - power(x, 2), by(auto)
    assert sqrt(1 - power(x, 2)) == cos(asn(x)), by(L.sqrt_unique)


@theorem(theory="transcendentals")
def cos_acs(y: real):
    given(h1=-1 <= y, h2=y <= 1)
    show(cos(acs(y)) == y)
    assert -(pi / 2) <= asn(y) and asn(y) <= pi / 2, by(L.asn_bounds, h1, h2)
    assert -(pi / 2) <= asn(y), by(auto, name="lo")
    assert asn(y) <= pi / 2, by(auto, name="hi")
    assert sin(asn(y)) == y, by(L.sin_asn, h1, h2)
    assert cos(pi / 2 - asn(y)) == sin(asn(y)), by(L.sin_cos)
    assert cos(pi / 2 - asn(y)) == y, by(auto)
    assert 0 <= pi / 2 - asn(y), by(auto, name="w0")
    assert pi / 2 - asn(y) <= pi, by(auto, name="w1")
    for x in real:
        if 0 <= x and x <= pi and cos(x) == y:
            assert 0 <= x, by(auto)
            assert x <= pi, by(auto)
            assert cos(x) == cos(pi / 2 - asn(y)), by(auto)
            assert x == pi / 2 - asn(y), by(L.cos_inj_pi, w0, w1)
    assert acs(y) == pi / 2 - asn(y), by(L.acs_def, L.the_equality)
    assert cos(acs(y)) == y, by(auto)


@theorem(theory="transcendentals")
def acs_bounds(y: real):
    given(h1=-1 <= y, h2=y <= 1)
    show(0 <= acs(y) and acs(y) <= pi)
    assert -(pi / 2) <= asn(y) and asn(y) <= pi / 2, by(L.asn_bounds, h1, h2)
    assert -(pi / 2) <= asn(y), by(auto, name="lo")
    assert asn(y) <= pi / 2, by(auto, name="hi")
    assert sin(asn(y)) == y, by(L.sin_asn, h1, h2)
    assert cos(pi / 2 - asn(y)) == sin(asn(y)), by(L.sin_cos)
    assert cos(pi / 2 - asn(y)) == y, by(auto)
    assert 0 <= pi / 2 - asn(y), by(auto, name="w0")
    assert pi / 2 - asn(y) <= pi, by(auto, name="w1")
    for x in real:
        if 0 <= x and x <= pi and cos(x) == y:
            assert 0 <= x, by(auto)
            assert x <= pi, by(auto)
            assert cos(x) == cos(pi / 2 - asn(y)), by(auto)
            assert x == pi / 2 - asn(y), by(L.cos_inj_pi, w0, w1)
    assert acs(y) == pi / 2 - asn(y), by(L.acs_def, L.the_equality)
    assert 0 <= acs(y) and acs(y) <= pi, by(auto)




@theorem(theory="transcendentals")
def acs_mono_lt_eq(x: real, y: real):
    given(hx1=abs(x) <= 1, hy1=abs(y) <= 1)
    show((acs(x) < acs(y)) == (y < x))
    assert -1 <= x, by(auto)
    assert x <= 1, by(auto)
    assert -1 <= y, by(auto)
    assert y <= 1, by(auto)
    assert 0 <= acs(x) and acs(x) <= pi, by(L.acs_bounds)
    assert 0 <= acs(x), by(auto)
    assert acs(x) <= pi, by(auto)
    assert 0 <= acs(y) and acs(y) <= pi, by(L.acs_bounds)
    assert 0 <= acs(y), by(auto)
    assert acs(y) <= pi, by(auto)
    assert cos(acs(x)) == x, by(L.cos_acs)
    assert cos(acs(y)) == y, by(L.cos_acs)
    assert (cos(acs(y)) < cos(acs(x))) == (acs(x) < acs(y)), by(L.cos_mono_lt_eq)
    assert (acs(x) < acs(y)) == (y < x), by(auto)


@theorem(theory="transcendentals")
def acs_mono_le_eq(x: real, y: real):
    given(hx1=abs(x) <= 1, hy1=abs(y) <= 1)
    show((acs(x) <= acs(y)) == (y <= x))
    assert -1 <= x, by(auto)
    assert x <= 1, by(auto)
    assert -1 <= y, by(auto)
    assert y <= 1, by(auto)
    assert 0 <= acs(x) and acs(x) <= pi, by(L.acs_bounds)
    assert 0 <= acs(x), by(auto)
    assert acs(x) <= pi, by(auto)
    assert 0 <= acs(y) and acs(y) <= pi, by(L.acs_bounds)
    assert 0 <= acs(y), by(auto)
    assert acs(y) <= pi, by(auto)
    assert cos(acs(x)) == x, by(L.cos_acs)
    assert cos(acs(y)) == y, by(L.cos_acs)
    assert (cos(acs(y)) <= cos(acs(x))) == (acs(x) <= acs(y)), by(L.cos_mono_le_eq)
    assert (acs(x) <= acs(y)) == (y <= x), by(auto)


@theorem(theory="transcendentals")
def sin_atn(x: real):
    show(sin(atn(x)) == x / sqrt(1 + power(x, 2)))
    assert abs(atn(x)) < pi / 2, by(L.atn_bound)
    assert sin(atn(x)) == tan(atn(x)) / sqrt(1 + power(tan(atn(x)), 2)), by(L.sin_tan, name="sin_tan_fact")
    assert tan(atn(x)) == x, by(L.atn_tan, name="tan_atn_eq")
    assert sin(atn(x)) == tan(atn(x)) / sqrt(1 + power(tan(atn(x)), 2)) == x / sqrt(1 + power(x, 2)), by(sin_tan_fact, tan_atn_eq)








@theorem(theory="transcendentals")
def has_real_derivative_tan(x: real):
    given(hc=~(cos(x) == 0))
    show(has_real_derivative(tan, power(sec(x), 2), atreal(x)))
    for x1 in real:
        assert sin(x1) / cos(x1) == tan(x1), by(L.tan_def)
    assert 0 < abs(x) + 1, by(auto)
    assert all(implies(abs(x1 - x) < abs(x) + 1, sin(x1) / cos(x1) == tan(x1)) for x1 in real), by(auto)
    assert has_real_derivative(sin, cos(x), atreal(x)), by(L.has_real_derivative_sin)
    assert has_real_derivative(cos, -(sin(x)), atreal(x)), by(L.has_real_derivative_cos)
    hD: has_real_derivative(lambda x2: sin(x2) / cos(x2), (cos(x) * cos(x) - sin(x) * -(sin(x))) / power(cos(x), 2), atreal(x)) = by(L.has_real_derivative_div_atreal, hc)
    assert power(sin(x), 2) + power(cos(x), 2) == 1, by(L.sin_circle)
    hnum: cos(x) * cos(x) - sin(x) * -(sin(x)) == 1 = by(auto)
    hD2: has_real_derivative(lambda x2: sin(x2) / cos(x2), 1 / power(cos(x), 2), atreal(x)) = by(hnum, hD)
    hs1: sec(x) * cos(x) == 1 / cos(x) * cos(x) = by(L.sec_def)
    hs2: 1 / cos(x) * cos(x) == 1 = by(L.real_div_rmul, hc)
    hsc: sec(x) * cos(x) == 1 / cos(x) * cos(x) == 1 = by(hs1, hs2)
    prod: power(sec(x), 2) * power(cos(x), 2) == 1 = by(auto, hsc)
    hpos: 0 < power(cos(x), 2) = by(auto, hc)
    hsq: power(sec(x), 2) == 1 / power(cos(x), 2) = by(L.real_eq_rdiv_eq, hpos, prod)
    hD3: has_real_derivative(lambda x2: sin(x2) / cos(x2), power(sec(x), 2), atreal(x)) = by(hsq, hD2)
    assert has_real_derivative(tan, power(sec(x), 2), atreal(x)), by(L.has_real_derivative_transform_atreal, hD3)
