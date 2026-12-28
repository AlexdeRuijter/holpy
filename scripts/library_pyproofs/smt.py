# ruff: noqa: F821, F841
"""Proofs of ``smt`` theorems: the rules that proof replay matches by their form."""

from __future__ import annotations

from typing import TypeVar

from holpy.pyproof import auto, by, implies, show, theorem

a = TypeVar("a")

# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []


@theorem(theory="smt")
def r003(p: bool):
    show((p == True) == p)
    return auto


@theorem(theory="smt")
def r004(p: bool):
    show((True == p) == p)
    return auto


@theorem(theory="smt")
def r005(p: bool):
    show((p == False) == ~p)
    return auto


@theorem(theory="smt")
def r006(p: bool):
    show((False == p) == ~p)
    return auto


@theorem(theory="smt")
def r065(x: int, y: int):
    show((x == y) == ((x + (-1 * y)) == 0))
    return by(blast)


@theorem(theory="smt")
def r007(p: bool, q: bool):
    show((~p == ~q) == (p == q))
    return auto


@theorem(theory="smt")
def r008(p: bool, q: bool):
    show(~(p == ~q) == (p == q))
    return auto


@theorem(theory="smt")
def r009(p: bool, q: bool):
    show(~(~p == q) == (p == q))
    return auto


@theorem(theory="smt")
def r010(x: bool, y: bool):
    show((x if True else y) == x)
    return by(blast)


@theorem(theory="smt")
def r011(x: bool, y: bool):
    show((x if False else y) == y)
    return by(blast)


@theorem(theory="smt")
def r012(p: bool, q: bool):
    show((q if p else True) == (~p | q))
    return by(blast)


@theorem(theory="smt")
def r041(p: bool, q: bool):
    show((p | q) == (q | p))
    return auto


@theorem(theory="smt")
def r031(p: bool, q: bool):
    show(implies(p, q) == (~p | q))
    return auto


@theorem(theory="smt")
def d001(p: bool, q: bool):
    show(~(p == q) | (~p | q))
    return auto


@theorem(theory="smt")
def d002(p: bool, q: bool):
    show(~(p == q) | (p | ~q))
    return auto


@theorem(theory="smt")
def d003(p: bool, q: bool):
    show((p == ~q) | (~p | q))
    return auto


@theorem(theory="smt")
def d004(p: bool, q: bool):
    show((~p == q) | (p | ~q))
    return auto


@theorem(theory="smt")
def d005(p: bool, q: bool):
    show((p == q) | (~p | ~q))
    return auto


@theorem(theory="smt")
def d006(p: bool, q: bool):
    show((p == q) | (p | q))
    return auto


@theorem(theory="smt")
def d007(p: bool, q: bool):
    show(~(~p == q) | (p | q))
    return auto


@theorem(theory="smt")
def d008(p: bool, q: bool):
    show(~(p == ~q) | (p | q))
    return auto


@theorem(theory="smt")
def d009(p: bool, q: bool):
    show(~p | (q | ~(p == q)))
    return auto


@theorem(theory="smt")
def d010(p: bool, q: bool):
    show(p | (~q | ~(p == q)))
    return auto


@theorem(theory="smt")
def d011(p: bool, q: bool):
    show(p | (q | ~(~p == q)))
    return auto


@theorem(theory="smt")
def d012(p: bool, q: bool):
    show(p | (q | ~(p == ~q)))
    return auto


@theorem(theory="smt")
def d013(p: bool, q: bool):
    show((~p & ~q) | (p | q))
    return auto


@theorem(theory="smt")
def d014(p: bool, q: bool):
    show((~p & q) | (p | ~q))
    return auto


@theorem(theory="smt")
def d015(p: bool, q: bool):
    show((p & ~q) | (~p | q))
    return auto


@theorem(theory="smt")
def d016(p: bool, q: bool):
    show((p & q) | (~p | ~q))
    return auto


@theorem(theory="smt")
def r013(p: bool, q: bool):
    show((q if p else True) == (q | ~p))
    return by(blast)


@theorem(theory="smt")
def r014(p: bool, q: bool):
    show((q if p else ~q) == (p == q))
    return by(blast)


@theorem(theory="smt")
def r015(p: bool, q: bool):
    show((q if p else ~q) == (q == p))
    return by(blast)


@theorem(theory="smt")
def r016(p: bool, q: bool):
    show((~q if p else q) == (p == ~q))
    return by(blast)


@theorem(theory="smt")
def r017(p: bool, q: bool):
    show((~q if p else q) == (~q == p))
    return by(blast)


@theorem(theory="smt")
def r018(p: bool, x: a, y: a):
    show((x if ~p else y) == (y if p else x))
    return by(blast)


@theorem(theory="smt")
def r019(p: bool, q: bool, x: a, y: a):
    show(((x if q else y) if p else x) == (y if (p & ~q) else x))
    return by(blast)


@theorem(theory="smt")
def r020(p: bool, q: bool, x: a, y: a):
    show(((x if q else y) if p else x) == (y if (~q & p) else x))
    return by(blast)


@theorem(theory="smt")
def r021(p: bool, q: bool, x: a, y: a):
    show(((x if q else y) if p else y) == (x if (p & q) else y))
    return by(blast)


@theorem(theory="smt")
def r022(p: bool, q: bool, x: a, y: a):
    show(((x if q else y) if p else y) == (x if (q & p) else y))
    return by(blast)


@theorem(theory="smt")
def r023(p: bool, q: bool, x: a, y: a, z: a):
    show((x if p else (y if p else z)) == (x if p else z))
    return by(blast)


@theorem(theory="smt")
def r024(p: bool, q: bool, x: a, y: a):
    show((x if p else (x if q else y)) == (x if (p | q) else y))
    return by(blast)


@theorem(theory="smt")
def r025(p: bool, q: bool, x: a, y: a):
    show((x if p else (x if q else y)) == (x if (q | p) else y))
    return by(blast)


@theorem(theory="smt")
def r026(p: bool, x: a, y: a, z: a):
    show(((x == y) if p else (x == z)) == (x == (y if p else z)))
    return by(blast)


@theorem(theory="smt")
def r027(p: bool, x: a, y: a, z: a):
    show(((x == y) if p else (y == z)) == (y == (x if p else z)))
    return by(blast)


@theorem(theory="smt")
def r028(p: bool, x: a, y: a, z: a):
    show(((x == y) if p else (z == y)) == (y == (x if p else z)))
    return by(blast)


@theorem(theory="smt")
def r029(p: bool, q: bool):
    show(implies(~p, q) == (p | q))
    return auto


@theorem(theory="smt")
def r030(p: bool, q: bool):
    show(implies(~p, q) == (q | p))
    return auto


@theorem(theory="smt")
def r032(p: bool, q: bool):
    show(implies(p, q) == (q | ~p))
    return auto


@theorem(theory="smt")
def r033(p: bool):
    show(implies(True, p) == p)
    return auto


@theorem(theory="smt")
def r034(p: bool):
    show(implies(p, True) == True)
    return auto


@theorem(theory="smt")
def r035(p: bool):
    show(implies(False, p) == True)
    return auto


@theorem(theory="smt")
def r036(p: bool):
    show(implies(p, p) == True)
    return auto


@theorem(theory="smt")
def r037(p: bool, q: bool, r: bool):
    show(implies((p == q), r) == (r | (q == ~p)))
    return auto


@theorem(theory="smt")
def r039():
    show(~False == True)
    return auto


@theorem(theory="smt")
def r040(p: bool):
    show(~~p == p)
    return auto


@theorem(theory="smt")
def r042(p: bool):
    show((p | True) == True)
    return auto


@theorem(theory="smt")
def r043(p: bool):
    show((p | ~p) == True)
    return auto


@theorem(theory="smt")
def r044(p: bool):
    show((~p | p) == True)
    return auto


@theorem(theory="smt")
def r045(p: bool):
    show((True | p) == True)
    return auto


@theorem(theory="smt")
def r046(p: bool):
    show((p | False) == p)
    return auto


@theorem(theory="smt")
def r047(p: bool):
    show((False | p) == p)
    return auto


@theorem(theory="smt")
def r048(p: bool, q: bool):
    show((p & q) == (q & p))
    return auto


@theorem(theory="smt")
def r049(p: bool):
    show((p & True) == p)
    return auto


@theorem(theory="smt")
def r050(p: bool):
    show((True & p) == p)
    return auto


@theorem(theory="smt")
def r051(p: bool):
    show((p & False) == False)
    return auto


@theorem(theory="smt")
def r052(p: bool):
    show((False & p) == False)
    return auto


@theorem(theory="smt")
def r053(p: bool, q: bool):
    show((p & q) == ~(~p | ~q))
    return auto


@theorem(theory="smt")
def r054(p: bool, q: bool):
    show((~p & q) == ~(p | ~q))
    return auto


@theorem(theory="smt")
def r055(p: bool, q: bool):
    show((p & ~q) == ~(~p | q))
    return auto


@theorem(theory="smt")
def r056(p: bool, q: bool):
    show((~p & ~q) == ~(p | q))
    return auto


@theorem(theory="smt")
def r057(p: bool, q: bool):
    show((p & q) == ~(~q | ~p))
    return auto


@theorem(theory="smt")
def r058(p: bool, q: bool):
    show((~p & q) == ~(~q | p))
    return auto


@theorem(theory="smt")
def r059(p: bool, q: bool):
    show((p & ~q) == ~(q | ~p))
    return auto


@theorem(theory="smt")
def r060(p: bool, q: bool):
    show((~p & ~q) == ~(q | p))
    return auto


@theorem(theory="smt")
def r066(x: int, y: int, z: int):
    show((x == (y + z)) == ((x + (-1 * z)) == y))
    return by(blast)


@theorem(theory="smt")
def r067(x: int, y: int, z: int):
    show((x == (y + (-1 * z))) == ((x + ((-1 * y) + z)) == 0))
    return by(blast)


@theorem(theory="smt")
def r068(x: int, y: int, z: int):
    show((x == ((-1 * y) + z)) == ((y + ((-1 * z) + x)) == 0))
    return by(blast)


@theorem(theory="smt")
def r069(x: int, y: int, z: int):
    show((x == (y + z)) == ((x + ((-1 * y) + (-1 * z))) == 0))
    return by(blast)


@theorem(theory="smt")
def r070(x: int, y: int, z: int):
    show((x == (y + z)) == ((y + (z + (-1 * x))) == 0))
    return by(blast)


@theorem(theory="smt")
def r071(x: int, y: int, z: int):
    show((x == (y + z)) == ((y + ((-1 * x) + z)) == 0))
    return by(blast)


@theorem(theory="smt")
def r072(x: int, y: int, z: int):
    show((x == (y + z)) == ((z + (-1 * x)) == (-y)))
    return by(blast)


@theorem(theory="smt")
def r073(x: int, y: int, z: int):
    show((x == ((-y) + z)) == ((z + (-1 * x)) == y))
    return by(blast)


@theorem(theory="smt")
def r074(x: int, y: int, z: int):
    show(((-1 * x) == (-y)) == (x == y))
    return by(blast)


@theorem(theory="smt")
def r075(x: int, y: int, z: int):
    show((((-1 * x) + y) == z) == ((x + (-1 * y)) == (-z)))
    return by(blast)


@theorem(theory="smt")
def r076(x: int, y: int):
    show(((x + y) == 0) == (y == (-x)))
    return by(blast)


@theorem(theory="smt")
def r077(x: int, y: int, z: int):
    show(((x + y) == z) == ((y + (-1 * z)) == (-x)))
    return by(blast)


@theorem(theory="smt")
def r078(a: int, v: int, w: int, x: int, y: int, z: int):
    show(((a + ((-1 * x) + ((v * y) + (w * z)))) == 0) == ((x + (((-v) * y) + ((-w) * z))) == a))
    return by(blast)


@theorem(theory="smt")
def r079(x: int):
    show((0 + x) == x)
    return auto


@theorem(theory="smt")
def r080(x: int):
    show((x + 0) == x)
    return auto


@theorem(theory="smt")
def r081(x: int, y: int):
    show((x + y) == (y + x))
    return auto


@theorem(theory="smt")
def r082(x: int):
    show((x + x) == (2 * x))
    return auto


@theorem(theory="smt")
def r083(x: int, y: int, z: int):
    show(((x + y) + z) == (x + (y + z)))
    return auto


@theorem(theory="smt")
def r084(x: int, y: int, z: int):
    show(((x + y) + z) == (x + (z + y)))
    return auto


@theorem(theory="smt")
def r085(x: int, y: int, z: int):
    show((x + (y + z)) == (y + (z + x)))
    return auto


@theorem(theory="smt")
def r086(x: int, y: int, z: int):
    show((x + (y + z)) == (y + (x + z)))
    return auto


@theorem(theory="smt")
def r087(u: int, x: int, y: int, z: int):
    show((x + (y + (z + u))) == (y + (z + (u + x))))
    return auto


@theorem(theory="smt")
def r088(x: int):
    show((x >= x) == True)
    return by(blast)


@theorem(theory="smt")
def r089(x: int, y: int):
    show((x >= y) == ((x + (-1 * y)) >= 0))
    return by(blast)


@theorem(theory="smt")
def r090(x: int, y: int):
    show((x >= y) == ((y + (-1 * x)) <= 0))
    return by(blast)


@theorem(theory="smt")
def r091(x: int, y: int, z: int):
    show((x >= (y + z)) == ((y + (z + (-1 * x))) <= 0))
    return by(blast)


@theorem(theory="smt")
def r092(x: int):
    show(((-1 * x) >= 0) == (x <= 0))
    return by(blast)


@theorem(theory="smt")
def r093(x: int, y: int):
    show(((-1 * x) >= (-y)) == (x <= y))
    return by(blast)


@theorem(theory="smt")
def r094(x: int, y: int):
    show((((-1 * x) + y) >= 0) == ((x + (-1 * y)) <= 0))
    return by(blast)


@theorem(theory="smt")
def r095(x: int, y: int):
    show(((x + (-1 * y)) >= 0) == (y <= x))
    return by(blast)


@theorem(theory="smt")
def r096(x: int, y: int):
    show((x > y) == ~(y >= x))
    return by(blast)


@theorem(theory="smt")
def r097(x: int, y: int):
    show((x > y) == ~(x <= y))
    return by(blast)


@theorem(theory="smt")
def r098(x: int, y: int):
    show((x > y) == ~((x + (-1 * y)) <= 0))
    return by(blast)


@theorem(theory="smt")
def r099(x: int, y: int):
    show((x > y) == ~((y + (-1 * x)) >= 0))
    return by(blast)


@theorem(theory="smt")
def r100(x: int, y: int, z: int):
    show((x > (y + z)) == ~((z + (-1 * x)) >= (-y)))
    return by(blast)


@theorem(theory="smt")
def r101(x: int):
    show((x <= x) == True)
    return by(blast)


@theorem(theory="smt")
def r102():
    show((int(0) <= 1) == True)
    return by(blast)


@theorem(theory="smt")
def r103(x: int, y: int):
    show((x <= y) == (y >= x))
    return auto


@theorem(theory="smt")
def r104(x: int, y: int):
    show((0 <= ((-x) + y)) == (y >= x))
    return by(blast)


@theorem(theory="smt")
def r105(x: int):
    show(((-1 * x) <= 0) == (x >= 0))
    return by(blast)


@theorem(theory="smt")
def r106(x: int, y: int):
    show((x <= y) == ((x + (-1 * y)) <= 0))
    return by(blast)


@theorem(theory="smt")
def r107(x: int, y: int):
    show((x <= y) == ((y + (-1 * x)) >= 0))
    return by(blast)


@theorem(theory="smt")
def r108(x: int, y: int):
    show((((-1 * x) + y) <= 0) == ((x + (-1 * y)) >= 0))
    return by(blast)


@theorem(theory="smt")
def r109(x: int, y: int, z: int):
    show((((-1 * x) + y) <= (-z)) == ((x + (-1 * y)) >= z))
    return by(blast)


@theorem(theory="smt")
def r110(x: int, y: int, z: int):
    show((((-x) + y) <= z) == ((y + (-1 * z)) <= x))
    return by(blast)


@theorem(theory="smt")
def r111(x: int, y: int, z: int):
    show(((x + (-1 * y)) <= z) == ((x + ((-1 * y) + (-1 * z))) <= 0))
    return by(blast)


@theorem(theory="smt")
def r112(x: int, y: int, z: int):
    show((x <= (y + z)) == ((x + (-1 * z)) <= y))
    return by(blast)


@theorem(theory="smt")
def r113(x: int, y: int, z: int):
    show((x <= (y + z)) == ((z + (-1 * x)) >= (-y)))
    return by(blast)


@theorem(theory="smt")
def r114(x: int, y: int, z: int):
    show((x <= (y + z)) == ((x + ((-1 * y) + (-1 * z))) <= 0))
    return by(blast)


@theorem(theory="smt")
def r115(x: int, y: int):
    show((x < y) == ~(y <= x))
    return by(blast)


@theorem(theory="smt")
def r116(x: int, y: int):
    show((x < y) == ~(x >= y))
    return by(blast)


@theorem(theory="smt")
def r117(x: int, y: int):
    show((x < y) == ~((y + (-1 * x)) <= 0))
    return by(blast)


@theorem(theory="smt")
def r118(x: int, y: int, z: int):
    show((x < y) == ~((x + (-1 * y)) >= 0))
    return by(blast)


@theorem(theory="smt")
def r119(x: int, y: int, z: int):
    show((x < (y + (-1 * z))) == ~(((x + (-1 * y)) + z) >= 0))
    return by(blast)


@theorem(theory="smt")
def r120(x: int, y: int, z: int):
    show((x < (y + (-1 * z))) == ~((x + ((-1 * y) + z)) >= 0))
    return by(blast)


@theorem(theory="smt")
def r121(x: int, y: int, z: int):
    show((x < ((-y) + z)) == ~((z + (-1 * x)) <= y))
    return by(blast)


@theorem(theory="smt")
def r122(u: int, x: int, y: int, z: int):
    show((x < ((-y) + (z + u))) == ~((z + (u + (-1 * x))) <= y))
    return by(blast)


@theorem(theory="smt")
def r123(u: int, v: int, x: int, y: int, z: int):
    show((x < ((-y) + (z + (u + v)))) == ~((z + (u + (v + (-1 * x)))) <= y))
    return by(blast)


@theorem(theory="smt")
def r124(x: int, y: int, z: int):
    show((((-x) + y) < z) == ~((y + (-1 * z)) >= x))
    return by(blast)


@theorem(theory="smt")
def r125(x: int, y: int, z: int):
    show(((x + y) < z) == ~((z + (-1 * y)) <= x))
    return by(blast)


@theorem(theory="smt")
def r126(x: int, y: int):
    show((0 < ((-x) + y)) == ~(y <= x))
    return by(blast)


@theorem(theory="smt")
def r127(x: int):
    show((x - 0) == x)
    return auto


@theorem(theory="smt")
def r128(x: int):
    show((0 - x) == (-x))
    return auto


@theorem(theory="smt")
def r129(x: int):
    show((0 - x) == (-1 * x))
    return auto


@theorem(theory="smt")
def r130(x: int, y: int):
    show((x - y) == ((-y) + x))
    return auto


@theorem(theory="smt")
def r131(x: int, y: int):
    show((x - y) == (x + (-1 * y)))
    return auto


@theorem(theory="smt")
def r132(x: int, y: int):
    show((x - y) == ((-1 * y) + x))
    return auto


@theorem(theory="smt")
def r133(x: int):
    show((x - 1) == (-1 + x))
    return auto


@theorem(theory="smt")
def r134(x: int, y: int, z: int):
    show(((x + y) - z) == (x + (y + (-1 * z))))
    return auto


@theorem(theory="smt")
def r135(x: int, y: int, z: int):
    show(((x + y) - z) == (x + ((-1 * z) + y)))
    return auto


@theorem(theory="smt")
def t036(x: int, y: int):
    show((x == y) | (~(x <= y) | ~(x >= y)))
    return by(blast)


@theorem(theory="smt")
def t037(x: int, y: int):
    show((x == y) | (~(y <= x) | ~(y >= x)))
    return by(blast)


@theorem(theory="smt")
def t099(x: int, y: int):
    show(~(x == y) | (y <= x))
    return by(blast)


@theorem(theory="smt")
def t100(x: int, y: int):
    show(~(x == y) | (y >= x))
    return by(blast)
