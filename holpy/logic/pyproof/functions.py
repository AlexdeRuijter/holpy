"""Functions as values.

``Fn[S, T]`` is the HOL function type, ``f(x)`` applies a function-valued variable,
``lambda y: body`` is an abstraction (its parameter types come from the neighbouring
function in a comparison, or from the arguments when it is applied at once), and
``(lambda y: f(g(y)))(x)`` is the beta redex that ``by(auto)`` normalises. Two functions
are equal when they agree at every point: a claim ``f == g`` is introduced from the fact
``∀x. f(x) == g(x)`` (what a ``for x in S:`` block whose last claim is ``f(x) == g(x)``
produces), through the registered introduction lemma ``extension``.
"""

from holpy.logic.pyproof.registries import register_intro

register_intro("extension")
