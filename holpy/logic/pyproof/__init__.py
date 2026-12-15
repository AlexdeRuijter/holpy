"""Moved: pyproof now lives in :mod:`holpy.pyproof` (a front end, not logic).

This package only forwards the old import paths, so ``import holpy.logic.pyproof`` and
``from holpy.logic.pyproof.check import main`` keep working. Every module of the new
package is registered under its old name too, so there is one copy of each (registries and
caches are shared), not two. It will be removed in a later release.
"""

import importlib
import pkgutil
import sys
import warnings

import holpy.pyproof as _new

warnings.warn("holpy.logic.pyproof has moved to holpy.pyproof; the old path will be removed "
              "in a later release", DeprecationWarning, stacklevel=2)

for _info in pkgutil.walk_packages(_new.__path__, _new.__name__ + "."):
    if ".tests" in _info.name or _info.name.endswith("__main__"):
        continue
    _mod = importlib.import_module(_info.name)
    sys.modules[_info.name.replace("holpy.pyproof", __name__, 1)] = _mod
sys.modules[__name__] = _new
