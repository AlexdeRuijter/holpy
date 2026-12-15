"""``python -m holpy.logic.pyproof`` forwards to ``python -m holpy.pyproof``."""

import sys

from holpy.pyproof.check import main

sys.exit(main())
