"""Test setup shared by every test in the repository.

The theory in force (``theory.thy``) and the parsing context (``context.ctxt``) are global, and a
test that loads a theory or sets a context leaves it behind. Printing and parsing read both, so a
test module that set neither started from whatever ran before it, and passed or failed by the order
of the run. Each test module now starts as it does in a new process: no theory, an empty context.
"""

import pytest


@pytest.fixture(scope="module", autouse=True)
def _module_starts_without_theory_or_context():
    from holpy.kernel import theory
    from holpy.logic import context

    theory.thy = None
    context.ctxt = context.Context()
    yield
