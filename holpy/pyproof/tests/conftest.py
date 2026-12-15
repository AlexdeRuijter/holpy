"""Shared pytest setup for the pyproof tests."""

from __future__ import annotations

from collections.abc import Iterator

import pytest

from holpy.syntax.settings import settings


@pytest.fixture(autouse=True)
def ascii_printing() -> Iterator[None]:
    """Print terms in ASCII, the form the expected strings in these tests use.

    ``settings.unicode`` is process-wide and some modules (``holpy.prover.proofrec``,
    ``holpy.integral.proof``) switch it on when imported, so without this the
    result of a test depends on which tests ran before it in the same process.
    """
    old = settings.unicode
    settings.unicode = False
    yield
    settings.unicode = old
