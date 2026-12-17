"""pyproof sources of library proofs that ``scripts/prove_library_gaps.py`` stores.

One module per theory. A theorem named like a library theorem is a re-proof of it: pyproof
compiles it in place, in its theory file cut off just before the theorem, so neither the
proof nor ``by(linarith)`` / ``by(auto)`` can use a theorem stored at or after it. The
script then replays the compiled proof at that same place before storing it.
"""
