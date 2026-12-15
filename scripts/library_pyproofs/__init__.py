"""pyproof sources of library proofs that ``scripts/prove_library_gaps.py`` stores.

One module per theory. A theorem ``name_pp`` is the proof of the library theorem ``name``
(pyproof refuses to compile a proof under the name of a theorem the theory already has).
The script compiles each module, then replays the compiled proof at the theorem's own place
in its theory file, so a proof that cites a later theorem (also through ``by(linarith)`` or
``by(auto)``) is refused there.
"""
