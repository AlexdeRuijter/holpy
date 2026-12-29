"""Checking holpy's proofs without holpy.

:mod:`holpy.replay.export` writes stored proofs as primitive steps in a text file, and
:mod:`holpy.replay.checker`, one file that imports nothing of holpy, checks them in a process of
its own. So a theorem need not rest on the code that made its proof, nor on the kernel that ran in
the same process as that code::

    python -m holpy.replay export ergodic.birkhoff -o birkhoff      # a folder that stands alone
    cd birkhoff && python checker.py proof.txt

    python -m holpy.replay library                                  # check the whole library
    python -m holpy.replay library logic nat --keep proofs          # two theories; keep the files

The folder has the theorem, the proof of everything it rests on in the library, and the checker.
Nothing else of the library is in it. ``docs/replay.md`` says what an accepted file establishes.
"""
