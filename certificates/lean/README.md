# Lean route (prototype)

Tries out statements proved by Lean/Mathlib as certified imports. Not connected to the
library, to the trust report or to CI.

    cd certificates/lean && lake exe cache get && cd ../..
    python -m holpy.certificates.lean

- `HolPy/Vocabulary.lean`: one Lean definition per HolPy constant.
- `Audit.lean`: re-checks the compiled proofs and prints the statements in HolPy's text.
- `HolPy/Attack*.lean`: false certificates the audit must refuse (tests, `HOLPY_LEAN=1`).
- `HolPy/Bridge.lean`: our own Lean proofs, where Mathlib has no word-for-word theorem.
- `prototype.json`: HolPy definitions and four unproved statements, outside the library.
- `proofs.json`: for each statement and obligation, the Lean theorem that is its proof.
- `HolPy/Statements.lean`: generated.
