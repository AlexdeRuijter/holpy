# Lean route (prototype)

Tries out statements proved by Lean/Mathlib as certified imports. Not connected to the
library, to the trust report or to CI.

    cd certificates/lean && lake exe cache get && lake build && cd ../..
    python -m holpy.certificates.lean

- `HolPy/Vocabulary.lean`: one Lean definition per HolPy constant.
- `HolPy/Check.lean`: prints a proved statement back in HolPy's canonical text.
- `HolPy/Bridge.lean`: our own Lean proofs, where Mathlib has no word-for-word theorem.
- `prototype.json`: HolPy definitions and four unproved statements, outside the library.
- `proofs.json`: for each statement and obligation, the Lean theorem that is its proof.
- `Statements.lean`: generated.
