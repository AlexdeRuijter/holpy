# Statements imported from Lean

Library statements that `holpy/library/meta/imports.json` records as imported from `mathlib`
(a theorem Mathlib has) or `lean` (a Lean proof of ours; the record names a Mathlib theorem that it mentions).
Using HolPy does not need Lean: an install compares hashes. To run the proofs again:

    cd certificates/lean && lake exe cache get && cd ../..    # Mathlib, 7.7 GB
    python -m holpy.certificates.lean_build                    # or `build`, then `audit` elsewhere

Compiling a Lean file can run any code in it. Read our Lean files before compiling them on the
machine that audits, or compile and audit on different machines, as the release does. The audit
uses only `.lake/build/lib/lean/HolPy/*.olean` from the compiling machine, so copy nothing else.

- `holpy/library/meta/lean_constants.json` (in the package): the only constants and types that are
  accepted, each constant with its exact Lean definition, and each with its obligations. Read every change to it.
- `Audit.lean`: re-checks the compiled proofs and prints the statements in HolPy's text.
- `HolPy/Vocabulary.lean`: one Lean definition per HolPy constant.
- `HolPy/{Bridge,Expectation,Process,Probability}.lean`: our own Lean proofs, where Mathlib has no
  word-for-word theorem. `Expectation` and `Process` prove that HolPy's definitions are Mathlib's
  notions; `Probability` proves the imported results.
- `HolPy/Attack*.lean`: false certificates the audit must refuse (tests, `HOLPY_LEAN=1`).
- `proofs.json`: for each statement and obligation, the Lean theorem that is its proof.
- `HolPy/Statements.lean`: generated.

To add an import: put the statement in the library without a proof, add its line to
`imports.json` and its proof to `proofs.json`, and run `build`, then `audit`. If it uses a new
constant, extend `Vocabulary.lean` and run `propose` instead of `build`. That drafts the constant's
entry in `lean_constants.json`, to be read before `audit` writes the certificates.
