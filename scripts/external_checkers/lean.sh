#!/usr/bin/env bash
# Prove the statements imported from Lean again, and fail unless every one passes and the
# committed certificates are exactly what the run produces.
# Usage: scripts/external_checkers/lean.sh build|audit
# Compiling a Lean file can run any code in it. So "build" and "audit" run on two machines, and
# only certificates/lean/.lake/build/lib/lean/HolPy/*.olean goes from the first to the second.
set -euo pipefail
cd "$(dirname "$0")/../.."
if ! command -v lake > /dev/null; then
  tmp="${RUNNER_TEMP:-/tmp}"
  curl -sSfL -o "$tmp/elan.tar.gz" \
    https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz
  echo "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  $tmp/elan.tar.gz" | sha256sum --check --quiet
  tar xzf "$tmp/elan.tar.gz" -C "$tmp"
  "$tmp/elan-init" -y --default-toolchain none
  export PATH="$HOME/.elan/bin:$PATH"
fi
# Mathlib, compiled, at the commit in lake-manifest.json; the same on both machines
(cd certificates/lean && lake exe cache get)
case "${1:?build or audit}" in
  build)
    python3 -m holpy.certificates.lean_build build
    git diff --exit-code -- certificates/lean \
      || { echo "Statements.lean differs from what HolPy writes: commit the new one" >&2; exit 1; } ;;
  audit)
    python3 -m holpy.certificates.lean_build audit
    git diff --exit-code -- holpy/library/meta \
      || { echo "lean_certificates.json differs from a fresh run: commit the new one" >&2; exit 1; } ;;
  *) echo "build or audit" >&2; exit 2 ;;
esac
