#!/usr/bin/env bash
# Re-run the HOL Light import certificates and fail unless every certified statement
# reproduces and the committed certificate files are exactly what the run produces.
# Usage: scripts/external_checkers/hol_light.sh [HOLLIGHT_DIR]   (default: $RUNNER_TEMP/hol-light or ./.hol-light)
set -euo pipefail
repo="$(cd "$(dirname "$0")/../.." && pwd)"
hol_dir="${1:-${HOLLIGHT_DIR:-${RUNNER_TEMP:-$repo}/hol-light}}"
# Must equal PINNED_COMMIT in holpy/certificates/runner.py (the runner refuses any other commit).
pin="$(python3 -c "import re,sys;print(re.search(r'PINNED_COMMIT = \"(\w+)\"',open('$repo/holpy/certificates/runner.py').read()).group(1))")"
if [ ! -d "$hol_dir/.git" ]; then
  git clone --quiet https://github.com/jrh13/hol-light "$hol_dir"
fi
git -C "$hol_dir" fetch --quiet origin "$pin" 2>/dev/null || true
git -C "$hol_dir" checkout --quiet "$pin"
[ -x "$hol_dir/ocaml-hol" ] || (cd "$hol_dir" && make)
cd "$repo"
export HOLLIGHT_DIR="$hol_dir"
python3 -m holpy.certificates.build          # non-zero if any statement is not proved or differs
# Compare with the committed files. Left out: run_output.txt (a log with timings), MANIFEST.json
# (hashes of the files compared here, so it would only repeat a difference in the OCaml version)
# and the OCaml version inside hol_light_certificates.json (the runner's OCaml may be newer
# than the one the certificates were made with; HOL Light and its axioms are pinned instead).
cert=holpy/library/meta/hol_light_certificates.json
python3 - "$cert" <<'PY'
import json, subprocess, sys
path = sys.argv[1]
old = json.loads(subprocess.check_output(["git", "show", f"HEAD:{path}"]))
new = json.load(open(path))
for d in (old, new):
    d["tool"].pop("ocaml", None)
if old != new:
    sys.exit("certified statements differ from a fresh run: commit the regenerated " + path)
PY
git checkout --quiet -- "$cert"
git diff --exit-code -- certificates holpy/library/meta ':!certificates/hol_light/run_output.txt' ':!certificates/hol_light/MANIFEST.json' \
  || { echo "certificate files differ from a fresh run: commit the regenerated files" >&2; exit 1; }
