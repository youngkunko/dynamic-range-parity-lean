#!/usr/bin/env bash
# From this directory, run lake env bash verify.sh
set -euo pipefail
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
lean --version
check() {
  echo "Checking $1"
  lean -t0 -j4 -DwarningAsError=true -o "$work/$1.olean" "$1.lean"
}
check RangeParityV6
check SignedBatch
check SignedCaps
check SignedGame
check SignedFinite
check SignedCompare
check SignedEnd
check SignedTail
check SignedButterfly
check SignedCorollaries
check Programs
check ProgramBounds
lean -t0 -j4 -DwarningAsError=true CheckAll.lean
echo 'All declarations and proof paths passed.'
