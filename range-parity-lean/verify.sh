#!/usr/bin/env bash
# Run with: lake env bash verify.sh
set -euo pipefail
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
lean --version
lean -t0 -j4 -DwarningAsError=true -o "$work/RangeParityV6.olean" RangeParityV6.lean
lean -t0 -j4 -DwarningAsError=true CheckAll.lean
echo 'Stand-alone source and declaration audit passed.'
