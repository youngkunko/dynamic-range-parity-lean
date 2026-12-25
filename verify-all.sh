#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/range-parity-lean"
lake env bash verify.sh
lake build
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
lake env lean -R .. -DwarningAsError=true -o "$work/StatementChecks.olean" ../StatementChecks.lean
lake env lean -DwarningAsError=true Correspondence.lean
lake env lean -R .. -DwarningAsError=true -o "$work/BoundedErrorChecks.olean" ../BoundedErrorChecks.lean
lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean -DwarningAsError=true ../RandomizedStatementChecks.lean' _ "$work"
lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean -R .. -DwarningAsError=true -o "$1/ProgramChecks.olean" ../ProgramChecks.lean' _ "$work"
lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean -DwarningAsError=true ../JointA2.lean' _ "$work"
echo 'All module and supplementary checks passed.'
