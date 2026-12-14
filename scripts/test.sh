#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
mkdir -p verification
lean --version | tee verification/version.log
lake build 2>&1 | tee verification/build.log
lake env lean scripts/Check.lean 2>&1 | tee verification/axioms.log
python3 scripts/closure.py | tee verification/closure.log
lake env lean scripts/Statement.lean 2>&1 | tee verification/statement.log
