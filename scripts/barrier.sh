#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .lake/barrier
lake env bash -ec '
export LEAN_PATH="$PWD/.lake/barrier:$LEAN_PATH"
lean -R scripts -o .lake/barrier/Barrier.olean scripts/Barrier.lean
leanchecker -v Barrier' 2>&1 | tee verification/barrier.log
