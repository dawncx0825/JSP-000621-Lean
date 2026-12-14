#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
# Explicit case-sensitive module names. Default checks relative to imports.
if [[ "${1:-}" == --fresh ]]; then
  lake env leanchecker -v --fresh JSP621 2>&1 | tee verification/replay-fresh.log
else
  lake env leanchecker -v JSP621 OPL.Erdos757 2>&1 | tee verification/replay.log
fi
