#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p dependencies
for x in JSP-000621.pdf verify_621.py; do
  if [ ! -f "dependencies/$x" ]; then
    curl -fLsS --retry 2 "https://raw.githubusercontent.com/peilinliu66-dev/number-theory-notes/db012ce289bc6803402d1827601ba7cb976285fb/$x" -o "dependencies/$x"
  fi
done
shasum -a 256 -c verification/sources.sha256
"${PYTHON:-python3}" dependencies/verify_621.py |tee verification/liu.log
