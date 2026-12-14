#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
case "$1" in
  Order) d=dependencies/order67/lean; log=extension ;;
  Shape) d=dependencies/order67/lean; log=shape ;;
  AllTight) d=dependencies/order78; log=tight ;;
  NoSmall) d=dependencies/order78; log=nosmall ;;
  SmallCore) d=dependencies/order78; log=smallcore ;;
  NextCore) d=dependencies/order78; log=nextcore ;;
  *) exit 2 ;;
esac
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
export R="$PWD" MOD="$1"
mkdir -p "$d/.lake/extra"
(cd "$d" && lake env bash -ec '
  export LEAN_PATH="$PWD/.lake/extra:$R/.lake/build/lib/lean:$LEAN_PATH"
  lean -R "$R/scripts" -o ".lake/extra/$MOD.olean" "$R/scripts/$MOD.lean"
  leanchecker -v "$MOD"
') 2>&1 | tee "verification/$log.log"
