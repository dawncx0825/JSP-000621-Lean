#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
d=dependencies/order67
if [ ! -d "$d/.git" ]; then
  git clone https://github.com/PanoramicaSystems/erdos757-order67 "$d"
  git -C "$d" checkout --detach 995eec8f8602ef45d5afb8752afb6fe64c6b2d77
fi
test "$(git -C "$d" rev-parse HEAD)" = 995eec8f8602ef45d5afb8752afb6fe64c6b2d77
git -C "$d" diff --exit-code HEAD -- lean order78
python3 scripts/prepare78.py
cmp lean-toolchain dependencies/order78/lean-toolchain
cmp .lake/packages/pan_arabica_757/lake-manifest.json dependencies/order78/lake-manifest.json
for f in .lake/packages/pan_arabica_757/*.lean; do
  [ "$(basename "$f")" = Challenge.lean ] || cmp "$f" "dependencies/order78/$(basename "$f")"
done
(cd dependencies/order78 && lake exe cache get && lake build Final67)
lake build JSP621.SmallCost JSP621.WeakNumerics
bash scripts/optional.sh AllTight
bash scripts/optional.sh NoSmall
bash scripts/optional.sh SmallCore
bash scripts/optional.sh NextCore
