#!/usr/bin/env bash
# Build a named snapshot with only the pinned Mathlib dependency cache shared.
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
rev=$(git rev-parse HEAD)
d="$root/dependencies/clean-$rev"
mkdir "$d"
git archive "$rev" | tar -x -C "$d"
cd "$d"
mkdir -p .lake/packages
git clone --no-hardlinks --local "$root/.lake/packages/pan_arabica_757" .lake/packages/pan_arabica_757
git -C .lake/packages/pan_arabica_757 checkout --detach 8f4f3ed635f7b1f996ab4d9cc7864fc12bce25f1
git -C .lake/packages/pan_arabica_757 remote set-url origin https://github.com/PanoramicaSystems/erdos757-six-elevenths
for pkg in "$root"/.lake/packages/*; do
  if [ "$(basename "$pkg")" != pan_arabica_757 ]; then
    ln -s "$pkg" ".lake/packages/$(basename "$pkg")"
  fi
done
echo "$rev" > "$root/verification/clean-final-commit"
export LEAN_NUM_THREADS=4
bash scripts/test.sh > "$root/verification/clean-final.log" 2>&1
