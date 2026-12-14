# Comparator reproduction

These are independent test inputs. Keep both adapters outside the proof repository. Use the proof commit 055473060a851ca4e2678ac83b52ac126492bbfb and its pinned Lean toolchain. Build the proof first. Choose a fresh scratch directory. The actual check used two separate read-restricted environments and pinned NDJSON exports.

## Challenge

In an isolated directory create Challenge.lean from the following statement. The final placeholder is confined to the challenge, as required when posing the standalone question. The challenge needs only Mathlib and its upstream dependencies. Exclude the Pan Arabica package and proof root from the challenge search path. Neither the challenge nor its compiled object should be visible to the solution.

```lean
import Mathlib

/- Independent statement for Lake Comparator ONLY. The hole is the challenge,
   not a proof. No solution module imports this file. -/
open scoped Pointwise

theorem solve757 : (5 / 9 : ℝ) = sSup {c : ℝ |
    ∀ {A : Set ℝ}, A.Finite → (∀ B ⊆ A, B.ncard = 4 → 11 ≤ (B - B).ncard) →
      ∃ S ⊆ A, (∀ a ∈ S, ∀ b ∈ S, ∀ u ∈ S, ∀ v ∈ S,
        a + u = b + v → (a = b ∧ u = v) ∨ (a = v ∧ u = b)) ∧
        c * A.ncard ≤ (S.ncard : ℝ)} := by
  sorry
```

## Solution adapter

In a second isolated directory create AuditSolution.lean. Its search path should contain the project's freshly built library and pinned dependencies. Do not import the challenge.

```lean
import JSP621.Solution

open scoped Pointwise

theorem solve757 : (5 / 9 : ℝ) = sSup {c : ℝ |
    ∀ {A : Set ℝ}, A.Finite → (∀ B ⊆ A, B.ncard = 4 → 11 ≤ (B - B).ncard) →
      ∃ S ⊆ A, (∀ a ∈ S, ∀ b ∈ S, ∀ u ∈ S, ∀ v ∈ S,
        a + u = b + v → (a = b ∧ u = v) ∨ (a = v ∧ u = b)) ∧
        c * A.ncard ≤ (S.ncard : ℝ)} := JSP621.erdos_757

#print axioms solve757
```

## Exports and comparison

With the pinned toolchain executables on PATH and the relevant LEAN_PATH set, run the following in each directory. Set module to Challenge or AuditSolution as appropriate.

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o "$module.olean" "$module.lean"
roots=(Quot Quot.mk Quot.lift Quot.ind solve757 propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land
  Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List
  eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
leanexport "$module" -- "${roots[@]}" > "$module.ndjson"
```

Use the following comparator.json. Resolve nanoda_bin from the same toolchain.

```json
{
  "challenge_module": "Challenge",
  "solution_module": "AuditSolution",
  "theorem_names": ["solve757"],
  "definition_names": [],
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
  "external_kernels": {"nanoda": ["nanoda_bin"]}
}
```

In a clean environment with bubblewrap on Linux, set CHALLENGE and SOLUTION to the absolute paths of the respective NDJSON files and run

```bash
lake comparator --config comparator.json --challenge-from-export "$CHALLENGE" \
  --solution-from-export "$SOLUTION" --json
```

This is the portable invocation for a supported sandbox. The recorded run on macOS used the external sandbox described in the report in place of the Linux sandbox. The [recorded result](comparator.json) comes from the two supplied exports, so dependency resolution, build and export steps are marked skipped in the comparator itself. Keep the challenge and solution source, export digests, checker versions, and output. Check the theorem name, permitted axioms, both kernel judgements, and the overall verdict. A comparison cannot by itself establish the provenance of an export or the correspondence of the question to the original mathematical problem.
