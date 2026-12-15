# Erdős 757 · JSP-000621

**The sharp proportion is 5/9.** The Lean 4 theorem [JSP621.erdos_757](JSP621/Solution.lean) proves the equality for the supremum. [JSP621.five_ninths_admissible](JSP621/Solution.lean) proves that the proportion is attained for every input.

Let A be a finite subset of the real line. Assume that each four-element subset B has at least eleven signed differences, counting zero. Then A contains a Sidon subset S of size at least 5|A|/9. Here equality of two sums of elements of S implies equality of the two unordered pairs, with repetitions allowed. No larger constant works for every A.

The [original question](https://www.erdosproblems.com/757) and the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/6a74b2ec93ffb200a8b7d6182b88064d1170dcd3/FormalConjectures/ErdosProblems/757.lean) use the same quantifiers. The statement audit expands both the input condition and the Sidon property in [scripts/Statement.lean](scripts/Statement.lean). It checks the universal lower bound and the exact equality directly against these expanded definitions.

[Read the companion paper](paper/Erdos-757.pdf) by Xiru An (15 December 2026). Sections 2–5 give the marked-edge counterexample, the terminal expansion, the four-vertex estimate and the proof of the sharp constant with the Lean certificate. The [reproduction notes](paper/README.md) include the proof dependencies and dated evidence.

## Main declarations

| Declaration | Meaning |
| --- | --- |
| [Erdos757.IsAdmissible](OPL/Erdos757/Statement.lean) | A real constant works for every finite input |
| [JSP621.five_ninths_cover](JSP621/Solution.lean) | The minimum number of points meeting all nontrivial three-term progressions is at most four ninths of the input size |
| [JSP621.five_ninths_admissible](JSP621/Solution.lean) | The uniform lower bound |
| [JSP621.upper](JSP621/UpperBound.lean) | The upper bound from the Gilson / Open Problems Lab formalization |
| [JSP621.erdos_757](JSP621/Solution.lean) | The exact supremum, with no parameters or hypotheses |
| [JSP621.solved](JSP621/Solution.lean) | The same result stated as [Erdos757.Target](JSP621/Definitions.lean) |

## Verification

The [verification report](verification/VERIFIED.md) covers the exact proof commit, all six target checks, the full project replay, and the [independent comparison](verification/COMPARISON.md) with Lean and Nanoda. The [raw result](verification/comparator.json) records the checker judgments.

## Proof outline

A non-Sidon set has a nontrivial equality of two sums. Four distinct entries would violate the difference condition, so the relevant obstruction is a three-term arithmetic progression. Removing a minimum transversal of the progression triples gives the required subset. The formalization follows Peilin Liu's induction on sparse linear triple systems, strengthening the bound to account for small blocks that can interact with several deleted edges. The proof tracks which points can be required in a minimum transversal.

A failure of the sharpened bound forces a critical system with a leaf. Replacing the leaf gadget by an edge on unavailable points produces a distinguished triple. The surviving obstructions must share this triple. At the centre of a five-edge copy the degree must then be both three and four. The contradiction proves the cover bound at every order. The existing upper construction gives the converse inequality. See the [proof map](research/PROOF_DAG.md) for the intermediate statements and the [verification notes](research/RISK_REGISTER.md) for trust boundaries.

## Reproduce the proof

Use Git, Bash, Python 3.10 or later and elan. The toolchain is Lean 4.37.0-rc2. [lake-manifest.json](lake-manifest.json) fixes Mathlib and the other packages. From a clean checkout with network access to the pinned dependencies and the Mathlib cache, run

```bash
export LEAN_NUM_THREADS=3
lake exe cache get
bash scripts/test.sh
bash scripts/replay.sh
```

The default Lake target imports the solution. The test script runs the full build, prints the target types and axiom dependencies, checks the import closure and matches the expanded problem statement. Logs go to the verification directory. The replay uses the toolchain's Lean kernel relative to imports for JSP621 and OPL.Erdos757. A direct target check is also available.

```bash
lake build JSP621.Solution
lake env lean scripts/Check.lean
lake env lean scripts/Statement.lean
```

The proof source first appeared in this repository at [055473060a851ca4e2678ac83b52ac126492bbfb](https://github.com/dawncx0825/JSP-000621-Lean/tree/055473060a851ca4e2678ac83b52ac126492bbfb). Earlier research notes and intermediate conditional reductions are retained for provenance. The optional order-67 and order-78 computations, manuscript checks and exploratory Python searches are outside the dependency chain of the final result.

## Sources and scope of the contribution

The mathematical starting point is [Peilin Liu, *Five ninths for Sidon subsets of (4,5)-sets*, version 1, Theorem 1](https://github.com/peilinliu66-dev/number-theory-notes/blob/db012ce289bc6803402d1827601ba7cb976285fb/JSP-000621.pdf). See [the mathematical submission](https://github.com/TheJustinSunPrize/awards/pull/5819). This repository contributes a Lean formalization of the sharp lower bound and the exact optimum. The work was directed by the repository owner and developed with extensive OpenAI Codex assistance, including proof search, code generation and testing. The upper bound reuses the Open Problems Lab proof. The development builds on Pan Arabica Systems, Ouahchi, Gilson and other prior work listed in [ATTRIBUTION.md](ATTRIBUTION.md). See [licensing and third-party notices](LICENSE.md). No priority, award or external review decision is asserted.
