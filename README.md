# Erdős 757 · JSP-000621

**Partial Lean 4 development. The equality is open in this project. No award or priority claim.**

For every finite set of real numbers in which every four distinct elements determine at least five positive distances, consider the largest Sidon subset. Equal summands are allowed. The goal is to prove that the supremum of the universally admissible proportions is exactly 5/9.

The target is defined in [Definitions](JSP621/Definitions.lean). The [statement audit](scripts/Statement.lean) expands the definitions independently. [Main](JSP621/Main.lean) proves that the supremum is attained and gives an equivalence with the missing all-order inequality on the minimum transversal number. There is no declaration proving the final answer.

## Results and limits

[ExpandFinish](JSP621/ExpandFinish.lean) proves that every block after terminal insertion has at least three exterior incidences. [LowCircuit](JSP621/LowCircuit.lean) and [CircuitShape](JSP621/CircuitShape.lean) treat degree propagation when only a circuit obstructs the insertion. [HardTriple](JSP621/HardTriple.lean) isolates a joint prescription problem on three charged blocks. [CircuitFinish](JSP621/CircuitFinish.lean) proves that the smaller-system prescription property [Joint](JSP621/Joint.lean) forces an F or Q copy after every terminal insertion. [CopyOverlap](JSP621/CopyOverlap.lean) proves that any two distinct copies are both F and meet exactly at the inserted triple. [JointFinish](JSP621/JointFinish.lean) proves Joint using three-block reduction and the binary mark bound, eliminating the positive case. [QEnd](JSP621/QEnd.lean) rules out Q. [FiveOnly](JSP621/FiveOnly.lean) proves that every failure forces an F on every terminal triple. The exclusion of these F configurations is open.

[RawPairs](JSP621/RawPairs.lean) discharges the two-defect prescription. [TerminalInsert](JSP621/TerminalInsert.lean) excludes admissible terminal triples. [MergeFinish](JSP621/MergeFinish.lean) proves a contradiction conditional on the full crossing law. [DuoFinish](JSP621/DuoFinish.lean) proves that law. This closes the value-three branch. [TwoCases](JSP621/TwoCases.lean) reduces the original problem to two explicit exclusions.

|Checked result|Location|
|---|---|
|Existing 6/11 lower and 5/9 upper bounds on identical definitions|JSP621.bounds|
|Empty and arbitrary inputs, complement equivalence, connected minimal failures, midpoint saturation|Arithmetic, Reduction, Midpoints|
|Forbidden configurations, strict matching, critical systems, block tables, finite link and overlap arguments, rank and column lemmas|[Inventory](research/LEMMA_INVENTORY.md) and [finite coverage](research/FINITE.md)|
|Necessary local obstruction and a sparse extension for each specified pair under explicit boundary hypotheses|Local, TwoContacts, Insertion, Splice|
|Numerical reduction, mixed-edge degree budget and the initial obstruction cases|[Reduction and open steps](research/REDUCTION.md)|
|14-point equality case, all 143 minimum covers, local exclusion and numerical core through order 18|ExampleResult, optional NoSmall, SmallCore and NextCore|
|Leaf substitution, saturation, simultaneous defective pairs and exclusion of two contacts in the first unscored failure|[RawPairs](JSP621/RawPairs.lean)|
|An actual counterexample to a tempting local insertion lemma|[Barrier](research/BARRIER.md)|
|All N≤68 except 56 and 65 satisfy the proportional bound. Necessary structure at the two remaining orders|Optional Order and Shape|
|For every N≥26 there is a Sidon subset with 11 times its size at least 6N+5. Zero I11 slack implies the 5/9 bound at every order|Optional AllTight|

The pre-existing bounds and the Pan Arabica classifications are attributed in [ATTRIBUTION.md](ATTRIBUTION.md). The additive improvement does not imply the requested proportion at all orders. The structural estimates required for Liu's simultaneous induction are missing. See the [audit](research/PAPER_AUDIT.md), [proof graph](research/PROOF_DAG.md), [risks](research/RISK_REGISTER.md) and [reductions](research/REDUCTION.md).

## Reproduction

Use Bash, Git, Python 3.10 or later, and elan with Lean 4.37.0-rc2. The manifest fixes Mathlib and all Lake dependencies. Network access to the pinned sources and toolchains, or equivalent local caches, is necessary. The source archive excludes external checkouts, toolchains, compiled files and the manuscript. From this directory on a clean machine run

```bash
export LEAN_NUM_THREADS=3
lake exe cache get
bash scripts/test.sh
bash scripts/replay.sh
bash scripts/barrier.sh
```

The default build uses B as a fixed git dependency plus two source files from A. The test script prints the definitions and axioms, checks source imports down to the library boundary, and verifies the separately expanded statement. The replay is relative to the imported environment. For a clean rerun in an existing Git checkout with populated packages, scripts/clean-local.sh creates a new directory keyed by HEAD and shares the cached library dependencies only. Use it once per revision.

The following optional checks download larger separate projects. Each external build must use its own environment because the two versions of the subcubic induction share module names. The scripts check the common source files and build their own copies of Final67. Output logs for each optional Lean file include its axiom queries and a relative replay.

```bash
bash scripts/order.sh
bash scripts/tight.sh
PYTHON=python3.12 bash scripts/paper.sh
python3 scripts/barrier14.py
```

Set PYTHON to another suitable interpreter if needed. The last two checks are independent exploratory runs. No Lean result trusts their output. The scripts write verification logs under verification/. This development is incomplete.

The default build also covers the reserved triple estimate, marked component bounds for rim folds, and both five-edge replacement costs. These are intermediate statements.

The essential five-edge case now has six single arms by [FiveSeparate](JSP621/FiveSeparate.lean). [RimClean](JSP621/RimClean.lean) supplies a conditional column selection lemma.

[DegreeFour](JSP621/DegreeFour.lean) now derives the clean-column conclusion for the fully essential case from the first failure data. The remaining global proof still needs elimination of this case and the overlapping obstructions.

The default development excludes the fully essential five-edge case. [SharedOnly](JSP621/SharedOnly.lean) proves the remaining common-row obstruction is necessary for any counterexample.
