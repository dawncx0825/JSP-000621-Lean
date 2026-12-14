# Verification passed · JSP-000621

**The Lean proof at 055473060a851ca4e2678ac83b52ac126492bbfb fully solves Erdős problem 757.** It proves the universal lower bound and the exact optimum, with no additional hypotheses. This report records the project's own checks using the [official guidance](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/skills/lean-verify/SKILL.md).

| Question | Judgment | Evidence |
| --- | --- | --- |
| Does the statement address the original problem? | Yes | Expanded definitions and independent statement comparison agree. |
| Did this commit pass verification? | Yes | Clean build, six individual target checks, relative kernel replays and two comparator kernels passed. |
| Is the original problem fully solved? | Yes | The positive constant 5/9 is attained on all inputs and no larger constant is admissible. |
| Are the Lean completeness requirements met? | Meets | The final theorem is unconditional and the only axioms are the three standard Lean axioms. |

## Source and statement

This is a pre-submission self-check for JSP-000621, [Erdős problem 757](https://www.erdosproblems.com/757). The source is [dawncx0825/JSP-000621-Lean](https://github.com/dawncx0825/JSP-000621-Lean/tree/055473060a851ca4e2678ac83b52ac126492bbfb), branch main, proof commit `055473060a851ca4e2678ac83b52ac126492bbfb`. The verification evidence and current documentation are recorded separately to avoid a circular reference to their own commit. The README in the proof snapshot predates the final documentation update.

The reference is [Formal Conjectures 757](https://github.com/google-deepmind/formal-conjectures/blob/6a74b2ec93ffb200a8b7d6182b88064d1170dcd3/FormalConjectures/ErdosProblems/757.lean). Its question asks for a value. We define the answer to be the real number 5/9 and prove the resulting statement. No open-question declaration is imported. The mathematical source is [Peilin Liu, version 1, Theorem 1, p. 1](https://github.com/peilinliu66-dev/number-theory-notes/blob/db012ce289bc6803402d1827601ba7cb976285fb/JSP-000621.pdf). The corresponding mathematical submission is [awards PR 5819](https://github.com/TheJustinSunPrize/awards/pull/5819). The verification concerns the Lean theorem. It does not decide the status of that submission.

| Requirement | Checked object | Correspondence |
| --- | --- | --- |
| Arbitrary finite set of reals | [IsAdmissible](../OPL/Erdos757/Statement.lean#L32-L33) | One real c precedes the universal quantifier over A. Finiteness is the only size condition. Empty inputs are allowed. |
| Four points and five distances | The quantified predicate on B in the same definition | Every subset B of cardinality four has at least eleven signed differences. These are zero and opposite pairs of positive distances. The premise is vacuous below four. |
| Sidon subset | [IsSidon](../OPL/Erdos757/Statement.lean#L22-L24) | The four summands range independently over S. Only the two permutations of a pair are allowed. Summands may agree. |
| Minimum size | [five_ninths_admissible](../JSP621/Solution.lean#L21-L22) | The subset is contained in A. Its natural cardinality is cast to the reals before comparison with the real product 5|A|/9. |
| Universal lower bound | [five_ninths_cover](../JSP621/Solution.lean#L13-L18) and [admissible_iff](../JSP621/Arithmetic.lean#L26) | The cover inequality is integral, with no rounding assumption. It is proved on all finite sets with the stated premise. |
| Optimality | [upper](../JSP621/UpperBound.lean#L9) | The existing upper construction of Gilson / Open Problems Lab bounds the same supremum. |
| Exact answer | [erdos_757 and solved](../JSP621/Solution.lean#L25-L30) | Both the explicit equality and the defined target are proved with no parameters or hypotheses. |

[Statement.lean](../scripts/Statement.lean) checks the expanded problem predicate by definitional equality. The separate audit also checked that 5/9 is a greatest element among positive admissible constants, and deduced the two weaker strict inequalities from the original question file. The [proof map](../research/PROOF_DAG.md) explains how the final two degree estimates follow from the same counterexample assumption.

## Environment and controls

The source was cloned back from GitHub. Its tree was compared to the release tree. A separate directory held the pinned upstream packages, a clean checkout of Pan Arabica and cached Mathlib and support packages. No prebuilt JSP621 or OPL object was installed in that checkout. The build used macOS arm64, Lean 4.37.0-rc2 at `97c12b4b3a30da846df0acb6ea9bedffa21428ea`, Lake 5.0.0-src+97c12b4 and the ten revisions in [lake-manifest.json](../lake-manifest.json). The Mathlib commit was `0c200c9b54fe785fbaeea52be8f47c60245788bc`. Git revisions were checked against the manifest.

During the build, the environment was cleared, a separate home and temporary directory were used and the native macOS sandbox denied network access, writes outside the audit area and reads of other home-directory data. The trusted toolchain was readable. These controls are process isolation on a shared host. They do not give virtual-machine separation. The build used five Lean threads and the relative replay used three.

## Mechanical checks

1. The unmodified [test script](../scripts/test.sh) ran the default build, [declaration checks](../scripts/Check.lean), import and pin audit, and statement comparison. The clean build completed all 19,624 Lake jobs. All 440 axiom queries passed the allowlist. Deprecation and linter warnings remain. None was treated as evidence of a successful proof step.
2. The project import scan reached 568 modules including 131 from the pinned Pan Arabica package. The loaded module inventory contained every one of these modules. The package's open Challenge file is excluded. The two OPL files are byte-identical to the pinned sources. [Attribution](../ATTRIBUTION.md) identifies the upstream formalizations.
3. A separate traversal from JSP621.erdos_757 followed constant types, proof terms, definitions, opaque values and inductive constructors in the kernel environment. It reached 26,465 declarations and only the three standard axioms. No unsafe or partial dependency was reachable. The automatic compiler companions named hz._unsafe_rec and S._unsafe_rec in the upper construction were checked individually and neither was reachable.
4. Finite classifications are proved in Lean, including finite quantification, cases, coverage and kernel reductions. The external manuscript verifier, Python searches and optional order extensions do not supply trusted facts. The solution does not depend on native decision axioms or unproved proof obligations.

The four final queries returned

```text
'JSP621.five_ninths_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP621.five_ninths_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP621.erdos_757' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP621.solved' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Replay and individual target checks

The official audit script at awards revision `f6ef7124a8569d2549c2614c6cf64e8da9b32d5e` ran preflight and then run on the isolated checkout. Its SHA-256 was `5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`. All twenty commands returned zero and the input checks were stable. The tool reports mechanical results only. The statement review above addresses semantic coverage separately.

| Declaration | Individual result |
| --- | --- |
| `JSP621.five_ninths_cover` | `standard_axioms_only` |
| `JSP621.five_ninths_admissible` | `standard_axioms_only` |
| `JSP621.erdos_757` | `standard_axioms_only` |
| `JSP621.solved` | `standard_axioms_only` |
| `JSP621.upper` | `standard_axioms_only` |
| `JSP621.target_iff` | `standard_axioms_only` |

The stock command `lake env leanchecker -v JSP621 OPL.Erdos757` returned zero and named all 437 expected modules exactly once. The relative replay checks declarations added by each module against its imports. A separate run of the same checker verified all 131 imported modules of Pan Arabica Systems. To avoid scanning the full search path once for each top-level name, that run used the original Formal757 name and an auxiliary discovery prefix for byte-identical copies of the other 130 modules. Canonical import paths were verified unchanged. The complete list, counts and hashes were checked afterwards.

An additional object comparison between the separate Pan Arabica verification and the clean build found 391 of 393 parts byte-identical. The path to Solution.lean was 48 bytes longer in the clean checkout. The server object contains this path, and the other differences in the server and private parts were 64-bit words increasing by 48. Source bytes and the main object matched. The clean checkout's own `lake env leanchecker -v Solution` also succeeded. No assertion of identical bytes for all object files is made.

The toolchain, Mathlib and support packages remain trusted for the ordinary build. There was no all-Mathlib fresh replay. The proof-specific export underwent separate checking with Nanoda. In the [raw comparator result](comparator.json), statement comparison, axiom checking and the two kernels all return success. The final judgment is accepted. The build and export fields show skipped because the exports were produced in the separate steps described below. This run was completed on 15 December 2026 Singapore time.

## Independent challenge

An audit module importing Mathlib alone supplied the fully expanded statement of solve757. A separate solution adapter imported JSP621.Solution and used JSP621.erdos_757 directly. The challenge contains the question placeholder required for this testing arrangement. It is outside the submitted project, absent from the solution imports and absent from the exported solution. The comparison used the toolchain's leanexport and Lake Comparator with Lean default and Nanoda. The adapter's exported proof term was checked to be the single constant JSP621.erdos_757. The exported solution lists exactly the three permitted axioms.

The challenge and solution exports were made in separate directories with restricted read paths. Lake Comparator consumed both NDJSON files. The native Lake sandbox requires Linux bubblewrap. Its report therefore records the internal sandbox as disabled. Separate macOS sandbox profiles were used instead. File read, file write and network denial controls were tested. The exports were produced locally from the indicated build. As with any comparison using supplied exports, the checker alone does not authenticate their origin.

| Artifact | SHA-256 |
| --- | --- |
| Challenge export | `07406244394a83795a7b7021b4e89beab9494bf67ae8a1e97c4d18a61826c6d8` |
| Solution export | `c614f3ee697e441bd4f3ea308bc1665c9e978f55dcf582742f55196a3c317fba` |

## Reproduce

Use elan, Git, Bash and Python 3.10 or later. The standard network-enabled setup below fetches pinned upstream packages and their Mathlib cache. The proof itself needs no connection.

```bash
git clone https://github.com/dawncx0825/JSP-000621-Lean.git
cd JSP-000621-Lean
git checkout --detach 055473060a851ca4e2678ac83b52ac126492bbfb
export LEAN_NUM_THREADS=3
lake exe cache get
bash scripts/test.sh
bash scripts/replay.sh
```

The two build checks can also be invoked with `lake env lean scripts/Check.lean` and `lake env lean scripts/Statement.lean` after `lake build`. For the independent comparison, use the [challenge instructions](COMPARISON.md). No award, identity, priority, or maintainer review decision follows from this self-check.
