# Dependency map and exact open statements

P3Trace → P3Arm → P3Charge → P3Finish rules out a connected remainder. P3Private excludes one crossing. Duo through DuoFinish exclude a two-position side by the smaller-system induction, forcing three crossings. Merge.no_three now discharges the entire unscored value-three case. The remaining propositions in target_of_two_cases are explicit hypotheses.

## Current proof boundary

FirstQ reduces failure to a connected critical ordinary ClassQ system. RawPairs proves simultaneous prescriptions for two defective blocks. MixFinish excludes the mixed configuration. HardTriple extracts three charged blocks, at least two with hard prescriptions. TerminalFree excludes contacts of two terminals on one old edge. TerminalDrop and LocalRobust handle deletions meeting the inserted triple. ExpandFinish transfers minimality across an equal-size expansion for all other deletions. This proves Terminal.robust_triple even though the inserted system is inadmissible. EssentialClean bounds degrees at essential points. EssentialFour isolates a possible three-block boundary for noncritical deletion. LowCircuit and CircuitShape prove the local steps for the circuit-only case. JointCut uses the smaller-system Joint premise to obtain compatibility at every circuit deletion. CircuitLower bounds the exterior potential below by −7. PortSelection and PortBudget exclude two unavailable arms. For two available arms, PortPair forces potential at least one while PortReduction and PortOuter bound it above by zero. CircuitFinish concludes that a copy must occur. CopyOverlap treats the intersection cases on arbitrary labels. MarkPair → TripleClose → JointFinish closes the joint prescription, including a possible binary requirement. QSeparated → QUnfold → QEnd excludes Q by restoring both parity folds. FiveOnly reduces a failure to a five-edge copy on every terminal triple. The open exclusion in target_of_five covers both a fully essential F and a row shared with another F or a circuit.

The question is [Formal Conjectures 757](https://github.com/google-deepmind/formal-conjectures/blob/6a74b2ec93ffb200a8b7d6182b88064d1170dcd3/FormalConjectures/ErdosProblems/757.lean). In Lean, equality has the numerical answer on the left.

## Closed reductions

1. Statement → Definitions. For every finite real set, including the empty set, use the original difference-set predicate. The Sidon predicate quantifies over all four entries, allowing repetitions. The value is the real number 5/9.
2. Gilson’s FiveNinths → upper. In the family with 11+9k elements the bound 7+5k holds for all k. This direction needs no new mathematical lemma.
3. Formal757 → Arithmetic. For any eligible F, a largest Sidon set has cardinality |F|−τ. The exact integer formulation works for an empty set by the same complementary-cover argument. The maximum furnishes an upper bound on each admissible c when |F|>0. Taking the supremum preserves this upper bound, so the supremum is attained. This proves the equivalence in target_iff, including its converse.
4. From a failure one obtains a finite F, then a bad component C of its AP system. The AP system on V(C) may have more edges than C, so its τ can only be larger. A minimal F therefore equals V(C), and closedness gives C=apEdges F. From I11,
   
   11(9τ−4N) + 18(N−m) + 27(N−n) ≤ N
   
   for a violation, with N counting all points and n only incident ones. Since m+2≤n, this forces N≥47. Equality forces (τ,m,n)=(21,45,47) and saturates the midpoint bound. Bounds by order use integer arithmetic, never a claim that the numerical witnesses exist.
5. Real APs satisfy InA, Sparse and QFree. All three are hereditary. The first two come from Ouahchi via B. Forbidden gives the third. The class-Q reductions below are stronger than assuming only realizability.

## Route A, Liu

For nonempty support, Strong9 asks for 9τ+2≤4n. In a least failing subfamily all edges are essential and no split has fewer than two common vertices. Removing an exposed block loses seven vertices and restoring it costs at most three cover points. Since 28>27, there is no such block. In particular the maximum packing score is zero. Now P=9τ−2n−2m≥3.

**Open A.** Prove P≤2 in this setting. See the explicit premise of target_of_unscored. Proposition 4 implies it, since 2P−L≤2 or P=2. The local kernel checks in Critical, Matching, Induction, BlockDrop, CubicLinks, the rim family, Rank and Columns give ingredients but do not construct the induction through all replacements. The arithmetical statements in Potential require their stated position and capacity inequalities.

## Route B, weaker target

Minimize a failure of 9τ≤4n over edge subsets. It is critical and connected. Now P≥5. This is enough to relax the local estimate, with no pair or mark in the ambient system. For any point x of degree d≥3, delete x and reduce redundant edges to K, retaining cover number. Write E=|H∖K|≥d. For each component C of K let i(C) count occurrences of removed edges on its vertices. The sum of these counts is at most 3E−d. A capacity c(C) allows any c(C) incident links to be met simultaneously by one minimum of C. Strict matching gives ∑c≤E−1.

If each component satisfies 3P(C)≤i(C)+2c(C) for some capacity, summing gives

    27τ(H) + E + d ≤ 6n + 6m + 19.

This contradicts 9τ≥4n+1, m≤n−2 and E+d≥6. I11 ensures a degree ≥3. Thus local_obstruction produces an actual proper critical connected C with 9τ(C)≤4|V(C)| violating this local capacity estimate. Its ambient H is an AP subfamily and has no exposed block. The constant 2 on c is weaker than 3/2 in Liu (5.1), whose hypotheses also exclude two-contact blocks.

**Open B.** Rule out this local obstruction or show that some choice of x and K always works. A two-contact block can require four cover points, giving 36>28, so the one-contact argument fails. In a least failure over all Q systems, every insertion of a triple of unavailable exterior points after such a deletion violates ClassQ. Indeed it raises τ by at least one, uses no new vertices and loses seven. The potential counterexample would be smaller and the net drop in τ at most three. This is LeastQ.no_insertion. Existence of a legal insertion is unproved. In particular, all candidates could be contained in a tight subfamily, or two vertices could already lie in an edge. Minimality among actual real inputs alone does not justify the replacement.

## Updates on the obstruction

The seven-point example in [BARRIER.md](BARRIER.md) demonstrates why proving the existence of a sparse insertion does not finish Route B. Splice.lean proves the sparse-extension lemma for an arbitrary prescribed pair in a full-rank pool. It gives an actual disjunction of local obstructions in a least Q failure.

The optional classification in Order.lean rules out 47 and 58 using Pan Arabica's tight classification. Shape.lean uses their 67-point result in addition. For any bad input with N≤68 the only possible triples (N,m,τ) are (56,54,25) and (65,63,29), and every interior point is a unique midpoint. At 56 the slack is one. A subcubic example would have no leaves, by the low-order table. Counting incidences gives 3·56−3·54=6 vertices of degree two. A nonsubcubic example has a vertex of degree four. These are necessary conditions only.

## Unbounded additive improvement

[AllTight.lean](../scripts/AllTight.lean) is a separate extension. Define b=3n+2m−11τ on incident support. If b=0 in a connected subcubic system, the unrestricted Pan Arabica induction in the order-78 overlay gives z=18n+15m+10−73τ≥0. Since 11z=110+73b−2n−19(n−m) and n−m≥2, n≤36. This falls inside the old subcubic classification. Otherwise a degree-four deletion reduces to strictly smaller zero-slack components. Pan Arabica's tight_step has no order cap. Induction now yields the five tight rows for a connected system of **any** order, namely (3,1,1), (10,7,4), (14,12,6), (17,13,7), (25,23,11). Each satisfies 9τ≤4n. Every component has nonnegative slack, so a zero total forces all component slacks to vanish.

For an input of N≥26, if 11τ+5>5N then I11 and m+2c≤n force n=N, c=1, m=n−2 and b=0. This contradicts the last order in the list. Hence **11|S|≥6N+5** for some Sidon S, with no upper limit on N. Likewise a proportional violation has b≥1 and the obstruction inequality in step 4 gains an additional 9 on its left. This cannot close the gap in slope. At N=56, the permitted numbers (56,54,25) have b=1 and 11·31=6·56+5, whereas the target demands at least 32 points.

MarkExpand proves FirstQ.marked by reserved-pair expansion. QCharge uses it for the component containing the folded point. QFinish combines two separated parity classes assuming the required separation. FiveBudget supplies both replacement lower bounds. FivePairTouch localizes lost positions on a surviving intact block.

## Essential five-edge copy

FiveHost.separate reduces the essential case to six single arms. FiveFrame.failure lists the possible witnesses to failure of each identification. Realized.generate and contracted_witness_rank supply the rank consequences directly from finite submodularity. Six.clean_rotation needs a meeting at every adjacency. The missing link is the elimination of low ranks and simultaneous transversal partitions, followed by the clean-column contradiction and the case of intersecting obstructions.

## Two-column tests and degree five

RimLow and RimHigh use the four-arm lower bound and witness generation to force a second grid whenever a first grid exists. The two replacements in GridBuild use different binary constraints, each opposite a triple with a reserved pair. GridSeparate combines the forced component separations to contradict criticality. DegreeCut and DegreeChoice handle the five-link saturation at potential two. DegreeFour concludes FiveHost.has_column. The clean-column elimination and the shared-row case remain open.

## Eliminating the essential case

ColumnEdit compares three reductions with a single rim deletion. ColumnForm and ColumnSide separate components which meet the replacement from those which admit strict matching. ColumnSum keeps the integral saving for a shortened edge. ColumnFinish eliminates the clean column using the witness connections and the intact block obstruction. SharedOnly now forces a row shared with a second obstruction from any failure of the target. The degree analysis and opposition tests for this remaining row are separate obligations.
