# Finite arguments for the lower bound

The reference is [Liu v1](https://github.com/peilinliu66-dev/number-theory-notes/blob/db012ce289bc6803402d1827601ba7cb976285fb/JSP-000621.pdf) and [the author's finite checker](https://github.com/peilinliu66-dev/number-theory-notes/blob/db012ce289bc6803402d1827601ba7cb976285fb/verify_621.py). The results below built with Lean 4.37.0-rc2. Direct axiom queries on the listed main results returned only `propext`, `Classical.choice`, and `Quot.sound`. These are local theorems. Several applications still require the structural hypotheses of the induction.

## Scope by section

|Reference|Lean module and main result|Scope|
|---|---|---|
|§1, F|Upstream B, `Erdos757EightFifteenths.apEdges_F7Free`|Existing proof for real (4,5)-sets. Center label 0 corresponds to h, labels 1 through 6 to rim labels 0 through 5.|
|§1, Q|`Forbidden`, `JSP621.apEdges_QFree`|All injective realizations in an AP system are excluded. The two hubs are 6 and 7.|
|§2.2|`Blocks`, `Block.lower`, `attained`, `prescriptions`, `two_points`, `incompatible`, `incidence`, `gaps`|Three labeled bases on 1 through 9, all four end states, all interior subsets and pairs, and all subfamilies. Block types in Lean are indexed starting at zero.|
|§5, Lemma 6, final placements|`TwoBlocks`, `Block.two_block_cover`, `pair_compatible`|Any two block images with each pair of ends in the opposite interior. No census of layouts is required.|
|§6.1|`CubicLinks`, `Block.two_link_count`, `two_link_test`, `three_link_count`, `three_link_test`|140 two-link and 430 three-link layouts. Exact failure set (6.3).|
|§6.1|`CubicExceptions`, `Block.six_circuit`, `six_copies`, `three_contacts`|The six six-hit and two three-hit exceptions on their labels, including the degree witnesses and explicit F embeddings for the six-hit cases.|
|§10.1|`FiniteObstructions`, `Obstruction.gaps`, `K_upper`, `K_lower`, `K_redundant`|F and Q have gap two and every proper subfamily with at least two edges has gap at least three. In the displayed union K, deleting 038 cannot lower the cost even with specified contacts in 258. |
|§10.1|`Overlap`, `OverlapCoverage`, `OverlapReduction`, `Obstruction.Overlap.normalized` and `K_common`|In normalized coordinates a gap-one union of two copies contains an explicit F or Q avoiding T, or equals K. Structural hypotheses and relabeling boundary below.|
|§10.2|`BlockLifts`, `Block.five_omission`, `lift_correct` and `FiniteObstructions`, `Obstruction.six_noncritical`|Every F omission, all 30 orderings of the two new arms, explicit relabelings as blocks. Q has a two-point cover, and omitting one edge still requires two points.|
|§10.3|`Rim`, `Obstruction.RimPartition.dichotomy` and `RimSavings`, `Obstruction.single_arms`|A local repair lemma replaces the rim partition census. The global version assumes prescribed savings and the incidence and gap hypotheses detailed below.|
|§11.1|`FiniteObstructions`, `Obstruction.merge_comparison`|All 64 sets of missed arms for the 03 merge. The local cover may cost at most one more than the cost in the replacement.|

All names in the table are under `JSP621` unless marked upstream.

## Q exclusion

The generator `certificates/Q_generate.py` performs rational elimination with row coefficients, following the linear-certificate method used for F in upstream B and the forbidden-relation argument of §1. It can be rerun with Python 3.12. The emitted file uses the actual AP disjunction from `ap3`. Each leaf gives an equality contradicting injectivity or weak Sidon. Lean checks the equality with `linear_combination` and the entire case split with disjunction elimination. Rotation of the six rim labels while swapping hubs moves any hub-middle case to the first edge. The resulting trees have 67 leaves for the representative hub-middle case and 22 leaves for rim middles. These are proof-tree sizes, not the count of distinct-middle assignments in the paper. The proof also handles repeated middles. Pan Arabica Systems' separate Order 67 review has a prior Q exclusion in `lean/Q8.lean` using different labels. No priority is claimed for this exclusion.

## Two-block simplification

A pair split between interiors can be prescribed using a three-point state-00 cover of each block. If both points lie in the first interior, prescribe them in state 10 or 01. The required end lies in the other interior, where a three-point state-00 cover can prescribe that end. The union costs at most six and covers both blocks. When the cover number is at least six this is a minimum. The proof allows arbitrary relabelings, even identifications. It covers the application to all 100 exceptional placements without establishing the descriptive counts 3,564 and 100.

## Cubic traces

The powerset of admissible singleton and pair traces supplies all unordered placements of two or three disjoint links with at least three hits in the interior. A pair contained in a base edge is excluded by linearity. For two links each individual end state can cover both. For three links the tested choices are one end with three interior points, both ends with two interior points, or the exterior point of a singleton with three interior points. These choices exhaust the successful budgets with fresh exterior symbols. A two-interior-point cover must take both ends by the block table. The third choice permits skipping a hit on its own singleton. Identifying exterior symbols with actual ends can only help when lifting a successful choice. Establishing that the traces arise as stipulated from a cubic deletion remains a separate step.

## Overlapping copies

Write A and B for the two copies with A at least as large, U for their union and J for their intersection. Assume T is a shared edge, all three of its vertices have degree at most three in U, and U is linear with gap one. Let D(H) count incidences of edges in H with the three vertices of T. For each copy, D(H) ≥ |H| + 1 by the degree patterns of F and Q. Also D(U) ≤ 9, and D(J) ≤ |J| + 2 by linearity. The identity D(A) + D(B) = D(U) + D(J) therefore gives |U| ≤ 9. This is `size_bound`.

If v has degree at least four, assume there is an obstruction copy avoiding v inside U, as required in Liu's intersection check. Deleting v leaves at most five edges, so they must be exactly one F on seven points. Yet all other vertices survive, since the minimum degree is two and edges are linear. Having five edges left already requires nine original edges, so U had ten points and nine should survive. This contradiction gives `subcubic`. At a shared vertex the two copies each use at least two incidences. Thus some edge there is shared. The common vertex count is |J| + 3, so J cannot consist only of T. This proves `shared_edges`.

There are at most two points outside A. For A = Q this follows from the order bound ten. For A = F both copies have five edges and share at least two, so there are at most nine points. Normalize the larger copy to its displayed labels and choose labels 8 and 9 for new points in order. A permutation of the three columns of F and exchange of rows take any distinguished edge to a spoke 016 or row 024. Rotation of the rim of Q, exchanging hubs on odd rotations, takes any distinguished edge to 016.

The `compact` and `coverage` lemmas exhaust the possible new edges X = B ∖ A on these labels. They can only use rim points and the fresh labels, since the centers already have degree three. For y fresh labels, X has y + 1 edges. The kernel checks every such family of triples respecting linearity, at most one extra incidence on each rim point, and at least two incidences on each fresh point. This leaves a compact list of 45 extensions of F and 92 of Q before the second-copy test. The numbers count extensions in these coordinates and are unrelated to the duplicate counts of a permutation search.

For each extension, the second copy can use X and any subset of A containing T. The necessary tests are its size between five and |A|, gap two, minimum degree two, and a degree-three vertex on every edge when the size is six. The conclusion uses explicit injective maps for avoiding copies. Thus sufficiency of these necessary shape tests is never assumed. In K any subfamily passing the same shape tests includes every vertex outside 258, and their internal degrees are three. This is `K_common`.

The Lean theorem `normalized` takes the first copy and fresh labels in the stated coordinates and permits any ordering of the second copy. It explicitly assumes the T-incidence lower bound on B, the avoiding-copy implication for quartic points, and the stated degree and gap conditions. Transport from an arbitrary abstract system to those labels, and the derivation of the hypotheses from the preceding circuit arguments, remain separate. In particular the table does not by itself exclude the displayed union in every ambient system.

## Rim repair

Suppose the extra edges induce a partition of the six rim labels into traces with no consecutive points. For each omitted edge and each rim point outside that edge, require a smaller cover after omission containing that point. A replacement of its selected Q labels by no more labels that covers Q, keeps each previously hit trace hit, and repairs any omitted trace would contradict minimality of the old transversal number. `local_of_prescribed` proves this by keeping all selected vertices outside Q.

For two points D on the same arm, a move keeps every selected rim label outside D and keeps at least one selected label in D if either had been selected. It therefore preserves all previously hit traces. The finite lemma `pair_cases` checks the following disjunction for every independent rim pair.

* A suitable Q-edge omission and a point of D outside it always admit a repair whenever that point is prescribed. This contradicts the saving requirement.
* The pair lies in one parity class. For a suitable label k of the other class Y, every Q cover missing k but containing a label in Y admits a move that includes k. If the arm at k missed any x in Y, a saving omitting that arm and prescribed through x would therefore be repairable. Thus this arm equals Y.

Applying the second conclusion twice forces both parity triples. In `single_arms` the Q-label map is injective on the eight labels, all Q edges occur, traces describe the exterior intersections, all edges have size at most three, and fewer than eight triples are internal. Both parity triples would give eight internal triples. Hence all six arms are separate. This argument uses no three-point prescriptions, exterior cost table, or symmetry enumeration. Deriving the hypotheses in Liu's system and ruling out six separate arms remain open here.

## Reproduction and remaining scope

From the project root run

```sh
LEAN_NUM_THREADS=2 lake build JSP621.Forbidden JSP621.TwoBlocks JSP621.CubicExceptions JSP621.RimSavings JSP621.OverlapReduction
```

The finite statements use `decide +kernel`, explicit equality certificates, and ordinary proofs. No Python output is treated as a theorem. The upper construction is handled separately by the upstream Lean upper bound. The 18-step tile enumeration in Liu's checker is not required for that dependency. In particular the checks recorded here do not imply the global lower bound, the normalization of arbitrary labeled copies, or the transfer of all local statements through the auxiliary systems.
