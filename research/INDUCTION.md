# Induction and critical pieces

This checkpoint uses the notation of Peilin Liu, *Five ninths for Sidon subsets of (4,5)-sets*, version 1, 14 December 2026, pp. 3–6 and 13–14. The Lean files import Pan Arabica Systems' `Formal757` and/or its dependencies, including the earlier Ouahchi and Gilson development. The new statements below are in namespace `JSP621`. They do not establish Proposition 4.

## Critical subsystem reduction

`Critical.lean` represents a family by `Finset (Finset α)`. Each edge must have at least one vertex in the lemmas that assert existence of covers. No uniformity or sparsity restriction is needed in this module. Edge labels can be kept externally unchanged under restriction, as long as there is only one edge per vertex set. If a construction inserts a duplicate, one must account for the label and cost before using a set of edges.

* `reduce_critical` deletes redundant edges by well-founded induction on strict subfamilies. It preserves τ. Every component of the resulting family is critical by additivity on disjoint vertex supports (`Critical.component`).
* `Critical.available` extends a minimum after erasing an incident edge by the selected point. `Critical.capacity_one` converts this to actual link capacity one.
* `Critical.piece_count` applies `strict_matching` to all components of any proper critical subsystem K in a connected critical H. Every link of such a component belongs to H ∖ K, since an edge of K meeting it would lie in that component. Therefore |comps K| + |K| < |H|. The empty K case uses properness directly.
* `Critical.twice_tau` proves 2τ ≤ m + 1 for connected critical systems. Delete a point x on an edge, reduce to K, and sum the induction inequality on the components. We have 2τ(K) ≤ |K| + |comps K| ≤ m − 1 and τ(H) ≤ τ(K) + 1.
* `Critical.cutFree` proves that a connected critical family admits no edge partition sharing only one vertex x. Let A, B be the parts and A′, B′ the families after deleting x. Criticality gives τ(A′) + τ(B) < τ(H) and τ(A) + τ(B′) < τ(H). Adding the two contradicts the upper bounds τ(H) ≤ τ(A) + τ(B) and τ(H) ≤ 1 + τ(A′) + τ(B′). This bypasses the availability case split in §2.1.

## Scored blocks

The finite table and its transfer to arbitrary labels are in `Blocks.lean` and `TwoBlocks.lean`. Occurrences are represented by a row index k in Fin 3 and a labeling g from ℕ, injective on 1,…,9. Outside incidences are distinct ordered pairs consisting of an edge and an interior point. In `Induction.lean`, `Block.exposed_of_scored` and `Block.cover_exposed` show that at most one incidence permits covering all removed edges by three interior points. The cover also works if several contacts all pass through a single point.

In `BlockDrop.lean`, `Block.drop` proves that deleting an intact or defective interior in a critical family lowers τ by exactly three. For the lower bound omit an end edge. A saving must still cover the exterior and the four internal edges. The latter require two points, because each interior point is avoided by one of the four. This proof also gives the lower bound for unscored copies. In `Block.saving` the omitted edge is the unique extra edge. Both ends are forced by `Block.two_forces_ends`, a direct application of the finite state cost table to the pullback of the chosen labels. Every saving uses exactly two interior points and an exterior minimum, and misses the omitted edge. Finally `Block.defective` rules out a universal contact by replacing the two interior points with a state-11 optimum through that contact. This would cover the entire system at the saving's cost.

## Reduction to unscored ordinary pieces

`Strong9 H` asserts 9τ + 2 ≤ 4|verts H| when H has at least one edge. The empty residual is treated separately. A nonempty ambient vertex set with no edges satisfies the estimate by τ = 0. Isolates only increase the right-hand side. In `FirstFailure`, minimality is among strict subfamilies, not among induced sets of reals. All ordinary hypotheses are hereditary in that setting.

`FirstFailure.residual` sums the strong inequality over all surviving components K, giving 9τ(K) + 2c(K) ≤ 4|verts K|. Thus a restoration using T vertices must satisfy

    4 |verts H ∖ verts K| + 2 c(K) < 9 |T| + 2.

For an exposed seven-point interior and |T| ≤ 3 this is impossible if K is nonempty. When K is empty the same contradiction follows from |verts H| ≥ 8. In the sparse ordinary class I11 even gives |verts H| ≥ 25 for failure of the strong estimate. This threshold concerns the stronger bound, whereas failure of the proportional bound requires at least 47 points.

`FirstFailure.no_scored`, `FirstFailure.critical` and `FirstFailure.cutFree` restrict an obstruction to a critical piece without a scored block. Sparsity forces P ≥ 3. `strong9_of_pieces` therefore requires just the upper bound P ≤ 2 on such pieces. This is an explicit unproved premise, used by `target_of_unscored` in `Reduction.lean`.

## Accounting and limits

`Packing.charges` constructs disjoint sets of actual restored incidences, one per lost unit for each block. `Packing.score_loss` bounds the total by the number of contacts on B. `Packing.contact_budget` gives at least 3r + 2s contacts to turn r intact and s defective blocks into blocks with ≥ 3 extra incidences each. All apply to an arbitrary specified packing with disjoint interiors. They do not require a maximizing family or prove one was selected.

`Potential.lean` verifies the numerical consequences of Lemma 5, equations (2.3), (2.4), (5.1), (6.1) and (6.2). Each result takes explicit local hypotheses. In particular, `Accounting.degree_cases` retains degree five at P = 2 and degree four at P ≥ 3, pending the separate saturation arguments in Lemma 7. Proving that the required simultaneous prescriptions and replacement data exist is still necessary. Induction on the number of edges alone only supports deletion. Replacements in Proposition 4 require a separate well-founded induction, e.g. on the sum of ambient vertices and edges, preserving the marks, pair costs, admissibility of the ordinary subfamily and loss of score under transfer.

## Checks

The pinned project built `JSP621.BlockDrop`, including `JSP621.Critical`, `JSP621.Induction` and `JSP621.Potential`, on Lean 4.37.0-rc2. Direct axiom checks on `Block.drop`, `Block.saving`, `Block.defective`, `Block.two_forces_ends`, `Critical.twice_tau`, `Critical.cutFree`, `strong9_of_pieces`, `FirstFailure.no_scored`, `Packing.charges`, `Packing.score_loss`, `Packing.contact_budget`, `Accounting.deletion`, `Accounting.replacement`, `Accounting.sharper`, `Accounting.cubic_deletion` and `Accounting.degree_cases` returned only propext, Classical.choice and Quot.sound. An explicit implication can have those standard axioms even when its premise remains open.

## Direct two-contact argument for the proportional bound

`TwoContacts.lean` uses minimality for 9τ ≤ 4n on strict edge subfamilies of H. In contrast, `FirstFailure` above uses 9τ + 2 ≤ 4n. Let I be the seven interior points of a block, R the residual after deleting I, and assume exactly two external incidences. This recovers the first part of Liu §5 in the ordinary proportional setting without an induction on marked systems.

* `Block.weak_drop_lower` gives τ(H) ≥ τ(R) + 4, because 9·3 < 4·7. For any external edge f touching I, `Block.three_after_erase` covers what was removed except f using three interior points. Paying one more gives equality in `Block.weak_two_drop`. Every point of f is unavailable in R (`Block.weak_two_unavailable`). At least one enabling end is also unavailable (`Block.weak_two_end`), by the two-point prescription table.
* `Block.weak_two_pair_drop` applies to every distinct pair x,y of exterior points, including possible isolates. Removing both from R must lower τ. Otherwise the original H could lose nine points at cost four, violating minimality since 9·4 = 4·9. In particular any equal-cost subfamily K of R omits at most one exterior point from its support (`Block.weak_two_support`).
* `Block.weak_two_pair` gives exact loss one if x is unavailable in R. Removing x alone preserves τ, so every other exterior y then becomes available (`Block.weak_two_available_after`).

These conclusions constrain the residual but do not exclude every two-contact placement. In particular, a triple on unavailable exterior vertices need not be legal to insert without checking linearity, sparsity, and F and Q exclusions.
