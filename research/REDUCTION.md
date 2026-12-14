# What is now sufficient for the exact answer

Update after the crossing argument. Merge.all_cross and Merge.no_cross give Merge.no_three. The only two remaining inputs to target_of_two_cases concern positive packings and the terminal leaf configuration at value two.

## Updated status

The conditional use of PriorPairs in the historical account below has been discharged by Step.raw_pairs. Retain the actual two contact triples after both bases are removed. The retained points are leaves in the residual system, so they cannot be interior points. The capacity argument uses the inability to meet both demands and accounts for every component. This proves FirstQ.three_contacts, including value two. The opposed fourteen-point placement cannot cause an incompatible two-contact obstruction in this setting. This does not forbid arbitrary copies of those edges. See [the dependency map](PROOF_DAG.md) for the newer cases.

This development follows Peilin Liu, version 1, especially §§2–6. The numerical reduction, the reserve for a low neighbor, and the rearranged final placement below are local variations. The AP reduction, sparsity and critical-system foundations reuse the libraries in [ATTRIBUTION](../ATTRIBUTION.md). All estimates use the actual support of the edge family.

## Two distinct minimality arguments

1. [WeakReduction](../JSP621/WeakReduction.lean) minimizes among subfamilies of the real AP input. Its theorem `target_of_numeric_step` only needs a numerical induction step on proper critical connected subfamilies D for which every edge subfamily already obeys 9τ ≤ 4n. This route preserves the real embedding.
2. [FirstQ](../JSP621/FirstQ.lean) additionally minimizes over all ordinary linear sparse F- and Q-free triple systems. It permits replacing a configuration by a smaller ordinary system. The resulting obstruction is allowed to lack a known embedding into the original real AP input. The size measure is the sum of support size and edge count.

Write P = 9τ − 2n − 2m for ordinary edges, L for the maximum packing score and e = 2P − L. A maximizer exists by enumerating subfamilies of pairs of base-edge sets and interiors. [Core](../JSP621/WeakScore.lean) requires e ≤ 2 or the exception P = 2, L = 0 with every pair compatible. It also requires only intact members in a maximizing packing when e = 2. It is a predicate and has yet to be proved in general.

## The reserve argument

The weak local estimate is 2P(C) + b ≤ L'(C) + c(C) + i(C), where L' is the score recomputed after restoring the parent, c counts simultaneous prescription slots, and i counts incidences. We can take b = 1 when a position is outside every selected interior. One slot always exists. Two suffice for the exceptional case and at excess two when at most one position is uncharged. The intact-pair assertion needed here follows by induction on strict subfamilies from Core alone, via [WeakIntact](../JSP621/WeakIntact.lean). Strict matching saves one global slot even without the stronger per-piece surplus of the paper.

For a critical reduction K after deletion in D, put X = V(D) ∖ V(K). [DegreeBudget](../JSP621/DegreeBudget.lean) proves

    e(D) + 4 |X| + ∑_{x∈X} deg_D(x) + ∑_C b(C) < 18 (τ(D) − τ(K)).

At a mixed edge, delete its high point. A low neighbor is isolated or cannot be in a block interior after losing this edge. Either outcome precludes equality at e = 10. [HighExcess](../JSP621/HighExcess.lean) proves e ≤ 9. At e ≥ 6 it also rules out leaves and proves pair compatibility, without assuming away two-contact blocks. When every block has at least three contacts, [SharpDelete](../JSP621/SharpDelete.lean) and [SharpDegree](../JSP621/SharpDegree.lean) give Liu’s nonleaf-pair conclusion for P ≥ 2, 6P + 5d ≤ 39 and P ≤ 3.

## The 14-point case

* A pair-compatible exceptional piece contributes two real slots and has at least three links in every critical connected parent. [Exception](../JSP621/Exception.lean) proves this for all labelings of opposed blocks. [ExampleResult](../JSP621/ExampleResult.lean) and its imports verify the concrete 143-cover example. An exceptional piece may still occur geometrically. It cannot supply a violation of the local estimate.
* For actual progression subfamilies the optional [NoSmall](../scripts/NoSmall.lean) rules out every unaffordable component of order at most 14. [SmallCore](../scripts/SmallCore.lean) proves the stronger numerical Core in this range, using the Pan Arabica Systems classifications. The order-17 tight case is covered in [NextCore](../scripts/NextCore.lean).
* For the ordinary class-Q induction, [Remaining](../JSP621/Remaining.lean) excludes two-contact blocks at P ≥ 3 for a first unscored failure. At P = 2, [NoDouble](../JSP621/NoDouble.lean) still assumes the earlier excess-one defective-pair assertion (`PriorPairs`). Under this assumption both arms are essential, the new leaf is retained, and [LeafCollapse](../JSP621/LeafCollapse.lean) eliminates all side components. The new system has a unique selected intact block. Its interior receives both old ends. Remove this interior and discard both arms at once. A decrease of three on the original exterior would allow the enabling end there, impossible. Thus the isolated new leaf edge together with the twice-deleted exterior preserves the cost. A critical reduction is connected by the two-block estimate and hence consists of the isolated triple alone. This gives τ = 6 in the original system. Two disjoint seven-point interiors and twelve base edges force equality of supports and edge sets. The opposed-block lemma now gives every prescribed pair.

## Open implications

The unconditional theorem `Score.obstruction` gives a necessary disjunction under failure of the exact supremum. The main branches are a maximizing family with two defective blocks at e = 2, a failure of defective-pair prescriptions at e = 1, an unscored incompatible P = 2 case, and an unscored P = 3 case with degrees 2 through 4. A proof of earlier defective pairs would remove the two-contact alternative at P = 2, leaving a leaf. The value-three split, treatment of a leaf and the later replacements still need structural proofs. None of the implication theorems proves the target on its own.
