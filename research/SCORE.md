# Scored blocks and simultaneous prescriptions

This is a partial formalization of Peilin Liu's *Five ninths for Sidon subsets of (4,5)-sets*, version 1, §§2.3–3.1 and 5.1. The entry point is `JSP621.ScoreTransfer`. All names below are relative to namespace `JSP621.Score`. These are inductive steps. They leave other assertions of Proposition 4 open.

## Interfaces

A system is the same finite set of finite sets as in Pan Arabica Systems' development. The ambient type need not be finite. `value w H` is 9τ minus twice the support size and minus the sum of the edge weights. For Liu's convention, assign weights 2, 3, 4 and 5 to ordinary triples, marked triples, pairs and singletons respectively. The deletion arguments below only need weights at least two and nonempty edges of cardinality at most three. The ordinary set O and weight function w stay fixed throughout restrictions. A caller handling insertions must establish the new labels, costs and the validity of the ordinary subfamily independently.

An occurrence stores its six edges and its interior. `Valid O H` requires a witness from one of the three rows of Table (2.1), injective on the nine labels, and inclusion of its edges in both O and H. `Family` requires pairwise disjoint interiors. `amount` sums the actual scores after counting extra incidences. `exists_maximizing` constructs a maximizing family by finite maximization over subfamilies of the product of two powersets. Zero-score occurrences may be dropped. `nonnegative_iff` equates nonnegative excess for a maximizing family with the bound on every packing used by the induction step.

## From the induction hypotheses to capacities

* `ScoreSlots.lean` defines `Slots H B c` by arbitrary sets of at most c incident positions. It permits several positions on one link. `Slots.capacity` chooses a contact on every assigned link and yields `JSP621.HasCapacity`. `Slots.strict` uses the strict matching theorem on the singleton collection of subpieces.
* `ScoreCapacity.lean` proves `lemma5`. It assumes the bound or pair-compatible exception in (2.2), pair prescriptions at nonnegative excess, triple prescriptions at excess at least one, and intactness of the selected scored blocks at excess two. It obtains c between one and three and proves the slot assertion together with 1 + e + L(B) ≤ c + i + L(H, retained family). The score difference is d in §2.4. The proofs `charge_pair` and `charge_triple` use individual charges, including the impossibility of three charges on a single block or two charges on a defective block. This argument needs no maximality beyond the stated hypotheses.
* `ScoreSharp.lean` proves `sharper` for pieces whose selected blocks have at least three extra incidences in the ambient system. Its prescription premises are limited to the exception and the excess-two intactness and pair assertions. It obtains one or two actual slots, 6P ≤ 2i + 3c, and the necessary numerical and intactness conditions at equality. When at most one incidence lies outside the protected interiors, each pair includes a protected point. `affordable_of_sharper` converts the estimate for ordinary systems to the independent local charge in `Local.lean`. The requirement of three extra incidences is stronger than the exclusion of scored blocks alone.

## Single intact block

`ScoreRestore.lean` sums component values and actual capacities. `piece_slots` applies Lemma 5 to a single maximizing family, and `aggregate` sums it over surviving components using strict matching, with disjointness preventing double counting of restored positions. `ScoreInterior.lean` checks the six-edge table and proves that the removed base edges contribute at most two links and two exterior positions.

`ScoreIntact.lean` and `ScoreTransfer.lean` establish the single-block case of §3.1 as follows. Let I be an intact interior of H. If an exterior vertex x is unavailable after deleting I, removing x as well costs no further cover point. Reduce to a critical subfamily K preserving the residual cost. It loses at least eight support points, and the exact drop in τ is three by `Block.drop`. Put m = |H ∖ K|. The potential gain obeys

    2P(K) − 2P(H) ≥ 4m − 22.

There are at most 4m − 20 surviving links plus positions. This uses four units per removed edge outside the block and at most four units in all from the block. Combining the component packings and the intact block itself yields a packing in H. Its recomputed score bounds the transferred score by 2P(H) − 2. Applying the summed slot inequality gives

    2P(K) + |comps K| ≤ 2P(H) + 4m − 22.

A nonempty K is impossible. For empty K, at least six edges have been removed and P(H) ≥ 1, contradicting the gain estimate. Thus every exterior point is available. The one- and two-point rows of Table (2.1) then give a minimum containing any prescribed interior point and any additional point.

The final theorem `intact_clause` assumes precisely the indicated clauses on maximizing packings of connected critical strict subfamilies. It proves the intact-pair conclusion in H. It does not assume slots, the score transfer inequality, the exterior availability statement or the pair conclusion in H.

## Verification and remaining dependencies

The pinned Lean 4.37.0-rc2 project built all seven modules via `lake build JSP621.ScoreTransfer`. Axiom checks on 18 declarations, including `lemma5`, `sharper`, `transfer`, `exists_maximizing` and `intact_clause`, returned only propext, Classical.choice and Quot.sound.

Remaining dependencies include prescriptions involving two defective blocks, higher simultaneous prescriptions, the excess-two equality analysis and the global potential bound or exception. The present steps use strict edge-subfamily induction. They do not establish the stronger induction for replacements needed later in the paper.

A separate relative kernel replay returned exit code 0 for all seven modules. The command below checks them against their imports and does not claim a fresh replay of all Mathlib dependencies.

```sh
LEAN_NUM_THREADS=2 lake env leanchecker -v JSP621.ScoreSlots JSP621.ScoreCapacity JSP621.ScoreSharp JSP621.ScoreRestore JSP621.ScoreInterior JSP621.ScoreIntact JSP621.ScoreTransfer
```
