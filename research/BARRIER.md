# What prevents a direct insertion argument

Suppose deleting seven interior points I from a minimal weak failure costs four units of cover number. Write R for the remaining system. An unavailable vertex belongs to no minimum cover of R. A new ordinary edge on three unavailable exterior points would force one extra cover point at zero new vertices. Passing to that smaller system would then save seven vertices for a net drop of at most three. The inequality 27 < 28 would contradict minimality over Q. This is the implication in Insertion.lean.

## Positive result

Suppose D is the family of lost edges and U includes all their exterior vertices. For any J contained in R, sparsity applied to D ∪ J gives

    |V(J) ∪ U| − |J| ≥ |D| + 2 − |I|.

If more edges than vertices disappeared, U has rank at least three. Any pair P has rank two. If every extension of P by a point of U still had rank two, submodularity would give rank two for all of U. Thus some extension raises rank to three, and insertion preserves sparsity. When all of U is unavailable, each such extension must either duplicate a pair in an existing edge or complete F or Q. These are the exact additional hypotheses of [LeastQ.blocked_extension](../JSP621/Splice.lean). In a two-contact situation one cannot automatically include both ends among the unavailable points.

## A counterexample to the purely local shortcut

Use labels 0 through 6 with 0 the hub. Write 012 for an unordered triple. Let

    R = {012,034,056,135},    U = {2,4,6}.

A minimum of R consists of 0 and one of 1,3,5. All three points in U are unavailable. After deleting any one of them every other point becomes available. Even so, the only triple on U completes F. The insertion is linear and sparse. [Barrier.lean](../scripts/Barrier.lean) proves these local assertions in Lean. This refutes any rule deriving a legal insertion just from these properties.

There is a concrete way for this residual to arise. Take the first block with ends 2,0 and interior labels 7 through 13 in order. Add the two edges {9,4,6} and {2,12,4}. The [exploratory enumeration](../scripts/barrier14.py) checks sparsity on every nonempty edge subfamily, linearity, absence of each forbidden degree sequence on five or six edges, criticality, pair compatibility and minimum sizes. The result has 14 vertices, 12 edges and τ=6. It has 143 minimum covers. Its residual has τ=2. This illustrates the exception in Liu's Lemma 6, with 54 = 56 − 2. **It satisfies the desired inequality.** The independent [Lean example](EXAMPLE.md) now checks the 14-vertex system and the count of 143. [The numerical reduction](REDUCTION.md) explains the scope of the exclusion.

A successful proof along this route has to exploit more of minimality or the score of the ambient system. The next precise question is whether a failed insertion completing F can always be reduced to that equality case or charged to an exterior contact. Replacing the failed triple by a mark only helps after proving the marked-system induction.
