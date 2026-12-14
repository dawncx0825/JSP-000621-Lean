# Dependency map and exact open statements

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
