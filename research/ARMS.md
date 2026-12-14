# Ordinary two-contact blocks

[Peilin Liu, *Five ninths for Sidon subsets of (4,5)-sets*, v1](https://github.com/peilinliu66-dev/number-theory-notes/blob/db012ce289bc6803402d1827601ba7cb976285fb/JSP-000621.pdf), §§2.2 and 5, gives the base table, the incompatible-contact argument and the marked-system reduction in Lemma 6. The modules here use the ordinary subfamily-minimal inequality to obtain the first part of that analysis and additional necessary conditions. They do not prove the full marked-system lemma.

## Hypotheses

Throughout `JSP621.Block`, H is an ordinary triple family satisfying `PA757.InA`, with 4n < 9τ and 9τ(K) ≤ 4n(K) for every proper edge subfamily K. Here n counts the support. These hypotheses are conditional within the minimal-counterexample argument, available from `least_weak`. For a block, g is the vertex labeling, I is its seven interior points, and G = H − I. Where the ends are used as distinct vertices, require injectivity on all nine labels. Arbitrary finite α with decidable equality is allowed. A contact is an edge / interior-point incidence, so two contacts could a priori be on one edge or at the same point.

## Single block

`JSP621/Arms.lean` imports `TwoContacts`. All lemmas below use exactly two contacts unless a different local input is stated.

* `weak_arms` obtains `TwoArms H k g f l i j` with two distinct nonbase edges touching I and distinct labels i,j for the two distinct points of contact. Each of f,l meets I in exactly that one point. A repeated edge or point would be exposed and removable at cost three, violating 9·3 < 4·7. If the two positions could both be prescribed at cost three without either end, the same contradiction would follow. `TwoArms.off_pair` gives each arm its exterior pair and support inclusion.
* `blocked_table` checks all 3 × 21 interior pairs via `decide +kernel`. `TwoArms.enabled` identifies the **unique** end that makes such a pair possible with three interiors. The contacts are together on an entirely internal base edge, both have base degree ≤3 and at least one has degree two. A nonuniversal contact has degree two and lies on the base edge through the *other* end. A universal contact lies only on internal base edges. `TwoArms.universal` proves at least one contact is universal, and that the pair cannot be prescribed at cost two in state 11.
* `TwoArms.enabling_unavailable` shows that any enabling end is unavailable in G provided the drop is at least four. `TwoArms.avoid_other_arm` shows that if i is universal, every cover of G containing both ends and of cost at most τ(G)+1 misses l entirely. Otherwise take two interior points including i in state 11, for total cost at most τ(G)+3.
* `weak_whole_drop` removes **all nine points**. Write H′ for the remainder. By `weak_two_pair` deleting the enabling end and the other end from G reduces τ by exactly one. Thus τ(H)=τ(H′)+5. `TwoArms.far` adds both ends to any minimum cover of H′ and applies the preceding avoidance lemma. Therefore l is disjoint from the ends and every point of l is unavailable in H′. `weak_oriented_arms` packages this with the two-arm decomposition, orienting the universal contact first.
* `JSP621/ArmsInsert.lean` uses the stronger hypothesis `JSP621.LeastQ`, minimal size n+m among violations in the full ordinary class Q. `LeastQ.no_whole_insertion` forbids inserting a Q-admissible triple on any unavailable exterior points in H′. An insertion would raise τ by at least one, losing at most four from H while deleting nine support points. The resulting smaller system would violate 9τ ≤ 4n. When both contacts are universal, `LeastQ.universal_pool` gives at least three such unavailable points in the union of the two off-pairs by linearity. Every triple from that pool must fail at least one condition of the class Q. This is a failure of the class condition, not necessarily creation of the eight-point pattern Q.

The finite table reads as follows. A two-digit word denotes the unordered pair of interior labels. The Lean block number is zero-based.

|Lean k|Enabled by end 1|Enabled by end 2|
|---|---|---|
|0|58, 59, 67|68, 79|
|1|56, 59, 78|46, 48, 79|
|2|46, 49, 57|35, 37, 69|

## Simultaneous restoration and fourteen points

`JSP621/ArmsPair.lean` gives the following necessary conditions.

* `cover_paired` and `weak_no_paired` exclude two disjoint interiors if for each block all its remaining external edges outside both bases can be met through one interior point. Restore each base with a prescribed point for cost three, hence cost six on fourteen points. This argument tolerates arbitrary exterior edges subject to that one-point condition. `weak_no_mutual` specializes to two contacts on each block if each has at least one arm in the other's base.
* For any nonempty finite collection P of pairwise disjoint interiors, if block a can be restored at cost c(a) including every external edge through it outside the selected bases, `weak_family_budget` proves 28·card(P) < 9·∑ c(a). Take the union of the local covers and a minimum cover after deleting the interiors, which removes at least 7·card(P) vertices. The minimality inequality on that residual gives the strict bound even when it is empty. `weak_no_exposed_family` excludes the case where all these costs are at most three.
* Suppose each block has exactly two contacts. Direct an edge from block b to a if a base edge of b is an external arm of a. In a subcollection let s count vertices with no incoming edge from that subcollection. These blocks can prescribe both contacts by adding the enabling end, at total cost four. The others only need one prescription, for cost three. Applying the budget gives 28·card(P) < 9·(3·card(P)+s), or **card(P) < 9s**. This is `weak_source_density`. In particular `weak_arms_source` gives a vertex with no incoming edge in every nonempty subcollection. A directed cycle would contradict that property.

The general simultaneous count does not depend on a classification of labeled fourteen-point configurations. Conversely, a standalone fourteen-point configuration obeying the weak inequality may occur as a subpiece with additional contacts in a larger host. None of the exclusion lemmas here assert that such a subpiece is impossible without the stated contact hypotheses. To close Lemma 6 one still needs to force the two-block configuration or derive a contradiction when the remaining arms are unsupported by other bases. The nine-point insertion test also leaves the case where every candidate insertion fails a class condition.

## Checks

`lake build JSP621.ArmsInsert` builds all three modules. Lean 4.37.0-rc2 reported only `propext`, `Classical.choice` and `Quot.sound` for the checked declarations `weak_arms`, `blocked_table`, `TwoArms.enabled`, `TwoArms.enabling_unavailable`, `TwoArms.far`, `weak_whole_drop`, `weak_oriented_arms`, `weak_no_mutual`, `weak_family_budget`, `weak_source_density`, `weak_arms_source`, and `JSP621.LeastQ.universal_pool`.

Local module replay with `lake env leanchecker -v JSP621.Arms JSP621.ArmsPair JSP621.ArmsInsert` listed all three modules and exited 0. This is replay relative to dependencies.
