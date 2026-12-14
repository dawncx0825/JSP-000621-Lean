# Proof of the sharp Sidon proportion

This guide follows the proof dependencies in JSP621. The main entry is [Solution.lean](../JSP621/Solution.lean). Source files below are relative to JSP621 unless stated otherwise. The mathematical reference is Peilin Liu, version 1, Theorem 1. Several local reductions use different intermediate statements.

## 1. Real sets and transversals

For a four-element subset B of the real line, |B−B| is one plus twice the number of positive distances. A nontrivial equality of sums on four different entries pairs off two pairs of differences, leaving too few distinct distances. A nontrivial equality on three entries is a three-term progression. Thus the complement of a transversal of all progression triples is Sidon and every Sidon subset has a transversal as its complement. JSP621.cover_iff in Arithmetic and admissible_iff transfer between the two formulations. The integral inequality is 9τ ≤ 4n. It includes the empty family and permits isolated vertices.

The imported arithmetic results give linearity, sparsity and the required small forbidden configuration exclusion. The additional Q exclusion uses the finite constraints on arithmetic labels. Reduction, Insertion and FirstQ pass to a first obstruction in the hereditary class ClassQ. The order used for changes of the triple system is the sum of the numbers of vertices and edges. This allows genuine replacements as well as deletions.

## 2. Numerical induction

For an ordinary system with n used vertices and m triples write P = 9τ − 2n − 2m. Six-edge blocks have seven interior points and two ends. An external incidence is a pair consisting of an edge outside the block and an interior point on it. The score is the positive part of two minus the number of such incidences. A packing uses disjoint interiors. Let L be the maximum total score.

Core in WeakScore asks for 2P − L ≤ 2 with all scored blocks intact in case of equality, or P = 2, L = 0 with every two points simultaneously prescribable in a minimum transversal. FirstQ.smaller supplies the induction hypothesis only for strictly smaller ClassQ systems and their connected critical subfamilies. The accompanying weak bound is tracked separately. Criticality means that erasing any edge decreases the transversal number. Matching, SharpDegree and the slot arguments compare how many deleted incidences a component can meet with the cost of its minimum cover.

RawPairs gives simultaneous prescriptions for two defective blocks. FirstQ.three_contacts forces at least three exterior incidences for every block in an unscored first failure. This excludes the problematic low-contact placement, without assuming the fourteen-point configuration is universally impossible. JointFinish handles the alternative with positive score.

## 3. Unscored branches and the distinguished triple

In the value-three case P3Trace through P3Finish exclude a connected remainder. P3Private and DuoFinish exclude side components with too few crossings. Merge.no_three uses the resulting separation to identify leaves with the same role. The proof checks the resulting ordinary system before invoking smaller-system induction. It does not rely on a general three-point prescription theorem.

For value two the terminal reduction leaves unavailable points. TerminalTriple inserts a triple on these points. The insertion is linear, connected and critical, has value three, and violates ClassQ. Every obstruction uses the inserted edge. ExpandFinish transports the exterior-incidence bound to the new system. CircuitFinish excludes the circuit-only alternative using the proved joint prescription. QEnd excludes the six-edge copy by two parity folds. FiveOnly forces a five-edge copy.

## 4. The last two cases

FiveSeparate, GridBuild and DegreeFour control the exterior pairs of the fully essential five-edge copy. ColumnFinish compares the replacement costs and excludes that case. SharedOnly now forces a second obstruction intersecting the first in the distinguished row.

In SharedSpecial, expand the common triple at each possible centre. The expansion restores ClassQ and increases the induction order by five. A proper subfamily of the inserted system still has room for this increase. A scored block containing both new arms compresses to the five-edge exception by SharedTable and SharedBoth. One arm yields a relabelled intact block by SharedSingle. If the estimate fails at every centre, the intact blocks overlap on the triple, hence agree in their base edges. A point would have degree at most one and at least two in that same base. This proves SharedRow.induction.

SharedCubic propagates degree three from the hub to the opposite row. The common row already has degree three. SharedFinal excludes an entirely cubic copy by the oriented exterior tests. LastHub therefore forces degree four at the hub, using the upper degree bound from SharedOnly. In the other direction, HubCubic deletes a putative degree-four hub. HubPlain settles the four-lost-edge case. HubNormal settles the ordinary marked component. SharedExtra and SharedDouble settle the exceptional component using pairs of positions. Thus the hub has degree three. The two conclusions contradict each other.

## 5. Exact optimum

The contradiction proves five_ninths_cover. Applying admissible_iff gives five_ninths_admissible. The Gilson / Open Problems Lab upper construction in OPL/Erdos757/FiveNinths.lean supplies upper on the identical admissibility predicate. The two inequalities prove erdos_757, and solved checks the target with the numerical answer fixed to 5/9. No conditional reduction is left as an argument to the theorem.
