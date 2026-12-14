# A fourteen-point equality example with an obstructed insertion

Source of the labels and edges is the local exploration `scripts/barrier14.py`. The Lean proof under `JSP621.Example14` has no dependency on Python output. Import `JSP621.ExampleResult`. The ambient type α is arbitrary with decidable equality. A labeling g from the naturals into α need only be injective on the finite set V = {0,…,13}.

## Two blocks

The model consists of R, A and B. R has edges 012, 034, 056 and 135. A consists of {9,4,6} and {2,12,4}. In the following table the entries are the model images of Liu's labels 1 through 9.

|Family|Row of Liu (2.1)|1|2|3|4|5|6|7|8|9|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|B|1|2|0|7|8|9|10|11|12|13|
|R ∪ A|2|12|9|4|2|6|0|3|1|5|

The two interiors are complementary sets of seven vertices. Each block's ends belong to the opposite interior. The theorem `two_blocks` proves the union identity. The theorems `left_injective`, `right_injective`, `disjoint_interiors`, `ends_left`, and `ends_right` give the structural conditions for each relabeling. The Lean block type indices are zero and one.

## Cover number, compatibility and criticality

The full table `no_five` tests the 2,002 five-subsets of V. The proof pulls an arbitrary transversal back along g by retaining its labels in V. Injectivity ensures this cannot increase size. A pullback with at most five labels would extend to one of the tested five-subsets. The upper bound uses `Block.two_block_cover`. Thus `tau_eq` gives τ = 6. The stronger `pair_compatible` applies the general two-block proof to every pair of actual vertices and returns a minimum transversal containing both. The independent check `minimum_count` gives 143 minimum covers on the model labels.

The twelve explicit five-point witnesses in `savings` cover the systems obtained by single-edge erasures. Adding one point to a cover of an erased system would restore the original edge, giving the reverse inequality. Hence `erase_tau` gives τ = 5 after every single-edge deletion, and `critical` follows.

## Membership in the ordinary class

The stronger certificate `gap_check` checks every subfamily with 2 through 11 edges, giving gap at least three. The theorem `gap` transports it across arbitrary injective labels. The two-edge test proves linearity. An injective F or Q would have five or six distinct edges with gap two, contradicting the strict gap. The full family has 12 edges on 14 vertices. These facts give `classQ`, and `tight` gives 9τ + 2 = 4n. The combined theorem is `equality_case`.

## Why the insertion fails

The left interior has exactly two exterior incidences. Its deletion leaves R with τ = 2. The minimum covers on R are {0,1}, {0,3} and {0,5}. Consequently the only unavailable exterior vertices are 2, 4 and 6. The theorem `unavailable_iff` proves this for every relabeling. By `unique_triple` the only candidate is the image of U = {2,4,6}. It preserves linearity and sparsity by `insert_linear` and `insert_sparse`. The five resulting triples are exactly the forbidden F with hub 0. The theorem `completes_F` exhibits the injection. The combined result is `barrier_after_deletion`.

This example rules out a universal inference from a four-point cover drop and the stated local insertion conditions to a legal ordinary insertion. It satisfies the desired inequality with the stronger two-unit slack. It does not establish that every two-contact obstruction has this form, or that the example is realized by real arithmetic progressions.

## Reproduction

```sh
LEAN_NUM_THREADS=2 lake build JSP621.ExampleResult
lake env lean --stdin <<'LEAN'
import JSP621.ExampleResult
open JSP621.Example14
#print axioms equality_case
#print axioms barrier_after_deletion
#print axioms minimum_count
LEAN
```

The finite checks use `decide +kernel`. One local setting disables the constructor-name style linter on `pair_compatible` because inspecting its membership binders expands the full twelve-edge family and timed out. It changes no proof rule or kernel check.

A targeted `lake env leanchecker -v JSP621.ExampleData JSP621.ExampleCount JSP621.Example JSP621.ExampleClass JSP621.ExampleExterior JSP621.ExampleResult` replay of all six local example modules relative to imports exited successfully on Lean 4.37.0-rc2. The three axiom queries above, and separate queries on the structural, gap, compatibility, criticality, cover-number and availability results, returned only `propext`, `Classical.choice` and `Quot.sound`.
