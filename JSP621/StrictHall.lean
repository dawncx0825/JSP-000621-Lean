module

public import Hall

@[expose] public section

/-! Liu §2.1, Lemma 3. Matching part, using Pan Arabica's capacitated Hall theorem.
The right side consists of actual links, so two links with the same trace
on a subpiece count separately. -/

namespace JSP621
open Finset
variable {ι β : Type*} [DecidableEq ι] [DecidableEq β]
variable (L : β → Finset ι) (c : β → ℕ)

/-- Some subfamily can absorb all of its links. -/
def Absorbs (X : Finset β) : Prop :=
  ∃ a : β → Finset ι, (∀ B ∈ X, a B ⊆ L B ∧ (a B).card ≤ c B) ∧
    ∀ i ∈ X.biUnion L, ∃ B ∈ X, i ∈ a B

private def neighbors (X : Finset β) (i : ι) := X.filter fun B => i ∈ L B

private theorem complementary {X : Finset β} {W : Finset ι} (hw : W ⊆ X.biUnion L) :
    W.biUnion (neighbors L X) ⊆ X ∧
    ((X \ W.biUnion (neighbors L X)).biUnion L).card + W.card ≤ (X.biUnion L).card := by
  constructor
  · intro B hb
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp hi).1
  · have sub : (X \ W.biUnion (neighbors L X)).biUnion L ⊆ (X.biUnion L) \ W := by
      intro i hi
      obtain ⟨B, hb, h⟩ := mem_biUnion.mp hi
      obtain ⟨hx, hn⟩ := mem_sdiff.mp hb
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨B, hx, h⟩,
        fun he => hn (mem_biUnion.mpr ⟨i, he, mem_filter.mpr ⟨hx, h⟩⟩)⟩
    have := card_le_card sub
    rw [card_sdiff_of_subset hw] at this
    have := card_le_card hw
    omega

theorem strict_hall {P : Finset β} (hp : P.Nonempty)
    (no : ∀ X ⊆ P, X.Nonempty → ¬ Absorbs L c X) :
    ∑ B ∈ P, c B < (P.biUnion L).card := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_contra! h
    apply no P (Subset.refl _) hp
    have hall : ∀ W ⊆ P.biUnion L, W.card ≤ ∑ B ∈ W.biUnion (neighbors L P), c B := by
      intro W hw
      obtain ⟨sub, hc⟩ := complementary L hw
      have eq := sum_sdiff (f := c) sub
      by_cases he : (P \ W.biUnion (neighbors L P)).Nonempty
      · by_cases hn : (W.biUnion (neighbors L P)).Nonempty
        · have lt : P \ W.biUnion (neighbors L P) ⊂ P := by
            obtain ⟨B, hb⟩ := hn
            exact ⟨sdiff_subset, fun hh => (mem_sdiff.mp (hh (sub hb))).2 hb⟩
          have := ih _ lt he (fun X hx => no X (hx.trans lt.1))
          omega
        · have hw0 : W = ∅ := by
            apply not_nonempty_iff_eq_empty.mp
            rintro ⟨i, hi⟩
            obtain ⟨B, hb, hbi⟩ := mem_biUnion.mp (hw hi)
            exact hn ⟨B, mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hb, hbi⟩⟩⟩
          simp [hw0]
      · rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at eq
        omega
    obtain ⟨a, bound, mem, cover, _⟩ := PA757.hall_capacity _ _ hall
    refine ⟨a, fun B _ => ⟨fun i hi => (mem_filter.mp (mem B i hi).2).2, bound B⟩, ?_⟩
    intro i hi
    obtain ⟨B, hb, ha⟩ := cover i hi
    exact ⟨B, (mem_filter.mp hb).1, ha⟩

/-- At saturation any specified link can be reserved. The injection is into
the full slot set of the same size. -/
theorem strict_reserve {P : Finset β} {i : ι} (hi : i ∈ P.biUnion L)
    (strict : ∀ X ⊆ P, X.Nonempty → ∑ B ∈ X, c B < (X.biUnion L).card)
    (sat : (P.biUnion L).card = (∑ B ∈ P, c B) + 1) :
    ∃ f : ↥((P.biUnion L).erase i) → (Σ _ : β, ℕ), Function.Injective f ∧
      ∀ j, (f j).1 ∈ P ∧ j.val ∈ L (f j).1 ∧ (f j).2 < c (f j).1 := by
  have hall : ∀ W ⊆ (P.biUnion L).erase i, W.card ≤ ∑ B ∈ W.biUnion (neighbors L P), c B := by
    intro W hw
    obtain ⟨sub, hc⟩ := complementary L (hw.trans (erase_subset _ _))
    have eq := sum_sdiff (f := c) sub
    by_cases he : (P \ W.biUnion (neighbors L P)).Nonempty
    · have := strict _ sdiff_subset he
      omega
    · rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at eq
      have := card_le_card hw
      rw [card_erase_of_mem hi] at this
      omega
  obtain ⟨f, inj, hf⟩ := PA757.hall_capacity_slots _ _ hall
  exact ⟨f, inj, fun j => ⟨(mem_filter.mp (hf j).1).1, (mem_filter.mp (hf j).1).2, (hf j).2⟩⟩
end JSP621
