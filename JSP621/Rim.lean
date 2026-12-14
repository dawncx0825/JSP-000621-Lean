module

public import JSP621.FiniteObstructions

/-!
A direct replacement argument for the rim partition test of Liu §10.3.
No classification up to symmetry is needed. In a prescribed saving only
the selected rim points matter outside Q. If two rim points are in a
common arm, we may exchange them while preserving every other hit arm.
An opposite pair lets us repair an omission in Q. A same-parity pair
forces the arm through its intermediate point to contain the whole other
parity class. Applying this twice leaves only the two triples.
-/

@[expose] public section

namespace JSP621.Obstruction

def evens : Finset ℕ := {0,2,4}
def odds : Finset ℕ := {1,3,5}

abbrev independent (P : Finset ℕ) : Prop := ∀ e ∈ six, (P ∩ e).card ≤ 1

/-- Moving selected points within a pair D preserves all previously hit arms
if both points lie in the same arm. Extra points may also be selected. -/
abbrev move (D C R : Finset ℕ) : Prop :=
  (C ∩ rim) \ D ⊆ R ∧ ((C ∩ D).Nonempty → (R ∩ D).Nonempty)

def completions : Finset (Finset ℕ) := eight.powerset.filter (covers six)

abbrev oppositeTest (D : Finset ℕ) : Prop :=
  ∃ e ∈ six, ∃ x ∈ D \ e, ∀ C ∈ (eight \ e).powerset,
    x ∈ C → covers (six.erase e) C →
      ∃ R ∈ completions, R.card ≤ C.card ∧ move D C R

abbrev forceTest (D Y : Finset ℕ) : Prop :=
  ∃ k ∈ Y, ∀ C ∈ completions, k ∉ C → (C ∩ Y).Nonempty →
    ∃ R ∈ completions, R.card ≤ C.card ∧ k ∈ R ∧ move D C R

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

theorem pair_cases : ∀ D ∈ rim.powersetCard 2, independent D →
    (D ⊆ evens ∧ forceTest D odds) ∨ (D ⊆ odds ∧ forceTest D evens) ∨
    oppositeTest D := by
  decide +kernel

theorem parity_maximal : ∀ X ∈ rim.powerset, independent X →
    ∀ Y ∈ ({evens, odds} : Finset (Finset ℕ)), Y ⊆ X → X = Y := by
  decide +kernel

/-- The arm traces on the rim partition it, and linearity with the six
Q edges forbids consecutive points in any part. -/
structure RimPartition (L : Finset (Finset ℕ)) : Prop where
  parts : ∀ P ∈ L, P.Nonempty ∧ P ⊆ rim ∧ independent P
  total : ∀ k ∈ rim, ∃ P ∈ L, k ∈ P
  unique : ∀ P ∈ L, ∀ X ∈ L, ∀ i ∈ P, i ∈ X → P = X

/-- A necessary local condition on a saving at e through x: replacing
its selected points C inside Q cannot restore the missing edge at no
cost while preserving the hits on all previously met arms. -/
def LocalSaving (L : Finset (Finset ℕ)) (e : Finset ℕ) (x : ℕ) : Prop :=
  ∃ C ⊆ eight \ e, x ∈ C ∧ covers (six.erase e) C ∧
    ¬ ∃ R ∈ completions, R.card ≤ C.card ∧
      ∀ P ∈ L, P = e ∨ (C ∩ P).Nonempty → (R ∩ P).Nonempty

def LocalSavings (L : Finset (Finset ℕ)) : Prop :=
  ∀ e ∈ six ∪ L, ∀ x ∈ rim \ e, LocalSaving L e x

variable {L : Finset (Finset ℕ)} {P X D C R Y : Finset ℕ}

theorem RimPartition.preserve (h : RimPartition L) (hp : P ∈ L) (hd : D ⊆ P)
    (hm : move D C R) (hx : X ∈ L) (hc : (C ∩ X).Nonempty) : (R ∩ X).Nonempty := by
  obtain ⟨i, hi⟩ := hc
  obtain ⟨hic, hix⟩ := Finset.mem_inter.mp hi
  by_cases hid : i ∈ D
  · have he := h.unique P hp X hx i (hd hid) hix
    obtain ⟨j, hj⟩ := hm.2 ⟨i, Finset.mem_inter.mpr ⟨hic, hid⟩⟩
    obtain ⟨hjr, hjd⟩ := Finset.mem_inter.mp hj
    exact ⟨j, Finset.mem_inter.mpr ⟨hjr, he ▸ hd hjd⟩⟩
  · have hir := (h.parts _ hx).2.1 hix
    exact ⟨i, Finset.mem_inter.mpr ⟨hm.1 (Finset.mem_sdiff.mpr
      ⟨Finset.mem_inter.mpr ⟨hic, hir⟩, hid⟩), hix⟩⟩

theorem RimPartition.not_six (h : RimPartition L) (hp : P ∈ L) : P ∉ six := by
  have hh : ∀ e ∈ six, ¬ e ⊆ rim := by decide +kernel
  exact fun he => hh _ he (h.parts _ hp).2.1

theorem RimPartition.no_opposite (h : RimPartition L) (hs : LocalSavings L)
    (hp : P ∈ L) (hd : D ⊆ P) (ht : oppositeTest D) : False := by
  obtain ⟨e, he, x, hx, test⟩ := ht
  obtain ⟨hxd, hxe⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨C, hc, hxC, cov, hn⟩ := hs e (Finset.mem_union_left _ he) x
    (Finset.mem_sdiff.mpr ⟨(h.parts _ hp).2.1 (hd hxd), hxe⟩)
  obtain ⟨R, hr, hsize, hm⟩ := test C (Finset.mem_powerset.mpr hc) hxC cov
  apply hn
  refine ⟨R, hr, hsize, ?_⟩
  intro X hX hor
  exact h.preserve hp hd hm hX (hor.resolve_left (fun eq => h.not_six hX (eq.symm ▸ he)))

theorem RimPartition.force (h : RimPartition L) (hs : LocalSavings L)
    (hp : P ∈ L) (hd : D ⊆ P) (hy : Y ∈ ({evens, odds} : Finset (Finset ℕ)))
    (ht : forceTest D Y) : Y ∈ L := by
  obtain ⟨k, hk, test⟩ := ht
  have hsub : Y ⊆ rim := (show ∀ Z ∈ ({evens, odds} : Finset (Finset ℕ)),
      Z ⊆ rim by decide +kernel) _ hy
  obtain ⟨X, hx, hkX⟩ := h.total k (hsub hk)
  have hinc : Y ⊆ X := by
    intro x hxy
    by_contra hnx
    obtain ⟨C, hc, hxc, cov, hn⟩ := hs X (Finset.mem_union_right _ hx) x
      (Finset.mem_sdiff.mpr ⟨hsub hxy, hnx⟩)
    rw [Finset.erase_eq_of_notMem (h.not_six hx)] at cov
    have hc' : C ∈ completions :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hc.trans Finset.sdiff_subset), cov⟩
    have hk' : k ∉ C := fun hi => (Finset.mem_sdiff.mp (hc hi)).2 hkX
    obtain ⟨R, hr, hsize, hkr, hm⟩ := test C hc' hk'
      ⟨x, Finset.mem_inter.mpr ⟨hxc, hxy⟩⟩
    apply hn
    refine ⟨R, hr, hsize, ?_⟩
    rintro Z hz (rfl | hcz)
    · exact ⟨k, Finset.mem_inter.mpr ⟨hkr, hkX⟩⟩
    · exact h.preserve hp hd hm hz hcz
  have he := parity_maximal X (Finset.mem_powerset.mpr (h.parts _ hx).2.1)
    (h.parts _ hx).2.2 Y hy hinc
  exact he ▸ hx

theorem RimPartition.pair (h : RimPartition L) (hs : LocalSavings L)
    (hp : P ∈ L) (hd : D ⊆ P) (hc : D.card = 2) :
    (D ⊆ evens ∧ odds ∈ L) ∨ (D ⊆ odds ∧ evens ∈ L) := by
  obtain ⟨-, hr, hi⟩ := h.parts _ hp
  have hdi : independent D := fun e he =>
    (Finset.card_le_card (Finset.inter_subset_inter_right hd)).trans (hi e he)
  rcases pair_cases D (Finset.mem_powersetCard.mpr ⟨hd.trans hr, hc⟩) hdi with
    ⟨ha, ht⟩ | ⟨ha, ht⟩ | ht
  · exact .inl ⟨ha, h.force hs hp hd (by decide) ht⟩
  · exact .inr ⟨ha, h.force hs hp hd (by decide) ht⟩
  · exact (h.no_opposite hs hp hd ht).elim

/-- The alternatives needed in §10.3, proved without the partition census,
the g(I) table, or the three-point prescription test. -/
theorem RimPartition.dichotomy (h : RimPartition L) (hs : LocalSavings L) :
    (∀ P ∈ L, P.card = 1) ∨ (evens ∈ L ∧ odds ∈ L) := by
  by_cases hall : ∀ P ∈ L, P.card = 1
  · exact .inl hall
  right
  push Not at hall
  obtain ⟨P, hp, hn⟩ := hall
  have hpos := Finset.card_pos.mpr (h.parts _ hp).1
  obtain ⟨D, hd, hc⟩ := Finset.exists_subset_card_eq (show 2 ≤ P.card by omega)
  rcases h.pair hs hp hd hc with ⟨-, ho⟩ | ⟨-, he⟩
  · rcases h.pair hs ho (show ({1,3} : Finset ℕ) ⊆ odds by decide) (by decide) with
      ⟨hn, -⟩ | ⟨-, he⟩
    · exact absurd hn (by decide)
    · exact ⟨he, ho⟩
  · rcases h.pair hs he (show ({0,2} : Finset ℕ) ⊆ evens by decide) (by decide) with
      ⟨-, ho⟩ | ⟨hn, -⟩
    · exact ⟨he, ho⟩
    · exact absurd hn (by decide)

end JSP621.Obstruction
