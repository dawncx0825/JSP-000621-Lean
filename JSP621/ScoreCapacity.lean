module
public import JSP621.ScoreSlots

/-!
Proposition 4 to Lemma 5, Liu §2.4. For a fixed disjoint packing the
needed clauses of the induction hypothesis are explicit arguments.
The proof selects and counts charged positions using Packing.charges.
-/

@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α β : Type*} [DecidableEq α] {H B : System α} {P : Finset β}
    {F : β → System α} {I : β → Finset α} {D : β → Finset (Position α)}

/-- Points of an intact member can be prescribed with arbitrary vertices. -/
def IntactPairs (B : System α) (P : Finset β) (F : β → System α)
    (I : β → Finset α) : Prop :=
  ∀ a ∈ P, score B (F a) (I a) = 2 →
    ∀ x ∈ I a, ∀ y ∈ verts B, CanPrescribe B {x,y}

/-- The second pair assertion of Proposition 4(1). -/
def DefectivePairs (B : System α) (P : Finset β) (F : β → System α)
    (I : β → Finset α) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b → score B (F a) (I a) = 1 → score B (F b) (I b) = 1 →
    ∀ x ∈ I a, ∀ y ∈ I b, CanPrescribe B {x,y}

/-- Proposition 4(2), the distribution 1,1,1. -/
def ThreeBlocks (B : System α) (P : Finset β) (I : β → Finset α) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
    ∀ x ∈ I a, ∀ y ∈ I b, ∀ z ∈ I c, CanPrescribe B {x,y,z}

/-- Proposition 4(2), the distribution 2,1. -/
def TwoOne (B : System α) (P : Finset β) (F : β → System α)
    (I : β → Finset α) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b → score B (F a) (I a) = 2 → score B (F b) (I b) = 2 →
    ∀ x ∈ I a, ∀ y ∈ I a, ∀ z ∈ I b, CanPrescribe B {x,y,z}

def Compatible (B : System α) : Prop :=
  ∀ x ∈ verts B, ∀ y ∈ verts B, CanPrescribe B {x,y}

theorem compatible_slots (h : Slots H B 1) (hp : Compatible B) : Slots H B 2 :=
  two h fun _ hx _ hy _ => hp _ (point_mem hx) _ (point_mem hy)

theorem charge_pair (h : Slots H B 1)
    (hI : IntactPairs B P F I) (hD : DefectivePairs B P F I)
    (hsub : ∀ a ∈ P, ∀ p ∈ D a, p.2 ∈ I a)
    (hsize : ∀ a ∈ P, (D a).card ≤ score B (F a) (I a))
    (hall : incidences H B ⊆ P.biUnion D) :
    Slots H B 2 := by
  apply two h
  intro p hp q hq hne
  obtain ⟨a,ha,hpa⟩ := mem_biUnion.mp (hall hp)
  obtain ⟨b,hb,hqb⟩ := mem_biUnion.mp (hall hq)
  by_cases h2 : score B (F a) (I a) = 2
  · exact hI a ha h2 _ (hsub _ ha p hpa) _ (point_mem hq)
  by_cases h2' : score B (F b) (I b) = 2
  · rw [pair_comm]
    exact hI b hb h2' _ (hsub _ hb q hqb) _ (point_mem hp)
  have hone : ∀ j ∈ P, ∀ u ∈ D j, score B (F j) (I j) ≠ 2 →
      score B (F j) (I j) = 1 := by
    intro j hj u hu hbad
    have hpos := (card_pos.mpr ⟨u,hu⟩).trans_le (hsize j hj)
    unfold score at hpos hbad ⊢
    omega
  have h1 := hone _ ha _ hpa h2
  have hab : a ≠ b := by
    rintro rfl
    exact hne (card_le_one.mp ((hsize _ ha).trans h1.le) _ hpa _ hqb)
  exact hD _ ha _ hb hab h1 (hone _ hb _ hqb h2')
    _ (hsub _ ha p hpa) _ (hsub _ hb q hqb)

theorem charge_triple (h : Slots H B 2)
    (hA : ∀ a ∈ P, score B (F a) (I a) = 2)
    (h3 : ThreeBlocks B P I) (h21 : TwoOne B P F I)
    (hsub : ∀ a ∈ P, ∀ p ∈ D a, p.2 ∈ I a)
    (hsize : ∀ a ∈ P, (D a).card ≤ score B (F a) (I a))
    (hall : incidences H B ⊆ P.biUnion D) :
    Slots H B 3 := by
  apply three h
  intro p hp q hq r hr hpq hpr hqr
  obtain ⟨a,ha,hpa⟩ := mem_biUnion.mp (hall hp)
  obtain ⟨b,hb,hqb⟩ := mem_biUnion.mp (hall hq)
  obtain ⟨c,hc,hrc⟩ := mem_biUnion.mp (hall hr)
  have hpi := hsub _ ha p hpa
  have hqi := hsub _ hb q hqb
  have hri := hsub _ hc r hrc
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c
    · subst c
      have hs : ({p,q,r} : Finset (Position α)) ⊆ D a := by
        exact insert_subset hpa (insert_subset hqb (singleton_subset_iff.mpr hrc))
      have ht := (card_le_card hs).trans ((hsize a ha).trans (hA a ha).le)
      rw [card_insert_of_notMem (by simp [hpq,hpr]), card_pair hqr] at ht
      omega
    exact h21 a ha c hc hac (hA _ ha) (hA _ hc) _ hpi _ hqi _ hri
  by_cases hac : a = c
  · subst c
    rw [pair_comm q.2 r.2]
    exact h21 a ha b hb hab (hA _ ha) (hA _ hb) _ hpi _ hri _ hqi
  by_cases hbc : b = c
  · subst c
    rw [insert_comm p.2 q.2, pair_comm p.2 r.2]
    exact h21 b hb a ha (Ne.symm hab) (hA _ hb) (hA _ ha) _ hqi _ hri _ hpi
  exact h3 a ha b hb c hc hab hac hbc _ hpi _ hqi _ hri

end JSP621.Score

namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α β : Type*} [DecidableEq α] {H B : System α} {P : Finset β}
    {F : β → System α} {I : β → Finset α}

/-- Score of a fixed family under a given ambient system. -/
def total (B : System α) (P : Finset β) (F : β → System α)
    (I : β → Finset α) : ℕ :=
  ∑ a ∈ P, score B (F a) (I a)

/-- Liu Lemma 5 for the fixed maximizing family. In fact maximality
is unnecessary once the specified instances of Proposition 4 hold.
Moving both scores across the inequality avoids truncated subtraction.
The difference between the B and H totals is exactly d_B. -/
theorem lemma5 (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (hb : B ⊂ H) (hn : B.Nonempty) (hcrit : Critical B)
    (hf : ∀ a ∈ P, F a ⊆ B) (hv : ∀ a ∈ P, I a ⊆ verts B)
    (hd : (P : Set β).PairwiseDisjoint I)
    (e : ℤ)
    (hbound : e ≤ 2 ∨ (e = 4 ∧ total B P F I = 0 ∧ Compatible B))
    (hpairs : 0 ≤ e → IntactPairs B P F I ∧ DefectivePairs B P F I)
    (htriples : 1 ≤ e → ThreeBlocks B P I ∧ TwoOne B P F I)
    (hintact : e = 2 → ∀ a ∈ P, score B (F a) (I a) = 2) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ 3 ∧ Slots H B c ∧
      1 + e + (total B P F I : ℤ) ≤ c + ((incidences H B).card : ℤ) + total H P F I := by
  have hone := one hcrit (fun f h => hne f (hb.1 h)) H
  rcases hbound with hbound | ⟨rfl,hzero,hcompat⟩
  · obtain ⟨D,hdis,hD⟩ := Packing.charges hb.1 hf hd
    have hsub : ∀ a ∈ P, ∀ p ∈ D a, p.2 ∈ I a := by
      intro a ha p hp
      exact (mem_inter.mp (mem_sigma.mp ((hD a ha).1 hp)).2).2
    have hsize : ∀ a ∈ P, (D a).card ≤ score B (F a) (I a) := by
      intro a ha
      have := (hD a ha).2
      omega
    have hs : P.biUnion D ⊆ incidences H B := by
      intro p hp
      obtain ⟨a,ha,hp⟩ := mem_biUnion.mp hp
      exact positions_subset _ (hv a ha) ((hD a ha).1 hp)
    have he : total H P F I + (P.biUnion D).card = total B P F I := by
      unfold total
      rw [card_biUnion hdis, ← sum_add_distrib]
      exact sum_congr rfl fun a ha => (hD a ha).2
    have hn' := card_sdiff_add_card_eq_card hs
    by_cases hen : e ≤ ((incidences H B \ P.biUnion D).card : ℤ)
    · exact ⟨1,by decide,by decide,hone,by omega⟩
    have hepos : 1 ≤ e := by omega
    obtain ⟨hI,hdef⟩ := hpairs (by omega)
    by_cases heq : (incidences H B \ P.biUnion D).card = 0
    · have hall := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp heq)
      have h2 := charge_pair hone hI hdef hsub hsize hall
      by_cases hlow : e ≤ 1
      · exact ⟨2,by decide,by decide,h2,by omega⟩
      obtain ⟨h3,h21⟩ := htriples hepos
      have ht := charge_triple h2 (hintact (by omega)) h3 h21 hsub hsize hall
      exact ⟨3,by decide,by decide,ht,by omega⟩
    · have h2 : Slots H B 2 := by
        apply two_of_almost (A := P.biUnion D) hone (by omega)
        intro p hp y hy
        obtain ⟨a,ha,hpa⟩ := mem_biUnion.mp hp
        exact hI a ha (hintact (by omega) a ha) _ (hsub a ha _ hpa) _ hy
      exact ⟨2,by decide,by decide,h2,by omega⟩
  · have h2 := compatible_slots hone hcompat
    have := h2.strict hc hne crit hb hn
    exact ⟨2,by decide,by decide,h2,by omega⟩

end JSP621.Score
