module
public import JSP621.BlockDrop

/-!
Prescribed positions for Liu §2.4. Here a position is an edge/point
incidence. Slots even permit prescribing several positions of a single link.
-/
@[expose] public section

namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H B : System α} {c : ℕ}

abbrev Position (α : Type*) := Σ _ : Finset α, α

def incidences (H B : System α) : Finset (Position α) :=
  positions (H \ B) (verts B)

def Slots (H B : System α) (c : ℕ) : Prop :=
  ∀ X ⊆ incidences H B, X.card ≤ c → CanPrescribe B (X.image fun p => p.2)

theorem point_mem {p : Position α} (hp : p ∈ incidences H B) : p.2 ∈ verts B :=
  (mem_inter.mp (mem_sigma.mp hp).2).2

theorem Slots.capacity (h : Slots H B c) : HasCapacity H B c := by
  intro A ha hcard
  have hh : ∀ e : ↥A, ∃ x, x ∈ e.val ∩ verts B :=
    fun e => (mem_filter.mp (ha e.property)).2
  choose x hx using hh
  let p : ↥A → Position α := fun e => ⟨e.val,x e⟩
  have hs : A.attach.image p ⊆ incidences H B := by
    intro a hmem
    obtain ⟨e, -, rfl⟩ := mem_image.mp hmem
    exact mem_sigma.mpr ⟨(mem_filter.mp (ha e.property)).1,hx e⟩
  have hn : (A.attach.image p).card ≤ c := card_image_le.trans (by rw [card_attach]; exact hcard)
  obtain ⟨T,ht,hsub⟩ := h _ hs hn
  refine ⟨T,ht,?_⟩
  intro e he
  exact ⟨x ⟨e,he⟩,mem_inter.mpr ⟨(mem_inter.mp (hx ⟨e,he⟩)).1,
    hsub (mem_image_of_mem _ (mem_image_of_mem p (mem_attach _ ⟨e,he⟩)))⟩⟩

theorem links_le_positions (H B : System α) :
    (links H B).card ≤ (incidences H B).card := by
  have hs : links H B ⊆ (incidences H B).image Sigma.fst := by
    intro e he
    obtain ⟨he,x,hx⟩ := mem_filter.mp he
    exact mem_image.mpr ⟨⟨e,x⟩,mem_sigma.mpr ⟨he,hx⟩,rfl⟩
  exact (card_le_card hs).trans card_image_le

theorem Slots.strict (h : Slots H B c) (hc : Connected H)
    (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H) (hb : B ⊂ H) (hn : B.Nonempty) :
    c < (incidences H B).card := by
  have ht := strict_matching hc hne crit {B} (fun _ => c) (singleton_nonempty _)
    (by simpa using And.intro hn hb) (by simp) (by simpa using h.capacity)
  have hlinks : c < (links H B).card := by simpa using ht
  exact hlinks.trans_le (links_le_positions H B)

theorem one (hc : Critical B) (hne : ∀ e ∈ B, e.Nonempty) (H : System α) :
    Slots H B 1 := by
  intro X hx hs
  rcases X.eq_empty_or_nonempty with he|he
  · obtain ⟨T,ht,-⟩ := exists_tauSet hne
    exact ⟨T,ht,by simp [he]⟩
  obtain ⟨p,rfl⟩ := card_eq_one.mp (le_antisymm hs he.card_pos)
  obtain ⟨T,ht,hm⟩ := hc.available hne (point_mem (hx (mem_singleton_self p)))
  exact ⟨T,ht,by simpa using hm⟩

theorem two (h : Slots H B 1)
    (hp : ∀ p ∈ incidences H B, ∀ q ∈ incidences H B, p ≠ q →
      CanPrescribe B {p.2,q.2}) : Slots H B 2 := by
  intro X hx hs
  by_cases hl : X.card ≤ 1
  · exact h X hx hl
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp (by omega : X.card = 2)
  simpa only [image_insert,image_singleton] using hp p (hx (by simp)) q (hx (by simp)) hpq

theorem three (h : Slots H B 2)
    (hp : ∀ p ∈ incidences H B, ∀ q ∈ incidences H B, ∀ r ∈ incidences H B,
      p ≠ q → p ≠ r → q ≠ r → CanPrescribe B {p.2,q.2,r.2}) : Slots H B 3 := by
  intro X hx hs
  by_cases hl : X.card ≤ 2
  · exact h X hx hl
  obtain ⟨p,q,r,hpq,hpr,hqr,rfl⟩ := card_eq_three.mp (by omega : X.card = 3)
  simpa only [image_insert,image_singleton] using
    hp p (hx (by simp)) q (hx (by simp)) r (hx (by simp)) hpq hpr hqr

/-- Two positions can be handled once at most one is outside an interior
whose points are compatible with arbitrary vertices. -/
theorem two_of_almost (h : Slots H B 1) {A : Finset (Position α)}
    (hsmall : (incidences H B \ A).card ≤ 1)
    (hcomp : ∀ p ∈ A, ∀ y ∈ verts B, CanPrescribe B {p.2,y}) :
    Slots H B 2 := by
  apply two h
  intro p hp q hq hne
  by_cases hpa : p ∈ A
  · exact hcomp p hpa _ (point_mem hq)
  by_cases hqa : q ∈ A
  · rw [pair_comm]
    exact hcomp q hqa _ (point_mem hp)
  exact (hne (card_le_one.mp hsmall _ (mem_sdiff.mpr ⟨hp,hpa⟩)
    _ (mem_sdiff.mpr ⟨hq,hqa⟩))).elim

end JSP621.Score
