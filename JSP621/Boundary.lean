module
public import JSP621.SmallCost

/-!
Boundary deletion in a minimal failure of the weak bound. Keep a chosen
part of a subfamily's support in the residual. No new edge is introduced.
-/
@[expose] public section
namespace JSP621
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {C H : System α}

/-- If a cover T handles a piece and all outside incidences except those on Y,
removing the rest of its support costs at most |T|. -/
theorem boundary_cost (ha : InA H)
    (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card) (sub : C ⊆ H)
    {T Y : Finset α} (tr : IsTransversal C T)
    (touch : ∀ p ∈ Score.incidences H C, p.2 ∉ Y → (p.1 ∩ T).Nonempty) :
    4 * (verts C).card + (9 * tau H - 4 * (verts H).card) ≤ 9 * T.card + 4 * Y.card ∨
    verts C ⊆ Y := by
  by_cases hy : verts C ⊆ Y
  · exact Or.inr hy
  left
  let I := verts C \ Y
  have hi : I ⊆ verts H := sdiff_subset.trans (verts_mono sub)
  have hs := mini _ (del_ssubset hi (sdiff_nonempty.mpr hy))
  have hv := card_verts_eq_del hi
  have hl : (verts C).card ≤ I.card + Y.card := by
    have := card_sdiff_add_card_inter (verts C) Y
    have := card_le_card (inter_subset_right (s₁ := verts C) (s₂ := Y))
    unfold I
    omega
  obtain ⟨U,hU,_⟩ := exists_tauSet (ha.mono (del_subset H I)).edges_nonempty
  have hh : IsTransversal H (U ∪ T) := by
    intro e he
    by_cases hc : e ∈ C
    · exact isTransversal_mono subset_union_right tr e hc
    by_cases hd : Disjoint e I
    · exact isTransversal_mono subset_union_left hU.1 e (mem_filter.mpr ⟨he,hd⟩)
    obtain ⟨x,hx,hxi⟩ := not_disjoint_iff.mp hd
    obtain ⟨hxv,hxy⟩ := mem_sdiff.mp hxi
    obtain ⟨v,hv⟩ := touch ⟨e,x⟩ (mem_sigma.mpr
      ⟨mem_sdiff.mpr ⟨he,hc⟩,mem_inter.mpr ⟨hx,hxv⟩⟩) hxy
    exact ⟨v,mem_inter.mpr ⟨(mem_inter.mp hv).1,mem_union_right _ (mem_inter.mp hv).2⟩⟩
  have := (tau_le_card hh).trans (card_union_le _ _)
  have := hU.2
  omega

/-- Counting positions left over after saturating the available slots. -/
theorem boundary_slots (ha : InA H)
    (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (sub : C ⊂ H) {k : ℕ} (slots : Score.Slots H C k)
    (low : k ≤ (Score.incidences H C).card) :
    4 * (verts C).card < 9 * tau C + 4 * ((Score.incidences H C).card - k) ∨
    (verts C).card ≤ (Score.incidences H C).card - k := by
  obtain ⟨A,hA,eq⟩ := exists_subset_card_eq low
  obtain ⟨T,hT,hpre⟩ := slots A hA eq.le
  let Y := (Score.incidences H C \ A).image Sigma.snd
  have cnt : Y.card ≤ (Score.incidences H C).card - k :=
    card_image_le.trans (by rw [card_sdiff_of_subset hA,eq])
  have all : ∀ p ∈ Score.incidences H C, p.2 ∉ Y → (p.1 ∩ T).Nonempty := by
    intro p hp hn
    have inA : p ∈ A := by
      by_contra h
      exact hn (mem_image_of_mem _ (mem_sdiff.mpr ⟨hp,h⟩))
    exact ⟨p.2,mem_inter.mpr ⟨(mem_inter.mp (mem_sigma.mp hp).2).1,
      hpre (mem_image_of_mem _ inA)⟩⟩
  rcases boundary_cost ha bad mini sub.1 hT.1 all with h|h
  · have := hT.2
    exact Or.inl (by omega)
  exact Or.inr ((card_le_card h).trans cnt)

/-- When the local deficit is at least four, leaving a single point
in the residual cannot suffice. -/
theorem boundary_three (ha : InA H)
    (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (co : Connected H) (cr : Critical H) (sub : C ⊂ H)
    (c : Connected C) (r : Critical C)
    (gap : 9 * tau C + 4 ≤ 4 * (verts C).card) :
    3 ≤ (Score.incidences H C).card := by
  have a := ha.mono sub.1
  have cap := Score.one r a.edges_nonempty H
  have hl := cap.strict co ha.edges_nonempty cr sub c.1
  have ht := one_le_tau a.edges_nonempty c.1
  have := boundary_slots ha bad mini sub cap hl.le
  omega

theorem triple_conflict (ha : InA H)
    (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (sub : C ⊂ H) (c : Connected C)
    (gap : 9 * tau C + 4 ≤ 4 * (verts C).card)
    (count : (Score.incidences H C).card = 3)
    {p q : Score.Position α} (hp : p ∈ Score.incidences H C)
    (hq : q ∈ Score.incidences H C) (ne : p ≠ q) :
    ¬ CanPrescribe C {p.2,q.2} := by
  rintro ⟨T,hT,hpre⟩
  have s : ({p,q} : Finset _) ⊆ Score.incidences H C :=
    insert_subset hp (singleton_subset_iff.mpr hq)
  have one : (Score.incidences H C \ {p,q}).card = 1 := by
    rw [card_sdiff_of_subset s, count,card_pair ne]
  obtain ⟨z,hz⟩ := card_eq_one.mp one
  have all : ∀ w ∈ Score.incidences H C, w.2 ∉ ({z.2} : Finset α) →
      (w.1 ∩ T).Nonempty := by
    intro w hw hne
    have h : w ∈ ({p,q} : Finset _) := by
      by_contra no
      have : w ∈ Score.incidences H C \ {p,q} := mem_sdiff.mpr ⟨hw,no⟩
      rw [hz,mem_singleton] at this
      exact hne (by simp [this])
    refine ⟨w.2,mem_inter.mpr ⟨(mem_inter.mp (mem_sigma.mp hw).2).1,hpre ?_⟩⟩
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp
  have ht := one_le_tau (ha.mono sub.1).edges_nonempty c.1
  rcases boundary_cost ha bad mini sub.1 hT.1 all with h|h
  · rw [card_singleton,hT.2] at h
    omega
  have := card_le_card h
  rw [card_singleton] at this
  omega
end JSP621
