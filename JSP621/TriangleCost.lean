module
public import JSP621.Triangle

/-! Exact cost and criticality of the triangular subdivision when the
three points of the old edge are never selected together. -/
@[expose] public section
namespace JSP621.Triangle
open E757 PA757 Finset Score
variable {α : Type*} [DecidableEq α] {g : Fin 6 → α} {L : System α} {S : Finset α}

theorem one_more (ht : IsTransversal L S) (he : tip g ∈ L) :
    tau (swap L g) ≤ S.card + 1 := by
  obtain ⟨z,hz⟩ := ht _ he
  obtain ⟨hz,hS⟩ := mem_inter.mp hz
  have pick : ∃ x, IsTransversal (R g) (insert x S) := by
    simp only [tip,image_insert,image_singleton,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · refine ⟨g 2,?_⟩
      intro e he
      rw [layout,mem_insert,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl
      · exact ⟨g 3,by simp [hS]⟩
      · exact ⟨g 2,by simp⟩
      exact ⟨g 2,by simp⟩
    · refine ⟨g 0,?_⟩
      intro e he
      rw [layout,mem_insert,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl
      · exact ⟨g 0,by simp⟩
      · exact ⟨g 4,by simp [hS]⟩
      exact ⟨g 0,by simp⟩
    refine ⟨g 1,?_⟩
    intro e he
    rw [layout,mem_insert,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact ⟨g 1,by simp⟩
    · exact ⟨g 1,by simp⟩
    exact ⟨g 5,by simp [hS]⟩
  obtain ⟨x,hx⟩ := pick
  have tr : IsTransversal (swap L g) (insert x S) := by
    intro e hem
    exact (mem_union.mp hem).elim (hx e)
      (fun h => isTransversal_mono (subset_insert _ _) ht _ (mem_of_mem_erase h))
  exact (tau_le_card tr).trans (card_insert_le _ _)

theorem none (ht : IsTransversal (R g) S) (hn : Disjoint (row g) S) : tip g ⊆ S := by
  rw [layout] at ht
  have h1 := ht _ (mem_insert_self _ _)
  have h2 := ht _ (mem_insert_of_mem (mem_insert_self _ _))
  have h3 := ht _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have h0 : g 0 ∉ S := disjoint_left.mp hn (by simp [row])
  have h1' : g 1 ∉ S := disjoint_left.mp hn (by simp [row])
  have h2' : g 2 ∉ S := disjoint_left.mp hn (by simp [row])
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  obtain ⟨c,hc⟩ := h3
  simp only [mem_inter,mem_insert,mem_singleton] at ha hb hc
  simp only [tip,image_insert,image_singleton,insert_subset_iff,singleton_subset_iff]
  grind

theorem avoids (hg : Function.Injective g) (ht : IsTransversal (R g) S)
    (hn : Disjoint (tip g) S) : 2 ≤ (S ∩ row g).card := by
  rw [layout] at ht
  obtain ⟨a,ha⟩ := ht _ (mem_insert_self _ _)
  obtain ⟨b,hb⟩ := ht _ (mem_insert_of_mem (mem_insert_self _ _))
  obtain ⟨c,hc⟩ := ht _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have h0 : g 3 ∉ S := disjoint_left.mp hn (by simp [tip])
  have h1 : g 4 ∉ S := disjoint_left.mp hn (by simp [tip])
  have h2 : g 5 ∉ S := disjoint_left.mp hn (by simp [tip])
  simp only [mem_inter,mem_insert,mem_singleton] at ha hb hc
  have av : a = g 0 ∨ a = g 1 := by grind
  have bv : b = g 1 ∨ b = g 2 := by grind
  have cv : c = g 2 ∨ c = g 0 := by grind
  have ah : a ∈ S ∩ row g := mem_inter.mpr ⟨ha.2,by rcases av with rfl|rfl <;> simp [row]⟩
  have bh : b ∈ S ∩ row g := mem_inter.mpr ⟨hb.2,by rcases bv with rfl|rfl <;> simp [row]⟩
  have ch : c ∈ S ∩ row g := mem_inter.mpr ⟨hc.2,by rcases cv with rfl|rfl <;> simp [row]⟩
  by_contra! h
  have le := card_le_one.mp (show (S ∩ row g).card ≤ 1 by omega)
  have n01 : g 0 ≠ g 1 := fun h => (by decide : (0 : Fin 6) ≠ 1) (hg h)
  have n12 : g 1 ≠ g 2 := fun h => (by decide : (1 : Fin 6) ≠ 2) (hg h)
  have n20 : g 2 ≠ g 0 := fun h => (by decide : (2 : Fin 6) ≠ 0) (hg h)
  have := le a ah b bh
  have := le a ah c ch
  grind

theorem exact_cost (hg : Function.Injective g) (hd : Disjoint (row g) (verts L))
    (he : tip g ∈ L) (hn : ∀ e ∈ L, e.Nonempty)
    (notall : ∀ S, IsTauSet L S → ¬ tip g ⊆ S) :
    tau (swap L g) = tau L + 1 := by
  obtain ⟨S,hS,_⟩ := exists_tauSet hn
  refine le_antisymm (by simpa only [hS.2] using one_more hS.1 he) ?_
  have ne : ∀ e ∈ swap L g, e.Nonempty := by
    intro e h
    rcases mem_union.mp h with hr|hr
    · exact card_pos.mp (by rw [(linear hg).card3 e hr];decide)
    exact hn e (mem_of_mem_erase hr)
  obtain ⟨U,hU,_⟩ := exists_tauSet ne
  have tr : IsTransversal (R g) U := fun _ h => hU.1 _ (mem_union_left _ h)
  have old : IsTransversal (L.erase (tip g)) (U \ row g) := by
    intro e h
    obtain ⟨z,hz⟩ := hU.1 e (mem_union_right _ h)
    obtain ⟨hz,hzu⟩ := mem_inter.mp hz
    exact ⟨z,mem_inter.mpr ⟨hz,mem_sdiff.mpr ⟨hzu,
      disjoint_right.mp hd (mem_verts_of_mem (mem_of_mem_erase h) hz)⟩⟩⟩
  have := hU.2
  have := card_sdiff_add_card_inter U (row g)
  by_cases h : Disjoint (tip g) U
  · have := avoids hg tr h
    have all : IsTransversal L (insert (g 3) (U \ row g)) := by
      intro a ha
      by_cases eq : a = tip g
      · exact ⟨g 3,by simp [eq,tip]⟩
      exact isTransversal_mono (subset_insert _ _) old _ (mem_erase.mpr ⟨eq,ha⟩)
    have := tau_le_card all
    have := card_insert_le (g 3) (U \ row g)
    omega
  obtain ⟨z,hz,hzU⟩ := not_disjoint_iff.mp h
  have all : IsTransversal L (U \ row g) := by
    intro a ha
    by_cases eq : a = tip g
    · exact ⟨z,mem_inter.mpr ⟨eq.symm ▸ hz,
        mem_sdiff.mpr ⟨hzU,disjoint_right.mp (disjoint hg) hz⟩⟩⟩
    exact old _ (mem_erase.mpr ⟨eq,ha⟩)
  have := tau_le_card all
  by_contra! low
  have em := card_eq_zero.mp (show (U ∩ row g).card = 0 by omega)
  have ht : IsTauSet L U := ⟨isTransversal_mono sdiff_subset all,by omega⟩
  exact notall U ht (none tr (disjoint_iff_inter_eq_empty.mpr em).symm)

theorem critical (hg : Function.Injective g) (hd : Disjoint (row g) (verts L))
    (he : tip g ∈ L) (hn : ∀ e ∈ L, e.Nonempty) (cr : Critical L)
    (notall : ∀ S, IsTauSet L S → ¬ tip g ⊆ S) :
    Critical (swap L g) := by
  intro e hem
  rw [exact_cost hg hd he hn notall]
  rcases mem_union.mp hem with h|h
  · obtain ⟨S,hS,_⟩ := exists_tauSet (E := L.erase (tip g)) (fun _ h => hn _ (mem_of_mem_erase h))
    have pick : ∃ x, ∀ a ∈ R g, a ≠ e → x ∈ a := by
      rw [layout,mem_insert,mem_insert,mem_singleton] at h
      rw [layout]
      rcases h with rfl|rfl|rfl
      · exact ⟨g 2,by simp⟩
      · exact ⟨g 0,by simp⟩
      exact ⟨g 1,by simp⟩
    obtain ⟨x,hx⟩ := pick
    have tr : IsTransversal ((swap L g).erase e) (insert x S) := by
      intro a ha
      obtain ⟨ne,hm⟩ := mem_erase.mp ha
      rcases mem_union.mp hm with hm|hm
      · exact ⟨x,mem_inter.mpr ⟨hx _ hm ne,mem_insert_self _ _⟩⟩
      exact isTransversal_mono (subset_insert _ _) hS.1 _ hm
    have := tau_le_card tr
    have := card_insert_le x S
    have := hS.2
    have := cr _ he
    omega
  obtain ⟨ne,heL⟩ := mem_erase.mp h
  obtain ⟨S,hS,_⟩ := exists_tauSet (E := L.erase e) (fun _ h => hn _ (mem_of_mem_erase h))
  have sub : (swap L g).erase e ⊆ swap (L.erase e) g := by
    intro a ha
    obtain ⟨ne,hm⟩ := mem_erase.mp ha
    rcases mem_union.mp hm with hm|hm
    · exact mem_union_left _ hm
    exact mem_union_right _ (mem_erase.mpr ⟨(mem_erase.mp hm).1,mem_erase.mpr
      ⟨ne,mem_of_mem_erase hm⟩⟩)
  have := one_more hS.1 (g := g) (mem_erase.mpr ⟨ne.symm,he⟩)
  have := hS.2
  have := cr _ heL
  have ne' : ∀ a ∈ swap (L.erase e) g, a.Nonempty := by
    intro a ha
    rcases mem_union.mp ha with hm|hm
    · exact card_pos.mp (by rw [(linear hg).card3 a hm];decide)
    exact hn a (mem_of_mem_erase (mem_of_mem_erase hm))
  obtain ⟨U,hU,_⟩ := exists_tauSet ne'
  have := tau_le_card (E := (swap L g).erase e) (T := U) (fun _ ha => hU.1 _ (sub ha))
  have := hU.2
  omega
end JSP621.Triangle
