module
public import JSP621.TripleData

/-! A sharper capacity count when there is just one ordinary
component. Covering all removed edges in that component would
save one point in each of two marked components. -/
@[expose] public section
namespace JSP621.Score.TripleData
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H G L C : System α} {P : Finset (Occ α)}
  {W f : Finset α} {s k d : ℕ}

noncomputable def side (G L : System α) := (comps L).filter (· ⊆ G)
noncomputable def marked (G L : System α) := comps L \ side G L

theorem mark_iff (hc : C ∈ comps L) : C ∈ marked G L ↔ ¬ C ⊆ G := by
  simp [marked,side,hc]

theorem side_pos (hc : C ∈ comps L) (cg : C ⊆ G) :
    (incidences H C).card ≤ toll H G L C := by
  rw [incidences,incidence_degree]
  apply sum_le_sum
  intro x hx
  have old : (L \ G).filter (x ∈ ·) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨he,xe⟩ := mem_filter.mp he
    obtain ⟨el,ng⟩ := mem_sdiff.mp he
    exact ng (cg ((isClosedIn_of_mem_comps hc).2 _ el (not_disjoint_iff.mpr ⟨x,xe,hx⟩)))
  have split : (H \ C).filter (x ∈ ·) ⊆
      (H \ G).filter (x ∈ ·) ∪ (G \ L).filter (x ∈ ·) := by
    intro e he
    obtain ⟨he,xe⟩ := mem_filter.mp he
    obtain ⟨eh,nc⟩ := mem_sdiff.mp he
    by_cases eg : e ∈ G
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨eg,fun el =>
        nc ((isClosedIn_of_mem_comps hc).2 _ el (not_disjoint_iff.mpr ⟨x,xe,hx⟩))⟩,xe⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨eh,eg⟩,xe⟩)
  unfold deg
  rw [old,card_empty,Nat.sub_zero]
  exact (card_le_card split).trans (card_union_le _ _)

variable (m : TripleData H G L P W s k d f)
include m

private theorem double_save (many : 2 ≤ (marked G L).card)
    (single : side G L = {C}) (u : ∃ T, IsTauSet C T ∧ IsTransversal (G \ L) T) : False := by
  have pieces : ∀ D ∈ comps L, ∃ U : Finset α,
      U.card + (if D ∈ marked G L then 1 else 0) ≤ tau D ∧ IsTransversal (D ∩ G) U ∧
      (D = C → IsTransversal (G \ L) U) := by
    intro D hd
    by_cases mark : D ∈ marked G L
    · obtain ⟨e,he,ng⟩ := not_subset.mp ((mark_iff hd).mp mark)
      obtain ⟨T,ht,_⟩ := exists_tauSet (E := D.erase e) fun _ h =>
        m.hn _ ((isClosedIn_of_mem_comps hd).1 (mem_of_mem_erase h))
      refine ⟨T,by rw [ite_eq_left mark,ht.2];exact m.cr.component m.hn hd _ he,?_,?_⟩
      · intro j hj
        obtain ⟨jd,jg⟩ := mem_inter.mp hj
        exact ht.1 _ (mem_erase.mpr ⟨fun eq => ng (eq ▸ jg),jd⟩)
      intro eq
      exact ((mem_sdiff.mp mark).2 (single.symm ▸ mem_singleton.mpr eq)).elim
    have eq : D = C := mem_singleton.mp (single ▸ (show D ∈ side G L from by
      by_contra no
      exact mark (mem_sdiff.mpr ⟨hd,no⟩)))
    rw [ite_eq_right mark,eq]
    obtain ⟨T,ht,cov⟩ := u
    exact ⟨T,by rw [ht.2];omega,fun _ he => ht.1 _ (mem_inter.mp he).1,fun _ => cov⟩
  choose! U hu using pieces
  have cc : C ∈ comps L := (mem_filter.mp
    (show C ∈ side G L by rw [single];simp)).1
  have cover : IsTransversal G ((comps L).biUnion U) := by
    intro e he
    have loc : ∃ D ∈ comps L, (e ∩ U D).Nonempty := by
      by_cases el : e ∈ L
      · obtain ⟨D,hd,ed⟩ := mem_biUnion.mp (show e ∈ (comps L).biUnion id by
          rw [biUnion_comps m.hn];exact el)
        exact ⟨D,hd,(hu D hd).2.1 e (mem_inter.mpr ⟨ed,he⟩)⟩
      exact ⟨C,cc,(hu _ cc).2.2 rfl _ (mem_sdiff.mpr ⟨he,el⟩)⟩
    obtain ⟨D,hd,x,hx⟩ := loc
    exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_biUnion.mpr ⟨D,hd,(mem_inter.mp hx).2⟩⟩⟩
  have total := sum_le_sum (s := comps L) (fun D hd => (hu D hd).1)
  have sub : marked G L ⊆ comps L := sdiff_subset
  rw [sum_add_distrib,← tau_eq_sum_comps m.hn,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,smul_eq_mul,mul_one] at total
  have bound := (tau_le_card cover).trans card_biUnion_le
  have := m.gain
  omega

theorem side_bound (c : System α → ℕ)
    (slots : ∀ C ∈ side G L, Slots H C (c C)) :
    (side G L = ∅ → (∑ C ∈ side G L, c C) = 0) ∧
    ((side G L).Nonempty → (∑ C ∈ side G L, c C) <
      s + 3 * (k - (L \ G).card) + d + (G \ L).card) ∧
    ((side G L).card = 1 → 2 ≤ (marked G L).card →
      (∑ C ∈ side G L, c C) + 1 < s + 3 * (k - (L \ G).card) + d + (G \ L).card) := by
  have ss : side G L ⊆ comps L := filter_subset _ _
  have ordinary : ∀ C ∈ side G L, C ⊆ G := fun _ hc => (mem_filter.mp hc).2
  have sub : (side G L).biUnion (links G) ⊆ G \ L :=
    (biUnion_subset_biUnion_of_subset_left (links G) ss).trans (surviving_links G L)
  have strict : (side G L).Nonempty → (∑ C ∈ side G L, c C) <
      s + 3 * (k - (L \ G).card) + d + ((side G L).biUnion (links G)).card := by
    intro ne
    exact (strict_matching m.st.co m.st.ha.edges_nonempty m.st.cr _ c ne
      (fun C hc => ⟨nonempty_of_mem_comps (ss hc),lt_of_le_of_lt (ordinary C hc) m.gh⟩)
      (fun _ hu _ hv => disjoint_verts_of_comps (ss hu) (ss hv))
      (fun _ hc => (slots _ hc).capacity)).trans_le (m.sides _ ss ordinary)
  refine ⟨fun empty => by rw [empty,sum_empty],fun ne => (strict ne).trans_le
    (Nat.add_le_add_left (card_le_card sub) _),?_⟩
  intro one many
  have ne := card_pos.mp (show 0 < (side G L).card by omega)
  have b := strict ne
  have := m.min
  by_contra! fail
  have all := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨C,single⟩ := card_eq_one.mp one
  rw [single,singleton_biUnion] at all
  rw [single,sum_singleton] at fail
  apply m.double_save many single
  have subset : G \ L ⊆ links H C := by
    rw [← all]
    intro e he
    obtain ⟨h,n⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨sdiff_subset_sdiff m.gh.1 (Subset.refl _) h,n⟩
  exact (slots C (by rw [single];simp)).capacity _ subset (by omega)

end JSP621.Score.TripleData
