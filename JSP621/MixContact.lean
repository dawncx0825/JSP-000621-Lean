module
public import JSP621.MixData

/-! A component containing the new edge must meet a lost edge.
Otherwise two independent minimum covers could be combined to hit
both prescribed points. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K G L C : System α} {a b : Occ α}
  {P Q : Finset (Occ α)} {D : Occ α → Finset (Position α)} {f T : Finset α}
  {x w : α}

private theorem cover_swap {V : Finset α} (cut : ∀ e ∈ G, e ⊆ V ∨ Disjoint e V)
    (av : Available G x) (aw : Available G w) (nx : x ∉ V) (hw : w ∈ V) :
    ∃ R, IsTauSet G R ∧ x ∈ R ∧ w ∈ R := by
  obtain ⟨U,hu,hx⟩ := av
  obtain ⟨S,hs,hwS⟩ := aw
  have exchange : ∀ A B, IsTauSet G A → IsTauSet G B →
      IsTransversal G ((A \ V) ∪ (B ∩ V)) := by
    intro A B a b e he
    rcases cut _ he with sub|dis
    · obtain ⟨z,hz⟩ := b.1 _ he
      obtain ⟨ze,zb⟩ := mem_inter.mp hz
      exact ⟨z,mem_inter.mpr ⟨ze,mem_union_right _ (mem_inter.mpr ⟨zb,sub ze⟩)⟩⟩
    obtain ⟨z,hz⟩ := a.1 _ he
    obtain ⟨ze,za⟩ := mem_inter.mp hz
    exact ⟨z,mem_inter.mpr ⟨ze,mem_union_left _ (mem_sdiff.mpr ⟨za,disjoint_left.mp dis ze⟩)⟩⟩
  have hit := exchange U S hu hs
  refine ⟨_,⟨hit,le_antisymm ?_ (tau_le_card hit)⟩,mem_union_left _ (mem_sdiff.mpr ⟨hx,nx⟩),
    mem_union_right _ (mem_inter.mpr ⟨hwS,hw⟩)⟩
  have h₁ := (tau_le_card (exchange S U hs hu)).trans (card_union_le _ _)
  have h₂ := card_sdiff_add_card_inter U V
  have h₃ := card_sdiff_add_card_inter S V
  have h₄ := hu.2
  have h₅ := hs.2
  exact (card_union_le _ _).trans (by omega)

theorem mix_contact (av : Available G x) (aw : Available G w) (nx : x ∉ verts L)
    (hw : w ∈ T) (sub : L ⊆ insert T G) (cost : tau G ≤ tau L)
    (hc : C ∈ comps L) (tc : T ∈ C) :
    1 ≤ (positions (G \ L) (verts C)).card := by
  by_contra! low
  have cut : ∀ e ∈ G, e ⊆ verts C ∨ Disjoint e (verts C) := by
    intro e he
    by_cases h : Disjoint e (verts C)
    · exact Or.inr h
    have el : e ∈ L := by
      by_contra no
      obtain ⟨z,hz,hv⟩ := not_disjoint_iff.mp h
      have hi : (⟨e,z⟩ : Position α) ∈ positions (G \ L) (verts C) :=
        mem_sigma.mpr ⟨mem_sdiff.mpr ⟨he,no⟩,mem_inter.mpr ⟨hz,hv⟩⟩
      exact low.not_ge (card_pos.mpr ⟨_,hi⟩)
    exact Or.inl (fun _ hm => mem_verts_of_mem ((isClosedIn_of_mem_comps hc).2 e el h) hm)
  obtain ⟨R,hr,hx,hwR⟩ := cover_swap cut av aw
    (fun h => nx (verts_mono (isClosedIn_of_mem_comps hc).1 h)) (mem_verts_of_mem tc hw)
  have hit : IsTransversal L (R.erase x) := by
    intro e he
    have ht : (e ∩ R).Nonempty := by
      rcases mem_insert.mp (sub he) with rfl | eg
      · exact ⟨w,mem_inter.mpr ⟨hw,hwR⟩⟩
      exact hr.1 e eg
    obtain ⟨z,hz⟩ := ht
    obtain ⟨ze,zr⟩ := mem_inter.mp hz
    exact ⟨z,mem_inter.mpr ⟨ze,mem_erase.mpr
      ⟨fun h => nx (mem_verts_of_mem he (h ▸ ze)),zr⟩⟩⟩
  exact (card_erase_lt_of_mem hx).not_ge (hr.2.le.trans (cost.trans (tau_le_card hit)))

theorem MixedEnds.end_available (m : MixedEnds H K a b f P Q D)
    (hw : w ∈ verts b.1 \ b.2) : Available (del K b.2) w := by
  have st := m.h.st.restrict_step m.h.cut.strict m.h.cr m.h.cut.co m.h.chosen
  have hpos : Nonnegative unitCost K K := (nonnegative_iff st.hp).mpr (by
    change 0 ≤ gap K Q
    rw [m.h.eqK];decide)
  obtain ⟨_,hb,k,g,hg,hE,hI⟩ := m.h.chosen.1.1 _ m.hb
  have hs := m.full
  rw [hE,hI] at hs hw
  rw [hE] at hb
  change 2 - (contacts K k g).card = 2 at hs
  rw [hI]
  exact scored_exterior_available unitCost (fun _ _ => le_rfl) st.co st.ha.edges_nonempty
    st.cr (fun _ he => (st.ha.1.card3 _ he).le) st.ih hpos hg hb hb (by omega) _
    (sdiff_subset_sdiff (verts_mono hb) (Subset.refl _) hw)

end JSP621.Score
