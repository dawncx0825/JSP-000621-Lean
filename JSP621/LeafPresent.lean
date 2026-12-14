module
public import JSP621.LeafSides

/-! Critical residuals retaining the new leaf edge in the substitution. -/
@[expose] public section
namespace JSP621.Leaf
open E757 PA757 Finset Packing Block Score
variable {α : Type*} [DecidableEq α] {H : System α} {k : Fin 3} {g : ℕ → α}
  {f l : Finset α} {t : α} {i j : ℕ}

/-- The side slots and exact slot-dependent inequality when the
new triple survives the reduction. -/
theorem tab_present_slots (ar : TwoArms H k g f l i j) (hb : edges k g ⊆ H)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (ha : InA H) (hc : Connected H) (cr : Critical H)
    (d : Data (del H (inside g)) f l (g i) (g j) t)
    (hz : ∀ Q, Family H H Q → amount H Q = 0)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core unitCost H C) :
    let M := swap (del H (inside g)) f l (g i) (g j) t
    ∀ K ⊆ M, Critical K → ∀ S ∈ comps K, {t,g i,g j} ∈ S → Core unitCost M S →
    ∃ c : System α → ℕ, (∀ C ∈ (comps K).erase S, Slots H C (c C)) ∧
      (∑ C ∈ (comps K).erase S, c C) ≤ ((H \ edges k g) \ K).card + 1 ∧
      2 * value unitCost K ≤ 4 + 3 * (((H \ edges k g) \ K).card : ℤ) +
        (∑ C ∈ (comps K).erase S, c C : ℕ) := by
  intro M K hk hck S hs ht hcore
  have hn := d.edges_nonempty (fun e he => ha.edges_nonempty e ((del_subset H _) he))
  have hkn : ∀ e ∈ K, e.Nonempty := fun e he => hn e (hk he)
  have hside : ∀ C ∈ comps K, C ∉ ({S} : Finset (System α)) →
      C ⊂ H ∧ verts C ⊆ verts H \ inside g := by
    intro C hC hne
    have hdis := disjoint_verts_of_comps hC hs (fun h => hne (mem_singleton.mpr h))
    have hcg : C ⊆ del H (inside g) := by
      intro e he
      have hm := hk ((isClosedIn_of_mem_comps hC).1 he)
      simp only [M,swap,mem_insert] at hm
      rcases hm with h|h|h|h
      · rw [h] at he
        exact (disjoint_left.mp hdis (mem_verts_of_mem he (mem_insert_self _ _))
          (mem_verts_of_mem ht (by simp))).elim
      · rw [h] at he
        exact (disjoint_left.mp hdis (mem_verts_of_mem he ar.first)
          (mem_verts_of_mem ht (by simp))).elim
      · rw [h] at he
        exact (disjoint_left.mp hdis (mem_verts_of_mem he ar.flip.first)
          (mem_verts_of_mem ht (by simp))).elim
      exact h
    have hsub : C ⊂ H := lt_of_le_of_lt hcg (del_ssubset (interior_support hb)
      ⟨g 3,mem_image_of_mem _ (by decide : 3 ∈ interior)⟩)
    exact ⟨hsub,fun z hz => mem_sdiff.mpr ⟨verts_mono hsub.1 hz,
      disjoint_left.mp (disjoint_verts_del H _) (verts_mono hcg hz)⟩⟩
  obtain ⟨c,hslots,hl,hu⟩ := side_slots ha hc cr hz ih hg k hkn hck {S} 2 (by
    intro C hC hm
    obtain rfl := mem_singleton.mp hm
    obtain ⟨P,hp⟩ := exists_maximizing M C
    have := special_score ar hb d hz hk hC hp.1
    have h := (hcore P hp).1.resolve_right fun h =>
      d.incompatible ((isClosedIn_of_mem_comps hC).1.trans hk) ht h.2.2
    unfold excess at h
    omega) hside
  rw [sdiff_singleton_eq_erase] at hslots hl hu
  rw [card_singleton] at hu
  norm_num only at hu
  exact ⟨c,hslots,hl,by omega⟩

theorem tab_present (ar : TwoArms H k g f l i j) (hb : edges k g ⊆ H)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (ha : InA H) (hc : Connected H) (cr : Critical H)
    (d : Data (del H (inside g)) f l (g i) (g j) t)
    (hd : tau H = tau (del H (inside g)) + 4) (hval : 3 ≤ value unitCost H)
    (hz : ∀ Q, Family H H Q → amount H Q = 0)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core unitCost H C) :
    let M := swap (del H (inside g)) f l (g i) (g j) t
    ∀ K ⊆ M, tau K = tau M → Critical K → {t,g i,g j} ∈ K →
      (∀ S ∈ comps K, {t,g i,g j} ∈ S → Core unitCost M S) → False := by
  intro M K hk ht hck htab hspec
  have hn := d.edges_nonempty (fun e he => ha.edges_nonempty e ((del_subset H _) he))
  have hkn : ∀ e ∈ K, e.Nonempty := fun e he => hn e (hk he)
  obtain ⟨S,hs,hs'⟩ := mem_biUnion.mp (show {t,g i,g j} ∈ (comps K).biUnion id by
    rw [biUnion_comps hkn]
    exact htab)
  obtain ⟨c,_,hl,hu⟩ := tab_present_slots ar hb hg ha hc cr d hz ih K hk hck
    S hs hs' (hspec S hs hs')
  have hp : value unitCost H ≤ value unitCost M := potential ar hg hb ha.edges_nonempty hd d
  have hsub : H \ edges k g ⊆ M := by
    rw [← delete_base ar hb]
    exact subset_insert _ _
  have hj : ((H \ edges k g) \ K).card ≤ (M \ K).card :=
    card_le_card (sdiff_subset_sdiff hsub (Subset.refl _))
  have := card_sdiff_add_card_eq_card hk
  have := card_le_card (verts_mono hk)
  rw [ordinary_value,ordinary_value] at hp
  rw [ordinary_value] at hu hval
  omega

end JSP621.Leaf
