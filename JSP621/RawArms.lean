module
public import JSP621.MarkedPair

/-!
Keep the two original extra edges when removing two defective blocks.
Each retains one point of the removed interiors. The exterior hits either
edge at minimum cost, but no minimum transversal can hit both.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K O : System α} {a b : Occ α}
  {f j : Finset α} {u v x y p q : α}

theorem Replacement.raw_card (r : Replacement H a b f j u v p q) :
    (replaceTwo H a b f j).card + 12 = H.card := by
  have hf := (mem_sdiff.mp r.outsideA).2
  have hj := (mem_sdiff.mp r.outsideB).2
  unfold replaceTwo
  rw [card_insert_of_notMem (by simp [r.distinct,hf]),card_insert_of_notMem hj]
  have := r.edges
  omega

theorem Replacement.raw_sub (r : Replacement H a b f j u v p q)
    (_s : Blocked O H a b f j u v x y) (_h3 : ∀ e ∈ H, e.card = 3) :
    replaceTwo H a b f j ⊂ H := by
  refine ⟨insert_subset (mem_sdiff.mp r.outsideA).1
    (insert_subset (mem_sdiff.mp r.outsideB).1 (del_subset _ _)),fun h => ?_⟩
  have := card_le_card h
  have := r.raw_card
  omega

private theorem raw_available {G : System α} (hit : u ∈ f) (hc : f.card = 3)
    (av : ∀ z ∈ armEdge f u p, Available G z) :
    ∃ T, IsTauSet G T ∧ (f ∩ T).Nonempty := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (f.erase u).card by
    rw [card_erase_of_mem hit,hc];decide)
  obtain ⟨T,hT,zt⟩ := av _ (mem_insert_of_mem hz)
  exact ⟨T,hT,z,mem_inter.mpr ⟨(mem_erase.mp hz).2,zt⟩⟩

theorem Replacement.raw_tau (r : Replacement H a b f j u v p q)
    (s : Blocked O H a b f j u v x y) (h3 : ∀ e ∈ H, e.card = 3) :
    tau (replaceTwo H a b f j) = tau (exterior H a b) + 1 := by
  let M := replaceTwo H a b f j
  obtain ⟨R,hR,z,hz⟩ := raw_available s.first.hit (h3 _ (mem_sdiff.mp r.outsideA).1) r.availableA
  have upper : IsTransversal M (insert v R) := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact ⟨z,mem_inter.mpr ⟨(mem_inter.mp hz).1,mem_insert_of_mem (mem_inter.mp hz).2⟩⟩
    rcases mem_insert.mp he with rfl|he
    · exact ⟨v,mem_inter.mpr ⟨s.second.hit,mem_insert_self _ _⟩⟩
    exact isTransversal_mono (subset_insert _ _) hR.1 _ he
  have hm : ∀ e ∈ M, e.Nonempty := fun e he => card_pos.mp
    (by rw [h3 _ ((r.raw_sub s h3).1 he)]; decide)
  obtain ⟨T,hT,_⟩ := exists_tauSet hm
  have h : IsTransversal (exterior H a b) T :=
    fun e he => hT.1 _ (mem_insert_of_mem (mem_insert_of_mem he))
  have lower : tau (exterior H a b) < T.card := by
    by_contra! bad
    have g : IsTransversal (exterior H a b) (T ∩ verts (exterior H a b)) := by
      intro e he
      obtain ⟨w,hw⟩ := h e he
      obtain ⟨we,wt⟩ := mem_inter.mp hw
      exact ⟨w,mem_inter.mpr ⟨we,mem_inter.mpr ⟨wt,mem_verts_of_mem he we⟩⟩⟩
    have sub : T ⊆ verts (exterior H a b) :=
      (eq_of_subset_of_card_le inter_subset_left (bad.trans (tau_le_card g))).symm.subset.trans
        inter_subset_right
    have dis := (disjoint_verts_del H (a.2 ∪ b.2)).mono_left sub
    obtain ⟨w,hw⟩ := hT.1 f (mem_insert_self _ _)
    obtain ⟨wf,wt⟩ := mem_inter.mp hw
    have wu : w ≠ u := fun eq => disjoint_left.mp dis wt (mem_union_left _ (eq ▸ s.first.inside))
    have hd := r.un T ⟨h,le_antisymm bad (tau_le_card h)⟩
      ⟨w,mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨wu,wf⟩),wt⟩⟩
    obtain ⟨k,hk⟩ := hT.1 j (mem_insert_of_mem (mem_insert_self _ _))
    obtain ⟨kj,kt⟩ := mem_inter.mp hk
    have kv : k ≠ v := fun eq => disjoint_left.mp dis kt (mem_union_right _ (eq ▸ s.second.inside))
    exact disjoint_left.mp hd (mem_insert_of_mem (mem_erase.mpr ⟨kv,kj⟩)) kt
  have := tau_le_card upper
  have := card_insert_le v R
  have := hR.2
  have := hT.2
  change tau M = _
  omega

theorem Replacement.raw_essential (r : Replacement H a b f j u v p q)
    (s : Blocked O H a b f j u v x y) (h3 : ∀ e ∈ H, e.card = 3)
    (hk : K ⊆ replaceTwo H a b f j) (ht : tau K = tau (replaceTwo H a b f j)) :
    f ∈ K ∧ j ∈ K := by
  rw [r.raw_tau s h3] at ht
  constructor
  · by_contra hn
    obtain ⟨T,hT,hj⟩ := raw_available s.second.hit (h3 _ (mem_sdiff.mp r.outsideB).1) r.availableB
    have h : IsTransversal K T := by
      intro e he
      rcases mem_insert.mp (hk he) with rfl|hm
      · exact (hn he).elim
      rcases mem_insert.mp hm with rfl|hm
      · exact hj
      exact hT.1 _ hm
    have := tau_le_card h
    have := hT.2
    omega
  by_contra hn
  obtain ⟨T,hT,hf⟩ := raw_available s.first.hit (h3 _ (mem_sdiff.mp r.outsideA).1) r.availableA
  have h : IsTransversal K T := by
    intro e he
    rcases mem_insert.mp (hk he) with rfl|hm
    · exact hf
    rcases mem_insert.mp hm with rfl|hm
    · exact (hn he).elim
    exact hT.1 _ hm
  have := tau_le_card h
  have := hT.2
  omega

theorem Replacement.raw_support (r : Replacement H a b f j u v p q) :
    verts (replaceTwo H a b f j) ⊆ insert u (insert v (verts (exterior H a b))) := by
  unfold replaceTwo
  rw [verts_insert,verts_insert]
  refine union_subset ?_ (union_subset ?_ ((subset_insert ..).trans (subset_insert ..)))
  · intro z hz
    by_cases e : z = u
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert_of_mem (mem_insert_of_mem
      (r.supportA (mem_insert_of_mem (mem_erase.mpr ⟨e,hz⟩))))
  intro z hz
  apply mem_insert_of_mem
  by_cases e : z = v
  · exact mem_insert.mpr (Or.inl e)
  exact mem_insert_of_mem (r.supportB (mem_insert_of_mem (mem_erase.mpr ⟨e,hz⟩)))

theorem Replacement.raw_gain (r : Replacement H a b f j u v p q)
    (s : Blocked O H a b f j u v x y) (h3 : ∀ e ∈ H, e.card = 3) :
    value unitCost H + 3 ≤ value unitCost (replaceTwo H a b f j) := by
  rw [ordinary_value,ordinary_value]
  have := card_le_card r.raw_support
  have := card_insert_le u (insert v (verts (exterior H a b)))
  have := card_insert_le v (verts (exterior H a b))
  have := r.vertices
  have := r.raw_card
  have := r.raw_tau s h3
  have := r.drop
  omega

end JSP621.Score
