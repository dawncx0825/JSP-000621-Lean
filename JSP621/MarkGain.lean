module
public import JSP621.Marks

/-! Essentiality and the potential of the two inserted demands. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K : System α} {a b : Occ α}
  {f j : Finset α} {u v p q : α}

theorem Replacement.different (s : Replacement H a b f j u v p q) :
    armEdge f u p ≠ armEdge j v q := by
  intro he
  have h : p ∈ armEdge f u p := mem_insert_self _ _
  exact disjoint_left.mp s.disjoint h (he ▸ h)

theorem Replacement.support (s : Replacement H a b f j u v p q) :
    verts (replaceTwo H a b (armEdge f u p) (armEdge j v q)) = verts (exterior H a b) := by
  unfold replaceTwo
  rw [verts_insert,verts_insert]
  exact Subset.antisymm (union_subset s.supportA (union_subset s.supportB (Subset.refl _)))
    (subset_union_right.trans subset_union_right)

theorem Replacement.card (s : Replacement H a b f j u v p q) :
    (replaceTwo H a b (armEdge f u p) (armEdge j v q)).card + 12 = H.card := by
  unfold replaceTwo
  have h := s.different
  rw [card_insert_of_notMem (by simp [h,s.newA]),card_insert_of_notMem s.newB]
  have := s.edges
  omega

theorem Replacement.tau_eq (s : Replacement H a b f j u v p q)
    (_hne : ∀ e ∈ H, e.Nonempty) :
    tau (replaceTwo H a b (armEdge f u p) (armEdge j v q)) = tau (exterior H a b) + 1 := by
  let M := replaceTwo H a b (armEdge f u p) (armEdge j v q)
  obtain ⟨R,hR,hp⟩ := s.availableA p (mem_insert_self _ _)
  have hu : IsTransversal M (insert q R) := by
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact ⟨p,mem_inter.mpr ⟨mem_insert_self _ _,mem_insert_of_mem hp⟩⟩
    rcases mem_insert.mp he with rfl | he
    · exact ⟨q,mem_inter.mpr ⟨mem_insert_self _ _,mem_insert_self _ _⟩⟩
    exact isTransversal_mono (subset_insert _ _) hR.1 _ he
  have hm : ∀ e ∈ M, e.Nonempty := by
    intro e he
    obtain ⟨x,hx⟩ := hu e he
    exact ⟨x,(mem_inter.mp hx).1⟩
  obtain ⟨T,hT,_⟩ := exists_tauSet hm
  have h : IsTransversal (exterior H a b) T :=
    fun e he => hT.1 _ (mem_insert_of_mem (mem_insert_of_mem he))
  have hl : tau (exterior H a b) < T.card := by
    by_contra! hbad
    have hd := s.un T ⟨h,le_antisymm hbad (tau_le_card h)⟩ (hT.1 _ (mem_insert_self _ _))
    obtain ⟨x,hx⟩ := hT.1 _ (mem_insert_of_mem (mem_insert_self (armEdge j v q) _))
    exact disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2
  have := tau_le_card hu
  have := card_insert_le q R
  have := hR.2
  have := hT.2
  change tau M = _
  omega

/-- Both demands survive *every* reduction, even if the old edges are
deleted in an arbitrary order. -/
theorem Replacement.essential (s : Replacement H a b f j u v p q)
    (hne : ∀ e ∈ H, e.Nonempty)
    (hk : K ⊆ replaceTwo H a b (armEdge f u p) (armEdge j v q))
    (ht : tau K = tau (replaceTwo H a b (armEdge f u p) (armEdge j v q))) :
    armEdge f u p ∈ K ∧ armEdge j v q ∈ K := by
  rw [s.tau_eq hne] at ht
  constructor
  · by_contra hn
    obtain ⟨T,hT,hq⟩ := s.availableB q (mem_insert_self _ _)
    have h : IsTransversal K T := by
      intro e he
      rcases mem_insert.mp (hk he) with rfl|hm
      · exact (hn he).elim
      rcases mem_insert.mp hm with rfl|hm
      · exact ⟨q,mem_inter.mpr ⟨mem_insert_self _ _,hq⟩⟩
      exact hT.1 _ hm
    have := tau_le_card h
    have := hT.2
    omega
  by_contra hn
  obtain ⟨T,hT,hp⟩ := s.availableA p (mem_insert_self _ _)
  have h : IsTransversal K T := by
    intro e he
    rcases mem_insert.mp (hk he) with rfl|hm
    · exact ⟨p,mem_inter.mpr ⟨mem_insert_self _ _,hp⟩⟩
    rcases mem_insert.mp hm with rfl|hm
    · exact (hn he).elim
    exact hT.1 _ hm
  have := tau_le_card h
  have := hT.2
  omega

/-- A gain of seven before any extra charges on the two new labels. -/
theorem Replacement.gain_raw (s : Replacement H a b f j u v p q)
    (hne : ∀ e ∈ H, e.Nonempty) (w w' : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (agree : ∀ e ∈ exterior H a b, w' e = w e) :
    value w H + 7 + w f + w j ≤
      value w' (replaceTwo H a b (armEdge f u p) (armEdge j v q)) +
      w' (armEdge f u p) + w' (armEdge j v q) := by
  let G := exterior H a b
  let D := insert f (insert j G)
  have hf : f ∉ insert j G := by
    exact fun hm => (mem_insert.mp hm).elim s.distinct (mem_sdiff.mp s.outsideA).2
  have hj : j ∉ G := (mem_sdiff.mp s.outsideB).2
  have hsub : D ⊆ H := insert_subset (mem_sdiff.mp s.outsideA).1
    (insert_subset (mem_sdiff.mp s.outsideB).1 (del_subset _ _))
  have hc : (H \ D).card = 12 := by
    have h : D.card + 12 = H.card := by
      unfold D
      rw [card_insert_of_notMem hf,card_insert_of_notMem hj]
      have hh : G.card + 14 = H.card := s.edges
      omega
    have := card_sdiff_add_card_eq_card hsub
    omega
  have hl : ∑ _e ∈ H \ D, (2 : ℤ) ≤ ∑ e ∈ H \ D, (w e : ℤ) :=
    sum_le_sum fun e he => by exact_mod_cast hw _ (mem_sdiff.mp he).1
  rw [sum_const,nsmul_eq_mul,hc] at hl
  have hsum := sum_sdiff (f := fun e => (w e : ℤ)) hsub
  have hd : (∑ e ∈ D, (w e : ℤ)) =
      w f + (w j + ∑ e ∈ exterior H a b, (w e : ℤ)) := by
    unfold D
    rw [sum_insert hf,sum_insert hj]
  have ht := s.tau_eq hne
  have hm := s.drop
  have hv := s.vertices
  have he : (∑ e ∈ replaceTwo H a b (armEdge f u p) (armEdge j v q), (w' e : ℤ)) =
      w' (armEdge f u p) + (w' (armEdge j v q) + ∑ e ∈ exterior H a b, (w e : ℤ)) := by
    unfold replaceTwo
    rw [sum_insert (by simp [s.different,s.newA]),sum_insert s.newB]
    congr 2
    exact sum_congr rfl fun e he => by rw [agree _ he]
  unfold value
  rw [s.support,he]
  omega

theorem Replacement.gain (s : Replacement H a b f j u v p q)
    (hne : ∀ e ∈ H, e.Nonempty) (w w' : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (agree : ∀ e ∈ exterior H a b, w' e = w e)
    (ha : w' (armEdge f u p) ≤ w f + 1) (hb : w' (armEdge j v q) ≤ w j + 1) :
    value w H + 5 ≤ value w' (replaceTwo H a b (armEdge f u p) (armEdge j v q)) := by
  have := s.gain_raw hne w w' hw agree
  omega

end JSP621.Score
