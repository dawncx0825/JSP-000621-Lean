module
public import JSP621.MarkLeaf
public import JSP621.MarkExpand

/-! Remove the protected leaf edge and any new bases simultaneously.
Only at a negative gap can the leaf edge cost anything. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {K O B L M : System α}
  {F : Finset α} {t : α}

theorem FirstQ.leaf_keep (h : FirstQ M) (cl : ClassQ L) (sm : size L < size M)
    (cr : Critical L) (co : Connected L) (hf : F ∈ L) (ht : t ∈ F) (dt : deg L t = 1)
    (sb : B ⊆ O) (so : O ⊆ K)
    (keep : ∀ a, Valid L L a → a.1 ⊆ B → score L a.1 a.2 ≤ score K a.1 a.2)
    (full : ∀ a, Valid L L a → score L a.1 a.2 = 2 → ¬a.1 ⊆ B → F ∈ a.1)
    (unique : ∀ a, Valid L L a → 0 < score L a.1 a.2 → ¬a.1 ⊆ B →
      ∀ b, Valid L L b → 0 < score L b.1 b.2 → ¬b.1 ⊆ B → ¬ Disjoint a.2 b.2) :
    ∃ Q, Family (O.erase F) K Q ∧ 2 * value unitCost L - amount K Q ≤ 2 := by
  obtain ⟨P,hp,bound,tie,avoid⟩ := h.leaf_max cl sm cr co hf ht dt
  let A := P.filter (fun a => F ∈ a.1)
  let D := P \ A
  let Q := D.filter (fun a => a.1 ⊆ B)
  have ds : D ⊆ P := sdiff_subset
  have qs : Q ⊆ D := filter_subset _ _
  have ps := qs.trans ds
  have good : ∀ a ∈ D, F ∉ a.1 := fun a ha m => (mem_sdiff.mp ha).2
    (mem_filter.mpr ⟨ds ha,m⟩)
  have oq : ∀ a ∈ Q, a.1 ⊆ O := fun _ ha => (mem_filter.mp ha).2.trans sb
  have fam : Family (O.erase F) K Q := by
    refine ⟨fun a ha => ⟨?_,(oq _ ha).trans so,(hp.1.1 _ (ps ha)).2.2⟩,
      fun _ ha _ hb ne => hp.1.2 (ps ha) (ps hb) ne⟩
    exact fun e he => mem_erase.mpr ⟨fun eq => good _ (qs ha) (eq ▸ he),oq _ ha he⟩
  have ca : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨pa,fa⟩ := mem_filter.mp ha
    obtain ⟨pb,fb⟩ := mem_filter.mp hb
    by_contra ne
    exact disjoint_left.mp ((hp.1.1 _ pa).disjoint_base (hp.1.1 _ pb) (hp.1.2 pa pb ne)
      (fun _ he => (cl.1.1.card3 _ he).le)) fa fb
  have la : amount L A ≤ 2 := by
    have le : amount L A ≤ ∑ _a ∈ A, 2 := sum_le_sum (fun _ _ => Nat.sub_le _ _)
    simp only [sum_const,smul_eq_mul] at le
    omega
  have none : 0 ≤ gap L P → amount L A = 0 := by
    intro pos
    have e : A = ∅ := eq_empty_of_forall_notMem fun a ha =>
      avoid pos a (mem_filter.mp ha).1 (mem_filter.mp ha).2
    simp [e,amount,total]
  have bad : ∀ a ∈ D \ Q, ¬ a.1 ⊆ B := fun a ha s =>
    (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,s⟩)
  have de : D \ Q ⊆ D := sdiff_subset
  have sp := de.trans ds
  have cd : (D \ Q).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra ne
    exact unique _ (hp.1.1 _ (sp ha)) (hp.2.1 _ (sp ha)) (bad _ ha)
      _ (hp.1.1 _ (sp hb)) (hp.2.1 _ (sp hb)) (bad _ hb) (hp.1.2 (sp ha) (sp hb) ne)
  have nt : ∀ a ∈ D \ Q, score L a.1 a.2 ≠ 2 :=
    fun _ ha two => good _ (de ha) (full _ (hp.1.1 _ (sp ha)) two (bad _ ha))
  have ld : amount L (D \ Q) ≤ 1 := by
    have le : amount L (D \ Q) ≤ ∑ _a ∈ D \ Q, 1 := by
      refine sum_le_sum (fun a ha => ?_)
      have := nt a ha
      have ub : score L a.1 a.2 ≤ 2 := Nat.sub_le _ _
      omega
    simpa using le.trans (by simpa using cd : (∑ _a ∈ D \ Q, 1) ≤ 1)
  have rigid : gap L P = 2 → amount L (D \ Q) = 0 := by
    intro hi
    have e : D \ Q = ∅ := eq_empty_of_forall_notMem fun a ha => nt _ ha (tie hi _ (sp ha))
    simp [e,amount,total]
  have eq : amount L D + amount L A = amount L P := sum_sdiff (filter_subset _ _)
  have ed : amount L (D \ Q) + amount L Q = amount L D := sum_sdiff qs
  have comp : amount L Q ≤ amount K Q := sum_le_sum fun _ ha =>
    keep _ (hp.1.1 _ (ps ha)) (mem_filter.mp ha).2
  refine ⟨Q,fam,?_⟩
  unfold gap excess at *
  omega

theorem FirstQ.marked_leaf (first : FirstQ M) (d : Markable K O)
    (hf : F ∈ O) (ht : t ∈ F) (dt : deg K t = 1)
    (lim : ∀ e ∈ K \ O, (e ∩ F).card ≤ 1)
    (few : (K \ O).card ≤ 1) (sm : size K + 5 < size M)
    (pool : ∃ V : Finset α, 3 ≤ V.card ∧ Disjoint V (verts K)) :
    ∃ Q, Family (O.erase F) K Q ∧ gap K Q ≤ 2 * (K \ O).card + 2 := by
  rcases (K \ O).eq_empty_or_nonempty with eq|ne
  · have same := Subset.antisymm (sdiff_eq_empty_iff_subset.mp eq) d.sub
    subst O
    obtain ⟨Q,hq,v⟩ := first.leaf_keep d.cl (by omega) d.cr d.co hf ht dt (Subset.refl K)
      (Subset.refl K) (fun _ _ _ => le_rfl) (fun _ va _ no => (no va.1).elim)
      (fun _ va _ no => (no va.1).elim)
    exact ⟨Q,hq,by unfold gap excess;omega⟩
  obtain ⟨V,nv,dis⟩ := pool
  obtain ⟨X,sx,nx⟩ := exists_subset_card_eq nv
  obtain ⟨L,U,m⟩ := d.next nx (dis.mono_left sx) ne
  have step := m.step
  have eq : L = U := Subset.antisymm
    (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))) m.next.sub
  subst U
  obtain ⟨fl,dl,B,sb,keep,full,unique⟩ := m.carry F hf t ht dt lim
  have := m.size_eq
  obtain ⟨Q,hq,v⟩ := first.leaf_keep m.next.cl (by omega) m.next.cr m.next.co fl ht dl
    sb d.sub keep full unique
  have := m.value_eq
  exact ⟨Q,hq,by unfold gap excess;omega⟩
end JSP621.Score
