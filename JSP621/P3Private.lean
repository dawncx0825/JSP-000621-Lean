module
public import JSP621.P3Finish

/-! One crossing and one private link on each side. On the chosen side
the far endpoint of the crossing becomes a leaf. No old label or edge
is changed, so the same obstruction as in the connected case applies.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H K A C : System α} {x : α} {c : System α → ℕ}

private theorem P3Two.partner (two : P3Two H K) (hc : C ∈ comps K) :
    ∃ A, C ≠ A ∧ comps K = {C,A} := by
  obtain ⟨A,B,ab,all,_⟩ := two
  rw [all,mem_insert,mem_singleton] at hc
  rcases hc with rfl|rfl
  · exact ⟨B,ab,all⟩
  exact ⟨A,ab.symm,all.trans (pair_comm ..)⟩

private theorem P3Cut.private_arm (d : P3Cut H x (del H {x}) c) (h : FirstQ H)
    (_hx : x ∈ verts H) (dx : deg H x = 3) (two : P3Two H (del H {x}))
    (hc : C ∈ comps (del H {x})) (vc : value unitCost C = 1)
    (cnt : (incidences H C).card = 3)
    (private_link : ∃ e ∈ H, x ∈ e ∧ (e ∩ verts C).card = 2) :
    ∃ f j a, P3Arm H C f j x a := by
  let K := del H {x}
  have kn : ∀ e ∈ K, e.Nonempty := (h.cl.1.mono (del_subset H _)).edges_nonempty
  obtain ⟨A,ca,all⟩ := two.partner hc
  have ha : A ∈ comps K := by rw [all];simp
  have full : C ∪ A = K := by
    have u := biUnion_comps kn
    rw [all,biUnion_insert,singleton_biUnion] at u
    exact u
  have vv : verts K = verts C ∪ verts A := by rw [← full,verts_union]
  have cs : C ⊆ K := (isClosedIn_of_mem_comps hc).1
  have xc : x ∉ verts C := fun p =>
    disjoint_left.mp (disjoint_verts_del H _) (verts_mono cs p) (mem_singleton_self _)
  have star : (H \ K).card = 3 := by
    have : H.card = K.card + deg H x := card_eq_card_del_add_deg H x
    unfold K at this
    rw [card_sdiff_of_subset (del_subset H {x})];omega
  have center : ∀ e ∈ H \ K, x ∈ e := by
    intro e he
    obtain ⟨eh,no⟩ := mem_sdiff.mp he
    exact Classical.byContradiction (fun n => no (mem_del_of_not_mem eh n))
  have off : ∀ e ∈ H \ K, (e.erase x).card = 2 ∧ e.erase x ⊆ verts C ∪ verts A := by
    intro e he
    have eh := (mem_sdiff.mp he).1
    refine ⟨by rw [card_erase_of_mem (center e he),h.cl.1.1.card3 e eh],?_⟩
    rw [← vv]
    intro y hy
    obtain ⟨ne,ye⟩ := mem_erase.mp hy
    by_contra bad
    have yh := mem_sdiff.mpr ⟨mem_verts_of_mem eh ye,bad⟩
    exact ne (mem_singleton.mp (d.lost ▸ yh : y ∈ ({x}:Finset α)))
  have pcount : ∑ e ∈ H \ K, (e ∩ verts C).card = 3 := by
    have eq : incidences H C = positions (H \ K) (verts C) :=
      Subset.antisymm (component_positions hc) (fun p hp => mem_sigma.mpr
        ⟨sdiff_subset_sdiff (Subset.refl H) cs (mem_sigma.mp hp).1,(mem_sigma.mp hp).2⟩)
    rwa [eq,positions,card_sigma] at cnt
  obtain ⟨j,jh,xj,dbl⟩ := private_link
  have hj : j ∈ H \ K := mem_sdiff.mpr ⟨jh,fun jk =>
    disjoint_left.mp (mem_filter.mp jk).2 xj (mem_singleton_self _)⟩
  obtain ⟨e,f,ef,pair⟩ := card_eq_two.mp (show ((H \ K).erase j).card = 2 by
    rw [card_erase_of_mem hj,star])
  have split : ∃ f e, f ≠ j ∧ H \ K = {j,f,e} ∧ (f ∩ verts C).card = 1 ∧
      Disjoint e (verts C) := by
    obtain ⟨ej,_⟩ := mem_erase.mp (show e ∈ (H \ K).erase j by rw [pair];simp)
    obtain ⟨fj,_⟩ := mem_erase.mp (show f ∈ (H \ K).erase j by rw [pair];simp)
    have shape := insert_erase hj
    rw [pair] at shape
    rw [← shape,sum_insert (by simp [ej.symm,fj.symm]),sum_pair ef] at pcount
    by_cases one : (e ∩ verts C).card = 1
    · exact ⟨e,f,ej,shape.symm,one,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩
    exact ⟨f,e,fj,by rw [← shape,pair_comm e f],by omega,
      disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩
  obtain ⟨f,e,fj,shape,sgl,empty⟩ := split
  have hf : f ∈ H \ K := by rw [shape];simp
  have he : e ∈ H \ K := by rw [shape];simp
  have jo : j.erase x ⊆ verts C := by
    have eq : j ∩ verts C = j.erase x := by
      refine eq_of_subset_of_card_le ?_ (by rw [dbl,(off _ hj).1])
      intro y hy
      exact mem_erase.mpr ⟨fun eq => xc (eq ▸ (mem_inter.mp hy).2),(mem_inter.mp hy).1⟩
    rw [← eq]
    exact inter_subset_right
  obtain ⟨a,ap⟩ := sdiff_nonempty.mpr (show ¬ f.erase x ⊆ f ∩ verts C from fun sub => by
    have := card_le_card sub; have := (off _ hf).1;omega)
  obtain ⟨ax,ac⟩ := mem_sdiff.mp ap
  have af := mem_of_mem_erase ax
  have no : a ∉ verts C := fun av => ac (mem_inter.mpr ⟨af,av⟩)
  have aj : a ∉ j := fun h => no (jo (mem_erase.mpr ⟨(mem_erase.mp ax).1,h⟩))
  have fo : f.erase x ⊆ insert a (verts C) := by
    have eq : insert a (f ∩ verts C) = f.erase x := by
      refine eq_of_subset_of_card_le (insert_subset ax ?_) ?_
      · intro y hy
        exact mem_erase.mpr ⟨fun eq => xc (eq ▸ (mem_inter.mp hy).2),(mem_inter.mp hy).1⟩
      rw [card_insert_of_notMem ac,sgl,(off _ hf).1]
    rw [← eq]
    exact insert_subset_insert _ inter_subset_right
  have cc := d.critical.component kn hc
  have cn : ∀ g ∈ C, g.Nonempty := fun g hg => kn _ (cs hg)
  have hit : ∀ g : Finset α, 0 < (g ∩ verts C).card →
      ∃ T, IsTauSet C T ∧ (g ∩ T).Nonempty := by
    intro g hg
    obtain ⟨w,hw⟩ := card_pos.mp hg
    obtain ⟨T,ht,wt⟩ := cc.available cn (mem_inter.mp hw).2
    exact ⟨T,ht,w,mem_inter.mpr ⟨(mem_inter.mp hw).1,wt⟩⟩
  refine ⟨f,j,a,cs.trans (del_subset H _),component_connected kn hc,vc,(mem_sdiff.mp hf).1,
    jh,xc,no,center _ hf,xj,af,aj,dx,?_,hit f (by omega),hit j (by omega),?_,?_⟩
  · intro y hy
    by_cases eq : y = x
    · exact mem_insert.mpr (Or.inl eq)
    apply mem_insert_of_mem
    exact (mem_union.mp hy).elim (fun yf => fo (mem_erase.mpr ⟨eq,yf⟩))
      (fun yj => mem_insert_of_mem (jo (mem_erase.mpr ⟨eq,yj⟩)))
  · intro T ht ft
    by_contra bad
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (e.erase x).card by rw [(off _ he).1];decide)
    have we := mem_of_mem_erase hw
    have wa := (mem_union.mp ((off _ he).2 hw)).resolve_left (disjoint_left.mp empty we)
    obtain ⟨U,hu,wu⟩ := (d.critical.component kn ha).available
      (fun _ hm => kn _ ((isClosedIn_of_mem_comps ha).1 hm)) wa
    have tr : IsTransversal H (T ∪ U) := by
      intro l lh
      by_cases lk : l ∈ K
      · rw [← full] at lk
        exact (mem_union.mp lk).elim (isTransversal_mono subset_union_left ht.1 _)
          (isTransversal_mono subset_union_right hu.1 _)
      have gone : l ∈ H \ K := mem_sdiff.mpr ⟨lh,lk⟩
      rw [shape,mem_insert,mem_insert,mem_singleton] at gone
      rcases gone with rfl|rfl|rfl
      · exact (not_disjoint_iff_nonempty_inter.mp bad).mono
          (inter_subset_inter (Subset.refl _) subset_union_left)
      · exact ft.mono (inter_subset_inter (Subset.refl _) subset_union_left)
      exact ⟨w,mem_inter.mpr ⟨we,mem_union_right _ wu⟩⟩
    have tk := tau_eq_sum_comps kn
    rw [all,sum_pair ca] at tk
    have drop : tau H = tau K + 1 := d.drop
    have := ht.2
    have := hu.2
    have := card_union_le T U
    have := tau_le_card tr
    omega
  have emptyPos : positions (H \ insert f (insert j C)) (verts C) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hl,hw⟩ := mem_sigma.mp hp
    obtain ⟨lh,no⟩ := mem_sdiff.mp hl
    obtain ⟨wl,wc⟩ := mem_inter.mp hw
    by_cases lk : p.1 ∈ K
    · have lc := (isClosedIn_of_mem_comps hc).2 _ lk (not_disjoint_iff.mpr ⟨_,wl,wc⟩)
      exact no (mem_insert_of_mem (mem_insert_of_mem lc))
    have gone : p.1 ∈ H \ K := mem_sdiff.mpr ⟨lh,lk⟩
    rw [shape,mem_insert,mem_insert,mem_singleton] at gone
    rcases gone with j'|f'|e'
    · exact no (mem_insert_of_mem (mem_insert.mpr (Or.inl j')))
    · exact no (mem_insert.mpr (Or.inl f'))
    exact disjoint_left.mp empty (e' ▸ wl) wc
  rw [emptyPos,card_empty]
  decide

theorem FirstQ.p3_no_one (h : FirstQ H) (z : Blank H) (eq : value unitCost H = 3)
    (hx : x ∈ verts H) (dx : deg H x = 3) (low : NearLow H x)
    (two : P3Two H (del H {x})) (hc : C ∈ comps (del H {x}))
    (vc : value unitCost C = 1) (cnt : (incidences H C).card = 3)
    (private_link : ∃ e ∈ H, x ∈ e ∧ (e ∩ verts C).card = 2) : False := by
  obtain ⟨_,d,_⟩ := h.p3_clean z eq hx dx low
  obtain ⟨_,_,_,arm⟩ := d.private_arm h hx dx two hc vc cnt private_link
  exact arm.impossible h (h.three_contacts z)

end JSP621.Score
