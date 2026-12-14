module
public import JSP621.P3Trace

/-!
The new leaf can be the original point of the single trace. This keeps
the two edges in the old ambient family and requires no fresh vertex.
The same construction works across the two sides with one crossing.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H B G K C : System α} {x a : α}
  {k : Fin 3} {g : ℕ → α} {e f j : Finset α}

structure P3Arm (H G : System α) (f j : Finset α) (x a : α) : Prop where
  sub : G ⊆ H
  co : Connected G
  val : value unitCost G = 1
  first : f ∈ H
  second : j ∈ H
  fresh : x ∉ verts G
  newLeaf : a ∉ verts G
  xf : x ∈ f
  xj : x ∈ j
  af : a ∈ f
  aj : a ∉ j
  dx : deg H x = 3
  support : f ∪ j ⊆ insert x (insert a (verts G))
  hitF : ∃ T, IsTauSet G T ∧ (f ∩ T).Nonempty
  hitJ : ∃ T, IsTauSet G T ∧ (j ∩ T).Nonempty
  conflict : ∀ T, IsTauSet G T → (f ∩ T).Nonempty → Disjoint j T
  budget : (positions (H \ insert f (insert j G)) (verts G)).card ≤ 2

set_option maxHeartbeats 550000 in
theorem P3Base.arm (d : P3Base H B x k g) (dx : deg H x = 3) :
    ∃ f j a, P3Arm H (del B (inside g)) f j x a := by
  let G := del B (inside g)
  obtain ⟨e,f,j,ef,ej,fj,shape,dbl,sgl,empty⟩ := d.shape
  have he : e ∈ H \ B := by rw [shape];simp
  have hf : f ∈ H \ B := by rw [shape];simp
  have hj : j ∈ H \ B := by rw [shape];simp
  have gh : G ⊆ H := (del_subset B _).trans (by rw [d.star];exact del_subset _ _)
  have xg : x ∉ verts G := fun h => d.fresh (verts_mono (del_subset B _) h)
  have dg : Disjoint (verts G) (inside g) := disjoint_verts_del B _
  obtain ⟨a,fa⟩ := card_eq_one.mp sgl
  obtain ⟨af,ai⟩ := mem_inter.mp (show a ∈ f ∩ inside g by rw [fa];simp)
  have ag : a ∉ verts G := fun h => disjoint_left.mp dg h ai
  have jg : j.erase x ⊆ verts G := fun y hy => d.outside.symm ▸ mem_sdiff.mpr
    ⟨d.away hj hy,disjoint_left.mp empty (mem_of_mem_erase hy)⟩
  have eg : e ∩ inside g = e.erase x := by
    refine eq_of_subset_of_card_le ?_ (by rw [dbl,d.size2 he])
    intro y hy
    exact mem_erase.mpr ⟨fun eq => d.inside_not_x (eq ▸ (mem_inter.mp hy).2),(mem_inter.mp hy).1⟩
  have off : Disjoint e (verts G) := by
    apply disjoint_left.mpr
    intro t te tg
    have ne : t ≠ x := fun eq => xg (eq ▸ tg)
    exact disjoint_left.mp dg tg (mem_inter.mp (eg.symm ▸ mem_erase.mpr ⟨ne,te⟩ : t ∈ e ∩ inside g)).2
  have mx : ∀ l, l ∈ H \ insert f (insert j G) → l ∈ edges k g ∨ l = e := by
    intro l hl
    obtain ⟨lh,no⟩ := mem_sdiff.mp hl
    by_cases lb : l ∈ B
    · rw [d.rest] at lb
      exact Or.inl ((mem_union.mp lb).resolve_left (fun h =>
        no (mem_insert_of_mem (mem_insert_of_mem h))))
    have hm : l ∈ H \ B := mem_sdiff.mpr ⟨lh,lb⟩
    rw [shape,mem_insert,mem_insert,mem_singleton] at hm
    exact Or.inr (hm.resolve_right (fun h => no (mem_insert.mpr (h.imp_right (fun h => mem_insert.mpr (Or.inl h))))))
  refine ⟨f,j,a,gh,d.connected,d.value1,(mem_sdiff.mp hf).1,(mem_sdiff.mp hj).1,
    xg,ag,d.x_in hf,d.x_in hj,af,disjoint_right.mp empty ai,dx,?_,?_,?_,?_,?_⟩
  · intro y hy
    by_cases nx : y = x
    · exact mem_insert.mpr (Or.inl nx)
    apply mem_insert_of_mem
    by_cases na : y = a
    · exact mem_insert.mpr (Or.inl na)
    apply mem_insert_of_mem
    rcases mem_union.mp hy with yf|yj
    · rw [d.outside]
      exact mem_sdiff.mpr ⟨d.away hf (mem_erase.mpr ⟨nx,yf⟩),fun yi =>
        na (mem_singleton.mp (fa ▸ mem_inter.mpr ⟨yf,yi⟩))⟩
    exact jg (mem_erase.mpr ⟨nx,yj⟩)
  · obtain ⟨w,wf,wo⟩ := d.offpoint hf ((d.trace_count f).trans sgl).le
    obtain ⟨T,ht,wt⟩ := d.avail w wo
    exact ⟨T,ht,w,mem_inter.mpr ⟨wf,wt⟩⟩
  · obtain ⟨w,wj⟩ := card_pos.mp (show 0 < (j.erase x).card by rw [d.size2 hj];decide)
    obtain ⟨T,ht,wt⟩ := d.avail w (d.outside ▸ jg wj)
    exact ⟨T,ht,w,mem_inter.mpr ⟨mem_of_mem_erase wj,wt⟩⟩
  · intro T ht ft
    by_contra fail
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (e ∩ inside g).card by omega)
    obtain ⟨R,_,rc,br,cover⟩ := prescribe k g (mem_inter.mp hb).2
    have tr : IsTransversal H (T ∪ R) := by
      intro l hl
      by_cases lb : l ∈ B
      · rw [d.rest] at lb
        exact (mem_union.mp lb).elim
          (isTransversal_mono subset_union_left ht.1 _) (isTransversal_mono subset_union_right cover _)
      have hm : l ∈ H \ B := mem_sdiff.mpr ⟨hl,lb⟩
      rw [shape,mem_insert,mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl|rfl
      · exact ⟨b,mem_inter.mpr ⟨(mem_inter.mp hb).1,mem_union_right _ br⟩⟩
      · exact ft.mono (inter_subset_inter (Subset.refl _) subset_union_left)
      exact (not_disjoint_iff_nonempty_inter.mp fail).mono
        (inter_subset_inter (Subset.refl _) subset_union_left)
    have := tau_le_card tr
    have := card_union_le T R
    have := ht.2
    have := d.one
    have := d.drop
    omega
  refine le_trans (card_le_card ?_) (base_positions d.inj (Subset.refl G) k)
  intro p hp
  obtain ⟨hl,hv⟩ := mem_sigma.mp hp
  rcases mx _ hl with h|h
  · exact mem_sigma.mpr ⟨h,hv⟩
  exact (disjoint_left.mp off (h ▸ (mem_inter.mp hv).1) (mem_inter.mp hv).2).elim

namespace P3Arm

theorem ne (d : P3Arm H G f j x a) : f ≠ j := fun h => d.aj (h ▸ d.af)

theorem subH (d : P3Arm H G f j x a) : insert f (insert j G) ⊆ H :=
  insert_subset d.first (insert_subset d.second d.sub)

theorem nf (d : P3Arm H G f j x a) : f ∉ G :=
  fun h => d.fresh (mem_verts_of_mem h d.xf)

theorem nj (d : P3Arm H G f j x a) : j ∉ G :=
  fun h => d.fresh (mem_verts_of_mem h d.xj)

theorem drop (d : P3Arm H G f j x a) : tau (insert f (insert j G)) = tau G + 1 := by
  obtain ⟨R,hR,fr⟩ := d.hitF
  have tr : IsTransversal (insert f (insert j G)) (insert x R) := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact ⟨x,mem_inter.mpr ⟨d.xf,mem_insert_self _ _⟩⟩
    rcases mem_insert.mp he with rfl|he
    · exact ⟨x,mem_inter.mpr ⟨d.xj,mem_insert_self _ _⟩⟩
    exact isTransversal_mono (subset_insert ..) hR.1 _ he
  have hn : ∀ e ∈ insert f (insert j G), e.Nonempty :=
    fun e he => (tr e he).mono inter_subset_left
  obtain ⟨T,hT,_⟩ := exists_tauSet hn
  have lo : tau G < T.card := by
    by_contra! bad
    have tg : IsTransversal G T := fun e he =>
      hT.1 _ (mem_insert_of_mem (mem_insert_of_mem he))
    exact not_disjoint_iff_nonempty_inter.mpr
      (hT.1 j (mem_insert_of_mem (mem_insert_self _ _)))
      (d.conflict _ ⟨tg,le_antisymm bad (tau_le_card tg)⟩ (hT.1 f (mem_insert_self _ _)))
  have := tau_le_card tr
  have := hT.2
  have := hR.2
  have := card_insert_le x R
  omega

theorem keep (d : P3Arm H G f j x a) (s : K ⊆ insert f (insert j G))
    (t : tau K = tau (insert f (insert j G))) : f ∈ K ∧ j ∈ K := by
  rw [d.drop] at t
  constructor
  · by_contra no
    obtain ⟨T,ht,jt⟩ := d.hitJ
    have tr : IsTransversal K T := by
      intro e he
      have hm := (mem_insert.mp (s he)).resolve_left (fun eq => no (eq ▸ he))
      rcases mem_insert.mp hm with rfl|hm
      · exact jt
      exact ht.1 _ hm
    have := tau_le_card tr
    have := ht.2
    omega
  by_contra no
  obtain ⟨T,ht,ft⟩ := d.hitF
  have tr : IsTransversal K T := by
    intro e he
    rcases mem_insert.mp (s he) with rfl|hm
    · exact ft
    exact ht.1 _ ((mem_insert.mp hm).resolve_left (fun eq => no (eq ▸ he)))
  have := tau_le_card tr
  have := ht.2
  omega

theorem value_two (d : P3Arm H G f j x a) :
    2 ≤ value unitCost (insert f (insert j G)) := by
  have sub : verts (insert f (insert j G)) ⊆ insert x (insert a (verts G)) := by
    rw [verts_insert,verts_insert,← union_assoc]
    exact union_subset d.support ((subset_insert ..).trans (subset_insert ..))
  have := card_le_card sub
  have := card_insert_le x (insert a (verts G))
  have := card_insert_le a (verts G)
  have := d.val
  rw [ordinary_value] at this ⊢
  rw [d.drop,card_insert_of_notMem (by simp [d.ne,d.nf]),card_insert_of_notMem d.nj]
  omega

end P3Arm
end JSP621.Score
