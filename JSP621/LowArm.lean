module
public import JSP621.LowBase

/-!
If two links each hit twice we can choose three interior points
covering the block and both links, leaving the exterior minimum free
to cover the third link. A single hit then supplies a fresh arm.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block P3Base
variable {α : Type*} [DecidableEq α] {H B : System α} {x : α}
  {k : Fin 3} {g : ℕ → α} {e f : Finset α}

namespace LowBase

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem double_table : ∀ b : Fin 3,
    ∀ L ∈ (Block.interior.powersetCard 2).powersetCard 2, realizes b L ∅ := by
  decide +kernel

theorem x_in (d : LowBase H B x k g) (he : e ∈ H \ B) : x ∈ e := by
  obtain ⟨he,no⟩ := mem_sdiff.mp he
  rw [d.star] at no
  exact Classical.byContradiction fun n => no (mem_del_of_not_mem he n)

theorem fresh (d : LowBase H B x k g) : x ∉ verts B := by
  exact (mem_sdiff.mp (show x ∈ verts H \ verts B by rw [d.gone];simp)).2

theorem away (d : LowBase H B x k g) (he : e ∈ H \ B) :
    e.erase x ⊆ verts B := by
  intro y hy
  obtain ⟨ne,ye⟩ := mem_erase.mp hy
  by_contra n
  have := mem_sdiff.mpr ⟨mem_verts_of_mem (mem_sdiff.mp he).1 ye,n⟩
  exact ne (mem_singleton.mp (d.gone ▸ this : y ∈ ({x}:Finset α)))

theorem disjoint_off (d : LowBase H B x k g) (he : e ∈ H \ B) (hf : f ∈ H \ B)
    (ne : e ≠ f) : Disjoint (e.erase x) (f.erase x) := by
  have hl := d.hl.linear e (mem_sdiff.mp he).1 f (mem_sdiff.mp hf).1 ne
  exact disjoint_left.mpr fun y ye yf => (mem_erase.mp ye).1 (card_le_one.mp hl _
    (mem_inter.mpr ⟨mem_of_mem_erase ye,mem_of_mem_erase yf⟩) _
    (mem_inter.mpr ⟨d.x_in he,d.x_in hf⟩))

theorem inside_not_x (d : LowBase H B x k g) : x ∉ inside g :=
  fun h => d.fresh (interior_support d.block h)

theorem trace_count (d : LowBase H B x k g) (e : Finset α) :
    (traceOn g e).card = (e ∩ inside g).card := by
  rw [← trace_image,traceOn,card_image_of_injOn
    (d.inj.mono (coe_subset.mpr ((filter_subset _ interior).trans subset_union_right)))]

theorem trace_inj (d : LowBase H B x k g) (he : e ∈ H \ B) (hf : f ∈ H \ B)
    (pos : (traceOn g e).Nonempty) (same : traceOn g e = traceOn g f) : e = f := by
  by_contra ne
  obtain ⟨j,hj⟩ := pos
  have y := d.inside_not_x
  have nx : g j ≠ x := fun eq => y (eq ▸ mem_image_of_mem g (mem_filter.mp hj).1)
  exact disjoint_left.mp (d.disjoint_off he hf ne)
    (mem_erase.mpr ⟨nx,(mem_filter.mp hj).2⟩)
    (mem_erase.mpr ⟨nx,(mem_filter.mp (same ▸ hj : j ∈ traceOn g f)).2⟩)

theorem size2 (d : LowBase H B x k g) (he : e ∈ H \ B) : (e.erase x).card = 2 := by
  rw [card_erase_of_mem (d.x_in he),d.hl.card3 _ (mem_sdiff.mp he).1]

theorem cap (d : LowBase H B x k g) (he : e ∈ H \ B) : (e ∩ inside g).card ≤ 2 := by
  have sub : e ∩ inside g ⊆ e.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨fun eq => d.inside_not_x (eq ▸ (mem_inter.mp hy).2),(mem_inter.mp hy).1⟩
  exact (card_le_card sub).trans (d.size2 he).le

/-- A realization lifts to the host by adjoining the chosen internal
points to a transversal of the exterior. -/
theorem impossible (d : LowBase H B x k g) {L : System ℕ}
    {E : Finset ℕ} (r : realizes k L E) {T : Finset α}
    (tr : IsTransversal (del B (inside g)) T) (given : E.image g ⊆ T)
    (costBound : T.card + cost E ≤ tau (del B (inside g)) + 3)
    (hit : ∀ e ∈ H \ B, (e ∩ T).Nonempty ∨ traceOn g e ∈ L) : False := by
  obtain ⟨R,hr,touch⟩ := r
  obtain ⟨_,rc,ok⟩ := mem_optima.mp hr
  have cov : IsTransversal H (T ∪ R.image g) := by
    intro e he
    by_cases eb : e ∈ B
    · rw [d.rest] at eb
      rcases mem_union.mp eb with h|h
      · exact isTransversal_mono subset_union_left tr _ h
      exact hits_image ok g (given.trans subset_union_left) subset_union_right _ h
    rcases hit e (mem_sdiff.mpr ⟨he,eb⟩) with met|inL
    · exact met.mono (inter_subset_inter (Subset.refl _) subset_union_left)
    obtain ⟨i,hi⟩ := touch _ inL
    obtain ⟨ri,ei⟩ := mem_inter.mp hi
    exact ⟨g i,mem_inter.mpr ⟨(mem_filter.mp ei).2,mem_union_right _ (mem_image_of_mem _ ri)⟩⟩
  have := tau_le_card cov
  have := card_union_le T (R.image g)
  have := card_image_le (s:=R) (f:=g)
  have := d.drop
  have := d.one
  omega

theorem offpoint (d : LowBase H B x k g) (he : e ∈ H \ B) (small : (traceOn g e).card ≤ 1) :
    ∃ y ∈ e, y ∈ verts B \ inside g := by
  have ne : ¬ e.erase x ⊆ e ∩ inside g := by
    intro sub
    have := card_le_card sub
    have := d.size2 he
    have := d.trace_count e
    omega
  obtain ⟨y,hy⟩ := sdiff_nonempty.mpr ne
  obtain ⟨ey,no⟩ := mem_sdiff.mp hy
  exact ⟨y,mem_of_mem_erase ey,mem_sdiff.mpr ⟨d.away he ey,fun iy =>
    no (mem_inter.mpr ⟨mem_of_mem_erase ey,iy⟩)⟩⟩

theorem skip (d : LowBase H B x k g) (he : e ∈ H \ B) (small : (traceOn g e).card ≤ 1)
    {L : System ℕ} (r : realizes k L ∅)
    (rest : ∀ f ∈ H \ B, f ≠ e → traceOn g f ∈ L) : False := by
  obtain ⟨y,ye,yo⟩ := d.offpoint he small
  obtain ⟨T,ht,yt⟩ := d.avail _ yo
  apply d.impossible r ht.1 (by simp) (by rw [ht.2];simp [cost,ends];decide)
  intro f hf
  by_cases eq : f = e
  · exact Or.inl ⟨y,mem_inter.mpr ⟨eq.symm ▸ ye,yt⟩⟩
  exact Or.inr (rest f hf eq)

theorem double_impossible (d : LowBase H B x k g) (he : e ∈ H \ B)
    (zero : (traceOn g e).card = 0)
    (both : ∀ t ∈ (H \ B).erase e, (traceOn g t).card = 2) : False := by
  let W := (H \ B).erase e
  have pos : ∀ t ∈ W, (traceOn g t).Nonempty :=
    fun t ht => card_pos.mp (by rw [both t ht];decide)
  have inj : Set.InjOn (traceOn g) ↑W := fun t ht _ hu =>
    d.trace_inj (mem_of_mem_erase ht) (mem_of_mem_erase hu) (pos t ht)
  have ok : W.image (traceOn g) ∈ (Block.interior.powersetCard 2).powersetCard 2 := by
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro u hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
      exact mem_powersetCard.mpr ⟨filter_subset _ _,both _ ht⟩
    rw [card_image_of_injOn inj,show W = (H \ B).erase e from rfl,card_erase_of_mem he,d.three]
  have r := double_table k _ ok
  exact d.skip he (by omega) r (fun _ hf ne => mem_image_of_mem _ (mem_erase.mpr ⟨ne,hf⟩))

/-- The only remaining configuration is one double trace, one single
trace and one edge with both off-points outside the block. -/
theorem shape (d : LowBase H B x k g) (miss : Missing H B g) :
    ∃ e f j : Finset α, e ≠ f ∧ e ≠ j ∧ f ≠ j ∧ H \ B = {e,f,j} ∧
      (e ∩ inside g).card = 2 ∧ (f ∩ inside g).card = 1 ∧ Disjoint j (inside g) := by
  obtain ⟨j,hj,dis⟩ := miss
  have zero : (traceOn g j).card = 0 := by
    rw [d.trace_count,disjoint_iff_inter_eq_empty.mp dis,card_empty]
  have j0 : (j ∩ inside g).card = 0 := (d.trace_count j).symm.trans zero
  obtain ⟨e,f,ef,ew⟩ := card_eq_two.mp (show ((H \ B).erase j).card = 2 by
    rw [card_erase_of_mem hj,d.three])
  obtain ⟨ej,he⟩ := mem_erase.mp (show e ∈ (H \ B).erase j by rw [ew];simp)
  obtain ⟨fj,hf⟩ := mem_erase.mp (show f ∈ (H \ B).erase j by rw [ew];simp)
  have all := insert_erase hj
  rw [ew] at all
  have cnt := d.contacts
  unfold positions at cnt
  rw [card_sigma,← all,sum_insert (by simp [ej.symm,fj.symm]),sum_pair ef] at cnt
  have sum : (e ∩ inside g).card + (f ∩ inside g).card = 3 := by
    have := d.cap he
    have := d.cap hf
    by_contra bad
    apply d.double_impossible hj zero
    intro t ht
    rw [ew,mem_insert,mem_singleton] at ht
    rw [d.trace_count]
    rcases ht with rfl|rfl <;> omega
  have := d.cap he
  have := d.cap hf
  by_cases e2 : (e ∩ inside g).card = 2
  · refine ⟨e,f,j,ef,ej,fj,?_,e2,by omega,dis⟩
    rw [← all,insert_comm j e, pair_comm j f]
  refine ⟨f,e,j,ef.symm,fj,ej,?_,by omega,by omega,dis⟩
  rw [← all,insert_comm j e,pair_comm j f,insert_comm e f]

end LowBase

set_option maxHeartbeats 550000 in
theorem LowBase.arm (d : LowBase H B x k g) (dx : deg H x = 3)
    (miss : LowBase.Missing H B g) :
    ∃ f j a, P3Arm H (del B (inside g)) f j x a := by
  let G := del B (inside g)
  obtain ⟨e,f,j,ef,ej,fj,shape,dbl,sgl,empty⟩ := d.shape miss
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

end JSP621.Score
