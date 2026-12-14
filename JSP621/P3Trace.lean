module
public import JSP621.P3Base

/-! Transfer the cubic star to the base labels. The trace map is injective
on edges with nonempty trace by linearity. Each such label has base degree
at most two, because an additional incident edge has been deleted.
-/
@[expose] public section
namespace JSP621.Score.P3Base
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H B : System α} {x : α}
  {k : Fin 3} {g : ℕ → α} {e f : Finset α} {i : ℕ}

def traceOn (g : ℕ → α) (e : Finset α) := interior.filter fun i => g i ∈ e

theorem x_in (d : P3Base H B x k g) (he : e ∈ H \ B) : x ∈ e := by
  obtain ⟨he,no⟩ := mem_sdiff.mp he
  rw [d.star] at no
  exact Classical.byContradiction fun n => no (mem_del_of_not_mem he n)

theorem fresh (d : P3Base H B x k g) : x ∉ verts B := by
  exact (mem_sdiff.mp (show x ∈ verts H \ verts B by rw [d.gone];simp)).2

theorem away (d : P3Base H B x k g) (he : e ∈ H \ B) :
    e.erase x ⊆ verts B := by
  intro y hy
  obtain ⟨ne,ye⟩ := mem_erase.mp hy
  by_contra n
  have := mem_sdiff.mpr ⟨mem_verts_of_mem (mem_sdiff.mp he).1 ye,n⟩
  exact ne (mem_singleton.mp (d.gone ▸ this : y ∈ ({x}:Finset α)))

theorem disjoint_off (d : P3Base H B x k g) (he : e ∈ H \ B) (hf : f ∈ H \ B)
    (ne : e ≠ f) : Disjoint (e.erase x) (f.erase x) := by
  have hl := d.adm.1.linear e (mem_sdiff.mp he).1 f (mem_sdiff.mp hf).1 ne
  exact disjoint_left.mpr fun y ye yf => (mem_erase.mp ye).1 (card_le_one.mp hl _
    (mem_inter.mpr ⟨mem_of_mem_erase ye,mem_of_mem_erase yf⟩) _
    (mem_inter.mpr ⟨d.x_in he,d.x_in hf⟩))

theorem inside_not_x (d : P3Base H B x k g) : x ∉ inside g :=
  fun h => d.fresh (interior_support d.block h)

theorem base_degree (d : P3Base H B x k g) (i : ℕ) :
    degree k i ≤ deg B (g i) := by
  have inj := (labels_inj d.inj k).mono
    (coe_subset.mpr (filter_subset (fun e => i ∈ e) (base k)))
  unfold degree
  rw [← card_image_of_injOn inj]
  apply card_le_card
  intro e he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨ha,ia⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨d.block (mem_image_of_mem _ ha),mem_image_of_mem _ ia⟩

theorem eight (d : P3Base H B x k g) : degree k 8 ≤ 3 := by
  have sub : B ⊆ H := by rw [d.star];exact del_subset _ _
  have v := interior_support d.block (mem_image_of_mem g (by decide : 8 ∈ interior))
  exact (d.base_degree 8).trans ((E757.deg_mono sub _).trans (d.subcubic _ (verts_mono sub v)))

theorem trace_image (g : ℕ → α) (e : Finset α) :
    (traceOn g e).image g = e ∩ inside g := by
  ext y
  simp only [traceOn,inside,mem_inter,mem_image,mem_filter]
  constructor
  · rintro ⟨j,⟨hj,e⟩,rfl⟩
    exact ⟨e,j,hj,rfl⟩
  rintro ⟨ye,j,hj,rfl⟩
  exact ⟨j,⟨hj,ye⟩,rfl⟩

theorem trace_count (d : P3Base H B x k g) (e : Finset α) :
    (traceOn g e).card = (e ∩ inside g).card := by
  rw [← trace_image,traceOn,card_image_of_injOn
    (d.inj.mono (coe_subset.mpr ((filter_subset _ interior).trans subset_union_right)))]

theorem trace_inj (d : P3Base H B x k g) (he : e ∈ H \ B) (hf : f ∈ H \ B)
    (pos : (traceOn g e).Nonempty) (same : traceOn g e = traceOn g f) : e = f := by
  by_contra ne
  obtain ⟨j,hj⟩ := pos
  have y := d.inside_not_x
  have nx : g j ≠ x := fun eq => y (eq ▸ mem_image_of_mem g (mem_filter.mp hj).1)
  exact disjoint_left.mp (d.disjoint_off he hf ne)
    (mem_erase.mpr ⟨nx,(mem_filter.mp hj).2⟩)
    (mem_erase.mpr ⟨nx,(mem_filter.mp (same ▸ hj : j ∈ traceOn g f)).2⟩)

theorem size2 (d : P3Base H B x k g) (he : e ∈ H \ B) : (e.erase x).card = 2 := by
  rw [card_erase_of_mem (d.x_in he),d.adm.1.card3 _ (mem_sdiff.mp he).1]

theorem cap (d : P3Base H B x k g) (he : e ∈ H \ B) : (e ∩ inside g).card ≤ 2 := by
  have sub : e ∩ inside g ⊆ e.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨fun eq => d.inside_not_x (eq ▸ (mem_inter.mp hy).2),(mem_inter.mp hy).1⟩
  exact (card_le_card sub).trans (d.size2 he).le

theorem trace_low (d : P3Base H B x k g) (he : e ∈ H \ B)
    (pos : (traceOn g e).Nonempty) : traceOn g e ∈ lowParts k := by
  have eb := mem_sdiff.mp he
  have sub : B ⊆ H.erase e := by
    intro t ht
    exact mem_erase.mpr ⟨fun eq => eb.2 (eq ▸ ht),
      (del_subset H {x}) (d.star ▸ ht)⟩
  have low : traceOn g e ⊆ interior.filter (fun i => degree k i ≤ 2) := by
    intro i hi
    obtain ⟨ii,ie⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨ii,?_⟩
    have := (d.base_degree i).trans (E757.deg_mono sub _)
    have := E757.deg_erase_add_one eb.1 ie
    have := d.subcubic _ (mem_verts_of_mem eb.1 ie)
    omega
  have le := (d.trace_count e).le.trans (d.cap he)
  have := pos.card_pos
  exact mem_union.mpr ((show (traceOn g e).card = 1 ∨ (traceOn g e).card = 2 by omega).imp
    (fun eq => mem_powersetCard.mpr ⟨low,eq⟩) (fun eq => mem_powersetCard.mpr ⟨low,eq⟩))

/-- A realization lifts to the host by adjoining the chosen internal
points to a transversal of the exterior. -/
theorem impossible (d : P3Base H B x k g) {L : System ℕ}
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

theorem offpoint (d : P3Base H B x k g) (he : e ∈ H \ B) (small : (traceOn g e).card ≤ 1) :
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

theorem skip (d : P3Base H B x k g) (he : e ∈ H \ B) (small : (traceOn g e).card ≤ 1)
    {L : System ℕ} (r : realizes k L ∅)
    (rest : ∀ f ∈ H \ B, f ≠ e → traceOn g f ∈ L) : False := by
  obtain ⟨y,ye,yo⟩ := d.offpoint he small
  obtain ⟨T,ht,yt⟩ := d.avail _ yo
  apply d.impossible r ht.1 (by simp) (by rw [ht.2];simp [cost,ends];decide)
  intro f hf
  by_cases eq : f = e
  · exact Or.inl ⟨y,mem_inter.mpr ⟨eq.symm ▸ ye,yt⟩⟩
  exact Or.inr (rest f hf eq)

theorem three_impossible (d : P3Base H B x k g)
    (all : ∀ e ∈ H \ B, (traceOn g e).Nonempty) : False := by
  let L := (H \ B).image (traceOn g)
  have inj : Set.InjOn (traceOn g) ↑(H \ B) := fun e he _ hf => d.trace_inj he hf (all e he)
  have ok : L ∈ (lowParts k).powersetCard 3 := by
    refine mem_powersetCard.mpr ⟨?_,(card_image_of_injOn inj).trans d.three⟩
    intro u hu
    obtain ⟨e,he,rfl⟩ := mem_image.mp hu
    exact d.trace_low he (all e he)
  have single : ∀ i ∈ ends, realizes k L {i} → False := by
    intro i hi r
    obtain ⟨T,ht,it⟩ := d.avail _ (end_support d.block d.inj (mem_image_of_mem _ hi))
    refine d.impossible r ht.1 (by simpa using it) ?_
      (fun e he => Or.inr (mem_image_of_mem _ he))
    rw [ht.2]
    unfold cost
    split <;> omega
  rcases low_three k d.eight L ok with left|right|both|⟨u,hu,one,rest⟩
  · exact single 1 (by decide) left
  · exact single 2 (by decide) right
  · obtain ⟨T,ht,it⟩ := d.avail _ (end_support d.block d.inj
      (mem_image_of_mem g (by decide : 1 ∈ ends)))
    refine d.impossible both (isTransversal_mono (subset_insert (g 2) _) ht.1)
      (by simp [ends,insert_subset_iff,it]) ?_ (fun e he => Or.inr (mem_image_of_mem _ he))
    have := card_insert_le (g 2) T
    have := ht.2
    rw [cost,ite_eq_left rfl]
    omega
  obtain ⟨e,he,rfl⟩ := mem_image.mp hu
  exact d.skip he one.le rest fun f hf ne => mem_erase.mpr
    ⟨fun eq => ne (inj hf he eq),mem_image_of_mem _ hf⟩

theorem double_impossible (d : P3Base H B x k g) (he : e ∈ H \ B)
    (zero : (traceOn g e).card = 0)
    (both : ∀ t ∈ (H \ B).erase e, (traceOn g t).card = 2) : False := by
  let W := (H \ B).erase e
  have pos : ∀ t ∈ W, (traceOn g t).Nonempty :=
    fun t ht => card_pos.mp (by rw [both t ht];decide)
  have inj : Set.InjOn (traceOn g) ↑W := fun t ht _ hu =>
    d.trace_inj (mem_of_mem_erase ht) (mem_of_mem_erase hu) (pos t ht)
  have ok : W.image (traceOn g) ∈ (lowParts k).powersetCard 2 := by
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro u hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
      exact d.trace_low (mem_of_mem_erase ht) (pos t ht)
    rw [card_image_of_injOn inj,show W = (H \ B).erase e from rfl,card_erase_of_mem he,d.three]
  have r := low_double k d.eight _ ok (by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    exact both t ht)
  exact d.skip he (by omega) r (fun _ hf ne => mem_image_of_mem _ (mem_erase.mpr ⟨ne,hf⟩))

/-- The only remaining configuration is one double trace, one single
trace and one edge with both off-points outside the block. -/
theorem shape (d : P3Base H B x k g) :
    ∃ e f j : Finset α, e ≠ f ∧ e ≠ j ∧ f ≠ j ∧ H \ B = {e,f,j} ∧
      (e ∩ inside g).card = 2 ∧ (f ∩ inside g).card = 1 ∧ Disjoint j (inside g) := by
  have missing : ∃ j ∈ H \ B, ¬ (traceOn g j).Nonempty := by
    by_contra! all
    exact d.three_impossible all
  obtain ⟨j,hj,no⟩ := missing
  have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp no)
  have j0 : (j ∩ inside g).card = 0 := (d.trace_count j).symm.trans zero
  have dis := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp j0)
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

end JSP621.Score.P3Base
