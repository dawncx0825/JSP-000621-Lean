module
public import JSP621.LowArm
public import JSP621.CubicExceptions

/-! Transfer of all three nonempty star traces to the finite cubic
classification. Linearity supplies the exclusions used in the list. -/
@[expose] public section
namespace JSP621.Score.LowBase
open E757 PA757 Finset Packing Block P3Base
variable {α : Type*} [DecidableEq α] {N B : System α} {x : α}
  {k : Fin 3} {g : ℕ → α} {e f : Finset α}

def traces (N B : System α) (g : ℕ → α) := (N \ B).image (traceOn g)

theorem all_traces (miss : ¬ Missing N B g) (he : e ∈ N \ B) :
    (traceOn g e).Nonempty := by
  obtain ⟨y,ye,yi⟩ := not_disjoint_iff.mp (fun dis => miss ⟨e,he,dis⟩)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp yi
  exact ⟨i,mem_filter.mpr ⟨hi,ye⟩⟩

theorem trace_part (d : LowBase N B x k g) (he : e ∈ N \ B)
    (pos : (traceOn g e).Nonempty) : traceOn g e ∈ parts k := by
  have le := (d.trace_count e).le.trans (d.cap he)
  have := pos.card_pos
  have low : traceOn g e ⊆ Block.interior := filter_subset _ _
  refine mem_filter.mpr ⟨mem_union.mpr ((show (traceOn g e).card = 1 ∨
    (traceOn g e).card = 2 by omega).imp (fun eq => mem_powersetCard.mpr ⟨low,eq⟩)
    (fun eq => mem_powersetCard.mpr ⟨low,eq⟩)),?_⟩
  intro r hr
  have rb := d.block (mem_image_of_mem (image g) hr)
  have sub : B ⊆ N := by rw [d.star];exact del_subset _ _
  have once := d.hl.linear e (mem_sdiff.mp he).1 _ (sub rb) (fun eq =>
    (mem_sdiff.mp he).2 (eq.symm ▸ rb))
  apply card_le_one_iff.mpr
  intro i j hi hj
  obtain ⟨hi,ir⟩ := mem_inter.mp hi
  obtain ⟨hj,jr⟩ := mem_inter.mp hj
  exact d.inj (label_mem hr ir) (label_mem hr jr) (card_le_one_iff.mp once
    (mem_inter.mpr ⟨(mem_filter.mp hi).2,mem_image_of_mem _ ir⟩)
    (mem_inter.mpr ⟨(mem_filter.mp hj).2,mem_image_of_mem _ jr⟩))

theorem classification (d : LowBase N B x k g) (miss : ¬ Missing N B g) :
    traces N B g ∈ sixHits k ∨ traces N B g ∈ threeHits k := by
  let L := traces N B g
  have inj : Set.InjOn (traceOn g) ↑(N \ B) := fun e he _ hf =>
    d.trace_inj he hf (all_traces miss he)
  have sep : (L : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro u hu w hw ne
    obtain ⟨e,he,rfl⟩ := mem_image.mp hu
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hw
    have dis := d.disjoint_off he hf (fun eq => ne (eq ▸ rfl))
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨ii,ie⟩ := mem_filter.mp hi
    have nx : g i ≠ x := fun eq => d.inside_not_x (eq ▸ mem_image_of_mem g ii)
    exact disjoint_left.mp dis (mem_erase.mpr ⟨nx,ie⟩)
      (mem_erase.mpr ⟨nx,(mem_filter.mp hj).2⟩)
  have good : L ∈ layouts k 3 := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,(card_image_of_injOn inj).trans d.three⟩,
      ?_,fun _ hu _ hw ne => disjoint_iff_inter_eq_empty.mp (sep hu hw ne)⟩
    · intro u hu
      obtain ⟨e,he,rfl⟩ := mem_image.mp hu
      exact d.trace_part he (all_traces miss he)
    rw [card_biUnion sep,show L = (N \ B).image (traceOn g) from rfl,sum_image inj]
    have cnt := d.contacts
    unfold positions at cnt
    rw [card_sigma] at cnt
    simpa only [id_eq,d.trace_count] using cnt
  apply mem_union.mp
  rw [← three_link_test]
  refine mem_filter.mpr ⟨good,?_⟩
  have single : ∀ i ∈ ends, realizes k L {i} → False := by
    intro i hi r
    obtain ⟨T,ht,it⟩ := d.avail _ (end_support d.block d.inj (mem_image_of_mem _ hi))
    refine d.impossible r ht.1 (by simpa using it) ?_
      (fun e he => Or.inr (mem_image_of_mem _ he))
    rw [ht.2]
    unfold cost
    split <;> omega
  rintro (left|right|both|⟨u,hu,one,rest⟩)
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

end JSP621.Score.LowBase
