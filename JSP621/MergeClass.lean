module
public import JSP621.MergeGeometry

/-!
Verify the two forbidden-pattern tests by finite incidence tables and
lift the witnesses to the merged labels. In the Q test the two edges
along the alternative path both avoid the common leaf label.
-/
@[expose] public section
namespace JSP621.Merge
open E757 PA757 Finset Score
variable {α : Type*} [DecidableEq α] {C H : System α} {x y : α}

private def spokes : System (Fin 7) :=
  {{0,1,2},{0,3,4},{0,5,6},{1,3,5},{2,4,6}}

private def cycle : System (Fin 8) :=
  {{6,0,1},{7,1,2},{6,2,3},{7,3,4},{6,4,5},{7,5,0}}

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem spoke_table : ∀ i : Fin 7, 3 ≤ deg spokes i ∨
    ∃ e ∈ spokes, i ∈ e ∧ ∃ f ∈ spokes, i ∈ f ∧ e ≠ f ∧
    ∃ z ∈ e, 3 ≤ deg spokes z ∧
      ∀ w ∈ f, w ≠ i → ∃ t ∈ spokes, i ∉ t ∧ z ∈ t ∧ w ∈ t := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cycle_table : ∀ i : Fin 8, 3 ≤ deg cycle i ∨
    ∃ e ∈ cycle, i ∈ e ∧ ∃ z ∈ e, 3 ≤ deg cycle z ∧
    ∃ t ∈ cycle, i ∉ t ∧ z ∈ t ∧ ∃ u ∈ t, u ≠ z ∧ ∃ v ∈ t, v ≠ z ∧ u ≠ v ∧
    ∃ r ∈ cycle, i ∉ r ∧ z ∉ r ∧ u ∈ r ∧
    ∃ s ∈ cycle, i ∉ s ∧ z ∉ s ∧ v ∈ s ∧ (r ∩ s).Nonempty := by
  decide +kernel

private theorem lift_degree {n : ℕ} {R : System (Fin n)} {g : Fin n → α}
    (hg : Function.Injective g) (all : ∀ e ∈ R, e.image g ∈ H) (i : Fin n) :
    deg R i ≤ deg H (g i) := by
  unfold deg
  rw [← card_image_of_injective _ (image_injective hg)]
  apply card_le_card
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  obtain ⟨hb,hi⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨all b hb,mem_image_of_mem _ hi⟩

private theorem miss {n : ℕ} {g : Fin n → α} {i : Fin n} {t : Finset (Fin n)}
    (hg : Function.Injective g) (h : i ∉ t) : g i ∉ t.image g := by
  intro hm
  obtain ⟨u,hu,he⟩ := mem_image.mp hm
  exact h (hg he ▸ hu)

theorem Geometry.no_spokes (l : Geometry C x y) (hc : F7Free C) :
    F7Free (merged C x y) := by
  rintro g hg ⟨h0,h1,h2,h3,h4⟩
  have all : ∀ e ∈ spokes, e.image g ∈ merged C x y := by
    intro e he
    simp only [spokes,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> simp only [image_insert,image_singleton] <;> assumption
  by_cases hx : ∃ i, g i = x
  · obtain ⟨i,rfl⟩ := hx
    rcases spoke_table i with h|⟨e,he,hie,f,hf,hif,ne,z,hz,dz,rest⟩
    · have hi := h.trans (lift_degree hg all i)
      have := l.common_degree
      omega
    apply l.no_fork (all e he) (all f hf) (fun h => ne (image_injective hg h))
      (mem_image_of_mem _ hie) (mem_image_of_mem _ hif)
      (mem_image_of_mem _ hz) (dz.trans (lift_degree hg all z))
    intro w hw hwi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    obtain ⟨t,ht,hni,hzt,hbt⟩ := rest b hb (fun eq => hwi (congrArg g eq))
    exact ⟨_,all t ht,miss hg hni,mem_image_of_mem _ hzt,mem_image_of_mem _ hbt⟩
  have old : ∀ e ∈ spokes, e.image g ∈ C := by
    intro e he
    apply original_edge (all e he)
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact hx ⟨i,hi⟩
  apply hc g hg
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [image_insert,image_singleton] using old {0,1,2} (by decide)
  · simpa only [image_insert,image_singleton] using old {0,3,4} (by decide)
  · simpa only [image_insert,image_singleton] using old {0,5,6} (by decide)
  · simpa only [image_insert,image_singleton] using old {1,3,5} (by decide)
  · simpa only [image_insert,image_singleton] using old {2,4,6} (by decide)

theorem Geometry.no_cycle (l : Geometry C x y) (hc : QFree C) :
    QFree (merged C x y) := by
  rintro g hg ⟨h0,h1,h2,h3,h4,h5⟩
  have all : ∀ e ∈ cycle, e.image g ∈ merged C x y := by
    intro e he
    simp only [cycle,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [image_insert,image_singleton] <;> assumption
  by_cases hx : ∃ i, g i = x
  · obtain ⟨i,rfl⟩ := hx
    rcases cycle_table i with h|⟨e,he,hie,z,hz,dz,t,ht,hit,hzt,u,hu,uz,v,hv,vz,uv,
      r,hr,hir,hzr,hur,s,hs,his,hzs,hvs,w,hw⟩
    · have hi := h.trans (lift_degree hg all i)
      have := l.common_degree
      omega
    exact l.no_path (all e he) (mem_image_of_mem _ hie)
      (mem_image_of_mem _ hz) (dz.trans (lift_degree hg all z))
      (all t ht) (miss hg hit) (mem_image_of_mem _ hzt)
      (mem_image_of_mem _ hu) (hg.ne uz) (mem_image_of_mem _ hv) (hg.ne vz) (hg.ne uv)
      (all r hr) (miss hg hir) (miss hg hzr) (mem_image_of_mem _ hur)
      (all s hs) (miss hg his) (miss hg hzs) (mem_image_of_mem _ hvs)
      ⟨g w,mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hw).1,
        mem_image_of_mem _ (mem_inter.mp hw).2⟩⟩
  have old : ∀ e ∈ cycle, e.image g ∈ C := by
    intro e he
    apply original_edge (all e he)
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact hx ⟨i,hi⟩
  apply hc g hg
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [image_insert,image_singleton] using old {6,0,1} (by decide)
  · simpa only [image_insert,image_singleton] using old {7,1,2} (by decide)
  · simpa only [image_insert,image_singleton] using old {6,2,3} (by decide)
  · simpa only [image_insert,image_singleton] using old {7,3,4} (by decide)
  · simpa only [image_insert,image_singleton] using old {6,4,5} (by decide)
  · simpa only [image_insert,image_singleton] using old {7,5,0} (by decide)

theorem Geometry.closed (l : Geometry C x y) (hc : ClassQ C) (co : Connected C) :
    ClassQ (merged C x y) :=
  ⟨⟨l.linear hc.1.1,l.no_spokes hc.1.2⟩,l.sparse hc co,l.no_cycle hc.2.2⟩

theorem same_type_impossible (first : FirstQ H) (blank : Blank H) (sub : C ⊆ H)
    (cr : Critical C) (co : Connected C) (pos : 1 ≤ value unitCost C)
    (boundary : ∀ e ∈ H \ C, ∀ z ∈ e, deg C z ≤ 1)
    (l : Geometry C x y) (hi : Incomp C x y) : False :=
  host_obstruction first blank sub cr co pos boundary l.vx l.vy l.ne hi
    (l.closed (first.cl.sub sub) co)

end JSP621.Merge
