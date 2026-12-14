module
public import JSP621.MergeSparse

/-!
Local splitting hypotheses used for the forbidden configurations in §6.
They refer only to the original side. The two routes around a spoke in
the six-cycle can both be chosen to avoid the point being identified.
-/
@[expose] public section
namespace JSP621.Merge
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {C : System α} {x y z : α} {e f : Finset α}

/-- An old triple carrying one of the two leaves. -/
def Incident (C : System α) (x y : α) (e : Finset α) : Prop :=
  e ∈ C ∧ (x ∈ e ∨ y ∈ e)

/-- The same-type condition, nonadjacency of splitting points, and the
separation of the other two points on each edge through a splitting
point. For the last clause only paths of length two are needed. -/
structure Geometry (C : System α) (x y : α) : Prop extends Low C x y where
  same : ∀ e f, Incident C x y e → Incident C x y f →
    (∃ z ∈ e, 3 ≤ deg C z) → ∃ w ∈ f, 3 ≤ deg C w
  far : ∀ e f, Incident C x y e → Incident C x y f → e ≠ f →
    ∀ z ∈ e, 3 ≤ deg C z → ∀ w ∈ f, 3 ≤ deg C w →
    ∀ t ∈ C, z ∈ t → w ∉ t
  split : ∀ e, Incident C x y e → ∀ z ∈ e, 3 ≤ deg C z →
    ∀ t ∈ C, z ∈ t → ∀ u ∈ t, u ≠ z → ∀ v ∈ t, v ≠ z → u ≠ v →
    ∀ r ∈ C, z ∉ r → u ∈ r → ∀ s ∈ C, z ∉ s → v ∈ s → Disjoint r s

theorem original_mem (hz : z ≠ x) {a : Finset α} (h : z ∈ a.image (send x y)) :
    z ∈ a := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  by_cases hy : v = y
  · exact (hz (by simp [send,hy])).elim
  simpa [send,hy] using hv

theorem original_edge (he : e ∈ merged C x y) (hx : x ∉ e) : e ∈ C := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  have h : a.image (send x y) = a := by
    have eq : ∀ v ∈ a, send x y v = id v := by
      intro v hv
      by_cases hy : v = y
      · exact (hx (mem_image.mpr ⟨v,hv,by simp [send,hy]⟩)).elim
      simp [send,hy]
    exact (image_congr eq).trans image_id
  rwa [h]

theorem original_degree (C : System α) (y : α) (hz : z ≠ x) :
    deg (merged C x y) z ≤ deg C z := by
  have s : (merged C x y).filter (z ∈ ·) ⊆ (C.filter (z ∈ ·)).image (image (send x y)) := by
    intro a ha
    obtain ⟨ha,hz'⟩ := mem_filter.mp ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hb,original_mem hz hz'⟩)
  exact (card_le_card s).trans card_image_le

theorem incident_of_image (he : e ∈ C) (h : x ∈ e.image (send x y)) :
    Incident C x y e := by
  obtain ⟨z,hz,hz'⟩ := mem_image.mp h
  by_cases hy : z = y
  · exact ⟨he,Or.inr (hy ▸ hz)⟩
  have hx : z = x := by simpa [send,hy] using hz'
  exact ⟨he,Or.inl (hx ▸ hz)⟩

theorem Leaves.common_degree (l : Leaves C x y) : deg (merged C x y) x ≤ 2 := by
  have hs : (merged C x y).filter (x ∈ ·) ⊆
      (C.filter (x ∈ ·) ∪ C.filter (y ∈ ·)).image (image (send x y)) := by
    intro a ha
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    have hh := (incident_of_image hb hx).2
    exact mem_image_of_mem _ (mem_union.mpr (hh.imp
      (fun h => mem_filter.mpr ⟨hb,h⟩) (fun h => mem_filter.mpr ⟨hb,h⟩)))
  exact (((card_le_card hs).trans card_image_le).trans (card_union_le _ _)).trans
    (Nat.add_le_add l.dx.le l.dy.le)

/-- The type of the second edge gives a high point in the old system.
Its incidence with the first high point is witnessed by an unmodified edge. -/
theorem Geometry.no_fork (l : Geometry C x y)
    (he : e ∈ merged C x y) (hf : f ∈ merged C x y) (ne : e ≠ f)
    (hxe : x ∈ e) (hxf : x ∈ f)
    (hze : z ∈ e) (dz : 3 ≤ deg (merged C x y) z)
    (cross : ∀ w ∈ f, w ≠ x → ∃ t ∈ merged C x y, x ∉ t ∧ z ∈ t ∧ w ∈ t) : False := by
  have nz : z ≠ x := by
    rintro rfl
    have := l.common_degree
    omega
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
  have ia := incident_of_image ha hxe
  have ib := incident_of_image hb hxf
  have hza := original_mem nz hze
  have d := dz.trans (original_degree C y nz)
  obtain ⟨w,hw,dw⟩ := l.same a b ia ib ⟨z,hza,d⟩
  have nw : w ≠ x := fun h => by rw [h,l.dx] at dw; omega
  have nw' : w ≠ y := fun h => by rw [h,l.dy] at dw; omega
  obtain ⟨t,ht,hn,hz,hw'⟩ := cross w (mem_image.mpr ⟨w,hw,by simp [send,nw']⟩) nw
  exact l.far a b ia ib (fun h => ne (h ▸ rfl)) z hza d w hw dw t (original_edge ht hn) hz hw'

theorem Geometry.no_path (l : Geometry C x y)
    (he : e ∈ merged C x y) (hxe : x ∈ e)
    (hze : z ∈ e) (dz : 3 ≤ deg (merged C x y) z)
    {t r s : Finset α} {u v : α}
    (ht : t ∈ merged C x y) (htx : x ∉ t) (htz : z ∈ t)
    (hu : u ∈ t) (uz : u ≠ z) (hv : v ∈ t) (vz : v ≠ z) (uv : u ≠ v)
    (hr : r ∈ merged C x y) (hrx : x ∉ r) (hrz : z ∉ r) (hru : u ∈ r)
    (hs : s ∈ merged C x y) (hsx : x ∉ s) (hsz : z ∉ s) (hsv : v ∈ s)
    (meet : (r ∩ s).Nonempty) : False := by
  have nz : z ≠ x := by
    rintro rfl
    have := l.common_degree
    omega
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  have hd := l.split a (incident_of_image ha hxe) z (original_mem nz hze)
    (dz.trans (original_degree C y nz)) t (original_edge ht htx) htz u hu uz v hv vz uv
    r (original_edge hr hrx) hrz hru s (original_edge hs hsx) hsz hsv
  obtain ⟨w,hw⟩ := meet
  exact disjoint_left.mp hd (mem_inter.mp hw).1 (mem_inter.mp hw).2

end JSP621.Merge
