module
public import JSP621.MergeScore

/-! Linearity and sparsity for the same-type leaf merge. A strict loss
of one incident edge is enough on any proper subfamily. -/
@[expose] public section
namespace JSP621.Merge
open E757 PA757 Finset Packing Score
variable {α : Type*} [DecidableEq α] {C T : System α} {x y : α}

structure Leaves (C : System α) (x y : α) : Prop where
  dx : deg C x = 1
  dy : deg C y = 1
  apart : ∀ e ∈ C, x ∈ e → ∀ f ∈ C, y ∈ f → Disjoint e f

theorem Leaves.vx (h : Leaves C x y) : x ∈ verts C :=
  mem_verts_of_deg_pos (by rw [h.dx]; decide)

theorem Leaves.vy (h : Leaves C x y) : y ∈ verts C :=
  mem_verts_of_deg_pos (by rw [h.dy]; decide)

theorem Leaves.ne (h : Leaves C x y) : x ≠ y := by
  obtain ⟨e,he,hx⟩ := in_verts_iff.mp h.vx
  rintro rfl
  exact disjoint_left.mp (h.apart e he hx e he hx) hx hx

theorem inj_away {V : Finset α} (h : x ∉ V ∨ y ∉ V) :
    Set.InjOn (send x y) ↑V := by
  intro a ha b hb he
  change a ∈ V at ha
  change b ∈ V at hb
  unfold send at he
  split_ifs at he <;> grind

theorem Leaves.one_edge (h : Leaves C x y) {e : Finset α} (he : e ∈ C) :
    x ∉ e ∨ y ∉ e := by
  by_contra! hh
  exact disjoint_left.mp (h.apart _ he hh.1 _ he hh.2) hh.1 hh.1

theorem Leaves.linear (h : Leaves C x y) (hc : IsL3 C) : IsL3 (merged C x y) := by
  constructor
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact (card_image_of_injOn (inj_away (h.one_edge ha))).trans (hc.card3 a ha)
  intro e he f hf hn
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
  by_cases hxy : x ∉ a ∪ b ∨ y ∉ a ∪ b
  · have hj := inj_away hxy
    rw [coe_union] at hj
    rw [← image_inter_of_injOn _ _ hj]
    exact card_image_le.trans (hc.linear a ha b hb (fun h => hn (h ▸ rfl)))
  push Not at hxy
  have hab : Disjoint a b := by
    rcases mem_union.mp hxy.1 with hx|hx <;> rcases mem_union.mp hxy.2 with hy|hy
    · exact ((h.one_edge ha).elim (· hx) (· hy)).elim
    · exact h.apart _ ha hx _ hb hy
    · exact (h.apart _ hb hx _ ha hy).symm
    exact ((h.one_edge hb).elim (· hx) (· hy)).elim
  have hs : a.image (send x y) ∩ b.image (send x y) ⊆ {x} := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_inter.mp hz
    obtain ⟨u,hu,hu'⟩ := mem_image.mp ha
    obtain ⟨v,hv,hv'⟩ := mem_image.mp hb
    have huv : u ≠ v := fun eq => disjoint_left.mp hab (eq ▸ hu) hv
    unfold send at hu' hv'
    rw [mem_singleton]
    split_ifs at hu' hv' <;> grind
  exact (card_le_card hs).trans (card_singleton _).le

structure Low (C : System α) (x y : α) : Prop extends Leaves C x y where
  maxdeg : ∀ z ∈ verts C, deg C z ≤ 3
  neighbor : ∀ e ∈ C, x ∈ e ∨ y ∈ e → ∃ u ∈ e, deg C u = 2
  third : ∃ z ∈ verts C, z ≠ x ∧ z ≠ y ∧ deg C z = 1

/-- A subfamily containing both leaf vertices already has gap three
before the identification. -/
theorem Low.extra_gap (h : Low C x y) (hc : InA C) (co : Connected C)
    (ht : T ⊆ C) (hx : x ∈ verts T) (hy : y ∈ verts T) :
    T.card + 3 ≤ (verts T).card := by
  obtain ⟨e,he,hxe⟩ := in_verts_iff.mp hx
  obtain ⟨f,hf,hyf⟩ := in_verts_iff.mp hy
  have hd := h.apart e (ht he) hxe f (ht hf) hyf
  obtain ⟨u,hu,du⟩ := h.neighbor _ (ht he) (Or.inl hxe)
  obtain ⟨v,hv,dv⟩ := h.neighbor _ (ht hf) (Or.inr hyf)
  have duv : u ≠ v := fun eq => disjoint_left.mp hd (eq ▸ hu) hv
  have dx := h.dx
  have dy := h.dy
  have dxu : x ≠ u := by rintro rfl; omega
  have dxv : x ≠ v := by rintro rfl; omega
  have dyu : y ≠ u := by rintro rfl; omega
  have dyv : y ≠ v := by rintro rfl; omega
  let A : Finset α := {x,y,u,v}
  have hs : A ⊆ verts T := insert_subset hx (insert_subset hy
    (insert_subset (mem_verts_of_mem he hu) (singleton_subset_iff.mpr (mem_verts_of_mem hf hv))))
  have ca : A.card = 4 := by simp [A,h.ne,dxu,dxv,dyu,dyv,duv]
  have sa : ∑ z ∈ A, deg C z = 6 := by
    simp [A,h.ne,dxu,dxv,dyu,dyv,duv,dx,dy,du,dv]
  have bound : ∀ z ∈ verts T, deg C z ≤ 3 :=
    fun _ hz => h.maxdeg _ (verts_mono ht hz)
  have other : ∑ z ∈ verts T \ A, deg C z ≤ ∑ _z ∈ verts T \ A, 3 :=
    sum_le_sum fun z hz => bound z (mem_sdiff.mp hz).1
  have exactSum := sum_sdiff (f := deg C) hs
  have hcA := card_sdiff_add_card_eq_card hs
  have sumdeg := sum_deg_eq (hc.mono ht).1
  by_cases full : T = C
  · obtain ⟨z,hz,hzx,hzy,dz⟩ := h.third
    have hzu : z ≠ u := by rintro rfl; omega
    have hzv : z ≠ v := by rintro rfl; omega
    have hm : z ∈ verts T \ A := mem_sdiff.mpr ⟨full.symm ▸ hz,
      by simp [A,hzx,hzy,hzu,hzv]⟩
    have strict : ∑ z ∈ verts T \ A, deg C z < ∑ _z ∈ verts T \ A, 3 :=
      sum_lt_sum (fun z hz => bound z (mem_sdiff.mp hz).1) ⟨z,hm,by omega⟩
    rw [sum_const,smul_eq_mul] at strict
    subst T
    omega
  have non : (C \ T).Nonempty := sdiff_nonempty.mpr (fun hr => full (Subset.antisymm ht hr))
  have meet := co.2 T (C \ T) ⟨e,he⟩ non disjoint_sdiff_self_right (union_sdiff_of_subset ht)
  obtain ⟨z,hz⟩ := card_pos.mp meet
  obtain ⟨hz,hz'⟩ := mem_inter.mp hz
  obtain ⟨b,hb,hzb⟩ := in_verts_iff.mp hz'
  obtain ⟨hb,hbn⟩ := mem_sdiff.mp hb
  have hl : deg T z < deg C z := by
    have hs' : T ⊆ C.erase b := fun i hi =>
      mem_erase.mpr ⟨fun eq => hbn (eq ▸ hi),ht hi⟩
    have := E757.deg_mono hs' z
    have := E757.deg_erase_add_one hb hzb
    omega
  have strict : ∑ z ∈ verts T, deg T z < ∑ z ∈ verts T, deg C z :=
    sum_lt_sum (fun z _ => E757.deg_mono ht z) ⟨z,hz,hl⟩
  rw [sum_const,smul_eq_mul] at other
  omega

theorem Low.sparse (h : Low C x y) (hc : ClassQ C) (co : Connected C) :
    Sparse (merged C x y) := by
  intro S hS
  let T := C.filter (fun e => e.image (send x y) ⊆ S)
  have ht : T ⊆ C := filter_subset _ _
  have hs : (merged C x y).filter (· ⊆ S) ⊆ merged T x y := by
    intro a ha
    obtain ⟨ha,hsub⟩ := mem_filter.mp ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (mem_filter.mpr ⟨he,hsub⟩)
  have he := (card_le_card hs).trans (show (merged T x y).card ≤ T.card from card_image_le)
  have hv : (verts T).image (send x y) ⊆ S := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨e,he,hue⟩ := in_verts_iff.mp hu
    exact (mem_filter.mp he).2 (mem_image_of_mem _ hue)
  rcases T.eq_empty_or_nonempty with ht0|ht0
  · rw [ht0,card_empty] at he
    omega
  by_cases hxy : x ∉ verts T ∨ y ∉ verts T
  · have hx := card_le_card hv
    rw [card_image_of_injOn (inj_away hxy)] at hx
    have := sparse_count (hc.1.mono ht) (sparse_subset hc.2.1 ht) ht0
    omega
  push Not at hxy
  have gap := h.extra_gap hc.1 co ht hxy.1 hxy.2
  have hv' : (verts T).erase y ⊆ S := by
    intro z hz
    obtain ⟨hz,hm⟩ := mem_erase.mp hz
    exact hv (mem_image.mpr ⟨z,hm,by simp [send,hz]⟩)
  have := card_le_card hv'
  rw [card_erase_of_mem hxy.2] at this
  omega

end JSP621.Merge
