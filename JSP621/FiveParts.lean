module
public import JSP621.FiveGroups
public import JSP621.FiveModelShape
public import JSP621.FiveRows

/-! Count components in the two-row comparison by pulling the
incidences of each exterior component back to the six rim labels. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset Packing Block Obstruction Merge
variable {α : Type*} [DecidableEq α] {N A K C : System α} {g : ℕ → α}
  {e : Finset α} {x : α}
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "M" => model N A g

def ports (g : ℕ → α) (C : System α) :=
  rim.filter fun i => fold g (g i) ∈ verts C

def Held (U K : System α) : Prop :=
  ∀ e ∈ U, ∃ C ∈ comps K, e ⊆ verts C

theorem Held.place {U : System α} (h : Held U K) (hc : C ∈ comps K)
    (he : e ∈ U) (xe : x ∈ e) (xc : x ∈ verts C) : e ⊆ verts C := by
  obtain ⟨D,hd,s⟩ := h e he
  have eq : C = D := by_contra fun ne => disjoint_left.mp (disjoint_verts_of_comps hc hd ne) xc (s xe)
  exact eq.symm ▸ s

variable (a : FiveFrame N A g)
include a

theorem external_point (he : e ∈ N \ A) : ∃ x ∈ e, x ∉ verts A := by
  have off := a.off_size he
  have le : (FiveFrame.track g e).card ≤ 2 := by
    rcases (FiveFrame.track g e).eq_empty_or_nonempty with z|ne
    · simp [z]
    have sh := a.shape (FiveFrame.group_iff.mpr ⟨ne,e,he,rfl⟩)
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (e \ verts A).card by omega)
  exact ⟨x,mem_sdiff.mp hx⟩

theorem fixed (xa : x ∉ verts A) : fold g x = x :=
  ite_eq_right fun eq : x = g 3 => xa (eq.symm ▸ a.label.vertex (by decide))

theorem at_port (hk : Held R K) (hc : C ∈ comps K) (he : e ∈ N \ A)
    (xe : x ∈ e) (xc : x ∈ verts C) (xa : x ∉ verts A) :
    e.image (fold g) ⊆ verts C := by
  apply hk.place hc (mem_image_of_mem _ he) (mem_image_of_mem (fold g) xe)
  rw [fixed a xa]
  exact xc

theorem has_exterior (sub : K ⊆ M) (hk : Held R K) (hc : C ∈ comps K) :
    ∃ x ∈ verts C, x ∈ verts N ∧ x ∉ verts A := by
  have via : ∀ e ∈ N \ A, e.image (fold g) ⊆ verts C →
      ∃ x ∈ verts C, x ∈ verts N ∧ x ∉ verts A := by
    intro r hr rs
    obtain ⟨p,hp,pa⟩ := external_point a hr
    exact ⟨p,by simpa only [fixed a pa] using rs (mem_image_of_mem (fold g) hp),
      mem_verts_of_mem (mem_sdiff.mp hr).1 hp,pa⟩
  have port : ∀ i ∈ rim, fold g (g i) ∈ verts C →
      ∃ x ∈ verts C, x ∈ verts N ∧ x ∉ verts A := by
    intro i hi ic
    obtain ⟨r,⟨hr,ir⟩,_⟩ := a.arm hi
    exact via r hr (hk.place hc (mem_image_of_mem _ hr) (mem_image_of_mem (fold g) ir) ic)
  obtain ⟨r,hr⟩ := nonempty_of_mem_comps hc
  have hm := sub ((isClosedIn_of_mem_comps hc).1 hr)
  simp only [model,mem_insert] at hm
  rcases hm with rfl|rfl|hm
  · apply port 0 (by decide)
    rw [fold,send,ite_eq_right (pair_ne a (by decide) (by decide) (by decide))]
    exact mem_verts_of_mem hr (by simp [top])
  · apply port 4 (by decide)
    rw [fold,send,ite_eq_right (pair_ne a (by decide) (by decide) (by decide))]
    exact mem_verts_of_mem hr (by simp [bot])
  obtain ⟨e,he,rfl⟩ := mem_image.mp hm
  exact via _ he (fun _ h => mem_verts_of_mem hr h)

theorem arms_into (hk : Held R K) (hc : C ∈ comps K) (L : System α)
    (arms : ∀ e ∈ L, e ∈ N \ A ∧ (e ∩ verts A).Nonempty ∧
      ∃ x ∈ e, x ∈ verts C ∧ x ∉ verts A) :
    L.card ≤ (ports g C).card := by
  have sub : L ⊆ (ports g C).biUnion (fun i => (N \ A).filter (g i ∈ ·)) := by
    intro e he
    obtain ⟨en,⟨y,hy⟩,p,pe,pc,pa⟩ := arms e he
    obtain ⟨ye,ya⟩ := mem_inter.mp hy
    obtain ⟨i,hi,rfl⟩ := a.rim_of_external en ye ya
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,at_port a hk hc en pe pc pa
      (mem_image_of_mem _ ye)⟩,mem_filter.mpr ⟨en,ye⟩⟩
  have le := (card_le_card sub).trans card_biUnion_le
  have one : ∀ i ∈ ports g C, ((N \ A).filter (g i ∈ ·)).card = 1 :=
    fun i hi => a.arm_deg (mem_filter.mp hi).1
  rw [sum_congr rfl one,sum_const,smul_eq_mul,mul_one] at le
  exact le

theorem three_ports (sub : K ⊆ M) (hk : Held R K) (hc : C ∈ comps K) :
    3 ≤ (ports g C).card := by
  obtain ⟨x,xc,xn,xa⟩ := has_exterior a sub hk hc
  let B := del N (verts A)
  have old : ∀ e ∈ B, e ∈ N \ A := by
    intro e he
    obtain ⟨en,ed⟩ := mem_filter.mp he
    obtain ⟨y,ye⟩ := card_pos.mp (show 0 < e.card by rw [a.lin.card3 _ en];decide)
    exact mem_sdiff.mpr ⟨en,fun ea => disjoint_left.mp ed ye (mem_verts_of_mem ea ye)⟩
  by_cases xb : x ∈ verts B
  · let D := B.filter fun e => e ⊆ verts C
    have vv : verts D ⊆ verts C := by
      intro y hy
      obtain ⟨e,he,ye⟩ := in_verts_iff.mp hy
      exact (mem_filter.mp he).2 ye
    have fill : ∀ e ∈ B, ∀ y ∈ e, y ∈ verts C → e ∈ D := by
      intro e he y ye yc
      have no := disjoint_left.mp (mem_filter.mp he).2
      refine mem_filter.mpr ⟨he,fun z ze => ?_⟩
      have h := at_port a hk hc (old _ he) ye yc (no ye) (mem_image_of_mem _ ze)
      rwa [fixed a (no ze)] at h
    have dc : IsClosedIn B D := by
      refine ⟨filter_subset _ _,?_⟩
      intro e he hit
      obtain ⟨y,ye,yd⟩ := not_disjoint_iff.mp hit
      exact fill _ he y ye (vv yd)
    obtain ⟨r,hr,xr⟩ := in_verts_iff.mp xb
    apply (a.three_links dc ⟨r,fill _ hr x xr xc⟩).trans
    apply arms_into a hk hc
    intro e he
    obtain ⟨h,y,hy⟩ := mem_filter.mp he
    obtain ⟨en,no⟩ := mem_sdiff.mp h
    obtain ⟨ye,yd⟩ := mem_inter.mp hy
    have ya := disjoint_left.mp (disjoint_verts_del N (verts A)) (verts_mono dc.1 yd)
    refine ⟨mem_sdiff.mpr ⟨en,fun ea => ya (mem_verts_of_mem ea ye)⟩,?_,y,ye,vv yd,ya⟩
    exact not_disjoint_iff_nonempty_inter.mp (fun ds => no (fill _ (mem_filter.mpr ⟨en,ds⟩) y ye (vv yd)))
  apply (a.isolated xn xa xb).trans
  apply arms_into a hk hc
  intro e he
  obtain ⟨en,xe⟩ := mem_filter.mp he
  exact ⟨mem_sdiff.mpr ⟨en,fun ea => xa (mem_verts_of_mem ea xe)⟩,
    not_disjoint_iff_nonempty_inter.mp (fun ds => xb (mem_verts_of_mem
      (show e ∈ B from mem_filter.mpr ⟨en,ds⟩) xe)),x,xe,xc,xa⟩
end JSP621.Score.Five
