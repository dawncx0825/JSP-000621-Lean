module
public import JSP621.ScoreSlots
public import JSP621.Splice

/- A local contribution of a copy of the exceptional piece, with arbitrary
external incidences. The host only needs connectivity and criticality. -/
@[expose] public section
namespace JSP621
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H C : System α} {x y : α}

def JointPairs (C : System α) : Prop :=
  ∀ x ∈ verts C, ∀ y ∈ verts C, CanPrescribe C {x,y}

theorem JointPairs.slots (p : JointPairs C) (cr : Critical C)
    (ne : ∀ e ∈ C, e.Nonempty) (H : System α) : Score.Slots H C 2 :=
  Score.two (Score.one cr ne H)
    (fun _ hp _ hq _ => p _ (Score.point_mem hp) _ (Score.point_mem hq))

theorem JointPairs.account (p : JointPairs C) (ha : InA H)
    (co : Connected H) (cr : Critical H) (sub : C ⊂ H) (c : Connected C) (r : Critical C)
    (hp : 9 * tau C ≤ 2 * (verts C).card + 2 * C.card + 2) :
    3 ≤ (links H C).card ∧ Affordable H C ∧
    54 * tau C ≤ 12 * (verts C).card + 12 * C.card + 2 * (Score.incidences H C).card + 6 := by
  have hc := p.slots r (ha.mono sub.1).edges_nonempty H
  have ht := strict_matching co ha.edges_nonempty cr {C} (fun _ => 2)
    (singleton_nonempty _) (by simpa using And.intro c.1 sub) (by simp)
    (by simpa using hc.capacity)
  have hl : 2 < (links H C).card := by simpa using ht
  have hi := hl.trans_le (Score.links_le_positions H C)
  refine ⟨hl,⟨2,hc.capacity,?_⟩,by omega⟩
  unfold Score.incidences at hi
  omega

theorem Block.opposed_pairs {a b : Fin 3} {f g : ℕ → α}
    (hf : ends.image f ⊆ inside g) (hg : ends.image g ⊆ inside f)
    (eq : C = edges a f ∪ edges b g) (ht : 6 ≤ tau C) : JointPairs C := by
  subst C
  have incl : verts (edges a f ∪ edges b g) ⊆ inside f ∪ inside g := by
    intro x hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    rcases mem_union.mp he with hl|hr
    · obtain ⟨E,hE,rfl⟩ := mem_image.mp hl
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have h : i ∈ ends ∪ interior := (incidence a).2.1 ▸
        (show i ∈ (base a).biUnion id from mem_biUnion.mpr ⟨E,hE,hi⟩)
      rcases mem_union.mp h with hh|hh
      · exact mem_union_right _ (hf (mem_image_of_mem _ hh))
      exact mem_union_left _ (mem_image_of_mem _ hh)
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have h : i ∈ ends ∪ interior := (incidence b).2.1 ▸
      (show i ∈ (base b).biUnion id from mem_biUnion.mpr ⟨E,hE,hi⟩)
    rcases mem_union.mp h with hh|hh
    · exact mem_union_left _ (hg (mem_image_of_mem _ hh))
    exact mem_union_right _ (mem_image_of_mem _ hh)
  intro x hx y hy
  obtain ⟨S,hS,tx,ty,tr⟩ := pair_compatible a b hf hg ht (incl hx) (incl hy)
  exact ⟨S,⟨tr,hS⟩,insert_subset tx (singleton_subset_iff.mpr ty)⟩

/-- At zero I11 slack an incompatible pair must use a leaf. The proof
only uses sparsity on the family remaining after both points are deleted. -/
theorem common_edge_budget (ha : InA C) (ne : x ≠ y) :
    deg C x + deg C y ≤ (C \ del C {x,y}).card + 1 := by
  let A := C.filter (x ∈ ·)
  let B := C.filter (y ∈ ·)
  have small : (A ∩ B).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨ae,be⟩ := mem_inter.mp he
    obtain ⟨af,bf⟩ := mem_inter.mp hf
    by_contra neq
    have hl := ha.1.linear e (mem_filter.mp ae).1 f (mem_filter.mp af).1 neq
    have sub : ({x,y} : Finset α) ⊆ e ∩ f := insert_subset
      (mem_inter.mpr ⟨(mem_filter.mp ae).2,(mem_filter.mp af).2⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp be).2,(mem_filter.mp bf).2⟩))
    have h := card_le_card sub
    rw [card_pair ne] at h
    omega
  have hu : A ∪ B ⊆ C \ del C {x,y} := by
    intro e he
    rcases mem_union.mp he with h|h
    · exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,fun hd =>
        disjoint_left.mp (mem_filter.mp hd).2 (mem_filter.mp h).2 (by simp)⟩
    exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,fun hd =>
      disjoint_left.mp (mem_filter.mp hd).2 (mem_filter.mp h).2 (by simp)⟩
  have h := card_le_card hu
  have := card_union_add_card_inter A B
  change A.card + B.card ≤ _
  omega

theorem tight_pairs [Infinite α] (ha : InA C) (hs : Sparse C)
    (ht : 3 * (verts C).card + 2 * C.card = 11 * tau C)
    (hd : ∀ x ∈ verts C, 2 ≤ deg C x) (cr : Critical C) : JointPairs C := by
  intro x hx y hy
  by_cases ne : x = y
  · subst y
    obtain ⟨T,ht,hm⟩ := cr.available ha.edges_nonempty hx
    exact ⟨T,ht,by simpa using hm⟩
  by_contra hh
  have hi : Incomp C x y := fun T ht hm =>
    hh ⟨T,ht,insert_subset hm.1 (singleton_subset_iff.mpr hm.2)⟩
  have hd1 := incomp_del_le ha ne hi
  have hk := del_subset C {x,y}
  have h11 := sparse_inequality (ha.mono hk) (sparse_subset hs hk)
  have hn := card_verts_eq_del (show ({x,y} : Finset α) ⊆ verts C from
    insert_subset hx (singleton_subset_iff.mpr hy))
  rw [card_pair ne] at hn
  have he := common_edge_budget ha ne
  rw [card_sdiff_of_subset hk] at he
  have := hd x hx
  have := hd y hy
  omega

/-- An expensive piece of order 14 must be tight, have a leaf and fail
pair compatibility. This excludes all of Liu's exceptional placements. -/
theorem expensive_fourteen [Infinite α] (ha : InA H) (hs : Sparse H)
    (co : Connected H) (cr : Critical H) (sub : C ⊂ H)
    (c : Connected C) (r : Critical C) (neg : ¬ Affordable H C)
    (hn : (verts C).card = 14) :
    C.card = 12 ∧ tau C = 6 ∧ ¬ JointPairs C ∧ (∃ x ∈ verts C, deg C x = 1) ∧
    (Score.incidences H C).card ≤ 3 := by
  have a := ha.mono sub.1
  have s := sparse_subset hs sub.1
  have cap := Score.one r a.edges_nonempty H
  have hpos := cap.strict co ha.edges_nonempty cr sub c.1
  have cost : 6 * (verts C).card + 6 * C.card + (Score.incidences H C).card + 2 <
      27 * tau C := lt_of_not_ge (fun le => neg ⟨1,cap.capacity,le⟩)
  have ht := sparse_inequality a s
  have hm := sparse_count a s c.1
  have h2 := r.twice_tau a.edges_nonempty c
  have ub : tau C ≤ 6 := by omega
  have hc : C.card = 12 ∧ tau C = 6 := by interval_cases tau C <;> omega
  have hp : ¬ JointPairs C := fun p =>
    neg (p.account ha co cr sub c r (by omega)).2.1
  refine ⟨hc.1,hc.2,hp,?_,by omega⟩
  by_contra! none
  exact hp (tight_pairs a s (by omega) (fun x hx => by
    have := one_le_deg hx
    have := none x hx
    omega) r)
end JSP621
