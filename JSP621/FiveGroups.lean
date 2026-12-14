module
public import JSP621.FiveFrame

/-! The rim traces of the exterior edges partition the six labels.
Their two-element classes form a matching on the opposition cycle. -/
@[expose] public section
namespace JSP621.Score.FiveFrame
open E757 PA757 Finset Block Obstruction
variable {α : Type*} [DecidableEq α] {N A : System α} {g : ℕ → α}
  {e f : Finset α} {i j : ℕ} {P Q : Finset ℕ}

def opposition : System ℕ := {{0,3},{3,4},{1,4},{1,2},{2,5},{0,5}}

def track (g : ℕ → α) (e : Finset α) := rim.filter fun i => g i ∈ e

def groups (N A : System α) (g : ℕ → α) : System ℕ :=
  ((N \ A).image (track g)).erase ∅

def doubles (N A : System α) (g : ℕ → α) : System ℕ :=
  (groups N A g).filter fun P => P.card = 2

def complete (D : System ℕ) : System ℕ :=
  D ∪ (rim \ D.biUnion id).image (fun i => {i})

set_option maxHeartbeats 1000000 in
private theorem trace_test : ∀ P ∈ rim.powerset, P.Nonempty →
    (∀ r ∈ five, (P ∩ r).card ≤ 1) → P.card = 1 ∨ P ∈ opposition ∧ P.card = 2 := by
  decide +kernel

theorem group_iff :
    P ∈ groups N A g ↔ P.Nonempty ∧ ∃ e ∈ N \ A, track g e = P := by
  simp only [groups,mem_erase,mem_image,ne_empty_iff_nonempty]

theorem group_sub (hp : P ∈ groups N A g) : P ⊆ rim := by
  obtain ⟨_,e,_,rfl⟩ := group_iff.mp hp
  exact filter_subset _ _

variable (a : FiveFrame N A g)
include a

theorem on_track (he : e ∈ N \ A) : (track g e).image g = e ∩ verts A := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,ie⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨ie,(a.point hi).1⟩
  intro hx
  obtain ⟨xe,xa⟩ := mem_inter.mp hx
  obtain ⟨i,hi,rfl⟩ := a.rim_of_external he xe xa
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,xe⟩)

theorem shape (hp : P ∈ groups N A g) : P.card = 1 ∨ P ∈ opposition ∧ P.card = 2 := by
  refine trace_test _ (mem_powerset.mpr (group_sub hp)) (group_iff.mp hp).1 ?_
  obtain ⟨_,e,he,rfl⟩ := group_iff.mp hp
  intro r hr
  obtain ⟨en,ea⟩ := mem_sdiff.mp he
  have ra := a.label.edge hr
  have le := a.lin.linear _ en _ (a.sub ra) (fun eq => ea (eq.symm ▸ ra))
  apply card_le_one_iff.mpr
  intro i j hi hj
  obtain ⟨hi,ir⟩ := mem_inter.mp hi
  obtain ⟨hj,jr⟩ := mem_inter.mp hj
  exact a.label.on_edge hr ir jr (card_le_one_iff.mp le
    (mem_inter.mpr ⟨(mem_filter.mp hi).2,mem_image_of_mem _ ir⟩)
    (mem_inter.mpr ⟨(mem_filter.mp hj).2,mem_image_of_mem _ jr⟩))

theorem group_disjoint (hp : P ∈ groups N A g) (hq : Q ∈ groups N A g) (ne : P ≠ Q) :
    Disjoint P Q := by
  obtain ⟨_,e,he,rfl⟩ := group_iff.mp hp
  obtain ⟨_,f,hf,rfl⟩ := group_iff.mp hq
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨ir,ie⟩ := mem_filter.mp hi
  exact ne (congrArg (track g) ((a.arm ir).unique ⟨he,ie⟩ ⟨hf,(mem_filter.mp hj).2⟩))

theorem matching : doubles N A g ⊆ opposition ∧
    ∀ P ∈ doubles N A g, ∀ Q ∈ doubles N A g, P ≠ Q → Disjoint P Q := by
  refine ⟨?_,fun _ hp _ hq => a.group_disjoint (mem_filter.mp hp).1 (mem_filter.mp hq).1⟩
  intro P hp
  obtain ⟨hp,np⟩ := mem_filter.mp hp
  exact ((a.shape hp).resolve_left (by omega)).1

theorem groups_eq : groups N A g = complete (doubles N A g) := by
  ext P
  constructor
  · intro hp
    rcases a.shape hp with one|⟨_,two⟩
    · obtain ⟨i,rfl⟩ := card_eq_one.mp one
      refine mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr
        ⟨group_sub hp (mem_singleton_self i),?_⟩))
      intro used
      obtain ⟨Q,hq,iq⟩ := mem_biUnion.mp used
      obtain ⟨hq,nq⟩ := mem_filter.mp hq
      have ne : ({i} : Finset ℕ) ≠ Q := fun eq => by rw [← eq,card_singleton] at nq;omega
      exact disjoint_left.mp (a.group_disjoint hp hq ne) (mem_singleton_self _) iq
    exact mem_union_left _ (mem_filter.mpr ⟨hp,two⟩)
  intro hp
  rcases mem_union.mp hp with hp|hp
  · exact (mem_filter.mp hp).1
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  obtain ⟨hi,no⟩ := mem_sdiff.mp hi
  obtain ⟨e,⟨he,ie⟩,_⟩ := a.arm hi
  have hit : i ∈ track g e := mem_filter.mpr ⟨hi,ie⟩
  have grp : track g e ∈ groups N A g := group_iff.mpr ⟨⟨i,hit⟩,e,he,rfl⟩
  rcases a.shape grp with one|⟨_,two⟩
  · exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hit)
      (by rw [one,card_singleton])).symm ▸ grp
  exact (no (mem_biUnion.mpr ⟨track g e,mem_filter.mpr ⟨grp,two⟩,hit⟩)).elim

theorem edge_for (hp : P ∈ groups N A g) :
    ∃! e, e ∈ N \ A ∧ track g e = P := by
  obtain ⟨⟨i,hi⟩,e,he,rfl⟩ := group_iff.mp hp
  refine ⟨e,⟨he,rfl⟩,?_⟩
  rintro f ⟨hf,eq⟩
  have iff : i ∈ track g f := eq.symm ▸ hi
  exact (a.arm (mem_filter.mp hi).1).unique
    ⟨hf,(mem_filter.mp iff).2⟩ ⟨he,(mem_filter.mp hi).2⟩

theorem off_size (he : e ∈ N \ A) :
    (e \ verts A).card + (track g e).card = 3 := by
  have sub : track g e ⊆ seven := (filter_subset _ _).trans (by decide)
  have eq := card_sdiff_add_card_inter e (verts A)
  rw [← a.on_track he,card_image_of_injOn (a.inj.mono (coe_subset.mpr sub)),
    a.lin.card3 _ (mem_sdiff.mp he).1] at eq
  exact eq

theorem double_arm (hp : P ∈ doubles N A g) :
    ∃ w ∉ verts A, insert w (P.image g) ∈ N \ A ∧ track g (insert w (P.image g)) = P := by
  obtain ⟨hp,np⟩ := mem_filter.mp hp
  obtain ⟨e,⟨he,rfl⟩,_⟩ := a.edge_for hp
  have := a.off_size he
  obtain ⟨w,hw⟩ := card_eq_one.mp (show (e \ verts A).card = 1 by omega)
  have eq : insert w ((track g e).image g) = e := by
    rw [a.on_track he,← singleton_union,← hw,sdiff_union_inter]
  refine ⟨w,(mem_sdiff.mp (hw.symm ▸ mem_singleton_self w : w ∈ e \ verts A)).2,?_⟩
  rw [eq];exact ⟨he,rfl⟩

theorem single_arm (hp : {i} ∈ groups N A g) :
    ∃ S : Finset α, S.card = 2 ∧ Disjoint S (verts A) ∧ insert (g i) S ∈ N \ A := by
  obtain ⟨e,⟨he,eq⟩,_⟩ := a.edge_for hp
  have size := a.off_size he
  rw [eq,card_singleton] at size
  refine ⟨e \ verts A,by omega,sdiff_disjoint,?_⟩
  have on := a.on_track he
  rw [eq,image_singleton] at on
  rw [← singleton_union,on,union_comm,sdiff_union_inter]
  exact he

end JSP621.Score.FiveFrame
