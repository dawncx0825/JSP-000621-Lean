module
public import JSP621.FiveRank
public import JSP621.FiveModelShape
public import JSP621.MixClass

/-! Remove the lower row and its incident arms, then examine the
three remaining ports. This reduction is common to the last double
arm and to the six single arms. -/
@[expose] public section
namespace JSP621.Score.FiveFrame
open E757 PA757 Finset Block Obstruction Merge Five
variable {α : Type*} [DecidableEq α] {N A K J : System α} {g : ℕ → α}
  {e f : Finset α} {i : ℕ} {x : α}

theorem peel (lin : IsL3 N) (sub : K ⊆ N) (cl : ClassQ K)
    (leaf : ∀ e ∈ N, e ∉ K → ∃ x ∈ e, ∀ f ∈ N, x ∈ f → f = e) : ClassQ N := by
  induction N using Finset.strongInductionOn with
  | _ N ih =>
    by_cases eq : N ⊆ K
    · exact cl.sub eq
    obtain ⟨e,he,no⟩ := not_subset.mp eq
    obtain ⟨x,xe,uniq⟩ := leaf e he no
    have en : N.erase e ⊆ N := erase_subset _ _
    have li : IsL3 (N.erase e) := ⟨fun _ h => lin.card3 _ (en h),
      fun _ h _ k => lin.linear _ (en h) _ (en k)⟩
    have cq := ih _ (erase_ssubset he) li
      (fun _ h => mem_erase.mpr ⟨fun q => no (q ▸ h),sub h⟩) (by
        intro r hr nr
        obtain ⟨y,yr,uy⟩ := leaf r (en hr) nr
        exact ⟨y,yr,fun _ h => uy _ (en h)⟩)
    have fresh : x ∉ verts (N.erase e) := by
      intro h
      obtain ⟨f,hf,xf⟩ := in_verts_iff.mp h
      exact (mem_erase.mp hf).1 (uniq f (en hf) xf)
    have added := cq.add_leaf fresh xe (lin.card3 e he)
      (fun _ h => lin.linear _ (en h) e he (mem_erase.mp h).1)
    rwa [insert_erase he] at added

structure Diagram (N A : System α) (g : ℕ → α) : Prop extends FiveFrame N A g where
  zero : {0} ∈ groups N A g
  one : {1} ∈ groups N A g
  two : {2} ∈ groups N A g
  d03 : Disjoint (offPair N A g 0) (offPair N A g 3)
  d12 : Disjoint (offPair N A g 1) (offPair N A g 2)

def trimmed (N A : System α) (g : ℕ → α) :=
  del (merged (N \ A) (g 0) (g 3)) (bot g)

def stem (N A : System α) (g : ℕ → α) :=
  del (trimmed N A g) {g 1,g 2}

namespace Diagram
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "G" => trimmed N A g
local notation "L" => stem N A g
local notation "P" => offPair N A g
local notation "V" => top g
local notation "B" => del N (verts A)
variable (d : Diagram N A g)
include d

theorem disjoint_rows : Disjoint V (bot g) := by
  apply disjoint_left.mpr
  intro x ht hb
  simp only [top,bot,mem_insert,mem_singleton] at ht hb
  rcases ht with rfl|rfl|rfl <;> rcases hb with h|h|h <;>
    exact (pair_ne d.toFiveFrame (by decide) (by decide) (by decide)) h

theorem identified : Leaves (N \ A) (g 0) (g 3) := by
  refine ⟨d.arm_deg (by decide),d.arm_deg (by decide),?_⟩
  intro u hu zu v hv zv
  obtain ⟨_,dis,arm⟩ := d.single d.zero
  have sh := (d.arm (i:=0) (by decide)).unique ⟨hu,zu⟩ ⟨arm,mem_insert_self _ _⟩
  have no : g 0 ∉ v := by
    intro hit
    have eq := (d.arm (i:=0) (by decide)).unique ⟨hv,hit⟩ ⟨arm,mem_insert_self _ _⟩
    rw [eq] at zv
    exact disjoint_left.mp dis ((mem_insert.mp zv).resolve_left
      (pair_ne d.toFiveFrame (by decide) (by decide) (by decide))) (d.point (by decide)).1
  rw [sh]
  apply disjoint_left.mpr
  intro x hx xv
  have xp := (mem_insert.mp hx).resolve_left (fun eq => no (eq ▸ xv))
  apply disjoint_left.mp d.d03 xp
  rw [offPair,d.arm_eq (by decide) hv zv]
  exact mem_sdiff.mpr ⟨xv,disjoint_left.mp dis xp⟩

theorem port_unique (hi : i ∈ ({1,2} : Finset ℕ)) (he : e ∈ R) (ie : g i ∈ e) :
    e = insert (g i) (P i) := by
  have ir : i ∈ rim := (show ({1,2} : Finset ℕ) ⊆ rim by decide) hi
  have grp : {i} ∈ groups N A g := by
    rcases mem_insert.mp hi with rfl|h
    · exact d.one
    rw [mem_singleton.mp h];exact d.two
  have ne : g i ≠ g 0 ∧ g i ≠ g 3 := by
    rcases mem_insert.mp hi with rfl|h
    · constructor <;> exact pair_ne d.toFiveFrame (by decide) (by decide) (by decide)
    rw [mem_singleton.mp h]
    constructor <;> exact pair_ne d.toFiveFrame (by decide) (by decide) (by decide)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  obtain ⟨_,dis,arm⟩ := d.single grp
  have eq := (d.arm ir).unique ⟨hu,original_mem ne.1 ie⟩ ⟨arm,mem_insert_self _ _⟩
  rw [eq,image_insert]
  have fix : ∀ y ∈ P i, send (g 0) (g 3) y = id y := fun y h =>
    ite_eq_right (fun eq : y = g 3 => disjoint_left.mp dis h (eq.symm ▸ (d.point (by decide)).1))
  rw [(image_congr fix).trans image_id,show send _ _ (g i) = g i from ite_eq_right ne.2]

theorem row_sub : V ∪ bot g ⊆ verts A := fun _ hx => ((model_load d.toFiveFrame).2 _ hx).1

theorem row_linear (he : e ∈ R) : (e ∩ V).card ≤ 1 := by
  by_cases h : ∃ i ∈ ({1,2} : Finset ℕ), g i ∈ e
  · obtain ⟨i,hi,h⟩ := h
    have grp : {i} ∈ groups N A g := by
      rcases mem_insert.mp hi with rfl|h
      · exact d.one
      rw [mem_singleton.mp h];exact d.two
    rw [d.port_unique hi he h]
    have sub : insert (g i) (P i) ∩ V ⊆ {g i} := by
      intro v hv
      obtain ⟨hm,hv⟩ := mem_inter.mp hv
      exact mem_singleton.mpr ((mem_insert.mp hm).resolve_right fun hp =>
        disjoint_left.mp (d.single grp).2.1 hp (d.row_sub (mem_union_left _ hv)))
    exact (card_le_card sub).trans (card_singleton _).le
  have sub : e ∩ V ⊆ {g 0} := by
    intro x hx
    obtain ⟨xe,xv⟩ := mem_inter.mp hx
    rcases mem_insert.mp xv with rfl|m
    · exact mem_singleton_self _
    rcases mem_insert.mp m with rfl|m
    · exact (h ⟨1,by decide,xe⟩).elim
    exact (h ⟨2,by decide,mem_singleton.mp m ▸ xe⟩).elim
  exact (card_le_card sub).trans (card_singleton _).le

theorem linear : IsL3 (insert V R) := by
  have lin := d.identified.linear (model_old_linear d.toFiveFrame)
  have p : g 0 ≠ g 1 := pair_ne d.toFiveFrame (by decide) (by decide) (by decide)
  have q : g 0 ≠ g 2 := pair_ne d.toFiveFrame (by decide) (by decide) (by decide)
  have r : g 1 ≠ g 2 := pair_ne d.toFiveFrame (by decide) (by decide) (by decide)
  exact IsL3_insert lin (by simp [top,p,q,r]) (fun _ he => d.row_linear he)

theorem smaller (bad : ¬ ClassQ (model N A g)) : ¬ ClassQ (insert V G) := by
  intro cl
  have sub : insert V G ⊆ insert V R := insert_subset_insert _ (del_subset _ _)
  have hv := peel d.linear sub cl (by
    intro e he no
    have er := (mem_insert.mp he).resolve_left fun h => no (h.symm ▸ mem_insert_self _ _)
    have nd : ¬ Disjoint e (bot g) := fun h => no (mem_insert_of_mem (mem_filter.mpr ⟨er,h⟩))
    obtain ⟨x,xe,xb⟩ := not_disjoint_iff.mp nd
    have xa := d.row_sub (mem_union_right _ xb)
    have ne : x ≠ g 0 := fun h => disjoint_right.mp d.disjoint_rows xb (h.symm ▸ mem_insert_self _ _)
    refine ⟨x,xe,fun f hf xf => ?_⟩
    rcases mem_insert.mp hf with rfl|hf
    · exact (disjoint_left.mp d.disjoint_rows xf xb).elim
    exact card_le_one.mp (model_low d.toFiveFrame xa ne) _ (mem_filter.mpr ⟨hf,xf⟩) _
      (mem_filter.mpr ⟨er,xe⟩))
  have fresh : g 6 ∉ verts (insert V R) := by
    rw [verts_insert,mem_union]
    exact not_or.mpr (model_six d.toFiveFrame)
  have botA : bot g ∈ A := by
    simpa only [bot,image_insert,image_singleton] using d.label.edge (show {6,4,5} ∈ five by decide)
  have low : ∀ e ∈ insert V R, (e ∩ bot g).card ≤ 1 := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · rw [disjoint_iff_inter_eq_empty.mp d.disjoint_rows,card_empty]; decide
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    have sub : u.image (send (g 0) (g 3)) ∩ bot g ⊆ u ∩ bot g := by
      intro x hx
      obtain ⟨xm,xb⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨original_mem (fun eq : x = g 0 => disjoint_right.mp d.disjoint_rows xb
        (eq.symm ▸ mem_insert_self _ _)) xm,xb⟩
    exact (card_le_card sub).trans (d.lin.linear _ (mem_sdiff.mp hu).1 _ (d.sub botA)
      (fun eq => (mem_sdiff.mp hu).2 (eq.symm ▸ botA)))
  apply bad
  rw [Five.model,insert_comm]
  exact hv.add_leaf fresh (mem_insert_self _ _) (d.lin.card3 _ (d.sub botA)) low

end Diagram
end JSP621.Score.FiveFrame
