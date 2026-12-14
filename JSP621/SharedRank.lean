module
public import JSP621.RimHigh
public import JSP621.SharedRow

/-! The final rank obstruction of §15.3 in a single argument.
On any board one parity of the cycle has rank at least four. A
second obstruction sharing the row forces rank at most three
on that parity, whether it is a circuit or a five-edge copy. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction FiveFrame Exterior
variable {α : Type*} [DecidableEq α] {B : System α} {p : ℕ → Finset α}

namespace Board
local notation "E" => ({0,2,4} : Finset ℕ)
variable (q : Board B p)
include q

private theorem even_twin (t : Twin p) : 4 ≤ lines B p E := by
  obtain ⟨a,b,c,d,e,hi,p0,_,p2,_,p4,_⟩ := q.letters t
  have sub : ({a,b,c,d,e} : Finset α) ⊆ insert c ((E).biUnion p) := by
    simp only [biUnion_insert,singleton_biUnion,p0,p2,p4,subset_iff,mem_union,mem_insert,mem_singleton]
    tauto
  have lo := (rank_mono B sub).trans (add_point_le B _ _)
  unfold lines
  omega

private theorem both (sm : lines B p E < 4) :
    Meet B (p 0) (p 3) ∧ Meet B (p 1) (p 2) := by
  apply (q.alternatives q.span).resolve_right
  intro bad
  rcases q.twin bad with t|t
  · exact sm.not_ge (q.even_twin t)
  have le := (q.perm sym_ab).even_twin t
  rw [image,show (E).image ab = E by decide] at le
  exact sm.not_ge le

theorem even_rank : 4 ≤ lines B p E := by
  by_contra! sm
  obtain ⟨m03,m12⟩ := q.both sm
  obtain ⟨m05,m14⟩ := (q.perm sym_ac).both (by rw [image,show (E).image ac = E by decide];exact sm)
  obtain ⟨m25,m34⟩ := (q.perm sym_bc).both (by rw [image,show (E).image bc = E by decide];exact sm)
  have pre : ∀ i ∈ E, p i ⊆ (E).biUnion p := fun _ hi => subset_biUnion_of_mem p hi
  have h1 := m12.symm.generate (show Meet B (p 1) (p 4) from m14).symm
    (fun e => absurd (q.diff (by decide : 2 ∈ rim) (by decide : 4 ∈ rim) e) (by decide))
    (q.unit 2 (by decide)) (q.unit 4 (by decide)) (pre _ (by decide)) (pre _ (by decide))
  have h3 := m03.generate (show Meet B (p 3) (p 4) from m34).symm
    (fun e => absurd (q.diff (by decide : 0 ∈ rim) (by decide : 4 ∈ rim) e) (by decide))
    (q.unit 0 (by decide)) (q.unit 4 (by decide))
    ((pre 0 (by decide)).trans (subset_union_left (s₂:=p 1))) ((pre 4 (by decide)).trans subset_union_left)
  have lower := (q.high m34 m14 m05 m25).trans
    (mono B p (show ({0,1,2,3} : Finset ℕ) ⊆ insert 3 (insert 1 E) by decide))
  rw [lines,biUnion_insert,biUnion_insert,union_comm (p 1),union_comm (p 3),h3,h1] at lower
  unfold lines at sm
  omega

end Board
namespace SharedRow
variable {H G A D : System α} {T : Finset α} {g : ℕ → α}
local notation "N" => insert T G
local notation "R" => del (insert T G) (verts A)
local notation "P" => offPair (insert T G) A g
local notation "E" => ({0,2,4} : Finset ℕ)
variable (d : SharedRow H G A D T g)
include d

theorem even_low : lines R P E ≤ 3 := by
  have sub : del D T ⊆ R := by
    intro e he
    obtain ⟨ed,di⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨d.sd ed,disjoint_left.mpr fun x xe xa =>
      disjoint_left.mp di xe (d.vd ▸ mem_inter.mpr ⟨xa,mem_verts_of_mem ed xe⟩)⟩
  have low : (verts D).card ≤ D.card + 2 := by
    rcases d.other with ⟨f,lab⟩|c
    · rw [←lab.points,←lab.card];decide
    exact c.bad.le
  have removed : D \ del D T ⊆ insert T ((E).image fun i => insert (g i) (P i)) := by
    intro e he
    obtain ⟨ed,ne⟩ := mem_sdiff.mp he
    by_cases ea : e ∈ A
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp (d.ed ▸ mem_inter.mpr ⟨ea,ed⟩)))
    obtain ⟨x,xe,xt⟩ := not_disjoint_iff.mp (fun dis => ne (mem_filter.mpr ⟨ed,dis⟩))
    have on : x ∈ (E).image g := by rw [d.row] at xt;simpa using xt
    obtain ⟨i,hi,rfl⟩ := mem_image.mp on
    exact mem_insert_of_mem (mem_image.mpr ⟨i,hi,(d.unique xt).unique
      ⟨(d.edge hi).1,mem_insert_self _ _⟩ ⟨mem_sdiff.mpr ⟨d.sd ed,ea⟩,xe⟩⟩)
  have ct := (card_le_card removed).trans (card_insert_le _ _)
  have ct' := card_image_le (s:=E) (f:=fun i => insert (g i) (P i))
  rw [show (E).card = 3 by decide] at ct'
  have := card_sdiff_add_card_eq_card (del_subset D T)
  have cut : support (del D T) ∪ (E).biUnion P ⊆ verts D \ T := by
    refine union_subset ?_ (biUnion_subset.mpr fun _ hi => (d.edge hi).2.2.2.2)
    intro x hx
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp hx
    obtain ⟨ed,dis⟩ := mem_filter.mp he
    exact mem_sdiff.mpr ⟨mem_verts_of_mem ed xe,disjoint_left.mp dis xe⟩
  have := card_le_card cut
  have := card_sdiff_add_card_eq_card (show T ⊆ verts D from fun _ ht => mem_verts_of_mem d.td ht)
  have := d.three
  apply (rank_le sub _).trans
  unfold Exterior.weight
  omega

theorem no_board (q : Board R P) : False := by
  have := d.even_low
  have := q.even_rank
  omega

end SharedRow
end JSP621.Score
