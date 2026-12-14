module
public import JSP621.SharedBuild
public import JSP621.SharedData
public import JSP621.SharedModelBad
public import JSP621.SharedPairSum
public import JSP621.SharedFailure

/-! In the shared-row case only the even ports come with deletion
certificates. Reverse a test whose first port is odd. This preserves
the rank alternatives and interchanges the two ends of the tested
opposition. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block Obstruction FiveFrame Exterior
variable {α : Type*} [DecidableEq α] {H G A D : System α} {T : Finset α}
  {g σ : ℕ → α} {p : ℕ → Finset α}

private theorem reverse_test {a b c d : ℕ} (u : testColumns G p d c b a) : testColumns G p a b c d := by
  have s : ({d,c,b} : Finset ℕ) = {b,c,d} := by ext;simp;tauto
  have t : ({c,b,a} : Finset ℕ) = {a,b,c} := by ext;simp;tauto
  have z : ({d,c,b,a} : Finset ℕ) = {a,b,c,d} := by ext;simp;tauto
  unfold testColumns at u ⊢
  rw [z,s,t] at u
  rcases u with m|l|l|l|⟨x,y,u,v,pd,pc,pb,pa⟩
  · exact Or.inl m.symm
  · exact Or.inr (Or.inr (Or.inl l))
  · exact Or.inr (Or.inl l)
  · exact Or.inr (Or.inr (Or.inr (Or.inl l)))
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v,u,y,x,pa.trans (pair_comm ..),pb.trans (pair_comm ..),
    pc.trans (pair_comm ..),pd.trans (pair_comm ..)⟩)))

namespace SharedRow
variable {τ : ℕ → ℕ}
local notation "N" => insert T G
local notation "R" => del (insert T G) (verts A)
local notation "P" => offPair (insert T G) A g
local notation "E" => ({0,2,4} : Finset ℕ)
local notation "O" => ({1,3,5} : Finset ℕ)
local notation "rev" => (Board.ab ∘ Board.flip)

private theorem orient (lab : Label five five τ) (perm : rim.image τ = rim) :
    (E).image τ = E ∨ (E).image (τ ∘ rev) = E := by
  have images : ∀ S ∈ five, S ⊆ rim → S.image τ = E ∨ S.image τ = O := by
    intro S hs sr
    exact (show ∀ Z ∈ five, Z ⊆ rim → Z = E ∨ Z = O by decide) _ (lab.edge hs)
      ((image_mono τ sr).trans perm.subset)
  rcases images E (by decide) (by decide) with h|h
  · exact Or.inl h
  right
  rw [←image_image,show (E).image rev = O by decide]
  apply (images O (by decide) (by decide)).resolve_right
  intro eq
  have cover : (E ∪ O).image τ = rim := by rw [show E ∪ O = rim by decide,perm]
  rw [image_union,h,eq,union_self] at cover
  exact (by decide : O ≠ rim) cover

variable (d : SharedRow H G A D T g)
include d

theorem relabel (lab : Label five five τ) (keep : (E).image τ = E) :
    SharedRow H G A D T (g ∘ τ) := by
  refine ⟨d.first,d.tr,d.rob,lab.comp d.label,d.sub,?_,d.sd,d.other,d.ed,d.vd,d.degrees⟩
  have eq := congrArg (Finset.image g) keep
  simpa only [image_image,image_insert,image_singleton,Function.comp_apply] using
    (show T = ((E).image τ).image g by rw [eq,d.row];simp)

private theorem sep (a : SharedFrame N A g) : Disjoint (P 0) (P 3) := by
  have t := d.on (by decide : 0 ∈ E)
  have sz := d.tr.small
  obtain ⟨_,_,cr,co,_⟩ := d.delete t
  exact a.apart d.first (by omega) d.tr.val d.joined d.safe
    ⟨d.tr.erase t,cr,co⟩ (d.robust t)

private theorem direct (a : SharedFrame N A g) : testColumns R P 0 1 2 3 := by
  have r := d.relabel Board.sym_ab.1 (by decide)
  have s : Disjoint (P 1) (P 2) :=
    (r.sep (a.relabel Board.sym_ab.1 Board.sym_ab.2)).symm
  have sz := d.tr.small
  exact a.failure (d.sep a) s (a.bad d.first (by omega) d.tr.val d.joined d.safe d.rob)

private theorem direct_test (a : SharedFrame N A g) (lab : Label five five τ)
    (perm : rim.image τ = rim) (keep : (E).image τ = E) :
    testColumns R P (τ 0) (τ 1) (τ 2) (τ 3) := by
  have u := (d.relabel lab keep).direct (a.relabel lab perm)
  simp only [testColumns,lines,off_comp,image_insert,image_singleton] at u
  exact u

omit d in
private theorem base_rank (a : SharedFrame N A g) : 0 ≤ rank R ∅ := by
  have cl := a.exterior_class
  have base : 0 ≤ rank R ∅ := by
    obtain ⟨J,hj,h⟩ := rank_attained R ∅
    rw [h,Exterior.weight,union_empty]
    rcases J.eq_empty_or_nonempty with rfl|ne
    · simp [support]
    have low := sparse_count (cl.1.mono hj) (cl.sub hj).2.1 ne
    change J.card + 2 ≤ (support J).card at low
    omega
  exact base

private theorem tests (a : SharedFrame N A g) (τ : ℕ → ℕ) (lab : Label five five τ)
    (perm : rim.image τ = rim) : testColumns R P (τ 0) (τ 1) (τ 2) (τ 3) := by
  rcases orient lab perm with keep|keep
  · exact d.direct_test a lab perm keep
  have lab' : Label five five (τ ∘ rev) := (Board.sym_flip.1.comp Board.sym_ab.1).comp lab
  have perm' : rim.image (τ ∘ rev) = rim := by
    rw [←image_image,←image_image,Board.sym_flip.2,Board.sym_ab.2,perm]
  have r := d.direct_test a lab' perm' keep
  change testColumns R P (τ 3) (τ 2) (τ 1) (τ 0) at r
  exact reverse_test r

theorem no_frame (a : SharedFrame N A g) : False := by
  have cl := a.exterior_class
  apply d.no_board
  refine ⟨base_rank a,fun i hi => rank_pair cl.1 cl.2.1 (a.single hi).1,
    fun _ hi _ hj eq => Classical.byContradiction fun ne => a.distinct hi hj ne eq,
    fun I sub => joint_rank d.label d.sub (fun _ s => d.tr.gap s) P
      (fun i hi => ⟨sub hi,(a.single (sub hi)).2⟩),?_⟩
  exact d.tests a

theorem not_cubic (cub : ∀ x ∈ verts A, deg N x = 3) : False := d.no_frame (d.frame cub)

end SharedRow
end JSP621.Score
