module
public import JSP621.PriorLast
public import JSP621.FiveOnly

/-! Blankness follows from the cubic deletion dichotomy. A two-contact
block in a blank deletion would force fourteen vertices and twelve
edges there, contradicting the gap-one bound on the parent. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {H N G A : System α}
  {T : Finset α} {x : α} {g : ℕ → α}

theorem EssentialHost.blank_or_base (h : EssentialHost N x) (first : FirstQ H)
    (j : Joint H) (small : size N < size H) (ok : ClassQ (del N {x}))
    (hx : x ∈ verts N) (dx : deg N x = 3) (co : Connected (del N {x})) :
    Blank (del N {x}) ∨ ∃ k g, LowBase N (del N {x}) x k g := by
  let B := del N {x}
  have s : B ⊆ N := del_subset _ _
  have lt := (size_sub s).trans_lt small
  obtain ⟨cr,val,lost,cnt,c,d,_⟩ := h.clean_of_no_boundary hx dx (j.no_boundary first ok lt.le)
  obtain ⟨Q,hq⟩ := exists_maximizing N B
  have budget := h.rob.budget s hq
  have le : amount B Q ≤ 2 * Q.card := total_le_twice B Q Prod.fst Prod.snd
  change (incidences N B).card = 6 at cnt
  change value unitCost B = 2 at val
  have nn : Nonnegative unitCost N B := (nonnegative_iff hq).mpr (by unfold excess;omega)
  have num := h.ih B (Subset.refl _) cr co Q hq
  rcases num.1 with hi|alt
  · right
    apply h.intact_base dx hx cr val lost d.drop
    by_cases intact : ∃ a ∈ Q, score B a.1 a.2 = 2
    · obtain ⟨a,ha,full⟩ := intact
      exact ⟨co,a,hq.1.1 _ ha,full,nn⟩
    push Not at intact
    have one : ∀ a ∈ Q, score B a.1 a.2 = 1 := by
      intro a ha
      have := hq.2.1 a ha
      have := intact _ ha
      have : score B a.1 a.2 ≤ 2 := Nat.sub_le _ _
      omega
    have eq : amount B Q = Q.card := by
      unfold amount total
      rw [sum_congr rfl one,sum_const,smul_eq_mul,mul_one]
    unfold excess at hi
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Q.card by omega)
    have neq : 2 * value unitCost B - (amount B Q : ℤ) ≠ 2 :=
      fun e => intact a ha (num.2 e a ha)
    have st := h.toEssentialStage.step (Subset.refl _) cr co hq
    exact (h.triple dx d.drop hq (by omega) (j B ok lt Q st (by unfold gap excess;omega))).elim
  left
  intro P fam
  have lifted : Family N B P := ⟨fun a ha =>
    ⟨(fam.1 a ha).1.trans s,(fam.1 a ha).2⟩,fam.2⟩
  exact Nat.eq_zero_of_le_zero ((hq.2.2 _ lifted).trans alt.2.1.le)

theorem TerminalTriple.robust_of_blank (d : TerminalTriple H G T)
    (first : FirstQ H) (rob : Robust (insert T G)) (ok : ClassQ (del (insert T G) {x}))
    (hx : x ∈ verts (insert T G)) (dx : deg (insert T G) x = 3)
    (co : Connected (del (insert T G) {x})) (z : Blank (del (insert T G) {x})) :
    Robust (del (insert T G) {x}) := by
  have sm := d.small
  have s := del_subset (insert T G) {x}
  have small : size (del (insert T G) {x}) ≤ size H := (size_sub s).trans (by omega)
  obtain ⟨cr,val,lost,_⟩ := (d.host first rob ok).clean_of_no_boundary hx dx
    (first.joint.no_boundary first ok small)
  rcases first.prior_exception ok cr co small z val.ge with yes|⟨n,m⟩
  · exact yes
  have sv := card_sdiff_add_card_eq_card (verts_mono s)
  rw [lost,card_singleton] at sv
  have := d.gap (Subset.refl _) (insert_nonempty _ _)
  have := card_eq_card_del_add_deg (insert T G) x
  omega

theorem Copy.rim_robust (a : Copy A) (d : TerminalTriple H G T)
    (first : FirstQ H) (rob : Robust (insert T G)) (sa : A ⊆ insert T G)
    (ok : ∀ x ∈ verts A, ClassQ (del (insert T G) {x}))
    (hv : x ∈ verts A) (rim : deg A x = 2) (dv : deg (insert T G) x = 3) :
    Robust (del (insert T G) {x}) := by
  have h := d.host first rob (ok _ hv)
  have sm : size (insert T G) < size H := by have := d.small;omega
  have hx := verts_mono sa hv
  obtain ⟨_,_,_,co,_⟩ := a.rim_compatible d first first.joint rob sa ok hv rim dv
  apply d.robust_of_blank first rob (ok _ hv) hx dv co
  rcases h.blank_or_base first first.joint sm (ok _ hv) hx dv co with yes|⟨k,p,b⟩
  · exact yes
  have miss := h.no_missing first sm (ok _ hv) dv b
  rcases b.classification miss with six|three
  · exact (b.no_six six d first rob).elim
  have lo := fun x hx => (d.host first rob (ok x hx)).subcubic (verts_mono sa hx)
  obtain ⟨supp,co'⟩ := a.after_rim d.linear sa hv rim
  exact (b.three_false miss three sa hv lo supp co').elim

theorem FiveFrame.rim_robust (a : FiveFrame (insert T G) A g) (d : TerminalTriple H G T)
    (first : FirstQ H) (rob : Robust (insert T G))
    (ok : ∀ x ∈ verts A, ClassQ (del (insert T G) {x})) {i : ℕ} (hi : i ∈ rim) :
    Robust (del (insert T G) {g i}) := by
  have cp : Copy A := ⟨five,by simp,g,a.label⟩
  obtain ⟨v,r⟩ := a.point hi
  exact cp.rim_robust d first rob a.sub ok v r (a.cub _ v)
end JSP621.Score
