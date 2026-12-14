module
public import JSP621.Joint
public import JSP621.CircuitShell

/-! In the deletion at a cubic point, the remaining all-defective
profile consists of three blocks. Match them to the three removed
edges using only the two surviving positions of each edge. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H N G C : System α}
  {T : Finset α} {x : α} {Q : Finset (Occ α)}

theorem EssentialHost.triple (h : EssentialHost N x) (dx : deg N x = 3)
    (cost : tau N = tau (del N {x}) + 1)
    (hq : Maximizing N (del N {x}) Q) (cnt : Q.card = 3)
    (yes : ThreeBlocks (del N {x}) Q Prod.snd) : False := by
  let B := del N {x}
  have s : B ⊆ N := del_subset _ _
  have large : ∀ a ∈ Q, 2 ≤ (positions (N \ B) a.2).card := by
    intro a ha
    have va := hq.1.1 a ha
    have hi := h.rob a (va.mono s)
    rw [positions_add s va.2.1] at hi
    have lo := hq.2.1 a ha
    change 0 < 2 - (positions (B \ a.1) a.2).card at lo
    omega
  have small : ∀ e ∈ N \ B, (e ∩ verts B).card ≤ 2 := by
    intro e he
    obtain ⟨en,eb⟩ := mem_sdiff.mp he
    have xe : x ∈ e := by_contra fun no => eb (mem_del_of_not_mem en no)
    have sub : e ∩ verts B ⊆ e.erase x := fun y hy =>
      mem_erase.mpr ⟨fun eq => disjoint_left.mp (disjoint_verts_del N {x})
        (mem_inter.mp hy).2 (mem_singleton.mpr eq),(mem_inter.mp hy).1⟩
    exact (card_le_card sub).trans (by rw [card_erase_of_mem xe,h.lin.card3 _ en])
  obtain ⟨f,inj,hf⟩ := match_positions (by decide : 0 < 2) (verts B) hq large small (Subset.refl _)
  have im : Q.image f = N \ B := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      exact (hf a ha).1
    have n : N.card = B.card + deg N x := card_eq_card_del_add_deg _ _
    rw [card_image_of_injOn inj,card_sdiff_of_subset s,cnt]
    omega
  obtain ⟨a,b,c,ab,ac,bc,abc⟩ := card_eq_three.mp cnt
  have ha : a ∈ Q := by rw [abc]; simp
  have hb : b ∈ Q := by rw [abc]; simp
  have hc : c ∈ Q := by rw [abc]; simp
  obtain ⟨u,hu⟩ := (hf a ha).2
  obtain ⟨v,hv⟩ := (hf b hb).2
  obtain ⟨w,hw⟩ := (hf c hc).2
  obtain ⟨U,tu,sub⟩ := yes a ha b hb c hc ab ac bc u (mem_inter.mp hu).2
    v (mem_inter.mp hv).2 w (mem_inter.mp hw).2
  have hit : IsTransversal N U := by
    intro e he
    by_cases eb : e ∈ B
    · exact tu.1 _ eb
    have hm : e ∈ Q.image f := im.symm ▸ mem_sdiff.mpr ⟨he,eb⟩
    rw [abc] at hm
    simp only [image_insert,image_singleton,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact ⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,sub (by simp)⟩⟩
    · exact ⟨v,mem_inter.mpr ⟨(mem_inter.mp hv).1,sub (by simp)⟩⟩
    exact ⟨w,mem_inter.mpr ⟨(mem_inter.mp hw).1,sub (by simp)⟩⟩
  have := tau_le_card hit
  have := tu.2
  omega

theorem EssentialHost.compatible_or_base (h : EssentialHost N x) (first : FirstQ H)
    (j : Joint H) (small : size N < size H) (ok : ClassQ (del N {x}))
    (hx : x ∈ verts N) (dx : deg N x = 3) (co : Connected (del N {x})) :
    Compatible (del N {x}) ∨ ∃ k g, LowBase N (del N {x}) x k g := by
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
  exact .inl alt.2.2

theorem Circuit.compatible (c : Circuit (insert T G) C) (a : TerminalTriple H G T)
    (f : F7Free (insert T G)) (q : QFree (insert T G))
    (first : FirstQ H) (j : Joint H) (rob : Robust (insert T G)) (hv : x ∈ verts C)
    (dv : deg (insert T G) x = 3) :
    Compatible (del (insert T G) {x}) ∧ tau (insert T G) = tau (del (insert T G) {x}) + 1 ∧
    Critical (del (insert T G) {x}) ∧ Connected (del (insert T G) {x}) ∧
    value unitCost (del (insert T G) {x}) = 2 := by
  have ok := c.essential a f q hv
  have h := a.host first rob ok
  have sm : size (insert T G) < size H := by have := a.small; omega
  have small := (size_sub (del_subset (insert T G) {x})).trans_lt sm
  have hx := verts_mono c.sub hv
  obtain ⟨cr,val,_,_,_,cut,_⟩ := h.clean_of_no_boundary hx dv (j.no_boundary first ok small.le)
  have co := (c.spans a ok dv).connected h.co h.hn h.cr dv cr
  refine ⟨?_,cut.drop,cr,co,val⟩
  rcases h.compatible_or_base first j sm ok hx dv co with yes|⟨k,g,d⟩
  · exact yes
  have miss := h.no_missing first sm ok dv d
  rcases d.classification miss with six|three
  · exact (d.six_false six f).elim
  have lo : ∀ z ∈ verts C, deg (insert T G) z ≤ 3 := fun z hz =>
    (a.host first rob (c.essential a f q hz)).subcubic (verts_mono c.sub hz)
  obtain ⟨supp,co'⟩ := c.after_delete a hv ((E757.deg_mono c.sub x).trans dv.le)
  exact (d.three_false miss three c.sub hv lo supp co').elim

theorem Circuit.shell_of_joint (c : Circuit (insert T G) C) (a : TerminalTriple H G T)
    (f : F7Free (insert T G)) (q : QFree (insert T G))
    (first : FirstQ H) (j : Joint H) (rob : Robust (insert T G)) :
    CubicShell (insert T G) C :=
  c.shell a f q first rob fun _ hx =>
    j.no_boundary first (c.essential a f q hx) ((size_sub (del_subset _ _)).trans
      (by have := a.small;omega))

end JSP621.Score
