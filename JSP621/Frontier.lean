module
public import JSP621.TerminalInsert
public import JSP621.MixedCut
public import JSP621.MergeFinish

/-! Joint reduction from the original supremum to local configurations.
Each alternative is a necessary condition on a first failure. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H : System α}

def PositiveCase (H : System α) : Prop :=
  ∃ B ⊆ H, ∃ K a P Q D, ThreeBoundary B K a P Q D ∧
    (¬ ThreeBlocks K Q Prod.snd ∨
      ∃ b f, MixedEnds B K a b f P Q D ∧ score B a.1 a.2 = 1)

def TerminalCase (H : System α) : Prop :=
  Blank H ∧ value unitCost H = 2 ∧ Robust H ∧ ¬ Compatible H ∧
    ∃ G f l x y t, Terminal H G f l x y t ∧ Connected G ∧ value unitCost G = -4 ∧
      terminals f l x y ⊆ verts G ∧ 3 ≤ (terminals f l x y).card ∧
      (terminals f l x y).card ≤ 4 ∧ (∀ w ∈ terminals f l x y, ¬ Available G w) ∧
      ∀ T ⊆ terminals f l x y, T.card = 3 → ¬ ClassQ (insert T G)

def CubicCase (H : System α) : Prop :=
  Blank H ∧ value unitCost H = 3 ∧ Robust H ∧ Compatible H ∧
    (∀ x ∈ verts H, deg H x = 2 ∨ deg H x = 3) ∧
    ∃ x ∈ verts H, deg H x = 3 ∧ NearLow H x ∧ ¬ Merge.Cross H x ∧
      (P3One H (del H {x}) ∨ P3Two H (del H {x}))

theorem FirstQ.frontier (h : FirstQ H) : PositiveCase H ∨ TerminalCase H ∨ CubicCase H := by
  classical
  by_cases z : Blank H
  · right
    obtain ⟨P,hp⟩ := exists_maximizing H H
    have rob := h.three_contacts z
    have st := h.step hp
    have lo := gap_of_no_score h.fail z P hp.1
    have hi := st.sharp_upper rob h.cl.2.1
    have ev : gap H P = 2 * value unitCost H := by simp [gap,excess,z P hp.1]
    by_cases high : 3 ≤ value unitCost H
    · right
      have eq : value unitCost H = 3 := by omega
      have act : ¬ (∀ x ∈ verts H, deg H x = 3 → NearLow H x → Merge.Cross H x) := Merge.no_cross h z eq
      push Not at act
      obtain ⟨x,hx,dx,n,nc⟩ := act
      exact ⟨z,eq,rob,st.compatible (by omega),h.p3_degrees z eq,x,hx,dx,n,nc,
        h.p3_pieces z eq hx dx n⟩
    left
    have eq : value unitCost H = 2 := by omega
    have inc : ¬ Compatible H := by
      intro c
      apply h.fail
      intro Q hq
      rw [z Q hq.1]
      exact ⟨Or.inr ⟨eq,rfl,c⟩,by simp [excess,eq]⟩
    have ex : ∃ t ∈ verts H, deg H t = 1 := by
      by_contra! none
      have d : ∀ t ∈ verts H, 2 ≤ deg H t := fun t ht => by
        have := one_le_deg ht
        have := none t ht
        omega
      exact inc fun x hx y hy => st.sharp_pair rob eq.ge hx hy (d _ hx) (d _ hy)
    obtain ⟨t,ht,dt⟩ := ex
    obtain ⟨e,he,te⟩ := in_verts_iff.mp ht
    obtain ⟨x,y,_,exy⟩ := card_eq_two.mp (show (e.erase t).card = 2 by
      rw [card_erase_of_mem te,h.cl.1.1.card3 _ he])
    have tri : ({t,x,y} : Finset α) ∈ H := by rw [← exy,insert_erase te];exact he
    obtain ⟨G,f,l,a⟩ := h.terminal z eq tri dt
    obtain ⟨co,_,vg,s,m,n,u⟩ := a.exterior h.cl.1 eq
    exact ⟨z,eq,rob,inc,G,f,l,x,y,t,a,co,vg,s,m,n,u,fun _ ts => a.no_insert h z eq ts⟩
  left
  obtain ⟨B,s,K,a,P,Q,D,b,alt⟩ := h.positive_split z
  refine ⟨B,s,K,a,P,Q,D,b,alt.imp_right ?_⟩
  intro m
  obtain ⟨c,f,hc⟩ := b.geometry m
  exact ⟨c,f,hc,hc.defective⟩

theorem frontier_of_failure (neg : ¬ Erdos757.Target) :
    ∃ H : System ℝ, FirstQ H ∧ (PositiveCase H ∨ TerminalCase H ∨ CubicCase H) := by
  obtain ⟨H,h⟩ := firstQ_of_failure neg
  exact ⟨H,h,h.frontier⟩

end JSP621.Score
