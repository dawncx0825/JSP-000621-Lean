module
public import JSP621.JointFinish
public import JSP621.QEnd

/-! A first failure forces a five-edge copy on every terminal triple. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {H G : System α} {T f l : Finset α} {x y t : α}

def FiveCase (H : System α) : Prop :=
  ∃ G f l x y t, Terminal H G f l x y t ∧ Blank H ∧ value unitCost H = 2 ∧
    Connected G ∧ value unitCost G = -4 ∧ terminals f l x y ⊆ verts G ∧
    3 ≤ (terminals f l x y).card ∧ (terminals f l x y).card ≤ 4 ∧
    ∀ T ⊆ terminals f l x y, T.card = 3 → TerminalTriple H G T ∧ Robust (insert T G) ∧
      ∃ A ⊆ insert T G, ∃ g, Label five A g ∧ T ∈ A ∧
        (FiveFrame (insert T G) A g ∨
         ∃ D ⊆ insert T G, ((∃ p, Label five D p) ∨ Circuit (insert T G) D) ∧
           A ∩ D = {T} ∧ verts A ∩ verts D = T ∧
           ∀ v ∈ T, deg A v = 2 ∧ deg D v = 2 ∧ deg (insert T G) v = 3)

theorem FirstQ.five_only (h : FirstQ H) : FiveCase H := by
  obtain ⟨z,eq,_,_,G,f,l,x,y,t,a,co,val,sub,lo,hi,_⟩ := h.terminal_only
  refine ⟨G,f,l,x,y,t,a,z,eq,co,val,sub,lo,hi,?_⟩
  intro T ts k
  have d := (a.insertion h z eq ts k).1
  have rob := a.robust_triple h z eq ts k
  obtain ⟨A,sa,g,la⟩ := d.has_five a h h.joint rob
  have cp : Copy A := ⟨five,by simp,g,la⟩
  refine ⟨d,rob,A,sa,g,la,d.essential sa (cp.not_class (Subset.refl _)),?_⟩
  rcases cp.split d h rob sa with ok | ⟨_,D,sd,cd,ed,vd,dd⟩
  · exact Or.inl (la.frame a h h.joint eq ts k sa ok)
  refine Or.inr ⟨D,sd,?_,ed,vd,dd⟩
  rcases cd with ⟨S,hs,p,b⟩|c
  · rw [mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl
    · exact Or.inl ⟨p,b⟩
    exact (b.no_six a h h.joint d rob sd).elim
  exact Or.inr c

theorem five_of_failure (neg : ¬ Erdos757.Target) :
    ∃ H : System ℝ, FirstQ H ∧ FiveCase H := by
  obtain ⟨H,h⟩ := firstQ_of_failure neg
  exact ⟨H,h,h.five_only⟩

theorem target_of_five (exclude : ∀ H : System ℝ, FirstQ H → FiveCase H → False) :
    Erdos757.Target := by
  by_contra neg
  obtain ⟨H,h,c⟩ := five_of_failure neg
  exact exclude H h c
end JSP621.Score
