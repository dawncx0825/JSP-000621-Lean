module
public import JSP621.DegreeFour
public import JSP621.ColumnFinish
public import JSP621.SharedRow

/-! Only the common-row case can occur in a first failure. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {H G : System α} {T : Finset α}

theorem FirstQ.shared_only (h : FirstQ H) :
    ∃ G f l x y t, Terminal H G f l x y t ∧ Blank H ∧ value unitCost H = 2 ∧
      3 ≤ (terminals f l x y).card ∧
      ∀ T ⊆ terminals f l x y, T.card = 3 →
        ∃ A D g, SharedRow H G A D T g := by
  obtain ⟨z,eq,_,_,G,f,l,x,y,t,a,_,_,_,lo,_,_⟩ := h.terminal_only
  refine ⟨G,f,l,x,y,t,a,z,eq,lo,?_⟩
  intro T ts k
  have d := (a.insertion h z eq ts k).1
  have rob := a.robust_triple h z eq ts k
  obtain ⟨A,sa,g,la⟩ := d.has_five a h h.joint rob
  have cp : Copy A := ⟨five,by simp,g,la⟩
  have ta := d.essential sa (cp.not_class (Subset.refl _))
  rcases cp.split d h rob sa with ok | ⟨_,D,sd,cd,ed,vd,dd⟩
  · have fr := la.frame a h h.joint eq ts k sa ok
    have host := fr.host d h rob ok
    obtain ⟨p,u⟩ := host.has_column fr a z eq ta
    exact (ColumnEdit.impossible u host (a.outside_four h z eq ta)).elim
  refine ⟨A,D,SharedRow.of_raw h d rob sa la ta sd ?_ ed vd dd⟩
  rcases cd with ⟨S,hs,p,b⟩|c
  · rw [mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl
    · exact Or.inl ⟨p,b⟩
    exact (b.no_six a h h.joint d rob sd).elim
  exact Or.inr c

theorem shared_of_failure (neg : ¬ Erdos757.Target) :
    ∃ (H G A D : System ℝ), ∃ T g, SharedRow H G A D T g ∧
      (∀ u ∈ verts (insert T G), u ∉ T → deg (insert T G) u ≤ 4) := by
  obtain ⟨H,h⟩ := firstQ_of_failure neg
  obtain ⟨G,f,l,x,y,t,a,z,eq,lo,all⟩ := h.shared_only
  obtain ⟨T,ts,k⟩ := exists_subset_card_eq lo
  obtain ⟨A,D,g,d⟩ := all T ts k
  exact ⟨H,G,A,D,T,g,d,fun u hu nu => a.outside_four h z eq
    (mem_singleton_self T) u hu (by simpa [verts_singleton] using nu)⟩

end JSP621.Score
