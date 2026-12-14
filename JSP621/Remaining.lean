module
public import JSP621.LeafRetain
public import JSP621.LeafPresent
public import JSP621.TieReduction

/-! A necessary list of obstructions to the exact real answer.
All hypotheses about earlier systems are discharged by minimization. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H : System α} {P : Finset (Occ α)}

theorem FirstQ.robust (h : FirstQ H) (z : Blank H) (high : 3 ≤ value unitCost H) :
    Robust H := by
  intro a ha
  have hl := z.low ha
  by_contra! sm
  have he : (positions (H \ a.1) a.2).card = 2 := by omega
  obtain ⟨_,hb,k,g,hg,hE,hI⟩ := ha
  rw [hE] at hb
  rw [hE,hI] at he
  have hn := h.cl.1.edges_nonempty
  have h3 : ∀ e ∈ H, e.card ≤ 3 := fun _ hm => (h.cl.1.1.card3 _ hm).le
  have gap := gap_of_no_score h.fail z
  have hd := core_two_drop unitCost (fun _ _ => le_rfl) h.co hn h.cr h3 gap h.ih hg hb he
  obtain ⟨f,l,i,j,ar⟩ :=
    core_two_arms unitCost (fun _ _ => le_rfl) h.co hn h.cr h3 gap h.ih hg hb he
  obtain ⟨t,_,d⟩ := Leaf.of_arms ar hg he hd.ge
  obtain ⟨cl,sm⟩ := Leaf.swap_closed ar hg hb h.cl d
  let M := Leaf.swap (del H (inside g)) f l (g i) (g j) t
  have mlt : size M < size H := by unfold M; omega
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical cl.1.edges_nonempty
  have hn' := (cl.1.mono hk).edges_nonempty
  have keep := Leaf.retain h z (by omega) ar hg hb d hd K hk tk ck
  exact Leaf.tab_present ar hb hg h.cl.1 h.co h.cr d hd high z h.ih K hk tk ck keep
    (fun S hs _ => h.smaller M cl mlt S ((isClosedIn_of_mem_comps hs).1.trans hk)
      (ck.component hn' hs) (component_connected hn' hs))

theorem two_defects (hp : Maximizing H H P) (he : gap H P = 2)
    {a : Occ α} (ha : a ∈ P) (h1 : score H a.1 a.2 = 1) :
    ∃ b ∈ P, b ≠ a ∧ score H b.1 b.2 = 1 := by
  by_contra! no
  have hs : amount H P = 1 + (P.erase a).card * 2 := by
    unfold amount total
    rw [← add_sum_erase _ _ ha,h1]
    have f : ∀ b ∈ P.erase a, score H b.1 b.2 = 2 := by
      intro b hb
      obtain ⟨hne,hb⟩ := mem_erase.mp hb
      have := no b hb hne
      have := hp.2.1 b hb
      have : score H b.1 b.2 ≤ 2 := Nat.sub_le _ _
      omega
    rw [sum_congr rfl f,sum_const,smul_eq_mul]
  unfold gap excess at he
  omega

def Trouble (H : System α) : Prop :=
  (∃ P, Maximizing H H P ∧ gap H P = 2 ∧
    ∃ a ∈ P, ∃ b ∈ P, b ≠ a ∧ score H a.1 a.2 = 1 ∧ score H b.1 b.2 = 1) ∨
  (∃ C ⊂ H, Critical C ∧ Connected C ∧
    ∀ Q, Maximizing H C Q → PairFailure unitCost C Q) ∨
  (Blank H ∧ value unitCost H = 2 ∧ ¬ Compatible H ∧
    ((∃ x ∈ verts H, deg H x = 1) ∨
     ∃ a, Valid H H a ∧ (positions (H \ a.1) a.2).card = 2)) ∨
  (Blank H ∧ value unitCost H = 3 ∧ Robust H ∧ Compatible H ∧
    ∀ x ∈ verts H, 2 ≤ deg H x ∧ deg H x ≤ 4)

theorem FirstQ.trouble (h : FirstQ H) : Trouble H := by
  classical
  rcases h.cases with ⟨z,lo,_,inc,hi⟩|⟨P,hp,eg,a,ha,h1⟩
  · right; right
    obtain ⟨P,hp⟩ := exists_maximizing H H
    have st := h.step hp
    by_cases high : 3 ≤ value unitCost H
    · have rob := h.robust z high
      have := st.sharp_upper rob h.cl.2.1
      refine Or.inr ⟨z,by omega,rob,(hi high).1,?_⟩
      intro x hx
      have := st.sharp_bound rob hx
      exact ⟨(hi high).2 x hx,by omega⟩
    have eq : value unitCost H = 2 := by omega
    refine Or.inl ⟨z,eq,inc eq,?_⟩
    by_cases r : Robust H
    · left
      by_contra! none
      have hd : ∀ x ∈ verts H, 2 ≤ deg H x := fun x hx => by
        have := one_le_deg hx
        have := none x hx
        omega
      exact inc eq (fun x hx y hy => st.sharp_pair r lo hx hy (hd x hx) (hd y hy))
    unfold Robust at r
    push Not at r
    obtain ⟨a,ha,lt⟩ := r
    have := z.low ha
    exact Or.inr ⟨a,ha,by omega⟩
  rcases eg with e2|e3
  · obtain ⟨b,hb,ne,hb1⟩ := two_defects hp e2 ha h1
    exact Or.inl ⟨P,hp,e2,a,ha,b,hb,ne,h1,hb1⟩
  right; left
  by_contra! neg
  have ip : ∀ C ⊂ H, Critical C → Connected C → ∃ Q, Maximizing H C Q ∧
      (excess (value unitCost C) (amount C Q) = 1 → DefectivePairs C Q Prod.fst Prod.snd) := by
    intro C s r co
    obtain ⟨Q,hq,n⟩ := neg C s r co
    exact ⟨Q,hq,fun he => Classical.byContradiction fun b => n ⟨he,b⟩⟩
  have := scored_two unitCost (fun _ _ => le_rfl) h.co h.cl.1.edges_nonempty h.cr
    (fun _ he => (h.cl.1.1.card3 _ he).le) h.ih ip hp ⟨a,ha⟩
  unfold gap at e3
  omega

theorem obstruction (neg : ¬ Erdos757.Target) : ∃ H : System ℝ, FirstQ H ∧ Trouble H := by
  obtain ⟨H,h⟩ := firstQ_of_failure neg
  exact ⟨H,h,h.trouble⟩

theorem target_of_exclusion (close : ∀ H : System ℝ, FirstQ H → Trouble H → False) :
    Erdos757.Target := by
  by_contra neg
  obtain ⟨H,h,t⟩ := obstruction neg
  exact close H h t

end JSP621.Score
