module
public import JSP621.LastPlacement
public import JSP621.PriorCollapse
public import JSP621.NoDouble
public import JSP621.RawPairs

/-! Closing the two-contact argument with a single earlier obligation.
This includes the value-two case, using only the defective-pair assertion
at excess one in smaller systems in addition to numerical minimality. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H : System α}

theorem Prior.last (h : Prior H) (z : Blank H) (hi : 2 ≤ value unitCost H)
    (ip : PriorPairs H) {k : Fin 3} {g : ℕ → α}
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (he : (contacts H k g).card = 2) :
    value unitCost H = 2 ∧ (verts H).card = 14 ∧ H.card = 12 ∧ Compatible H := by
  have hn := h.cl.1.edges_nonempty
  have h3 : ∀ e ∈ H, e.card ≤ 3 := fun _ hm => (h.cl.1.1.card3 _ hm).le
  have bg : ∀ P, Family H H P → (amount H P : ℤ) + 4 ≤ 2 * value unitCost H := by
    intro P hp
    rw [z P hp]
    omega
  have hd := core_two_drop unitCost (fun _ _ => le_rfl) h.co hn h.cr h3 bg h.ih hg hb he
  obtain ⟨f,l,i,j,ar⟩ :=
    core_two_arms unitCost (fun _ _ => le_rfl) h.co hn h.cr h3 bg h.ih hg hb he
  obtain ⟨t,_,d⟩ := Leaf.of_arms ar hg he hd.ge
  let M := Leaf.swap (del H (inside g)) f l (g i) (g j) t
  obtain ⟨cl,sm⟩ := Leaf.swap_closed ar hg hb h.cl d
  have mlt : size M < size H := by unfold M; omega
  obtain ⟨r,c,core⟩ := Leaf.PriorStep.collapse h z hi ar hg hb d hd (ip H h.cl le_rfl)
  obtain ⟨P,hp⟩ := exists_maximizing M M
  have st : Step M M P := ⟨cl.1,c,r,fun C sc =>
    h.smaller M cl mlt C sc.1,hp⟩
  obtain ⟨eqH,eqM,a,heq,full⟩ :=
    Leaf.rigid ar hb hg h3 hn d hd hi z (O := M) core P hp
  have av : Valid M M a := hp.1.1 _ (by rw [heq]; simp)
  have gap2 : gap M P = 2 := by
    change value unitCost M = 2 at eqM
    change score M a.1 a.2 = 2 at full
    unfold gap excess amount total
    rw [heq,sum_singleton,full,eqM]
    decide
  have en := Leaf.end_capture ar hb hg z d (M := M) rfl av full
  have tc := Leaf.last_cost ar hd d rfl st gap2 (ip M cl mlt.le) av full en
  obtain ⟨v,hs⟩ := Leaf.transfer_occ ar hb d (Subset.refl M) av
  exact ⟨eqH,Leaf.opposed h.cl.1 hi tc hg hb v hs⟩


theorem FirstQ.prior_exception {M : System α} (h : FirstQ M) (cl : ClassQ H)
    (cr : Critical H) (co : Connected H) (sm : size H ≤ size M)
    (z : Blank H) (hi : 2 ≤ value unitCost H) :
    Robust H ∨ (verts H).card = 14 ∧ H.card = 12 := by
  have pr : Prior H := ⟨cl,co,cr,fun B cb sz => h.smaller B cb (sz.trans_le sm)⟩
  have ip : PriorPairs H := fun B cb sz => h.pairs B cb (sz.trans sm)
  apply or_iff_not_imp_left.mpr
  intro bad
  unfold Robust at bad
  push Not at bad
  obtain ⟨a,ha,low⟩ := bad
  have := z.low ha
  have he : (positions (H \ a.1) a.2).card = 2 := by omega
  obtain ⟨_,hb,k,g,hg,hE,hI⟩ := ha
  rw [hE] at hb
  rw [hE,hI] at he
  obtain ⟨_,n,m,_⟩ := pr.last z hi ip hg hb he
  exact ⟨n,m⟩
end JSP621.Score
