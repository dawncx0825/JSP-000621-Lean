module
public import JSP621.WeakNumerics
public import JSP621.WeakIntact
public import JSP621.LowContact

/-!
Numerical induction sufficient for the exact real target. The induction
step only needs to operate inside actual progression families on which
the proportional bound already holds for every subfamily.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block Erdos757EightFifteenths
variable {α : Type*} [DecidableEq α] {H C O : System α}

theorem paid_of_core (ha : InA H) (co : Connected H) (cr : Critical H)
    (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (ih : ∀ D ⊂ H, Critical D → Connected D → Core unitCost H D)
    (hs : C ⊂ H) (hcc : Critical C) (hc : Connected C) : Paid H C := by
  intro b hb hfree
  obtain ⟨P,hp⟩ := exists_maximizing H C
  have a := ha.mono hs.1
  have hi : Nonnegative unitCost H C → IntactPairs C P Prod.fst Prod.snd :=
    fun hpos => weak_intact unitCost (fun _ _ => le_rfl) hc a.edges_nonempty hcc
      (fun e he => (a.1.card3 e he).le) hpos (fun D hd => ih D (lt_trans hd hs)) P hp.1
  have hf : b = 1 → ∃ p ∈ incidences H C, ∀ a ∈ P, p.2 ∉ a.2 := by
    intro he
    obtain ⟨p,hm,hp'⟩ := hfree he
    exact ⟨p,hm,fun a ha => hp' a (hp.1.1 _ ha)⟩
  obtain ⟨c,hc,hl⟩ := weak_piece unitCost co ha.edges_nonempty cr hs hc.1 hcc
    (ih C hs hcc hc) hp hi hb hf
  rw [no_amount ha bad mini hp.1] at hl
  exact ⟨c,hc,by simpa using hl⟩

theorem unpaid_piece (ha : InA H) (hs : Sparse H) (co : Connected H) (cr : Critical H)
    (bad : 4 * (verts H).card < 9 * tau H) :
    ∃ C ⊂ H, Critical C ∧ Connected C ∧ ¬ Paid H C := by
  obtain ⟨x,hx,hd,hl⟩ := select_low_contact ha hs co cr bad
  obtain ⟨K,hk,ht,ck⟩ := reduce_critical (ha.mono (del_subset H {x})).edges_nonempty
  have hss : K ⊂ H := lt_of_le_of_lt hk (del_strict hx)
  have hkn := (ha.mono hss.1).edges_nonempty
  by_contra! neg
  have paid : ∀ C ∈ comps K, Paid H C := fun C hc =>
    neg C (lt_of_le_of_lt (isClosedIn_of_mem_comps hc).1 hss)
      (ck.component hkn hc) (component_connected hkn hc)
  obtain ⟨hd3,he,hf⟩ := deletion_tie ha hs co cr bad hx hd hk ht paid
  rcases low_contact_or_slack ha hk (hl hd3) with hh|⟨C,hc,h⟩
  · exact (ne_of_lt hh) he
  exact hf C hc h

def First (O D : System α) : Prop :=
  Critical D ∧ Connected D ∧ ¬ Core unitCost O D ∧
    ∀ C ⊂ D, Critical C → Connected C → Core unitCost O C

theorem first_subpiece (cr : Critical C) (co : Connected C)
    (n : ¬ Core unitCost O C) : ∃ D ⊆ C, First O D := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases good : ∀ D ⊂ C, Critical D → Connected D → Core unitCost O D
    · exact ⟨C,Subset.refl _,cr,co,n,good⟩
    push Not at good
    obtain ⟨D,ds,r,c,b⟩ := good
    obtain ⟨U,hu,h⟩ := ih D ds r c b
    exact ⟨U,hu.trans ds.1,h⟩

theorem proper_first (ha : InA H) (hs : Sparse H) (co : Connected H) (cr : Critical H)
    (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card) :
    ∃ D ⊂ H, First H D := by
  obtain ⟨C,hc,r,c,n⟩ := unpaid_piece ha hs co cr bad
  by_contra! neg
  apply n
  apply paid_of_core ha co cr bad mini _ hc r c
  intro U hu ru cu
  by_contra b
  obtain ⟨D,hd,d⟩ := first_subpiece ru cu b
  exact neg D (lt_of_le_of_lt hd hu) d

theorem first_of_failure (n : ¬ Erdos757.Target) :
    ∃ (F : Finset ℝ) (H D : System ℝ), Is45 (F : Set ℝ) ∧ H ⊆ apEdges F ∧
      Critical H ∧ Connected H ∧ 4 * (verts H).card < 9 * tau H ∧
      (∀ C ⊂ H, 9 * tau C ≤ 4 * (verts C).card) ∧ D ⊂ H ∧ First H D := by
  obtain ⟨F,hF,hb,_,_,hv,_⟩ := counterexample_of_not_target n
  obtain ⟨H,sub,bad,mini,cr,co⟩ :=
    least_weak (apEdges_inA hF) (by rw [hv]; exact hb)
  obtain ⟨D,hd,d⟩ := proper_first ((apEdges_inA hF).mono sub)
    (sparse_subset (apEdges_sparse hF) sub) co cr bad mini
  exact ⟨F,H,D,hF,sub,cr,co,bad,mini,hd,d⟩

/-- All proper subsystems are ordinary, and even the piece currently
under investigation already satisfies the weak cover estimate. -/
theorem target_of_numeric_step
    (step : ∀ (F : Finset ℝ) (O D : System ℝ), Is45 (F : Set ℝ) →
      O ⊆ apEdges F → D ⊂ O → (∀ K ⊆ D, 9 * tau K ≤ 4 * (verts K).card) →
      Critical D → Connected D →
      (∀ C ⊂ D, Critical C → Connected C → Core unitCost O C) → Core unitCost O D) :
    Erdos757.Target := by
  by_contra n
  obtain ⟨F,H,D,hF,sub,_,_,_,mini,hd,r,c,b,ih⟩ := first_of_failure n
  exact b (step F H D hF sub hd (fun _ hk => mini _ (lt_of_le_of_lt hk hd)) r c ih)

end JSP621.Score
