import AllTight
import JSP621.SmallCost

/- Uses the classification of tight pieces and the order-ten leaf certificates
of Pan Arabica Systems. See ATTRIBUTION.md. -/
namespace JSP621
open E757 PA757 PA757.Review Erdos757EightFifteenths Finset

variable {H C : System ℝ}

/-- All fourteen-point critical subpieces satisfy the necessary local
estimate, regardless of which points support the outside links. -/
theorem fourteen_ok (a : Admissible H) (co : Connected H) (cr : Critical H)
    (sub : C ⊂ H) (c : Connected C) (r : Critical C) (hn : (verts C).card = 14) :
    Affordable H C := by
  by_contra neg
  obtain ⟨m,t,_,⟨x,_,dx⟩,_⟩ := expensive_fourteen a.ha a.hs co cr sub c r neg hn
  have b : slack C = 0 := by unfold slack; omega
  have h := (all_tight 14 C (a.sub sub.1) c b hn.le).2 ⟨x,dx⟩
  omega

theorem through_fourteen (a : Admissible H) (co : Connected H) (cr : Critical H)
    (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (sub : C ⊂ H) (c : Connected C) (r : Critical C) (hn : (verts C).card ≤ 14) :
    Affordable H C := by
  by_contra neg
  obtain ⟨cases,_⟩ := small_expensive a.ha a.hs co cr sub c r neg hn
  rcases cases with ⟨n,m,t⟩|⟨n,_,_⟩
  · have b : slack C = 0 := by unfold slack; omega
    have uni := ((Tables.ten_tight (a.sub sub.1) c b n).leaf (by decide)).2
    exact neg (ten_affordable a.ha a.hs bad mini co cr sub c r n
      (fun _ ht _ hx => uni _ ht _ (Psi.Eligible.leaf hx)))
  exact neg (fourteen_ok a co cr sub c r n)

/-- A failure of the exact real supremum must have a large expensive
proper subpiece even when all component reductions stay inside the AP system. -/
theorem large_piece (hn : ¬ Erdos757.Target) :
    ∃ (F : Finset ℝ) (H C : System ℝ), Is45 (F : Set ℝ) ∧ H ⊆ apEdges F ∧
      Admissible H ∧ Critical H ∧ Connected H ∧ 4 * (verts H).card < 9 * tau H ∧
      56 ≤ (verts H).card ∧ C ⊂ H ∧ Connected C ∧ Critical C ∧
      15 ≤ (verts C).card ∧ 9 * tau C ≤ 4 * (verts C).card ∧ ¬ Affordable H C := by
  obtain ⟨F,hF,hb,_,_,hv,_⟩ := counterexample_of_not_target hn
  obtain ⟨H,sub,bad,mini,cr,co⟩ :=
    least_weak (apEdges_inA hF) (by rw [hv]; exact hb)
  have a := (ap_admissible hF).sub sub
  obtain ⟨C,hc,c,r,n⟩ := expensive_piece a.ha a.hs cr co bad
  have pos : 0 < slack H := by
    by_contra! neg
    exact (not_le.mpr bad) (zero_slack_bound a (le_antisymm neg a.nn))
  have := sparse_count a.ha a.hs co.1
  unfold slack at pos
  exact ⟨F,H,C,hF,sub,a,cr,co,bad,by omega,hc,c,r,
    Nat.lt_of_not_ge (fun le => n (through_fourteen a co cr bad mini hc c r le)), mini _ hc,n⟩

#print axioms fourteen_ok
#print axioms through_fourteen
#print axioms large_piece
end JSP621
