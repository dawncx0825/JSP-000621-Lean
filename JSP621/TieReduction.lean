module
public import JSP621.Twin

/-! What remains at excess three. Any maximizing family in each
residual component must fail the prescription of two points in two
different defective blocks, and must have excess exactly one. -/

@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K O : System α} {k : Fin 3} {g : ℕ → α}

/-- The obstruction at a single piece to the stronger slot bound. -/
def PairFailure (w : Finset α → ℕ) (C : System α) (P : Finset (Occ α)) : Prop :=
  excess (value w C) (amount C P) = 1 ∧ ¬ DefectivePairs C P Prod.fst Prod.snd

theorem tie_reduction (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    {P : Finset (Occ α)} (hp : Maximizing O H P)
    (he : excess (value w H) (amount H P) = 3)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (ho : edges k g ⊆ O)
    (hb : edges k g ⊆ H) (h0 : (contacts H k g).card ≤ 1)
    (hk : K ⊆ del H (inside g)) (hcrit : Critical K) (ht : tau K = tau (del H (inside g)))
    (Q : System α → Finset (Occ α)) (hq : ∀ C ∈ comps K, Maximizing O C (Q C)) :
    (comps K).Nonempty ∧ ∀ C ∈ comps K, PairFailure w C (Q C) := by
  classical
  have hsub : K ⊂ H := lt_of_le_of_lt hk (del_ssubset (interior_support hb)
    ⟨g 3,mem_image_of_mem _ (by decide : 3 ∈ interior)⟩)
  have hkn : ∀ e ∈ K, e.Nonempty := fun e he => hne e (hsub.1 he)
  obtain ⟨hm,hl,hv⟩ := block_link_count hg hb hk
  have hval := scored_gain w hw hsub.1 hv (by rw [ht]; exact Block.drop crit hne hg hb h0)
  constructor
  · have hke : K.Nonempty := by
      by_contra! h
      subst K
      have hz : value w ∅ = 0 := by simp [value,tau_empty,verts]
      unfold excess at he
      omega
    have h := one_le_ncomp hkn hke
    rw [ncomp_eq_card_comps] at h
    exact card_pos.mp h
  let b : System α → ℕ := fun C => if PairFailure w C (Q C) then 0 else 1
  have hloc : ∀ C ∈ comps K, ∃ c : ℕ, Slots H C c ∧
      2*value w C + b C ≤ (amount H (Q C) : ℤ)+ c + (incidences H C).card := by
    intro C hC
    have hs : C ⊂ H := lt_of_le_of_lt (isClosedIn_of_mem_comps hC).1 hsub
    have hcc := hcrit.component hkn hC
    have hconn := component_connected hkn hC
    by_cases hfail : PairFailure w C (Q C)
    · refine weak_piece w hc hne crit hs hconn.1 hcc
        (ih C hs hcc hconn) (hq _ hC) ?_ (by simp [b,hfail]) (by simp [b,hfail])
      intro hnn
      exact weak_intact w (fun e he => hw _ (hs.1 he)) hconn (fun e he => hne _ (hs.1 he)) hcc
        (fun e he => h3 _ (hs.1 he)) hnn (fun D hd => ih D (lt_trans hd hs)) (Q C) (hq _ hC).1
    have hpair : excess (value w C) (amount C (Q C)) = 1 →
        DefectivePairs C (Q C) Prod.fst Prod.snd :=
      fun eq => by_contra fun hn => hfail ⟨eq,hn⟩
    simpa [b,hfail] using twin_piece w hw hc hne crit h3 ih hs hcc hconn (hq _ hC) hpair
  have hsum := scored_sum w hc hne crit hsub hl hm (fun C => amount H (Q C)) b hloc
  have hpos := block_position_count h3 hg hb hk
  have htrans := scored_transfer (Q := Q) hp hg ho hb h0 hk (fun _ hC => (hq _ hC).1)
  rw [← Nat.cast_sum] at hsum
  unfold excess at he
  intro C hC
  by_contra hm'
  have h1 : b C = 1 := by simp [b,hm']
  have h2 : b C ≤ ∑ C ∈ comps K, b C := single_le_sum (f := b) (fun _ _ => Nat.zero_le _) hC
  omega

/-- The numerical bound at positive score requires the defective-pair
claim only for excess-one proper pieces, and only for some maximizing
packing of each. -/
theorem scored_two (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (ip : ∀ C ⊂ H, Critical C → Connected C → ∃ Q, Maximizing O C Q ∧
      (excess (value w C) (amount C Q) = 1 → DefectivePairs C Q Prod.fst Prod.snd))
    {P : Finset (Occ α)} (hp : Maximizing O H P) (hn : P.Nonempty) :
    excess (value w H) (amount H P) ≤ 2 := by
  classical
  by_contra! h
  have := scored_bound w hw hc hne crit h3 ih hp hn
  have he : excess (value w H) (amount H P) = 3 := by omega
  obtain ⟨a,ha,hs⟩ := scored_tie_defective hp he
  obtain ⟨ho,hb,k,g,hg,hE,hI⟩ := hp.1.1 a ha
  rw [hE] at ho hb
  rw [hE,hI] at hs
  change 2 - (contacts H k g).card = 1 at hs
  have h0 : (contacts H k g).card ≤ 1 := by omega
  obtain ⟨K,hk,ht,hcrit⟩ := reduce_critical (H := del H (inside g))
    (fun e he => hne _ ((del_subset _ _) he))
  have hsub : K ⊂ H := lt_of_le_of_lt hk (del_ssubset (interior_support hb)
    ⟨g 3,mem_image_of_mem _ (by decide : 3 ∈ interior)⟩)
  have hkn : ∀ e ∈ K, e.Nonempty := fun e he => hne e (hsub.1 he)
  choose! Q hQ using fun C (hC : C ∈ comps K) =>
    ip C (lt_of_le_of_lt (isClosedIn_of_mem_comps hC).1 hsub)
      (hcrit.component hkn hC) (component_connected hkn hC)
  obtain ⟨⟨C,hC⟩,hf⟩ := tie_reduction w hw hc hne crit h3 ih hp he hg ho hb h0 hk hcrit ht Q
    (fun _ hm => (hQ _ hm).1)
  exact (hf _ hC).2 ((hQ _ hC).2 (hf _ hC).1)

end JSP621.Score
