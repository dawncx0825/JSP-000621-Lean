module
public import JSP621.WeakScore

/-!
Single intact blocks from numerical information on smaller pieces.
Compared with ScoreRestore and ScoreIntact, each component may use a
weaker slot estimate. Strict matching gives back one unit *globally*,
which suffices for the deletion of the eighth vertex.
-/

@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block

variable {α : Type*} [DecidableEq α] {H K O : System α} {k : Fin 3} {g : ℕ → α}

/-- No per-piece bonus is needed if the residual has a component. -/
theorem weak_aggregate (w : Finset α → ℕ)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (hk : K ⊂ H) (hkn : K.Nonempty) (r : System α → ℕ)
    (hloc : ∀ C ∈ comps K, ∃ c : ℕ, Slots H C c ∧
      2 * value w C ≤ (r C : ℤ) + c + (incidences H C).card) :
    2 * value w K + 1 ≤
      (∑ C ∈ comps K, (r C : ℤ)) + (links H K).card + (incidences H K).card := by
  choose! c h using hloc
  have hsum := sum_le_sum (s := comps K) (fun C hc => (h C hc).2)
  have hn : ∀ e ∈ K, e.Nonempty := fun _ he => hne _ (hk.1 he)
  simp only [sum_add_distrib, ← mul_sum, value_sum w hn, ← Nat.cast_sum] at hsum
  have he := one_le_ncomp hn hkn
  rw [ncomp_eq_card_comps] at he
  have hcap : (∑ C ∈ comps K, c C) < (links H K).card :=
    (strict_matching hc hne crit _ c (card_pos.mp he)
      (fun C hC => ⟨nonempty_of_mem_comps hC,lt_of_le_of_lt
        (isClosedIn_of_mem_comps hC).1 hk⟩)
      (fun _ ha _ hb hn => disjoint_verts_of_comps ha hb hn)
      (fun _ hC => (h _ hC).1.capacity)).trans_le (links_bound H K)
  have := positions_bound H K
  rw [← Nat.cast_sum]
  omega

/-- If every minimum transversal of the exterior avoids x, deleting x
and reducing to a critical residual K incurs no further
drop in transversal number. Score transfer and one strict matching then
contradict the exact cost of the eight lost points. -/
theorem weak_exterior_available (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (h0 : (contacts H k g).card = 0)
    (hsmall : ∀ K ⊆ del H (inside g), Critical K →
      tau K = tau (del H (inside g)) → ∃ r : System α → ℕ,
        (∑ C ∈ comps K, (r C : ℤ)) + 2 ≤ 2 * value w H ∧
        ∀ C ∈ comps K, ∃ c : ℕ, Slots H C c ∧
          2 * value w C ≤ (r C : ℤ) + c + (incidences H C).card)
    (x : α) (hx : x ∈ verts H \ inside g) : Available (del H (inside g)) x := by
  by_contra hbad
  let R := del H (inside g)
  have hn : ∀ e ∈ R, e.Nonempty := fun e he => hne e ((del_subset H _) he)
  have ht := tau_del_of_forced hn (y := x) (fun T hT hm => hbad ⟨T,hT,hm⟩)
  obtain ⟨K,hk,heq,hcrit⟩ := reduce_critical (H := del R {x})
    (fun e he => hn _ ((del_subset R _) he))
  have hs := hk.trans (del_subset R {x})
  have htau := heq.trans ht
  obtain ⟨r,hr,hloc⟩ := hsmall K hs hcrit htau
  have hdrop : tau H = tau K + 3 := by
    rw [htau]
    exact drop crit hne hg hb (by omega)
  have hsub := insert_subset (mem_sdiff.mp hx).1 (interior_support hb)
  have h8 : (insert x (inside g)).card = 8 := by
    rw [card_insert_of_notMem (mem_sdiff.mp hx).2]
    unfold inside
    rw [card_image_of_injOn (hg.mono (coe_subset.mpr subset_union_right))]
    decide
  have he : del R {x} = del H (insert x (inside g)) := by
    ext e
    simp [R,del,and_comm,and_left_comm]
  have hv : (verts K).card + 8 ≤ (verts H).card := by
    rw [he] at hk
    have := card_le_card (verts_mono hk)
    have := card_verts_eq_del hsub
    omega
  have hstrict : K ⊂ H := lt_of_le_of_lt hs (del_ssubset (interior_support hb)
    ⟨g 3,mem_image_of_mem _ (by decide : 3 ∈ interior)⟩)
  have gain := value_gain w hw hstrict.1 hv hdrop
  rcases K.eq_empty_or_nonempty with hzero | hnon
  · subst K
    have hz : value w ∅ = 0 := by simp [value,tau_empty,verts]
    have hpos : 0 ≤ ∑ C ∈ comps (∅ : System α), (r C : ℤ) := by positivity
    have hm := card_le_card hb
    unfold edges at hm
    rw [card_image_of_injOn (labels_inj hg k),(incidence k).1] at hm
    rw [sdiff_empty] at gain
    omega
  · have hbud := block_budget h3 hg hb hs
    have hagg := weak_aggregate w hc hne crit hstrict hnon r hloc
    omega

/-- Nonnegative excess on H suffices for the intact-pair step, given
the numerical core and the same intact-pair step on proper subpieces. -/
theorem weak_intact_step (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3) (hpos : Nonnegative w O H)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (ihp : ∀ C ⊂ H, Critical C → Connected C → Nonnegative w O C →
      ∀ P, Maximizing O C P → IntactPairs C P Prod.fst Prod.snd)
    (P : Finset (Occ α)) (hp : Family O H P) : IntactPairs H P Prod.fst Prod.snd := by
  intro a ha hscore x hx y hy
  obtain ⟨ho,hb,k,g,hg,he,hi⟩ := hp.1 a ha
  rw [he] at ho hb
  rw [hi] at hx
  rw [he,hi] at hscore
  change 2 - (contacts H k g).card = 2 at hscore
  have h0 : (contacts H k g).card = 0 := by omega
  refine intact_pair hne crit hg hb h0 (weak_exterior_available w hw hc hne crit h3 hg hb h0 ?_)
    hx hy
  intro K hk hcrit _
  have hsub : K ⊂ H := lt_of_le_of_lt hk (del_ssubset (interior_support hb)
    ⟨g 3,mem_image_of_mem _ (by decide : 3 ∈ interior)⟩)
  have hkn : ∀ e ∈ K, e.Nonempty := fun e he => hne _ (hsub.1 he)
  have hparts : ∀ C ∈ comps K, ∃ Q, Family O C Q ∧ ∃ c : ℕ, Slots H C c ∧
      2 * value w C ≤ (amount H Q : ℤ) + c + (incidences H C).card := by
    intro C hC
    have hs : C ⊂ H := lt_of_le_of_lt (isClosedIn_of_mem_comps hC).1 hsub
    have hcc := hcrit.component hkn hC
    have hconn := component_connected hkn hC
    obtain ⟨Q,hq⟩ := exists_maximizing O C
    obtain ⟨c,hslots,hle⟩ := weak_piece w hc hne crit hs (nonempty_of_mem_comps hC)
      hcc (ih C hs hcc hconn) hq (fun hnn => ihp C hs hcc hconn hnn Q hq)
      (b := 0) (by decide) (by simp)
    exact ⟨Q,hq.1,c,hslots,by simpa using hle⟩
  choose! Q hQ using hparts
  exact ⟨fun C => amount H (Q C),
    transfer (Q := Q) hpos hg ho hb h0 hk (fun _ hC => (hQ _ hC).1),
    fun _ hC => (hQ _ hC).2⟩

/-- Recursion on strict edge-subfamily inclusion discharges the intact-pair
hypothesis in the preceding step. The remaining induction hypothesis is
only Core, with neither defective-pair nor three-point prescriptions. -/
theorem weak_intact (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3) (hpos : Nonnegative w O H)
    (ih : ∀ C ⊂ H, Critical C → Connected C → Core w O C)
    (P : Finset (Occ α)) (hp : Family O H P) : IntactPairs H P Prod.fst Prod.snd := by
  induction H using Finset.strongInductionOn generalizing P with
  | _ H rec =>
    refine weak_intact_step w hw hc hne crit h3 hpos ih ?_ P hp
    intro C hs hcc hconn hnn Q hq
    exact rec C hs (fun e he => hw e (hs.1 he)) hconn
      (fun e he => hne e (hs.1 he)) hcc (fun e he => h3 e (hs.1 he)) hnn
      (fun D hd => ih D (lt_trans hd hs)) Q hq.1

end JSP621.Score
