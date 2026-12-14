module
public import JSP621.SharedCubic

/-! The intact prescription argument of WeakIntact requires the
rigidity conclusion only for one selected maximizing family. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H C O : System α}

def SelectCore (w : Finset α → ℕ) (O C : System α) : Prop :=
  ∃ P, Maximizing O C P ∧
    (excess (value w C) (amount C P) ≤ 2 ∨
      (value w C = 2 ∧ amount C P = 0 ∧ Compatible C)) ∧
    (excess (value w C) (amount C P) = 2 → ∀ a ∈ P, score C a.1 a.2 = 2)

/-- The weak slot bound. In the exceptional pair-compatible case only
strict matching is needed. In the ordinary case the fallback to two
slots is used solely at excess two. -/
private theorem select_piece (w : Finset α → ℕ) (hc : Connected H)
    (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H) (hs : C ⊂ H)
    (hn : C.Nonempty) (hcc : Critical C) {P : Finset (Occ α)} (hp : Maximizing O C P)
    (hbound : excess (value w C) (amount C P) ≤ 2 ∨
      (value w C = 2 ∧ amount C P = 0 ∧ Compatible C))
    (hint : excess (value w C) (amount C P) = 2 → ∀ a ∈ P, score C a.1 a.2 = 2)
    (hi : Nonnegative w O C → IntactPairs C P Prod.fst Prod.snd)
    {b : ℕ} (hb : b ≤ 1)
    (hfree : b = 1 → ∃ p ∈ incidences H C, ∀ a ∈ P, p.2 ∉ a.2) :
    ∃ c : ℕ, Slots H C c ∧
      2 * value w C + b ≤ (amount H P : ℤ) + c + (incidences H C).card := by
  have hone := one hcc (fun e he => hne _ (hs.1 he)) H
  rcases hbound with hbound | ⟨hv,hzero,hcompat⟩
  · obtain ⟨D,hdis,hD⟩ := Packing.charges (F := Prod.fst) hs.1
      (fun a ha => (hp.1.1 _ ha).2.1) hp.1.2
    have hsub : P.biUnion D ⊆ incidences H C := by
      intro p h
      obtain ⟨a,ha,hp'⟩ := mem_biUnion.mp h
      exact positions_subset _ ((hp.1.1 _ ha).support) ((hD _ ha).1 hp')
    have hmem : ∀ a ∈ P, ∀ p ∈ D a, p.2 ∈ a.2 := by
      intro a ha p h
      exact (mem_inter.mp (mem_sigma.mp ((hD a ha).1 h)).2).2
    have he : amount H P + (P.biUnion D).card = amount C P := by
      unfold amount total
      rw [card_biUnion hdis, ← sum_add_distrib]
      exact sum_congr rfl fun a ha => (hD a ha).2
    have hsum := card_sdiff_add_card_eq_card hsub
    have hreserve : b ≤ (incidences H C \ P.biUnion D).card := by
      by_cases h : b = 1
      · obtain ⟨p,hm,hout⟩ := hfree h
        rw [h]
        apply one_le_card.mpr
        refine ⟨p,mem_sdiff.mpr ⟨hm,?_⟩⟩
        intro hp'
        obtain ⟨a,ha,hpa⟩ := mem_biUnion.mp hp'
        exact hout _ ha (hmem _ ha _ hpa)
      omega
    unfold excess at hbound
    by_cases hlow : 2 * value w C + b ≤ (amount H P : ℤ) + 1 + (incidences H C).card
    · exact ⟨1,hone,by omega⟩
    have hex : excess (value w C) (amount C P) = 2 := by unfold excess; omega
    have hpair := hi ((nonnegative_iff hp).mpr (by omega))
    have h2 : Slots H C 2 := by
      apply two_of_almost (A := P.biUnion D) hone (by omega)
      intro p h y hy
      obtain ⟨a,ha,hpa⟩ := mem_biUnion.mp h
      exact hpair a ha (hint hex a ha) _ (hmem a ha p hpa) _ hy
    exact ⟨2,h2,by omega⟩
  · have h2 := compatible_slots hone hcompat
    have := h2.strict hc hne crit hs hn
    exact ⟨2,h2,by omega⟩

theorem select_intact_step (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3) (hpos : Nonnegative w O H)
    (ih : ∀ C ⊂ H, Critical C → Connected C → SelectCore w O C)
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
    obtain ⟨Q,hq,bd,eq⟩ := ih C hs hcc hconn
    obtain ⟨c,hslots,hle⟩ := select_piece w hc hne crit hs (nonempty_of_mem_comps hC)
      hcc hq bd eq (fun hnn => ihp C hs hcc hconn hnn Q hq)
      (b := 0) (by decide) (by simp)
    exact ⟨Q,hq.1,c,hslots,by simpa using hle⟩
  choose! Q hQ using hparts
  exact ⟨fun C => amount H (Q C),
    transfer (Q := Q) hpos hg ho hb h0 hk (fun _ hC => (hQ _ hC).1),
    fun _ hC => (hQ _ hC).2⟩

/-- Recursion on strict edge-subfamily inclusion discharges the intact-pair
hypothesis in the preceding step. The remaining induction hypothesis is
only Core, with neither defective-pair nor three-point prescriptions. -/
theorem select_intact (w : Finset α → ℕ) (hw : ∀ e ∈ H, 2 ≤ w e)
    (hc : Connected H) (hne : ∀ e ∈ H, e.Nonempty) (crit : Critical H)
    (h3 : ∀ e ∈ H, e.card ≤ 3) (hpos : Nonnegative w O H)
    (ih : ∀ C ⊂ H, Critical C → Connected C → SelectCore w O C)
    (P : Finset (Occ α)) (hp : Family O H P) : IntactPairs H P Prod.fst Prod.snd := by
  induction H using Finset.strongInductionOn generalizing P with
  | _ H rec =>
    refine select_intact_step w hw hc hne crit h3 hpos ih ?_ P hp
    intro C hs hcc hconn hnn Q hq
    exact rec C hs (fun e he => hw e (hs.1 he)) hconn
      (fun e he => hne e (hs.1 he)) hcc (fun e he => h3 e (hs.1 he)) hnn
      (fun D hd => ih D (lt_trans hd hs)) Q hq.1


namespace SharedRow
variable {G A D S : System α} {T : Finset α} {g : ℕ → α}
local notation "N" => (insert T G)
variable (d : SharedRow H G A D T g)
include d

theorem base_charge (sub : C ⊆ N) (tc : T ∈ C) :
    value (charge G) C + 1 = value unitCost C := by
  have eq : C \ G = {T} := by
    ext e
    exact ⟨fun h => mem_singleton.mpr ((mem_insert.mp (sub (mem_sdiff.mp h).1)).resolve_right
      (mem_sdiff.mp h).2),fun h => mem_singleton.mp h ▸ mem_sdiff.mpr ⟨tc,d.tr.new⟩⟩
  have a := charge_value G C
  rw [eq,card_singleton] at a
  exact a

theorem marked_select (sm : SharedInd N T) (sub : C ⊂ N) (cr : Critical C)
    (co : Connected C) : SelectCore (charge G) G C := by
  obtain ⟨P,hp⟩ := exists_maximizing G C
  by_cases tc : T ∈ C
  · have val := d.base_charge sub.1 tc
    rcases sm C sub cr co tc with ⟨Q,hq,le,tie⟩|⟨v,_,five,compat⟩
    · have old : C.erase T ⊆ G := fun _ he =>
        (mem_insert.mp (sub.1 (mem_of_mem_erase he))).resolve_left (mem_erase.mp he).1
      have fq : Family G C Q := ⟨fun _ h => ⟨(hq.1 _ h).1.trans old,(hq.1 _ h).2⟩,hq.2⟩
      have best := hp.2.2 _ fq
      by_cases eq : gap C Q = 4 ∧ amount C Q = amount C P
      · have all := tie eq.1
        refine ⟨Q,⟨fq,fun a h => by rw [all _ h];decide,fun R hr =>
          (hp.2.2 _ hr).trans eq.2.ge⟩,Or.inl ?_,fun _ => all⟩
        unfold gap excess at le
        unfold excess
        omega
      refine ⟨P,hp,Or.inl ?_,?_⟩ <;> unfold gap excess at le eq <;> unfold excess <;> omega
    have zero : amount C P = 0 := by
      have all : P = ∅ := eq_empty_of_forall_notMem fun a ha => by
        have := card_le_card (hp.1.1 _ ha).2.1
        rw [(hp.1.1 _ ha).six] at this
        omega
      simp [all,amount,total]
    exact ⟨P,hp,Or.inr ⟨by omega,zero,compat⟩,by unfold excess;omega⟩
  have old : C ⊆ G := fun e he => (mem_insert.mp (sub.1 he)).resolve_left (fun h => tc (h ▸ he))
  have gs : size G < size H := (size_sub (show G ⊆ N from subset_insert _ _)).trans_lt (by
    have := d.tr.small;omega)
  have eq := charge_value G C
  rw [sdiff_eq_empty_iff_subset.mpr old,card_empty,Nat.cast_zero,add_zero] at eq
  exact ⟨P,hp,eq.symm ▸ d.first.smaller G d.tr.old gs C old cr co P hp⟩

end SharedRow
end JSP621.Score
