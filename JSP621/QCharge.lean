module
public import JSP621.QMarked
public import JSP621.RawPiece

/-! Incidence conservation away from the folded vertices. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Obstruction
variable {α : Type*} [DecidableEq α] {N A H C : System α} {g : ℕ → α}
  {W T : Finset α} {z : α}
namespace QFold
local notation "R" => (N \ A)
local notation "M" => foldQ N A W z
local notation "p" => pinch W z
local notation "V" => verts A
local notation "U" => (Obstruction.rim.image g)
variable (d : QFold N A g W z)
include d

theorem conserved (s : C ⊆ M) (r : C ⊆ N) (out : Disjoint T V) :
    (positions (N \ C) T).card = (positions (M \ C) T).card := by
  have eq : (positions M T).card = (positions R T).card := by
    rw [positions,positions,card_sigma,card_sigma,foldQ,sum_image d.map_inj]
    apply sum_congr rfl
    intro e _
    have sub : ∀ e : Finset α, e ∩ T = (e \ V) ∩ T := by
      intro f
      ext x
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨⟨h.1,disjoint_left.mp out h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    rw [sub (e.image p),d.outside,← sub e]
  have zero : positions A T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨he,hx⟩ := mem_sigma.mp hq
    exact disjoint_left.mp out (mem_inter.mp hx).2 (mem_verts_of_mem he (mem_inter.mp hx).1)
  have add := positions_add d.sub (empty_subset _) T
  have old := positions_add r (empty_subset _) T
  have new := positions_add s (empty_subset _) T
  simp only [sdiff_empty,zero,card_empty] at add old new
  omega

theorem debit (rob : Robust N) (s : C ⊆ M) {Q : Finset (Occ α)}
    (hq : Family (C ∩ R) C Q) (pos : ∀ a ∈ Q, 0 < score C a.1 a.2) :
    3 * amount C Q ≤ 2 * (incidences M C).card := by
  let F := fun b : Occ α => positions (M \ C) b.2
  have pay : ∀ b ∈ Q, score C b.1 b.2 + 1 ≤ (F b).card := by
    intro b hb
    have vb := hq.1 _ hb
    have br : b.1 ⊆ R := vb.1.trans inter_subset_right
    have bn := br.trans d.strict.1
    have hi := rob b ⟨bn,bn,vb.2.2⟩
    have out : Disjoint b.2 V := by
      intro x hx xv
      exact fun y hy => by
        have high := (show Valid R R b from ⟨br,br,vb.2.2⟩).degree (hx hy)
        have := d.leaves (xv hy)
        omega
    rw [d.conserved (vb.2.1.trans s) bn out,positions_add s vb.2.1] at hi
    have := pos b hb
    unfold F
    unfold score at *
    omega
  have agg := sum_le_sum pay
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,
    ←card_biUnion (disjoint_positions (M \ C) hq.2)] at agg
  have sub : Q.biUnion F ⊆ incidences M C := by
    intro t ht
    obtain ⟨b,hb,ht⟩ := mem_biUnion.mp ht
    exact positions_subset _ (hq.1 b hb).support ht
  have bound : amount C Q + Q.card ≤ (incidences M C).card := agg.trans (card_le_card sub)
  have : amount C Q ≤ 2 * Q.card := total_le_twice C Q Prod.fst Prod.snd
  omega

theorem marked_charge (h : FirstQ H) (sn : size N + 5 ≤ size H) (sr : ClassQ R)
    (pool : ∃ Y : Finset α, 2 ≤ Y.card ∧ Disjoint Y (verts N))
    (rob : Robust N) (s : C ⊆ M) (cr : Critical C) (co : Connected C) :
    6 * value unitCost C ≤ 2 * ((incidences M C).card : ℤ) + 21 ∨
    value unitCost C ≤ 4 := by
  obtain ⟨Q,hq,pos,alt⟩ := d.certificate h sn sr pool s cr co
  have := d.marks s
  have := d.debit rob s hq pos
  unfold gap excess at alt
  rcases alt with h | ⟨h,_⟩ | ⟨h,rfl⟩
  · left; omega
  · left; omega
  right
  simp only [amount,total,sum_empty] at h
  omega

theorem ordinary (s : C ⊆ M) (no : z ∉ verts C) : C ⊆ R :=
  fun _ he => d.no_z (s he) (fun hz => no (mem_verts_of_mem he hz))

theorem arm_charge (h : FirstQ H) (sn : size N + 5 ≤ size H) (sr : ClassQ R)
    (rob : Robust N) (s : C ⊆ M) (cr : Critical C) (co : Connected C)
    (no : z ∉ verts C) (arm : (verts C ∩ V).Nonempty) :
    6 * value unitCost C ≤ 2 * ((incidences M C).card : ℤ) + 6 := by
  have sub := d.ordinary s no
  have cn := sub.trans d.strict.1
  have core := h.smaller C (sr.sub sub) ((size_sub cn).trans_lt (by omega))
    C (Subset.refl _) cr co
  obtain ⟨x,hx⟩ := arm
  obtain ⟨xc,xv⟩ := mem_inter.mp hx
  obtain ⟨e,he,xe⟩ := mem_biUnion.mp xc
  have bad := leaf_not_compatible he xe (d.triple (s he))
    (fun r hr => d.unique (sub he) xe xv r (sub hr))
  obtain ⟨Q,hq⟩ := exists_maximizing C C
  have le := (core Q hq).1.resolve_right (fun b => bad b.2.2)
  have fam : Family (C ∩ R) C Q := by rw [inter_eq_left.mpr sub]; exact hq.1
  have := d.debit rob s fam hq.2.1
  unfold excess at le
  omega

end QFold
end JSP621.Score
