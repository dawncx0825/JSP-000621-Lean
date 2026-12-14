module
public import JSP621.QOrdinary

/-! Equality forces a completely isolated component at the merged rim point. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Obstruction
variable {α : Type*} [DecidableEq α] {N A H C K : System α} {g : ℕ → α}
  {W T : Finset α} {z : α}
namespace QFold
local notation "R" => (N \ A)
local notation "M" => foldQ N A W z
local notation "p" => pinch W z
local notation "V" => verts A
local notation "U" => (Obstruction.rim.image g)

private theorem forced {a b : ℤ} {i k n t u j : ℕ}
    (mass : 5 + 2 * (j : ℤ) ≤ a + b)
    (charge : 6 * a ≤ 2 * (i : ℤ) + 3 * ((j - 1 : ℕ) : ℤ) + 6*n)
    (cap : 6 * b ≤ 2 * (k : ℤ) + 21 ∨ b ≤ 4)
    (pos : i + k ≤ 3*j) (rim : t + u ≤ 4) (hit : 0 < u)
    (ct : n ≤ t) (ct' : 4*n ≤ i + 2*t)
    (short : j < 2 → 2*n ≤ t) (zero : j = 0 → 3*n ≤ t) :
    k = 0 ∧ u = 1 ∧ b ≤ 4 := by
  have js : j ≤ 3 := by omega
  interval_cases j <;> omega

variable (d : QFold N A g W z)
include d

theorem special (h : FirstQ H) (cr : Critical N) (co : Connected N) (rob : Robust N)
    (sn : size N + 5 ≤ size H) (sr : ClassQ R) (val : value unitCost N = 3)
    (pool : ∃ Y : Finset α, 2 ≤ Y.card ∧ Disjoint Y (verts N)) :
    ∃ S ⊆ M, value unitCost S ≤ 4 ∧ verts S ∩ V = {z} ∧
      Disjoint (verts S) (verts (M \ S)) := by
  obtain ⟨K,s,eq,ck⟩ := reduce_critical d.ne
  have kn : ∀ e ∈ K, e.Nonempty := fun _ he => d.ne _ (s he)
  have mass := d.value_lower val s eq
  obtain ⟨rim,ins⟩ := d.contacts s
  have ex : ∃ S ∈ comps K, z ∈ verts S := by
    by_contra! none
    obtain ⟨n,tot,ct,_⟩ := d.ordinary_total h cr co rob sn sr s ck (comps K) (Subset.refl _) none
    rw [value_sum unitCost kn] at tot
    exact (show ∀ (a : ℤ) (i t n j : ℕ), 5 + 2 * (j : ℤ) ≤ a →
      6*a ≤ 2*(i:ℤ) + 3*((j - 1 : ℕ) : ℤ) + 6*n → n ≤ t → t ≤ 4 → i ≤ 3*j → False
      from by intros;omega) _ _ _ _ _ mass tot ct rim ins
  obtain ⟨S,hs,zs⟩ := ex
  have sm := (isClosedIn_of_mem_comps hs).1.trans s
  have cap := d.marked_charge h sn sr pool rob sm (ck.component kn hs) (component_connected kn hs)
  have hit : z ∈ verts S ∩ V := mem_inter.mpr ⟨zs,d.wv d.zw⟩
  have no : ∀ C ∈ (comps K).erase S, z ∉ verts C := by
    intro C hc zc
    obtain ⟨ne,hc⟩ := mem_erase.mp hc
    exact disjoint_left.mp (disjoint_verts_of_comps hc hs ne) zc zs
  obtain ⟨n,tot,ct,ct',short,zero⟩ := d.ordinary_total h cr co rob sn sr s ck
    ((comps K).erase S) (erase_subset _ _) no
  rw [← value_sum unitCost kn,← sum_erase_add _ _ hs] at mass
  rw [← sum_erase_add _ _ hs] at ins rim
  obtain ⟨off,one,le⟩ := forced mass tot cap ins rim (card_pos.mpr ⟨z,hit⟩) ct ct' short zero
  refine ⟨S,sm,le,eq_of_subset_of_card_le (singleton_subset_iff.mpr hit) (by simpa using one.le)
    |>.symm,disjoint_left.mpr ?_⟩
  intro x xs xo
  obtain ⟨e,he,xe⟩ := in_verts_iff.mp xo
  have : 0 < (incidences M S).card := card_pos.mpr
    ⟨⟨e,x⟩,mem_sigma.mpr ⟨he,mem_inter.mpr ⟨xe,xs⟩⟩⟩
  omega

end QFold
end JSP621.Score
