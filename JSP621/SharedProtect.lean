module
public import JSP621.SharedReduce

/-! A collection of positions protected from the selected blocks, and
a larger collection protected from every intact block. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {N S O : System α} {T : Finset α}
  {Q : Finset (Occ α)} {F : Finset (Position α)} {a : Occ α} {x : α}

theorem Valid.inner_edge (h : Valid O S a) (hx : x ∈ a.2) :
    ∃ e ∈ a.1, x ∈ e ∧ e ⊆ a.2 := by
  have table : ∀ k : Fin 3, ∀ i ∈ interior, ∃ e ∈ base k, i ∈ e ∧ e ⊆ interior := by decide +kernel
  obtain ⟨_,_,k,g,_,e,ins⟩ := h
  rw [ins] at hx ⊢
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨f,hf,if',sf⟩ := table k i hi
  exact ⟨_,e.symm ▸ mem_image_of_mem (image g) hf,mem_image_of_mem _ if',image_mono g sf⟩

theorem shared_free (rob : Robust N) (s : S ⊆ N) (h : Family O S Q)
    (pos : ∀ a ∈ Q, 0 < score S a.1 a.2)
    (fs : F ⊆ incidences N S) (away : ∀ p ∈ F, ∀ a ∈ Q, p.2 ∉ a.2) :
    amount S Q + Q.card + F.card ≤ (incidences N S).card := by
  let D := fun a : Occ α => positions (N \ S) a.2
  have hs : ∑ a ∈ Q, (score S a.1 a.2 + 1) ≤ ∑ a ∈ Q, (D a).card := by
    apply sum_le_sum
    intro a ha
    have m := h.1 a ha
    have lim := rob a ⟨m.2.1.trans s,(m.mono s).2⟩
    rw [positions_add s m.2.1] at lim
    have := pos a ha
    unfold D
    unfold score at this ⊢
    omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,←card_biUnion (disjoint_positions _ h.2)] at hs
  have sub : Q.biUnion D ∪ F ⊆ incidences N S := by
    refine union_subset ?_ fs
    intro p hp
    obtain ⟨a,ha,pa⟩ := mem_biUnion.mp hp
    exact positions_subset _ (h.1 _ ha).support pa
  have dis : Disjoint (Q.biUnion D) F := by
    apply disjoint_right.mpr
    intro p hp pq
    obtain ⟨a,ha,pa⟩ := mem_biUnion.mp pq
    exact away p hp a ha (mem_inter.mp (mem_sigma.mp pa).2).2
  have := card_le_card sub
  rw [card_union_of_disjoint dis] at this
  exact le_trans (Nat.add_le_add_right hs _) this

theorem shared_protect (rob : Robust N) (s : S ⊆ N) (h : Family (S.erase T) S Q)
    (pos : ∀ a ∈ Q, 0 < score S a.1 a.2)
    (le : gap S Q ≤ 4) (tie : gap S Q = 4 → ∀ a ∈ Q, score S a.1 a.2 = 2)
    (fs : F ⊆ incidences N S) (n : F.card = 4)
    (away : ∀ p ∈ F, ∀ a ∈ Q, score S a.1 a.2 = 2 → p.2 ∉ a.2)
    (one : ∃ p ∈ F, ∀ a ∈ Q, p.2 ∉ a.2) :
    6 * value unitCost S ≤ 2 * ((incidences N S).card : ℤ) + 4 := by
  obtain ⟨p,hp,ep⟩ := one
  have all := shared_free rob s h pos (singleton_subset_iff.mpr (fs hp))
    (fun _ h => mem_singleton.mp h ▸ ep)
  rw [card_singleton] at all
  let R := Q.filter fun a => score S a.1 a.2 = 2
  have rq : R ⊆ Q := filter_subset _ _
  have full : ∀ a ∈ R, score S a.1 a.2 = 2 := fun _ ha => (mem_filter.mp ha).2
  have r : Family (S.erase T) S R := ⟨fun _ ha => h.1 _ (rq ha),
    fun _ ha _ hb => h.2 (rq ha) (rq hb)⟩
  have part := shared_free rob s r (fun _ ha => pos _ (rq ha)) fs
    (fun _ hm _ ha => away _ hm _ (rq ha) (full _ ha))
  have val : amount S R = R.card * 2 := by
    unfold amount total
    rw [sum_congr rfl full,sum_const,smul_eq_mul]
  have rest : amount S (Q \ R) = (Q \ R).card := by
    have each : ∀ a ∈ Q \ R, score S a.1 a.2 = 1 := by
      intro a ha
      obtain ⟨aq,nr⟩ := mem_sdiff.mp ha
      have := pos a aq
      have ne : score S a.1 a.2 ≠ 2 := fun e => nr (mem_filter.mpr ⟨aq,e⟩)
      unfold score at *
      omega
    unfold amount total
    rw [sum_congr rfl each,sum_const,smul_eq_mul,mul_one]
  have add : amount S (Q \ R) + amount S R = amount S Q := sum_sdiff rq
  have cnt := card_sdiff_add_card_eq_card rq
  by_cases eq : gap S Q = 4
  · have same : Q = R := Subset.antisymm (fun a ha => mem_filter.mpr ⟨ha,tie eq _ ha⟩) rq
    have := congrArg card same
    unfold gap excess at eq
    omega
  unfold gap excess at eq le
  omega

end JSP621.Score
