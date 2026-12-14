module
public import JSP621.EssentialCut

/-! Four-link saturation without a leaf hypothesis. A component
with three defective blocks would have six distinct links. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H C K : System α} {x : α}
  {Q : Finset (Occ α)} {c : System α → ℕ}

theorem defect_distinct (rob : Robust H) (sc : C ⊆ H) (hq : Maximizing H C Q)
    (pairs : DefectivePairs C Q Prod.fst Prod.snd)
    (one : ∀ a ∈ Q, score C a.1 a.2 = 1)
    (cnt : (incidences H C).card = 2 * Q.card)
    (bad : ∀ p ∈ incidences H C, ∃ q ∈ incidences H C, q.1 ≠ p.1 ∧
      ∀ t ∈ incidences H C, t.1 = p.1 → ¬ CanPrescribe C {t.2,q.2}) :
    (incidences H C).card ≤ (links H C).card := by
  let D := fun a : Occ α => positions (H \ C) a.2
  have sub : Q.biUnion D ⊆ incidences H C := by
    intro i hi
    obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
    exact positions_subset _ (hq.1.1 _ ha).support hi
  have low : ∀ a ∈ Q, 2 ≤ (D a).card := by
    intro a ha
    have hv := hq.1.1 _ ha
    have hm := rob _ (hv.mono sc)
    rw [positions_add sc hv.2.1] at hm
    have := one a ha
    unfold score at this
    unfold D
    omega
  have eq : (Q.biUnion D).card = ∑ a ∈ Q, (D a).card :=
    card_biUnion (disjoint_positions _ hq.1.2)
  have full : Q.biUnion D = incidences H C := by
    apply eq_of_subset_of_card_le sub
    have := sum_le_sum (s := Q) (f := fun _ => 2) low
    rw [sum_const,smul_eq_mul] at this
    omega
  have cap : ∀ a ∈ Q, (D a).card ≤ 2 := by
    intro a ha
    by_contra! hi
    have lt := sum_lt_sum (s := Q) (f := fun _ => 2) low ⟨a,ha,hi⟩
    rw [sum_const,smul_eq_mul] at lt
    rw [full] at eq
    omega
  rw [link_positions]
  apply le_of_eq
  symm
  apply card_image_of_injOn
  intro p hp r hr same
  obtain ⟨q,hq',ne,no⟩ := bad p hp
  obtain ⟨a,ha,qa⟩ := mem_biUnion.mp (full.symm ▸ hq' : q ∈ Q.biUnion D)
  have mem : ∀ t ∈ incidences H C, t.1 = p.1 → t ∈ D a := by
    intro t ht te
    obtain ⟨b,hb,tb⟩ := mem_biUnion.mp (full.symm ▸ ht : t ∈ Q.biUnion D)
    by_cases ba : b = a
    · exact ba ▸ tb
    exact (no t ht te (pairs b hb a ha ba (one b hb) (one a ha) _
      (mem_inter.mp (mem_sigma.mp tb).2).2 _ (mem_inter.mp (mem_sigma.mp qa).2).2)).elim
  have le := card_le_one.mp (show ((D a).erase q).card ≤ 1 by
    rw [card_erase_of_mem qa]
    have := cap _ ha
    omega)
  exact le _ (mem_erase.mpr ⟨fun h => ne (congrArg Sigma.fst h.symm),mem _ hp rfl⟩) _
    (mem_erase.mpr ⟨fun h => ne ((congrArg Sigma.fst h.symm).trans same.symm),mem _ hr same.symm⟩)

structure BareCut (H : System α) (x : α) (K : System α) (c : System α → ℕ) : Prop where
  sub : K ⊆ del H {x}
  critical : Critical K
  drop : tau H = tau K + 1
  lost : verts H \ verts K = {x}
  sharp : ∀ C ∈ comps K, Sharp H C (c C)
  pos : (incidences H K).card = 2 * deg H x + 3 * (del H {x} \ K).card
  cases :
    (deg H x = 4 ∧ K = del H {x} ∧ (∑ C ∈ comps K, c C) = 3 ∧ value unitCost K = 4) ∨
    (deg H x = 3 ∧ (del H {x} \ K).card = 1 ∧ (∑ C ∈ comps K, c C) = 3 ∧
      value unitCost K = 4) ∨
    (deg H x = 3 ∧ K = del H {x} ∧ 1 ≤ ∑ C ∈ comps K, c C ∧
      (∑ C ∈ comps K, c C) ≤ 2 ∧ value unitCost K = 2)

theorem P3Cut.bare (d : P3Cut H x K c) : BareCut H x K c :=
  ⟨d.sub,d.critical,d.drop,d.lost,d.sharp,d.pos,d.cases⟩

theorem BareCut.strict (d : BareCut H x K c) (hx : x ∈ verts H) : K ⊂ H :=
  lt_of_le_of_lt d.sub (del_strict hx)

end JSP621.Score
