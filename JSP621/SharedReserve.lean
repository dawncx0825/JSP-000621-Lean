module
public import JSP621.SharedSelection

/-! Reserve a link at a saturated one-slot component. -/
@[expose] public section
namespace JSP621.Score.SharedRow
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H G A D S K C : System α} {T : Finset α}
  {g : ℕ → α} {c : System α → ℕ}
local notation "N" => (insert T G)
variable (h : SharedRow H G A D T g) (d : SharedCost (insert T G) K S T (g 6) c)
include h d
theorem matching_at :
    ∀ X ⊆ comps K, X.Nonempty → ∑ C ∈ X, c C < (X.biUnion (links N)).card := by
  intro X hX ne
  exact strict_matching h.tr.co h.hn h.tr.crit X c ne
    (fun C hc => ⟨nonempty_of_mem_comps (hX hc),
      lt_of_le_of_lt (isClosedIn_of_mem_comps (hX hc)).1 (lt_of_le_of_lt d.sub (del_strict (verts_mono h.sub h.hub.1)))⟩)
    (fun _ ha _ hb n => disjoint_verts_of_comps (hX ha) (hX hb) n)
    (fun C hc => (d.slot C (hX hc)).capacity)

theorem no_cover_at
    {U : System α → Finset α} (hu : ∀ C ∈ comps K, IsTauSet C (U C))
    (hit : ∀ e ∈ N \ K, ∃ C ∈ comps K, (e ∩ U C).Nonempty) : False := by
  have hn : ∀ e ∈ K, e.Nonempty := fun _ he => h.hn _ (del_subset _ _ (d.sub he))
  have tr : IsTransversal N ((comps K).biUnion U) := by
    intro e he
    have localHit : ∃ C ∈ comps K, (e ∩ U C).Nonempty := by
      by_cases ek : e ∈ K
      · obtain ⟨C,hc,ec⟩ := mem_biUnion.mp
          (show e ∈ (comps K).biUnion id by rw [biUnion_comps hn];exact ek)
        exact ⟨C,hc,(hu C hc).1 _ ec⟩
      exact hit e (mem_sdiff.mpr ⟨he,ek⟩)
    obtain ⟨C,hc,y,hy⟩ := localHit
    exact ⟨y,mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_biUnion.mpr ⟨C,hc,(mem_inter.mp hy).2⟩⟩⟩
  have le := (tau_le_card tr).trans card_biUnion_le
  rw [sum_congr rfl (fun C hc => (hu C hc).2),← tau_eq_sum_comps hn,←d.cost] at le
  omega

/-- The reserved link may also be the extra edge of a critical reduction. -/
theorem reserve_off
    (sat : (∑ C ∈ comps K, c C) + 1 = (N \ K).card) (hc : C ∈ comps K) (one : c C = 1)
    {p : Position α} (hp : p ∈ incidences N C) :
    ∃ q ∈ incidences N C, q.1 ≠ p.1 ∧
      ∀ t ∈ incidences N C, t.1 = p.1 → ¬ CanPrescribe C {t.2,q.2} := by
  by_contra! joint
  have matching := h.matching_at d
  have all := eq_of_subset_of_card_le (surviving_links N K) (by
    have := matching _ (Subset.refl _) ⟨C,hc⟩
    rw [←sat]
    exact this)
  have hl : p.1 ∈ (comps K).biUnion (links N) :=
    mem_biUnion.mpr ⟨C,hc,by rw [link_positions];exact mem_image_of_mem _ hp⟩
  obtain ⟨f,inj,hf⟩ := strict_reserve (links N) c hl matching
    (by rw [all,sat])
  let D := ((comps K).biUnion (links N)).erase p.1
  let V := fun A : System α => D.attach.filter fun i => (f i).1 = A
  let W := fun A : System α => (V A).image Subtype.val
  have cap : ∀ A, (W A).card ≤ c A := by
    intro A
    have bound : (V A).card ≤ (range (c A)).card := by
      apply card_le_card_of_injOn (fun i => (f i).2)
      · intro i hi
        have eq : (f i).1 = A := (mem_filter.mp hi).2
        exact mem_range.mpr (eq ▸ (hf i).2.2)
      intro i hi j hj ij
      have ei : (f i).1 = A := (mem_filter.mp hi).2
      have ej : (f j).1 = A := (mem_filter.mp hj).2
      exact inj (Sigma.ext (ei.trans ej.symm) (heq_of_eq ij))
    exact card_image_le.trans (by rw [card_range] at bound; exact bound)
  have sub : ∀ A, W A ⊆ links N A := by
    intro A e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    rw [← (show (f i).1 = A from (mem_filter.mp hi).2)]
    exact (hf i).2.1
  have can : ∀ A ∈ comps K, ∃ T, IsTauSet A T ∧ IsTransversal (W A) T ∧
      (A = C → (p.1 ∩ T).Nonempty) := by
    intro A ha
    by_cases eq : A = C
    · subst A
      rcases (W C).eq_empty_or_nonempty with hw|hw
      · have kn : ∀ e ∈ K, e.Nonempty := fun _ he => h.hn _ (del_subset _ _ (d.sub he))
        obtain ⟨T,ht,hm⟩ := (d.crit.component kn hc).available
          (fun _ he => kn _ ((isClosedIn_of_mem_comps hc).1 he)) (point_mem hp)
        exact ⟨T,ht,by simp [hw,IsTransversal],fun _ => ⟨p.2,mem_inter.mpr
          ⟨(mem_inter.mp (mem_sigma.mp hp).2).1,hm⟩⟩⟩
      obtain ⟨e,ew⟩ := card_eq_one.mp (show (W C).card = 1 by
        have := cap C;have := hw.card_pos;omega)
      have hw' : e ∈ W C := by rw [ew];simp
      have ne : e ≠ p.1 := by
        obtain ⟨i,_,rfl⟩ := mem_image.mp hw'
        exact (mem_erase.mp i.property).1
      have el := sub C hw'
      rw [link_positions] at el
      obtain ⟨q,hq,rfl⟩ := mem_image.mp el
      obtain ⟨t,ht,te,T,hT,hm⟩ := joint q hq ne
      refine ⟨T,hT,?_,fun _ => ⟨t.2,mem_inter.mpr
        ⟨te ▸ (mem_inter.mp (mem_sigma.mp ht).2).1,hm (by simp)⟩⟩⟩
      intro g hg
      rw [ew,mem_singleton] at hg
      exact ⟨q.2,mem_inter.mpr ⟨hg.symm ▸ (mem_inter.mp (mem_sigma.mp hq).2).1,hm (by simp)⟩⟩
    obtain ⟨T,ht,hm⟩ := (d.slot A ha).capacity _ (sub A) (cap A)
    exact ⟨T,ht,hm,fun h => (eq h).elim⟩
  choose! U hu using can
  apply h.no_cover_at d (U:=U) (fun A ha => (hu A ha).1)
  intro e he
  by_cases eq : e = p.1
  · subst e
    exact ⟨C,hc,(hu C hc).2.2 rfl⟩
  let i : ↥D := ⟨e,mem_erase.mpr ⟨eq,all.symm ▸ he⟩⟩
  exact ⟨_,(hf i).1,(hu _ (hf i).1).2.1 e (mem_image.mpr
    ⟨i,mem_filter.mpr ⟨mem_attach _ _,rfl⟩,rfl⟩)⟩

end JSP621.Score.SharedRow
