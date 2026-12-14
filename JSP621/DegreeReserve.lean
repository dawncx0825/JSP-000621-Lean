module
public import JSP621.DegreeCut

/-! Reserve one link at the exceptional component. Each link assigned
to another component leaves at most one incidence here. -/
@[expose] public section
namespace JSP621.Score.DegreeCut
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H K C : System α} {x : α}
  {c : System α → ℕ} {e₀ : Finset α}
variable (d : DegreeCut H K x c)
include d

theorem no_cover
    {U : System α → Finset α} (hu : ∀ C ∈ comps K, IsTauSet C (U C))
    (hit : ∀ e ∈ H \ K, ∃ C ∈ comps K, (e ∩ U C).Nonempty) : False := by
  have hn := d.edges
  have tr : IsTransversal H ((comps K).biUnion U) := by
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
  rw [sum_congr rfl (fun C hc => (hu C hc).2),← tau_eq_sum_comps hn,d.drop] at le
  omega

theorem reserve (hc : C ∈ comps K) (he : e₀ ∈ links H C)
    (extra : ∀ L ⊆ links H C, L.card ≤ c C + 1 → e₀ ∈ L →
      (∀ e ∈ links H C \ L, (e ∩ verts C).card ≤ 1) →
      ∃ T, IsTauSet C T ∧ IsTransversal L T) : False := by
  have hl := mem_biUnion.mpr ⟨C,hc,he⟩
  obtain ⟨f,inj,hf⟩ := strict_reserve (links H) c hl (d.matching)
    (by rw [d.full,d.count,d.slots])
  let D := ((comps K).biUnion (links H)).erase e₀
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
  have sub : ∀ A, W A ⊆ links H A := by
    intro A e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    rw [← (show (f i).1 = A from (mem_filter.mp hi).2)]
    exact (hf i).2.1
  have can : ∀ A ∈ comps K, ∃ T, IsTauSet A T ∧ IsTransversal (W A) T ∧
      (A = C → (e₀ ∩ T).Nonempty) := by
    intro A ha
    by_cases eq : A = C
    · subst A
      have small : ∀ e ∈ links H C \ insert e₀ (W C), (e ∩ verts C).card ≤ 1 := by
        intro e hed
        obtain ⟨el,no⟩ := mem_sdiff.mp hed
        have ek : e ∈ H \ K := d.full ▸ mem_biUnion.mpr ⟨C,hc,el⟩
        have ex : x ∈ e := by
          by_contra n
          exact (mem_sdiff.mp ek).2 (d.eq.symm ▸ mem_filter.mpr
            ⟨(mem_sdiff.mp ek).1,by simpa using n⟩)
        let i : ↥D := ⟨e,mem_erase.mpr ⟨fun eq => no (mem_insert.mpr (Or.inl eq)),
          d.full.symm ▸ ek⟩⟩
        have ne : (f i).1 ≠ C := fun h => no (mem_insert_of_mem
          (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_attach _ _,h⟩,rfl⟩))
        obtain ⟨y,hy⟩ := (mem_filter.mp (hf i).2.1).2
        have xc : x ∉ verts K := by
          rw [d.eq]
          exact fun h => disjoint_left.mp (disjoint_verts_del _ _) h (mem_singleton_self _)
        have yx : y ≠ x := fun eq => xc (eq ▸ verts_mono
          (isClosedIn_of_mem_comps (hf i).1).1 (mem_inter.mp hy).2)
        have lost : ({y,x} : Finset α) ⊆ e \ verts C :=
          insert_subset (mem_sdiff.mpr ⟨(mem_inter.mp hy).1,
            disjoint_left.mp (disjoint_verts_of_comps (hf i).1 hc ne) (mem_inter.mp hy).2⟩)
          (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ex,fun h => xc
            (verts_mono (isClosedIn_of_mem_comps hc).1 h)⟩))
        have le := card_le_card lost
        rw [card_pair yx] at le
        have := card_sdiff_add_card_inter e (verts C)
        have := d.first.cl.1.1.card3 _ (mem_sdiff.mp ek).1
        omega
      obtain ⟨T,ht,hit⟩ := extra _ (insert_subset he (sub C)) ((card_insert_le ..).trans
        (Nat.add_le_add_right (cap C) 1)) (mem_insert_self _ _) small
      exact ⟨T,ht,fun e h => hit _ (mem_insert_of_mem h),fun _ => hit _ (mem_insert_self _ _)⟩
    obtain ⟨T,ht,hm⟩ := (d.sharp A ha).2.1.capacity _ (sub A) (cap A)
    exact ⟨T,ht,hm,fun h => (eq h).elim⟩
  choose! U hu using can
  apply d.no_cover (U:=U) (fun A ha => (hu A ha).1)
  intro e he
  by_cases eq : e = e₀
  · subst e
    exact ⟨C,hc,(hu C hc).2.2 rfl⟩
  let i : ↥D := ⟨e,mem_erase.mpr ⟨eq,d.full.symm ▸ he⟩⟩
  exact ⟨_,(hf i).1,(hu _ (hf i).1).2.1 e (mem_image.mpr
    ⟨i,mem_filter.mpr ⟨mem_attach _ _,rfl⟩,rfl⟩)⟩

end JSP621.Score.DegreeCut
