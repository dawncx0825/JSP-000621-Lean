module
public import JSP621.RawArms

/-!
Two separate components containing the retained edges would each save
one point when covering the exterior. This excludes a split whenever the
other components can meet all exterior edges omitted by the reduction.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α]

theorem raw_split {G K : System α} {f j : Finset α}
    (hne : ∀ e ∈ K, e.Nonempty) (ck : Critical K) (ht : tau K = tau G + 1)
    (hf : f ∈ K) (hj : j ∈ K) (nf : f ∉ G) (nj : j ∉ G)
    (sep : ∀ C ∈ comps K, f ∈ C → j ∉ C)
    (hcov : ∀ e ∈ G \ K, ∃ C ∈ comps K, f ∉ C ∧ j ∉ C ∧ e ∈ links G C)
    (hside : ∀ C ∈ comps K, f ∉ C → j ∉ C → ∃ U, IsTauSet C U ∧ IsTransversal (links G C) U) :
    False := by
  let special := fun C : System α => f ∈ C ∨ j ∈ C
  have pieces : ∀ C ∈ comps K, ∃ U : Finset α,
      U.card + (if special C then 1 else 0) ≤ tau C ∧ IsTransversal (C ∩ G) U ∧
      (f ∉ C → j ∉ C → IsTransversal (links G C) U) := by
    intro C hc
    have drop : ∀ d ∈ C, d ∉ G → ∃ U : Finset α,
        U.card + 1 ≤ tau C ∧ IsTransversal (C ∩ G) U := by
      intro d hd ng
      obtain ⟨T,hT,-⟩ := exists_tauSet (E := C.erase d) (fun e he =>
        hne e ((isClosedIn_of_mem_comps hc).1 (mem_of_mem_erase he)))
      refine ⟨T,by rw [hT.2]; exact ck.component hne hc _ hd,?_⟩
      intro e he
      obtain ⟨ec,eg⟩ := mem_inter.mp he
      exact hT.1 e (mem_erase.mpr ⟨fun eq => ng (eq ▸ eg),ec⟩)
    by_cases h : special C
    · rw [ite_eq_left h]
      rcases h with h|h
      · obtain ⟨U,cu,tu⟩ := drop f h nf
        exact ⟨U,cu,tu,fun no => (no h).elim⟩
      obtain ⟨U,cu,tu⟩ := drop j h nj
      exact ⟨U,cu,tu,fun _ no => (no h).elim⟩
    rw [ite_eq_right h]
    obtain ⟨U,hu,tu⟩ := hside C hc (fun hf => h (Or.inl hf)) (fun hj => h (Or.inr hj))
    exact ⟨U,by rw [hu.2];omega,fun e he => hu.1 e (mem_inter.mp he).1,fun _ _ => tu⟩
  choose! U hu using pieces
  have member : ∀ e ∈ K, ∃ C ∈ comps K, e ∈ C := by
    intro e he
    exact mem_biUnion.mp (show e ∈ (comps K).biUnion id by rw [biUnion_comps hne];exact he)
  have cover : IsTransversal G ((comps K).biUnion U) := by
    intro e he
    have localHit : ∃ C ∈ comps K, (e ∩ U C).Nonempty := by
      by_cases ke : e ∈ K
      · obtain ⟨C,hc,ec⟩ := member e ke
        exact ⟨C,hc,(hu C hc).2.1 e (mem_inter.mpr ⟨ec,he⟩)⟩
      obtain ⟨C,hc,fc,jc,ec⟩ := hcov e (mem_sdiff.mpr ⟨he,ke⟩)
      exact ⟨C,hc,(hu C hc).2.2 fc jc e ec⟩
    obtain ⟨C,hc,x,hx⟩ := localHit
    exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_biUnion.mpr ⟨C,hc,(mem_inter.mp hx).2⟩⟩⟩
  obtain ⟨A,ha,fa⟩ := member f hf
  obtain ⟨B,hb,jb⟩ := member j hj
  have ab : A ≠ B := fun eq => sep A ha fa (eq ▸ jb)
  have both : ({A,B} : Finset (System α)) ⊆ comps K :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  have many : 2 ≤ ∑ C ∈ comps K, (if special C then 1 else 0 : ℕ) := by
    have sa : special A := Or.inl fa
    have sb : special B := Or.inr jb
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg both (fun _ _ _ => Nat.zero_le _))
    rw [sum_pair ab,ite_eq_left sa,ite_eq_left sb]
  have total := sum_le_sum (s := comps K) (fun C hc => (hu C hc).1)
  rw [sum_add_distrib,← tau_eq_sum_comps hne] at total
  have bound := (tau_le_card cover).trans card_biUnion_le
  omega

end JSP621.Score
