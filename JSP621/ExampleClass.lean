module

public import JSP621.Example
public import JSP621.Insertion

/-! The fourteen-point system is tight in Liu's Q class. A strict
subfamily gap excludes F and Q by cardinality for all relabelings. -/

@[expose] public section

namespace JSP621.Example14

open E757 Finset PA757

variable {α : Type*} [DecidableEq α] {g : ℕ → α}
  {G : Finset (Finset α)}

theorem inject_edges (hg : Set.InjOn g ↑V) : Set.InjOn (Finset.image g) ↑H := by
  intro e he f hf eq
  exact (image_eq_image_iff_of_injOn hg (edge_subset he) (edge_subset hf)).mp eq

theorem edge_count (hg : Set.InjOn g ↑V) : (copy g).card = 12 := by
  rw [copy, card_image_of_injOn (inject_edges hg), structure_check.2.1]

theorem card3 (hg : Set.InjOn g ↑V) : ∀ e ∈ copy g, e.card = 3 := by
  intro e he
  obtain ⟨d,hd,rfl⟩ := mem_image.mp he
  rw [card_image_of_injOn (hg.mono (coe_subset.mpr (edge_subset hd)))]
  exact structure_check.2.2.1 _ hd

theorem gap (hg : Set.InjOn g ↑V) {J : Finset (Finset α)} (hj : J ⊆ copy g)
    (hlo : 2 ≤ J.card) (hhi : J.card < 12) : J.card + 3 ≤ (verts J).card := by
  obtain ⟨K,hk,rfl⟩ := subset_image_iff.mp hj
  have hv : verts K ⊆ V := by
    intro i hi
    obtain ⟨e,he,hie⟩ := mem_biUnion.mp hi
    exact edge_subset (hk he) hie
  rw [card_image_of_injOn ((inject_edges hg).mono (coe_subset.mpr hk))] at hlo hhi ⊢
  rw [verts_image,card_image_of_injOn (hg.mono (coe_subset.mpr hv))]
  exact gap_check K (mem_powerset.mpr hk) hlo hhi

theorem sparse (hg : Set.InjOn g ↑V) : Sparse (copy g) := by
  intro S hs
  let J := (copy g).filter (· ⊆ S)
  have hj : J ⊆ copy g := filter_subset _ _
  have hv : verts J ⊆ S := biUnion_subset_iff_forall_subset.mpr
    (fun _ he => (mem_filter.mp he).2)
  have hn := card_le_card hv
  change J.card + 2 ≤ S.card
  by_cases hhi : J.card < 12
  · by_cases hlo : 2 ≤ J.card
    · have := gap hg hj hlo hhi
      omega
    by_cases hp : 0 < J.card
    · obtain ⟨e,he⟩ := card_pos.mp hp
      have h := card_le_card (show e ⊆ S from (mem_filter.mp he).2)
      rw [card3 hg e (hj he)] at h
      omega
    omega
  have heq : J = copy g := eq_of_subset_of_card_le hj (by rw [edge_count hg]; omega)
  rw [heq,order hg] at hn
  rw [heq,edge_count hg]
  omega

theorem linear (hg : Set.InjOn g ↑V) : IsL3 (copy g) := by
  refine ⟨card3 hg, ?_⟩
  intro e he f hf hne
  have hsub : ({e,f} : Finset (Finset α)) ⊆ copy g :=
    insert_subset he (singleton_subset_iff.mpr hf)
  have h := gap hg hsub (card_pair hne).ge (by rw [card_pair hne]; decide)
  have hv : verts ({e,f} : Finset (Finset α)) = e ∪ f := by simp [verts]
  rw [card_pair hne,hv] at h
  have hh := card_inter_add_card_union e f
  rw [card3 hg e he,card3 hg f hf] at hh
  omega

private def patternF : Finset (Finset (Fin 7)) :=
  {{0,1,2},{0,3,4},{0,5,6},{1,3,5},{2,4,6}}

private def patternQ : Finset (Finset (Fin 8)) :=
  {{6,0,1},{7,1,2},{6,2,3},{7,3,4},{6,4,5},{7,5,0}}

private theorem exclude {n : ℕ} (hg : Set.InjOn g ↑V) (p : Finset (Finset (Fin n)))
    (hc : p.card + 2 = n) (hlo : 2 ≤ p.card) (hhi : p.card < 12)
    (f : Fin n → α) (hf : Function.Injective f) :
    ¬ p.image (Finset.image f) ⊆ copy g := by
  intro h
  have he := card_image_of_injective p (image_injective hf)
  have hv := gap hg h (hlo.trans he.ge) (by rw [he]; exact hhi)
  rw [he,verts_image,card_image_of_injective _ hf] at hv
  have hle := card_le_univ (verts p)
  rw [Fintype.card_fin] at hle
  omega

theorem classQ (hg : Set.InjOn g ↑V) : ClassQ (copy g) := by
  refine ⟨⟨linear hg,?_⟩, sparse hg, ?_⟩
  · intro f hf h
    apply exclude hg patternF (by decide) (by decide) (by decide) f hf
    simp only [patternF,image_insert,image_singleton,insert_subset_iff,singleton_subset_iff]
    exact h
  · intro f hf h
    apply exclude hg patternQ (by decide) (by decide) (by decide) f hf
    simp only [patternQ,image_insert,image_singleton,insert_subset_iff,singleton_subset_iff]
    exact h

theorem critical (hg : Set.InjOn g ↑V) : Critical (copy g) := by
  intro e he
  rw [erase_tau hg he,tau_eq hg]
  decide

theorem tight (hg : Set.InjOn g ↑V) : 9 * tau (copy g) + 2 = 4 * (verts (copy g)).card := by
  rw [tau_eq hg,order hg]

end JSP621.Example14
