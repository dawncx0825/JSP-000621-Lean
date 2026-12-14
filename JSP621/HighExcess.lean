module
public import JSP621.DegreeBudget

/-!
Consequences of the weak deletion estimate, before any replacement.
A tight deletion cannot have a low-degree neighbor outside the deleted
set. This also rules out a leaf at excess six or higher.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H O : System α} {P : Finset (Occ α)}

structure Step (H O : System α) (P : Finset (Occ α)) : Prop where
  ha : InA H
  co : Connected H
  cr : Critical H
  ih : ∀ D ⊂ H, Critical D → Connected D → Core unitCost O D
  hp : Maximizing O H P

noncomputable def gap (H : System α) (P : Finset (Occ α)) : ℤ :=
  excess (value unitCost H) (amount H P)

theorem Step.delete (h : Step H O P) {X : Finset α} (hx : X ⊆ verts H)
    (hn : X.Nonempty) (ht : tau H ≤ tau (del H X) + 1) :
    gap H P + 4 * X.card + (∑ x ∈ X, deg H x : ℕ) ≤ 17 ∧
    (gap H P + 4 * X.card + (∑ x ∈ X, deg H x : ℕ) = 17 →
      ∀ e ∈ H, (e ∩ X).Nonempty → ∀ z ∈ e, z ∉ X → 3 ≤ deg H z) := by
  classical
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical (h.ha.mono (del_subset H X)).edges_nonempty
  have s : K ⊂ H := lt_of_le_of_lt hk (del_ssubset hx hn)
  let b : System α → ℕ := fun C => if Free H C then 1 else 0
  have hb := degree_budget h.ha h.co h.cr h.ih h.hp s ck b
    (by intro C _; unfold b; split <;> decide) (by intro C _; simp [b])
  have sub : X ⊆ verts H \ verts K := (removed_subset hx).trans
    (sdiff_subset_sdiff (Subset.refl _) (verts_mono hk))
  have hh := card_le_card sub
  have hd := sum_le_sum_of_subset (f := deg H) sub
  unfold gap
  refine ⟨by omega,?_⟩
  intro eq e he hmeet z hz hzx
  have hxt := eq_of_subset_of_card_le sub (by omega)
  have hem : e ∉ K := fun h' => not_disjoint_iff.mpr
    (by obtain ⟨x,hx⟩ := hmeet; exact ⟨x,(mem_inter.mp hx).1,(mem_inter.mp hx).2⟩)
    (mem_filter.mp (hk h')).2
  have hv : z ∈ verts K := by
    by_contra neg
    rw [hxt] at hzx
    exact hzx (mem_sdiff.mpr ⟨mem_verts_of_mem he hz,neg⟩)
  let C := compOf K z
  have hc : C ∈ comps K := mem_comps.mpr ⟨z,hv,rfl⟩
  have cs := (isClosedIn_of_mem_comps hc).1
  have cb : b C ≤ ∑ D ∈ comps K, b D :=
    single_le_sum (f := b) (fun _ _ => Nat.zero_le _) hc
  by_contra! low
  have hf : Free H C := by
    refine ⟨⟨e,z⟩,mem_sigma.mpr ⟨mem_sdiff.mpr ⟨he,fun hg => hem (cs hg)⟩,
      mem_inter.mpr ⟨hz,mem_verts_compOf hv⟩⟩,?_⟩
    intro a ha hz'
    have h1 : 2 ≤ deg C z := ha.degree hz'
    have h2 : C ⊆ H.erase e := fun f hf =>
      mem_erase.mpr ⟨fun e' => hem (e' ▸ cs hf),s.1 (cs hf)⟩
    have := E757.deg_mono h2 z
    have := E757.deg_erase_add_one he hz
    omega
  have : b C = 1 := by simp [b,hf]
  omega

theorem Step.pair (h : Step H O P) {x y : α} (hx : x ∈ verts H) (hy : y ∈ verts H)
    (ne : x ≠ y) (hi : Incomp H x y) :
    gap H P + deg H x + deg H y ≤ 9 ∧
    (gap H P + deg H x + deg H y = 9 →
      ∀ e ∈ H, x ∈ e → ∀ z ∈ e, z ≠ x → z ≠ y → 3 ≤ deg H z) := by
  have hd := h.delete (insert_subset hx (singleton_subset_iff.mpr hy))
    (insert_nonempty _ _) (incomp_del_le h.ha ne hi)
  rw [card_pair ne,sum_pair ne] at hd
  refine ⟨by omega,?_⟩
  intro eq e he hxe z hz nx ny
  exact hd.2 (by omega) e he ⟨x,mem_inter.mpr ⟨hxe,by simp⟩⟩ z hz (by simp [nx,ny])

theorem Step.no_leaf (h : Step H O P) (high : 6 ≤ gap H P) :
    ∀ x ∈ verts H, 2 ≤ deg H x := by
  intro x hx
  by_contra! low
  have dx : deg H x = 1 := by have := one_le_deg hx; omega
  obtain ⟨e,he,hxe⟩ := in_verts_iff.mp hx
  have hsize := h.ha.1.card3 e he
  have h2 : (e.erase x).card = 2 := by rw [card_erase_of_mem hxe,hsize]
  obtain ⟨y,z,nyz,hyz⟩ := card_eq_two.mp h2
  have hy := mem_erase.mp (show y ∈ e.erase x by rw [hyz]; simp)
  have hz := mem_erase.mp (show z ∈ e.erase x by rw [hyz]; simp)
  have by' := h.pair hx (mem_verts_of_mem he hy.2) hy.1.symm
    (leaf_incomp dx he hxe hy.2 hy.1.symm)
  have bz := h.pair hx (mem_verts_of_mem he hz.2) hz.1.symm
    (leaf_incomp dx he hxe hz.2 hz.1.symm)
  have dy : 2 ≤ deg H y := by
    by_contra! l
    have := one_le_deg (mem_verts_of_mem he hy.2)
    have sing := (h.cr.cutFree h.ha.edges_nonempty h.co).double_leaf h.ha he hxe hy.2
      hy.1.symm dx (by omega)
    unfold gap excess at high
    rw [ordinary_value,sing,tau_singleton hsize,verts_singleton,hsize,card_singleton] at high
    omega
  have := by'.2 (by omega) e he hxe z hz.2 hz.1 nyz.symm
  omega

theorem Step.compatible (h : Step H O P) (high : 6 ≤ gap H P) : Compatible H := by
  intro x hx y hy
  by_cases ne : x = y
  · subst y
    obtain ⟨T,ht,hm⟩ := h.cr.available h.ha.edges_nonempty hx
    exact ⟨T,ht,by simpa using hm⟩
  by_contra neg
  have hi : Incomp H x y := fun T ht hm =>
    neg ⟨T,ht,insert_subset hm.1 (singleton_subset_iff.mpr hm.2)⟩
  have := (h.pair hx hy ne hi).1
  have := h.no_leaf high x hx
  have := h.no_leaf high y hy
  omega

theorem Step.vertex (h : Step H O P) {x : α} (hx : x ∈ verts H) :
    gap H P + deg H x ≤ 13 ∧ (gap H P + deg H x = 13 →
      ∀ e ∈ H, x ∈ e → ∀ z ∈ e, x ≠ z → 3 ≤ deg H z) := by
  have hd := h.delete (singleton_subset_iff.mpr hx) (singleton_nonempty _)
    (tau_le_tau_del_add_one h.ha.edges_nonempty x)
  rw [card_singleton,sum_singleton] at hd
  refine ⟨by omega,?_⟩
  intro eq e he hxe z hz ne
  exact hd.2 (by omega) e he ⟨x,mem_inter.mpr ⟨hxe,by simp⟩⟩ z hz (by simp [ne.symm])

theorem Step.upper (h : Step H O P) (hs : Sparse H) : gap H P ≤ 9 := by
  by_contra! high
  have hm := sparse_count h.ha hs h.co.1
  have hh : ∃ x ∈ verts H, 3 ≤ deg H x := by
    by_contra! hu
    have hd := sum_le_sum (s := verts H) (f := deg H) (g := fun _ => 2)
      (fun x hx => Nat.le_of_lt_succ (hu x hx))
    rw [sum_deg_eq h.ha.1,sum_const,smul_eq_mul] at hd
    have ht := h.cr.twice_tau h.ha.edges_nonempty h.co
    unfold gap excess at high
    rw [ordinary_value] at high
    omega
  have hl : ∃ x ∈ verts H, deg H x ≤ 2 := by
    by_contra! hu
    have hd := sum_le_sum (s := verts H) (f := fun _ => 3) (g := deg H) hu
    rw [sum_deg_eq h.ha.1,sum_const,smul_eq_mul] at hd
    omega
  obtain ⟨x,hx,dx,e,he,hxe,y,hye,ne,dy⟩ := mixed_edge h.co hh hl
  have v := h.vertex hx
  have := v.2 (by omega) e he hxe y hye ne
  omega

end JSP621.Score
