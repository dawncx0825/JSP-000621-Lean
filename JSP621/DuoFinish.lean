module
public import JSP621.DuoBlank
public import JSP621.P3Private

/-!
A clean split has six positions in total. Neither side can have only
two positions by the compression lemma, so each has three. Excluding
a private link then forces every link to cross. This is the exact
hypothesis needed by the minimum-side argument.
-/
@[expose] public section
namespace JSP621.Merge
open E757 PA757 Finset Score Packing
variable {α : Type*} [DecidableEq α] {H C : System α} {t : α}

theorem three_each (first : FirstQ H) (blank : Blank H) (eq : value unitCost H = 3)
    (a : Tip H t) (two : P3Two H (del H {t})) (hc : C ∈ comps (del H {t})) :
    value unitCost C = 1 ∧ (incidences H C).card = 3 := by
  obtain ⟨_,_,_,_,cnt⟩ := first.p3_clean blank eq a.mem a.three a.low
  have total := (positions_bound H (del H {t})).trans cnt.le
  have copy := two
  obtain ⟨U,V,uv,parts,vu,vv,iu,_,iv,_⟩ := copy
  have hu : U ∈ comps (del H {t}) := by simp [parts]
  have hv : V ∈ comps (del H {t}) := by simp [parts]
  have nu := no_two_inc first blank eq a two hu
  have nv := no_two_inc first blank eq a two hv
  rw [parts,sum_pair uv] at total
  change (incidences H U).card ≠ 2 at nu
  change (incidences H V).card ≠ 2 at nv
  rw [parts,mem_insert,mem_singleton] at hc
  rcases hc with rfl|rfl
  · exact ⟨vu,by omega⟩
  exact ⟨vv,by omega⟩

theorem all_cross (first : FirstQ H) (blank : Blank H) (eq : value unitCost H = 3)
    (ht : t ∈ verts H) (dt : deg H t = 3) (low : NearLow H t) : Cross H t := by
  have two := first.p3_two blank eq ht dt low
  intro C hc
  obtain ⟨val,cnt⟩ := three_each first blank eq ⟨ht,dt,low⟩ two hc
  have np := first.p3_no_one blank eq ht dt low two hc val cnt
  let D := del H {t}
  have sub : C ⊆ D := (isClosedIn_of_mem_comps hc).1
  have pos : incidences H C = positions (H \ D) (verts C) :=
    Subset.antisymm (component_positions hc) (fun p hp => mem_sigma.mpr
      ⟨sdiff_subset_sdiff (Subset.refl _) sub (mem_sigma.mp hp).1,(mem_sigma.mp hp).2⟩)
  rw [pos,positions,card_sigma] at cnt
  have num : (H \ D).card = 3 := by
    have : H.card = D.card + deg H t := card_eq_card_del_add_deg H t
    rw [card_sdiff_of_subset (show D ⊆ H from del_subset _ _)]
    omega
  have le : ∀ e ∈ H \ D, (e ∩ verts C).card ≤ 1 := by
    intro e he
    obtain ⟨he,n⟩ := mem_sdiff.mp he
    have te : t ∈ e := by
      by_contra bad
      exact n (mem_del_of_not_mem he bad)
    have ss : e ∩ verts C ⊆ e.erase t := by
      intro z hz
      exact mem_erase.mpr ⟨fun eq => x_not_mem_verts_comp hc (eq ▸ (mem_inter.mp hz).2),
        (mem_inter.mp hz).1⟩
    have b := card_le_card ss
    rw [card_erase_of_mem te,first.cl.1.1.card3 _ he] at b
    by_contra! bad
    exact np ⟨e,he,te,by omega⟩
  intro e he te
  have out : e ∈ H \ D := mem_sdiff.mpr ⟨he,fun h =>
    disjoint_left.mp (mem_filter.mp h).2 te (mem_singleton_self _)⟩
  by_contra no
  have lt := sum_lt_sum le ⟨e,out,lt_of_le_of_ne (le e out) no⟩
  rw [sum_const,smul_eq_mul,num,cnt] at lt
  omega

/-- Value three is impossible for a first unscored ordinary failure. -/
theorem no_three (first : FirstQ H) (blank : Blank H) (eq : value unitCost H = 3) :
    False :=
  no_cross first blank eq (fun _ => all_cross first blank eq)

end JSP621.Merge
