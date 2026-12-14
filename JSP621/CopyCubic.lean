module
public import JSP621.CopyRim

/-! The rim is connected using only rim-to-rim steps. Once there is
one external edge, subcubicity and exclusion of a low neighbor force
a unique external edge at every rim point. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction
variable {α : Type*} [DecidableEq α] {H G A : System α} {T : Finset α}
  {S : System ℕ} {g : ℕ → α}

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 4096 in
private theorem rim_table : ∀ S ∈ ({five,six} : Finset (System ℕ)),
    (∀ i ∈ rim, i ∈ S.biUnion id ∧ Overlap.valence S i = 2) ∧
    (∀ i ∈ S.biUnion id, i ∉ rim → Overlap.valence S i = 3) ∧
    (∀ R ∈ rim.powerset, R.Nonempty →
      (∀ e ∈ S, (e ∩ R).Nonempty → e ∩ rim ⊆ R) → R = rim) := by decide +kernel

theorem Label.rim_two (l : Label S A g) (s : S ∈ ({five,six} : Finset (System ℕ)))
    {i : ℕ} (hi : i ∈ rim) : g i ∈ verts A ∧ deg A (g i) = 2 := by
  obtain ⟨v,deg⟩ := (rim_table _ s).1 i hi
  exact ⟨l.vertex v,(l.degree v).symm.trans deg⟩

theorem Label.rim_of_two (l : Label S A g) (s : S ∈ ({five,six} : Finset (System ℕ)))
    {i : ℕ} (hi : i ∈ verts S) (two : deg A (g i) ≤ 2) : i ∈ rim := by
  by_contra no
  have h : deg A (g i) = 3 := (l.degree hi).symm.trans ((rim_table _ s).2.1 i hi no)
  omega

theorem Copy.cubic (a : Copy A) (d : TerminalTriple H G T)
    (first : FirstQ H) (rob : Robust (insert T G)) (sa : A ⊂ insert T G)
    (ok : ∀ x ∈ verts A, ClassQ (del (insert T G) {x})) :
    ∀ x ∈ verts A, deg (insert T G) x = 3 := by
  let N := insert T G
  have lo : ∀ x ∈ verts A, deg N x ≤ 3 := fun x hx =>
    (d.host first rob (ok _ hx)).subcubic (verts_mono sa.1 hx)
  obtain ⟨S,s,g,l⟩ := (show Copy A from a)
  let R := rim.filter fun i => deg N (g i) = 3
  have n : R.Nonempty := by
    have pos := d.co.2 A (N \ A) (card_pos.mp (by have := a.count;omega))
      (sdiff_nonempty.mpr sa.2) disjoint_sdiff_self_right (union_sdiff_of_subset sa.1)
    obtain ⟨x,hx⟩ := card_pos.mp pos
    obtain ⟨xa,xo⟩ := mem_inter.mp hx
    rw [← l.support] at xa
    obtain ⟨i,hi,rfl⟩ := mem_image.mp xa
    have := lo _ (l.vertex hi)
    have := split_degree sa.1 (g i)
    have := a.low _ (l.vertex hi)
    have := one_le_deg xo
    exact ⟨i,mem_filter.mpr ⟨l.rim_of_two s hi (by unfold N at *;omega),by unfold N at *;omega⟩⟩
  have all : R = rim := by
    refine (rim_table _ s).2.2 R (mem_powerset.mpr (filter_subset _ _)) n ?_
    rintro e he ⟨i,hit⟩ j hj
    obtain ⟨ie,ir⟩ := mem_inter.mp hit
    obtain ⟨ri,di⟩ := mem_filter.mp ir
    obtain ⟨je,rj⟩ := mem_inter.mp hj
    obtain ⟨vi,ti⟩ := l.rim_two s ri
    have no := a.no_near_low d first rob sa.1 ok vi ti di
    refine mem_filter.mpr ⟨rj,?_⟩
    by_cases eq : g i = g j
    · exact eq ▸ di
    have := lo _ (l.rim_two s rj).1
    by_contra ne
    exact no ⟨_,sa.1 (l.edge he),mem_image_of_mem _ ie,_,mem_image_of_mem _ je,eq,show deg N (g j) ≤ 2 by omega⟩
  intro x hx
  rw [← l.support] at hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  by_cases ir : i ∈ rim
  · exact (mem_filter.mp (all.symm ▸ ir : i ∈ R)).2
  have eq : deg A (g i) = 3 := (l.degree hi).symm.trans ((rim_table _ s).2.1 i hi ir)
  exact le_antisymm (lo _ (l.vertex hi)) (eq ▸ E757.deg_mono sa.1 (g i))

theorem Label.Q_proper (l : Label six A g) (d : TerminalTriple H G T)
    (sa : A ⊆ insert T G) : A ⊂ insert T G := by
  refine ⟨sa,fun rev => ?_⟩
  have co : IsTransversal (insert T G) (({6,7} : Finset ℕ).image g) := by
    intro e he
    have ha := rev he
    rw [← l.eq] at ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    obtain ⟨x,hx⟩ := six_noncritical.1 r hr
    exact ⟨g x,mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hx).1,
      mem_image_of_mem _ (mem_inter.mp hx).2⟩⟩
  have bound := (tau_le_card co).trans card_image_le
  rw [show ({6,7} : Finset ℕ).card = 2 by decide] at bound
  have pts := l.points
  have n := l.card
  have val := d.val
  rw [ordinary_value] at val
  rw [show (verts six).card = 8 by decide,Subset.antisymm sa rev] at pts
  rw [show six.card = 6 by decide,Subset.antisymm sa rev] at n
  omega

theorem Label.F_proper (l : Label five A g) {f m : Finset α} {x y t : α}
    (a : Terminal H G f m x y t) (first : FirstQ H) (blank : Blank H)
    (eq : value unitCost H = 2) (ts : T ⊆ terminals f m x y) (n : T.card = 3)
    (sa : A ⊆ insert T G) : A ⊂ insert T G := by
  refine ⟨sa,fun rev => ?_⟩
  let w : Fin 7 → ℕ := ![6,0,1,2,3,4,5]
  have inj : ∀ i j, w i = w j → i = j := by unfold w;decide +kernel
  have all : ∀ i, w i ∈ five.biUnion id := by unfold w;decide +kernel
  have hub : FHubs (insert T G) (g 6) := by
    refine ⟨g ∘ w,fun i j h => inj i j (l.inj (all i) (all j) h),rfl,?_,?_,?_,?_,?_⟩
    · simpa only [image_insert,image_singleton] using! sa (l.edge (show {6,0,1} ∈ five by decide))
    · simpa only [image_insert,image_singleton] using! sa (l.edge (show {6,2,3} ∈ five by decide))
    · simpa only [image_insert,image_singleton] using! sa (l.edge (show {6,4,5} ∈ five by decide))
    · simpa only [image_insert,image_singleton] using! sa (l.edge (show {0,2,4} ∈ five by decide))
    simpa only [image_insert,image_singleton] using! sa (l.edge (show {1,3,5} ∈ five by decide))
  exact a.no_spoke first blank eq ts n hub (by rw [← Subset.antisymm sa rev,← l.card];decide)

end JSP621.Score
