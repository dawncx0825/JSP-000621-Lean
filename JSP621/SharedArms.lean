module
public import JSP621.SharedRow

/-! The second obstruction either supplies one common endpoint or
a tight connected exterior subsystem containing all six arm positions. -/
@[expose] public section
namespace JSP621.Score.SharedRow
open E757 PA757 Finset Packing Block Obstruction FiveFrame
variable {α : Type*} [DecidableEq α] {H G A D : System α} {T : Finset α}
  {g : ℕ → α} {u : α} {e : Finset α} {i j : ℕ}
local notation "N" => insert T G
local notation "P" => offPair (insert T G) A g
local notation "J" => ({0,2,4} : Finset ℕ)
variable (d : SharedRow H G A D T g)
include d

theorem spoke (hu : u ∈ T) : ∃ e ∈ A, u ∈ e ∧ g 6 ∈ e := by
  rw [d.row,mem_insert,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact ⟨_,d.label.edge (by decide : ({6,0,1} : Finset ℕ) ∈ five),
      mem_image_of_mem _ (by decide : 0 ∈ ({6,0,1} : Finset ℕ)),
      mem_image_of_mem _ (by decide : 6 ∈ _)⟩
  · exact ⟨_,d.label.edge (by decide : ({6,2,3} : Finset ℕ) ∈ five),
      mem_image_of_mem _ (by decide : 2 ∈ ({6,2,3} : Finset ℕ)),
      mem_image_of_mem _ (by decide : 6 ∈ _)⟩
  · exact ⟨_,d.label.edge (by decide : ({6,4,5} : Finset ℕ) ∈ five),
      mem_image_of_mem _ (by decide : 4 ∈ ({6,4,5} : Finset ℕ)),
      mem_image_of_mem _ (by decide : 6 ∈ _)⟩

theorem hub : g 6 ∈ verts A ∧ g 6 ∉ T := by
  refine ⟨d.label.vertex (by decide),?_⟩
  intro h
  have := (d.degrees _ h).1
  rw [←d.label.degree (by decide : 6 ∈ verts five)] at this
  exact absurd this (by decide)

theorem common (b : ∃ p, Label five D p) :
    ∃ s ∉ verts A, ∀ i ∈ J, s ∈ P i := by
  obtain ⟨p,r⟩ := d.flip b
  have out : p 6 ∉ verts A := fun h => r.hub.2 (d.vd ▸ mem_inter.mpr ⟨h,r.hub.1⟩)
  refine ⟨p 6,out,?_⟩
  intro i hi
  obtain ⟨e,he,ie,pe⟩ := r.spoke (d.on hi)
  have ha : e ∉ A := fun h => out (mem_verts_of_mem h pe)
  have eq := (d.unique (d.on hi)).unique ⟨mem_sdiff.mpr ⟨d.sd he,ha⟩,ie⟩
    ⟨(d.edge hi).1,mem_insert_self _ _⟩
  exact (mem_insert.mp (eq ▸ pe : p 6 ∈ insert (g i) (P i))).resolve_left
    (fun h => r.hub.2 (h.symm ▸ d.on hi))

theorem distinct (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) : P i ≠ P j := by
  obtain ⟨ei,_,size,_,_⟩ := d.edge hi
  obtain ⟨ej,_,_,away,_⟩ := d.edge hj
  have diff : insert (g i) (P i) ≠ insert (g j) (P j) := by
    intro eq
    have h := mem_insert.mp (eq ▸ mem_insert_self (g i) (P i) : g i ∈ insert (g j) (P j))
    have sub : J ⊆ seven := by decide
    exact ne (d.inj (sub hi) (sub hj) (h.resolve_right fun hx =>
      disjoint_left.mp away hx (mem_verts_of_mem d.ta (d.on hi))))
  intro eq
  have := (card_le_card (subset_inter (subset_insert _ _) (eq ▸ subset_insert (g j) (P j) :
    P i ⊆ insert (g j) (P j)))).trans
      (d.tr.linear.linear _ (mem_sdiff.mp ei).1 _ (mem_sdiff.mp ej).1 diff)
  omega

theorem count : (del D T).card + 4 = D.card := by
  let S := D.erase T
  have eq := incidence_degree S T
  have one : ∀ v ∈ T, deg S v = 1 := by
    intro v hv
    have de := (d.degrees _ hv).2.1
    unfold S deg
    rw [filter_erase,card_erase_of_mem (mem_filter.mpr ⟨d.td,hv⟩)]
    exact congrArg (· - 1) de
  rw [sum_congr rfl one,sum_const,smul_eq_mul,mul_one,d.three] at eq
  let U := S \ del S T
  have rem : (positions S T).card = U.card := by
    unfold positions
    rw [card_sigma]
    have s : U ⊆ S := sdiff_subset
    rw [←sum_subset s (show ∀ e ∈ S, e ∉ U → (e ∩ T).card = 0 by
      intro e he hn
      have hit : e ∈ del S T := by_contra fun h => hn (mem_sdiff.mpr ⟨he,h⟩)
      exact card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (mem_filter.mp hit).2))]
    rw [sum_congr rfl (show ∀ e ∈ U, (e ∩ T).card = 1 by
      intro e he
      obtain ⟨ne,ed⟩ := mem_erase.mp (s he)
      have le := d.tr.linear.linear _ (d.sd ed) _ (d.sd d.td) ne
      have pos : (e ∩ T).card ≠ 0 := fun z => (mem_sdiff.mp he).2
        (mem_filter.mpr ⟨s he,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp z)⟩)
      omega),sum_const,smul_eq_mul,mul_one]
  have rs : del S T = del D T := by
    ext e
    simp only [del,mem_filter,S,mem_erase]
    have nt : ¬ Disjoint T T := by simp [←card_eq_zero,d.three]
    grind only
  have n : U.card + (del S T).card = S.card := card_sdiff_add_card_eq_card (del_subset _ _)
  rw [rs,show S.card = D.card - 1 from card_erase_of_mem d.td] at n
  omega

theorem outside : del D T ⊆ del N (verts A) := by
  intro e he
  obtain ⟨he,dj⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨d.sd he,disjoint_left.mpr fun _ xe xa =>
    disjoint_left.mp dj xe (d.vd ▸ mem_inter.mpr ⟨xa,mem_verts_of_mem he xe⟩)⟩

theorem four (b : ∃ p, Label five D p) :
    (del D T).Nonempty ∧ (verts D \ T).card = 4 := by
  obtain ⟨p,r⟩ := d.flip b
  have size : D.card = 5 := r.label.card.symm.trans (by decide)
  have := card_sdiff_add_card_eq_card (show T ⊆ verts D from fun _ h => mem_verts_of_mem d.td h)
  have := r.cp.gap
  have := d.three
  have := d.count
  exact ⟨card_pos.mp (by omega),by omega⟩

theorem tight (c : Circuit N D) : del D T ⊆ del N (verts A) ∧
    verts (del D T) = verts D \ T ∧ (verts (del D T)).card = (del D T).card + 2 ∧
    Connected (del D T) := by
  have lo : ∀ C ⊆ del D T, C.Nonempty → C.card + 2 ≤ (verts C).card := by
    intro C hc
    apply c.minimal
    refine ⟨hc.trans (del_subset _ _),fun rev => ?_⟩
    have bad := (mem_filter.mp (hc (rev d.td))).2
    have h : T = ∅ := disjoint_self.mp bad
    exact absurd (congrArg card h) (by rw [card_empty,d.three];decide)
  have sv : verts (del D T) ⊆ verts D \ T := fun _ hx =>
    mem_sdiff.mpr ⟨verts_mono (del_subset _ _) hx,disjoint_left.mp (disjoint_verts_del _ _) hx⟩
  have n := d.count
  have ext := card_sdiff_add_card_eq_card (show T ⊆ verts D from fun _ h => mem_verts_of_mem d.td h)
  have full : (verts D \ T).card = (del D T).card + 2 := by
    have := d.tr.gap d.sd c.ne
    have := c.bad
    have := d.three
    omega
  have ne : (del D T).Nonempty := by
    obtain ⟨_,_,a,_,sa⟩ := d.edge (by decide : 0 ∈ J)
    obtain ⟨_,_,b,_,sb⟩ := d.edge (by decide : 2 ∈ J)
    have ne := d.distinct (by decide : 0 ∈ J) (by decide : 2 ∈ J) (by decide)
    apply card_pos.mp
    by_contra! no
    exact ne ((eq_of_subset_of_card_le sa (by omega)).trans
      (eq_of_subset_of_card_le sb (by omega)).symm)
  have eq := eq_of_subset_of_card_le sv (full.le.trans (lo _ (Subset.refl _) ne))
  refine ⟨d.outside,eq,eq ▸ full,ne,?_⟩
  intro B C nb nc dis union
  have := lo B (union ▸ subset_union_left) nb
  have := lo C (union ▸ subset_union_right) nc
  have val := card_le_card sv
  rw [←union,verts_union] at val
  rw [←union,card_union_of_disjoint dis] at full
  have := card_union_add_card_inter (verts B) (verts C)
  omega

end JSP621.Score.SharedRow
