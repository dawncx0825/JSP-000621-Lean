module
public import JSP621.CopyK
public import JSP621.CopyRow

/-! Intersections of copies with a circuit. A gap-one union is the
unique circuit, and a third copy cannot meet it only on the anchor. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction
variable {α : Type*} [DecidableEq α] {H G N A B C U : System α} {T : Finset α}

theorem Copy.anchor_mem (a : Copy A) (d : TerminalTriple H G T) (s : A ⊆ insert T G) :
    T ∈ A := d.essential s (a.not_class (Subset.refl _))

theorem Copy.cross_gap (a : Copy A) (d : TerminalTriple H G T)
    (sa : A ⊆ insert T G) (su : U ⊆ insert T G) (tu : T ∈ U)
    (gap : (verts U).card = U.card + 1) :
    A ⊆ U ∨ A ∩ U = {T} := by
  by_cases le : A ⊆ U
  · exact Or.inl le
  have ta := a.anchor_mem d sa
  have ti := mem_inter.mpr ⟨ta,tu⟩
  right
  symm
  refine eq_of_subset_of_card_le (singleton_subset_iff.mpr ti) ?_
  rw [card_singleton]
  by_contra! many
  have small := a.strict_gap (B:=A ∩ U) ⟨inter_subset_left,fun rev =>
    le (rev.trans inter_subset_right)⟩ many
  have big := d.gap (union_subset sa su) ⟨T,mem_union_left _ ta⟩
  rw [verts_union] at big
  have := card_le_card (show verts (A ∩ U) ⊆ verts A ∩ verts U from
    subset_inter (verts_mono inter_subset_left) (verts_mono inter_subset_right))
  have := a.gap
  have := card_union_add_card_inter (verts A) (verts U)
  have := card_union_add_card_inter A U
  omega

private theorem below (a : Copy A) (b : Copy B) (d : TerminalTriple H G T)
    (sa : A ⊆ insert T G) (sb : B ⊆ insert T G)
    (c : Circuit (insert T G) C) (s : C ⊆ A ∪ B) : A ⊆ C := by
  rcases a.cross_gap d sa c.sub (c.contains d) (c.exact_gap d) with yes|eq
  · exact yes
  exfalso
  apply b.no_circuit d.linear c
  intro e he
  rcases mem_union.mp (s he) with ha|hb
  · have et := mem_inter.mpr ⟨ha,he⟩
    rw [eq,mem_singleton] at et
    exact et.symm ▸ b.anchor_mem d sb
  exact hb

theorem Copy.join_circuit (a : Copy A) (b : Copy B) (d : TerminalTriple H G T)
    (sa : A ⊆ insert T G) (sb : B ⊆ insert T G)
    (gap : (verts (A ∪ B)).card = (A ∪ B).card + 1) :
    Circuit (insert T G) (A ∪ B) := by
  have s := union_subset sa sb
  have bad : ¬ Sparse (A ∪ B) := by
    intro sp
    have := card_le_card (subset_union_left (s₁:=A) (s₂:=B))
    have := a.count
    have g := sp (verts (A ∪ B)) (by omega)
    rw [filter_true_of_mem (fun _ hr _ hx => mem_verts_of_mem hr hx)] at g
    omega
  obtain ⟨C,c⟩ := exists_circuit bad
  have cn : Circuit (insert T G) C := ⟨c.sub.trans s,c.ne,c.bad,c.minimal⟩
  have eq := Subset.antisymm c.sub (union_subset (below a b d sa sb cn c.sub)
    (below b a d sb sa cn (by rw [union_comm];exact c.sub)))
  exact eq ▸ cn

theorem Copy.all_inside (a : Copy A) (d : TerminalTriple H G T)
    (sa : A ⊆ insert T G) (su : U ⊆ insert T G) (tu : T ∈ U)
    (gap : (verts U).card = U.card + 1)
    (ht : ∀ v ∈ T, deg (insert T G) v ≤ 3)
    (high : ∃ v ∈ T, 3 ≤ deg U v) : A ⊆ U := by
  rcases a.cross_gap d sa su tu gap with yes|eq
  · exact yes
  obtain ⟨v,hv,h3⟩ := high
  have hlow := a.low v (mem_verts_of_mem (a.anchor_mem d sa) hv)
  have hout : deg (A ∪ U) v ≤ 3 := (E757.deg_mono (union_subset sa su) v).trans (ht _ hv)
  have count : deg (A ∪ U) v + deg (A ∩ U) v = deg A v + deg U v := by
    unfold deg
    rw [filter_union,filter_inter_distrib]
    exact card_union_add_card_inter _ _
  rw [eq,show deg {T} v = 1 by
    unfold deg
    rw [filter_true_of_mem (by simpa using hv),card_singleton]] at count
  omega

end JSP621.Score
