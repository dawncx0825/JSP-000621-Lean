module
public import JSP621.TripleAgenda
public import JSP621.MarkForm

/-! A surviving triple reserves the two external points of its
original arm. Linearity prevents both reuse and prior coverage. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H : System α} {P A : Finset (Occ α)} {p : Occ α → α}

theorem Agenda.reserve (d : Agenda H P A p) (M : System α)
    (sub : M ⊆ d.requirements) (three : ∀ f ∈ M, f.card = 3) :
    ∃ J, Reserved M (outer H A) J := by
  choose! t ht using fun f (hf : f ∈ M) => mem_image.mp (sub hf)
  let J := fun f => t f \ mid A
  have good : ∀ f ∈ M, J f ⊆ f ∧ J f ⊆ t f ∧ (J f).card = 2 ∧
      t f ∈ H ∧ ∀ e ∈ H, J f ⊆ e → t f = e := by
    intro f hf
    obtain ⟨ha,eq⟩ := ht f hf
    have df := d.defc ha
    have old := (mem_sdiff.mp df.extra).1
    have face := d.count ha
    rw [eq,three _ hf] at face
    have lo : 1 ≤ (t f ∩ mid A).card := card_pos.mpr ⟨d.site (t f),mem_inter.mpr
      ⟨df.hit,mem_biUnion.mpr ⟨_,d.owner ha,df.inside⟩⟩⟩
    have hi : (t f ∩ mid A).card ≤ (d.face (t f)).card :=
      card_le_card (inter_subset_inter (subset_insert _ _) (Subset.refl _))
    have count : (J f).card = 2 := by
      have hh := card_sdiff_add_card_inter (t f) (mid A)
      rw [d.s.st.ha.1.card3 _ old] at hh
      unfold J
      omega
    refine ⟨(show J f ⊆ d.mark (t f) from
      sdiff_subset_sdiff (subset_insert _ _) (Subset.refl _)).trans eq.subset,
      sdiff_subset,count,old,?_⟩
    intro e he sub
    by_contra ne
    have := (card_le_card (subset_inter (show J f ⊆ t f from sdiff_subset) sub)).trans
      (d.s.st.ha.1.linear _ old _ he ne)
    omega
  refine ⟨J,?_,?_⟩
  · intro e he f hf eq
    obtain ⟨_,_,_,_,uniq⟩ := good _ he
    obtain ⟨_,sf,_,old,_⟩ := good _ hf
    have same := uniq _ old (eq.subset.trans sf)
    exact (ht e he).2.symm.trans ((congrArg d.mark same).trans (ht f hf).2)
  intro e he
  obtain ⟨s,_,n,_,uniq⟩ := good _ he
  refine ⟨s,n,fun i hi h => ?_⟩
  exact (mem_sdiff.mp (ht _ he).1).2 ((uniq _ ((del_subset H (mid A)) hi) h).symm ▸ hi)

end JSP621.Score
