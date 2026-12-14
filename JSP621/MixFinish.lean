module
public import JSP621.MixSpecial
public import JSP621.MixPrelude

/-! Exclusion of the mixed case of §4.2 by ordinary replacements. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K M : System α} {a b : Occ α}
  {P Q : Finset (Occ α)} {D : Occ α → Finset (Position α)} {f : Finset α}

theorem MixedEnds.impossible_of_size (m : MixedEnds H K a b f P Q D)
    (first : FirstQ M) (hg : ClassQ H) (bound : size H ≤ size M) : False := by
  obtain ⟨x,w,u,hx,hw,ne,d,wf,pair,xf,cost,av,avoid⟩ := m.prelude
  have cls := hg.sub m.h.cut.strict.1
  have cf : (f.erase u).card = 2 := by
    rw [card_erase_of_mem d.hit,hg.1.1.card3 _ (mem_sdiff.mp m.extra).1]
  obtain ⟨z,t,nzt,eq⟩ := card_eq_two.mp cf
  have sk : f.erase u ⊆ f ∩ verts K := by
    intro v hv
    obtain ⟨nv,hv⟩ := mem_erase.mp hv
    rw [m.h.cut.verts_eq]
    exact mem_inter.mpr ⟨hv,mem_sdiff.mpr
      ⟨mem_verts_of_mem (mem_sdiff.mp m.extra).1 hv,fun h => nv (d.unique d.extra hv h).2⟩⟩
  have hz := sk (show z ∈ f.erase u by rw [eq];simp)
  have ht := sk (show t ∈ f.erase u by rw [eq];simp)
  obtain ⟨c,l⟩ := m.shield hx hw avoid hz
  obtain ⟨e,r⟩ := m.shield hx hw avoid ht
  have dis := m.separate_charges l r (mem_inter.mp hz).1 (mem_inter.mp ht).1 nzt
  refine m.witness_of_special hg hx d wf pair xf ?_ cost av ?_
  · rw [eq]
    exact l.close r dis cls ((del_subset _ _).trans (del_subset _ _))
  intro L sub mem cr co small
  have old : L ⊆ insert (insert w (f.erase u)) (del K b.2) :=
    sub.trans (insert_subset_insert _ (del_subset _ _))
  have sep : Disjoint a.2 (verts L) := by
    have vs : verts L ⊆ verts K := by
      refine (verts_mono old).trans ?_
      rw [verts_insert]
      have wk := verts_mono (m.h.chosen.1.1 _ m.hb).2.1 (mem_sdiff.mp hw).1
      exact union_subset (insert_subset wk (sk.trans inter_subset_right)) (verts_mono (del_subset _ _))
    exact (disjoint_verts_del H a.2).symm.mono_right (vs.trans (verts_mono m.h.sub))
  rw [eq] at old mem
  exact l.special r dis cls m.h.cr first (del_subset _ _) m.h.valid sep old mem cr co
    (small.trans_le bound)

theorem MixedEnds.impossible (m : MixedEnds H K a b f P Q D)
    (first : FirstQ M) (hs : H ⊆ M) : False :=
  m.impossible_of_size first (first.cl.sub hs) (size_sub hs)

theorem FirstQ.positive_triple (h : FirstQ H) (n : ¬ Blank H) :
    ∃ B ⊆ H, ∃ K a P Q D, ThreeBoundary B K a P Q D ∧ ¬ ThreeBlocks K Q Prod.snd := by
  obtain ⟨B,s,K,a,P,Q,D,bound,alt⟩ := h.positive_split n
  refine ⟨B,s,K,a,P,Q,D,bound,alt.resolve_right ?_⟩
  intro mix
  obtain ⟨b,f,m⟩ := bound.geometry mix
  exact m.impossible h s

end JSP621.Score
