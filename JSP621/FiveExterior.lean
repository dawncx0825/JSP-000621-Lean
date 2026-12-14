module
public import JSP621.QSingle

/-! Each nonempty closed part of the exterior meets three arms.
An isolated outside vertex also meets three arms. -/
@[expose] public section
namespace JSP621.Score.FiveFrame
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {N A D : System α} {g : ℕ → α} {e : Finset α} {x : α}
  (a : FiveFrame N A g)
include a

theorem outside_high (he : e ∈ N) (touch : (e ∩ verts A).Nonempty)
    (xe : x ∈ e) (xa : x ∉ verts A) : 3 ≤ deg N x := by
  obtain ⟨y,hy⟩ := touch
  obtain ⟨ye,ya⟩ := mem_inter.mp hy
  have s : e ∈ N \ A := mem_sdiff.mpr ⟨he,fun h => xa (mem_verts_of_mem h xe)⟩
  obtain ⟨i,hi,rfl⟩ := a.rim_of_external s ye ya
  by_contra! low
  exact a.high _ hi ⟨e,he,ye,x,xe,fun h => xa (h ▸ ya),by omega⟩

theorem isolated (xn : x ∈ verts N) (xa : x ∉ verts A)
    (no : x ∉ verts (del N (verts A))) : 3 ≤ deg N x := by
  obtain ⟨e,he,xe⟩ := in_verts_iff.mp xn
  refine a.outside_high he ?_ xe xa
  by_contra bad
  exact no (mem_verts_of_mem (show e ∈ del N (verts A) from mem_filter.mpr ⟨he,disjoint_iff_inter_eq_empty.mpr
    (not_nonempty_iff_eq_empty.mp bad)⟩) xe)

theorem three_links (dc : IsClosedIn (del N (verts A)) D) (ne : D.Nonempty) :
    3 ≤ (links N D).card := by
  have ds := (disjoint_verts_del N (verts A)).mono_left (verts_mono dc.1)
  have sub : D ⊆ N \ A := by
    intro b hb
    have hn := (mem_filter.mp (dc.1 hb)).1
    refine mem_sdiff.mpr ⟨hn,fun ba => ?_⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < b.card by rw [a.lin.card3 _ hn];decide)
    exact disjoint_left.mp ds (mem_verts_of_mem hb hx) (mem_verts_of_mem ba hx)
  have strict : D ⊂ N := by
    refine ⟨dc.1.trans (del_subset _ _),fun rev => ?_⟩
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < A.card by rw [a.card];decide)
    exact (mem_sdiff.mp (sub (rev (a.sub hb)))).2 hb
  obtain ⟨b,hb⟩ := link_exists a.co ne strict
  obtain ⟨hm,z,hz⟩ := mem_filter.mp hb
  obtain ⟨bn,nd⟩ := mem_sdiff.mp hm
  have ba : b ∉ A := fun h => disjoint_right.mp ds
    (mem_verts_of_mem h (mem_inter.mp hz).1) (mem_inter.mp hz).2
  have touch : ¬ Disjoint b (verts A) := fun h => nd
    (dc.2 b (mem_filter.mpr ⟨bn,h⟩) (not_disjoint_iff.mpr
      ⟨z,(mem_inter.mp hz).1,(mem_inter.mp hz).2⟩))
  obtain ⟨p,pb,pa⟩ := not_disjoint_iff.mp touch
  obtain ⟨i,hi,rfl⟩ := a.rim_of_external (mem_sdiff.mpr ⟨bn,ba⟩) pb pa
  obtain ⟨_,cr,co⟩ := a.del_ok i hi
  have big : 2 ≤ (del A {g i}).card := by
    have := card_eq_card_del_add_deg A (g i)
    have := a.card
    have := (a.point hi).2
    omega
  have bound := away_links a.lin a.sub cr co big ne sub ds pa
  have incl : links (del N {g i}) D ⊆ (links N D).erase b := by
    intro f hf
    obtain ⟨h,meet⟩ := mem_filter.mp hf
    obtain ⟨fd,n⟩ := mem_sdiff.mp h
    obtain ⟨fn,far⟩ := mem_filter.mp fd
    exact mem_erase.mpr ⟨fun eq => disjoint_left.mp far (eq.symm ▸ pb) (mem_singleton_self _),
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨fn,n⟩,meet⟩⟩
  have := bound.trans (card_le_card incl)
  rw [card_erase_of_mem hb] at this
  omega

end JSP621.Score.FiveFrame
