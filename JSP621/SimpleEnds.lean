module
public import JSP621.SimpleSwap
public import JSP621.MixDrop

/-! Two different savings in the ordinary exterior of a defective block. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H G C : System α}
  {a : Occ α} {T U V W f : Finset α} {u h l : α}
namespace Simple
local notation "B" => (verts (Prod.fst a) \ (Prod.snd a))
local notation "D" => (del H (Prod.snd a))
variable (d : Defect H H a f u)
include d

theorem miss (cr : Critical H) (hn : ∀ e ∈ H, e.Nonempty)
    (minV : IsTauSet D V) (all : B ⊆ V) : Disjoint f V := by
  obtain ⟨Y,cy,tr⟩ := d.valid.both_ends
  by_contra bad
  obtain ⟨x,xf,xv⟩ := not_disjoint_iff.mp bad
  have ht := d.cover (isTransversal_mono (union_subset_union all (Subset.refl _)) tr)
    (isTransversal_mono subset_union_left minV.1)
    ⟨x,mem_inter.mpr ⟨xf,mem_union_left _ xv⟩⟩
  have := (tau_le_card ht).trans (card_union_le _ _)
  have := minV.2
  have := d.drop cr hn
  omega

theorem removed : a.1 ⊆ H \ D := by
  intro e he
  refine mem_sdiff.mpr ⟨d.valid.1 he,fun hd => ?_⟩
  have := d.valid.two_inside he
  rw [disjoint_iff_inter_eq_empty.mp (mem_filter.mp hd).2,card_empty] at this
  omega

theorem retained (cr : Critical H) (hn : ∀ e ∈ H, e.Nonempty)
    (hh : h ∈ B) (hl : l ∈ B) (ne : h ≠ l) :
    ∃ U, IsTauSet D U ∧ h ∈ U ∧ (f.erase u ∩ U).Nonempty := by
  obtain ⟨j,hj,lj⟩ := in_verts_iff.mp (mem_sdiff.mp hl).1
  have jh := d.valid.1 hj
  have nj := (mem_sdiff.mp (removed d hj)).2
  obtain ⟨S,hs,_⟩ := exists_tauSet (E:=H.erase j) fun _ hr => hn _ (mem_of_mem_erase hr)
  have tr : IsTransversal D (S \ a.2) := by
    intro r hr
    obtain ⟨rh,out⟩ := mem_filter.mp hr
    obtain ⟨x,hx⟩ := hs.1 r (mem_erase.mpr ⟨fun q => nj (q ▸ hr),rh⟩)
    obtain ⟨xr,xs⟩ := mem_inter.mp hx
    exact ⟨x,mem_inter.mpr ⟨xr,mem_sdiff.mpr ⟨xs,disjoint_left.mp out xr⟩⟩⟩
  have ht : IsTransversal a.1 (insert l S) := by
    intro r hr
    by_cases eq : r = j
    · exact ⟨l,mem_inter.mpr ⟨eq.symm ▸ lj,mem_insert_self _ _⟩⟩
    obtain ⟨x,hx⟩ := hs.1 r (mem_erase.mpr ⟨eq,d.valid.1 hr⟩)
    exact ⟨x,inter_subset_inter (Subset.refl _) (subset_insert _ _) hx⟩
  have inter : insert l S ∩ a.2 = S ∩ a.2 := by
    ext x
    simp only [mem_inter,mem_insert]
    exact ⟨fun q => ⟨q.1.resolve_left fun eq => (mem_sdiff.mp hl).2 (eq ▸ q.2),q.2⟩,
      fun q => ⟨Or.inr q.1,q.2⟩⟩
  have := tau_le_card tr
  have := d.drop cr hn
  have := cr j jh
  have := hs.2
  have := card_sdiff_add_card_inter S a.2
  obtain ⟨all,low,dis⟩ := d.short cr hn ht (by rw [inter];omega)
  rw [inter] at low dis
  have fh := mem_sdiff.mp d.extra
  obtain ⟨x,hx⟩ := hs.1 f (mem_erase.mpr ⟨fun q => fh.2 (q.symm ▸ hj),fh.1⟩)
  obtain ⟨xf,xs⟩ := mem_inter.mp hx
  have nx : x ∉ a.2 := fun q => disjoint_left.mp dis xf (mem_inter.mpr ⟨xs,q⟩)
  refine ⟨S \ a.2,⟨tr,by omega⟩,?_,x,mem_inter.mpr ⟨mem_erase.mpr
    ⟨fun q => nx (q.symm ▸ d.inside),xf⟩,mem_sdiff.mpr ⟨xs,nx⟩⟩⟩
  exact mem_sdiff.mpr ⟨(mem_insert.mp (mem_sdiff.mp (all hh)).1).resolve_left ne,
    (mem_sdiff.mp hh).2⟩

end Simple
end JSP621.Score
