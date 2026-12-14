module
public import JSP621.P3Pieces
public import JSP621.P3Table

/-! A connected cubic remainder and its intact block. The exterior has
value one, is connected, and has a minimum through each surviving point.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H B G : System α} {x : α}
  {k : Fin 3} {g : ℕ → α} {a : Occ α}

private theorem exterior_connected (ha : Valid H B a) (s : score B a.1 a.2 = 2)
    (cf : CutFree B) (ne : G.Nonempty) (eq : G = del B a.2) : Connected G := by
  subst G
  have union : del B a.2 ∪ a.1 = B := by
    ext e
    simp only [mem_union,del,mem_filter]
    exact ⟨fun h => h.elim And.left (fun he => ha.2.1 he),fun he =>
      or_iff_not_imp_left.mpr (fun no => (ha.intact_iff s he).mpr (fun d => no ⟨he,d⟩))⟩
  have dis : Disjoint (del B a.2) a.1 := disjoint_left.mpr fun e he h =>
    (ha.intact_iff s (mem_filter.mp he).1).mp h (mem_filter.mp he).2
  have ends2 : (verts a.1 \ a.2).card ≤ 2 := by
    obtain ⟨_,_,b,f,hf,hE,hI⟩ := (show Valid H B a from ha)
    rw [ha.ends hE hI hf]
    exact card_image_le.trans (by decide)
  refine ⟨ne,?_⟩
  intro A D na nd ad un
  by_contra! neg
  have far := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp
    (show (verts A ∩ verts D).card = 0 by omega))
  have touch : ∀ U V : System α, U.Nonempty → V.Nonempty → Disjoint U V →
      U ∪ V = del B a.2 → Disjoint (verts U) (verts V) →
      2 ≤ (verts U ∩ (verts a.1 \ a.2)).card := by
    intro U V nu nv sep both sv
    have us : U ⊆ del B a.2 := both ▸ subset_union_left
    have h := cf.2 U (V ∪ a.1) nu (nv.mono subset_union_left)
      (disjoint_union_right.mpr ⟨sep,dis.mono_left us⟩) (by rw [← union_assoc,both,union])
    rw [verts_union] at h
    refine h.trans (card_le_card ?_)
    intro t ht
    obtain ⟨tu,ta⟩ := mem_inter.mp ht
    exact mem_inter.mpr ⟨tu,mem_sdiff.mpr ⟨(mem_union.mp ta).resolve_left
      (disjoint_left.mp sv tu),disjoint_left.mp (disjoint_verts_del B _)
        (verts_mono us tu)⟩⟩
  have left := touch A D na nd ad un far
  have right := touch D A nd na ad.symm ((union_comm ..).trans un) far.symm
  let E := verts a.1 \ a.2
  have sm := card_le_card (show (verts A ∩ E) ∪ (verts D ∩ E) ⊆ E from
    union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint (far.mono inter_subset_left inter_subset_left)] at sm
  unfold E at sm
  omega

structure P3Base (H B : System α) (x : α) (k : Fin 3) (g : ℕ → α) : Prop where
  adm : InA H
  subcubic : ∀ y ∈ verts H, deg H y ≤ 3
  star : B = del H {x}
  gone : verts H \ verts B = {x}
  three : (H \ B).card = 3
  one : tau H = tau B + 1
  inj : Set.InjOn g ↑(ends ∪ interior)
  block : edges k g ⊆ B
  intact : score B (edges k g) (inside g) = 2
  contacts : 3 ≤ (positions (H \ B) (inside g)).card
  drop : tau B = tau (del B (inside g)) + 3
  avail : ∀ y ∈ verts B \ inside g, Available (del B (inside g)) y
  outside : verts (del B (inside g)) = verts B \ inside g
  rest : B = del B (inside g) ∪ edges k g
  connected : Connected (del B (inside g))
  value1 : value unitCost (del B (inside g)) = 1

theorem FirstQ.p3_base (h : FirstQ H) (z : Blank H) (eq : value unitCost H = 3)
    (hx : x ∈ verts H) (dx : deg H x = 3) (low : NearLow H x)
    (one : P3One H (del H {x})) :
    ∃ k g, P3Base H (del H {x}) x k g := by
  let B := del H {x}
  obtain ⟨c,d,_,v,_⟩ := h.p3_clean z eq hx dx low
  have sub : B ⊂ H := d.strict hx
  have hn := (h.cl.1.mono sub.1).edges_nonempty
  have cr : Critical B := d.critical
  obtain ⟨co,a,ha,full,nn⟩ := one
  have three := (h.three_contacts z).intact sub.1 ha full
  obtain ⟨ho,hb,k,g,hg,e,i⟩ := (show Valid H B a from ha)
  rw [e] at ho hb
  have star : (H \ B).card = 3 := by
    have cnt : H.card = B.card + deg H x := card_eq_card_del_add_deg H x
    rw [card_sdiff_of_subset sub.1];omega
  have full' : score B (edges k g) (inside g) = 2 := by rw [← e,← i];exact full
  have scored : (Block.contacts B k g).card ≤ 1 := by
    change 2 - (Block.contacts B k g).card = 2 at full'
    omega
  have drop := Block.drop cr hn hg hb scored
  have av := scored_exterior_available unitCost (fun _ _ => le_rfl) co hn cr
    (fun t ht => (h.cl.1.1.card3 t (sub.1 ht)).le) (fun D hd => h.ih D (lt_trans hd sub))
    nn hg ho hb scored
  have out : verts (del B (inside g)) = verts B \ inside g := by
    have ds := disjoint_verts_del B (inside g)
    exact Subset.antisymm (fun _ hy => mem_sdiff.mpr ⟨verts_mono (del_subset _ _) hy,
      disjoint_left.mp ds hy⟩) (fun y hy => available_mem (av y hy))
  have diff : B \ del B (inside g) = edges k g := by
    rw [← e,← i]
    ext t
    simp only [mem_sdiff,del,mem_filter]
    have ss : t ∈ a.1 → t ∈ B := fun ht => ha.2.1 ht
    have iff := fun ht : t ∈ B => ha.intact_iff full ht
    tauto
  have val : value unitCost (del B (inside g)) = 1 := by
    have me := card_sdiff_add_card_eq_card (del_subset B (inside g))
    rw [diff,← e,ha.six] at me
    have nv := card_sdiff_add_card_eq_card (interior_support hb)
    rw [← out] at nv
    have sev : (inside g).card = 7 := i ▸ ha.seven
    change value unitCost B = 2 at v
    rw [ordinary_value] at v ⊢
    omega
  have ne : (del B (inside g)).Nonempty := by
    by_contra! no
    rw [no] at val
    simp [value,tau_empty,verts] at val
  have rest := sdiff_union_of_subset (del_subset B (inside g))
  rw [diff,union_comm] at rest
  refine ⟨k,g,h.cl.1,h.p3_subcubic z eq,rfl,d.lost,star,d.drop,hg,hb,full',?_,drop,av,
    out,rest.symm,exterior_connected ha full (cr.cutFree hn co) ne (by rw [i]),val⟩
  rw [← i]
  exact three

namespace P3Base

theorem not_both (d : P3Base H B x k g) {T : Finset α}
    (ht : IsTauSet (del B (inside g)) T) (both : ends.image g ⊆ T) : False := by
  obtain ⟨R,hr⟩ := attained k ends (mem_powerset.mpr (Subset.refl _))
  obtain ⟨_,size,hit⟩ := mem_optima.mp hr
  have tr : IsTransversal B (T ∪ R.image g) := by
    intro e he
    rw [d.rest] at he
    rcases mem_union.mp he with h|h
    · exact isTransversal_mono subset_union_left ht.1 _ h
    exact hits_image hit g (both.trans subset_union_left) subset_union_right _ h
  have := tau_le_card tr
  have := d.drop
  have := ht.2
  have := card_union_le T (R.image g)
  have := card_image_le (s:=R) (f:=g)
  simp [cost] at size
  omega

end P3Base
end JSP621.Score
