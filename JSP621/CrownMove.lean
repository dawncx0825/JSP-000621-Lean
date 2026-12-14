module
public import JSP621.MarkBridge

/-! Centered replacement at two pairs that no other mark reserves. -/
@[expose] public section
namespace JSP621.Crown
open E757 PA757 Finset Score Packing
variable {α : Type*} [DecidableEq α] {K O : System α} {g : Fin 6 → α}
  {J : Finset α → Finset α}

theorem move (d : Markable K O) (r : Reserved (K \ O) O J)
    (hg : Function.Injective g) (hd : Disjoint (row g) (verts K)) (ht : T g ∈ K \ O)
    (nab : ∀ e ∈ O, g 3 ∈ e → g 4 ∉ e) (nac : ∀ e ∈ O, g 3 ∈ e → g 5 ∉ e)
    (free : ∀ e ∈ (K \ O).erase (T g), J e ≠ {g 3,g 4} ∧ J e ≠ {g 3,g 5}) :
    Move K O (swap g (K.erase (T g))) (swap g O) (row g) := by
  let G := K.erase (T g)
  have gs : G ⊆ K := erase_subset _ _
  have os : O ⊆ G := fun _ h => mem_erase.mpr
    ⟨fun eq => (mem_sdiff.mp ht).2 (eq ▸ h),d.sub h⟩
  have eq : old g G = K := insert_erase (mem_sdiff.mp ht).1
  have cr : Critical (old g G) := eq.symm ▸ d.cr
  have co := connected (g := g) (G := G) (notMem_erase _ _) (eq.symm ▸ d.co)
  have fresh := hd.mono_right (verts_mono gs)
  have hn : ∀ e ∈ G, e.Nonempty := fun e he =>
    card_pos.mp (by rw [d.triples e (gs he)];decide)
  have cl := closed hg (hd.mono_right (verts_mono d.sub)) d.cl nab nac
  have h3 : ∀ e ∈ swap g G, e.card ≤ 3 := fun e h => (mem_union.mp h).elim
    (fun hr => ((linear hg).card3 _ hr).le) (fun hs => (d.triples _ (gs hs)).le)
  have res : G \ O = (K \ O).erase (T g) := by
    ext e
    simp only [G,mem_erase,mem_sdiff];tauto
  refine d.move r ht os (Subset.refl _) (S := {T g}) (R := R g)
    (by rw [singleton_union];exact eq.symm) res (disjoint_singleton_left.mpr (notMem_erase _ _))
    (apart fresh) cl co (critical hg fresh hn (notMem_erase _ _) cr) ?_ (grid_degree hg)
    ?_ ?_ (by have ce := counts hg fresh hn (notMem_erase _ _) cr; rw [eq] at ce; exact ce) ?_ ?_
  · intro e he f hf
    have v := reserved_vertices r e (mem_of_mem_erase he)
    have no := disjoint_right.mp (hd.mono_right v)
    have len := (r.2 e (mem_of_mem_erase he)).2.1
    rw [layout,mem_insert,mem_insert,mem_singleton] at hf
    rcases hf with rfl|rfl|rfl
    · intro sub
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (J e).card by omega)
      apply no hp
      have h := sub hp
      simp only [row,image_insert,image_singleton,mem_insert,mem_singleton] at h ⊢
      tauto
    · exact avoiding_pair len (fun h => no h (by simp [row])) (free _ he).1
    exact avoiding_pair len (fun h => no h (by simp [row])) (free _ he).2
  · rw [support]
    exact union_subset_union (Subset.refl _) (fun _ h => mem_verts_of_mem (mem_sdiff.mp ht).1 h)
  · intro F fo y yf dy lim
    have out : y ∉ T g := by
      intro hy
      have bad := card_le_one.mp (show (K.filter (y ∈ ·)).card ≤ 1 from dy.le)
        _ (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,hy⟩) _ (mem_filter.mpr ⟨d.sub fo,yf⟩)
      exact (mem_sdiff.mp ht).2 (bad.symm ▸ fo)
    have nr := disjoint_right.mp hd (mem_verts_of_mem (d.sub fo) yf)
    exact ⟨fo,by rw [support];exact fun h => (mem_union.mp h).elim nr out⟩
  · intro a va _ ta b vb _ tb
    have oa := touched hg (hd.mono_right (verts_mono d.sub))
      (fun _ h => (cl.1.1.card3 _ h).le) (show Valid (swap g O) (swap g O) a from
        ⟨va.1,va.1,va.2.2⟩) ta
    have ob := touched hg (hd.mono_right (verts_mono d.sub))
      (fun _ h => (cl.1.1.card3 _ h).le) (show Valid (swap g O) (swap g O) b from
        ⟨vb.1,vb.1,vb.2.2⟩) tb
    exact not_disjoint_iff.mpr ⟨_,oa,ob⟩
  exact fun _ va sa ta => trapped hg fresh h3 va ta sa co os
end JSP621.Crown
