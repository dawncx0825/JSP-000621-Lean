module
public import JSP621.FiveFrame
public import JSP621.QArms

/-! Deleting one rim point leaves a cut-free family. A nonempty
outside family must still have two distinct links. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {N A C : System α} {x : α} {g : ℕ → α}

theorem away_links (lin : IsL3 N) (sa : A ⊆ N) (cr : Critical (del N {x}))
    (co : Connected (del N {x})) (big : 2 ≤ (del A {x}).card)
    (cn : C.Nonempty) (sc : C ⊆ N \ A) (ds : Disjoint (verts C) (verts A))
    (xa : x ∈ verts A) :
    2 ≤ (links (del N {x}) C).card := by
  have sub : C ⊆ del N {x} := fun _ he =>
    mem_del_of_not_mem (mem_sdiff.mp (sc he)).1 fun xe =>
      disjoint_left.mp ds (mem_verts_of_mem he xe) xa
  have large : 2 ≤ (del N {x} \ C).card := by
    refine big.trans (card_le_card ?_)
    intro e he
    exact mem_sdiff.mpr ⟨filter_subset_filter _ sa he,
      fun h => (mem_sdiff.mp (sc h)).2 (mem_filter.mp he).1⟩
  have strict : C ⊂ del N {x} := ⟨sub,sdiff_nonempty.mp (card_pos.mp (by omega))⟩
  have sl := del_subset N {x}
  have l : IsL3 (del N {x}) := ⟨fun e he => lin.card3 e (sl he),
    fun e he f hf => lin.linear e (sl he) f (sl hf)⟩
  have hn : ∀ e ∈ del N {x}, e.Nonempty := fun _ he => card_pos.mp (by rw [l.card3 _ he];decide)
  exact two_links_of_cut (cr.cutFree hn co) co l cn strict large

theorem SingleArms.two_links (d : SingleArms N A g) (s : C ⊆ N \ A) {i : ℕ}
    (hi : i ∈ rim) (hit : verts C ∩ verts A = {g i}) :
    2 ≤ (((N \ A) \ C).filter fun e => (e ∩ (verts C \ verts A)).Nonempty).card := by
  have ci := (mem_inter.mp (show g i ∈ verts C ∩ verts A by rw [hit];simp)).1
  obtain ⟨e,he,ie⟩ := in_verts_iff.mp ci
  have only : ∀ f ∈ C, g i ∈ f → f = e := fun f hf h =>
    (d.arm hi).unique ⟨s hf,h⟩ ⟨s he,ie⟩
  have big : 2 ≤ (del A {g i}).card := by
    have n : A.card = 6 := d.label.card.symm.trans (by decide)
    have m := card_eq_card_del_add_deg A (g i)
    have := (d.point hi).2
    omega
  have ds : Disjoint (verts (C.erase e)) (verts A) := by
    apply disjoint_left.mpr
    intro z hz za
    obtain ⟨f,hf,zf⟩ := in_verts_iff.mp hz
    have zi := mem_inter.mpr ⟨verts_mono (erase_subset e C) hz,za⟩
    rw [hit,mem_singleton] at zi
    exact (mem_erase.mp hf).1 (only f (mem_of_mem_erase hf) (zi ▸ zf))
  rcases (C.erase e).eq_empty_or_nonempty with empty|ne
  · have eq := insert_erase he
    rw [empty,insert_empty] at eq
    have n := d.lin.card3 _ (mem_sdiff.mp (s he)).1
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (e.erase (g i)).card by
      rw [card_erase_of_mem ie,n];decide)
    obtain ⟨zi,ze⟩ := mem_erase.mp hz
    have out : z ∈ verts C \ verts A := by
      have zc := mem_verts_of_mem he ze
      refine mem_sdiff.mpr ⟨zc,fun za => zi ?_⟩
      have h := mem_inter.mpr ⟨zc,za⟩
      rwa [hit,mem_singleton] at h
    have high : 3 ≤ deg N z := by
      by_contra! low
      exact d.high _ hi ⟨e,(mem_sdiff.mp (s he)).1,ie,z,ze,zi.symm,by omega⟩
    have edge : e ∈ N.filter (z ∈ ·) := mem_filter.mpr ⟨(mem_sdiff.mp (s he)).1,ze⟩
    have cnt : 2 ≤ ((N.filter (z ∈ ·)).erase e).card := by
      rw [card_erase_of_mem edge]
      unfold deg at high
      omega
    refine cnt.trans (card_le_card ?_)
    intro f hf
    obtain ⟨ne,hm⟩ := mem_erase.mp hf
    obtain ⟨fn,zf⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨fn,
      fun fa => (mem_sdiff.mp out).2 (mem_verts_of_mem fa zf)⟩,
      by rw [←eq,mem_singleton];exact ne⟩,z,mem_inter.mpr ⟨zf,out⟩⟩
  have le := away_links d.lin d.sub (d.pieces _ hi).1 (d.pieces _ hi).2 big ne
    ((erase_subset e C).trans s) ds (d.point hi).1
  refine le.trans (card_le_card ?_)
  intro f hf
  obtain ⟨h,z,hz⟩ := mem_filter.mp hf
  obtain ⟨fd,nc⟩ := mem_sdiff.mp h
  obtain ⟨zf,zc⟩ := mem_inter.mp hz
  have za := disjoint_left.mp ds zc
  have fc : f ∉ C := fun h => nc (mem_erase.mpr
    ⟨fun eq => disjoint_left.mp (mem_filter.mp fd).2 (eq.symm ▸ ie) (mem_singleton_self _),h⟩)
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp fd).1,
    fun fa => za (mem_verts_of_mem fa zf)⟩,fc⟩,z,
    mem_inter.mpr ⟨zf,mem_sdiff.mpr ⟨verts_mono (erase_subset e C) zc,za⟩⟩⟩

theorem SingleArms.isolated (d : SingleArms N A g) (s : C ⊆ N \ A)
    (n : C.Nonempty) (far : Disjoint (verts C) (verts ((N \ A) \ C))) :
    3 ≤ (verts C ∩ verts A).card := by
  have rim_mem : ∀ x ∈ verts C ∩ verts A, ∃ i ∈ rim, g i = x := by
    intro z hz
    obtain ⟨zc,za⟩ := mem_inter.mp hz
    obtain ⟨e,he,ze⟩ := in_verts_iff.mp zc
    rw [← d.label.support] at za
    obtain ⟨i,hi,rfl⟩ := mem_image.mp za
    exact ⟨i,d.on_rim (s he) (mem_filter.mpr ⟨(show verts six ⊆ eight by decide) hi,ze⟩),rfl⟩
  have lower : ∀ i ∈ rim, 2 ≤ ((verts C ∩ verts A).erase (g i)).card := by
    intro i hi
    have sub : del C {g i} ⊆ del N {g i} :=
      filter_subset_filter _ (s.trans sdiff_subset)
    have cn : (del C {g i}).Nonempty := by
      by_contra! empty
      have each : ∀ e ∈ C, g i ∈ e := fun e he => by_contra fun h =>
        (notMem_empty e) (empty ▸ mem_del_of_not_mem he h)
      have hit : verts C ∩ verts A = {g i} := by
        apply eq_singleton_iff_unique_mem.mpr
        obtain ⟨e,he⟩ := n
        refine ⟨mem_inter.mpr ⟨mem_verts_of_mem he (each _ he),(d.point hi).1⟩,?_⟩
        intro z hz
        obtain ⟨j,hj,rfl⟩ := rim_mem z hz
        obtain ⟨f,hf,jf⟩ := in_verts_iff.mp (mem_inter.mp hz).1
        have inc : rim ⊆ eight := by decide
        exact congrArg g (card_le_one.mp (d.one _ (s hf)) _
          (mem_filter.mpr ⟨inc hj,jf⟩) _ (mem_filter.mpr ⟨inc hi,each _ hf⟩))
      obtain ⟨f,hf⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (d.two_links s hi hit))
      obtain ⟨hm,z,hz⟩ := mem_filter.mp hf
      exact disjoint_right.mp far (mem_verts_of_mem hm (mem_inter.mp hz).1)
        (mem_sdiff.mp (mem_inter.mp hz).2).1
    have rem : (del N {g i} \ del C {g i}).Nonempty := by
      have h := card_eq_card_del_add_deg A (g i)
      have := (d.point hi).2
      have : A.card = 6 := d.label.card.symm.trans (by decide)
      obtain ⟨e,he⟩ := card_pos.mp (show 0 < (del A {g i}).card by omega)
      exact ⟨e,mem_sdiff.mpr ⟨filter_subset_filter _ d.sub he,fun h =>
        (mem_sdiff.mp (s (mem_filter.mp h).1)).2 (mem_filter.mp he).1⟩⟩
    have hn : ∀ e ∈ del N {g i}, e.Nonempty :=
      fun _ he => card_pos.mp (by rw [d.lin.card3 _ (mem_filter.mp he).1];decide)
    have cf := (d.pieces i hi).1.cutFree hn (d.pieces i hi).2
    have cut := cf.2 _ _ cn rem disjoint_sdiff_self_right (union_sdiff_of_subset sub)
    refine cut.trans (card_le_card ?_)
    intro z hz
    obtain ⟨zc,zr⟩ := mem_inter.mp hz
    have old := verts_mono (del_subset C _) zc
    refine mem_erase.mpr ⟨fun eq => disjoint_left.mp (disjoint_verts_del _ _) zc
      (mem_singleton.mpr eq),mem_inter.mpr ⟨old,?_⟩⟩
    obtain ⟨e,he,ze⟩ := in_verts_iff.mp zr
    obtain ⟨ed,nc⟩ := mem_sdiff.mp he
    obtain ⟨en,ds⟩ := mem_filter.mp ed
    by_contra za
    have ea : e ∉ A := fun h => za (mem_verts_of_mem h ze)
    exact disjoint_left.mp far old (mem_verts_of_mem (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨en,ea⟩,fun h => nc (mem_filter.mpr ⟨h,ds⟩)⟩) ze)
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (lower 0 (by decide)))
  obtain ⟨i,hi,rfl⟩ := rim_mem z (mem_of_mem_erase hz)
  have := lower i hi
  rw [card_erase_of_mem (mem_of_mem_erase hz)] at this
  omega

end JSP621.Score
