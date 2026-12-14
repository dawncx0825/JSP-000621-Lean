module
public import JSP621.ColumnTriple
public import JSP621.WitnessBridges
public import JSP621.MarkTransfer
public import JSP621.MixedEnds

/-! A realized witness cannot cross a one-point separation. An intact
copy using a high triple has just one available end after that triple
is removed, so the adjacent pair cannot lie on its side of the cut. -/
@[expose] public section
namespace JSP621.Exterior.Realized
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {W I : Family α} {A P : Finset α}

private def joined {β : Type*} [DecidableEq β] (S : Family β) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, e ≠ f → ∃ j ∈ S, ∃ p ∈ e, p ∈ j ∧ ∃ q ∈ f, q ∈ j ∧
    ∃ k ∈ S, ∃ r ∈ e, r ∈ k ∧ ∃ s ∈ f, s ∈ k ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s

private theorem lift {β : Type*} [DecidableEq β] {S : Family β}
    (h : joined S) (g : β ↪ α) : joined (S.map (rowEmbedding g)) := by
  intro e he f hf ne
  obtain ⟨a,ha,rfl⟩ := mem_map.mp he
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hf
  obtain ⟨j,hj,p,pa,pj,q,qb,qj,k,hk,r,ra,rk,s,sb,sk,pr,ps,qr,qs⟩ :=
    h a ha b hb (fun h => ne (h ▸ rfl))
  exact ⟨_,mem_map_of_mem _ hj,_,mem_map_of_mem g pa,mem_map_of_mem g pj,_,
    mem_map_of_mem g qb,mem_map_of_mem g qj,_,mem_map_of_mem _ hk,_,mem_map_of_mem g ra,
    mem_map_of_mem g rk,_,mem_map_of_mem g sb,mem_map_of_mem g sk,
    g.injective.ne pr,g.injective.ne ps,g.injective.ne qr,g.injective.ne qs⟩

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 8192 in
private theorem table : joined FRows ∧ joined QRows := by
  unfold joined
  decide +kernel

theorem across (r : Realized W A P) (touch : (W ∩ I).Nonempty)
    (low : (verts (W ∩ I) ∩ verts (W \ I)).card ≤ 1) : W ⊆ I := by
  have all : joined W := by
    rcases r with ⟨g,rfl,_⟩|⟨g,rfl,_⟩
    · exact lift table.1 g
    exact lift table.2 g
  obtain ⟨e,he⟩ := touch
  intro f hf
  by_contra no
  have fo := mem_sdiff.mpr ⟨hf,no⟩
  obtain ⟨j,hj,p,pe,pj,q,qf,qj,k,hk,r,re,rk,s,sf,sk,pr,ps,qr,qs⟩ :=
    all _ (mem_inter.mp he).1 _ hf (fun h => no (h ▸ (mem_inter.mp he).2))
  have cross {i : Finset α} {x y : α} (hi : i ∈ W)
      (xe : x ∈ e) (xi : x ∈ i) (yf : y ∈ f) (yi : y ∈ i) :
      x ∈ verts (W ∩ I) ∩ verts (W \ I) ∨ y ∈ verts (W ∩ I) ∩ verts (W \ I) := by
    by_cases m : i ∈ I
    · exact Or.inr (mem_inter.mpr ⟨mem_verts_of_mem (mem_inter.mpr ⟨hi,m⟩) yi,mem_verts_of_mem fo yf⟩)
    exact Or.inl (mem_inter.mpr ⟨mem_verts_of_mem he xe,mem_verts_of_mem (mem_sdiff.mpr ⟨hi,m⟩) xi⟩)
  rcases cross hj pe pj qf qj with hp|hq <;> rcases cross hk re rk sf sk with hr|hs
  · exact pr (card_le_one.mp low _ hp _ hr)
  · exact ps (card_le_one.mp low _ hp _ hs)
  · exact qr (card_le_one.mp low _ hq _ hr)
  exact qs (card_le_one.mp low _ hq _ hs)
end JSP621.Exterior.Realized

namespace JSP621.Score
open E757 PA757 Finset Packing Block Obstruction Exterior FiveFrame Five
variable {α : Type*} [DecidableEq α] {O L W : System α} {a : Occ α}
  {X e A P : Finset α}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
private theorem high_table : ∀ k : Fin 3, ∀ r ∈ base k,
    (∀ i ∈ r, i ∈ interior → 3 ≤ deg (base k) i) →
    (∃ i ∈ r, i ∉ interior) ∧ ∀ f ∈ base k, Disjoint r f → f ⊆ interior := by
  decide +kernel

theorem Valid.high_shape (va : Valid O L a) (sa : score L a.1 a.2 = 2)
    (xa : X ∈ a.1) (high : ∀ x ∈ X, 3 ≤ deg L x) :
    (∃ x ∈ X, x ∉ a.2) ∧ ∀ e ∈ a.1, Disjoint X e → e ⊆ a.2 := by
  have hi : ∀ x ∈ X, x ∈ a.2 → 3 ≤ deg a.1 x := by
    intro x hx xi
    refine (high _ hx).trans (card_le_card ?_)
    intro e he
    obtain ⟨he,xe⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(va.intact_iff sa he).mpr (not_disjoint_iff.mpr ⟨x,xe,xi⟩),xe⟩
  obtain ⟨_,_,k,p,hp,hb,hei⟩ := va
  have d : Label (base k) a.1 p := ⟨hp.mono (by rw [show verts (base k) = Block.ends ∪ interior
    from (incidence k).2.1]),hb.symm⟩
  rw [←d.eq] at xa
  obtain ⟨r,hr,rfl⟩ := mem_image.mp xa
  obtain ⟨⟨i,ir,io⟩,rest⟩ := high_table k r hr (fun i ir ii => (hi _ (mem_image_of_mem _ ir)
    (hei.symm ▸ mem_image_of_mem p ii)).trans (d.degree (mem_verts_of_mem hr ir)).ge)
  constructor
  · refine ⟨p i,mem_image_of_mem _ ir,?_⟩
    rw [hei]
    intro h
    obtain ⟨j,hj,eq⟩ := mem_image.mp h
    have iv : i ∈ Block.ends ∪ interior := (incidence k).2.1 ▸ (show i ∈ (base k).biUnion id from
      mem_verts_of_mem hr ir)
    exact io (hp (mem_union_right _ hj) iv eq ▸ hj)
  intro e he dis
  rw [←d.eq] at he
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  rw [hei]
  exact image_mono p (rest _ hf (disjoint_left.mpr fun j jr jf => disjoint_left.mp dis
    (mem_image_of_mem _ jr) (mem_image_of_mem _ jf)))

theorem Valid.one_remaining (va : Valid O L a) (xa : X ∈ a.1) {x : α} (hx : x ∈ X) (xo : x ∉ a.2) :
    (verts (a.1.erase X) \ a.2).card ≤ 1 := by
  have one := va.end_one (mem_sdiff.mpr ⟨mem_verts_of_mem xa hx,xo⟩)
  have nx : x ∉ verts (a.1.erase X) := by
    intro h
    have := one_le_deg h
    have := E757.deg_erase_add_one xa hx
    omega
  have sub : verts (a.1.erase X) \ a.2 ⊆ (verts a.1 \ a.2).erase x := by
    intro t ht
    obtain ⟨hv,no⟩ := mem_sdiff.mp ht
    exact mem_erase.mpr ⟨fun eq => nx (eq ▸ hv),mem_sdiff.mpr ⟨verts_mono (erase_subset _ _) hv,no⟩⟩
  have n := (show Valid L L a from ⟨va.2.1,va.2⟩).end_count
  apply (card_le_card sub).trans
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_verts_of_mem xa hx,xo⟩),n]

theorem Valid.trap_witness (va : Valid O L a) (sa : score L a.1 a.2 = 2)
    (r : Realized W A P) (wl : W ⊆ L) (xw : X ∉ W) (touch : (A ∩ a.2).Nonempty)
    (one : (verts (a.1.erase X) \ a.2).card ≤ 1) (off : Disjoint P a.2) : False := by
  obtain ⟨x,hx⟩ := touch
  obtain ⟨xa,xi⟩ := mem_inter.mp hx
  have inw : x ∈ verts W := (mem_sdiff.mp (r.symm.witness.terminals xa)).1
  obtain ⟨e,ew,xe⟩ := in_verts_iff.mp inw
  have ea := (va.intact_iff sa (wl ew)).mpr (not_disjoint_iff.mpr ⟨x,xe,xi⟩)
  have sub : W ∩ a.1 ⊆ a.1.erase X := by
    intro f hf
    exact mem_erase.mpr ⟨fun eq => xw (eq ▸ (mem_inter.mp hf).1),(mem_inter.mp hf).2⟩
  have full : W ⊆ a.1 := by
    apply r.across ⟨e,mem_inter.mpr ⟨ew,ea⟩⟩
    refine (card_le_card ?_).trans one
    intro y hy
    obtain ⟨yi,yo⟩ := mem_inter.mp hy
    obtain ⟨f,hf,yf⟩ := in_verts_iff.mp yo
    obtain ⟨fw,fa⟩ := mem_sdiff.mp hf
    exact mem_sdiff.mpr ⟨verts_mono sub yi,fun h =>
      fa ((va.intact_iff sa (wl fw)).mpr (not_disjoint_iff.mpr ⟨y,yf,h⟩))⟩
  have wk := (subset_inter (Subset.refl W) full).trans sub
  have p : P ⊆ verts (a.1.erase X) \ a.2 := fun _ h => mem_sdiff.mpr
    ⟨verts_mono wk (mem_sdiff.mp (r.witness.terminals h)).1,disjoint_left.mp off h⟩
  have := (card_le_card p).trans one
  rw [r.symm.pair] at this
  omega
end JSP621.Score
