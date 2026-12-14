module
public import JSP621.ColumnIntact
public import JSP621.ColumnCuts

/-! The last ordinary triple joins the upper row even if one old edge
is lost. With none lost it connects the whole exterior. -/
@[expose] public section
namespace JSP621.Score.CleanColumn
open E757 PA757 Finset Packing Block Obstruction FiveFrame Five Exterior
variable {α : Type*} [DecidableEq α] {N A H W K C : System α} {g : ℕ → α}
  {i j : ℕ} {e X : Finset α} {x : α} {a : Occ α}

local notation "B" => (del N (verts A))
local notation "P" => (offPair N A g)
local notation "V" => (top g)
local notation "G" => (core N A g)
local notation "T" => (trimmed N A g)
local notation "D" => (spoke N A g)
local notation "I" => ({0,1,2,3} : Finset ℕ)
local notation "U" => (ends N A g)

variable (d : CleanColumn N A g)
include d

private theorem arm_index (en : e ∈ N) (eb : e ∉ B) (xe : x ∈ e) (xa : x ∉ verts A) :
    ∃ i ∈ rim, x ∈ P i ∧ g i ∈ e := by
  have old : e ∈ N \ A := mem_sdiff.mpr ⟨en,fun ea => xa (mem_verts_of_mem ea xe)⟩
  obtain ⟨y,ye,ya⟩ := not_disjoint_iff.mp (fun dis => eb (mem_filter.mpr ⟨en,dis⟩))
  obtain ⟨i,hi,rfl⟩ := d.rim_of_external old ye ya
  refine ⟨i,hi,?_,ye⟩
  rw [offPair,d.arm_eq hi old ye]
  exact mem_sdiff.mpr ⟨xe,xa⟩

theorem high_ends (_h : FiveHost H N A) (hx : x ∈ U) : 2 ≤ deg G x := by
  obtain ⟨i,hi,xi⟩ : ∃ i ∈ ({4,5} : Finset ℕ), x ∈ P i := by
    rcases mem_union.mp hx with hp|hp
    · exact ⟨4,by decide,hp⟩
    exact ⟨5,by decide,hp⟩
  have ir := (show ({4,5} : Finset ℕ) ⊆ rim by decide) hi
  have xa := (mem_sdiff.mp xi).2
  have old := (d.single (d.sing _ ir)).2.2
  have en := (mem_sdiff.mp old).1
  have high := d.outside_high en ⟨g i,mem_inter.mpr ⟨mem_insert_self _ _,(d.point ir).1⟩⟩
    (mem_insert_of_mem xi) xa
  have sub : (N \ B).filter (x ∈ ·) ⊆ {insert (g i) (P i)} := by
    intro e he
    obtain ⟨he,xe⟩ := mem_filter.mp he
    obtain ⟨en,eb⟩ := mem_sdiff.mp he
    obtain ⟨j,hj,xj,je⟩ := d.arm_index en eb xe xa
    have ij : i = j := by
      by_contra ne
      exact disjoint_left.mp (d.apart _ hi _ hj ne) xi xj
    subst j
    exact mem_singleton.mpr ((d.arm ir).unique ⟨mem_sdiff.mpr ⟨en,fun h => xa
      (mem_verts_of_mem h xe)⟩,je⟩ ⟨old,mem_insert_self _ _⟩)
  have le : deg (N \ B) x ≤ 1 := (card_le_card sub).trans (card_singleton _).le
  have := split_degree (del_subset N (verts A)) x
  exact le_trans (by omega : 2 ≤ deg B x) (E757.deg_mono (d.exterior_sub.trans (subset_insert _ _)) x)

theorem no_intact (h : FiveHost H N A) (sub : X ⊆ U) (_card : X.card = 3) (xb : X ∉ B)
    (high : ∀ x ∈ X, 3 ≤ deg (insert X G) x) (_hi : i ∈ ({0,3} : Finset ℕ))
    (va : Valid (((insert X G).erase (markedArm N A g i)).erase V) (insert X G) a)
    (sa : score (insert X G) a.1 a.2 = 2) (xa : X ∈ a.1) : False := by
  obtain ⟨⟨y,hy,yo⟩,inside⟩ := va.high_shape sa xa high
  have one := va.one_remaining xa hy yo
  have na : V ∉ a.1 := fun he => notMem_erase _ _ (va.1 he)
  have vo : Disjoint V a.2 := by
    by_contra bad
    exact na ((va.intact_iff sa (mem_insert_of_mem (mem_insert_self _ _))).mpr bad)
  have away : ∀ j ∈ I, Disjoint (P j) a.2 := by
    intro j hj
    have eg : D j ∈ G := mem_insert_of_mem (d.spoke_mem hj)
    apply disjoint_left.mpr
    intro t ht ti
    have ha := (va.intact_iff sa (mem_insert_of_mem eg)).mpr
      (not_disjoint_iff.mpr ⟨t,mem_insert_of_mem ht,ti⟩)
    have sep := (d.free_nonbase h eg (d.spoke_out hj)).symm.mono_left sub
    exact disjoint_left.mp vo (port g hj) (inside _ ha sep (mem_insert_self _ _))
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (X ∩ a.2).card from lt_of_lt_of_le (by decide) (va.two_inside xa))
  obtain ⟨tx,ti⟩ := mem_inter.mp ht
  have kill (k l : ℕ) (wit : {k,l} ∈ linkedPairs) (hl : l ∈ I) (tk : t ∈ P k) : False := by
    obtain ⟨W,wb,r⟩ := (d.witness k l wit).2
    have wl : W ⊆ insert X G := wb.trans (d.exterior_sub.trans
      ((subset_insert _ _).trans (subset_insert _ _)))
    exact va.trap_witness sa r wl (fun h => xb (wb h)) ⟨t,mem_inter.mpr ⟨tk,ti⟩⟩ one (away l hl)
  rcases mem_union.mp (sub tx) with a|a
  · exact kill 4 1 (by decide) (by decide) a
  exact kill 5 2 (by decide) (by decide) a

private theorem cross_arm (hc : IsClosedIn K C) (xc : X ∈ C)
    (small : (T \ K).card ≤ 1) (dis : Disjoint (verts C) V)
    (px : P i ⊆ X) (hj : j ∈ I) (wit : {i,j} ∈ linkedPairs) : D j ∈ T \ K := by
  refine mem_sdiff.mpr ⟨d.spoke_mem hj,fun hk => ?_⟩
  obtain ⟨W,wb,r⟩ := (d.witness i j wit).2
  have few := (card_le_card (sdiff_subset_sdiff (wb.trans d.exterior_sub) (Subset.refl K))).trans small
  obtain ⟨e,he,⟨x,hx⟩,⟨y,hy⟩⟩ := r.bridge few
  obtain ⟨xe,xi⟩ := mem_inter.mp hx
  obtain ⟨ye,yj⟩ := mem_inter.mp hy
  have ec := hc.2 _ (mem_inter.mp he).2 (not_disjoint_iff.mpr ⟨x,xe,mem_verts_of_mem xc (px xi)⟩)
  have dc := hc.2 _ hk (not_disjoint_iff.mpr ⟨y,mem_insert_of_mem yj,mem_verts_of_mem ec ye⟩)
  exact disjoint_left.mp dis (mem_verts_of_mem dc (mem_insert_self _ _)) (port g hj)

private theorem all_pairs (hc : IsClosedIn K C) (xc : X ∈ C)
    (tk : T ⊆ K) (sub : X ⊆ U) (card : X.card = 3) :
    ∀ i ∈ rim, P i ⊆ verts C := by
  have half (k l : ℕ) (hk : k ∈ ({4,5} : Finset ℕ))
      (wit : {k,l} ∈ linkedPairs) : P k ⊆ verts C ∧ P l ⊆ verts C := by
    obtain ⟨W,wb,r⟩ := (d.witness _ _ wit).2
    have wk := (wb.trans d.exterior_sub).trans tk
    have ku : P k ⊆ U := by
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl
      · exact subset_union_left
      exact subset_union_right
    have meet : ¬ Disjoint X (P k) := by
      intro no
      have le := card_le_card (union_subset sub ku)
      rw [card_union_of_disjoint no,card,r.pair,d.ends_card] at le
      omega
    obtain ⟨t,tx,tk⟩ := not_disjoint_iff.mp meet
    have s : (W \ K).card ≤ 1 := by rw [sdiff_eq_empty_iff_subset.mpr wk,card_empty];decide
    have inw : t ∈ verts (W ∩ K) := by
      rw [inter_eq_left.mpr wk]
      exact (mem_sdiff.mp (r.symm.witness.terminals tk)).1
    have wc := r.closed s hc inw (mem_verts_of_mem xc tx)
    rw [inter_eq_left.mpr wk] at wc
    exact ⟨fun _ hp => verts_mono wc (mem_sdiff.mp (r.symm.witness.terminals hp)).1,
      fun _ hp => verts_mono wc (mem_sdiff.mp (r.witness.terminals hp)).1⟩
  intro i hi
  obtain ⟨k,hk,l,_,wit,eq⟩ := (show ∀ i ∈ rim, ∃ k ∈ ({4,5} : Finset ℕ),
      ∃ l ∈ I, {k,l} ∈ linkedPairs ∧ (i = k ∨ i = l) by decide) _ hi
  rcases eq with rfl|rfl
  · exact (half i l hk wit).1
  exact (half k i hk wit).2

private theorem reach_exterior (hc : IsClosedIn K C) (tk : T ⊆ K)
    (pairs : ∀ i ∈ rim, P i ⊆ verts C) : B ⊆ C := by
  by_contra no
  have ne := sdiff_nonempty.mpr no
  have strict : B \ C ⊂ N := by
    refine ⟨sdiff_subset.trans (del_subset _ _),fun rev => ?_⟩
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < A.card by rw [d.card];decide)
    exact (mem_sdiff.mp (d.base_removed he)).2 (mem_sdiff.mp (rev (d.sub he))).1
  obtain ⟨e,he⟩ := link_exists d.co ne strict
  obtain ⟨he,x,hx⟩ := mem_filter.mp he
  obtain ⟨en,nd⟩ := mem_sdiff.mp he
  obtain ⟨xe,xd⟩ := mem_inter.mp hx
  obtain ⟨f,hf,xf⟩ := in_verts_iff.mp xd
  obtain ⟨fb,fc⟩ := mem_sdiff.mp hf
  have nx : x ∉ verts C := fun xc => fc (hc.2 _ (tk (d.exterior_sub fb))
    (not_disjoint_iff.mpr ⟨x,xf,xc⟩))
  have eb : e ∉ B := fun h => nd (mem_sdiff.mpr ⟨h,fun ec => nx (mem_verts_of_mem ec xe)⟩)
  have xa := disjoint_left.mp (mem_filter.mp fb).2 xf
  obtain ⟨i,hi,xi,_⟩ := d.arm_index en eb xe xa
  exact nx (pairs i hi xi)

theorem full (h : FiveHost H N A) (sub : X ⊆ U) (card : X.card = 3)
    (ks : K ⊆ insert X G) (kx : X ∈ K) (j : (T \ K).card ≤ 1)
    (sp : (T \ K).card = 1 → ∀ C ∈ comps K, X ∈ C → Disjoint (verts C) V) :
    T ⊆ K ∧ Connected K := by
  have kn : ∀ e ∈ K, e.Nonempty := by
    intro e he
    apply card_pos.mp
    rcases mem_insert.mp (ks he) with rfl|eg
    · omega
    rw [(d.linear h).card3 e eg]
    decide
  obtain ⟨C,cc,xc⟩ := mem_biUnion.mp (show X ∈ (comps K).biUnion id by
    rw [biUnion_comps kn];exact kx)
  change X ∈ C at xc
  have hc := isClosedIn_of_mem_comps cc
  have tk : T ⊆ K := by
    by_contra no
    have eq := le_antisymm j (card_pos.mpr (sdiff_nonempty.mpr no))
    have dis := sp eq C cc xc
    have len := card_sdiff_add_card_eq_card sub
    rw [card,d.ends_card] at len
    have full : P 4 ⊆ X ∨ P 5 ⊆ X := by
      by_contra! none
      obtain ⟨x,hx⟩ := sdiff_nonempty.mpr none.1
      obtain ⟨y,hy⟩ := sdiff_nonempty.mpr none.2
      have xy := card_le_one.mp (by omega : (U \ X).card ≤ 1) _
        ((sdiff_subset_sdiff subset_union_left (Subset.refl X)) hx) _
        ((sdiff_subset_sdiff subset_union_right (Subset.refl X)) hy)
      exact disjoint_left.mp (d.apart _ (by decide : 4 ∈ ({4,5} : Finset ℕ))
        _ (by decide : 5 ∈ rim) (by decide)) (mem_sdiff.mp hx).1 (xy.symm ▸ (mem_sdiff.mp hy).1)
    rcases full with f|f
    · exact d.spoke_inj (by decide : 1 ∈ I) (by decide : 3 ∈ I) (by decide)
        (card_le_one.mp j _ (d.cross_arm hc xc j dis f (by decide) (by decide)) _ (d.cross_arm hc xc j dis f (by decide) (by decide)))
    exact d.spoke_inj (by decide : 0 ∈ I) (by decide : 2 ∈ I) (by decide)
      (card_le_one.mp j _ (d.cross_arm hc xc j dis f (by decide) (by decide)) _ (d.cross_arm hc xc j dis f (by decide) (by decide)))
  have pairs := d.all_pairs hc xc tk sub card
  have bc := d.reach_exterior hc tk pairs
  have arms (i : ℕ) (hi : i ∈ I) : D i ∈ C := by
    have ir := (show I ⊆ rim by decide) hi
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (P i).card by rw [(d.single (d.sing i ir)).1];decide)
    exact hc.2 _ (tk (d.spoke_mem hi)) (not_disjoint_iff.mpr ⟨t,mem_insert_of_mem ht,pairs i ir ht⟩)
  have tc : T ⊆ C := by
    intro e he
    rcases d.trim_cases h he with eb|rfl|rfl|rfl|rfl
    · exact bc eb
    · exact arms 0 (by decide)
    · exact arms 3 (by decide)
    · exact arms 1 (by decide)
    exact arms 2 (by decide)
  have eq : K = C := by
    refine Subset.antisymm ?_ hc.1
    intro e he
    rcases mem_insert.mp (ks he) with rfl|eg
    · exact xc
    rcases mem_insert.mp eg with rfl|et
    · exact hc.2 _ he (not_disjoint_iff.mpr ⟨g 0,mem_insert_self _ _,
        mem_verts_of_mem (arms 0 (by decide)) (mem_insert_self _ _)⟩)
    exact tc et
  exact ⟨tk,eq.symm ▸ component_connected kn cc⟩

end JSP621.Score.CleanColumn
