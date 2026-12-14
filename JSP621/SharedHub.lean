module
public import JSP621.SharedSpokes

/-! The central deletion in §15.1. Exchange minimum covers across a
closed side. A saving for an omitted spoke hits the fourth edge, while
the two opposite feet can be prescribed using the common-row deletions. -/
@[expose] public section
namespace JSP621.Score.SharedRow
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {H G A D K S Y : System α} {T E : Finset α}
  {g : ℕ → α} {c : System α → ℕ}
local notation "N" => (insert T G)
local notation "M" => (del N {g 6})
local notation "U" => ({g 6,g 0,g 1} : Finset α)
local notation "V" => ({g 6,g 2,g 3} : Finset α)
local notation "W" => ({g 6,g 4,g 5} : Finset α)
local notation "R" => ({g 1,g 3,g 5} : Finset α)

private theorem substitute {L C : System α} {X Z : Finset α}
    (cut : IsClosedIn L C) (old : IsTauSet L X) (new : IsTauSet C Z) :
    IsTauSet L ((X \ verts C) ∪ Z) := by
  have tr : IsTransversal C (X ∩ verts C) := by
    intro e he
    obtain ⟨x,hx⟩ := old.1 e (cut.1 he)
    obtain ⟨xe,xs⟩ := mem_inter.mp hx
    exact ⟨_,mem_inter.mpr ⟨xe,mem_inter.mpr ⟨xs,mem_verts_of_mem he xe⟩⟩⟩
  have hit : IsTransversal L ((X \ verts C) ∪ Z) := by
    intro e he
    by_cases m : Disjoint e (verts C)
    · obtain ⟨x,hx⟩ := old.1 _ he
      obtain ⟨xe,xs⟩ := mem_inter.mp hx
      exact ⟨_,mem_inter.mpr ⟨xe,mem_union_left _ (mem_sdiff.mpr ⟨xs,disjoint_left.mp m xe⟩)⟩⟩
    exact isTransversal_mono subset_union_right new.1 _ (cut.2 _ he m)
  have l := tau_le_card tr
  have h := card_sdiff_add_card_inter X (verts C)
  have z := new.2
  have x := old.2
  exact ⟨hit,le_antisymm ((card_union_le _ _).trans (by omega)) (tau_le_card hit)⟩

private theorem localize {L C : System α} {X : Finset α}
    (cut : IsClosedIn L C) (hn : ∀ e ∈ C, e.Nonempty)
    (old : IsTauSet L X) : IsTauSet C (X ∩ verts C) := by
  have tr : IsTransversal C (X ∩ verts C) := by
    intro e he
    obtain ⟨x,hx⟩ := old.1 e (cut.1 he)
    obtain ⟨xe,xs⟩ := mem_inter.mp hx
    exact ⟨_,mem_inter.mpr ⟨xe,mem_inter.mpr ⟨xs,mem_verts_of_mem he xe⟩⟩⟩
  obtain ⟨Z,hz,_⟩ := exists_tauSet hn
  have l := (substitute cut old hz).2.ge.trans (card_union_le _ _)
  have h := card_sdiff_add_card_inter X (verts C)
  have z := hz.2
  have x := old.2
  exact ⟨tr,le_antisymm (by omega) (tau_le_card tr)⟩

variable (d : SharedRow H G A D T g)
include d

theorem hub_row : R ∈ M := by
  refine mem_del_of_not_mem (d.sub d.spokes.2.2.2) ?_
  simp [d.dif (by decide : 6 ∈ seven) (by decide : 1 ∈ seven) (by decide),
    d.dif (by decide : 6 ∈ seven) (by decide : 3 ∈ seven) (by decide),
    d.dif (by decide : 6 ∈ seven) (by decide : 5 ∈ seven) (by decide)]

theorem hub_star (deg4 : deg N (g 6) = 4) :
    ∃ E ∈ N \ A, g 6 ∈ E ∧ (N).filter (g 6 ∈ ·) = {U,V,W,E} := by
  have da : deg A (g 6) = 3 :=
    (d.label.degree (by decide : 6 ∈ verts five)).symm.trans (by decide)
  have count := split_degree d.sub (g 6)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < deg (N \ A) (g 6) by omega)
  obtain ⟨he,h6⟩ := mem_filter.mp he
  obtain ⟨ea,na⟩ := mem_sdiff.mp he
  obtain ⟨u,v,w,_⟩ := d.spokes
  obtain ⟨uv,uw,vw,_⟩ := d.spoke_ne
  refine ⟨e,he,h6,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · exact insert_subset (mem_filter.mpr ⟨d.sub u,by simp⟩)
      (insert_subset (mem_filter.mpr ⟨d.sub v,by simp⟩)
      (insert_subset (mem_filter.mpr ⟨d.sub w,by simp⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨ea,h6⟩))))
  · change deg N (g 6) ≤ _
    have ue : U ≠ e := fun r => na (r ▸ u)
    have ve : V ≠ e := fun r => na (r ▸ v)
    have we : W ≠ e := fun r => na (r ▸ w)
    simp [deg4,uv,uw,vw,ue,ve,we]

omit d in
private theorem close_hub {Z : Finset α} (star : (N).filter (g 6 ∈ ·) = {U,V,W,E})
    (hz : IsTauSet M Z) (low : tau M < tau N) (eu : (E ∩ Z).Nonempty)
    (hu : g 0 ∈ Z ∨ g 1 ∈ Z) (hv : g 2 ∈ Z ∨ g 3 ∈ Z)
    (hw : g 4 ∈ Z ∨ g 5 ∈ Z) : False := by
  have tr : IsTransversal N Z := by
    intro f hf
    by_cases m : g 6 ∈ f
    · have h : f ∈ ({U,V,W,E} : System α) := star ▸ mem_filter.mpr ⟨hf,m⟩
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl
      · rcases hu with u|u
        · exact ⟨g 0,mem_inter.mpr ⟨by simp,u⟩⟩
        exact ⟨g 1,mem_inter.mpr ⟨by simp,u⟩⟩
      · rcases hv with u|u
        · exact ⟨g 2,mem_inter.mpr ⟨by simp,u⟩⟩
        exact ⟨g 3,mem_inter.mpr ⟨by simp,u⟩⟩
      · rcases hw with u|u
        · exact ⟨g 4,mem_inter.mpr ⟨by simp,u⟩⟩
        exact ⟨g 5,mem_inter.mpr ⟨by simp,u⟩⟩
      exact eu
    exact hz.1 _ (mem_del_of_not_mem hf m)
  exact low.not_ge ((tau_le_card tr).trans hz.2.le)

private theorem hub_drop : tau M < tau N := by
  have f : M ⊆ (N).erase U := by
    intro e he
    exact mem_erase.mpr ⟨fun eq => disjoint_singleton_right.mp (mem_filter.mp he).2
      (eq.symm ▸ mem_insert_self _ _),del_subset _ _ he⟩
  exact lt_of_le_of_lt (tau_mono (fun _ he => d.hn _ (mem_of_mem_erase he)) f)
    (d.tr.crit _ (d.sub d.spokes.1))

private theorem min_hub {X : Finset α} (tr : IsTransversal M X) (low : X.card < tau N) :
    IsTauSet M X := by
  obtain ⟨Z,hz,_⟩ := exists_tauSet (E := M) fun _ he => d.hn _ (del_subset _ _ he)
  have up := (tau_le_card (transversal_del_extend hz.1)).trans (card_union_le _ _)
  rw [card_singleton,hz.2] at up
  exact ⟨tr,le_antisymm (by omega) (tau_le_card tr)⟩

private theorem hub_pair {x y : α} (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y) :
    CanPrescribe M {x,y} := by
  obtain ⟨comp,drop,_⟩ := d.delete hx
  have sub : del A {x} ⊆ del N {x} := by
    intro e he
    exact mem_filter.mpr ⟨d.sub (mem_filter.mp he).1,(mem_filter.mp he).2⟩
  have vs := verts_mono sub
  rw [survives_delete d.tr.linear d.sub d.cp.low] at vs
  obtain ⟨Z,hz,zs⟩ := comp _ (vs (mem_erase.mpr ⟨fun e => d.hub.2 (show g 6 ∈ T by rw [e];exact hx),d.hub.1⟩))
    _ (vs (mem_erase.mpr ⟨ne.symm,mem_verts_of_mem d.ta hy⟩))
  have h6 := zs (mem_insert_self _ _)
  have tr := transversal_del_extend hz.1
  refine ⟨insert x (Z.erase (g 6)),d.min_hub ?_ ?_,?_⟩
  · intro e he
    obtain ⟨p,hp⟩ := tr _ (del_subset _ _ he)
    obtain ⟨pe,pz⟩ := mem_inter.mp hp
    refine ⟨p,mem_inter.mpr ⟨pe,?_⟩⟩
    rcases mem_union.mp pz with px|pz
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp px))
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq =>
      disjoint_singleton_right.mp (mem_filter.mp he).2 (eq ▸ pe),pz⟩)
  · have := card_erase_lt_of_mem h6
    have := hz.2
    exact lt_of_le_of_lt (card_insert_le _ _) (by omega)
  · exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem
      (mem_erase.mpr ⟨fun eq => d.hub.2 (eq ▸ hy),zs (by simp)⟩)))

private theorem hub_saving (e : E ∈ N \ A) (_he : g 6 ∈ E) :
    ∃ Z, IsTauSet M Z ∧ ∃ p ∈ E.erase (g 6), p ∈ Z := by
  obtain ⟨Z,hz,_⟩ := exists_tauSet (E := (N).erase U) fun _ hf => d.hn _ (mem_of_mem_erase hf)
  have low := hz.2.trans_lt (d.tr.crit _ (d.sub d.spokes.1))
  obtain ⟨p,hp⟩ := hz.1 E (mem_erase.mpr ⟨fun eq => (mem_sdiff.mp e).2 (eq.symm ▸ d.spokes.1),
    (mem_sdiff.mp e).1⟩)
  obtain ⟨pe,pz⟩ := mem_inter.mp hp
  have miss : p ≠ g 6 := by
    intro eq
    apply low.not_ge
    apply tau_le_card
    intro f hf
    by_cases h : f = U
    · exact ⟨g 6,mem_inter.mpr ⟨h.symm ▸ mem_insert_self _ _,eq ▸ pz⟩⟩
    exact hz.1 _ (mem_erase.mpr ⟨h,hf⟩)
  refine ⟨Z,d.min_hub ?_ low,p,mem_erase.mpr ⟨miss,pe⟩,pz⟩
  intro f hf
  exact hz.1 f (mem_erase.mpr ⟨fun eq => disjoint_singleton_right.mp (mem_filter.mp hf).2
    (eq.symm ▸ mem_insert_self _ _),del_subset _ _ hf⟩)

variable (k : SharedCost (insert T G) K S T (g 6) c)
include k

private theorem hub_out_cut (cut : IsClosedIn M S) (out : Disjoint R (verts S))
    (star : (N).filter (g 6 ∈ ·) = {U,V,W,E}) {Z : Finset α} (hz : IsTauSet M Z)
    {p : α} (pe : p ∈ E) (pz : p ∈ Z) (ps : p ∉ verts S) : False := by
  have h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      ∃ L, IsTauSet M L ∧ (E ∩ L).Nonempty ∧ x ∈ L ∧ y ∈ L ∧ ∀ q ∈ R ∩ Z, q ∈ L := by
    intro x hx y hy ne
    obtain ⟨B,hb,bs⟩ := d.hub_pair hx hy ne
    have l := localize cut (fun _ he => d.hn _ (del_subset _ _ (cut.1 he))) hb
    refine ⟨_,substitute cut hz l,⟨p,mem_inter.mpr ⟨pe,mem_union_left _ (mem_sdiff.mpr ⟨pz,ps⟩)⟩⟩,
      mem_union_right _ (mem_inter.mpr ⟨bs (by simp),mem_verts_of_mem k.ts hx⟩),
      mem_union_right _ (mem_inter.mpr ⟨bs (by simp),mem_verts_of_mem k.ts hy⟩),?_⟩
    exact fun q hq => mem_union_left _ (mem_sdiff.mpr
      ⟨(mem_inter.mp hq).2,disjoint_left.mp out (mem_inter.mp hq).1⟩)
  obtain ⟨q,hq⟩ := hz.1 _ d.hub_row
  have qr := (mem_inter.mp hq).1
  simp only [mem_insert,mem_singleton] at qr
  rcases qr with rfl|rfl|rfl
  · obtain ⟨L,hl,m,x,y,b⟩ := h (g 2) (d.on (by decide)) (g 4) (d.on (by decide))
      (d.dif (by decide) (by decide) (by decide))
    exact close_hub star hl d.hub_drop m (.inr (b _ hq)) (.inl x) (.inl y)
  · obtain ⟨L,hl,m,x,y,b⟩ := h (g 0) (d.on (by decide)) (g 4) (d.on (by decide))
      (d.dif (by decide) (by decide) (by decide))
    exact close_hub star hl d.hub_drop m (.inl x) (.inr (b _ hq)) (.inl y)
  obtain ⟨L,hl,m,x,y,b⟩ := h (g 0) (d.on (by decide)) (g 2) (d.on (by decide))
    (d.dif (by decide) (by decide) (by decide))
  exact close_hub star hl d.hub_drop m (.inl x) (.inl y) (.inr (b _ hq))

theorem hub_more (deg4 : deg N (g 6) = 4) : 3 < (incidences N S).card := by
  by_contra! low
  obtain ⟨e,he,h6,star⟩ := d.hub_star deg4
  obtain ⟨Z,hz,p,pe,pz⟩ := d.hub_saving he h6
  let P : Finset (Position α) := {⟨U,g 0⟩,⟨V,g 2⟩,⟨W,g 4⟩}
  obtain ⟨u,v,w,r⟩ := d.spokes
  have cl := (isClosedIn_of_mem_comps k.special).1.trans k.sub
  have out : ∀ f ∈ N, g 6 ∈ f → f ∈ N \ S := fun f hf m => mem_sdiff.mpr
    ⟨hf,fun h => disjoint_singleton_right.mp (mem_filter.mp (cl h)).2 m⟩
  have eq : P = incidences N S := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_sigma.mpr ⟨out _ (d.sub u) (by simp),mem_inter.mpr
        ⟨by simp,mem_verts_of_mem k.ts (d.on (by decide))⟩⟩)
        (insert_subset (mem_sigma.mpr ⟨out _ (d.sub v) (by simp),mem_inter.mpr
        ⟨by simp,mem_verts_of_mem k.ts (d.on (by decide))⟩⟩)
        (singleton_subset_iff.mpr (mem_sigma.mpr ⟨out _ (d.sub w) (by simp),mem_inter.mpr
        ⟨by simp,mem_verts_of_mem k.ts (d.on (by decide))⟩⟩)))
    apply low.trans
    obtain ⟨uv,uw,vw,_⟩ := d.spoke_ne
    have sep : ∀ f j : Finset α, f ≠ j → ∀ p q : α,
        (⟨f,p⟩ : Position α) ≠ ⟨j,q⟩ := fun _ _ ne _ _ eq => ne (congrArg Sigma.fst eq)
    simp [P,sep _ _ uv,sep _ _ uw,sep _ _ vw]
  have foot : ∀ f ∈ N, g 6 ∈ f → ∀ x ∈ f, x ∈ verts S → x ∈ T := by
    intro f hf m x xf xs
    have mem : (⟨f,x⟩ : Position α) ∈ P := eq.symm ▸ mem_sigma.mpr
      ⟨out _ hf m,mem_inter.mpr ⟨xf,xs⟩⟩
    have proj : x ∈ P.image (fun t => t.2) := mem_image_of_mem _ mem
    simpa [P,d.row] using proj
  have cut : IsClosedIn M S := by
    refine ⟨cl,?_⟩
    intro f hf meet
    by_contra no
    obtain ⟨x,xf,xs⟩ := not_disjoint_iff.mp meet
    have mem : (⟨f,x⟩ : Position α) ∈ P := eq.symm ▸ mem_sigma.mpr
      ⟨mem_sdiff.mpr ⟨del_subset _ _ hf,no⟩,mem_inter.mpr ⟨xf,xs⟩⟩
    have proj : f ∈ P.image Sigma.fst := mem_image_of_mem _ mem
    simp only [P,image_insert,image_singleton,mem_insert,mem_singleton] at proj
    apply disjoint_singleton_right.mp (mem_filter.mp hf).2
    rcases proj with rfl|rfl|rfl <;> simp
  refine d.hub_out_cut k cut ?_ star hz (mem_of_mem_erase pe) pz ?_
  · refine disjoint_left.mpr ?_
    intro x xr xs
    simp only [mem_insert,mem_singleton] at xr
    rcases xr with rfl|rfl|rfl
    · exact d.spoke_row (foot _ (d.sub u) (by simp) _ (by simp) xs)
    · have := foot _ (d.sub v) (by simp) _ (by simp) xs
      rw [d.row] at this
      simp [d.dif (by decide : 3 ∈ seven) (by decide : 0 ∈ seven) (by decide),
        d.dif (by decide : 3 ∈ seven) (by decide : 2 ∈ seven) (by decide),
        d.dif (by decide : 3 ∈ seven) (by decide : 4 ∈ seven) (by decide)] at this
    have := foot _ (d.sub w) (by simp) _ (by simp) xs
    rw [d.row] at this
    simp [d.dif (by decide : 5 ∈ seven) (by decide : 0 ∈ seven) (by decide),
      d.dif (by decide : 5 ∈ seven) (by decide : 2 ∈ seven) (by decide),
      d.dif (by decide : 5 ∈ seven) (by decide : 4 ∈ seven) (by decide)] at this
  intro ps
  have pt := foot _ (mem_sdiff.mp he).1 h6 _ (mem_of_mem_erase pe) ps
  exact d.hub.2 ((mem_singleton.mp ((d.tip he pt (mem_of_mem_erase pe)).2 ▸
    mem_inter.mpr ⟨h6,d.hub.1⟩)).symm ▸ pt)

theorem hub_outer (deg4 : deg N (g 6) = 4) (eq : K = M) (out : R ∉ S)
    (e : E ∈ N \ A) (he : g 6 ∈ E) : E.erase (g 6) ⊆ verts S := by
  obtain ⟨f,hf,h6,star⟩ := d.hub_star deg4
  have fe : E = f := by
    have m : E ∈ ({U,V,W,f} : System α) := star ▸ mem_filter.mpr ⟨(mem_sdiff.mp e).1,he⟩
    simp only [mem_insert,mem_singleton] at m
    obtain ⟨u,v,w,_⟩ := d.spokes
    rcases m with rfl|rfl|rfl|m
    · exact ((mem_sdiff.mp e).2 u).elim
    · exact ((mem_sdiff.mp e).2 v).elim
    · exact ((mem_sdiff.mp e).2 w).elim
    exact m
  subst f
  subst K
  intro p hp
  by_contra ps
  have pk : p ∈ verts M := by
    rw [k.support]
    exact mem_erase.mpr ⟨(mem_erase.mp hp).1,mem_verts_of_mem (mem_sdiff.mp e).1 (mem_of_mem_erase hp)⟩
  obtain ⟨Z,hz,pz⟩ := k.crit.available (fun _ hj => d.hn _ (del_subset _ _ hj)) pk
  have cut := isClosedIn_of_mem_comps k.special
  exact d.hub_out_cut k cut (by_contra fun hm => out (cut.2 _ d.hub_row hm)) star hz
    (mem_of_mem_erase hp) pz ps

theorem hub_slots (deg4 : deg N (g 6) = 4) (eq : K = M) (cy : Y ∈ comps K)
    (py : R ∈ Y) (ny : Y ≠ S) (slots : Slots N Y 2) : False := by
  subst K
  obtain ⟨e,he,h6,star⟩ := d.hub_star deg4
  obtain ⟨Z,hz,p,pe,pz⟩ := d.hub_saving he h6
  have dis := disjoint_verts_of_comps cy k.special ny
  have out : R ∉ S := fun rs => disjoint_left.mp dis (mem_verts_of_mem py (mem_insert_self _ _))
    (mem_verts_of_mem rs (mem_insert_self _ _))
  have ps := d.hub_outer k deg4 rfl out he h6 pe
  have cut := isClosedIn_of_mem_comps cy
  have pick : ∀ f ∈ A, g 6 ∈ f → ∀ x ∈ f, x ∈ R → (⟨f,x⟩ : Position α) ∈ incidences N Y := by
    intro f hf h x xf xr
    exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨d.sub hf,fun fy =>
      disjoint_singleton_right.mp (mem_filter.mp (cut.1 fy)).2 h⟩,
      mem_inter.mpr ⟨xf,mem_verts_of_mem py xr⟩⟩
  have i := pick U d.spokes.1 (by simp) (g 1) (by simp) (by simp)
  have j := pick V d.spokes.2.1 (by simp) (g 3) (by simp) (by simp)
  have l := pick W d.spokes.2.2.1 (by simp) (g 5) (by simp) (by simp)
  have pair : ∀ x ∈ T ∩ Z, ∀ a ∈ incidences N Y, ∀ b ∈ incidences N Y,
      ∃ L, IsTauSet M L ∧ (e ∩ L).Nonempty ∧ x ∈ L ∧ a.2 ∈ L ∧ b.2 ∈ L := by
    intro x hx a ha b hb
    obtain ⟨B,hb,sub⟩ := slots {a,b} (insert_subset ha (singleton_subset_iff.mpr hb))
      ((card_insert_le _ _).trans (by simp))
    have xs := mem_verts_of_mem k.ts (mem_inter.mp hx).1
    refine ⟨_,substitute cut hz hb,⟨_,mem_inter.mpr ⟨mem_of_mem_erase pe,mem_union_left _
      (mem_sdiff.mpr ⟨pz,disjoint_right.mp dis ps⟩)⟩⟩,mem_union_left _ (mem_sdiff.mpr
      ⟨(mem_inter.mp hx).2,disjoint_right.mp dis xs⟩),mem_union_right _ (sub ?_),mem_union_right _ (sub ?_)⟩
    · exact mem_image_of_mem _ (mem_insert_self _ _)
    exact mem_image_of_mem _ (by simp : b ∈ ({a,b} : Finset (Position α)))
  obtain ⟨x,hx⟩ := hz.1 _ (mem_del_of_not_mem (mem_insert_self T G) d.hub.2)
  have xt := (mem_inter.mp hx).1
  rw [d.row,mem_insert,mem_insert,mem_singleton] at xt
  rcases xt with rfl|rfl|rfl
  · obtain ⟨L,hl,m,x,y,b⟩ := pair _ hx _ j _ l
    exact close_hub star hl d.hub_drop m (.inl x) (.inr y) (.inr b)
  · obtain ⟨L,hl,m,x,y,b⟩ := pair _ hx _ i _ l
    exact close_hub star hl d.hub_drop m (.inr y) (.inl x) (.inr b)
  obtain ⟨L,hl,m,x,y,b⟩ := pair _ hx _ i _ j
  exact close_hub star hl d.hub_drop m (.inr y) (.inr b) (.inl x)

end JSP621.Score.SharedRow
