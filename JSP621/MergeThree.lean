module
public import JSP621.MergeSplit

/-!
The terminal set of a cross-split component contains one point per link.
With three low terminals on disjoint triples, two have matching types.
-/
@[expose] public section
namespace JSP621.Merge
open E757 PA757 Finset Score
variable {α : Type*} [DecidableEq α] {C H : System α} {x y t u z : α} {e f : Finset α}

theorem Cross.card_terms (cross : Cross H t) (hl : IsL3 H)
    (hc : C ∈ comps (del H {t})) : (terms H C t).card = deg H t := by
  have ex : ∀ x ∈ terms H C t, ∃ e ∈ H, t ∈ e ∧ x ∈ e :=
    fun _ hx => (mem_nbrs.mp (mem_inter.mp hx).2).2
  choose g hg ht hx using ex
  apply card_bij g
  · exact fun x h => mem_filter.mpr ⟨hg x h,ht x h⟩
  · intro x a y b eq
    exact card_le_one.mp (cross _ hc _ (hg y b) (ht y b)).le
      _ (mem_inter.mpr ⟨eq ▸ hx x a,(mem_inter.mp a).1⟩)
      _ (mem_inter.mpr ⟨hx y b,(mem_inter.mp b).1⟩)
  · intro e he
    obtain ⟨he,te⟩ := mem_filter.mp he
    obtain ⟨x,hm⟩ := card_pos.mp (show 0 < (e ∩ verts C).card by rw [cross _ hc _ he te];decide)
    obtain ⟨xe,xc⟩ := mem_inter.mp hm
    have ne : x ≠ t := fun eq => x_not_mem_verts_comp hc (eq ▸ xc)
    have h : x ∈ terms H C t := mem_inter.mpr ⟨xc,mem_nbrs.mpr ⟨ne,e,he,te,xe⟩⟩
    exact ⟨x,h,eq_of_two_common hl (hg x h) he ne (hx x h) (ht x h) xe te⟩

/-- Host splitting law and the terminal conditions before choosing which
two leaves to identify. -/
structure Three (H C : System α) (t : α) : Prop where
  host : IsL3 H
  bounds : ∀ z ∈ verts H, deg H z = 2 ∨ deg H z = 3
  act : ∀ z ∈ verts H, deg H z = 3 → NearLow H z → Cross H z
  comp : C ∈ comps (del H {t})
  card : (terms H C t).card = 3
  low : ∀ x ∈ terms H C t, deg H x = 2
  apart : ∀ x ∈ terms H C t, ∀ y ∈ terms H C t, x ≠ y →
    ∀ e ∈ C, x ∈ e → ∀ f ∈ C, y ∈ f → Disjoint e f

theorem Three.leaf (l : Three H C t) (h : x ∈ terms H C t) : deg C x = 1 := by
  obtain ⟨_,e,he,te,xe⟩ := mem_nbrs.mp (mem_inter.mp h).2
  have lt : deg C x < deg H x := by
    apply card_lt_card
    refine ⟨filter_subset_filter _ (comp_subset l.comp),?_⟩
    intro s
    exact x_not_mem_of_mem_comp l.comp (mem_filter.mp (s (mem_filter.mpr ⟨he,xe⟩))).1 te
  obtain ⟨f,hf,xf⟩ := in_verts_iff.mp (mem_inter.mp h).1
  have pos : 0 < deg C x := card_pos.mpr ⟨f,mem_filter.mpr ⟨hf,xf⟩⟩
  rw [l.low _ h] at lt
  omega

theorem Three.boundary (l : Three H C t) : ∀ e ∈ H \ C, ∀ z ∈ e, deg C z ≤ 1 := by
  intro e he z ze
  by_contra! d
  have zv := mem_verts_of_deg_pos (show 0 < deg C z by omega)
  by_cases hz : z ∈ terms H C t
  · rw [l.leaf hz] at d
    omega
  exact (mem_sdiff.mp he).2 (mem_comp_of_nonterm l.comp (mem_sdiff.mp he).1 ze zv hz)

theorem Three.off (l : Three H C t) (h : x ∈ terms H C t)
    (he : e ∈ C) (xe : x ∈ e) (ue : u ∈ e) (ne : u ≠ x) : 2 ≤ deg C u := by
  have n : u ∉ terms H C t := fun hu =>
    disjoint_left.mp (l.apart _ hu _ h ne e he ue e he xe) ue ue
  have uc := mem_verts_of_mem he ue
  have ge : deg H u ≤ deg C u := card_le_card <| by
    intro f hf
    obtain ⟨hf,uf⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_comp_of_nonterm l.comp hf uf uc n,uf⟩
  have := l.bounds _ (verts_mono (comp_subset l.comp) uc)
  omega

theorem Three.high_split (l : Three H C t) (h : x ∈ terms H C t)
    (he : e ∈ C) (xe : x ∈ e) (ue : u ∈ e) (d : 3 ≤ deg C u) : Cross H u := by
  have hu := mem_verts_of_mem (comp_subset l.comp he) ue
  have := d.trans (E757.deg_mono (comp_subset l.comp) u)
  have ne : u ≠ x := by rintro rfl; have := l.low _ h; omega
  exact l.act u hu (by have := l.bounds u hu; omega)
    ⟨e,comp_subset l.comp he,ue,x,xe,ne,(l.low x h).le⟩

theorem Three.neighbor (l : Three H C t) (h : x ∈ terms H C t)
    (he : e ∈ C) (xe : x ∈ e) : ∃ u ∈ e, deg C u = 2 := by
  have eH := comp_subset l.comp he
  obtain ⟨a,ae,na,b,be,nb,ne⟩ := two_others (l.host.card3 _ eH) xe
  by_contra! no
  have sa := l.high_split h he xe ae (by have := l.off h he xe ae na; have := no a ae; omega)
  have sb := l.high_split h he xe be (by have := l.off h he xe be nb; have := no b be; omega)
  exact sa.far sb l.host (fun z hz => by have := l.bounds z hz;omega) ne eH ae be

def High (C : System α) (x : α) : Prop :=
  ∃ e ∈ C, x ∈ e ∧ ∃ z ∈ e, 3 ≤ deg C z

theorem Three.choose (l : Three H C t) :
    ∃ x ∈ terms H C t, ∃ y ∈ terms H C t, x ≠ y ∧ (High C x ↔ High C y) := by
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp l.card
  have ha : a ∈ terms H C t := by simp [eq]
  have hb : b ∈ terms H C t := by simp [eq]
  have hc : c ∈ terms H C t := by simp [eq]
  by_cases i : High C a ↔ High C b
  · exact ⟨a,ha,b,hb,ab,i⟩
  by_cases j : High C a ↔ High C c
  · exact ⟨a,ha,c,hc,ac,j⟩
  exact ⟨b,hb,c,hc,bc,by tauto⟩

theorem Three.geometry (l : Three H C t) (hx : x ∈ terms H C t)
    (hy : y ∈ terms H C t) (ne : x ≠ y) (same : High C x ↔ High C y) :
    Geometry C x y := by
  have other : ∃ z ∈ verts C, z ≠ x ∧ z ≠ y ∧ deg C z = 1 := by
    have ns : ¬ terms H C t ⊆ {x,y} := fun s => by
      have := card_le_card s
      rw [l.card,card_pair ne] at this
      omega
    obtain ⟨z,hz,nz⟩ := not_subset.mp ns
    simp at nz
    exact ⟨z,(mem_inter.mp hz).1,nz.1,nz.2,l.leaf hz⟩
  have term : ∀ e, Incident C x y e → ∃ a ∈ terms H C t, a ∈ e ∧ (High C a ↔ High C x) := by
    rintro e ⟨_,h|h⟩
    · exact ⟨x,hx,h,Iff.rfl⟩
    · exact ⟨y,hy,h,same.symm⟩
  have split : ∀ e, Incident C x y e → ∀ z ∈ e, 3 ≤ deg C z → Cross H z := by
    intro e he z ze dz
    obtain ⟨a,ha,ae,_⟩ := term _ he
    exact l.high_split ha he.1 ae ze dz
  refine ⟨⟨⟨l.leaf hx,l.leaf hy,l.apart _ hx _ hy ne⟩,?_,?_,other⟩,?_,?_,?_⟩
  · intro z hz
    have := l.bounds z (verts_mono (comp_subset l.comp) hz)
    have := E757.deg_mono (comp_subset l.comp) z
    omega
  · rintro e he (h|h)
    · exact l.neighbor hx he h
    · exact l.neighbor hy he h
  · intro e f he hf high
    obtain ⟨a,_,ae,ax⟩ := term _ he
    obtain ⟨b,hb,bf,bx⟩ := term _ hf
    obtain ⟨r,hr,br,hi⟩ := bx.mpr (ax.mp ⟨e,he.1,ae,high⟩)
    have eq : r = f := card_le_one.mp (l.leaf hb).le
      _ (mem_filter.mpr ⟨hr,br⟩) _ (mem_filter.mpr ⟨hf.1,bf⟩)
    exact eq ▸ hi
  · intro e f he hf ef z ze dz w wf dw r hr zr wr
    obtain ⟨a,ha,ae,_⟩ := term _ he
    obtain ⟨b,hb,bf,_⟩ := term _ hf
    have ab : a ≠ b := by
      rintro rfl
      exact ef (card_le_one.mp (l.leaf ha).le
        _ (mem_filter.mpr ⟨he.1,ae⟩) _ (mem_filter.mpr ⟨hf.1,bf⟩))
    have zw : z ≠ w := fun eq =>
      disjoint_left.mp (l.apart _ ha _ hb ab _ he.1 ae _ hf.1 bf) ze (eq.symm ▸ wf)
    exact (split _ he _ ze dz).far (split _ hf _ wf dw) l.host
      (fun t ht => by have := l.bounds t ht;omega) zw (comp_subset l.comp hr) zr wr
  · intro e he z ze dz r hr zr u ur _ v vr _ uv a ha za ua b hb zb vb
    exact (split _ he _ ze dz).no_path (comp_subset l.comp hr) zr ur vr uv
      (comp_subset l.comp ha) za ua (comp_subset l.comp hb) zb vb

theorem Three.impossible (l : Three H C t) (first : FirstQ H) (blank : Blank H)
    (cr : Critical C) (pos : 1 ≤ value unitCost C)
    (hi : ∀ x ∈ terms H C t, ∀ y ∈ terms H C t, x ≠ y → Incomp C x y) : False := by
  obtain ⟨x,hx,y,hy,ne,eq⟩ := l.choose
  have co := component_connected (first.cl.1.mono (del_subset H {t})).edges_nonempty l.comp
  exact same_type_impossible first blank (comp_subset l.comp) cr co pos l.boundary
    (l.geometry hx hy ne eq) (hi _ hx _ hy ne)

end JSP621.Merge
