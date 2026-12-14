module
public import JSP621.MergeMinimal

/-!
Completion of §6 of the supplied proof. No hypothesis on the sizes of
the two sides, which triples are disjoint, or which vertices can be
prescribed is needed. The remaining premise is the crossing law of §5.
-/
@[expose] public section
namespace JSP621.Merge
open E757 PA757 Finset Score
variable {α : Type*} [DecidableEq α] {B C H : System α} {t : α} {e f : Finset α}

/-- Two one-edge sides give the forbidden F. -/
theorem Stage.two_caps (h : Stage H) (a : Tip H t)
    (he : ({e} : System α) ∈ comps (del H {t})) (hf : ({f} : System α) ∈ comps (del H {t}))
    (ne : ({e} : System α) ≠ {f}) : False := by
  have dis := disjoint_verts_of_comps he hf ne
  have ee := comp_subset he (mem_singleton_self e)
  have ff := comp_subset hf (mem_singleton_self f)
  have hl := h.first.cl.1.1
  have link : ∀ r ∈ H.filter (t ∈ ·), ∃ x ∈ e, ∃ y ∈ f, r = {t,x,y} := by
    intro r hr
    obtain ⟨hr,tr⟩ := mem_filter.mp hr
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (r ∩ verts {e}).card by
      rw [h.cross a _ he _ hr tr];decide)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (r ∩ verts {f}).card by
      rw [h.cross a _ hf _ hr tr];decide)
    obtain ⟨xr,xe⟩ := mem_inter.mp hx
    obtain ⟨yr,yf⟩ := mem_inter.mp hy
    have tx : t ≠ x := fun eq => x_not_mem_verts_comp he (eq.symm ▸ xe)
    have ty : t ≠ y := fun eq => x_not_mem_verts_comp hf (eq.symm ▸ yf)
    have xy : x ≠ y := fun eq => disjoint_left.mp dis xe (eq.symm ▸ yf)
    rw [verts_singleton] at xe yf
    refine ⟨x,xe,y,yf,(eq_of_subset_of_card_le (insert_subset tr (insert_subset xr
      (singleton_subset_iff.mpr yr))) ?_).symm⟩
    rw [hl.card3 _ hr,card_insert_of_notMem (by simp [tx,ty]),card_pair xy]
  obtain ⟨r,s,u,rs,ru,su,eq⟩ := card_eq_three.mp a.three
  have hr : r ∈ H.filter (t ∈ ·) := by simp [eq]
  have hs : s ∈ H.filter (t ∈ ·) := by simp [eq]
  have hu : u ∈ H.filter (t ∈ ·) := by simp [eq]
  obtain ⟨x,hx,y,hy,rfl⟩ := link _ hr
  obtain ⟨v,hv,w,hw,rfl⟩ := link _ hs
  obtain ⟨p,hp,q,hq,rfl⟩ := link _ hu
  have star := star3_of_edges a.three (mem_filter.mp hr).1 (mem_filter.mp hs).1
    (mem_filter.mp hu).1 rs ru su
  obtain ⟨_,⟨_,xv,_,xp,_⟩,⟨_,yw,_,yq⟩,⟨_,vp,_⟩,⟨_,wq⟩,_⟩ := star.distinct hl
  apply not_both_triples h.first.cl.1 star
  · have xe := eq_of_subset_of_card_le (insert_subset hx (insert_subset hv
      (singleton_subset_iff.mpr hp))) (by
        rw [hl.card3 _ ee,card_insert_of_notMem (by simp [xv,xp]),card_pair vp])
    rwa [xe]
  have yf := eq_of_subset_of_card_le (insert_subset hy (insert_subset hw
    (singleton_subset_iff.mpr hq))) (by
      rw [hl.card3 _ ff,card_insert_of_notMem (by simp [yw,yq]),card_pair wq])
  rwa [yf]

theorem Stage.low_opposite (h : Stage H) (a : Tip H t)
    (hb : B ∈ comps (del H {t})) (hc : C ∈ comps (del H {t})) (ne : B ≠ C)
    (low : ∀ z ∈ verts B, deg H z = 2) :
    ∀ x ∈ terms H C t, deg H x = 2 := by
  intro x hx
  obtain ⟨xt,r,hr,tr,xr⟩ := mem_nbrs.mp (mem_inter.mp hx).2
  have xH := mem_verts_of_mem hr xr
  apply (h.bounds _ xH).resolve_right
  intro dx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (r ∩ verts B).card by
    rw [h.cross a _ hb _ hr tr];decide)
  obtain ⟨yr,yb⟩ := mem_inter.mp hy
  have xy : x ≠ y := fun eq =>
    disjoint_left.mp (disjoint_verts_of_comps hb hc ne) yb (eq ▸ (mem_inter.mp hx).1)
  have b : Tip H x := ⟨xH,dx,r,hr,xr,y,yr,xy,(low _ yb).le⟩
  exact (h.cross b).far (h.cross a) h.first.cl.1.1 h.min_deg xt hr xr tr

theorem Stage.impossible (h : Stage H) : False := by
  obtain ⟨t,a,e,he,low⟩ := h.cap
  obtain ⟨C,ne,eq,_⟩ := h.other a he
  have hc : C ∈ comps (del H {t}) := by simp [eq]
  have many : 2 ≤ C.card := by
    by_contra! few
    have := (nonempty_of_mem_comps hc).card_pos
    obtain ⟨f,rfl⟩ := card_eq_one.mp (show C.card = 1 by omega)
    exact h.two_caps a he hc ne.symm
  obtain ⟨_,_,_,pos⟩ := h.other a hc
  exact side_impossible h.first h.blank hc (h.critical a hc) many pos.ge h.bounds h.act
    (((h.cross a).card_terms h.first.cl.1.1 hc).trans a.three)
    (h.low_opposite a he hc ne.symm (by rwa [verts_singleton])) (h.incomp a hc)

theorem no_cross (first : FirstQ H) (blank : Blank H) (eq : value unitCost H = 3)
    (act : ∀ z ∈ verts H, deg H z = 3 → NearLow H z → Cross H z) : False :=
  Stage.impossible ⟨first,blank,eq,act⟩

end JSP621.Merge
