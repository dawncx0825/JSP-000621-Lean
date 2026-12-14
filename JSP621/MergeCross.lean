module
public import JSP621.MergeApart
public import JSP621.P3Pieces

/-!
Consequences of the all-crossing hypothesis of §5 for a first unscored
failure of value three. Both sides are critical of value one and their
terminals are pairwise incompatible.
-/
@[expose] public section
namespace JSP621.Merge
open E757 PA757 Finset Score
variable {α : Type*} [DecidableEq α] {B C H : System α} {x y t : α}

structure Stage (H : System α) : Prop where
  first : FirstQ H
  blank : Blank H
  eq : value unitCost H = 3
  act : ∀ z ∈ verts H, deg H z = 3 → NearLow H z → Cross H z

structure Tip (H : System α) (t : α) : Prop where
  mem : t ∈ verts H
  three : deg H t = 3
  low : NearLow H t

theorem Stage.bounds (h : Stage H) : ∀ z ∈ verts H, deg H z = 2 ∨ deg H z = 3 :=
  h.first.p3_degrees h.blank h.eq

theorem Stage.min_deg (h : Stage H) : ∀ z ∈ verts H, 2 ≤ deg H z :=
  fun z hz => by have := h.bounds _ hz;omega

theorem Stage.cross (h : Stage H) (a : Tip H t) : Cross H t :=
  h.act _ a.mem a.three a.low

theorem Stage.cut (h : Stage H) (a : Tip H t) :
    ∃ c, P3Cut H t (del H {t}) c := by
  obtain ⟨c,d,_⟩ := h.first.p3_clean h.blank h.eq a.mem a.three a.low
  exact ⟨c,d⟩

theorem Stage.two (h : Stage H) (a : Tip H t) : P3Two H (del H {t}) := by
  rcases h.first.p3_pieces h.blank h.eq a.mem a.three a.low with one|two
  · obtain ⟨c,d⟩ := h.cut a
    obtain ⟨C,hc,_⟩ := d.leaf a.three
    obtain ⟨e,he,te⟩ := in_verts_iff.mp a.mem
    obtain ⟨x,xe,xt,y,ye,yt,xy⟩ := two_others (h.first.cl.1.1.card3 _ he) te
    have mem : ∀ z ∈ e, z ≠ t → z ∈ verts (del H {t}) := by
      intro z ze zt
      by_contra n
      exact zt (mem_singleton.mp (d.lost ▸
        (mem_sdiff.mpr ⟨mem_verts_of_mem he ze,n⟩ : z ∈ verts H \ verts (del H {t}))))
    obtain ⟨r,hr⟩ := nonempty_of_mem_comps hc
    obtain ⟨z,zr⟩ := h.first.cl.1.edges_nonempty r (comp_subset hc hr)
    have cl := isClosedIn_of_mem_comps hc
    have sub := connected_subset one.1 cl (Subset.refl _) (mem_verts_of_mem hr zr)
      (mem_verts_of_mem (cl.1 hr) zr)
    exact (xy (card_le_one.mp (h.cross a C hc _ he te).le
      _ (mem_inter.mpr ⟨xe,verts_mono sub (mem _ xe xt)⟩)
      _ (mem_inter.mpr ⟨ye,verts_mono sub (mem _ ye yt)⟩))).elim
  exact two

theorem Stage.other (h : Stage H) (a : Tip H t) (hc : C ∈ comps (del H {t})) :
    ∃ B, B ≠ C ∧ comps (del H {t}) = {B,C} ∧ value unitCost C = 1 := by
  obtain ⟨A,B,ne,eq,va,vb,_⟩ := h.two a
  rw [eq,mem_insert,mem_singleton] at hc
  rcases hc with rfl|rfl
  · exact ⟨B,ne.symm,eq.trans (by ext;simp [or_comm]),va⟩
  exact ⟨A,ne,eq,vb⟩

theorem Stage.critical (h : Stage H) (a : Tip H t) (hc : C ∈ comps (del H {t})) :
    Critical C := by
  obtain ⟨_,d⟩ := h.cut a
  exact d.critical.component (h.first.cl.1.mono (del_subset H {t})).edges_nonempty hc

theorem Stage.incomp (h : Stage H) (a : Tip H t) (hc : C ∈ comps (del H {t}))
    (x : α) (hx : x ∈ terms H C t) (y : α) (hy : y ∈ terms H C t) (ne : x ≠ y) :
    Incomp C x y := by
  intro T hT pair
  obtain ⟨B,bc,eq,_⟩ := h.other a hc
  have hb : B ∈ comps (del H {t}) := by simp [eq]
  obtain ⟨_,e,he,te,xe⟩ := mem_nbrs.mp (mem_inter.mp hx).2
  obtain ⟨_,f,hf,tf,yf⟩ := mem_nbrs.mp (mem_inter.mp hy).2
  have ef : e ≠ f := by
    rintro rfl
    exact ne (card_le_one.mp (h.cross a _ hc _ he te).le
      _ (mem_inter.mpr ⟨xe,(mem_inter.mp hx).1⟩) _ (mem_inter.mpr ⟨yf,(mem_inter.mp hy).1⟩))
  obtain ⟨r,s,hg,ge,gf⟩ := exists_third_edge h.first.cl.1.1 a.three he hf te tf
  let g : Finset α := {t,r,s}
  have tg : t ∈ g := by simp [g]
  have eq3 : ({g,e,f} : System α) = H.filter (t ∈ ·) := by
    refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨hg,tg⟩)
      (insert_subset (mem_filter.mpr ⟨he,te⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hf,tf⟩)))) ?_
    rw [card_insert_of_notMem (by simp [g,ge,gf]),card_pair ef]
    exact a.three.le
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (g ∩ verts B).card by
    rw [h.cross a _ hb _ hg tg];decide)
  obtain ⟨U,hU,zu⟩ := (h.critical a hb).available
    (h.first.cl.1.mono (comp_subset hb)).edges_nonempty (mem_inter.mp hz).2
  let W := fun D : System α => if D = C then T else U
  have wc : W C = T := by simp [W]
  have wb : W B = U := by simp [W,bc]
  obtain ⟨_,d⟩ := h.cut a
  apply d.no_cover h.first a.mem (U := W)
  · intro D hd
    rw [eq,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · rwa [wb]
    rwa [wc]
  intro k hk
  have tk : t ∈ k := by
    by_contra n
    exact (mem_sdiff.mp hk).2 (mem_del_of_not_mem (mem_sdiff.mp hk).1 n)
  have km : k ∈ ({g,e,f} : System α) := by rw [eq3];exact mem_filter.mpr ⟨(mem_sdiff.mp hk).1,tk⟩
  rw [mem_insert,mem_insert,mem_singleton] at km
  rcases km with rfl|rfl|rfl
  · exact ⟨_,hb,z,mem_inter.mpr ⟨(mem_inter.mp hz).1,by rwa [wb]⟩⟩
  · exact ⟨_,hc,x,mem_inter.mpr ⟨xe,by rw [wc];exact pair.1⟩⟩
  exact ⟨_,hc,y,mem_inter.mpr ⟨yf,by rw [wc];exact pair.2⟩⟩

end JSP621.Merge
