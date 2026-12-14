module
public import JSP621.Duo
@[expose] public section
namespace JSP621.Merge
open E757 PA757 Finset Score
variable {α : Type*} [DecidableEq α] {B C H : System α} {t x y : α} {e : Finset α}

theorem Duo.out (d : Duo H B C t) (he : e ∈ H) (te : t ∈ e) : e ∈ H \ C :=
  mem_sdiff.mpr ⟨he,fun h => x_not_mem_of_mem_comp d.hc h te⟩

theorem Duo.tail (d : Duo H B C t) (he : e ∈ H \ C) : t ∈ e ∨ e ∈ B := by
  by_cases te : t ∈ e
  · exact Or.inl te
  have h := mem_del_of_not_mem (mem_sdiff.mp he).1 te
  rw [d.partition] at h
  exact Or.inr ((mem_union.mp h).resolve_right (mem_sdiff.mp he).2)

theorem Duo.meets (d : Duo H B C t) (he : e ∈ H) (te : t ∈ e) :
    (e ∩ verts B).Nonempty := by
  obtain ⟨_,cut⟩ := d.cut
  have split : ∀ z ∈ e, z ≠ t → z ∈ verts B ∨ z ∈ verts C := by
    intro z ze nt
    have zD : z ∈ verts (del H {t}) := by
      by_contra n
      exact nt (mem_singleton.mp (cut.lost ▸
        (mem_sdiff.mpr ⟨mem_verts_of_mem he ze,n⟩ : z ∈ verts H \ verts (del H {t}))))
    rwa [d.partition,verts_union,mem_union] at zD
  obtain ⟨x,xe,xt,y,ye,yt,xy⟩ := two_others (d.first.cl.1.1.card3 _ he) te
  rcases split _ xe xt with xb|xc
  · exact ⟨x,mem_inter.mpr ⟨xe,xb⟩⟩
  rcases split _ ye yt with yb|yc
  · exact ⟨y,mem_inter.mpr ⟨ye,yb⟩⟩
  exact (xy (card_le_one.mp (d.no_private (d.out he te))
    _ (mem_inter.mpr ⟨xe,xc⟩) _ (mem_inter.mpr ⟨ye,yc⟩))).elim

theorem Duo.ncomp (d : Duo H B C t) : E757.ncomp (H \ C) = 1 := by
  obtain ⟨r,hr,tr⟩ := in_verts_iff.mp d.tip.mem
  have hv := mem_verts_of_mem (d.out hr tr) tr
  let R := compOf (H \ C) t
  have cl : IsClosedIn (H \ C) R := isClosedIn_compOf _ _
  have all : ∀ e ∈ H \ C, t ∈ e → e ∈ R := fun _ he te =>
    cl.2 _ he (not_disjoint_iff.mpr ⟨t,te,mem_verts_compOf hv⟩)
  have hn := (d.first.cl.1.mono (del_subset H {t})).edges_nonempty
  have sub : B ⊆ H \ C := fun _ he => mem_sdiff.mpr ⟨comp_subset d.hb he,
    disjoint_left.mp (disjoint_of_comps hn d.hb d.hc d.ne) he⟩
  obtain ⟨z,hz⟩ := d.meets hr tr
  have bs := connected_subset (component_connected hn d.hb) cl sub
    (mem_verts_of_mem (all _ (d.out hr tr) tr) (mem_inter.mp hz).1) (mem_inter.mp hz).2
  have eq : H \ C = R := by
    refine Subset.antisymm ?_ cl.1
    intro e he
    exact (d.tail he).elim (all e he) (fun h => bs h)
  exact eq.symm ▸ (ncomp_compOf hv : E757.ncomp R = 1)

theorem Duo.outer_tau (d : Duo H B C t) : tau (H \ C) ≤ tau B + 1 := by
  obtain ⟨T,hT,_⟩ := exists_tauSet (d.first.cl.1.mono (comp_subset d.hb)).edges_nonempty
  have hit : IsTransversal (H \ C) (insert t T) := by
    intro e he
    rcases d.tail he with te|eb
    · exact ⟨t,mem_inter.mpr ⟨te,mem_insert_self _ _⟩⟩
    exact isTransversal_mono (subset_insert _ _) hT.1 _ eb
  exact (tau_le_card hit).trans ((card_insert_le _ _).trans (by rw [hT.2]))

theorem Duo.incomp (d : Duo H B C t) (hx : x ∈ terms H C t)
    (hy : y ∈ terms H C t) (ne : x ≠ y) : Incomp C x y := by
  intro T hT pair
  obtain ⟨_,e,he,te,xe⟩ := mem_nbrs.mp (mem_inter.mp hx).2
  obtain ⟨_,f,hf,tf,yf⟩ := mem_nbrs.mp (mem_inter.mp hy).2
  have ef : e ≠ f := by
    rintro rfl
    exact ne (card_le_one.mp (d.no_private (d.out he te))
      _ (mem_inter.mpr ⟨xe,(mem_inter.mp hx).1⟩) _ (mem_inter.mpr ⟨yf,(mem_inter.mp hy).1⟩))
  obtain ⟨r,s,hg,ge,gf⟩ := exists_third_edge d.first.cl.1.1 d.tip.three he hf te tf
  let g : Finset α := {t,r,s}
  have tg : t ∈ g := by simp [g]
  have eq3 : ({g,e,f} : System α) = H.filter (t ∈ ·) := by
    refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨hg,tg⟩)
      (insert_subset (mem_filter.mpr ⟨he,te⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hf,tf⟩)))) ?_
    rw [card_insert_of_notMem (by simp [g,ge,gf]),card_pair ef]
    exact d.tip.three.le
  obtain ⟨z,hz⟩ := d.meets hg tg
  obtain ⟨_,cut⟩ := d.cut
  have cb := cut.critical.component (d.first.cl.1.mono (del_subset H {t})).edges_nonempty d.hb
  obtain ⟨U,hU,zu⟩ := cb.available
    (d.first.cl.1.mono (comp_subset d.hb)).edges_nonempty (mem_inter.mp hz).2
  have hit : IsTransversal H (U ∪ T) := by
    intro k hk
    by_cases kc : k ∈ C
    · exact isTransversal_mono subset_union_right hT.1 _ kc
    rcases d.tail (mem_sdiff.mpr ⟨hk,kc⟩) with tk|kb
    · have km : k ∈ ({g,e,f} : System α) := by rw [eq3]; exact mem_filter.mpr ⟨hk,tk⟩
      rw [mem_insert,mem_insert,mem_singleton] at km
      rcases km with rfl|rfl|rfl
      · exact ⟨z,mem_inter.mpr ⟨(mem_inter.mp hz).1,mem_union_left _ zu⟩⟩
      · exact ⟨x,mem_inter.mpr ⟨xe,mem_union_right _ pair.1⟩⟩
      exact ⟨y,mem_inter.mpr ⟨yf,mem_union_right _ pair.2⟩⟩
    exact isTransversal_mono subset_union_left hU.1 _ kb
  have h := (tau_le_card hit).trans (card_union_le _ _)
  rw [d.total,hU.2,hT.2] at h
  omega

end JSP621.Merge
