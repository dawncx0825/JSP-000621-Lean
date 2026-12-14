module
public import JSP621.MergeCross

/-!
A smaller side at a second splitting point can be chosen to avoid the
first point. Because it meets every link of the second point, it meets
the original side, hence is contained in it by connectedness.
-/
@[expose] public section
namespace JSP621.Merge
open E757 PA757 Finset Score Packing
variable {α : Type*} [DecidableEq α] {B C H : System α} {z t : α}

theorem Stage.shrink (h : Stage H) (hb : B ∈ comps (del H {t}))
    (zb : z ∈ verts B) (b : Tip H z) :
    ∃ A ∈ comps (del H {z}), A ⊂ B := by
  obtain ⟨U,V,ne,eq,_⟩ := h.two b
  have hu : U ∈ comps (del H {z}) := by simp [eq]
  have hv : V ∈ comps (del H {z}) := by simp [eq]
  have ex : ∃ A ∈ comps (del H {z}), t ∉ verts A := by
    by_cases tu : t ∈ verts U
    · exact ⟨V,hv,disjoint_left.mp (disjoint_verts_of_comps hu hv ne) tu⟩
    exact ⟨U,hu,tu⟩
  obtain ⟨A,ha,ta⟩ := ex
  have sub : A ⊆ del H {t} := fun _ he =>
    mem_del_of_not_mem (comp_subset ha he) (fun te => ta (mem_verts_of_mem he te))
  obtain ⟨e,he,ze⟩ := in_verts_iff.mp zb
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (e ∩ verts A).card by
    rw [h.cross b _ ha _ (comp_subset hb he) ze]; decide)
  have co := component_connected (h.first.cl.1.mono (del_subset H {z})).edges_nonempty ha
  exact ⟨A,ha,connected_subset co (isClosedIn_of_mem_comps hb) sub
    (mem_verts_of_mem he (mem_inter.mp hx).1) (mem_inter.mp hx).2,
    fun s => x_not_mem_verts_comp ha (verts_mono s zb)⟩

theorem Stage.incidence (h : Stage H) (a : Tip H t) (hb : B ∈ comps (del H {t})) :
    (incidences H B).card = 3 := by
  have sub : H.filter (t ∈ ·) ⊆ H \ B := by
    intro e he
    exact mem_sdiff.mpr ⟨(mem_filter.mp he).1,fun eb => x_not_mem_of_mem_comp hb eb
      (mem_filter.mp he).2⟩
  have off : ∀ e ∈ (H \ B) \ H.filter (t ∈ ·), (e ∩ verts B).card = 0 := by
    intro e he
    obtain ⟨he,n⟩ := mem_sdiff.mp he
    have d : Disjoint e (verts B) := by
      by_contra meet
      exact n (mem_filter.mpr ⟨(mem_sdiff.mp he).1,
        (comp_or_x hb (mem_sdiff.mp he).1 meet).resolve_left (mem_sdiff.mp he).2⟩)
    rw [disjoint_iff_inter_eq_empty.mp d,card_empty]
  have on : ∀ e ∈ H.filter (t ∈ ·), (e ∩ verts B).card = 1 :=
    fun _ he => h.cross a _ hb _ (mem_filter.mp he).1 (mem_filter.mp he).2
  unfold incidences positions
  rw [card_sigma,← sum_sdiff sub,sum_eq_zero off,sum_congr rfl on,sum_const,smul_eq_mul,
    mul_one,zero_add]
  exact a.three

theorem Stage.degree_sum (h : Stage H) (a : Tip H t) (hb : B ∈ comps (del H {t})) :
    ∑ z ∈ verts B, deg H z = 3 * B.card + 3 := by
  have b := lost_budget h.first.cl.1 (comp_subset hb)
  rw [h.incidence a hb] at b
  have sum := sum_sdiff (f := deg H) (verts_mono (comp_subset hb))
  rw [sum_deg_eq h.first.cl.1.1] at sum
  have := card_sdiff_add_card_eq_card (comp_subset hb)
  omega

theorem Stage.plain (h : Stage H) (a : Tip H t) (hb : B ∈ comps (del H {t}))
    (stop : ∀ z ∈ verts B, ¬ Tip H z) : ∀ z ∈ verts B, deg H z = 2 := by
  classical
  have sub := comp_subset hb
  have co := component_connected (h.first.cl.1.mono (del_subset H {t})).edges_nonempty hb
  have low : ∃ y ∈ verts B, deg H y = 2 := by
    by_contra! no
    have all : ∀ z ∈ verts B, deg H z = 3 :=
      fun z hz => (h.bounds z (verts_mono sub hz)).resolve_left (no _ hz)
    have sum := h.degree_sum a hb
    rw [sum_congr rfl all,sum_const,smul_eq_mul] at sum
    have := sparse_count (h.first.cl.1.mono sub) (h.first.cl.sub sub).2.1 co.1
    omega
  intro z hz
  by_contra nz
  have dz := (h.bounds z (verts_mono sub hz)).resolve_left nz
  let A := B.filter (fun e => ∃ x ∈ e, deg H x = 3)
  have sa : A ⊆ B := filter_subset _ _
  obtain ⟨r,hr,zr⟩ := in_verts_iff.mp hz
  have na : A.Nonempty := ⟨r,mem_filter.mpr ⟨hr,z,zr,dz⟩⟩
  have ex : ∃ y ∈ verts A, deg H y = 2 := by
    obtain ⟨y,hy,dy⟩ := low
    obtain ⟨e,he,ye⟩ := in_verts_iff.mp hy
    by_cases hA : e ∈ A
    · exact ⟨y,mem_verts_of_mem hA ye,dy⟩
    have hit := co.2 A (B \ A) na ⟨e,mem_sdiff.mpr ⟨he,hA⟩⟩
      disjoint_sdiff_self_right (union_sdiff_of_subset sa)
    obtain ⟨x,hx⟩ := card_pos.mp hit
    obtain ⟨xa,xb⟩ := mem_inter.mp hx
    obtain ⟨f,hf,xf⟩ := in_verts_iff.mp xb
    exact ⟨x,xa,(h.bounds x (verts_mono (sa.trans sub) xa)).resolve_right
      (fun d => (mem_sdiff.mp hf).2 (mem_filter.mpr ⟨(mem_sdiff.mp hf).1,x,xf,d⟩))⟩
  obtain ⟨y,ya,dy⟩ := ex
  obtain ⟨e,he,ye⟩ := in_verts_iff.mp ya
  obtain ⟨he,x,xe,dx⟩ := mem_filter.mp he
  exact stop x (mem_verts_of_mem he xe) ⟨mem_verts_of_mem (sub he) xe,dx,
    e,sub he,xe,y,ye,by rintro rfl;omega,dy.le⟩

theorem Stage.cap (h : Stage H) :
    ∃ t, Tip H t ∧ ∃ e : Finset α, ({e} : System α) ∈ comps (del H {t}) ∧
      ∀ x ∈ e, deg H x = 2 := by
  classical
  have ex : ∃ n : ℕ, ∃ t, Tip H t ∧ ∃ B ∈ comps (del H {t}), B.card = n := by
    obtain ⟨t,ht,dt,lt⟩ := h.first.p3_select h.blank h.eq
    have a : Tip H t := ⟨ht,dt,lt⟩
    obtain ⟨A,_,_,eq,_⟩ := h.two a
    exact ⟨_,t,a,A,by simp [eq],rfl⟩
  obtain ⟨t,a,B,hb,eq⟩ := Nat.find_spec ex
  have low : ∀ x ∈ verts B, deg H x = 2 := by
    apply h.plain a hb
    intro z hz b
    obtain ⟨A,ha,s⟩ := h.shrink hb hz b
    exact (Nat.find_min' ex (show ∃ t, Tip H t ∧ ∃ B ∈ comps (del H {t}), B.card = A.card from
      ⟨z,b,A,ha,rfl⟩)).not_gt ((card_lt_card s).trans_eq eq)
  have one : B.card = 1 := by
    have sum := h.degree_sum a hb
    rw [sum_congr rfl low,sum_const,smul_eq_mul] at sum
    have co := component_connected (h.first.cl.1.mono (del_subset H {t})).edges_nonempty hb
    have ht := (h.critical a hb).twice_tau (h.first.cl.1.mono (comp_subset hb)).edges_nonempty co
    obtain ⟨_,_,_,pos⟩ := h.other a hb
    rw [ordinary_value] at pos
    have := co.1.card_pos
    omega
  obtain ⟨e,rfl⟩ := card_eq_one.mp one
  rw [verts_singleton] at low
  exact ⟨t,a,e,hb,low⟩

end JSP621.Merge
