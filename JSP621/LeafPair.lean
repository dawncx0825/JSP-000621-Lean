module
public import JSP621.RawPairs

/-! The leaf branch of the first ordinary failure. Removing a leaf and
an incompatible nonleaf costs one. Equality with three lost edges leaves
a unique component of value three, with no free incidence. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K : System α} {t x y : α} {e : Finset α}

theorem FirstQ.leaf_budget (h : FirstQ H) (z : Blank H) (eq : value unitCost H = 2)
    (ht : t ∈ verts H) (hx : x ∈ verts H) (nt : t ≠ x)
    (dt : deg H t = 1) (dx : 2 ≤ deg H x) (inc : Incomp H t x)
    (hk : K ⊆ del H {t,x}) (tk : tau K = tau (del H {t,x})) (ck : Critical K) :
    deg H x = 2 ∧ (H \ K).card ≤ 3 ∧ verts H \ verts K = {t,x} ∧
    Connected K ∧ ((H \ K).card = 3 → ¬ Free H K) ∧
    value unitCost K = 2 * ((H \ K).card : ℤ) - 3 := by
  obtain ⟨P,hp⟩ := exists_maximizing H H
  have htau := incomp_del_le h.cl.1 nt inc
  have sv := insert_subset ht (singleton_subset_iff.mpr hx)
  have s : K ⊂ H := lt_of_le_of_lt hk (del_ssubset sv (insert_nonempty _ _))
  obtain ⟨c,hc,cap,sum,tie⟩ := (h.step hp).sharp_sum (h.three_contacts z) s ck
  have sub := (removed_subset sv).trans (sdiff_subset_sdiff (Subset.refl _) (verts_mono hk))
  have hh := card_le_card sub
  have hd := sum_le_sum_of_subset (f := deg H) sub
  rw [card_pair nt] at hh
  rw [sum_pair nt] at hd
  have hl := lost_budget h.cl.1 s.1
  have hm := card_sdiff_add_card_eq_card s.1
  have hv := card_sdiff_add_card_eq_card (verts_mono s.1)
  have hm' : K ⊆ del H {x} := by
    intro d hd
    obtain ⟨he,dis⟩ := mem_filter.mp (hk hd)
    exact mem_filter.mpr ⟨he,dis.mono_right (subset_insert _ _)⟩
  have lower := card_le_card hm'
  have deg := card_eq_card_del_add_deg H x
  have strict := h.cr
  obtain ⟨f,hf,hxf⟩ := in_verts_iff.mp hx
  have lf : K ⊆ H.erase f := fun d he => mem_erase.mpr ⟨fun ed =>
    disjoint_left.mp (mem_filter.mp (hm' he)).2 (ed.symm ▸ hxf) (mem_singleton_self _),s.1 he⟩
  have lt := (tau_mono (h.cl.1.mono (erase_subset f H)).edges_nonempty lf).trans_lt (strict f hf)
  have val := ordinary_value K
  rw [ordinary_value] at eq
  have kn := (h.cl.1.mono s.1).edges_nonempty
  have kpos : 1 ≤ value unitCost K := by omega
  have ne : K.Nonempty := by
    by_contra! empty
    simp [empty,value,tau_empty,verts] at kpos
  have lo := one_le_ncomp kn ne
  rw [ncomp_eq_card_comps] at lo
  have cnt : (comps K).card ≤ ∑ C ∈ comps K, c C := by
    simpa using sum_le_sum (s := comps K) (f := fun _ => 1) (g := c)
      (fun C hm => show 1 ≤ c C by have := (hc C hm).1; omega)
  have sat : (H \ K).card = 3 →
      (comps K).card = 1 ∧ ∀ C ∈ comps K, Free H C → value unitCost C = 2 := by
    intro he
    have all := tie (by omega)
    have c2 := sum_congr (s₁ := comps K) (s₂ := comps K) (f := c) (g := fun _ => 2)
      rfl (fun C hC => (all C hC).1)
    rw [sum_const,smul_eq_mul] at c2
    have htwo : (∑ C ∈ comps K, c C) = (comps K).card * 2 := c2
    exact ⟨by omega,fun C hC => (all C hC).2⟩
  have one : (comps K).card = 1 := by
    by_cases he : (H \ K).card = 3
    · exact (sat he).1
    omega
  obtain ⟨C,hC⟩ := card_eq_one.mp one
  have ek := biUnion_comps kn
  rw [hC,singleton_biUnion] at ek
  change C = K at ek
  subst C
  have mk : K ∈ comps K := by rw [hC];simp
  refine ⟨by omega,by omega,(eq_of_subset_of_card_le sub ?_).symm,
    component_connected kn mk,?_,by omega⟩
  · rw [card_pair nt];omega
  intro he free
  have := (sat he).2 K mk free
  omega

theorem FirstQ.leaf_neighbor (h : FirstQ H) (z : Blank H) (eq : value unitCost H = 2)
    (he : e ∈ H) (ht : t ∈ e) (dt : deg H t = 1) (hx : x ∈ e) (ne : t ≠ x) :
    deg H x = 2 := by
  have hv := mem_verts_of_mem he hx
  have dx : 2 ≤ deg H x := by
    by_contra! low
    have := one_le_deg hv
    have sing := (h.cr.cutFree h.cl.1.edges_nonempty h.co).double_leaf h.cl.1 he ht hx
      ne dt (by omega)
    have size := h.cl.1.1.card3 e he
    rw [ordinary_value,sing,tau_singleton size,verts_singleton,size,card_singleton] at eq
    omega
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical (h.cl.1.mono (del_subset H {t,x})).edges_nonempty
  exact (h.leaf_budget z eq (mem_verts_of_mem he ht) hv ne dt dx
    (leaf_incomp dt he ht hx ne) hk tk ck).1

/-- The original arm is the only possible further loss when removing
a leaf and any incompatible nonleaf. -/
theorem FirstQ.leaf_delete (h : FirstQ H) (z : Blank H) (eq : value unitCost H = 2)
    (he : e ∈ H) (ht : t ∈ e) (dt : deg H t = 1)
    (hx : x ∈ verts H) (dx : 2 ≤ deg H x) (inc : Incomp H t x) :
    x ∈ e ∧ deg H x = 2 ∧ Critical (del H {x}) ∧ Connected (del H {x}) ∧
      verts H \ verts (del H {x}) = {t,x} ∧ value unitCost (del H {x}) = 1 := by
  have nt : t ≠ x := by rintro rfl;omega
  have vt := mem_verts_of_mem he ht
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical (h.cl.1.mono (del_subset H {t,x})).edges_nonempty
  obtain ⟨d2,le,lost,conn,free,val⟩ := h.leaf_budget z eq vt hx nt dt dx inc hk tk ck
  have hs : K ⊆ H := hk.trans (del_subset _ _)
  have ne : e ∉ K := fun hm =>
    disjoint_left.mp (mem_filter.mp (hk hm)).2 ht (by simp)
  have hit : ∃ y ∈ e, y ≠ t ∧ y ≠ x := by
    by_contra! no
    have sub : e ⊆ {t,x} := by
      intro w hw
      by_cases ew : w = t
      · simp [ew]
      simp [no w hw ew]
    have := card_le_card sub
    rw [card_pair nt,h.cl.1.1.card3 _ he] at this
    omega
  obtain ⟨y,hy,ny,nx⟩ := hit
  have dy := h.leaf_neighbor z eq he ht dt hy ny.symm
  have yk : y ∈ verts K := by
    by_contra hn
    have hmem := mem_sdiff.mpr ⟨mem_verts_of_mem he hy,hn⟩
    rw [lost] at hmem
    simp [ny,nx] at hmem
  have ks : K ⊆ H.erase e := fun _ hm => mem_erase.mpr ⟨fun he' => ne (he' ▸ hm),hs hm⟩
  have low : deg K y < 2 := by
    have := E757.deg_mono ks y
    have := E757.deg_erase_add_one he hy
    omega
  have fr : Free H K := ⟨⟨e,y⟩,mem_sigma.mpr
    ⟨mem_sdiff.mpr ⟨he,ne⟩,mem_inter.mpr ⟨hy,yk⟩⟩,
    fun _ ha hm => low.not_ge (ha.degree hm)⟩
  have lt : (H \ K).card ≠ 3 := fun hl => free hl fr
  have ku : K ⊆ del H {x} := by
    intro d hd
    obtain ⟨hd,dis⟩ := mem_filter.mp (hk hd)
    exact mem_filter.mpr ⟨hd,dis.mono_right (subset_insert _ _)⟩
  have := card_sdiff_add_card_eq_card hs
  have := card_eq_card_del_add_deg H x
  have := card_le_card ku
  have ke := eq_of_subset_of_card_le ku (by omega)
  have xe : x ∈ e := by
    by_contra n
    apply ne
    rw [ke]
    exact mem_del_of_not_mem he n
  rw [← ke]
  exact ⟨xe,d2,ck,conn,lost,by omega⟩

theorem FirstQ.leaf_outside (h : FirstQ H) (z : Blank H) (eq : value unitCost H = 2)
    (he : e ∈ H) (ht : t ∈ e) (dt : deg H t = 1)
    (hx : x ∈ verts H \ e) (dx : 2 ≤ deg H x) :
    CanPrescribe H {t,x} := by
  by_contra no
  have hi : Incomp H t x := fun T ht hm =>
    no ⟨T,ht,insert_subset hm.1 (singleton_subset_iff.mpr hm.2)⟩
  exact (mem_sdiff.mp hx).2 (h.leaf_delete z eq he ht dt (mem_sdiff.mp hx).1 dx hi).1

end JSP621.Score
