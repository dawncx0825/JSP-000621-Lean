module
public import JSP621.MixSum
public import JSP621.MixContact

/-! A mixed pair with a defect. Replace the unique exterior edge of
the first block by deleting its contact and adding the unchosen end
of the intact second block. Count all edges through the chosen end
among the lost ordinary edges. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K L M G : System α} {a b : Occ α}
  {P Q : Finset (Occ α)} {D : Occ α → Finset (Position α)} {f T : Finset α}
  {x w u : α}

private theorem mix_loss (ha : InA G) (av : Available G x) (nx : x ∉ verts L)
    (hl : L ⊆ insert T (del G {x})) (cost : tau G ≤ tau L) :
    T ∈ L ∧ 1 ≤ (G \ L).card ∧
      (positions (G \ L) (verts L)).card + 1 ≤ 3 * (G \ L).card := by
  obtain ⟨U,hU,hx⟩ := av
  have smaller : tau (del G {x}) < tau G := by
    have hit : IsTransversal (del G {x}) (U.erase x) := by
      intro e he
      obtain ⟨he,nd⟩ := mem_filter.mp he
      obtain ⟨y,hy⟩ := hU.1 _ he
      obtain ⟨ye,yu⟩ := mem_inter.mp hy
      exact ⟨y,mem_inter.mpr ⟨ye,mem_erase.mpr
        ⟨fun eq => disjoint_singleton_right.mp nd (eq ▸ ye),yu⟩⟩⟩
    exact (tau_le_card hit).trans_lt ((card_erase_lt_of_mem hx).trans_eq hU.2)
  have tl : T ∈ L := by
    by_contra nt
    obtain ⟨R,hR,-⟩ := exists_tauSet (ha.mono (del_subset G {x})).edges_nonempty
    have ht : IsTransversal L R := fun e he => hR.1 e ((mem_insert.mp (hl he)).resolve_left
      (fun h => nt (h ▸ he)))
    exact smaller.not_ge (cost.trans ((tau_le_card ht).trans hR.2.le))
  have xv : x ∈ verts G := by
    by_contra hn
    have eq : del G {x} = G := Subset.antisymm (del_subset _ _) fun e he =>
      mem_filter.mpr ⟨he,disjoint_singleton_right.mpr (fun h => hn (mem_verts_of_mem he h))⟩
    exact smaller.ne (congrArg tau eq)
  obtain ⟨e,he,xe⟩ := in_verts_iff.mp xv
  have hm : e ∈ G \ L := mem_sdiff.mpr ⟨he,fun h => nx (mem_verts_of_mem h xe)⟩
  refine ⟨tl,card_pos.mpr ⟨e,hm⟩,?_⟩
  let p : Position α := ⟨e,x⟩
  have np : p ∉ positions (G \ L) (verts L) := fun h => nx (mem_inter.mp (mem_sigma.mp h).2).2
  have sub : insert p (positions (G \ L) (verts L)) ⊆ (G \ L).sigma id := by
    refine insert_subset (mem_sigma.mpr ⟨hm,xe⟩) ?_
    intro i hi
    exact mem_sigma.mpr ⟨(mem_sigma.mp hi).1,(mem_inter.mp (mem_sigma.mp hi).2).1⟩
  have h := card_le_card sub
  rw [card_insert_of_notMem np,card_sigma,sum_congr rfl
    (show ∀ e ∈ G \ L, (id e).card = 3 from fun _ he => ha.1.card3 _ (mem_sdiff.mp he).1),
    sum_const,smul_eq_mul,mul_comm] at h
  exact h

private theorem MixedEnds.replace_degree (m : MixedEnds H K a b f P Q D)
    (d : Defect H H a f u) (out : w ∉ f) (pair : verts b.1 \ b.2 = {x,w})
    (nx : x ∉ verts L) (da : Disjoint (verts L) a.2) (db : Disjoint (verts L) b.2) :
    ∀ z ∈ verts L, deg (H \ del K b.2) z ≤ deg ({insert w (f.erase u)} : System α) z := by
  have vb := m.h.chosen.1.1 _ m.hb
  intro z hz
  have nza := disjoint_left.mp da hz
  have nzb := disjoint_left.mp db hz
  have nzu : z ≠ u := fun h => nza (h ▸ d.inside)
  have nze : z ≠ x := fun h => nx (h ▸ hz)
  have alt : ∀ e ∈ H \ del K b.2, z ∈ e → e = f ∨ (e ∈ b.1 ∧ z = w) := by
    intro e he hze
    obtain ⟨he,ne⟩ := mem_sdiff.mp he
    by_cases ek : e ∈ K
    · have eb := (vb.intact_iff m.full ek).mpr (fun h => ne (mem_filter.mpr ⟨ek,h⟩))
      have h : z ∈ verts b.1 \ b.2 := mem_sdiff.mpr ⟨mem_verts_of_mem eb hze,nzb⟩
      rw [pair] at h
      exact Or.inr ⟨eb,mem_singleton.mp ((mem_insert.mp h).resolve_left nze)⟩
    have hh : e ∈ H \ K := mem_sdiff.mpr ⟨he,ek⟩
    rw [m.split] at hh
    exact Or.inl ((mem_insert.mp hh).resolve_right (fun ea => nzb
      (m.ends_inside (mem_sdiff.mpr ⟨mem_verts_of_mem ea hze,nza⟩))))
  by_cases eq : z = w
  · have sub : (H \ del K b.2).filter (z ∈ ·) ⊆ b.1.filter (z ∈ ·) := by
      intro e he
      obtain ⟨he,hze⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨((alt e he hze).resolve_left (fun h => out (h ▸ eq ▸ hze))).1,hze⟩
    have endz : z ∈ verts b.1 \ b.2 := by rw [pair,eq];simp
    exact (card_le_card sub).trans ((vb.end_one endz).trans (one_le_deg
      (mem_verts_of_mem (mem_singleton_self _) (mem_insert.mpr (Or.inl eq)))))
  unfold deg
  have small : (H \ del K b.2).filter (z ∈ ·) ⊆ {f} := by
    intro e he
    obtain ⟨he,hze⟩ := mem_filter.mp he
    exact mem_singleton.mpr ((alt e he hze).resolve_right (fun h => eq h.2))
  by_cases hzF : z ∈ f
  · have hm : z ∈ insert w (f.erase u) := mem_insert_of_mem (mem_erase.mpr ⟨nzu,hzF⟩)
    apply (card_le_card small).trans
    rw [card_singleton]
    exact card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_singleton_self _,hm⟩⟩
  have zero : (H \ del K b.2).filter (z ∈ ·) = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun e he => hzF ((mem_singleton.mp (small he)) ▸ (mem_filter.mp he).2)
  rw [zero,card_empty]
  exact Nat.zero_le _

theorem MixedEnds.witness_of_special (m : MixedEnds H K a b f P Q D) (hg : ClassQ H)
    (hx : x ∈ verts b.1 \ b.2) (d : Defect H H a f u) (out : w ∉ f)
    (pair : verts b.1 \ b.2 = {x,w}) (xf : x ∉ f)
    (cl : InA (insert (insert w (f.erase u)) (del (del K b.2) {x})) ∧
      QFree (insert (insert w (f.erase u)) (del (del K b.2) {x})))
    (cost : tau H ≤ tau (insert (insert w (f.erase u)) (del (del K b.2) {x})) + 6)
    (av : Available (del K b.2) x)
    (special : ∀ L ⊆ insert (insert w (f.erase u)) (del (del K b.2) {x}),
      insert w (f.erase u) ∈ L → Critical L → Connected L → size L + 5 < size H →
      ∃ Q, Family (del K b.2) L Q ∧ (gap L Q ≤ 4 ∨ gap L Q ≤ 6 ∧ Q = ∅)) : False := by
  let T := insert w (f.erase u)
  let G := del K b.2
  let R := insert T (del G {x})
  have va := m.h.valid
  have vb := m.h.chosen.1.1 _ m.hb
  have vB := vb.mono m.h.cut.strict.1
  have hf := (mem_sdiff.mp m.extra).1
  have nt : T ∉ H := by
    intro ht
    have ne : T ≠ f := fun h => out (h ▸ (show w ∈ T from mem_insert_self _ _))
    have sub : f.erase u ⊆ T ∩ f := subset_inter (subset_insert _ _) (erase_subset _ _)
    have h := (card_le_card sub).trans (hg.1.1.linear _ ht _ hf ne)
    rw [card_erase_of_mem d.hit,hg.1.1.card3 _ hf] at h
    omega
  have gh : G ⊆ H := (del_subset _ _).trans m.h.cut.strict.1
  have xw : w ≠ x := by
    intro h
    have hh := vB.end_count
    rw [pair,h] at hh
    simp at hh
  have hw : w ∈ verts b.1 \ b.2 := by rw [pair];simp
  have hxk := verts_mono vb.2.1 (mem_sdiff.mp hx).1
  have hwk := verts_mono vb.2.1 (mem_sdiff.mp hw).1
  rw [m.h.cut.verts_eq] at hxk hwk
  have nx : x ∉ a.2 ∪ b.2 :=
    fun h => (mem_union.mp h).elim (mem_sdiff.mp hxk).2 (mem_sdiff.mp hx).2
  let X := insert x (a.2 ∪ b.2)
  have sv : X ⊆ verts H :=
    insert_subset (mem_sdiff.mp hxk).1 (union_subset va.support vB.support)
  have sx : X.card = 15 := by
    unfold X
    rw [card_insert_of_notMem nx,card_union_of_disjoint m.separate,va.seven,vB.seven]
  have rt : T ⊆ verts H \ X := by
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact mem_sdiff.mpr ⟨(mem_sdiff.mp hwk).1,fun h =>
        (mem_union.mp ((mem_insert.mp h).resolve_left xw)).elim
          (mem_sdiff.mp hwk).2 (mem_sdiff.mp hw).2⟩
    obtain ⟨ne,hz⟩ := mem_erase.mp h
    exact mem_sdiff.mpr ⟨mem_verts_of_mem hf hz,fun h =>
      (mem_union.mp ((mem_insert.mp h).resolve_left (fun e => xf (e ▸ hz)))).elim
        (fun hm => ne (d.unique d.extra hz hm).2) (disjoint_left.mp m.avoids hz)⟩
  obtain ⟨L,hl,ht,cr⟩ := reduce_critical cl.1.edges_nonempty
  change L ⊆ R at hl
  have vs : verts L ⊆ verts H \ X := by
    intro z hz
    obtain ⟨e,he,hz⟩ := in_verts_iff.mp hz
    rcases mem_insert.mp (hl he) with rfl|hm
    · exact rt hz
    obtain ⟨he,hd⟩ := mem_filter.mp hm
    obtain ⟨he,hb⟩ := mem_filter.mp he
    obtain ⟨he,ha⟩ := mem_filter.mp (m.h.sub he)
    exact mem_sdiff.mpr ⟨mem_verts_of_mem he hz,fun h =>
      (mem_union.mp ((mem_insert.mp h).resolve_left (fun e => disjoint_singleton_right.mp hd
        (e ▸ hz)))).elim (disjoint_left.mp ha hz) (disjoint_left.mp hb hz)⟩
  have hv : (verts L).card + 15 ≤ (verts H).card := by
    have := card_le_card vs
    have := card_sdiff_add_card_eq_card sv
    omega
  have dis : Disjoint (verts L) X := disjoint_left.mpr fun _ hz => (mem_sdiff.mp (vs hz)).2
  obtain ⟨nxL,hdis⟩ := disjoint_insert_right.mp dis
  obtain ⟨da,db⟩ := disjoint_union_right.mp hdis
  have tk : tau H ≤ tau L + 6 := by rw [ht];exact cost
  have tg : tau G ≤ tau L := by
    rw [m.cost] at tk
    exact Nat.le_of_add_le_add_right tk
  obtain ⟨tl,lost,bound⟩ := mix_loss (hg.1.mono gh) av nxL hl tg
  have sl : L ⊆ insert T G := hl.trans (insert_subset_insert T (del_subset _ _))
  have eg : H.card = G.card + 13 := by
    have ek : K \ G = b.1 := by
      ext e
      constructor
      · intro he
        obtain ⟨h,n⟩ := mem_sdiff.mp he
        exact (vb.intact_iff m.full h).mpr (fun hd => n (mem_filter.mpr ⟨h,hd⟩))
      intro h
      have he := vb.2.1 h
      exact mem_sdiff.mpr ⟨he,fun hg => (vb.intact_iff m.full he).mp h (mem_filter.mp hg).2⟩
    have e1 := card_sdiff_add_card_eq_card m.h.cut.strict.1
    rw [m.split,card_insert_of_notMem m.outside,va.six] at e1
    have e2 := card_sdiff_add_card_eq_card (show G ⊆ K from del_subset _ _)
    rw [ek,vb.six] at e2
    omega
  have el : L.card + (G \ L).card = G.card + 1 := by
    have diff : L \ G = {T} := by
      ext e
      simp only [mem_sdiff,mem_singleton]
      exact ⟨fun h => (mem_insert.mp (sl h.1)).resolve_right h.2,by
        rintro rfl
        exact ⟨tl,fun h => nt (gh h)⟩⟩
    have eq := card_sdiff_add_card_inter L G
    rw [diff,card_singleton,inter_comm] at eq
    have := card_sdiff_add_card_inter G L
    omega
  have smaller : size L + 5 < size H := by unfold size;omega
  have gain : 2 * value unitCost H + 4 * (G \ L).card ≤ 2 * value unitCost L := by
    rw [ordinary_value,ordinary_value]
    omega
  have data : MixLocal H G L a P T :=
    ⟨m.h.st,m.h.eq,va,d.one,(del_subset _ _).trans m.h.sub,sl,tl,nt,cr,
      cl.1.mono hl,da,gain,lost,bound,m.replace_degree d out pair nxL da db⟩
  apply data.impossible
  intro C hc tc
  have cs := (isClosedIn_of_mem_comps hc).1
  have kn := data.cl.edges_nonempty
  have sc := size_sub cs
  obtain ⟨Q,hq,bq⟩ := special C (cs.trans hl) tc
    (cr.component kn hc) (component_connected kn hc) (by omega)
  refine ⟨Q,hq,bq.imp_right ?_⟩
  rintro ⟨lo,emp⟩
  exact ⟨lo,emp,mix_contact av (m.end_available hw) nxL (mem_insert_self _ _) sl tg hc tc⟩

theorem MixedEnds.witness (m : MixedEnds H K a b f P Q D) (hg : ClassQ H)
    (hx : x ∈ verts b.1 \ b.2) (d : Defect H H a f u) (out : w ∉ f)
    (pair : verts b.1 \ b.2 = {x,w}) (xf : x ∉ f)
    (cl : ClassQ (insert (insert w (f.erase u)) (del (del K b.2) {x})))
    (cost : tau H ≤ tau (insert (insert w (f.erase u)) (del (del K b.2) {x})) + 6)
    (av : Available (del K b.2) x) (first : FirstQ M) (hs : H ⊆ M) : False := by
  apply m.witness_of_special hg hx d out pair xf ⟨cl.1,cl.2.2⟩ cost av
  intro C cs _ cc co sc
  have s : C ⊆ insert (insert w (f.erase u)) (del K b.2) :=
    cs.trans (insert_subset_insert _ (del_subset _ _))
  obtain ⟨Q,hq,bq⟩ := mix_special first hs (cl.sub cs) (by omega) cc co s
  exact ⟨Q,hq.1,Or.inl bq⟩

end JSP621.Score
