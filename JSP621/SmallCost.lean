module
public import JSP621.Exception
@[expose] public section
namespace JSP621
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {C H : System α} {x y t : α} {f : Finset α}

/-- The only possible small obstructions, before using leaf information. -/
theorem small_expensive [Infinite α] (ha : InA H) (hs : Sparse H)
    (co : Connected H) (cr : Critical H) (sub : C ⊂ H)
    (c : Connected C) (r : Critical C) (neg : ¬ Affordable H C)
    (hn : (verts C).card ≤ 14) :
    (((verts C).card = 10 ∧ C.card = 7 ∧ tau C = 4) ∨
     ((verts C).card = 14 ∧ C.card = 12 ∧ tau C = 6)) ∧
    (∃ x ∈ verts C, deg C x = 1) ∧ (Score.incidences H C).card ≤ 3 := by
  have a := ha.mono sub.1
  have s := sparse_subset hs sub.1
  have cap := Score.one r a.edges_nonempty H
  have hpos := cap.strict co ha.edges_nonempty cr sub c.1
  have cost : 6 * (verts C).card + 6 * C.card + (Score.incidences H C).card + 2 <
      27 * tau C := lt_of_not_ge (fun le => neg ⟨1,cap.capacity,le⟩)
  have ht := sparse_inequality a s
  have hm := sparse_count a s c.1
  have h2 := r.twice_tau a.edges_nonempty c
  have ub : tau C ≤ 6 := by omega
  have cases : ((verts C).card = 10 ∧ C.card = 7 ∧ tau C = 4) ∨
     ((verts C).card = 14 ∧ C.card = 12 ∧ tau C = 6) := by
    interval_cases tau C <;> omega
  refine ⟨cases,?_,by omega⟩
  by_contra! none
  have p := tight_pairs a s (by omega) (fun x hx => by
    have := one_le_deg hx
    have := none x hx
    omega) r
  exact neg (p.account ha co cr sub c r (by omega)).2.1

theorem leaf_unique_edge (dt : deg C t = 1) (hf : f ∈ C) (ht : t ∈ f)
    {e : Finset α} (he : e ∈ C) (het : t ∈ e) : e = f :=
  card_le_one.mp (show (C.filter (t ∈ ·)).card ≤ 1 from dt.le)
    _ (mem_filter.mpr ⟨he,het⟩) _ (mem_filter.mpr ⟨hf,ht⟩)

/-- Every point outside the unique leaf edge is compatible with every
point of a tight critical system. -/
theorem outside_tab [Infinite α] (ha : InA C) (hs : Sparse C) (r : Critical C)
    (eq : 3 * (verts C).card + 2 * C.card = 11 * tau C)
    (dt : deg C t = 1) (uni : ∀ y, deg C y = 1 → y = t)
    (hf : f ∈ C) (ht : t ∈ f) (hx : x ∈ verts C \ f) (hy : y ∈ verts C) :
    CanPrescribe C {x,y} := by
  by_cases h : x = y
  · subst y
    obtain ⟨T,hT,hm⟩ := r.available ha.edges_nonempty hy
    exact ⟨T,hT,by simpa using hm⟩
  by_contra hh
  have hi : Incomp C x y := fun T hT hm =>
    hh ⟨T,hT,insert_subset hm.1 (singleton_subset_iff.mpr hm.2)⟩
  have hd := incomp_del_le ha h hi
  have hk := del_subset C {x,y}
  have h11 := sparse_inequality (ha.mono hk) (sparse_subset hs hk)
  obtain ⟨hx,hxf⟩ := mem_sdiff.mp hx
  have hn := card_verts_eq_del (show ({x,y} : Finset α) ⊆ verts C from
    insert_subset hx (singleton_subset_iff.mpr hy))
  rw [card_pair h] at hn
  have lim : (C \ del C {x,y}).card ≤ 2 := by rw [card_sdiff_of_subset hk]; omega
  have dx : 2 ≤ deg C x := by
    have hlow := one_le_deg hx
    by_contra! low
    exact hxf ((uni x (by omega)).symm ▸ ht)
  have hi' := common_edge_budget ha h
  have := one_le_deg hy
  obtain rfl := (uni y (by omega)).symm
  have sub : insert f (C.filter (x ∈ ·)) ⊆ C \ del C {x,t} := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact mem_sdiff.mpr ⟨hf,fun hd =>
        disjoint_left.mp (mem_filter.mp hd).2 ht (by simp)⟩
    exact mem_sdiff.mpr ⟨(mem_filter.mp he).1,fun hd =>
      disjoint_left.mp (mem_filter.mp hd).2 (mem_filter.mp he).2 (by simp)⟩
  have big := card_le_card sub
  rw [card_insert_of_notMem (by simp [hxf])] at big
  unfold deg at dx
  omega

/-- Two or more outside incidences must land off the tab. Otherwise,
erase seven vertices and use a minimum through the leaf and the
possible single contact, discarding the leaf on restoration. -/
theorem ten_contacts (ha : InA H) (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (sub : C ⊂ H) (n : (verts C).card = 10) (v : tau C = 4)
    (dt : deg C t = 1) (hf : f ∈ C) (ht : t ∈ f)
    (joint : ∀ x ∈ verts C \ f, CanPrescribe C {x,t}) :
    2 ≤ (Packing.positions (H \ C) (verts C \ f)).card := by
  let I := verts C \ f
  have hi : I ⊆ verts H := sdiff_subset.trans (verts_mono sub.1)
  have hs : f ⊆ verts C := fun _ h => mem_verts_of_mem hf h
  have hn : I.card = 7 := by
    unfold I
    rw [card_sdiff_of_subset hs, n, ha.1.card3 _ (sub.1 hf)]
  have sm := mini _ (del_ssubset hi (card_pos.mp (by omega)))
  have hv := card_verts_eq_del hi
  let P := Packing.positions (H \ C) I
  by_contra! low
  have small : P.card ≤ 1 := by exact Nat.le_of_lt_succ low
  obtain ⟨z,hz,all⟩ : ∃ z ∈ I, ∀ p ∈ P, p.2 = z := by
    rcases P.eq_empty_or_nonempty with he|⟨p,hp⟩
    · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < I.card by omega)
      exact ⟨z,hz,by simp [he]⟩
    exact ⟨p.2,(mem_inter.mp (mem_sigma.mp hp).2).2,fun q hq =>
      congrArg Sigma.snd (card_le_one.mp small _ hq _ hp)⟩
  obtain ⟨T,hT,hzt⟩ := joint z hz
  have hxt : z ≠ t := fun he => (mem_sdiff.mp hz).2 (he ▸ ht)
  have hcard : (T.erase t).card = 3 := by
    rw [card_erase_of_mem (hzt (by simp)),hT.2,v]
  obtain ⟨W,hW,_⟩ := exists_tauSet (ha.mono (del_subset H I)).edges_nonempty
  have tr : IsTransversal H (W ∪ T.erase t) := by
    intro e he
    by_cases dis : Disjoint e I
    · exact isTransversal_mono subset_union_left hW.1 e (mem_filter.mpr ⟨he,dis⟩)
    obtain ⟨u,hu,hui⟩ := not_disjoint_iff.mp dis
    by_cases hc : e ∈ C
    · obtain ⟨a,ha⟩ := hT.1 e hc
      obtain ⟨ha,haT⟩ := mem_inter.mp ha
      have hat : a ≠ t := by
        intro heq
        subst a
        exact (mem_sdiff.mp hui).2 ((leaf_unique_edge dt hf ht hc ha) ▸ hu)
      exact ⟨a,mem_inter.mpr ⟨ha,mem_union_right _ (mem_erase.mpr ⟨hat,haT⟩)⟩⟩
    have eq : u = z := all ⟨e,u⟩ (mem_sigma.mpr ⟨mem_sdiff.mpr ⟨he,hc⟩,mem_inter.mpr ⟨hu,hui⟩⟩)
    subst u
    exact ⟨z,mem_inter.mpr ⟨hu,mem_union_right _ (mem_erase.mpr ⟨hxt,hzt (by simp)⟩)⟩⟩
  have := (tau_le_card tr).trans (card_union_le _ _)
  have := hW.2
  omega
end JSP621

namespace JSP621
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {C H : System α}

theorem ten_affordable [Infinite α] (ha : InA H) (hs : Sparse H)
    (bad : 4 * (verts H).card < 9 * tau H)
    (mini : ∀ K ⊂ H, 9 * tau K ≤ 4 * (verts K).card)
    (co : Connected H) (cr : Critical H) (sub : C ⊂ H) (c : Connected C) (r : Critical C)
    (hn : (verts C).card = 10) (unique : ∀ t, deg C t = 1 → ∀ x, deg C x = 1 → x = t) :
    Affordable H C := by
  by_contra hn'
  obtain ⟨cases,⟨t,ht,dt⟩,hi⟩ := small_expensive ha hs co cr sub c r hn' (by omega)
  obtain ⟨f,hf,tf⟩ := in_verts_iff.mp ht
  have a := ha.mono sub.1
  have joint {x y : α} := outside_tab (x := x) (y := y) a (sparse_subset hs sub.1) r (by omega) dt (unique t dt) hf tf
  have count := ten_contacts ha bad mini sub hn (by omega) dt hf tf
    (fun _ hx => joint hx ht)
  let A := Packing.positions (H \ C) (verts C \ f)
  have subA : A ⊆ Score.incidences H C := Packing.positions_subset _ sdiff_subset
  have eq := card_sdiff_add_card_eq_card subA
  have small : (Score.incidences H C \ A).card ≤ 1 := by
    change 2 ≤ A.card at count
    omega
  have two := Score.two_of_almost (Score.one r a.edges_nonempty H) small
    (fun p hp _ hy => joint (mem_inter.mp (mem_sigma.mp hp).2).2 hy)
  have strict := two.strict co ha.edges_nonempty cr sub c.1
  apply hn'
  refine ⟨2,two.capacity,?_⟩
  unfold Score.incidences at strict
  omega

end JSP621
