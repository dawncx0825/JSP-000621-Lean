module
public import JSP621.EssentialFive
public import JSP621.ThreeCharges

/-! Four lost links and three intact blocks. Match all three blocks
to distinct links, then use any position on the fourth. One of the
three blocks contributes just one prescribed point. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {N K : System α}
  {x : α} {Q : Finset (Occ α)} {c : System α → ℕ}

theorem match_positions {m : ℕ} (hm : 0 < m) (V : Finset α) (hq : Maximizing N K Q)
    (large : ∀ a ∈ Q, m ≤ (positions (N \ K) a.2).card)
    (small : ∀ e ∈ N \ K, (e ∩ V).card ≤ m) (subV : verts K ⊆ V) :
    ∃ f : Occ α → Finset α, Set.InjOn f Q ∧
      ∀ a ∈ Q, f a ∈ N \ K ∧ (f a ∩ a.2).Nonempty := by
  let D := fun a : Occ α => positions (N \ K) a.2
  let E := fun a => (D a).image Sigma.fst
  have hall : ∀ W ⊆ Q, W.card ≤ ∑ _e ∈ W.biUnion E, 1 := by
    intro W hw
    have sub : W.biUnion D ⊆ (W.biUnion E).sigma (fun e => e ∩ V) := by
      intro p hp
      obtain ⟨a,ha,hp⟩ := mem_biUnion.mp hp
      exact mem_sigma.mpr ⟨mem_biUnion.mpr ⟨a,ha,mem_image_of_mem _ hp⟩,
        mem_inter.mpr ⟨(mem_inter.mp (mem_sigma.mp hp).2).1,
          subV ((hq.1.1 a (hw ha)).support (mem_inter.mp (mem_sigma.mp hp).2).2)⟩⟩
    have size : ∀ e ∈ W.biUnion E, (e ∩ V).card ≤ m := by
      intro e he
      obtain ⟨a,_,he⟩ := mem_biUnion.mp he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      exact small _ (mem_sigma.mp hp).1
    have ds : (W : Set (Occ α)).PairwiseDisjoint D :=
      disjoint_positions _ (hq.1.2.subset (coe_subset.mpr hw))
    have lt := card_le_card sub
    rw [card_biUnion ds,card_sigma] at lt
    have n : (∑ _a ∈ W, m) ≤ ∑ _e ∈ W.biUnion E, m :=
      (sum_le_sum (fun a ha => large a (hw ha))).trans (lt.trans (sum_le_sum size))
    rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul] at n
    have := Nat.le_of_mul_le_mul_right n hm
    rw [sum_const,smul_eq_mul]
    omega
  obtain ⟨g,inj,hg⟩ := hall_capacity_slots E (fun _ => 1) hall
  let f := fun a => if h : a ∈ Q then (g ⟨a,h⟩).1 else ∅
  refine ⟨f,?_,?_⟩
  · intro a ha b hb ab
    have ha' : a ∈ Q := ha
    have hb' : b ∈ Q := hb
    simp only [f,dite_eq_left ha',dite_eq_left hb'] at ab
    have u := (hg ⟨a,ha⟩).2
    have v := (hg ⟨b,hb⟩).2
    have eq : g ⟨a,ha⟩ = g ⟨b,hb⟩ := Sigma.ext ab (heq_of_eq (by omega))
    exact congrArg Subtype.val (inj eq)
  intro a ha
  have mem : f a ∈ E a := by simpa [f,ha] using (hg ⟨a,ha⟩).1
  obtain ⟨p,hp,eq⟩ := mem_image.mp mem
  rw [← eq]
  exact ⟨(mem_sigma.mp hp).1,p.2,(mem_sigma.mp hp).2⟩

private theorem FullPositions.match_links (u : FullPositions N K Q) (lin : IsL3 N) :
    ∃ f : Occ α → Finset α, Set.InjOn f Q ∧
      ∀ a ∈ Q, f a ∈ N \ K ∧ (f a ∩ a.2).Nonempty :=
  match_positions (m := 3) (by decide) (verts K) u.best (fun _ ha => (u.card _ ha).ge)
    (fun e he => card_le_card inter_subset_left |>.trans (lin.card3 e (mem_sdiff.mp he).1).le)
    (Subset.refl _)

theorem TiedCut.boundary (d : TiedCut N x K c) (h : EssentialHost N x)
    (hx : x ∈ verts N) : HasThreeBoundary K := by
  have kn := (h.adm.mono d.sub).edges_nonempty
  obtain ⟨eq,v,cnt⟩ := d.single h hx
  have hk : K ∈ comps K := by rw [eq];simp
  obtain ⟨Q,u,st⟩ := d.packing h hk (by omega)
  have q3 : Q.card = 3 := by have := u.count;omega
  obtain ⟨f,inj,hf⟩ := u.match_links h.lin
  have sub : Q.image f ⊆ N \ K := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact (hf _ ha).1
  have sz := card_sdiff_add_card_eq_card sub
  rw [card_image_of_injOn inj,q3,cnt] at sz
  obtain ⟨e,he⟩ := card_eq_one.mp (show ((N \ K) \ Q.image f).card = 1 by omega)
  have em : e ∈ N \ K := (mem_sdiff.mp (show e ∈ (N \ K) \ Q.image f by rw [he];simp)).1
  have en : (e \ {x}).Nonempty := by
    apply sdiff_nonempty.mpr
    intro sub
    have := card_le_card sub
    rw [h.lin.card3 _ (mem_sdiff.mp em).1,card_singleton] at this
    omega
  obtain ⟨z,hz⟩ := en
  obtain ⟨ze,zx⟩ := mem_sdiff.mp hz
  have zk : z ∈ verts K := by
    by_contra no
    exact zx (d.lost ▸ mem_sdiff.mpr ⟨mem_verts_of_mem (mem_sdiff.mp em).1 ze,no⟩)
  have ip : (⟨e,z⟩ : Position α) ∈ incidences N K := mem_sigma.mpr ⟨em,mem_inter.mpr ⟨ze,zk⟩⟩
  rw [← u.cover] at ip
  obtain ⟨l,hl,hz⟩ := mem_biUnion.mp ip
  have zl : z ∈ l.2 := (mem_inter.mp (mem_sigma.mp hz).2).2
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (Q.erase l).card by rw [card_erase_of_mem hl,q3];decide)
  obtain ⟨bl,hb⟩ := mem_erase.mp hb
  have vb := st.hp.1.1 _ hb
  have full := u.full _ hb
  by_cases ck : Critical (del K b.2)
  · obtain ⟨a,r,ar,erase⟩ := card_eq_two.mp (show (Q.erase b).card = 2 by
      rw [card_erase_of_mem hb,q3])
    have ha : a ∈ Q.erase b := by rw [erase];simp
    have hr : r ∈ Q.erase b := by rw [erase];simp
    have lo : l ∈ Q.erase b := mem_erase.mpr ⟨bl.symm,hl⟩
    obtain ⟨t,ht⟩ := (hf _ hb).2
    obtain ⟨y,hy⟩ := (hf _ (mem_of_mem_erase ha)).2
    obtain ⟨w,hw⟩ := (hf _ (mem_of_mem_erase hr)).2
    obtain ⟨U,hU,hit⟩ := st.four_intact st.pairs st.pairs_zero u.gap2 ck st.hp.1 u.full
      hb (mem_inter.mp ht).2 ha hr lo (fun h => ar h.1) (mem_inter.mp hy).2 (mem_inter.mp hw).2 zl
    have all : IsTransversal N U := by
      intro i hi
      by_cases ik : i ∈ K
      · exact hU.1 _ ik
      by_cases im : i ∈ Q.image f
      · obtain ⟨c,hc,rfl⟩ := mem_image.mp im
        by_cases bc : c = b
        · subst c
          exact ⟨t,mem_inter.mpr ⟨(mem_inter.mp ht).1,hit (by simp)⟩⟩
        have hm := mem_erase.mpr ⟨bc,hc⟩
        rw [erase,mem_insert,mem_singleton] at hm
        rcases hm with rfl|rfl
        · exact ⟨y,mem_inter.mpr ⟨(mem_inter.mp hy).1,hit (by simp)⟩⟩
        exact ⟨w,mem_inter.mpr ⟨(mem_inter.mp hw).1,hit (by simp)⟩⟩
      have hm := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,ik⟩,im⟩
      rw [he,mem_singleton] at hm
      exact ⟨z,mem_inter.mpr ⟨hm.symm ▸ ze,hit (by simp)⟩⟩
    have := tau_le_card all
    rw [d.drop,hU.2] at this
    omega
  exact st.descend st.pairs st.pairs_zero u.gap2 vb (by omega) (fun _ => ck)


theorem EssentialHost.reduction (h : EssentialHost N x) (hx : x ∈ verts N)
    (dx : deg N x = 3) (none : ¬ HasThreeBoundary (del N {x}))
    (hk : K ⊆ del N {x}) (tk : tau K = tau (del N {x})) (ck : Critical K) :
    K = del N {x} := by
  obtain ⟨c,d⟩ := h.cut hx dx.ge hk tk ck
  by_contra ne
  obtain ⟨B,s,b⟩ := (d.tied h hx dx ne).boundary h hx
  exact none ⟨B,s.trans hk,b⟩

theorem EssentialHost.clean_of_no_boundary (h : EssentialHost N x) (hx : x ∈ verts N)
    (dx : deg N x = 3) (none : ¬ HasThreeBoundary (del N {x})) :
    Critical (del N {x}) ∧ value unitCost (del N {x}) = 2 ∧
    verts N \ verts (del N {x}) = {x} ∧ (incidences N (del N {x})).card = 6 ∧
    ∃ c, BareCut N x (del N {x}) c ∧ (∑ C ∈ comps (del N {x}), c C) ≤ 2 := by
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical h.adm.edges_nonempty
  have eq := h.reduction hx dx none hk tk ck
  subst K
  obtain ⟨c,d⟩ := h.cut hx dx.ge hk tk ck
  have pos := d.pos
  have bal := d.bal
  have cap := d.cap
  have zero : (del N {x} \ del N {x}).card = 0 := by simp
  rw [zero,dx] at pos bal cap
  have ne : (comps (del N {x})).Nonempty := by
    by_contra! em
    have hs := value_sum unitCost h.adm.edges_nonempty
    rw [em,sum_empty] at hs
    omega
  have lo := sum_le_sum (s:=comps (del N {x})) (f:=fun _ => 1) (g:=c)
    (fun C hc => by have := (d.sharp C hc).1;omega)
  rw [sum_const,smul_eq_mul] at lo
  have := ne.card_pos
  exact ⟨ck,by omega,d.lost,by omega,c,⟨d.sub,ck,d.drop,d.lost,d.sharp,d.pos,
    Or.inr (Or.inr ⟨dx,rfl,(by simpa using this : 1 ≤ (comps (del N {x})).card * 1).trans lo,by omega,by omega⟩)⟩,by omega⟩

end JSP621.Score
