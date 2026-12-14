module
public import JSP621.TerminalLoad

/-! Every triple chosen from the exterior terminals violates at least
one defining condition of the ordinary hereditary class. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H G K C : System α} {x y t : α}
  {f l T : Finset α}

theorem Terminal.side (a : Terminal H G f l x y t) (h : FirstQ H) (z : Blank H)
    (ts : T ⊆ terminals f l x y) (n : T.card = 3) (tn : T ∉ G)
    (hk : K ⊆ insert T G) (tk : T ∈ K) (hc : C ∈ comps K) (nc : T ∉ C)
    (cc : Critical C) (co : Connected C) :
    ∃ c : ℕ, Slots H C c ∧ 2 * value unitCost C ≤ (c : ℤ) + (incidences G C).card := by
  have cg : C ⊆ G := fun _ hm =>
    (mem_insert.mp (hk ((isClosedIn_of_mem_comps hc).1 hm))).resolve_left (fun hh => nc (hh ▸ hm))
  have ch : C ⊂ H := ⟨cg.trans a.sub.2.2,fun rev =>
    disjoint_left.mp a.data.fresh (mem_verts_of_mem (cg (rev a.sub.1)) a.data.xf) (by simp)⟩
  obtain ⟨Q,hq,defp⟩ := h.pairs H h.cl le_rfl C ch cc co
  obtain ⟨c,cap,le⟩ := twin_piece unitCost (fun _ _ => le_rfl) h.co h.cl.1.edges_nonempty h.cr
    (fun _ hm => (h.cl.1.1.card3 _ hm).le) h.ih ch cc co hq defp
  rw [z Q ⟨fun _ hh => (hq.1.1 _ hh).mono ch.1,hq.1.2⟩] at le
  have hs := a.budget h.cl.1 ts n tn hk tk hc (Subset.refl _) (verts_mono cg)
  have he : (positions (H \ C) (verts C)).card + (positions C (verts C)).card = (positions H (verts C)).card := by unfold positions;rw [card_sigma,card_sigma,card_sigma,sum_sdiff ch.1]
  have sb : positions (G \ K) (verts C) ⊆ incidences G C := by
    intro i hi
    exact mem_sigma.mpr ⟨sdiff_subset_sdiff (Subset.refl _) (isClosedIn_of_mem_comps hc).1
      (mem_sigma.mp hi).1,(mem_sigma.mp hi).2⟩
  have := card_le_card sb
  unfold incidences at *
  exact ⟨c,cap,by omega⟩

theorem Terminal.upper (a : Terminal H G f l x y t) (h : FirstQ H) (z : Blank H)
    (ts : T ⊆ terminals f l x y) (n : T.card = 3) (tn : T ∉ G)
    (cl : ClassQ (insert T G)) (sm : size (insert T G) < size H)
    (hk : K ⊆ insert T G) (tk : T ∈ K) (ck : Critical K) :
    2 * value unitCost K ≤ 5 + 4 * ((G \ K).card : ℤ) := by
  have kn := (cl.1.mono hk).edges_nonempty
  obtain ⟨S,hs,ht⟩ := mem_biUnion.mp (show T ∈ (comps K).biUnion id by
    rw [biUnion_comps kn];exact tk)
  change T ∈ S at ht
  let L := (comps K).erase S
  have info : ∀ C ∈ L, C ∈ comps K ∧ T ∉ C ∧ C ⊂ H := by
    intro C hC
    obtain ⟨ne,hC⟩ := mem_erase.mp hC
    have nt : T ∉ C := fun hm => disjoint_left.mp (disjoint_of_comps kn hC hs ne) hm ht
    have cg : C ⊆ G := fun _ hm => (mem_insert.mp (hk ((isClosedIn_of_mem_comps hC).1 hm))).resolve_left
      (fun hh => nt (hh ▸ hm))
    exact ⟨hC,nt,cg.trans a.sub.2.2,fun rev =>
      disjoint_left.mp a.data.fresh (mem_verts_of_mem (cg (rev a.sub.1)) a.data.xf) (by simp)⟩
  choose! c hc using fun C (hC : C ∈ L) => a.side h z ts n tn hk tk (info C hC).1
    (info C hC).2.1 (ck.component kn (info C hC).1) (component_connected kn (info C hC).1)
  have slots : ∑ C ∈ L, c C ≤ (G \ K).card + 1 := by
    rcases L.eq_empty_or_nonempty with emp|ne
    · rw [emp,sum_empty];omega
    have b := strict_matching h.co h.cl.1.edges_nonempty h.cr L c ne
      (fun C hC => ⟨nonempty_of_mem_comps (info C hC).1,(info C hC).2.2⟩)
      (fun _ hm _ hn ne => disjoint_verts_of_comps (info _ hm).1 (info _ hn).1 ne)
      (fun C hC => (hc C hC).1.capacity)
    have sl : L.biUnion (links H) ⊆ insert f (insert l (G \ K)) := by
      intro e he
      obtain ⟨C,hC,hm⟩ := mem_biUnion.mp he
      obtain ⟨hh,nk⟩ := mem_sdiff.mp (surviving_links H K (mem_biUnion.mpr ⟨C,(info C hC).1,hm⟩))
      rw [a.shape,Leaf.swap,mem_insert,mem_insert,mem_insert] at hh
      rcases hh with rfl|rfl|rfl|hg
      · obtain ⟨w,hw⟩ := (mem_filter.mp hm).2
        have cg : C ⊆ G := fun _ hv =>
          (mem_insert.mp (hk ((isClosedIn_of_mem_comps (info C hC).1).1 hv))).resolve_left
            (fun hh => (info C hC).2.1 (hh ▸ hv))
        exact (disjoint_left.mp a.data.fresh (verts_mono cg (mem_inter.mp hw).2)
          (mem_inter.mp hw).1).elim
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_self _ _)
      exact mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨hg,nk⟩))
    have := card_le_card sl
    have := card_insert_le f (insert l (G \ K))
    have := card_insert_le l (G \ K)
    exact Nat.le_of_lt_succ (b.trans_le (by omega))
  have special : 2 * value unitCost S ≤ 4 + ((incidences G S).card : ℤ) := by
    have sk := (isClosedIn_of_mem_comps hs).1.trans hk
    have core := (ClassRestriction sk).mp
      (h.smaller _ cl sm S sk (ck.component kn hs) (component_connected kn hs))
    obtain ⟨P,hp⟩ := exists_maximizing S S
    rcases (core P hp).1 with bd|⟨v,_,_⟩
    · obtain ⟨Q,hq⟩ := exists_maximizing G S
      have := a.packing h.cl.1 (h.three_contacts z) ts n tn hk tk hs hq.1
      have := forget_amount (fun e he => (cl.1.1.card3 _ (sk he)).le) hp.1 hq
      have sub : S \ G ⊆ {T} := fun _ hm => mem_singleton.mpr
        ((mem_insert.mp (sk (mem_sdiff.mp hm).1)).resolve_right (mem_sdiff.mp hm).2)
      have := card_le_card sub
      rw [card_singleton] at this
      unfold excess at bd
      omega
    omega
  have hsum := sum_le_sum (s := L) (fun C hC => (hc C hC).2)
  rw [← mul_sum,sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum] at hsum
  have v : ∑ C ∈ L, value unitCost C + value unitCost S = value unitCost K :=
    (sum_erase_add _ _ hs).trans (value_sum _ kn)
  have pos := positions_bound G K
  rw [← sum_erase_add _ _ hs] at pos
  have total : (incidences G K).card ≤ 3 * (G \ K).card := by
    unfold incidences positions
    rw [card_sigma]
    have le : ∑ e ∈ G \ K, (e ∩ verts K).card ≤ ∑ _e ∈ G \ K, 3 :=
      sum_le_sum fun e he => (card_le_card inter_subset_left).trans
        (h.cl.1.1.card3 _ (a.sub.2.2 (mem_sdiff.mp he).1)).le
    simpa [mul_comm] using le
  unfold L at *
  omega

theorem Terminal.no_insert (a : Terminal H G f l x y t) (h : FirstQ H) (z : Blank H)
    (eq : value unitCost H = 2) (ts : T ⊆ terminals f l x y) (n : T.card = 3) :
    ¬ ClassQ (insert T G) := by
  intro cl
  obtain ⟨_,_,vg,s,_,_,un⟩ := a.exterior h.cl.1 eq
  have tn : T ∉ G := by
    intro hm
    obtain ⟨R,hr,_⟩ := exists_tauSet (h.cl.1.mono a.sub.2.2).edges_nonempty
    obtain ⟨w,hw⟩ := hr.1 _ hm
    exact un _ (ts (mem_inter.mp hw).1) ⟨R,hr,(mem_inter.mp hw).2⟩
  have vs : verts (insert T G) = verts G := by
    rw [verts_insert,union_eq_right.mpr (ts.trans s)]
  have inc : tau G < tau (insert T G) := by
    obtain ⟨R,hr,_⟩ := exists_tauSet cl.1.edges_nonempty
    obtain ⟨w,hw⟩ := hr.1 _ (mem_insert_self T G)
    have tr : IsTransversal G R := fun _ hm => hr.1 _ (mem_insert_of_mem hm)
    by_contra! le
    exact un _ (ts (mem_inter.mp hw).1) ⟨R,⟨tr,le_antisymm (hr.2.le.trans le)
      (tau_le_card tr)⟩,(mem_inter.mp hw).2⟩
  have sm : size (insert T G) < size H := by
    have := a.edge_count
    have := card_le_card (verts_mono a.sub.2.2)
    unfold size
    rw [vs,card_insert_of_notMem tn]
    omega
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical cl.1.edges_nonempty
  have keep : T ∈ K := by
    by_contra neg
    have sub : K ⊆ G := fun _ he =>
      (mem_insert.mp (hk he)).resolve_left (fun hh => neg (hh ▸ he))
    have := tau_mono (h.cl.1.mono a.sub.2.2).edges_nonempty sub
    omega
  have ub := a.upper h z ts n tn cl sm hk keep ck
  have low := mark_reduction_gain unitCost (fun _ _ => le_rfl) hk tk (subset_insert T G)
  rw [ordinary_value] at vg low
  rw [vs,card_insert_of_notMem tn] at low
  omega

end JSP621.Score
