module
public import JSP621.TerminalInsert

/-!
Insertion of an ordinary terminal triple, Liu §8.2. One arm is always
contained in the triple after omitting its fresh endpoint. Its critical
cover after any old edge deletion projects to a saving cover after
insertion. The insertion may violate the hereditary class, so the proof
of connectedness uses only nonempty edges and the component count.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H G D : System α} {f l T : Finset α} {x y t : α}

structure TerminalTriple (H G : System α) (T : Finset α) : Prop where
  old : ClassQ G
  new : T ∉ G
  linear : IsL3 (insert T G)
  crit : Critical (insert T G)
  co : Connected (insert T G)
  val : value unitCost (insert T G) = 3
  tau_eq : tau (insert T G) = tau G + 1
  support : verts (insert T G) = verts G
  small : size (insert T G) + 5 = size H
  obstruction : ¬ ClassQ (insert T G)
  unavailable : ∀ v ∈ T, ¬ Available G v

theorem TerminalTriple.essential (a : TerminalTriple H G T) (sub : D ⊆ insert T G)
    (bad : ¬ ClassQ D) : T ∈ D := by
  by_contra no
  exact bad (a.old.sub fun _ he => (mem_insert.mp (sub he)).resolve_left (fun e => no (e ▸ he)))

theorem TerminalTriple.erase (a : TerminalTriple H G T) {v : α} (hv : v ∈ T) :
    ClassQ (del (insert T G) {v}) := by
  by_contra bad
  have := a.essential (del_subset _ _) bad
  exact disjoint_left.mp (mem_filter.mp this).2 hv (mem_singleton_self _)

theorem TerminalTriple.gap (a : TerminalTriple H G T) (sub : D ⊆ insert T G) (ne : D.Nonempty) :
    D.card + 1 ≤ (verts D).card := by
  by_cases td : T ∈ D
  · rcases (D.erase T).eq_empty_or_nonempty with empty|many
    · have eq := insert_erase td
      rw [empty,insert_empty] at eq
      rw [← eq,verts_singleton,card_singleton,a.linear.card3 _ (mem_insert_self _ _)]
      decide
    have old : D.erase T ⊆ G := fun _ h =>
      (mem_insert.mp (sub (mem_of_mem_erase h))).resolve_left (mem_erase.mp h).1
    have b := (sparse_count (a.old.1.mono old) (a.old.sub old).2.1 many).trans
      (card_le_card (verts_mono (erase_subset T D)))
    rw [card_erase_of_mem td] at b
    omega
  have old : D ⊆ G := fun _ he => (mem_insert.mp (sub he)).resolve_left (fun e => td (e ▸ he))
  have := sparse_count (a.old.1.mono old) (a.old.sub old).2.1 ne
  omega

theorem Terminal.full_arm (a : Terminal H G f l x y t) (ha : InA H)
    (ts : T ⊆ terminals f l x y) (n : T.card = 3) : f.erase x ⊆ T ∨ l.erase y ⊆ T := by
  have sub : T ⊆ (f.erase x ∩ T) ∪ (l.erase y ∩ T) := by
    intro z hz
    exact mem_union.mpr ((mem_union.mp (ts hz)).imp
      (fun h => mem_inter.mpr ⟨h,hz⟩) (fun h => mem_inter.mpr ⟨h,hz⟩))
  have le := (card_le_card sub).trans (card_union_le _ _)
  have fc : (f.erase x).card = 2 := by
    rw [card_erase_of_mem a.data.xf,ha.1.card3 _ a.sub.1]
  have lc : (l.erase y).card = 2 := by
    rw [card_erase_of_mem a.data.yl,ha.1.card3 _ a.sub.2.1]
  by_cases big : 2 ≤ (f.erase x ∩ T).card
  · exact Or.inl (inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (fc.le.trans big)))
  exact Or.inr (inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega)))

private theorem arm_critical (ha : InA (insert f G)) (cr : Critical (insert f G)) (xf : x ∈ f)
    (nx : x ∉ verts G) (sub : f.erase x ⊆ T) (ne : T.Nonempty)
    (bound : tau (insert T G) = tau G + 1) (nt : T ∉ G) : Critical (insert T G) := by
  obtain ⟨z,hz⟩ := ne
  have nf : f ∉ G := fun hf => nx (mem_verts_of_mem hf xf)
  have up : tau (insert f G) ≤ tau G + 1 := by
    obtain ⟨U,hU,_⟩ := exists_tauSet (ha.mono (subset_insert f G)).edges_nonempty
    have co : IsTransversal (insert f G) (insert x U) := by
      intro e he
      rcases mem_insert.mp he with rfl|he
      · exact ⟨x,mem_inter.mpr ⟨xf,mem_insert_self _ _⟩⟩
      exact isTransversal_mono (subset_insert _ _) hU.1 _ he
    exact (tau_le_card co).trans ((card_insert_le _ _).trans (by rw [hU.2]))
  intro e he
  rcases mem_insert.mp he with rfl|he
  · rw [erase_insert nt,bound]; omega
  have olde : e ∈ G := he
  obtain ⟨U,hU,_⟩ := exists_tauSet (ha.mono (erase_subset e (insert f G))).edges_nonempty
  have low := (hU.2.trans_lt (cr e (mem_insert_of_mem he))).trans_le up
  have old : ∀ r ∈ G, r ≠ e → (r ∩ U).Nonempty := fun _ hr n =>
    hU.1 _ (mem_erase.mpr ⟨n,mem_insert_of_mem hr⟩)
  rw [bound]
  by_cases xU : x ∈ U
  · have proj : IsTransversal ((insert T G).erase e) (insert z (U.erase x)) := by
      intro r hr
      obtain ⟨n,hr⟩ := mem_erase.mp hr
      rcases mem_insert.mp hr with rfl|hr
      · exact ⟨z,mem_inter.mpr ⟨hz,mem_insert_self _ _⟩⟩
      obtain ⟨w,hw⟩ := old _ hr n
      obtain ⟨wr,wu⟩ := mem_inter.mp hw
      have wx : w ≠ x := fun eq => nx (mem_verts_of_mem hr (eq ▸ wr))
      exact ⟨w,mem_inter.mpr ⟨wr,mem_insert_of_mem (mem_erase.mpr ⟨wx,wu⟩)⟩⟩
    have := (tau_le_card proj).trans (card_insert_le _ _)
    rw [card_erase_of_mem xU] at this
    have : 0 < U.card := card_pos.mpr ⟨x,xU⟩
    omega
  have proj : IsTransversal ((insert T G).erase e) U := by
    intro r hr
    obtain ⟨n,hr⟩ := mem_erase.mp hr
    rcases mem_insert.mp hr with rfl|hr
    · obtain ⟨w,hw⟩ := hU.1 f (mem_erase.mpr ⟨fun eq => nf (eq.symm ▸ olde),mem_insert_self _ _⟩)
      obtain ⟨wf,wu⟩ := mem_inter.mp hw
      exact ⟨w,mem_inter.mpr ⟨sub (mem_erase.mpr ⟨fun eq => xU (eq ▸ wu),wf⟩),wu⟩⟩
    exact old _ hr n
  exact (tau_le_card proj).trans_lt low

theorem Terminal.triple (a : Terminal H G f l x y t) (h : FirstQ H) (z : Blank H)
    (eq : value unitCost H = 2) (once : ∀ e ∈ G, (e ∩ terminals f l x y).card ≤ 1)
    (ts : T ⊆ terminals f l x y) (n : T.card = 3) : TerminalTriple H G T := by
  obtain ⟨co,vs,vg,s,_,_,un⟩ := a.exterior h.cl.1 eq
  have old := h.cl.sub a.sub.2.2
  have ne : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨p,hp⟩ := ne
  have nt : T ∉ G := by
    intro he
    have le := once _ he
    rw [inter_eq_left.mpr ts,n] at le
    omega
  have lin := IsL3_insert old.1.1 n (fun e he =>
    (card_le_card (inter_subset_inter (Subset.refl e) ts)).trans (once _ he))
  have hn : ∀ e ∈ insert T G, e.Nonempty := fun e he =>
    card_pos.mp (by rw [lin.card3 _ he];decide)
  have vi : verts (insert T G) = verts G := by
    rw [verts_insert,union_eq_right.mpr (ts.trans s)]
  have tau_eq : tau (insert T G) = tau G + 1 := by
    apply le_antisymm
    · obtain ⟨U,hU,_⟩ := exists_tauSet old.1.edges_nonempty
      have hit : IsTransversal (insert T G) (insert p U) := by
        intro r hr
        rcases mem_insert.mp hr with rfl|hr
        · exact ⟨p,mem_inter.mpr ⟨hp,mem_insert_self _ _⟩⟩
        exact isTransversal_mono (subset_insert _ _) hU.1 _ hr
      exact (tau_le_card hit).trans ((card_insert_le _ _).trans (by rw [hU.2]))
    obtain ⟨U,hU,_⟩ := exists_tauSet hn
    obtain ⟨w,hw⟩ := hU.1 _ (mem_insert_self _ _)
    have tr : IsTransversal G U := fun _ he => hU.1 _ (mem_insert_of_mem he)
    by_contra! le
    exact un _ (ts (mem_inter.mp hw).1) ⟨U,⟨tr,le_antisymm (by have := hU.2;omega)
      (tau_le_card tr)⟩,(mem_inter.mp hw).2⟩
  refine ⟨old,nt,lin,?_,?_,?_,tau_eq,vi,?_,a.no_insert h z eq ts n,fun _ hw => un _ (ts hw)⟩
  · rcases a.full_arm h.cl.1 ts n with h1|h2
    · exact arm_critical (h.cl.1.mono (insert_subset a.sub.1 a.sub.2.2)) a.left.1 a.data.xf
        (fun k => disjoint_left.mp a.data.fresh k (by simp)) h1 ⟨p,hp⟩ tau_eq nt
    exact arm_critical (h.cl.1.mono (insert_subset a.sub.2.1 a.sub.2.2)) a.right.1 a.data.yl
      (fun k => disjoint_left.mp a.data.fresh k (by simp)) h2 ⟨p,hp⟩ tau_eq nt
  · have nc : ncomp G = 1 := by rw [ncomp_eq_card_comps,comps_eq_singleton co old.1,card_singleton]
    have nc' := ncomp_insert_of_meets nc (show (T ∩ verts G).Nonempty from
      ⟨p,mem_inter.mpr ⟨hp,s (ts hp)⟩⟩)
    rw [ncomp_eq_card_comps] at nc'
    obtain ⟨D,hd⟩ := card_eq_one.mp nc'
    have all := biUnion_comps hn
    rw [hd,singleton_biUnion,id_eq] at all
    exact component_connected hn (by rw [hd,all];simp)
  · rw [ordinary_value] at vg ⊢
    rw [tau_eq,vi,card_insert_of_notMem nt]
    omega
  unfold size
  rw [vi,vs,card_union_of_disjoint a.data.fresh.symm,card_insert_of_notMem nt,
    card_insert_of_notMem (by simp [a.data.tx,a.data.ty]),card_pair a.data.xy,a.edge_count]
  omega

end JSP621.Score
