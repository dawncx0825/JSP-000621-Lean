module
public import JSP621.Remaining

/-! Final placement after leaf substitution. We can drop both arms at
once after the second intact interior has been deleted. This avoids an
assumption that the entire exterior is itself critical. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H K : System α} {a : Occ α}

/-- The only extra assumption beyond numerical induction at smaller
pieces is the two-defective-block assertion at excess one. -/
def PairOK (H : System α) : Prop :=
  ∀ C ⊂ H, Critical C → Connected C → ∃ Q, Maximizing H C Q ∧
    (excess (value unitCost C) (amount C Q) = 1 → DefectivePairs C Q Prod.fst Prod.snd)

theorem Step.one_piece {P : Finset (Occ α)} (h : Step H H P) (pairs : PairOK H)
    (eq : gap H P = 2) (ha : Valid H H a) (full : score H a.1 a.2 = 2)
    (hk : K ⊆ del H a.2) (ck : Critical K) (tk : tau K = tau (del H a.2))
    (nk : K.Nonempty) : Connected K := by
  obtain ⟨ho,hb,k,g,hg,hE,hI⟩ := ha
  rw [hE] at ho hb
  rw [hE,hI] at full
  rw [hI] at hk tk
  change 2 - (contacts H k g).card = 2 at full
  have h0 : (contacts H k g).card ≤ 1 := by omega
  have hsub : K ⊂ H := lt_of_le_of_lt hk (del_ssubset (interior_support hb)
    ⟨g 3,mem_image_of_mem _ (by decide : 3 ∈ interior)⟩)
  have ak := h.ha.mono hsub.1
  have kn := ak.edges_nonempty
  have hn := h.ha.edges_nonempty
  have h3 : ∀ e ∈ H, e.card ≤ 3 := fun _ he => (h.ha.1.card3 _ he).le
  obtain ⟨hm,hl,hv⟩ := block_link_count hg hb hk
  have hval := scored_gain unitCost (fun _ _ => le_rfl) hsub.1 hv
    (by rw [tk]; exact Block.drop h.cr hn hg hb h0)
  choose! Q hQ using fun C (hc : C ∈ comps K) =>
    pairs C (lt_of_le_of_lt (isClosedIn_of_mem_comps hc).1 hsub)
      (ck.component kn hc) (component_connected kn hc)
  have hsum := scored_sum unitCost h.co hn h.cr hsub hl hm (fun C => amount H (Q C))
    (fun _ => 1) (fun C hc => by
      simpa only [Nat.cast_one] using twin_piece unitCost (fun _ _ => le_rfl) h.co hn h.cr
        h3 h.ih (lt_of_le_of_lt (isClosedIn_of_mem_comps hc).1 hsub)
        (ck.component kn hc) (component_connected kn hc) (hQ _ hc).1 (hQ _ hc).2)
  have hpos := block_position_count h3 hg hb hk
  have htrans := scored_transfer (Q := Q) h.hp hg ho hb h0 hk (fun _ hc => (hQ _ hc).1.1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_one,mul_one] at hsum
  unfold gap excess at eq
  apply connected_of_ncomp ak
  have := one_le_ncomp kn nk
  rw [ncomp_eq_card_comps] at this ⊢
  omega

end JSP621.Score

namespace JSP621.Leaf
open E757 PA757 Finset Packing Block Score
variable {α : Type*} [DecidableEq α] {H M K : System α} {k : Fin 3} {g : ℕ → α}
  {f l : Finset α} {t : α} {i j : ℕ} {a : Occ α}

theorem end_capture (ar : TwoArms H k g f l i j) (hb : edges k g ⊆ H)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (z : Blank H)
    (d : Data (del H (inside g)) f l (g i) (g j) t)
    (hm : M = swap (del H (inside g)) f l (g i) (g j) t)
    (ha : Valid M M a) (full : score M a.1 a.2 = 2) : ends.image g ⊆ a.2 := by
  have hsub : H \ edges k g ⊆ M := by
    rw [hm,← delete_base ar hb]
    exact subset_insert _ _
  have hm' : M ⊆ swap (del H (inside g)) f l (g i) (g j) t := hm.le
  obtain ⟨tr,hs⟩ := transfer_occ ar hb d hm' ha
  have sub : positions (H \ a.1) a.2 ⊆ positions (edges k g) (verts H \ inside g) := by
    intro p hp
    obtain ⟨he,hx⟩ := mem_sigma.mp hp
    obtain ⟨he,nb⟩ := mem_sdiff.mp he
    refine mem_sigma.mpr ⟨?_,inter_subset_inter (Subset.refl _) hs hx⟩
    by_contra n
    exact nb ((ha.intact_iff full (hsub (mem_sdiff.mpr ⟨he,n⟩))).mpr
      (not_disjoint_iff.mpr ⟨p.2,(mem_inter.mp hx).1,(mem_inter.mp hx).2⟩))
  have eq := eq_of_subset_of_card_le sub ((base_budget H k hg).trans (z.low tr))
  intro x hx
  have hv := end_support (Subset.refl (edges k g)) hg hx
  obtain ⟨e,he,hxe⟩ := in_verts_iff.mp (mem_sdiff.mp hv).1
  have hp : (⟨e,x⟩ : Position α) ∈ positions (edges k g) (verts H \ inside g) :=
    mem_sigma.mpr ⟨he,mem_inter.mpr ⟨hxe,end_support hb hg hx⟩⟩
  rw [← eq] at hp
  exact (mem_inter.mp (mem_sigma.mp hp).2).2

/-- Remove the intact interior even inside G. If the cost fell by three,
prescribing the enabling end would contradict its unavailability in G. -/
theorem exterior_drop (ar : TwoArms H k g f l i j)
    (hd : tau H = tau (del H (inside g)) + 4)
    (s : del H (inside g) ⊆ M) (hn : ∀ e ∈ M, e.Nonempty)
    (ha : Valid M M a) (full : score M a.1 a.2 = 2) (endsA : ends.image g ⊆ a.2) :
    tau (del H (inside g)) ≤ tau (del (del H (inside g)) a.2) + 2 := by
  obtain ⟨u,hu,_,ok,_⟩ := ar.enabled
  obtain ⟨T,hT,huT,tr⟩ := ha.single (endsA (mem_image_of_mem _ hu))
  obtain ⟨U,hU,_⟩ := exists_tauSet (E := del (del H (inside g)) a.2)
    (fun e he => hn e (s ((del_subset _ _) he)))
  have hit : IsTransversal (del H (inside g)) (T ∪ U) := by
    intro e he
    by_cases hm : Disjoint e a.2
    · exact isTransversal_mono subset_union_right hU.1 e (mem_filter.mpr ⟨he,hm⟩)
    exact isTransversal_mono subset_union_left tr e ((ha.intact_iff full (s he)).mpr hm)
  have hlt : tau (del H (inside g)) < (T ∪ U).card := by
    refine lt_of_le_of_ne (tau_le_card hit) fun eq =>
      ar.enabling_unavailable hd.ge ok ⟨T ∪ U,⟨hit,eq.symm⟩,mem_union_left _ huT⟩
  have := card_union_le T U
  have := hU.2
  omega

end JSP621.Leaf

namespace JSP621.Leaf
open E757 PA757 Finset Packing Block Score
variable {α : Type*} [DecidableEq α] {H M K G : System α} {k : Fin 3} {g : ℕ → α}
  {f l : Finset α} {t : α} {i j : ℕ} {a : Occ α} {T : Finset α}

theorem lone_edge (ha : InA M) (hT : T ∈ M) (hg : G ⊆ M)
    (d : Disjoint (verts G) T) (hk : K ⊆ insert T G)
    (tk : tau K = tau (insert T G)) (ck : Connected K) : tau K = 1 := by
  have tr := ha.1.card3 _ hT
  have hv : Disjoint (verts G) (verts ({T} : System α)) := by rwa [verts_singleton]
  have eq := tau_union_of_disjoint (ha.mono hg).edges_nonempty
    (ha.mono (singleton_subset_iff.mpr hT)).edges_nonempty hv
  rw [tau_singleton tr,union_comm,singleton_union] at eq
  have htk : T ∈ K := by
    by_contra no
    have sub : K ⊆ G := fun e he => (mem_insert.mp (hk he)).resolve_left (fun h => no (h ▸ he))
    have := tau_mono (ha.mono hg).edges_nonempty sub
    omega
  have ss : K.erase T ⊆ G := fun e he =>
    (mem_insert.mp (hk (mem_of_mem_erase he))).resolve_left (mem_erase.mp he).1
  rcases (K.erase T).eq_empty_or_nonempty with nil|ne
  · have := insert_erase htk
    rw [nil] at this
    rw [← this]
    exact tau_singleton tr
  have pos := ck.2 _ _ ne (singleton_nonempty T) (by simp) (by simp [htk])
  rw [verts_singleton,disjoint_iff_inter_eq_empty.mp (d.mono_left (verts_mono ss)),
    card_empty] at pos
  omega

theorem last_cost (ar : TwoArms H k g f l i j)
    (hd : tau H = tau (del H (inside g)) + 4)
    (d : Data (del H (inside g)) f l (g i) (g j) t)
    (hm : M = swap (del H (inside g)) f l (g i) (g j) t)
    {P : Finset (Occ α)} (st : Step M M P) (eq : gap M P = 2) (pairs : PairOK M)
    (ha : Valid M M a) (full : score M a.1 a.2 = 2) (endsA : ends.image g ⊆ a.2) :
    tau H = 6 := by
  let G := del H (inside g)
  let L := del G a.2
  let T : Finset α := {t,g i,g j}
  have mt : T ∈ M := by rw [hm]; exact mem_insert_self _ _
  have sg : G ⊆ M := by
    rw [hm]
    exact (subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _))
  have t3 := st.ha.1.card3 _ mt
  have ml : L ⊆ M := (del_subset _ _).trans sg
  have dis : Disjoint (verts L) T := d.fresh.mono_left (verts_mono (del_subset _ _))
  have tv : Disjoint a.2 T := (d.restrict hm.le ha).2
  have sub : insert T L ⊆ del M a.2 := by
    refine insert_subset (mem_filter.mpr ⟨mt,tv.symm⟩) ?_
    exact fun e he => mem_filter.mpr ⟨ml he,(mem_filter.mp he).2⟩
  have hn := st.ha.edges_nonempty
  have ts : tau M = tau G + 2 := by
    have te := d.tau_swap (st.ha.mono sg).edges_nonempty
    rw [hm]
    exact te
  have dr : tau M = tau (del M a.2) + 3 := by
    obtain ⟨_,hb,b,u,hu,hE,hI⟩ := ha
    rw [hE] at hb
    rw [hE,hI] at full
    rw [hI]
    change 2 - (contacts M b u).card = 2 at full
    exact Block.drop st.cr hn hu hb (by omega)
  have gl : tau G ≤ tau L + 2 := exterior_drop ar hd sg hn ha full endsA
  have tl := tau_union_of_disjoint (st.ha.mono ml).edges_nonempty
    (st.ha.mono (singleton_subset_iff.mpr mt)).edges_nonempty
    (by rw [verts_singleton]; exact dis)
  rw [tau_singleton t3,union_comm,singleton_union] at tl
  have sl := (del_subset M a.2)
  have ti := tau_mono (st.ha.mono sl).edges_nonempty sub
  have eq' : tau (insert T L) = tau (del M a.2) := by omega
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical (st.ha.mono (sub.trans sl)).edges_nonempty
  have nk : K.Nonempty := by
    by_contra! nil
    rw [nil,tau_empty] at tk
    omega
  have co := st.one_piece pairs eq ha full (hk.trans sub) ck (tk.trans eq') nk
  have := lone_edge st.ha mt ml dis hk tk co
  change tau H = tau G + 4 at hd
  omega

end JSP621.Leaf

namespace JSP621.Leaf
open E757 PA757 Finset Packing Block Score
variable {α : Type*} [DecidableEq α] {H : System α} {k : Fin 3} {g : ℕ → α}
  {a : Occ α}

/-- The count alone recovers both opposed placements. The pair lemma
then handles every labeling, including coincidences on end edges. -/
theorem opposed (h : InA H) (hi : 2 ≤ value unitCost H) (ht : tau H = 6)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ H)
    (ha : Valid H H a) (hs : a.2 ⊆ verts H \ inside g) :
    (verts H).card = 14 ∧ H.card = 12 ∧ Compatible H := by
  have hv : Valid H H (edges k g,inside g) := ⟨hb,hb,k,g,hg,rfl,rfl⟩
  have dis : Disjoint (inside g) a.2 :=
    disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp (hs hq)).2 hp
  have dd := hv.disjoint_base ha dis (fun _ he => (h.1.card3 _ he).le)
  have sv : inside g ∪ a.2 ⊆ verts H := union_subset hv.support ha.support
  have se : edges k g ∪ a.1 ⊆ H := union_subset hb ha.2.1
  have cv : (inside g ∪ a.2).card = 14 := by
    rw [card_union_of_disjoint dis,ha.seven,show (inside g).card = 7 from hv.seven]
  have ce : (edges k g ∪ a.1).card = 12 := by
    rw [card_union_of_disjoint dd,ha.six,show (edges k g).card = 6 from hv.six]
  have := card_le_card sv
  have := card_le_card se
  rw [ordinary_value] at hi
  have ve := eq_of_subset_of_card_le sv (by omega)
  have ee := eq_of_subset_of_card_le se (by omega)
  refine ⟨by omega,by omega,?_⟩
  obtain ⟨_,hu,b,u,inj,he,hI⟩ := ha
  rw [he] at hu
  rw [he] at ee
  rw [hI] at ve
  refine opposed_pairs (a := k) (b := b) (f := g) (g := u) ?_ ?_ ee.symm ht.ge
  · intro x hx
    obtain ⟨hm,hn⟩ := mem_sdiff.mp (end_support hb hg hx)
    exact (mem_union.mp (ve.symm ▸ hm)).resolve_left hn
  intro x hx
  obtain ⟨hm,hn⟩ := mem_sdiff.mp (end_support hu inj hx)
  exact (mem_union.mp (ve.symm ▸ hm)).resolve_right hn

end JSP621.Leaf
