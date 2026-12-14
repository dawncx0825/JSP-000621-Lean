module
public import JSP621.LeafRetain
public import JSP621.LeafPresent

/-! A localized version of the leaf estimates. The host need only
be linear. The core hypothesis is restricted to components supported
outside the removed interior. -/
@[expose] public section
namespace JSP621.Leaf.Local
open E757 PA757 Finset Packing Block Score
variable {α : Type*} [DecidableEq α] {X H K C : System α} {k : Fin 3} {g : ℕ → α}
  {f l : Finset α} {t : α} {i j : ℕ}

theorem nonempty (ha : IsL3 H) : ∀ e ∈ H, e.Nonempty := fun _ he =>
  card_pos.mp (by rw [ha.card3 _ he]; decide)

theorem total_share (ha : IsL3 H) (K : System α) (k : Fin 3)
    (hg : Set.InjOn g ↑(ends ∪ interior)) :
    ∑ C ∈ comps K, (share H K g C).card ≤ 2 + 3 * ((H \ edges k g) \ K).card := by
  let J := (H \ edges k g) \ K
  let V := verts H \ inside g
  have hd : (comps K : Set (System α)).PairwiseDisjoint (share H K g) :=
    disjoint_positions (H \ K) (show (comps K : Set (System α)).PairwiseDisjoint
      (fun C => verts C ∩ (verts H \ inside g)) from fun _ hc _ hd hne =>
        (disjoint_verts_of_comps hc hd hne).mono inter_subset_left inter_subset_left)
  have hj : (positions J V).card ≤ 3 * J.card := by
    unfold positions
    rw [card_sigma]
    have h : ∑ e ∈ J, (e ∩ V).card ≤ ∑ _e ∈ J, 3 :=
      sum_le_sum fun e hm => (card_le_card inter_subset_left).trans
        (ha.card3 e (mem_sdiff.mp (mem_sdiff.mp hm).1).1).le
    simpa [mul_comm] using h
  have hs : (comps K).biUnion (share H K g) ⊆ positions (edges k g) V ∪ positions J V := by
    intro p hp
    obtain ⟨C,_,hm⟩ := mem_biUnion.mp hp
    obtain ⟨he,hx⟩ := mem_sigma.mp hm
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    have h' : p.2 ∈ p.1 ∩ V := inter_subset_inter (Subset.refl _) inter_subset_right hx
    by_cases hb : p.1 ∈ edges k g
    · exact mem_union_left _ (mem_sigma.mpr ⟨hb,h'⟩)
    exact mem_union_right _ (mem_sigma.mpr
      ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he,hb⟩,hn⟩,h'⟩)
  rw [← card_biUnion hd]
  exact ((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add (base_budget H k hg) hj)

theorem side_piece (ha : IsL3 H) (hc : Connected H) (cr : Critical H)
    (hz : ∀ Q, Family H H Q → amount H Q = 0)
    (ih : ∀ C ⊂ H, verts C ⊆ verts H \ inside g → Critical C → Connected C → Core unitCost H C)
    (hkn : ∀ e ∈ K, e.Nonempty) (hck : Critical K) (hC : C ∈ comps K)
    (hs : C ⊂ H) (hv : verts C ⊆ verts H \ inside g) :
    ∃ c : ℕ, Slots H C c ∧ 2 * value unitCost C ≤ (c : ℤ) + (share H K g C).card := by
  have hcc := hck.component hkn hC
  have hconn := component_connected hkn hC
  obtain ⟨Q,hq⟩ := exists_maximizing H C
  obtain ⟨c,hslots,hle⟩ := weak_piece unitCost hc (nonempty ha) cr hs hconn.1
    hcc (ih C hs hv hcc hconn) hq (fun hnn =>
      weak_intact unitCost (fun _ _ => le_rfl) hconn (fun _ he => nonempty ha _ (hs.1 he))
        hcc (fun e he => (ha.card3 e (hs.1 he)).le) hnn
        (fun D hd => ih D (lt_trans hd hs) ((verts_mono hd.1).trans hv)) Q hq.1)
    (b := 0) (by decide) (by simp)
  have hh : Family H H Q := ⟨fun a h => (hq.1.1 a h).mono hs.1,hq.1.2⟩
  rw [hz Q hh] at hle
  have hp : incidences H C ⊆ share H K g C := by
    unfold share
    rw [inter_eq_left.mpr hv]
    exact component_positions hC
  have := card_le_card hp
  exact ⟨c,hslots,by omega⟩

theorem side_slots (ha : IsL3 H) (hc : Connected H) (cr : Critical H)
    (hz : ∀ Q, Family H H Q → amount H Q = 0)
    (ih : ∀ C ⊂ H, verts C ⊆ verts H \ inside g → Critical C → Connected C → Core unitCost H C)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (k : Fin 3)
    (hkn : ∀ e ∈ K, e.Nonempty) (hck : Critical K) (U : Finset (System α)) (n : ℕ)
    (hsp : ∀ C ∈ comps K, C ∈ U →
      2 * value unitCost C ≤ (n : ℤ) + (share H K g C).card)
    (hside : ∀ C ∈ comps K, C ∉ U → C ⊂ H ∧ verts C ⊆ verts H \ inside g) :
    ∃ c : System α → ℕ, (∀ C ∈ comps K \ U, Slots H C (c C)) ∧
      (∑ C ∈ comps K \ U, c C) ≤ ((H \ edges k g) \ K).card + 1 ∧
      2 * value unitCost K ≤ (n : ℤ) * U.card + 2 +
        3 * (((H \ edges k g) \ K).card : ℤ) + (∑ C ∈ comps K \ U, c C : ℕ) := by
  let T := comps K \ U
  let J := (H \ edges k g) \ K
  let B := positions (edges k g) (verts H \ inside g)
  have aux := fun C (hC : C ∈ T) => hside C (mem_sdiff.mp hC).1 (mem_sdiff.mp hC).2
  have loc := fun C (hC : C ∈ T) => side_piece ha hc cr hz ih hkn hck
    (mem_sdiff.mp hC).1 (aux C hC).1 (aux C hC).2
  choose! c h using loc
  refine ⟨c,fun C hC => (h C hC).1,?_,?_⟩
  · rcases T.eq_empty_or_nonempty with he|he
    · change (∑ C ∈ T, c C) ≤ _
      simp [he]
    have hcap := strict_matching hc (nonempty ha) cr T c he
      (fun C hC => ⟨nonempty_of_mem_comps (mem_sdiff.mp hC).1,(aux C hC).1⟩)
      (fun _ ha _ hb hn => disjoint_verts_of_comps (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 hn)
      (fun _ hC => (h _ hC).1.capacity)
    have hl : T.biUnion (links H) ⊆ J ∪ B.image Sigma.fst := by
      intro e he
      obtain ⟨C,hC,hm⟩ := mem_biUnion.mp he
      have hn := surviving_links H K
        (mem_biUnion.mpr ⟨C,(mem_sdiff.mp hC).1,hm⟩)
      obtain ⟨he,hn⟩ := mem_sdiff.mp hn
      by_cases hb : e ∈ edges k g
      · obtain ⟨_,x,hx⟩ := mem_filter.mp hm
        obtain ⟨hx,hy⟩ := mem_inter.mp hx
        exact mem_union_right _ (mem_image.mpr ⟨⟨e,x⟩,
          mem_sigma.mpr ⟨hb,mem_inter.mpr ⟨hx,(aux C hC).2 hy⟩⟩,rfl⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he,hb⟩,hn⟩)
    have hb : (B.image Sigma.fst).card ≤ 2 := card_image_le.trans (base_budget H k hg)
    have hu := (card_le_card hl).trans (card_union_le _ _)
    change (∑ C ∈ T, c C) ≤ J.card + 1
    exact Nat.le_of_lt_succ (hcap.trans_le (by omega))
  · have hs := sum_le_sum (s := T) (fun C hC => (h C hC).2)
    have hu := sum_le_sum (s := comps K ∩ U) (fun C hC =>
      hsp C (mem_inter.mp hC).1 (mem_inter.mp hC).2)
    have htot := add_le_add hu hs
    unfold T at htot
    rw [sum_inter_add_sum_sdiff,← mul_sum,value_sum _ hkn,sum_add_distrib,
      sum_add_distrib,add_add_add_comm _ _ _ _,sum_inter_add_sum_sdiff,
      sum_const,nsmul_eq_mul,← Nat.cast_sum,← Nat.cast_sum] at htot
    have hb := total_share ha K k hg
    have hn : ((comps K ∩ U).card : ℤ) * n ≤ (n : ℤ) * U.card := by
      rw [mul_comm]
      have hx : (comps K ∩ U).card ≤ U.card := card_le_card inter_subset_right
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hx) (by positivity)
    omega

/-- With no information about compatibility of special components,
each of them can require at most four units of excess. -/
theorem side_sum (ar : TwoArms H k g f l i j) (hb : edges k g ⊆ H)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (ha : IsL3 H) (hc : Connected H) (cr : Critical H)
    (d : Data (del H (inside g)) f l (g i) (g j) t)
    (hz : ∀ Q, Family H H Q → amount H Q = 0)
    (ih : ∀ C ⊂ H, verts C ⊆ verts H \ inside g → Critical C → Connected C → Core unitCost H C) :
    let M := swap (del H (inside g)) f l (g i) (g j) t
    ∀ K ⊆ M, Critical K → ∀ U : Finset (System α),
      (∀ C ∈ comps K, C ∈ U → Core unitCost M C) →
      (∀ C ∈ comps K, C ∉ U → C ⊂ H ∧ verts C ⊆ verts H \ inside g) →
      2 * value unitCost K ≤ 3 + 4 * (((H \ edges k g) \ K).card : ℤ) + 4 * (U.card : ℤ) := by
  intro M K hk hck U hspec hside
  have hn := d.edges_nonempty (fun e he => (nonempty ha) e ((del_subset H _) he))
  have hkn : ∀ e ∈ K, e.Nonempty := fun e he => hn e (hk he)
  obtain ⟨c,_,hl,hu⟩ := side_slots ha hc cr hz ih hg k hkn hck U 4 (by
    intro C hC hm
    obtain ⟨P,hp⟩ := exists_maximizing M C
    have := special_score ar hb d hz hk hC hp.1
    rcases (hspec C hC hm P hp).1 with h|⟨h,_,_⟩
    · unfold excess at h
      omega
    omega) hside
  norm_num only at hu
  omega
theorem tab_present_slots (ar : TwoArms H k g f l i j) (hb : edges k g ⊆ H)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (ha : IsL3 H) (hc : Connected H) (cr : Critical H)
    (d : Data (del H (inside g)) f l (g i) (g j) t)
    (hz : ∀ Q, Family H H Q → amount H Q = 0)
    (ih : ∀ C ⊂ H, verts C ⊆ verts H \ inside g → Critical C → Connected C → Core unitCost H C) :
    let M := swap (del H (inside g)) f l (g i) (g j) t
    ∀ K ⊆ M, Critical K → ∀ S ∈ comps K, {t,g i,g j} ∈ S → Core unitCost M S →
    ∃ c : System α → ℕ, (∀ C ∈ (comps K).erase S, Slots H C (c C)) ∧
      (∑ C ∈ (comps K).erase S, c C) ≤ ((H \ edges k g) \ K).card + 1 ∧
      2 * value unitCost K ≤ 4 + 3 * (((H \ edges k g) \ K).card : ℤ) +
        (∑ C ∈ (comps K).erase S, c C : ℕ) := by
  intro M K hk hck S hs ht hcore
  have hn := d.edges_nonempty (fun e he => (nonempty ha) e ((del_subset H _) he))
  have hkn : ∀ e ∈ K, e.Nonempty := fun e he => hn e (hk he)
  have hside : ∀ C ∈ comps K, C ∉ ({S} : Finset (System α)) →
      C ⊂ H ∧ verts C ⊆ verts H \ inside g := by
    intro C hC hne
    have hdis := disjoint_verts_of_comps hC hs (fun h => hne (mem_singleton.mpr h))
    have hcg : C ⊆ del H (inside g) := by
      intro e he
      have hm := hk ((isClosedIn_of_mem_comps hC).1 he)
      simp only [M,swap,mem_insert] at hm
      rcases hm with h|h|h|h
      · rw [h] at he
        exact (disjoint_left.mp hdis (mem_verts_of_mem he (mem_insert_self _ _))
          (mem_verts_of_mem ht (by simp))).elim
      · rw [h] at he
        exact (disjoint_left.mp hdis (mem_verts_of_mem he ar.first)
          (mem_verts_of_mem ht (by simp))).elim
      · rw [h] at he
        exact (disjoint_left.mp hdis (mem_verts_of_mem he ar.flip.first)
          (mem_verts_of_mem ht (by simp))).elim
      exact h
    have hsub : C ⊂ H := lt_of_le_of_lt hcg (del_ssubset (interior_support hb)
      ⟨g 3,mem_image_of_mem _ (by decide : 3 ∈ interior)⟩)
    exact ⟨hsub,fun z hz => mem_sdiff.mpr ⟨verts_mono hsub.1 hz,
      disjoint_left.mp (disjoint_verts_del H _) (verts_mono hcg hz)⟩⟩
  obtain ⟨c,hslots,hl,hu⟩ := side_slots ha hc cr hz ih hg k hkn hck {S} 2 (by
    intro C hC hm
    obtain rfl := mem_singleton.mp hm
    obtain ⟨P,hp⟩ := exists_maximizing M C
    have := special_score ar hb d hz hk hC hp.1
    have h := (hcore P hp).1.resolve_right fun h =>
      d.incompatible ((isClosedIn_of_mem_comps hC).1.trans hk) ht h.2.2
    unfold excess at h
    omega) hside
  rw [sdiff_singleton_eq_erase] at hslots hl hu
  rw [card_singleton] at hu
  norm_num only at hu
  exact ⟨c,hslots,hl,by omega⟩

theorem tab_present (ar : TwoArms H k g f l i j) (hb : edges k g ⊆ H)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (ha : IsL3 H) (hc : Connected H) (cr : Critical H)
    (d : Data (del H (inside g)) f l (g i) (g j) t)
    (hd : tau H = tau (del H (inside g)) + 4) (hval : 3 ≤ value unitCost H)
    (hz : ∀ Q, Family H H Q → amount H Q = 0)
    (ih : ∀ C ⊂ H, verts C ⊆ verts H \ inside g → Critical C → Connected C → Core unitCost H C) :
    let M := swap (del H (inside g)) f l (g i) (g j) t
    ∀ K ⊆ M, tau K = tau M → Critical K → {t,g i,g j} ∈ K →
      (∀ S ∈ comps K, {t,g i,g j} ∈ S → Core unitCost M S) → False := by
  intro M K hk ht hck htab hspec
  have hn := d.edges_nonempty (fun e he => (nonempty ha) e ((del_subset H _) he))
  have hkn : ∀ e ∈ K, e.Nonempty := fun e he => hn e (hk he)
  obtain ⟨S,hs,hs'⟩ := mem_biUnion.mp (show {t,g i,g j} ∈ (comps K).biUnion id by
    rw [biUnion_comps hkn]
    exact htab)
  obtain ⟨c,_,hl,hu⟩ := tab_present_slots ar hb hg ha hc cr d hz ih K hk hck
    S hs hs' (hspec S hs hs')
  have hp : value unitCost H ≤ value unitCost M := potential ar hg hb (nonempty ha) hd d
  have hsub : H \ edges k g ⊆ M := by
    rw [← delete_base ar hb]
    exact subset_insert _ _
  have hj : ((H \ edges k g) \ K).card ≤ (M \ K).card :=
    card_le_card (sdiff_subset_sdiff hsub (Subset.refl _))
  have := card_sdiff_add_card_eq_card hk
  have := card_le_card (verts_mono hk)
  rw [ordinary_value,ordinary_value] at hp
  rw [ordinary_value] at hu hval
  omega

theorem retain (h : FirstQ X) (ha : IsL3 H) (co : Connected H) (cr : Critical H)
    (ih : ∀ C ⊂ H, verts C ⊆ verts H \ inside g → Critical C → Connected C → Core unitCost H C) (hz : Blank H) (hi : 2 ≤ value unitCost H)
    (ar : TwoArms H k g f l i j) (hg : Set.InjOn g ↑(ends ∪ interior))
    (hb : edges k g ⊆ H) (d : Data (del H (inside g)) f l (g i) (g j) t)
    (hd : tau H = tau (del H (inside g)) + 4) :
    let M := swap (del H (inside g)) f l (g i) (g j) t
    ClassQ M → size M < size X → ∀ K ⊆ M, tau K = tau M → Critical K → {t,g i,g j} ∈ K := by
  intro M cl mlt K hk tk ck
  by_contra absent
  have hm : K ⊆ insert f (insert l (del H (inside g))) := fun e he =>
    (mem_insert.mp (hk he)).resolve_left (fun eq => absent (eq ▸ he))
  have ks := hm
  rw [delete_base ar hb] at ks
  let U := ({compOf K (g i),compOf K (g j)} : Finset (System α))
  have nu : U.card ≤ 2 := by
    exact (card_insert_le _ _).trans (by rw [card_singleton])
  have hn := (cl.1.mono hk).edges_nonempty
  have old : ∀ C ∈ comps K, C ∉ U → C ⊂ H ∧ verts C ⊆ verts H \ inside g := by
    intro C hc n
    have cs := (isClosedIn_of_mem_comps hc).1
    have nmem : ∀ z ∈ verts C, compOf K z ∈ U → False := by
      intro z hz hu
      have hv := verts_mono cs hz
      have hcomp : compOf K z ∈ comps K := mem_comps.mpr ⟨z,hv,rfl⟩
      have he : C ≠ compOf K z := fun eq => n (eq.symm ▸ hu)
      exact disjoint_left.mp (disjoint_verts_of_comps hc hcomp he) hz (mem_verts_compOf hv)
    have sc : C ⊆ del H (inside g) := by
      intro e he
      rcases mem_insert.mp (hm (cs he)) with eq|hl
      · subst e
        exact (nmem _ (mem_verts_of_mem he ar.first) (by simp [U])).elim
      rcases mem_insert.mp hl with eq|hl
      · subst e
        exact (nmem _ (mem_verts_of_mem he ar.flip.first) (by simp [U])).elim
      exact hl
    have nh : (inside g).Nonempty := ⟨g i,mem_image_of_mem _ ar.pos⟩
    exact ⟨lt_of_le_of_lt sc (del_ssubset (interior_support hb) nh),fun z hz =>
      mem_sdiff.mpr ⟨verts_mono (sc.trans (del_subset H _)) hz,
        disjoint_left.mp (disjoint_verts_del H _) (verts_mono sc hz)⟩⟩
  have sum := side_sum ar hb hg ha co cr d hz ih K hk ck U
    (fun C hc _ => h.smaller M cl mlt C ((isClosedIn_of_mem_comps hc).1.trans hk)
      (ck.component hn hc) (component_connected hn hc)) old
  have te := d.tau_swap (fun _ he => nonempty ha _ ((del_subset H _) he))
  have td : tau H = tau K + 2 := by unfold M at tk; omega
  have vlt : verts K ⊂ verts M := by
    refine ⟨verts_mono hk,?_⟩
    intro rev
    have tm : t ∈ verts M :=
      mem_verts_of_mem (show {t,g i,g j} ∈ M from mem_insert_self _ _) (by simp)
    exact d.fresh_leaf (verts_mono hm (rev tm))
  have cv := card_lt_card vlt
  have hv : (verts M).card + 4 ≤ (verts H).card := (comparison ar hg hb t).1
  have he : (edges k g).card = 6 := by
    unfold edges
    rw [card_image_of_injOn (labels_inj hg k)]
    exact (incidence k).1
  have := card_sdiff_add_card_eq_card hb
  have := card_sdiff_add_card_eq_card ks
  rw [ordinary_value] at hi sum
  omega

end JSP621.Leaf.Local
