module
public import JSP621.P3Charge

/-!
The side components see at most two old contacts and the redundant
edges. At zero redundant edges the whole connected exterior meets the
special component, and no side component remains.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H G K A : System α} {x a : α} {f j : Finset α}

namespace P3Arm

private theorem all_inside (d : P3Arm H G f j x a) (ka : A ∈ comps K) (fa : f ∈ A)
    (gk : G ⊆ K) : G ⊆ A := by
  obtain ⟨T,ht,y,hy⟩ := d.hitF
  obtain ⟨yf,yt⟩ := mem_inter.mp hy
  have yg := available_mem (z:=y) (G:=G) ⟨T,ht,yt⟩
  obtain ⟨e,eg,ye⟩ := in_verts_iff.mp yg
  have cl := (isClosedIn_of_mem_comps ka).2
  have ea := cl _ (gk eg) (not_disjoint_iff.mpr ⟨y,ye,mem_verts_of_mem fa yf⟩)
  intro t tg
  by_contra ta
  have touch := d.co.2 (G ∩ A) (G \ A) ⟨e,mem_inter.mpr ⟨eg,ea⟩⟩
    ⟨t,mem_sdiff.mpr ⟨tg,ta⟩⟩ (by simp [disjoint_left];tauto)
    (by ext; simp)
  obtain ⟨w,hw⟩ := card_pos.mp touch
  obtain ⟨wa,wg⟩ := mem_inter.mp hw
  obtain ⟨l,hl,wl⟩ := in_verts_iff.mp wg
  obtain ⟨lg,la⟩ := mem_sdiff.mp hl
  exact la (cl _ (gk lg) (not_disjoint_iff.mpr ⟨w,wl,verts_mono inter_subset_right wa⟩))

private theorem side_bound (d : P3Arm H G f j x a) (h : EssentialStage H x)
    (hk : K ⊆ insert f (insert j G)) (ka : A ∈ comps K) (fa : f ∈ A) (ja : j ∈ A)
    (c : System α → ℕ)
    (side : ∀ C ∈ (comps K).erase A, C ⊆ G ∧ Slots H C (c C)) :
    (∑ C ∈ (comps K).erase A, c C) ≤ 1 + (G \ K).card ∧
      ((G \ K).card = 0 → (∑ C ∈ (comps K).erase A, c C) = 0) := by
  let P := (comps K).erase A
  have pa := (isClosedIn_of_mem_comps ka).1
  have sub : K ⊂ H := lt_of_le_of_lt hk d.strict
  constructor
  · rcases P.eq_empty_or_nonempty with none|ne
    · change (∑ C ∈ P, c C) ≤ _
      simp [none]
    have strict := strict_matching h.co h.hn h.cr P c ne
      (fun C hc => ⟨nonempty_of_mem_comps (mem_of_mem_erase hc),
        lt_of_le_of_lt (isClosedIn_of_mem_comps (mem_of_mem_erase hc)).1 sub⟩)
      (fun _ hd _ he dif => disjoint_verts_of_comps (mem_of_mem_erase hd) (mem_of_mem_erase he) dif)
      (fun C hc => (side C hc).2.capacity)
    have pool : P.biUnion (links H) ⊆ (G \ K) ∪
        (positions (H \ insert f (insert j G)) (verts G)).image Sigma.fst := by
      intro l hl
      obtain ⟨C,hc,lc⟩ := mem_biUnion.mp hl
      have lk := surviving_links H K (mem_biUnion.mpr ⟨C,mem_of_mem_erase hc,lc⟩)
      obtain ⟨lh,nk⟩ := mem_sdiff.mp lk
      by_cases lg : l ∈ G
      · exact mem_union_left _ (mem_sdiff.mpr ⟨lg,nk⟩)
      obtain ⟨w,hw⟩ := (mem_filter.mp lc).2
      obtain ⟨wl,wc⟩ := mem_inter.mp hw
      refine mem_union_right _ (mem_image.mpr ⟨⟨l,w⟩,mem_sigma.mpr
        ⟨mem_sdiff.mpr ⟨lh,?_⟩,mem_inter.mpr ⟨wl,verts_mono (side C hc).1 wc⟩⟩,rfl⟩)
      intro m
      rcases mem_insert.mp m with rfl|m
      · exact nk (pa fa)
      exact nk ((show j = l from ((mem_insert.mp m).resolve_right lg).symm) ▸ pa ja)
    have bound := (card_le_card pool).trans (card_union_le _ _)
    have ext := (card_image_le (f:=Sigma.fst) (s:=positions (H \ insert f (insert j G))
      (verts G))).trans d.budget
    change (∑ C ∈ P, c C) ≤ _
    exact Nat.le_of_lt_succ (strict.trans_le (by omega))
  intro none
  have gk := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp none)
  have all := d.all_inside ka fa gk
  apply sum_eq_zero
  intro C hc
  obtain ⟨e,he⟩ := nonempty_of_mem_comps (mem_of_mem_erase hc)
  have kn : ∀ e ∈ K, e.Nonempty := fun _ he => h.hn _ (sub.1 he)
  exact (disjoint_left.mp (disjoint_of_comps kn (mem_of_mem_erase hc) ka (mem_erase.mp hc).1)
    he (all ((side C hc).1 he))).elim

theorem impossible_local (d : P3Arm H G f j x a) (h : EssentialStage H x)
    (rob : Robust H)
    (sharp : ∀ C ⊆ G, Critical C → Connected C → ∃ k, Sharp H C k)
    (ih : ∀ C ⊆ insert f (insert j G), Critical C → Connected C → Core unitCost H C) : False := by
  obtain ⟨K,hk,tk,ck⟩ := reduce_critical
    (show ∀ e ∈ insert f (insert j G), e.Nonempty from fun _ he => h.hn _ (d.subH he))
  obtain ⟨fk,jk⟩ := d.keep hk tk
  have sub : K ⊂ H := lt_of_le_of_lt hk d.strict
  have kn : ∀ e ∈ K, e.Nonempty := fun _ he => h.hn _ (sub.1 he)
  obtain ⟨A,ka,fa⟩ := mem_biUnion.mp
    (show f ∈ (comps K).biUnion id by rw [biUnion_comps kn];exact fk)
  change f ∈ A at fa
  have ja := (isClosedIn_of_mem_comps ka).2 _ jk
    (not_disjoint_iff.mpr ⟨x,d.xj,mem_verts_of_mem fa d.xf⟩)
  let P := (comps K).erase A
  have special := d.special_local h rob ih hk ck ka fa ja
  have each : ∀ C ∈ P, ∃ n : ℕ, (C ⊆ G ∧ Slots H C n) ∧
      6 * value unitCost C ≤ 2 * ((rawPos H G K C).card : ℤ) + 3 * n := by
    intro C hc
    obtain ⟨ne,kc⟩ := mem_erase.mp hc
    have cs := (isClosedIn_of_mem_comps kc).1
    have sep := disjoint_of_comps kn kc ka ne
    have cg : C ⊆ G := by
      intro e he
      rcases mem_insert.mp (hk (cs he)) with rfl|m
      · exact (disjoint_left.mp sep he fa).elim
      exact (mem_insert.mp m).resolve_left fun eq =>
        disjoint_left.mp sep he (eq.symm ▸ ja)
    obtain ⟨c,_,slots,ch,_⟩ := sharp C cg (ck.component kn kc) (component_connected kn kc)
    have incl : incidences H C ⊆ rawPos H G K C := by
      unfold rawPos
      rw [inter_eq_left.mpr (verts_mono cg)]
      exact component_positions kc
    have := card_le_card incl
    exact ⟨c,⟨cg,slots⟩,by omega⟩
  choose! c cap charge using each
  have cnt := d.pos_local h.lin fk jk
  have total := value_sum unitCost kn
  rw [← add_sum_erase _ _ ka] at cnt total
  have side := sum_le_sum charge
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum] at side
  obtain ⟨le,empty⟩ := d.side_bound h hk ka fa ja c cap
  have gain := mark_reduction_gain unitCost (fun _ _ => le_rfl) hk tk
    (show G ⊆ insert f (insert j G) from (subset_insert ..).trans (subset_insert ..))
  have base := d.value_two
  apply P3.leaf_replacement (j:=(G \ K).card) (p:=value unitCost A)
    (q:=∑ C ∈ P, value unitCost C) (i:=(rawPos H G K A).card)
    (k:=(∑ C ∈ P, (rawPos H G K C).card : ℕ)) (slots:=(∑ C ∈ P, c C : ℕ))
    (by omega) _ special side _ _ _
  · unfold P; omega
  · unfold P; omega
  · unfold P; omega
  intro zero
  exact_mod_cast empty (by omega)

theorem impossible (d : P3Arm H G f j x a) (h : FirstQ H) (rob : Robust H) : False := by
  have s : G ⊂ H := lt_of_le_of_lt ((subset_insert ..).trans (subset_insert ..)) d.strict
  exact d.impossible_local (h.stage (mem_verts_of_mem d.first d.xf)) rob
    (fun _ cg => (h.step (exists_maximizing H H).choose_spec).sharp rob (lt_of_le_of_lt cg s))
    (fun C sc => h.ih C (lt_of_le_of_lt sc d.strict))

end P3Arm

theorem FirstQ.p3_two (h : FirstQ H) (z : Blank H) (eq : value unitCost H = 3)
    (hx : x ∈ verts H) (dx : deg H x = 3) (low : NearLow H x) :
    P3Two H (del H {x}) := by
  rcases h.p3_pieces z eq hx dx low with one|two
  · obtain ⟨_,_,base⟩ := h.p3_base z eq hx dx low one
    obtain ⟨_,_,_,arm⟩ := base.arm dx
    exact (arm.impossible h (h.three_contacts z)).elim
  exact two

end JSP621.Score
