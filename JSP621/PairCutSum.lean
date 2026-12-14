module
public import JSP621.PairCut

/-! Summation at a two-point requirement. Besides the deleted
ordinary edges, at most one old exterior contact can meet a side. -/
@[expose] public section
namespace JSP621.Score.PairCut
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H N B S K : System α} {f U : Finset α}
  (d : PairCut N B U f)
include d

theorem few_off : (positions (N \ B) (U \ f)).card ≤ 1 := by
  have two : ∑ _ ∈ f, 1 ≤ ∑ x ∈ f, deg (N \ B) x :=
    sum_le_sum fun _ hx => one_le_deg (d.paid hx)
  rw [sum_const,smul_eq_mul,mul_one,d.nf] at two
  have sum := sum_sdiff (f:=deg (N \ B)) d.fu
  have lim := d.few
  rw [incidence_degree] at lim ⊢
  omega

theorem boundary (s : K ⊆ insert f B) :
    (incidences N K).card ≤ 3 + 3 * (B \ K).card := by
  have sub : verts K ⊆ U := by
    apply (verts_mono s).trans
    rw [verts_insert]
    exact union_subset d.fu d.vb
  have sb : positions (N \ K) (verts K) ⊆
      positions (N \ B) U ∪ positions (B \ K) U := by
    intro p hp
    obtain ⟨he,hx⟩ := mem_sigma.mp hp
    obtain ⟨en,ek⟩ := mem_sdiff.mp he
    have h := inter_subset_inter (Subset.refl _) sub hx
    by_cases eb : p.1 ∈ B
    · exact mem_union_right _ (mem_sigma.mpr ⟨mem_sdiff.mpr ⟨eb,ek⟩,h⟩)
    exact mem_union_left _ (mem_sigma.mpr ⟨mem_sdiff.mpr ⟨en,eb⟩,h⟩)
  refine ((card_le_card sb).trans (card_union_le _ _)).trans (Nat.add_le_add d.few ?_)
  rw [positions,card_sigma]
  have sm : ∑ e ∈ B \ K, (e ∩ U).card ≤ ∑ _e ∈ B \ K, 3 :=
    sum_le_sum (fun _ he => (card_le_card inter_subset_left).trans
      (d.cl.1.1.card3 _ (mem_sdiff.mp he).1).le)
  simpa [mul_comm] using sm

theorem side_sub (s : K ⊆ insert f B) (hs : S ∈ comps K) (fs : f ∈ S)
    {C : System α} (hc : C ∈ (comps K).erase S) : C ⊆ B ∧ verts C ⊆ U \ f := by
  obtain ⟨ne,hc⟩ := mem_erase.mp hc
  have dis := disjoint_verts_of_comps hc hs ne
  have sf : f ⊆ verts S := fun _ h => mem_verts_of_mem fs h
  have no : f ∉ C := by
    intro cf
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < f.card by rw [d.nf];decide)
    exact disjoint_left.mp dis (mem_verts_of_mem cf hx) (sf hx)
  have cb : C ⊆ B := fun _ he => (mem_insert.mp (s ((isClosedIn_of_mem_comps hc).1 he))).resolve_left
    (fun eq => no (eq ▸ he))
  exact ⟨cb,fun _ hx => mem_sdiff.mpr
    ⟨d.vb (verts_mono cb hx),fun h => disjoint_left.mp dis hx (sf h)⟩⟩

theorem link_limit (s : K ⊆ insert f B) (hs : S ∈ comps K) (fs : f ∈ S) :
    (((comps K).erase S).biUnion (links N)).card ≤ (B \ K).card + 1 := by
  have sb : ((comps K).erase S).biUnion (links N) ⊆ (B \ K) ∪
      (positions (N \ B) (U \ f)).image Sigma.fst := by
    intro e he
    obtain ⟨C,hc,he⟩ := mem_biUnion.mp he
    have out := surviving_links N K (mem_biUnion.mpr ⟨C,mem_of_mem_erase hc,he⟩)
    by_cases eb : e ∈ B
    · exact mem_union_left _ (mem_sdiff.mpr ⟨eb,(mem_sdiff.mp out).2⟩)
    obtain ⟨_,x,hx⟩ := mem_filter.mp he
    exact mem_union_right _ (mem_image.mpr ⟨⟨e,x⟩,mem_sigma.mpr
      ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp out).1,eb⟩,inter_subset_inter (Subset.refl _)
        (d.side_sub s hs fs hc).2 hx⟩,rfl⟩)
  exact ((card_le_card sb).trans (card_union_le _ _)).trans
    (Nat.add_le_add (le_refl _) (card_image_le.trans d.few_off))

theorem impossible (h : FirstQ H) (sz : size N ≤ size H) (rob : Robust N)
    (sm : size (insert f B) + 6 < size H)
    (pool : ∃ V : Finset α, 4 ≤ V.card ∧ Disjoint V U) : False := by
  obtain ⟨K,s,eq,ck⟩ := reduce_critical d.nonempty
  have kn : ∀ e ∈ K, e.Nonempty := fun _ he => d.nonempty _ (s he)
  have hn : ∀ e ∈ N, e.Nonempty := fun _ he => card_pos.mp (by rw [d.lin.card3 _ he];decide)
  obtain ⟨fk,lower⟩ := d.positive s eq
  obtain ⟨S,hs,fs⟩ := mem_biUnion.mp (show f ∈ (comps K).biUnion id by
    rw [biUnion_comps kn];exact fk)
  change f ∈ S at fs
  let L := (comps K).erase S
  have u := (isClosedIn_of_mem_comps hs).1.trans s
  have so : S.erase f ⊆ B := fun _ he => (mem_insert.mp (u (mem_of_mem_erase he))).resolve_left
    (mem_erase.mp he).1
  have one : S \ S.erase f = {f} := by ext;simp;grind
  have few : (S \ S.erase f).card = 1 := by rw [one,card_singleton]
  have sv : verts S ⊆ U := by
    apply (verts_mono u).trans
    rw [verts_insert]
    exact union_subset d.fu d.vb
  obtain ⟨V,nv,dis⟩ := pool
  obtain ⟨Q,hq,pay⟩ := h.marked_pair (show S.erase f ⊆ S from erase_subset _ _) (d.cl.sub so)
    (ck.component kn hs) (component_connected kn hs) (by rw [one];exact mem_singleton_self _)
    d.nf (by omega) (by intro e he ne;rw [one,mem_singleton] at he;contradiction)
    (by have := size_sub u;omega) ⟨V,nv,dis.mono_right sv⟩
  rw [few] at pay
  have net := d.net rob u fs hq
  unfold gap excess at pay
  have main : 6 * value unitCost S ≤ 14 + 2 * ((incidences N S).card : ℤ) := by omega
  have sub : ∀ C ∈ L, C ⊆ B := fun _ hc => (d.side_sub s hs fs hc).1
  choose! c hc using fun C (m : C ∈ L) =>
    exterior_charge h d.lin d.cr d.co rob sz (d.cl.sub (sub _ m))
      (lt_of_le_of_lt (sub C m) d.strict) (ck.component kn (mem_of_mem_erase m))
      (component_connected kn (mem_of_mem_erase m))
  have slots : ∑ C ∈ L, c C ≤ (B \ K).card := by
    rcases L.eq_empty_or_nonempty with empty|ne
    · simp [empty]
    have strict := strict_matching d.co hn d.cr L c ne (fun C m =>
      ⟨nonempty_of_mem_comps (mem_of_mem_erase m),lt_of_le_of_lt (sub _ m) d.strict⟩)
      (fun _ m _ n => disjoint_verts_of_comps (mem_of_mem_erase m) (mem_of_mem_erase n))
      (fun C m => (hc C m).2.1.capacity)
    exact Nat.le_of_lt_succ (strict.trans_le (d.link_limit s hs fs))
  have agg := sum_le_sum (s:=L) fun C m => (hc C m).2.2
  simp only [sum_add_distrib,← mul_sum,← Nat.cast_sum] at agg
  have tot : ∑ C ∈ L, value unitCost C + value unitCost S = value unitCost K :=
    (sum_erase_add _ _ hs).trans (value_sum _ kn)
  have inc : (∑ C ∈ L, (incidences N C).card) + (incidences N S).card ≤ 3 + 3 * (B \ K).card :=
    (sum_erase_add _ _ hs).le.trans ((positions_bound N K).trans (d.boundary s))
  omega

end JSP621.Score.PairCut
