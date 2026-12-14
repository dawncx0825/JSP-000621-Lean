module
public import JSP621.FiveTwo
public import JSP621.PairCutSum

/-! For the perfect matching, only two distinct outside contacts
are needed. They exist by the cut condition. The third arm is charged
as an ordinary restored contact, even if its point repeats. -/
@[expose] public section
namespace JSP621.Score.FiveFrame
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {N A H : System α} {g : ℕ → α}
  {e : Finset α} {x : α}
local notation "B" => (del N (verts A))
local notation "V" => (verts A)
local notation "U" => (verts N \ verts A)
local notation "E" => ((N \ B) \ A)
variable (a : FiveFrame N A g)
include a

theorem base_removed : A ⊆ N \ B := by
  intro e he
  obtain ⟨x,hx⟩ := a.nonempty _ (a.sub he)
  exact mem_sdiff.mpr ⟨a.sub he,fun eb => disjoint_left.mp (mem_filter.mp eb).2 hx
    (mem_verts_of_mem he hx)⟩

theorem part_of_arm (he : e ∈ E) : track g e ∈ groups N A g := by
  obtain ⟨he,ea⟩ := mem_sdiff.mp he
  obtain ⟨en,eb⟩ := mem_sdiff.mp he
  have old := mem_sdiff.mpr ⟨en,ea⟩
  obtain ⟨x,xe,xv⟩ := not_disjoint_iff.mp (show ¬ Disjoint e V from
    fun dis => eb (mem_filter.mpr ⟨en,dis⟩))
  obtain ⟨i,hi,rfl⟩ := a.rim_of_external old xe xv
  exact group_iff.mpr ⟨⟨i,mem_filter.mpr ⟨hi,xe⟩⟩,e,old,rfl⟩

theorem group_count : (E).card = (groups N A g).card := by
  have eq : (E).image (track g) = groups N A g := by
    ext P
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact a.part_of_arm he
    intro hp
    obtain ⟨⟨i,hi⟩,e,he,rfl⟩ := group_iff.mp hp
    obtain ⟨en,ea⟩ := mem_sdiff.mp he
    obtain ⟨ir,ie⟩ := mem_filter.mp hi
    exact mem_image.mpr ⟨e,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨en,fun eb =>
      disjoint_left.mp (mem_filter.mp eb).2 ie (a.point ir).1⟩,ea⟩,rfl⟩
  rw [← eq]
  symm
  apply card_image_of_injOn
  intro e he r hr same
  have old : ∀ i ∈ E, i ∈ N \ A := fun _ h =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩
  exact (a.edge_for (a.part_of_arm hr)).unique ⟨old e he,same⟩ ⟨old r hr,rfl⟩

theorem perfect_counts (eq : doubles N A g = {{0,3},{2,5},{1,4}}) :
    (B).card + 8 = N.card ∧ (positions (N \ B) U).card ≤ 3 := by
  have full : groups N A g = {{0,3},{2,5},{1,4}} := by rw [a.groups_eq,eq];decide
  have ec := a.group_count
  rw [full,show ({{0,3},{2,5},{1,4}} : System ℕ).card = 3 by decide] at ec
  constructor
  · have := card_sdiff_add_card_eq_card a.base_removed
    have := card_sdiff_add_card_eq_card (del_subset N V)
    have := a.card
    omega
  rw [positions,card_sigma,←sum_sdiff (f:=fun e => (e ∩ U).card) a.base_removed]
  have zero : ∑ e ∈ A, (e ∩ U).card = 0 := by
    apply sum_eq_zero
    intro e he
    exact card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr
      fun _ hx h => (mem_sdiff.mp h).2 (mem_verts_of_mem he hx)))
  rw [zero,add_zero]
  have lim : ∑ e ∈ E, (e ∩ U).card ≤ ∑ _e ∈ E, 1 := by
    apply sum_le_sum
    intro e he
    have g1 := a.part_of_arm he
    have tr := a.off_size (mem_sdiff.mpr
      ⟨(mem_sdiff.mp (mem_sdiff.mp he).1).1,(mem_sdiff.mp he).2⟩)
    rw [full,←eq] at g1
    have := (mem_filter.mp g1).2
    exact (card_le_card (show e ∩ U ⊆ e \ V from fun _ h => mem_sdiff.mpr
      ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).2⟩)).trans (by omega)
  simpa [ec] using lim

theorem no_perfect (h : FirstQ H) (sz : size N ≤ size H) (rob : Robust N)
    (val : value unitCost N = 3) (eq : doubles N A g = {{0,3},{2,5},{1,4}}) : False := by
  obtain ⟨cost,lock⟩ := a.perfect eq
  obtain ⟨edges,few⟩ := a.perfect_counts eq
  have pts : (U).card + 7 = (verts N).card := by
    rw [← a.points,card_sdiff_add_card_eq_card (verts_mono a.sub)]
  rw [ordinary_value] at val
  have bn : (B).Nonempty := by
    by_contra! empty
    rw [empty,tau_empty] at cost
    omega
  have rem : (N \ B).Nonempty := card_pos.mp (by
    have := card_sdiff_add_card_eq_card (del_subset N V)
    omega)
  have cut := (a.crit.cutFree a.nonempty a.co).2 (N \ B) B rem bn sdiff_disjoint
    (sdiff_union_of_subset (del_subset _ _))
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp cut
  let f : Finset α := {x,y}
  have pair : f ⊆ verts (N \ B) ∩ verts B := insert_subset hx (singleton_subset_iff.mpr hy)
  have vb : verts B ⊆ U := fun _ hv => mem_sdiff.mpr
    ⟨verts_mono (del_subset _ _) hv,disjoint_left.mp (disjoint_verts_del _ _) hv⟩
  have paid := pair.trans inter_subset_left
  have fu := (pair.trans inter_subset_right).trans vb
  have off : ∀ T, IsTauSet B T → Disjoint f T := by
    intro T ht
    apply disjoint_left.mpr
    intro v hv vt
    obtain ⟨e,he,ve⟩ := in_verts_iff.mp (paid hv)
    have ea : e ∉ A := fun ea => (mem_sdiff.mp (fu hv)).2 (mem_verts_of_mem ea ve)
    exact disjoint_left.mp (lock _ (a.part_of_arm (mem_sdiff.mpr ⟨he,ea⟩)) e
      (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,ea⟩) rfl T ht) ve vt
  have cl : ClassQ B := by
    have sub := singleton_subset_iff.mpr (a.point (by decide : 0 ∈ rim)).1
    exact (a.del_ok _ (by decide : 0 ∈ rim)).1.sub
      (fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.mono_right sub⟩)
  have d : PairCut N B U f :=
    ⟨a.lin,a.co,a.crit,del_subset _ _,⟨del_subset _ _,not_subset.mpr
      (by obtain ⟨e,he⟩ := rem;exact ⟨e,mem_sdiff.mp he⟩)⟩,cl,vb,card_pair ne,
      fu,paid,few,off,by unfold ambient;omega⟩
  refine d.impossible h sz rob ?_ ⟨V,by rw [a.points];decide,disjoint_sdiff_self_right⟩
  have vc : verts (insert f B) ⊆ U := by rw [verts_insert];exact union_subset fu vb
  have := card_le_card vc
  have := card_insert_le f B
  unfold size at sz ⊢
  omega

theorem normalize (h : FirstQ H) (sz : size N ≤ size H) (rob : Robust N)
    (val : value unitCost N = 3) :
    ∃ l : ℕ → α, FiveFrame N A l ∧ (doubles N A l = ∅ ∨ doubles N A l = {{0,3}}) := by
  obtain ⟨l,b,e|e|e|e|e⟩ := a.classify
  · exact ⟨l,b,Or.inl e⟩
  · exact ⟨l,b,Or.inr e⟩
  · exact (b.no_opposite e).elim
  · exact (b.no_near e).elim
  exact (b.no_perfect h sz rob val e).elim

end JSP621.Score.FiveFrame
