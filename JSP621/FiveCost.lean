module
public import JSP621.FiveRotate

/-! Costs at the seven vertices of the five-edge obstruction. A three
point cover missing only one arm forbids that arm's exterior in every
minimum transversal of the exterior. -/
@[expose] public section
namespace JSP621.Score.FiveFrame
open E757 PA757 Finset Block Obstruction
variable {α : Type*} [DecidableEq α] {N A : System α} {g : ℕ → α}
  {e f T U : Finset α} {P Q S : Finset ℕ} {i : ℕ}

def chosen (g : ℕ → α) (T : Finset α) := seven.filter fun i => g i ∈ T

def hitsAll (S : Finset ℕ) (F : System ℕ) := ∀ r ∈ F, (r ∩ S).Nonempty

instance (S : Finset ℕ) (F : System ℕ) : Decidable (hitsAll S F) := by
  unfold hitsAll; infer_instance

set_option maxHeartbeats 1000000 in
theorem need_three : ∀ S ∈ seven.powerset, hitsAll S five → 3 ≤ S.card := by
  decide +kernel

local notation "B" => (del N (verts A))
local notation "V" => (verts A)
variable (a : FiveFrame N A g)
include a

theorem nonempty : ∀ e ∈ N, e.Nonempty :=
  fun _ he => card_pos.mp (by rw [a.lin.card3 _ he];decide)

theorem chosen_card (T : Finset α) : (chosen g T).card + (T \ V).card = T.card := by
  have sup : seven.image g = V := by rw [←a.label.support,show verts five = seven by decide]
  have eq : (chosen g T).image g = T ∩ V := by
    ext x
    rw [← sup,mem_inter]
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨hi,it⟩ := mem_filter.mp hi
      exact ⟨it,mem_image_of_mem _ hi⟩
    rintro ⟨xt,h⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,xt⟩)
  rw [← card_image_of_injOn (a.inj.mono (coe_subset.mpr
    (show chosen g T ⊆ seven from filter_subset _ _))),eq,add_comm,card_sdiff_add_card_inter]

theorem chosen_covers (hit : IsTransversal A T) : hitsAll (chosen g T) five := by
  intro r hr
  obtain ⟨x,hx⟩ := hit _ (a.label.edge hr)
  obtain ⟨xr,xt⟩ := mem_inter.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp xr
  exact ⟨i,mem_inter.mpr ⟨hi,mem_filter.mpr
    ⟨(show verts five ⊆ seven by decide) (mem_verts_of_mem hr hi),xt⟩⟩⟩

omit a in
theorem exterior_hit (hit : IsTransversal B T) : IsTransversal B (T \ V) := by
  intro e he
  obtain ⟨x,hx⟩ := hit e he
  obtain ⟨xe,xt⟩ := mem_inter.mp hx
  exact ⟨x,mem_inter.mpr ⟨xe,mem_sdiff.mpr ⟨xt,disjoint_left.mp (mem_filter.mp he).2 xe⟩⟩⟩

theorem lower : tau B + 4 ≤ tau N := by
  obtain ⟨e,⟨he,xe⟩,_⟩ := a.arm (show 0 ∈ rim by decide)
  obtain ⟨en,ea⟩ := mem_sdiff.mp he
  obtain ⟨T,ht,_⟩ := exists_tauSet (E:=N.erase e) fun _ h => a.nonempty _ (mem_of_mem_erase h)
  have inside := a.chosen_covers (T:=T) fun _ h =>
    ht.1 _ (mem_erase.mpr ⟨fun q => ea (q ▸ h),a.sub h⟩)
  have outside := exterior_hit (T:=T) (N:=N) (A:=A) fun _ h =>
    ht.1 _ (mem_erase.mpr ⟨fun q => disjoint_left.mp (mem_filter.mp h).2
      (q.symm ▸ xe) (a.point (by decide : 0 ∈ rim)).1,(mem_filter.mp h).1⟩)
  have := tau_le_card outside
  have := need_three (chosen g T) (mem_powerset.mpr (filter_subset _ _)) inside
  have := a.chosen_card T
  have := a.crit _ en
  have := ht.2
  omega

theorem extend (s : hitsAll S five) (ub : IsTransversal B U)
    (arm : ∀ r ∈ N \ A, (track g r).Nonempty → (track g r ∩ S).Nonempty ∨ (r ∩ U).Nonempty) :
    IsTransversal N (U ∪ S.image g) := by
  intro r hr
  by_cases ha : r ∈ A
  · rw [← a.label.eq] at ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
    obtain ⟨i,hi⟩ := s q hq
    obtain ⟨iq,is⟩ := mem_inter.mp hi
    exact ⟨g i,mem_inter.mpr ⟨mem_image_of_mem _ iq,mem_union_right _ (mem_image_of_mem _ is)⟩⟩
  have en := mem_sdiff.mpr ⟨hr,ha⟩
  by_cases dis : Disjoint r V
  · obtain ⟨x,hx⟩ := ub r (mem_filter.mpr ⟨hr,dis⟩)
    exact ⟨x,inter_subset_inter (Subset.refl _) subset_union_left hx⟩
  obtain ⟨x,xr,xa⟩ := not_disjoint_iff.mp dis
  obtain ⟨i,hi,rfl⟩ := a.rim_of_external en xr xa
  rcases arm _ en ⟨i,mem_filter.mpr ⟨hi,xr⟩⟩ with ⟨j,hj⟩|⟨y,hy⟩
  · obtain ⟨jr,js⟩ := mem_inter.mp hj
    exact ⟨g j,mem_inter.mpr ⟨(mem_filter.mp jr).2,mem_union_right _ (mem_image_of_mem _ js)⟩⟩
  exact ⟨y,inter_subset_inter (Subset.refl _) subset_union_left hy⟩

theorem four (s : hitsAll S five) (n : S.card ≤ 4) (all : hitsAll S (groups N A g)) :
    tau N = tau B + 4 := by
  obtain ⟨U,hu,_⟩ := exists_tauSet (E:=B) fun _ h => a.nonempty _ (mem_filter.mp h).1
  have tr := a.extend s hu.1 fun r hr ne => Or.inl (all _ (group_iff.mpr ⟨ne,r,hr,rfl⟩))
  exact le_antisymm (((tau_le_card tr).trans (card_union_le _ _)).trans
    (Nat.add_le_add hu.2.le (card_image_le.trans n))) a.lower

theorem locked (s : hitsAll S five) (n : S.card ≤ 3) (rest : hitsAll S ((groups N A g).erase P))
    (he : e ∈ N \ A) (ep : track g e = P) (hu : IsTauSet B U) : Disjoint e U := by
  by_contra bad
  have tr : IsTransversal N (U ∪ S.image g) := by
    apply a.extend s hu.1
    intro r hr ne
    have gr : track g r ∈ groups N A g := group_iff.mpr ⟨ne,r,hr,rfl⟩
    by_cases eq : track g r = P
    · have same := (a.edge_for gr).unique ⟨hr,rfl⟩ ⟨he,ep.trans eq.symm⟩
      obtain ⟨x,xe,xu⟩ := not_disjoint_iff.mp bad
      exact Or.inr ⟨x,mem_inter.mpr ⟨same.symm ▸ xe,xu⟩⟩
    exact Or.inl (rest _ (mem_erase.mpr ⟨eq,gr⟩))
  have := ((tau_le_card tr).trans (card_union_le _ _)).trans (Nat.add_le_add hu.2.le
    (card_image_le.trans n))
  have := a.lower
  omega

end JSP621.Score.FiveFrame
