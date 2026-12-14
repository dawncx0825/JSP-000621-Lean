module
public import JSP621.SharedHub
public import JSP621.HubExternal

/-! A marked five-edge side and one ordinary side (§15.1).
Prescribe just the two non-spoke links on the ordinary side. Its minimum
already covers the opposite row, even if that row itself is a deleted link.
The two remaining spokes can be covered on the five-edge side. -/
@[expose] public section
namespace JSP621.Score.SharedRow
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {H G A D K S Y : System α} {T : Finset α}
  {g : ℕ → α} {c : System α → ℕ}
local notation "N" => (insert T G)
local notation "U" => ({g 6,g 0,g 1} : Finset α)
local notation "V" => ({g 6,g 2,g 3} : Finset α)
local notation "W" => ({g 6,g 4,g 5} : Finset α)
local notation "R" => ({g 1,g 3,g 5} : Finset α)
local notation "P" => ({U,V,W} : System α)
variable (d : SharedRow H G A D T g)
  (k : SharedCost (insert T G) K S T (g 6) c)
include d k

theorem hub_removed : P ⊆ N \ K := by
  have miss : ∀ e ∈ A, g 6 ∈ e → e ∈ N \ K := fun e he h => mem_sdiff.mpr
    ⟨d.sub he,fun ek => disjoint_singleton_right.mp (mem_filter.mp (k.sub ek)).2 h⟩
  obtain ⟨u,v,w,_⟩ := d.spokes
  exact insert_subset (miss _ u (by simp)) (insert_subset (miss _ v (by simp))
    (singleton_subset_iff.mpr (miss _ w (by simp))))

theorem off_spokes (cp : Copy S) {e : Finset α} (he : e ∈ (N \ K) \ P) :
    Disjoint e T := by
  refine disjoint_left.mpr ?_
  intro x xe xt
  have sk := (isClosedIn_of_mem_comps k.special).1
  have sn := sk.trans (k.sub.trans (del_subset _ _))
  have lo := cp.low x (mem_verts_of_mem k.ts xt)
  have dn := (d.degrees x xt).2.2
  have sp := split_degree sn x
  have one : deg (N \ S) x ≤ 1 := by omega
  obtain ⟨h,ne⟩ := mem_sdiff.mp he
  have es : e ∈ N \ S := mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun es => (mem_sdiff.mp h).2 (sk es)⟩
  have ex : ∃ f ∈ P, x ∈ f := by
    rw [d.row,mem_insert,mem_insert,mem_singleton] at xt
    rcases xt with rfl|rfl|rfl
    · exact ⟨U,by simp,by simp⟩
    · exact ⟨V,by simp,by simp⟩
    exact ⟨W,by simp,by simp⟩
  obtain ⟨f,hf,xf⟩ := ex
  obtain ⟨fn,fk⟩ := mem_sdiff.mp (d.hub_removed k hf)
  have fs := mem_sdiff.mpr (show f ∈ N ∧ f ∉ S from ⟨fn,fun fs => fk (sk fs)⟩)
  have eq := card_le_one.mp one _ (mem_filter.mpr ⟨es,xe⟩) _ (mem_filter.mpr ⟨fs,xf⟩)
  exact ne (eq.symm ▸ hf)

theorem no_double (_four : deg N (g 6) = 4)
    (ex : value unitCost S = 3 ∧ Copy S ∧ S.card = 5 ∧ Compatible S)
    (vs : verts S ∩ verts A = T) (j : (N \ K).card = 5)
    (one : (comps K).erase S = {Y}) (slots : Slots N Y 2) : False := by
  have yc : Y ∈ comps K := mem_of_mem_erase (one.symm ▸ mem_singleton_self _)
  have yk := (isClosedIn_of_mem_comps yc).1
  have kn : ∀ e ∈ K, e.Nonempty := fun _ he => d.hn _ (del_subset _ _ (k.sub he))
  have split : ∀ e ∈ K, e ∈ S ∨ e ∈ Y := by
    intro e he
    obtain ⟨C,hc,ec⟩ := mem_biUnion.mp (show e ∈ (comps K).biUnion id by
      rw [biUnion_comps kn];exact he)
    by_cases eq : C = S
    · exact .inl (eq ▸ (show e ∈ C from ec))
    have eq' : C = Y := mem_singleton.mp (one ▸ mem_erase.mpr ⟨eq,hc⟩)
    exact .inr (eq' ▸ (show e ∈ C from ec))
  let L := (N \ K) \ P
  have len : L.card ≤ 2 := by
    obtain ⟨uv,uw,vw,_⟩ := d.spoke_ne
    unfold L
    rw [card_sdiff_of_subset (d.hub_removed k),j]
    simp [uv,uw,vw]
  have all : L ⊆ links N Y := by
    intro e he
    obtain ⟨en,ek⟩ := mem_sdiff.mp (mem_sdiff.mp he).1
    have out := d.hub_external k ex.2.1 (mem_sdiff.mp he).1 (d.off_spokes k ex.2.1 he)
    obtain ⟨x,hx,xs⟩ := not_subset.mp out
    obtain ⟨x6,xe⟩ := mem_erase.mp hx
    have xk : x ∈ verts K := by
      rw [k.support]
      exact mem_erase.mpr ⟨x6,mem_verts_of_mem en xe⟩
    obtain ⟨f,hf,xf⟩ := in_verts_iff.mp xk
    have fy := (split f hf).resolve_left (fun fs => xs (mem_verts_of_mem fs xf))
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨en,fun ey => ek (yk ey)⟩,
      ⟨x,mem_inter.mpr ⟨xe,mem_verts_of_mem fy xf⟩⟩⟩
  obtain ⟨B,hb,cover⟩ := slots.capacity _ all len
  have rr : (R ∩ B).Nonempty := by
    by_cases rk : R ∈ K
    · apply hb.1
      apply (split _ rk).resolve_left
      intro rs
      apply d.spoke_row
      rw [←vs]
      exact mem_inter.mpr ⟨mem_verts_of_mem rs (by simp),d.label.vertex (by decide)⟩
    apply cover
    obtain ⟨_,_,_,u,v,w⟩ := d.spoke_ne
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨d.sub d.spokes.2.2.2,rk⟩,by simp [u.symm,v.symm,w.symm]⟩
  have pair : ∃ X, IsTauSet S X ∧
      (g 0 ∈ X ∨ g 1 ∈ B) ∧ (g 2 ∈ X ∨ g 3 ∈ B) ∧ (g 4 ∈ X ∨ g 5 ∈ B) := by
    have compat : ∀ x ∈ T, ∀ y ∈ T, CanPrescribe S {x,y} :=
      fun x hx y hy => ex.2.2.2 x (mem_verts_of_mem k.ts hx) y (mem_verts_of_mem k.ts hy)
    obtain ⟨x,hx⟩ := rr
    obtain ⟨xr,xb⟩ := mem_inter.mp hx
    rw [mem_insert,mem_insert,mem_singleton] at xr
    rcases xr with rfl|rfl|rfl
    · obtain ⟨X,hX,Xs⟩ := compat (g 2) (d.on (by decide)) (g 4) (d.on (by decide))
      exact ⟨X,hX,.inr xb,.inl (Xs (by simp)),.inl (Xs (by simp))⟩
    · obtain ⟨X,hX,Xs⟩ := compat (g 0) (d.on (by decide)) (g 4) (d.on (by decide))
      exact ⟨X,hX,.inl (Xs (by simp)),.inr xb,.inl (Xs (by simp))⟩
    obtain ⟨X,hX,Xs⟩ := compat (g 0) (d.on (by decide)) (g 2) (d.on (by decide))
    exact ⟨X,hX,.inl (Xs (by simp)),.inl (Xs (by simp)),.inr xb⟩
  obtain ⟨X,hX,u,v,w⟩ := pair
  have tr : IsTransversal N (X ∪ B) := by
    intro e he
    by_cases ek : e ∈ K
    · rcases split e ek with es|ey
      · exact isTransversal_mono subset_union_left hX.1 _ es
      exact isTransversal_mono subset_union_right hb.1 _ ey
    by_cases ep : e ∈ P
    · have hit : ∀ a b : α, a ∈ X ∨ b ∈ B →
          (({g 6,a,b} : Finset α) ∩ (X ∪ B)).Nonempty := by
        rintro a b (ha|hb)
        · exact ⟨a,mem_inter.mpr ⟨by simp,mem_union_left _ ha⟩⟩
        exact ⟨b,mem_inter.mpr ⟨by simp,mem_union_right _ hb⟩⟩
      rw [mem_insert,mem_insert,mem_singleton] at ep
      rcases ep with rfl|rfl|rfl
      · exact hit _ _ u
      · exact hit _ _ v
      exact hit _ _ w
    exact isTransversal_mono subset_union_right cover _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he,ek⟩,ep⟩)
  have upper := (tau_le_card tr).trans (card_union_le _ _)
  rw [hX.2,hb.2] at upper
  have cost := k.cost
  rw [tau_eq_sum_comps kn,← add_sum_erase _ _ k.special,one,sum_singleton] at cost
  omega

end JSP621.Score.SharedRow
