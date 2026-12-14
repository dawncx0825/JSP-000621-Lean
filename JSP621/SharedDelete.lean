module
public import JSP621.SharedRow
public import JSP621.RimRobust

/-! The three common vertices saturate their stars in the two
obstructions. A row of a three-hit block would meet the common
triple and both arms of the deleted point, which is impossible
because all surviving edges at a common vertex lie on one side. -/
@[expose] public section
namespace JSP621.Score.SharedRow
open E757 PA757 Finset Block Obstruction
variable {α : Type*} [DecidableEq α] {H G A D : System α}
  {T e : Finset α} {g : ℕ → α} {x y : α}

local notation "N" => (insert T G)
local notation "B" => (del (insert T G) (singleton x))

private theorem side_miss {J K L : System α} {R : Finset α}
    (lin : IsL3 L) (s : K ⊆ L) (eq : verts J ∩ verts K = T)
    (tk : T ∈ K) (hx : x ∈ T) (dx : deg K x = 2)
    (rj : R ∈ J) (xo : x ∉ R) (hit : ∀ e ∈ L, x ∈ e → (e ∩ R).Nonempty) : False := by
  have pos : ((K.filter (x ∈ ·)).erase T).Nonempty := by
    rw [←card_pos,card_erase_of_mem (mem_filter.mpr ⟨tk,hx⟩)]
    change 0 < deg K x - 1
    omega
  obtain ⟨e,he⟩ := pos
  obtain ⟨ne,h⟩ := mem_erase.mp he
  obtain ⟨ek,xe⟩ := mem_filter.mp h
  obtain ⟨z,hz⟩ := hit e (s ek) xe
  obtain ⟨ze,zr⟩ := mem_inter.mp hz
  have zt : z ∈ T := eq ▸ mem_inter.mpr ⟨mem_verts_of_mem rj zr,mem_verts_of_mem ek ze⟩
  have same := card_le_one.mp (lin.linear _ (s ek) _ (s tk) ne) _
    (mem_inter.mpr ⟨xe,hx⟩) _ (mem_inter.mpr ⟨ze,zt⟩)
  exact xo (same.symm ▸ zr)

variable (d : SharedRow H G A D T g)
include d

theorem star_side (hx : x ∈ T) (he : e ∈ N) (xe : x ∈ e) : e ∈ A ∨ e ∈ D := by
  by_cases ea : e ∈ A
  · exact Or.inl ea
  exact Or.inr (d.tip (mem_sdiff.mpr ⟨he,ea⟩) hx xe).1

private theorem no_base (hx : x ∈ T) {k : Fin 3} {p : ℕ → α} (b : LowBase N B x k p) :
    False := by
  have ok := d.tr.erase hx
  have host := d.tr.host d.first d.rob ok
  have sm : size N < size H := by have := d.tr.small;omega
  obtain ⟨da,dd,dn⟩ := d.degrees x hx
  have miss := host.no_missing d.first sm ok dn b
  rcases b.classification miss with six|three
  · exact b.no_six six d.tr d.first d.rob
  obtain ⟨_,_,R,rb,hit,_⟩ := b.high_row miss three
  have rn := (mem_filter.mp rb).1
  have xo : x ∉ R := disjoint_singleton_right.mp (mem_filter.mp rb).2
  have all : ∀ e ∈ N, x ∈ e → (e ∩ R).Nonempty := fun e he xe =>
    hit _ (mem_sdiff.mpr ⟨he,fun h => b.fresh (mem_verts_of_mem h xe)⟩)
  obtain ⟨y,hy⟩ := all T (mem_insert_self _ _) hx
  obtain ⟨yt,yr⟩ := mem_inter.mp hy
  rcases d.star_side yt rn yr with rj|rj
  · exact side_miss d.tr.linear d.sd d.vd d.td hx dd rj xo all
  exact side_miss d.tr.linear d.sub ((inter_comm _ _).trans d.vd) d.ta hx da rj xo all

theorem delete (hx : x ∈ T) :
    Compatible B ∧ tau N = tau B + 1 ∧ Critical B ∧ Connected B ∧ value unitCost B = 2 := by
  have ok := d.tr.erase hx
  have h := d.tr.host d.first d.rob ok
  have sm : size N < size H := by have := d.tr.small;omega
  have small := (size_sub (del_subset N {x})).trans_lt sm
  have xn := mem_verts_of_mem (mem_insert_self T G) hx
  obtain ⟨da,_,dn⟩ := d.degrees x hx
  obtain ⟨cr,val,_,_,_,cut,_⟩ := h.clean_of_no_boundary xn dn
    (d.first.joint.no_boundary d.first ok small.le)
  have xa := mem_verts_of_mem d.ta hx
  have co := (d.cp.spans d.tr.linear d.sub ok xa da).connected h.co h.hn h.cr dn cr
  refine ⟨?_,cut.drop,cr,co,val⟩
  rcases h.compatible_or_base d.first d.first.joint sm ok xn dn co with yes|⟨k,p,b⟩
  · exact yes
  exact (d.no_base hx b).elim

theorem no_near (hx : x ∈ T) : ¬ NearLow N x := by
  intro near
  have h := d.tr.host d.first d.rob (d.tr.erase hx)
  obtain ⟨k,p,b⟩ := h.near_base (d.degrees x hx).2.2 (mem_verts_of_mem (mem_insert_self T G) hx)
    near (d.delete hx).2.2.2.1
  exact d.no_base hx b

theorem high (hx : x ∈ T) (he : e ∈ N) (xe : x ∈ e) (ye : y ∈ e) : 3 ≤ deg N y := by
  by_cases eq : x = y
  · exact eq ▸ (d.degrees x hx).2.2.ge
  by_contra! low
  exact d.no_near hx ⟨e,he,xe,y,ye,eq,by omega⟩

theorem blank (hx : x ∈ T) : Blank B := by
  have ok := d.tr.erase hx
  have h := d.tr.host d.first d.rob ok
  have sm : size N < size H := by have := d.tr.small;omega
  have xn := mem_verts_of_mem (mem_insert_self T G) hx
  rcases h.blank_or_base d.first d.first.joint sm ok xn (d.degrees x hx).2.2
      (d.delete hx).2.2.2.1 with yes|⟨k,p,b⟩
  · exact yes
  exact (d.no_base hx b).elim

theorem robust (hx : x ∈ T) : Robust B :=
  d.tr.robust_of_blank d.first d.rob (d.tr.erase hx) (mem_verts_of_mem (mem_insert_self T G) hx)
    (d.degrees x hx).2.2 (d.delete hx).2.2.2.1 (d.blank hx)

end JSP621.Score.SharedRow
