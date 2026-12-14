module
public import JSP621.EssentialClean

/-! The degree deficit of a circuit and propagation from a cubic point,
Liu §9. Only the local low-neighbour exclusion is needed here. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {N C : System α}

structure CubicShell (N C : System α) : Prop where
  lin : IsL3 N
  circuit : Circuit N C
  gap : (verts C).card = C.card + 1
  cubic : ∀ x ∈ verts C, deg N x = 3
  apart : ∀ e ∈ N \ C, (e ∩ verts C).card ≤ 1

namespace Circuit

theorem joined (c : Circuit N C) : Connected C := by
  refine ⟨c.ne,?_⟩
  intro A B na nb d eq
  have ha := c.minimal A (by rw [←eq]; exact
    ⟨subset_union_left,fun s => by
      obtain ⟨e,he⟩ := nb
      exact disjoint_right.mp d he (s (mem_union_right _ he))⟩) na
  have hb := c.minimal B (by rw [←eq]; exact
    ⟨subset_union_right,fun s => by
      obtain ⟨e,he⟩ := na
      exact disjoint_left.mp d he (s (mem_union_left _ he))⟩) nb
  have b := c.bad
  rw [←eq,verts_union,card_union_of_disjoint d] at b
  have := card_union_add_card_inter (verts A) (verts B)
  omega

theorem three_low (c : Circuit N C) (lin : IsL3 N)
    (gap : (verts C).card = C.card + 1) (hi : ∀ x ∈ verts C, deg N x ≤ 3) :
    ((verts C).filter fun x => deg C x = 2).card = 3 := by
  have lc : IsL3 C := ⟨fun e he => lin.card3 e (c.sub he),
    fun e he f hf => lin.linear e (c.sub he) f (c.sub hf)⟩
  have eq : (∑ x ∈ verts C, (deg C x + if deg C x = 2 then 1 else 0)) =
      ∑ _x ∈ verts C, 3 := by
    apply sum_congr rfl
    intro x hx
    have := c.min_deg lin hx
    have := (E757.deg_mono c.sub x).trans (hi x hx)
    split <;> omega
  rw [sum_add_distrib,←sum_filter,sum_deg_eq lc,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at eq
  omega

theorem large (c : Circuit N C) (lin : IsL3 N) : 5 ≤ (verts C).card := by
  obtain ⟨e,he⟩ := c.ne
  have sub : e ⊆ verts C := fun _ h => mem_verts_of_mem he h
  have ce := lin.card3 e (c.sub he)
  have ne : (C.erase e).Nonempty := by
    have := c.bad
    have := card_le_card sub
    exact card_pos.mp (by rw [card_erase_of_mem he];omega)
  obtain ⟨f,hf⟩ := ne
  obtain ⟨dif,hf⟩ := mem_erase.mp hf
  have cf := lin.card3 f (c.sub hf)
  have := lin.linear f (c.sub hf) e (c.sub he) dif
  have := card_union_add_card_inter f e
  have := card_le_card (union_subset (show f ⊆ verts C from fun _ h => mem_verts_of_mem hf h) sub)
  omega

theorem propagate (c : Circuit N C) (lin : IsL3 N)
    (gap : (verts C).card = C.card + 1) (hi : ∀ x ∈ verts C, deg N x ≤ 3)
    (step : ∀ x ∈ verts C, deg N x = 3 → ¬ NearLow N x) :
    ∀ x ∈ verts C, deg N x = 3 := by
  have num := c.three_low lin gap hi
  have far := c.large lin
  obtain ⟨v,hv⟩ := sdiff_nonempty.mpr
    (show ¬ verts C ⊆ (verts C).filter (fun x => deg C x = 2) from
      fun h => by have := card_le_card h;omega)
  obtain ⟨hv,neq⟩ := mem_sdiff.mp hv
  have dv : deg N v = 3 := by
    have n : deg C v ≠ 2 := fun e => neq (mem_filter.mpr ⟨hv,e⟩)
    have := c.min_deg lin hv
    have := E757.deg_mono c.sub v
    have := hi v hv
    omega
  let A := C.filter (fun e => ∀ x ∈ e, deg N x = 3)
  have same : ∀ e ∈ C, ∀ x ∈ e, deg N x = 3 → e ∈ A := by
    intro e he x hx dx
    refine mem_filter.mpr ⟨he,fun y hy => ?_⟩
    have := hi y (mem_verts_of_mem he hy)
    by_contra neq
    exact step x (mem_verts_of_mem he hx) dx
      ⟨e,c.sub he,hx,y,hy,fun eq => neq (eq ▸ dx),by omega⟩
  obtain ⟨e,he,ve⟩ := in_verts_iff.mp hv
  have ne : A.Nonempty := ⟨e,same e he v ve dv⟩
  have sub : A ⊆ C := filter_subset _ _
  have full : C ⊆ A := by
    by_contra no
    have n := c.joined.2 A (C \ A) ne (sdiff_nonempty.mpr no)
      disjoint_sdiff_self_right (union_sdiff_of_subset sub)
    obtain ⟨x,hx⟩ := card_pos.mp n
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    obtain ⟨f,hf,xf⟩ := in_verts_iff.mp hx
    obtain ⟨g,hg,xg⟩ := in_verts_iff.mp hy
    exact (mem_sdiff.mp hg).2 (same g (mem_sdiff.mp hg).1 x xg ((mem_filter.mp hf).2 x xf))
  intro x hx
  obtain ⟨f,hf,xf⟩ := in_verts_iff.mp hx
  exact (mem_filter.mp (full hf)).2 _ xf

end Circuit
end JSP621.Score
