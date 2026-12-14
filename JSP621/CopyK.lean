module
public import JSP621.CopyJoin

/-! A labeled K cannot occur as the union. Every one of its six
common vertices already has degree three. Any further incident edge
would require a smaller copy in K avoiding that vertex. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction Obstruction.Overlap
variable {α : Type*} [DecidableEq α] {N U : System α} {f : ℕ → α}

private theorem K_points : verts K = nine := by decide +kernel

private theorem K_drop (d : Label K U f) (sub : U ⊆ N)
    (close : ∀ i ∈ nine \ Obstruction.contacts, ∀ e ∈ N, f i ∈ e → e ∈ U)
    (hl : IsL3 N) (cr : Critical N) : False := by
  let t : Finset ℕ := {0,3,8}
  have ht : t ∈ K := by decide
  have save := cr _ (sub (d.edge ht))
  obtain ⟨T,hT,_⟩ := exists_tauSet (E:=N.erase (t.image f))
    (fun e he => card_pos.mp (by rw [hl.card3 e (mem_of_mem_erase he)];decide))
  let R := nine.filter (fun i => f i ∈ T)
  have red : covers reduced R := by
    intro r hr
    obtain ⟨ne,rk⟩ := mem_erase.mp hr
    have rne : r.image f ≠ t.image f := fun eq => ne (d.edge_inj rk ht eq)
    obtain ⟨x,hx⟩ := hT.1 _ (mem_erase.mpr ⟨rne,sub (d.edge rk)⟩)
    obtain ⟨xe,xt⟩ := mem_inter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp xe
    exact ⟨i,mem_inter.mpr ⟨hi,mem_filter.mpr ⟨K_points ▸ mem_verts_of_mem rk hi,xt⟩⟩⟩
  obtain ⟨S,_,kept,le,hit⟩ := K_redundant (filter_subset _ _) red
  let M := (T \ R.image f) ∪ S.image f
  have cover : IsTransversal N M := by
    intro e he
    by_cases eu : e ∈ U
    · rw [← d.eq] at eu
      obtain ⟨r,hr,rfl⟩ := mem_image.mp eu
      obtain ⟨i,hi⟩ := hit r hr
      exact ⟨f i,mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hi).1,
        mem_union_right _ (mem_image_of_mem _ (mem_inter.mp hi).2)⟩⟩
    obtain ⟨x,hx⟩ := hT.1 e (mem_erase.mpr ⟨fun eq => eu (eq.symm ▸ d.edge ht),he⟩)
    obtain ⟨xe,xt⟩ := mem_inter.mp hx
    refine ⟨x,mem_inter.mpr ⟨xe,?_⟩⟩
    by_cases inside : x ∈ R.image f
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp inside
      have c : i ∈ Obstruction.contacts := by
        by_contra no
        exact eu (close i (mem_sdiff.mpr ⟨(mem_filter.mp hi).1,no⟩) e he xe)
      exact mem_union_right _ (mem_image_of_mem _ (kept (mem_inter.mpr ⟨hi,c⟩)))
    exact mem_union_left _ (mem_sdiff.mpr ⟨xt,inside⟩)
  have rs : R.image f ⊆ T := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  have inj : Set.InjOn f ↑R := d.inj.mono (coe_subset.mpr
    (show R ⊆ verts K by rw [K_points];exact filter_subset _ _))
  have := card_sdiff_add_card_eq_card rs
  rw [card_image_of_injOn inj] at this
  have := (tau_le_card cover).trans (card_union_le _ _)
  have := card_image_le (f:=f) (s:=S)
  have := hT.2
  change S.card ≤ R.card at le
  omega

theorem Label.not_K (d : Label K U f) (sub : U ⊆ N)
    (avoid : ∀ v ∈ verts U, 4 ≤ deg N v → ∃ W ⊆ del U {v}, Copy W)
    (hl : IsL3 N) (cr : Critical N) : False := by
  apply K_drop d sub _ hl cr
  intro i hi e he ie
  have ik : i ∈ verts K := K_points.symm ▸ (mem_sdiff.mp hi).1
  by_contra eu
  have s : U ⊆ N.erase e := fun _ h => mem_erase.mpr ⟨fun eq => eu (eq ▸ h),sub h⟩
  have high : 4 ≤ deg N (f i) := by
    have dg : deg U (f i) = 3 := (d.degree ik).symm.trans (K_common.1 i hi)
    have := E757.deg_mono s (f i)
    have := E757.deg_erase_add_one he ie
    omega
  obtain ⟨W,sw,w⟩ := avoid (f i) (d.vertex ik) high
  obtain ⟨D,sd,l⟩ := d.pull (sw.trans (del_subset _ _))
  have mem : i ∈ verts D :=
    K_common.2 D (mem_powerset.mpr sd) (by rw [l.card];exact w.count) (l.shape w) hi
  exact disjoint_left.mp (disjoint_verts_del _ _) (verts_mono sw (l.vertex mem))
    (mem_singleton_self _)

end JSP621.Score
