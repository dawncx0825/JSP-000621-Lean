module
public import JSP621.GridBuild
public import JSP621.GridSum

/-! The triple component in the second splitting cuts the pair
component of the first in at most one point. The letter on this
side has a third incidence in the original system and therefore
survives in the exterior. No incidence at the other end is required. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {H N A B : System α} {g : ℕ → α}
  {u b c d e : α} {V : Finset α}

theorem GridData.incompatible (d1 : GridData H N B {b,c} {b,u} {c,d,e} V)
    (d2 : GridData H N B {b,c} {b,d} {c,u,e} V) (uv : u ∈ verts B) : False := by
  let K := insert ({b,u} : Finset α) (insert {c,d,e} B)
  let L := insert ({b,d} : Finset α) (insert {c,u,e} B)
  obtain ⟨cr,s1⟩ := d1.split
  have s2 := d2.split.2
  obtain ⟨C,hc,pc⟩ := mem_biUnion.mp (show ({b,u} : Finset α) ∈ (comps K).biUnion id by
    rw [biUnion_comps d1.nonempty];exact mem_insert_self _ _)
  obtain ⟨D,hd,td⟩ := mem_biUnion.mp (show ({c,u,e} : Finset α) ∈ (comps L).biUnion id by
    rw [biUnion_comps d2.nonempty];exact mem_insert_of_mem (mem_insert_self _ _))
  have cc := isClosedIn_of_mem_comps hc
  have cd := isClosedIn_of_mem_comps hd
  have bn : b ∉ verts D := fun hv => s2 D hd (cd.2 _ (mem_insert_self _ _)
    (not_disjoint_iff.mpr ⟨b,mem_insert_self _ _,hv⟩)) td
  have same : (C ∩ D).Nonempty := by
    obtain ⟨f,hf,uf⟩ := in_verts_iff.mp uv
    exact ⟨f,mem_inter.mpr
      ⟨cc.2 _ (mem_insert_of_mem (mem_insert_of_mem hf))
        (not_disjoint_iff.mpr ⟨u,uf,mem_verts_of_mem pc (by simp)⟩),
       cd.2 _ (mem_insert_of_mem (mem_insert_of_mem hf))
        (not_disjoint_iff.mpr ⟨u,uf,mem_verts_of_mem td (by simp)⟩)⟩⟩
  have rest : (C \ D).Nonempty := ⟨_,mem_sdiff.mpr ⟨pc,fun pd =>
    bn (mem_verts_of_mem pd (mem_insert_self _ _))⟩⟩
  have small : verts (C \ D) ∩ verts (C ∩ D) ⊆ {u} := by
    intro x hx
    obtain ⟨xr,xa⟩ := mem_inter.mp hx
    have xd := verts_mono (show C ∩ D ⊆ D from inter_subset_right) xa
    obtain ⟨f,hf,xf⟩ := in_verts_iff.mp xr
    obtain ⟨fc,fd⟩ := mem_sdiff.mp hf
    rcases mem_insert.mp (cc.1 fc) with rfl|fb
    · exact (mem_insert.mp xf).resolve_left fun eq => bn (eq ▸ xd)
    have old := (mem_insert.mp fb).resolve_left fun eq => s1 C hc pc (eq ▸ fc)
    exact (fd (cd.2 _ (mem_insert_of_mem (mem_insert_of_mem old))
      (not_disjoint_iff.mpr ⟨x,xf,xd⟩))).elim
  have cf := (cr.component d1.nonempty hc).cutFree
    (fun _ he => d1.nonempty _ (cc.1 he)) (component_connected d1.nonempty hc)
  have big := cf.2 _ _ rest same (sdiff_disjoint.mono_right inter_subset_right) (sdiff_union_inter _ _)
  have := (card_le_card small).trans (card_singleton _).le
  omega

namespace FiveFrame
local notation "R" => del N (verts A)

theorem no_rectangle (a : FiveFrame N A g) (single : doubles N A g = ∅)
    (p0 : offPair N A g 0 = {u,b})
    (d1 : GridData H N R {b,c} {b,u} {c,d,e} (verts A))
    (d2 : GridData H N R {b,c} {b,d} {c,u,e} (verts A)) : False := by
  have g0 : ({0} : Finset ℕ) ∈ groups N A g := by rw [a.groups_eq,single];decide
  obtain ⟨sz,dis,h⟩ := a.single g0
  have up : u ∈ offPair N A g 0 := p0.symm ▸ mem_insert_self _ _
  have hi := a.outside_high (mem_sdiff.mp h).1
    ⟨g 0,mem_inter.mpr ⟨mem_insert_self _ _,(a.point (by decide)).1⟩⟩
    (mem_insert_of_mem up) (disjoint_left.mp dis up)
  have ub : u ≠ b := by
    rintro rfl
    simp [p0] at sz
  have uc : u ≠ c := fun eq => disjoint_left.mp d1.sep
    (show u ∈ ({b,u} : Finset α) by simp) (eq.symm ▸ mem_insert_self _ _)
  have us : u ∈ ({b,u} : Finset α) := by simp
  have old := d1.restore u (mem_verts_of_mem (mem_insert_self _ _) us) (by simp [ub,uc])
  rw [ite_eq_left (mem_union_left _ us)] at old
  have := split_degree (del_subset N (verts A)) u
  exact d1.incompatible d2 (mem_verts_of_deg_pos (by omega))

end FiveFrame
end JSP621.Score
