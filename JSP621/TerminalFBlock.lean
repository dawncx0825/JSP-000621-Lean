module
public import JSP621.TerminalFTable
public import JSP621.TerminalHubSide
public import JSP621.TerminalFree

/-! The separated low-pair case of Lemma 10. F with the inserted
triple as a spoke or row expands back to a block without any contacts. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Packing FTable
variable {α : Type*} [DecidableEq α] {H G : System α} {f l T e : Finset α} {x y t v : α}

private def addPoint {n : ℕ} (x : α) (g : Fin n → α) : Fin (n+1) → α :=
  Fin.cases x g

omit [DecidableEq α] in
private theorem add_inj {n : ℕ} {g : Fin n → α} (hg : Function.Injective g)
    (hx : ∀ i, g i ≠ x) : Function.Injective (addPoint x g) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [addPoint,hx,Ne.symm (hx _),hg.eq_iff]

private theorem split_spoke (a : Terminal H G f l x y t) (d : TerminalTriple H G T)
    (hub : FHubs (insert T G) v) (count : (insert T G).card = 5) :
    ∃ k : Fin 9 → α, Function.Injective k ∧ k 0 = x ∧ k 1 = y ∧
      ∃ p ∈ F, p.image k = T ∧ (F.erase p).image (image k) = G := by
  obtain ⟨g,hg,rfl,h0,h1,h2,h3,h4⟩ := hub
  have old : ∀ i, g i ∈ verts G := by
    intro i
    rw [← d.support]
    fin_cases i
    · exact mem_verts_of_mem h0 (by simp)
    · exact mem_verts_of_mem h0 (by simp)
    · exact mem_verts_of_mem h0 (by simp)
    · exact mem_verts_of_mem h1 (by simp)
    · exact mem_verts_of_mem h1 (by simp)
    · exact mem_verts_of_mem h2 (by simp)
    · exact mem_verts_of_mem h2 (by simp)
  let k : Fin 9 → α := addPoint x (addPoint y g)
  have hk : Function.Injective k := by
    apply add_inj (add_inj hg (fun i h => disjoint_left.mp a.data.fresh (old i) (by simp [h])))
    intro i
    cases i using Fin.cases with
    | zero => exact a.data.xy.symm
    | succ i =>
      simp only [addPoint,Fin.cases_succ]
      exact fun h => disjoint_left.mp a.data.fresh (old i) (by simp [h])
  have ne : F.image (image k) = insert T G := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro e he
      obtain ⟨r,hr,rfl⟩ := mem_image.mp he
      simp only [F,mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl <;> simp only [image_insert,image_singleton]
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    rw [count,card_image_of_injective _ (image_injective hk)]
    decide
  obtain ⟨p,hp,pt⟩ := mem_image.mp (ne.symm ▸ mem_insert_self T G : T ∈ F.image (image k))
  refine ⟨k,hk,rfl,rfl,p,hp,pt,?_⟩
  rw [image_erase (image_injective hk),ne,pt,erase_insert d.new]

private theorem arm_table {k : Fin 9 → α} (hk : Function.Injective k) {p : Row}
    (s : f.erase x ⊆ p.image k) (fx : x ∈ f) (n : f.card = 3) :
    ∃ A ∈ p.powersetCard 2, A.image k = f.erase x := by
  let A := p.filter (fun i => k i ∈ f.erase x)
  have eq : A.image k = f.erase x := by
    refine Subset.antisymm ?_ ?_
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hi).2
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (s hz)
    exact mem_image_of_mem k (mem_filter.mpr ⟨hi,hz⟩)
  refine ⟨A,mem_powersetCard.mpr ⟨filter_subset _ _,?_⟩,eq⟩
  rw [← card_image_of_injective A hk,eq,card_erase_of_mem fx,n]

theorem Terminal.no_spoke (a : Terminal H G f l x y t) (first : FirstQ H) (blank : Blank H)
    (eq : value unitCost H = 2) (ts : T ⊆ terminals f l x y) (n : T.card = 3)
    (hub : FHubs (insert T G) v) (count : (insert T G).card = 5) : False := by
  have once := a.once first blank
  have d := a.triple first blank eq once ts n
  obtain ⟨k,hk,kx,ky,p,hp,pt,pg⟩ := split_spoke a d hub count
  have terms : terminals f l x y ⊆ p.image k := by
    intro z hz
    have zv := (a.exterior first.cl.1 eq).2.2.2.1 hz
    rw [← pg] at zv
    obtain ⟨e,heg,ze⟩ := mem_biUnion.mp zv
    obtain ⟨e,he,rfl⟩ := mem_image.mp heg
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ze
    by_contra no
    obtain ⟨r,hr,ir,j,jp,jr⟩ := FTable.covers p hp e (mem_erase.mp he).2 i hi
      (fun m => no (mem_image_of_mem k m))
    have le := once _ (pg ▸ mem_image_of_mem (image k) hr : r.image k ∈ G)
    have jt := mem_image_of_mem k jp
    have same := card_le_one_iff.mp le (mem_inter.mpr ⟨mem_image_of_mem k ir,hz⟩)
      (mem_inter.mpr ⟨mem_image_of_mem k jr,ts (pt ▸ jt)⟩)
    exact no (same.symm ▸ jt)
  have fc := first.cl.1.1.card3 _ a.sub.1
  have lc := first.cl.1.1.card3 _ a.sub.2.1
  obtain ⟨A,hA,aA⟩ := arm_table hk (Subset.trans subset_union_left terms) a.data.xf fc
  obtain ⟨B,hB,aB⟩ := arm_table hk (Subset.trans subset_union_right terms) a.data.yl lc
  have ne : A ≠ B := by
    rintro rfl
    have le := card_le_card ts
    rw [terminals,← aA,← aB,union_self,n,card_image_of_injective _ hk,
      (mem_powersetCard.mp hA).2] at le
    omega
  obtain ⟨inj,ee,nx,ny⟩ := FTable.expand p hp A hA B hB ne
  let g := k ∘ labels p A B
  let D := insert f (insert l G)
  have eg : edges (kind p A B) g = D := by
    have comp : image g = image k ∘ image (labels p A B) := by
      funext s
      exact (image_image ..).symm
    rw [edges,comp,← image_image,← edges,ee,image_insert,image_insert,image_insert,pg,
      image_insert,kx,ky,aA,aB,insert_erase a.data.xf,insert_erase a.data.yl]
  have sub : D ⊆ H := insert_subset a.sub.1 (insert_subset a.sub.2.1 a.sub.2.2)
  have valid : Valid H H (D,inside g) :=
    ⟨sub,sub,kind p A B,g,fun i hi j hj eq => inj i hi j hj (hk eq),eg.symm,rfl⟩
  have low := blank.low valid
  change 2 ≤ (positions (H \ D) (inside g)).card at low
  have le : (positions (H \ D) (inside g)).card ≤ 1 := by
    have force : ∀ r ∈ positions (H \ D) (inside g), r.1 = {t,x,y} ∧ r.2 = t := by
      rintro ⟨r,w⟩ hr
      obtain ⟨hr,hw⟩ := mem_sigma.mp hr
      obtain ⟨hr,nd⟩ := mem_sdiff.mp hr
      rw [a.shape,Leaf.swap] at hr
      have tab := (mem_insert.mp hr).resolve_right nd
      change r = _ at tab
      change w ∈ r ∩ inside g at hw
      subst r
      obtain ⟨hw,hg⟩ := mem_inter.mp hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
      have mem := mem_image_of_mem (labels p A B) hi
      refine ⟨rfl,?_⟩
      rw [mem_insert,mem_insert,mem_singleton] at hw
      rcases hw with m|m|m
      · exact m
      · exact (nx (hk (m.trans kx.symm) ▸ mem)).elim
      exact (ny (hk (m.trans ky.symm) ▸ mem)).elim
    apply card_le_one_iff.mpr
    rintro ⟨r,w⟩ ⟨s,u⟩ hr hs
    have ⟨hr,hw⟩ := force _ hr
    have ⟨hs,hu⟩ := force _ hs
    change r = _ at hr
    change w = _ at hw
    change s = _ at hs
    change u = _ at hu
    rw [hr,hw,hs,hu]
  omega

theorem Terminal.essential_pair_connected (a : Terminal H G f l x y t) (first : FirstQ H)
    (blank : Blank H) (eq : value unitCost H = 2)
    (ts : T ⊆ terminals f l x y) (n : T.card = 3)
    (ok : ClassQ (del (insert T G) {v})) (dv : deg (insert T G) v = 3)
    (rob : Robust (insert T G)) (crit : Critical (del (insert T G) {v}))
    (he : e ∈ insert T G) (ve : v ∈ e) (off : ∀ z ∈ e, z ≠ v → deg (insert T G) z = 2) :
    Connected (del (insert T G) {v}) := by
  have d := a.triple first blank eq (a.once first blank) ts n
  rcases d.essential_cases v ok dv crit with co|⟨cross,hub,-,-,parts⟩
  · exact co
  have split : HubSplit (insert T G) v :=
    ⟨d.linear,hub,dv,d.co,d.crit,ok,crit,cross,parts⟩
  exact (a.no_spoke first blank eq ts n hub
    (split.low_pair first (by have := d.small;omega) rob d.val he ve off)).elim

end JSP621.Score
