module
public import JSP621.CircuitShape
public import JSP621.LowCircuit
public import JSP621.EssentialFour

/-! The exterior meets a cubic circuit at exactly three points.
An edge joining two of these would create a cut vertex after a
critical deletion. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H N G C : System α} {T : Finset α}

def ports (N C : System α) := verts C ∩ verts (N \ C)

theorem split_degree (s : C ⊆ N) (x : α) : deg N x = deg C x + deg (N \ C) x := by
  unfold deg
  have e : (N \ C).filter (x ∈ ·) = N.filter (x ∈ ·) \ C.filter (x ∈ ·) := by
    ext; simp;tauto
  rw [e,add_comm,card_sdiff_add_card_eq_card (filter_subset_filter _ s)]

theorem Circuit.ports_eq (c : Circuit N C) (lin : IsL3 N)
    (cub : ∀ x ∈ verts C, deg N x = 3) :
    ports N C = (verts C).filter (fun x => deg C x = 2) := by
  ext x
  simp only [ports,mem_inter,mem_filter]
  refine and_congr_right fun hx => ?_
  have := split_degree c.sub x
  have := cub x hx
  have := c.min_deg lin hx
  constructor
  · intro hm
    have := one_le_deg hm
    omega
  intro h
  exact mem_verts_of_deg_pos (by omega)

theorem Circuit.apart (c : Circuit (insert T G) C) (a : TerminalTriple H G T)
    (cub : ∀ x ∈ verts C, deg (insert T G) x = 3)
    (clean : ∀ x ∈ verts C, CutFree (del (insert T G) {x})) :
    ∀ e ∈ insert T G \ C, (e ∩ verts C).card ≤ 1 := by
  let N := insert T G
  let U := ports N C
  have eq : U = (verts C).filter (fun x => deg C x = 2) := c.ports_eq a.linear cub
  have n : U.card = 3 := eq ▸ c.three_low a.linear (c.exact_gap a) (fun _ h => (cub _ h).le)
  have one : ∀ x ∈ U, deg (N \ C) x = 1 := by
    intro x hx
    rw [eq] at hx
    obtain ⟨vx,dx⟩ := mem_filter.mp hx
    have h : deg N x = 3 := cub x vx
    have := split_degree (N := N) c.sub x
    omega
  intro e he
  let I := e ∩ verts C
  have sub : I ⊆ U := fun x hx => mem_inter.mpr
    ⟨(mem_inter.mp hx).2,mem_verts_of_mem he (mem_inter.mp hx).1⟩
  have len : I.card ≤ 2 := by
    by_contra! big
    have se : e ⊆ verts C := by
      have le : e.card ≤ I.card := (a.linear.card3 e (mem_sdiff.mp he).1).le.trans big
      exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left le)
    have g := a.gap (insert_subset (mem_sdiff.mp he).1 c.sub) ⟨e,mem_insert_self _ _⟩
    rw [verts_insert,union_eq_right.mpr se,card_insert_of_notMem (mem_sdiff.mp he).2,
      c.exact_gap a] at g
    omega
  change I.card ≤ 1
  by_contra! many
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < I.card by omega)
  obtain ⟨re,rc⟩ := mem_inter.mp hr
  let A := del C {r}
  let B := del N {r} \ A
  have sa : A ⊆ del N {r} := filter_subset_filter _ c.sub
  have na : A.Nonempty := (c.after_delete a rc
    ((E757.deg_mono c.sub r).trans (cub _ rc).le)).2.1
  have miss : ∀ f ∈ N \ C, f ≠ e → r ∉ f := by
    intro f hf ne rf
    exact ne (card_le_one.mp (one r (sub hr)).le f (mem_filter.mpr ⟨hf,rf⟩)
      e (mem_filter.mpr ⟨he,re⟩))
  have nb : B.Nonempty := by
    obtain ⟨p,hp⟩ := sdiff_nonempty.mpr
      (show ¬ U ⊆ I from fun s => by have := card_le_card s;omega)
    obtain ⟨pu,np⟩ := mem_sdiff.mp hp
    obtain ⟨pc,pe⟩ := mem_inter.mp pu
    obtain ⟨f,hf,pf⟩ := in_verts_iff.mp pe
    have ne : f ≠ e := fun h => np (mem_inter.mpr ⟨h ▸ pf,pc⟩)
    exact ⟨f,mem_sdiff.mpr ⟨mem_del_of_not_mem (mem_sdiff.mp hf).1 (miss f hf ne),
      fun h => (mem_sdiff.mp hf).2 (mem_filter.mp h).1⟩⟩
  have low := (clean r rc).2 A B na nb disjoint_sdiff_self_right (union_sdiff_of_subset sa)
  have bound : verts A ∩ verts B ⊆ U \ I := by
    intro p hp
    obtain ⟨pa,pb⟩ := mem_inter.mp hp
    obtain ⟨f,hf,pf⟩ := in_verts_iff.mp pb
    obtain ⟨fd,fa⟩ := mem_sdiff.mp hf
    obtain ⟨fn,df⟩ := mem_filter.mp fd
    have out : f ∈ N \ C := mem_sdiff.mpr ⟨fn,fun fc => fa (mem_filter.mpr ⟨fc,df⟩)⟩
    have pu : p ∈ U := mem_inter.mpr
      ⟨verts_mono (del_subset C {r}) pa,mem_verts_of_mem out pf⟩
    refine mem_sdiff.mpr ⟨pu,fun pi => ?_⟩
    have h := card_le_one.mp (one p pu).le f (mem_filter.mpr ⟨out,pf⟩)
      e (mem_filter.mpr ⟨he,(mem_inter.mp pi).1⟩)
    exact disjoint_left.mp df (h.symm ▸ re) (mem_singleton_self _)
  have := low.trans (card_le_card bound)
  rw [card_sdiff_of_subset sub] at this
  omega

theorem Circuit.shell (c : Circuit (insert T G) C) (a : TerminalTriple H G T)
    (f : F7Free (insert T G)) (q : QFree (insert T G))
    (first : FirstQ H) (rob : Robust (insert T G))
    (none : ∀ x ∈ verts C, ¬ HasThreeBoundary (del (insert T G) {x})) :
    CubicShell (insert T G) C := by
  have host := fun x hx => a.host first rob (c.essential a f q (v := x) hx)
  have cub := c.propagate a.linear (c.exact_gap a)
    (fun x hx => (host x hx).subcubic (verts_mono c.sub hx))
    (fun _ hx dx => c.no_near_low a f q first rob hx dx)
  refine ⟨a.linear,c,c.exact_gap a,cub,c.apart a cub ?_⟩
  intro x hx
  have h := host x hx
  have cr := (h.clean_of_no_boundary (verts_mono c.sub hx) (cub x hx) (none x hx)).1
  exact cr.cutFree h.adm.edges_nonempty
    ((c.spans a (c.essential a f q hx) (cub x hx)).connected h.co h.hn h.cr (cub x hx) cr)

end JSP621.Score
