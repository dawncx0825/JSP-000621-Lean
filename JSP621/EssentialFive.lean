module
public import JSP621.EssentialTie

/-! Five lost edges. Give the larger piece three links, including
one with two incidences. Four positions on these three links cannot
all belong to one intact block. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {N K C A B S : System α}
  {x : α} {Q : Finset (Occ α)} {c : System α → ℕ} {p q : Position α}

theorem FullPositions.hit_three (u : FullPositions N C Q) (st : Step C C Q)
    (sub : S ⊆ links N C) (size : S.card = 3)
    (hp : p ∈ incidences N C) (hq : q ∈ incidences N C) (pq : p ≠ q)
    (eq : p.1 = q.1) (ps : p.1 ∈ S) : ∃ U, IsTauSet C U ∧ IsTransversal S U := by
  have src : ∀ i ∈ incidences N C, ∃ a ∈ Q, i ∈ positions (N \ C) a.2 := by
    rw [← u.cover]
    exact fun _ hi => mem_biUnion.mp hi
  have use : ∀ i ∈ S, ∃ r ∈ incidences N C, r.1 = i := by
    rw [link_positions] at sub
    exact fun _ hi => mem_image.mp (sub hi)
  have sel : ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧
      ∃ r ∈ positions (N \ C) a.2, ∃ t ∈ positions (N \ C) b.2,
        r.1 ∈ S ∧ t.1 ∈ S ∧ r.1 ≠ t.1 := by
    by_contra! bad
    obtain ⟨i,j,ij,rem⟩ := card_eq_two.mp (show (S.erase p.1).card = 2 by
      rw [card_erase_of_mem ps,size])
    obtain ⟨ip,is⟩ := mem_erase.mp (show i ∈ S.erase p.1 by rw [rem];simp)
    obtain ⟨jp,js⟩ := mem_erase.mp (show j ∈ S.erase p.1 by rw [rem];simp)
    obtain ⟨r,hr,rfl⟩ := use _ is
    obtain ⟨t,ht,rfl⟩ := use _ js
    obtain ⟨a,ha,pa⟩ := src _ hp
    obtain ⟨b,hb,qb⟩ := src _ hq
    obtain ⟨l,hl,rl⟩ := src _ hr
    obtain ⟨m,hm,tm⟩ := src _ ht
    have la : l = a := by
      by_contra n
      exact ip (bad _ hl _ ha n _ rl _ pa is ps)
    subst l
    have ma : m = a := by
      by_contra n
      exact jp (bad _ hm _ ha n _ tm _ pa js ps)
    subst m
    have ba : b = a := by
      by_contra n
      exact ip ((bad _ ha _ hb (Ne.symm n) _ rl _ qb is (eq ▸ ps)).trans eq.symm)
    subst b
    have sub4 : ({p,q,r,t} : Finset (Position α)) ⊆ positions (N \ C) a.2 :=
      insert_subset pa (insert_subset qb (insert_subset rl (singleton_subset_iff.mpr tm)))
    have npr : p ≠ r := fun h => ip (congrArg Sigma.fst h.symm)
    have npt : p ≠ t := fun h => jp (congrArg Sigma.fst h.symm)
    have nqr : q ≠ r := fun h => ip ((congrArg Sigma.fst h.symm).trans eq.symm)
    have nqt : q ≠ t := fun h => jp ((congrArg Sigma.fst h.symm).trans eq.symm)
    have nrt : r ≠ t := fun h => ij (congrArg Sigma.fst h)
    have le := card_le_card sub4
    rw [u.card _ ha,card_insert_of_notMem (by simp [pq,npr,npt]),
      card_insert_of_notMem (by simp [nqr,nqt]),card_pair nrt] at le
    omega
  obtain ⟨a,ha,b,hb,ab,r,hr,t,ht,rs,ts,rt⟩ := sel
  have pair : ({r.1,t.1} : System α) ⊆ S := insert_subset rs (singleton_subset_iff.mpr ts)
  have rem := card_sdiff_add_card_eq_card pair
  rw [card_pair rt,size] at rem
  obtain ⟨e,he⟩ := card_eq_one.mp (show (S \ {r.1,t.1}).card = 1 by omega)
  obtain ⟨v,hv,rfl⟩ := use e ((mem_sdiff.mp (show e ∈ S \ {r.1,t.1} by rw [he];simp)).1)
  obtain ⟨U,hu,hit⟩ := st.two_arbitrary st.pairs u.gap2 st.hp.1 ha hb ab
    (u.full _ ha) (u.full _ hb) (mem_inter.mp (mem_sigma.mp hr).2).2
    (mem_inter.mp (mem_sigma.mp ht).2).2 (point_mem hv)
  refine ⟨U,hu,?_⟩
  intro e es
  by_cases h : e ∈ ({r.1,t.1} : System α)
  · rcases mem_insert.mp h with rfl|h
    · exact ⟨r.2,mem_inter.mpr ⟨(mem_inter.mp (mem_sigma.mp hr).2).1,hit (by simp)⟩⟩
    rw [mem_singleton.mp h]
    exact ⟨t.2,mem_inter.mpr ⟨(mem_inter.mp (mem_sigma.mp ht).2).1,hit (by simp)⟩⟩
  rw [mem_singleton.mp (he ▸ mem_sdiff.mpr ⟨es,h⟩ : e ∈ ({v.1} : System α))]
  exact ⟨v.2,mem_inter.mpr ⟨(mem_inter.mp (mem_sigma.mp hv).2).1,hit (by simp)⟩⟩

private theorem TiedCut.five (d : TiedCut N x K c) (h : EssentialHost N x)
    (hx : x ∈ verts N) (parts : comps K = {A,B}) (ne : A ≠ B)
    (large : 3 ≤ value unitCost A) (cnt : (N \ K).card = 5) : False := by
  have ha : A ∈ comps K := by rw [parts];simp
  have hb : B ∈ comps K := by rw [parts];simp
  have hn := (h.adm.mono d.sub).edges_nonempty
  have linksA := d.min_links h hx ha
  have linksB := d.min_links h hx hb
  have all : links N A ∪ links N B = N \ K := by
    have sub := surviving_links N K
    have s := lt_of_le_of_lt d.sub (del_strict hx)
    have hi := strict_matching h.co h.hn h.cr (comps K) c ⟨A,ha⟩
      (fun C hc => ⟨nonempty_of_mem_comps hc,
        lt_of_le_of_lt (isClosedIn_of_mem_comps hc).1 s⟩)
      (fun _ hc _ hd => disjoint_verts_of_comps hc hd)
      (fun C hc => (d.sharp C hc).2.1.capacity)
    rw [parts,biUnion_insert,singleton_biUnion] at sub hi
    rw [sum_pair ne,(d.tie _ ha).1,(d.tie _ hb).1] at hi
    exact eq_of_subset_of_card_le sub (by omega)
  have sa : links N A ⊆ N \ K := all ▸ subset_union_left
  have sb : links N B ⊆ N \ K := all ▸ subset_union_right
  have high : (links N A).card < (incidences N A).card := by
    have := card_le_card sa
    have := (d.tie _ ha).2
    omega
  obtain ⟨p,hp,q,hq,pq,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to high
    (f := Sigma.fst) (fun _ hp => by rw [link_positions];exact mem_image_of_mem _ hp)
  let F := (N \ K) \ links N B
  have fa : F ⊆ links N A := by
    intro e he
    obtain ⟨he,nb⟩ := mem_sdiff.mp he
    rw [← all] at he
    exact (mem_union.mp he).resolve_right nb
  have nf : F.card ≤ 2 := by
    have := card_sdiff_add_card_eq_card sb
    unfold F
    omega
  have pa : p.1 ∈ links N A := by rw [link_positions];exact mem_image_of_mem _ hp
  obtain ⟨S,ss,sa',sz⟩ := exists_subsuperset_card_eq (insert_subset pa fa)
    (show (insert p.1 F).card ≤ 3 by have := card_insert_le p.1 F;omega) linksA
  obtain ⟨Q,u,st⟩ := d.packing h ha large
  obtain ⟨U,hu,hit⟩ := u.hit_three st sa' sz hp hq pq e (ss (mem_insert_self _ _))
  have rem : (N \ K) \ S ⊆ links N B := by
    intro e he
    obtain ⟨he,no⟩ := mem_sdiff.mp he
    by_contra n
    exact no (ss (mem_insert_of_mem (mem_sdiff.mpr ⟨he,n⟩)))
  have bound := card_sdiff_add_card_eq_card (sa'.trans sa)
  obtain ⟨V,hv,vt⟩ := (d.sharp _ hb).2.1.capacity _ rem (by rw [(d.tie _ hb).1];omega)
  have cover : IsTransversal N (U ∪ V) := by
    intro i hi
    by_cases ik : i ∈ K
    · have join := biUnion_comps hn
      rw [parts,biUnion_insert,singleton_biUnion] at join
      rw [← join] at ik
      exact (mem_union.mp ik).elim (isTransversal_mono subset_union_left hu.1 _)
        (isTransversal_mono subset_union_right hv.1 _)
    by_cases is : i ∈ S
    · exact isTransversal_mono subset_union_left hit _ is
    exact isTransversal_mono subset_union_right vt _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,ik⟩,is⟩)
  have tc := tau_eq_sum_comps hn
  rw [parts,sum_pair ne] at tc
  have le := (tau_le_card cover).trans (card_union_le _ _)
  rw [hu.2,hv.2,d.drop,tc] at le
  omega

theorem TiedCut.single (d : TiedCut N x K c) (h : EssentialHost N x)
    (hx : x ∈ verts N) : comps K = {K} ∧ value unitCost K = 4 ∧ (N \ K).card = 4 := by
  have hn := (h.adm.mono d.sub).edges_nonempty
  rcases d.cases with ⟨one,rest⟩|⟨two,v,cnt⟩
  · obtain ⟨C,he⟩ := card_eq_one.mp one
    have eq := biUnion_comps hn
    rw [he,singleton_biUnion] at eq
    exact ⟨he.trans (congrArg singleton eq),rest⟩
  obtain ⟨A,B,ne,parts⟩ := card_eq_two.mp two
  have sum := value_sum unitCost hn
  rw [parts,sum_pair ne] at sum
  by_cases high : 3 ≤ value unitCost A
  · exact (d.five h hx parts ne high cnt).elim
  exact (d.five h hx (parts.trans (pair_comm ..)) ne.symm (by omega) cnt).elim

end JSP621.Score
