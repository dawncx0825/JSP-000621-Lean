module
public import JSP621.PortBudget
public import JSP621.LeafClass

/-! Section 9.3. Two separately available arms act on the circuit
side as a single pair constraint. Use the deleted port as a leaf
to represent that constraint. -/
@[expose] public section
namespace JSP621.Score.PortCut
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H N C : System α} {f l : Finset α} {r s t : α}
local notation "B" => outside N C
local notation "X" => del C (Singleton.singleton r : Finset α)
local notation "J" => del N (Singleton.singleton r : Finset α)
local notation "W" => (verts N \ verts C)
local notation "M" => insert f (insert l B)
local notation "A" => insert (insert r (insert s (Singleton.singleton t : Finset α))) X
variable (a : PortCut N C r s t f l)
include a

theorem lower_cost (cl : ClassQ J) (cj : Critical J) : tau X + tau B < tau J := by
  have bj : B ⊆ J := fun _ h => a.msub (mem_insert_of_mem (mem_insert_of_mem h))
  have gap : X ∪ B ⊂ J := by
    refine ⟨union_subset a.xj.1 bj,fun rev => ?_⟩
    rcases mem_union.mp (rev (a.msub (mem_insert_self _ _))) with fx|fb
    · exact disjoint_left.mp a.separated fx (mem_insert_self _ _)
    exact (mem_sdiff.mp a.fa).2 fb
  have b := cj.strict_drop cl.1.edges_nonempty gap
  rw [tau_union_of_disjoint (cl.1.mono a.xj.1).edges_nonempty (cl.1.mono bj).edges_nonempty
    (a.fresh.symm.mono_left (verts_mono (del_subset _ _)))] at b
  exact b

theorem available_cost (cl : ClassQ J) (cj : Critical J)
    (af : ∃ U, IsTauSet B U ∧ (f ∩ U).Nonempty) : tau M = tau B + 1 := by
  obtain ⟨U,hu,hit⟩ := af
  have tr : IsTransversal M (insert t U) := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · obtain ⟨z,hz⟩ := hit
      exact ⟨z,inter_subset_inter (Subset.refl _) (subset_insert _ _) hz⟩
    rcases mem_insert.mp he with rfl|he
    · exact ⟨t,mem_inter.mpr ⟨a.tl,mem_insert_self _ _⟩⟩
    exact isTransversal_mono (subset_insert _ _) hu.1 _ he
  have up := (tau_le_card tr).trans (card_insert_le _ _)
  have lo := union_bound (show ∀ e ∈ X ∪ M, e.Nonempty by rw [a.shape];exact cl.1.edges_nonempty)
  rw [a.shape] at lo
  have := a.lower_cost cl cj
  have := hu.2
  omega

theorem available_total (cl : ClassQ J) (cj : Critical J)
    (af : ∃ U, IsTauSet B U ∧ (f ∩ U).Nonempty) : tau J = tau X + tau B + 1 := by
  have up := union_bound (show ∀ e ∈ X ∪ M, e.Nonempty by rw [a.shape];exact cl.1.edges_nonempty)
  rw [a.shape,a.available_cost cl cj af] at up
  have := a.lower_cost cl cj
  omega

private theorem pair_cost (cl : ClassQ J) (cj : Critical J)
    (af : ∃ U, IsTauSet B U ∧ (f ∩ U).Nonempty)
    (al : ∃ U, IsTauSet B U ∧ (l ∩ U).Nonempty) : tau A = tau X + 1 := by
  have xn := (cl.1.mono a.xj.1).edges_nonempty
  have an : ∀ e ∈ A, e.Nonempty := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact insert_nonempty _ _
    exact xn e he
  apply le_antisymm
  · obtain ⟨U,hu,_⟩ := exists_tauSet xn
    have tr : IsTransversal A (insert r U) := by
      intro e he
      rcases mem_insert.mp he with rfl|he
      · exact ⟨r,by simp⟩
      exact isTransversal_mono (subset_insert _ _) hu.1 _ he
    rw [← hu.2]
    exact (tau_le_card tr).trans (card_insert_le _ _)
  obtain ⟨T,ht,_⟩ := exists_tauSet an
  have tx : IsTransversal X T := fun _ he => ht.1 _ (mem_insert_of_mem he)
  have := a.lower_cost cl cj
  have := ht.2
  by_contra! bad
  have impossible : ∀ U, IsTauSet B U → (f ∩ (T ∪ U)).Nonempty →
      (l ∩ (T ∪ U)).Nonempty → False := by
    intro U hu hf hl
    have tr : IsTransversal J (T ∪ U) := by
      rw [← a.shape]
      intro e he
      rcases mem_union.mp he with ex|em
      · exact isTransversal_mono subset_union_left tx e ex
      rcases mem_insert.mp em with rfl|em
      · exact hf
      rcases mem_insert.mp em with rfl|eb
      · exact hl
      exact isTransversal_mono subset_union_right hu.1 e eb
    have := (tau_le_card tr).trans (card_union_le _ _)
    have := hu.2
    omega
  obtain ⟨z,hz⟩ := ht.1 _ (mem_insert_self _ _)
  obtain ⟨hz,zt⟩ := mem_inter.mp hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with eq|eq|eq
  · have h : IsTransversal X (T.erase r) := by
      intro e he
      obtain ⟨p,hp⟩ := tx _ he
      obtain ⟨pe,pt⟩ := mem_inter.mp hp
      exact ⟨p,mem_inter.mpr ⟨pe,mem_erase.mpr ⟨fun m =>
        disjoint_left.mp (mem_filter.mp he).2 pe (mem_singleton.mpr m),pt⟩⟩⟩
    have := tau_le_card h
    have hr : r ∈ T := eq ▸ zt
    rw [card_erase_of_mem hr] at this
    have := card_pos.mpr ⟨_,hr⟩
    omega
  · obtain ⟨U,hu,z,hz⟩ := al
    exact impossible U hu ⟨s,mem_inter.mpr ⟨a.sf,mem_union_left _ (eq ▸ zt)⟩⟩
      ⟨z,inter_subset_inter (Subset.refl _) subset_union_right hz⟩
  obtain ⟨U,hu,z,hz⟩ := af
  exact impossible U hu ⟨z,inter_subset_inter (Subset.refl _) subset_union_right hz⟩
    ⟨t,mem_inter.mpr ⟨a.tl,mem_union_left _ (eq ▸ zt)⟩⟩

private theorem pair_critical (cl : ClassQ J) (cj : Critical J)
    (tm : tau M = tau B + 1) (tj : tau J = tau X + tau B + 1)
    (ta : tau A = tau X + 1) : Critical A := by
  intro e he
  rw [ta]
  rcases mem_insert.mp he with eq|ex
  · rw [eq,erase_insert (show ({r,s,t} : Finset α) ∉ X from fun m =>
      disjoint_left.mp (mem_filter.mp m).2 (mem_insert_self _ _) (mem_singleton_self _))]
    omega
  have ej := a.xj.1 ex
  have ne := disjoint_left.mp a.separated ex
  obtain ⟨T,ht,_⟩ := exists_tauSet (cl.1.mono (erase_subset e J)).edges_nonempty
  let U := T ∩ verts C
  let V := T \ verts C
  have sum : V.card + U.card = T.card := card_sdiff_add_card_inter T (verts C)
  have ht' : T.card < tau J := ht.2.trans_lt (cj _ ej)
  have tx : IsTransversal ((X).erase e) U := by
    intro i hi
    obtain ⟨ie,ix⟩ := mem_erase.mp hi
    obtain ⟨z,hz⟩ := ht.1 i (mem_erase.mpr ⟨ie,a.xj.1 ix⟩)
    obtain ⟨zi,zt⟩ := mem_inter.mp hz
    exact ⟨z,mem_inter.mpr ⟨zi,mem_inter.mpr ⟨zt,mem_verts_of_mem (mem_filter.mp ix).1 zi⟩⟩⟩
  have hm : IsTransversal M T := fun i hi => ht.1 _ (mem_erase.mpr
    ⟨fun eq => ne (eq ▸ hi),a.msub hi⟩)
  have hb : IsTransversal B V := by
    intro i hi
    obtain ⟨z,hz⟩ := hm i (mem_insert_of_mem (mem_insert_of_mem hi))
    obtain ⟨zi,zt⟩ := mem_inter.mp hz
    exact ⟨z,mem_inter.mpr ⟨zi,mem_sdiff.mpr ⟨zt,
      disjoint_left.mp a.fresh (mem_verts_of_mem hi zi)⟩⟩⟩
  have extend : ∀ S, U ⊆ S → ({r,s,t} ∩ S : Finset α).Nonempty →
      tau ((A).erase e) ≤ S.card := by
    intro S us hit
    apply tau_le_card
    intro i hi
    obtain ⟨ie,ia⟩ := mem_erase.mp hi
    rcases mem_insert.mp ia with rfl|ix
    · exact hit
    exact isTransversal_mono us tx _ (mem_erase.mpr ⟨ie,ix⟩)
  by_cases big : tau B < V.card
  · have := (extend (insert r U) (subset_insert _ _) ⟨r,by simp⟩).trans (card_insert_le _ _)
    omega
  have := tau_le_card hb
  apply (extend U (Subset.refl _) _).trans_lt (by omega)
  by_contra miss
  have cover : IsTransversal M V := by
    intro i hi
    obtain ⟨z,hz⟩ := hm i hi
    obtain ⟨zi,zt⟩ := mem_inter.mp hz
    refine ⟨z,mem_inter.mpr ⟨zi,mem_sdiff.mpr ⟨zt,fun zc =>
      miss ⟨z,mem_inter.mpr ⟨?_,mem_inter.mpr ⟨zt,zc⟩⟩⟩⟩⟩⟩
    have zu : z ∈ ports N C := mem_inter.mpr ⟨zc,mem_verts_of_mem (a.mc hi) zi⟩
    rwa [a.all] at zu
  have := tau_le_card cover
  omega

private theorem pair_class (cl : ClassQ J) (ca : Critical A) : ClassQ A := by
  have old := cl.sub a.xj.1
  have fresh : r ∉ verts X := by rw [a.vertices];simp
  have rn : ∀ e ∈ X, r ∉ e := fun _ he re => fresh (mem_verts_of_mem he re)
  apply old.add_leaf fresh (mem_insert_self _ _) (by simp [a.rs,a.rt,a.st])
  intro e he
  by_contra! high
  have sub : e ∩ ({r,s,t} : Finset α) ⊆ {s,t} := by
    intro z hz
    obtain ⟨ze,zm⟩ := mem_inter.mp hz
    exact (mem_insert.mp zm).resolve_left (fun eq => rn e he (eq ▸ ze))
  have st : ({s,t} : Finset α) ⊆ e :=
    (eq_of_subset_of_card_le sub ((card_pair a.st).le.trans high)).symm.subset.trans inter_subset_left
  have an : ∀ i ∈ A, i.Nonempty := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact insert_nonempty _ _
    exact old.1.edges_nonempty i hi
  obtain ⟨T,ht,_⟩ := exists_tauSet (E := (A).erase e) fun _ hi => an _ (mem_of_mem_erase hi)
  have small := ht.2.trans_lt (ca e (mem_insert_of_mem he))
  have ne : ({r,s,t} : Finset α) ≠ e := fun eq => rn _ he (eq ▸ mem_insert_self _ _)
  obtain ⟨z,hz⟩ := ht.1 _ (mem_erase.mpr ⟨ne,mem_insert_self _ _⟩)
  obtain ⟨zm,zt⟩ := mem_inter.mp hz
  rcases mem_insert.mp zm with eq|hit
  · have tr : IsTransversal A (insert s (T.erase r)) := by
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨s,by simp⟩
      by_cases same : i = e
      · exact ⟨s,mem_inter.mpr ⟨same.symm ▸ st (by simp),mem_insert_self _ _⟩⟩
      obtain ⟨p,hp⟩ := ht.1 i (mem_erase.mpr ⟨same,mem_insert_of_mem hi⟩)
      obtain ⟨pi,pt⟩ := mem_inter.mp hp
      exact ⟨p,mem_inter.mpr ⟨pi,mem_insert_of_mem (mem_erase.mpr
        ⟨fun eq => rn _ hi (eq ▸ pi),pt⟩)⟩⟩
    have := (tau_le_card tr).trans (card_insert_le _ _)
    have hr : r ∈ T := eq ▸ zt
    rw [card_erase_of_mem hr] at this
    have := card_pos.mpr ⟨_,hr⟩
    omega
  have tr : IsTransversal A T := by
    intro i hi
    by_cases same : i = e
    · exact ⟨z,mem_inter.mpr ⟨same.symm ▸ st hit,zt⟩⟩
    exact ht.1 i (mem_erase.mpr ⟨same,hi⟩)
  exact small.not_ge (tau_le_card tr)

theorem available_lower (h : FirstQ H) (sn : size N < size H) (cl : ClassQ J)
    (cj : Critical J) (val : value unitCost J = 2) (lost : verts N \ verts J = {r})
    (af : ∃ U, IsTauSet B U ∧ (f ∩ U).Nonempty)
    (al : ∃ U, IsTauSet B U ∧ (l ∩ U).Nonempty) : 1 ≤ ambient B W := by
  have tj := a.available_total cl cj af
  have ta := a.pair_cost cl cj af al
  have ca := a.pair_critical cl cj (a.available_cost cl cj af) tj ta
  have cla := a.pair_class cl ca
  have rn : r ∉ verts X := by rw [a.vertices];simp
  have card : (A).card = (X).card + 1 := card_insert_of_notMem
    (fun he => rn (mem_verts_of_mem he (mem_insert_self _ _)))
  have av : verts A = verts C := by
    rw [verts_insert,a.vertices]
    exact Subset.antisymm (union_subset (insert_subset a.rc (insert_subset a.sc
      (singleton_subset_iff.mpr a.tc))) (erase_subset _ _)) (by
        intro z hz
        by_cases eq : z = r
        · exact mem_union_left _ (by simp [eq])
        exact mem_union_right _ (mem_erase.mpr ⟨eq,hz⟩))
  have n : (verts A).card = (verts X).card + 1 := by
    rw [av,a.vertices,card_erase_of_mem a.rc]
    have := card_pos.mpr ⟨_,a.rc⟩
    omega
  have sm : size A < size H := by
    have le := size_sub a.circuit.sub
    have := congrArg Finset.card av
    have := a.gap
    have := a.tight
    unfold size at *
    omega
  have tight : (verts A).card = (A).card + 2 := by have := a.tight;omega
  have sub : ∀ x ∈ verts A, deg A x ≤ 3 := by
    intro x hx
    have aux : ((A).filter (x ∈ ·)) ⊆ insert ({r,s,t} : Finset α) ((X).filter (x ∈ ·)) := by
      intro e he
      obtain ⟨he,xe⟩ := mem_filter.mp he
      exact mem_insert.mpr ((mem_insert.mp he).imp_right (fun h => mem_filter.mpr ⟨h,xe⟩))
    by_cases xm : x ∈ ports N C
    · exact ((card_le_card aux).trans (card_insert_le _ _)).trans
        (Nat.add_le_add_right ((E757.deg_mono (del_subset _ _) x).trans (a.degrees xm).1.le) 1)
    have xc := av ▸ hx
    apply le_trans _ ((E757.deg_mono (del_subset C {r}) x).trans
      ((E757.deg_mono a.circuit.sub x).trans (a.cubic x xc).le))
    apply card_le_card
    intro e he
    obtain ⟨he,xe⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_insert.mp he).resolve_left (fun eq =>
      xm (by rw [a.all];exact eq ▸ xe)),xe⟩
  have bad : ¬ Compatible A :=
    leaf_not_compatible (mem_insert_self _ _) (mem_insert_self _ _)
      (cla.1.1.card3 _ (mem_insert_self _ _)) (fun _ he re =>
        (mem_insert.mp he).resolve_right fun h => rn (mem_verts_of_mem h re))
  have up := tight_subcubic_low h cla sm ca tight sub bad
  have total := a.totals val lost tj
  rw [ordinary_value] at up total
  omega

end JSP621.Score.PortCut
