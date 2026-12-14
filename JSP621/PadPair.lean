module
public import JSP621.MarkForm
public import JSP621.LeafClass

/-! Complete a two-point mark to an ordinary triple by adjoining a
new leaf. Criticality keeps its old pair private. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {O K : System α} {f : Finset α} {t : α}

private theorem pad_connected (co : Connected K) (kf : f ∈ K) (t : α) :
    Connected (insert (insert t f) (K.erase f)) := by
  let F := insert t f
  let L := insert F (K.erase f)
  refine ⟨⟨F,mem_insert_self _ _⟩,?_⟩
  have aux : ∀ A B : System α, F ∈ A → B.Nonempty → Disjoint A B → A ∪ B = L →
      1 ≤ (verts A ∩ verts B).card := by
    intro A B fa nb dis eq
    have bk : B ⊆ K.erase f := by
      intro e eb
      have m : e ∈ L := eq ▸ mem_union_right A eb
      exact (mem_insert.mp m).resolve_left (fun q => disjoint_left.mp dis (q.symm ▸ fa) eb)
    have va : verts (K \ B) ⊆ verts A := by
      intro x hx
      obtain ⟨e,he,xe⟩ := in_verts_iff.mp hx
      obtain ⟨ek,nb⟩ := mem_sdiff.mp he
      by_cases ef : e = f
      · exact mem_verts_of_mem fa (mem_insert_of_mem (ef ▸ xe))
      have em : e ∈ L := mem_insert_of_mem (mem_erase.mpr ⟨ef,ek⟩)
      exact mem_verts_of_mem ((mem_union.mp (eq.symm ▸ em : e ∈ A ∪ B)).resolve_right nb) xe
    exact (co.2 (K \ B) B ⟨f,mem_sdiff.mpr ⟨kf,fun h => notMem_erase _ _ (bk h)⟩⟩ nb
      sdiff_disjoint (sdiff_union_of_subset (bk.trans (erase_subset _ _)))).trans
        (card_le_card (inter_subset_inter va (Subset.refl _)))
  intro A B na nb dis eq
  rcases mem_union.mp (eq.symm ▸ mem_insert_self _ _ : F ∈ A ∪ B) with ha|hb
  · exact aux _ _ ha nb dis eq
  rw [inter_comm]
  exact aux _ _ hb na dis.symm ((union_comm _ _).trans eq)

private theorem pad_critical (cr : Critical K) (kn : ∀ e ∈ K, e.Nonempty)
    (kf : f ∈ K) (fresh : t ∉ verts K) :
    let L := insert (insert t f) (K.erase f)
    Critical L ∧ tau L = tau K := by
  let F := insert t f
  let L := insert F (K.erase f)
  obtain ⟨x,xf⟩ := kn _ kf
  have tf : t ∈ F := mem_insert_self _ _
  have sub : f ⊆ F := subset_insert _ _
  have ln : ∀ e ∈ L, e.Nonempty := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact ⟨_,tf⟩
    exact kn _ (mem_of_mem_erase he)
  have lo : tau K ≤ tau L := by
    obtain ⟨T,ht,_⟩ := exists_tauSet ln
    let p := fun z => if z = t then x else z
    have tr : IsTransversal K (T.image p) := by
      intro e he
      by_cases ef : e = f
      · subst e
        obtain ⟨y,hy⟩ := ht.1 F (mem_insert_self _ _)
        obtain ⟨yf,yt⟩ := mem_inter.mp hy
        refine ⟨p y,mem_inter.mpr ⟨?_,mem_image_of_mem _ yt⟩⟩
        unfold p
        split
        · exact xf
        next ne => exact (mem_insert.mp yf).resolve_left ne
      obtain ⟨y,hy⟩ := ht.1 e (mem_insert_of_mem (mem_erase.mpr ⟨ef,he⟩))
      obtain ⟨ye,yt⟩ := mem_inter.mp hy
      have ne : y ≠ t := fun eq => fresh (eq ▸ mem_verts_of_mem he ye)
      exact ⟨y,mem_inter.mpr ⟨ye,mem_image.mpr ⟨y,yt,ite_eq_right ne⟩⟩⟩
    exact (tau_le_card tr).trans (card_image_le.trans ht.2.le)
  have up : tau L ≤ tau K := by
    obtain ⟨T,ht,_⟩ := exists_tauSet kn
    have tr : IsTransversal L T := by
      intro e he
      rcases mem_insert.mp he with rfl|he
      · obtain ⟨y,hy⟩ := ht.1 f kf
        exact ⟨y,inter_subset_inter sub (Subset.refl _) hy⟩
      exact ht.1 _ (mem_of_mem_erase he)
    exact (tau_le_card tr).trans ht.2.le
  refine ⟨?_,le_antisymm up lo⟩
  change Critical L
  intro e he
  by_cases ef : e = F
  · have out : F ∉ K.erase f := fun hm => fresh (mem_verts_of_mem (mem_of_mem_erase hm) tf)
    rw [ef,show L = insert F (K.erase f) from rfl,erase_insert out]
    exact (cr f kf).trans_le lo
  obtain ⟨ne,ek⟩ := mem_erase.mp ((mem_insert.mp he).resolve_left ef)
  obtain ⟨T,ht,_⟩ := exists_tauSet (E:=K.erase e) fun _ h => kn _ (mem_of_mem_erase h)
  have tr : IsTransversal (L.erase e) T := by
    intro i hi
    obtain ⟨ie,il⟩ := mem_erase.mp hi
    rcases mem_insert.mp il with rfl|il
    · obtain ⟨y,hy⟩ := ht.1 f (mem_erase.mpr ⟨ne.symm,kf⟩)
      exact ⟨y,inter_subset_inter sub (Subset.refl _) hy⟩
    exact ht.1 _ (mem_erase.mpr ⟨ie,mem_of_mem_erase il⟩)
  exact ((tau_le_card tr).trans ht.2.le).trans_lt ((cr _ ek).trans_le lo)

theorem pad_pair (sub : O ⊆ K) (cl : ClassQ O) (cr : Critical K) (co : Connected K)
    (hf : f ∈ K \ O) (sz : f.card = 2) (small : (K \ O).card ≤ 2)
    (other : ∀ e ∈ K \ O, e ≠ f → e.card = 3 ∧
      ∃ J ⊆ e, J.card = 2 ∧ ∀ g ∈ O, ¬ J ⊆ g) (fresh : t ∉ verts K) :
    let F := insert t f
    let L := insert F (K.erase f)
    let B := insert F O
    Markable L B ∧ size L = size K + 1 ∧ value unitCost L = value unitCost K - 2 ∧
      verts L = insert t (verts K) ∧ (L \ B).card + 1 = (K \ O).card ∧ deg L t = 1 ∧
      ∀ e ∈ L \ B, (e ∩ F).card ≤ 1 := by
  intro F L B
  obtain ⟨fk,fo⟩ := mem_sdiff.mp hf
  have old : ∀ e ∈ K.erase f, e.card = 3 := by
    intro e he
    by_cases eo : e ∈ O
    · exact cl.1.1.card3 _ eo
    exact (other e (mem_sdiff.mpr ⟨mem_of_mem_erase he,eo⟩) (mem_erase.mp he).1).1
  have kn : ∀ e ∈ K, e.Nonempty := by
    intro e he
    apply card_pos.mp
    by_cases ef : e = f
    · rw [ef,sz];decide
    rw [old _ (mem_erase.mpr ⟨ef,he⟩)];decide
  have tf : t ∈ F := mem_insert_self _ _
  have tf' : t ∉ f := fun h => fresh (mem_verts_of_mem fk h)
  have cF : F.card = 3 := by rw [show F = insert t f from rfl,card_insert_of_notMem tf',sz]
  have apart : ∀ e ∈ K.erase f, (e ∩ F).card ≤ 1 := by
    intro e he
    obtain ⟨ef,ek⟩ := mem_erase.mp he
    have s : e ∩ F ⊆ f := by
      intro x hx
      obtain ⟨xe,xF⟩ := mem_inter.mp hx
      exact (mem_insert.mp xF).resolve_left (fun eq => fresh (eq ▸ mem_verts_of_mem ek xe))
    by_contra! many
    have fe : f ⊆ e :=
      (eq_of_subset_of_card_le s (by omega)).symm ▸ inter_subset_left
    obtain ⟨T,ht,_⟩ := exists_tauSet (E:=K.erase e) fun _ hi => kn _ (mem_of_mem_erase hi)
    have tr : IsTransversal K T := by
      intro i hi
      by_cases ie : i = e
      · subst i
        obtain ⟨x,hx⟩ := ht.1 f (mem_erase.mpr ⟨ef.symm,fk⟩)
        exact ⟨x,inter_subset_inter fe (Subset.refl _) hx⟩
      exact ht.1 _ (mem_erase.mpr ⟨ie,hi⟩)
    exact (cr _ ek).not_ge ((tau_le_card tr).trans ht.2.le)
  have rem : L \ B = (K \ O).erase f := by
    ext i
    have no : i ∈ K → i ≠ F := fun hi eq => fresh (mem_verts_of_mem hi (eq.symm ▸ tf))
    simp only [L,B,mem_sdiff,mem_insert,mem_erase]
    tauto
  have few : (L \ B).card + 1 = (K \ O).card := by rw [rem,card_erase_add_one hf]
  have u : L \ B ⊆ K.erase f := by
    rw [rem]
    exact fun _ hm => mem_erase.mpr ⟨(mem_erase.mp hm).1,(mem_sdiff.mp (mem_of_mem_erase hm)).1⟩
  have so : O ⊆ K.erase f :=
    fun _ hi => mem_erase.mpr ⟨fun eq => fo (eq ▸ hi),sub hi⟩
  obtain ⟨crit,eq⟩ := pad_critical cr kn fk fresh
  have m : Markable L B := by
    refine ⟨insert_subset_insert F so,cl.add_leaf (fun h => fresh (verts_mono sub h)) tf cF
      (fun _ he => apart _ (so he)),crit,pad_connected co fk _,?_,by omega,?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl|he
      · exact cF
      exact old _ he
    have existsJ : ∀ e ∈ L \ B, ∃ J ⊆ e, J.card = 2 ∧ ∀ g ∈ B, ¬ J ⊆ g := by
      intro e he
      have hm := he
      rw [rem] at hm
      obtain ⟨ne,em⟩ := mem_erase.mp hm
      obtain ⟨J,sj,cj,privateJ⟩ := (other _ em ne).2
      refine ⟨J,sj,cj,?_⟩
      intro g hg
      rcases mem_insert.mp hg with rfl|go
      · intro jg
        have := (card_le_card (subset_inter sj jg)).trans (apart e (u he))
        omega
      exact privateJ _ go
    choose! J hJ using existsJ
    exact ⟨J,fun _ ha _ hb _ => card_le_one_iff.mp (by omega : (L \ B).card ≤ 1) ha hb,hJ⟩
  have vs : verts L = insert t (verts K) := by
    change verts (insert (insert t f) (K.erase f)) = _
    rw [verts_insert,insert_union,← verts_insert,insert_erase fk]
  have out : F ∉ K.erase f := fun h => fresh (mem_verts_of_mem (mem_of_mem_erase h) tf)
  have ce : L.card = K.card := by
    rw [show L = insert F (K.erase f) from rfl,card_insert_of_notMem out,card_erase_add_one fk]
  have cv : (verts L).card = (verts K).card + 1 := by rw [vs, card_insert_of_notMem fresh]
  have leaf : L.filter (t ∈ ·) = {F} := by
    ext i
    rw [mem_filter,mem_singleton]
    refine ⟨fun hi => (mem_insert.mp hi.1).resolve_right (fun h =>
      fresh (mem_verts_of_mem (mem_of_mem_erase h) hi.2)),?_⟩
    rintro rfl
    exact ⟨mem_insert_self _ _,tf⟩
  refine ⟨m,?_,?_,vs,few,by rw [deg,leaf,card_singleton],fun _ he => apart _ (u he)⟩
  · unfold size
    omega
  change tau L = tau K at eq
  rw [ordinary_value,ordinary_value]
  omega

end JSP621.Score
