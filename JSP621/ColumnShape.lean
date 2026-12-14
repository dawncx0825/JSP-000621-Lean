module
public import JSP621.CleanColumn

/-! The upper row system in §14. Every terminal occurs in an exterior
witness. The full folded system differs by the lower row and its two
separate arms. -/
@[expose] public section
namespace JSP621.Score.CleanColumn
open E757 PA757 Finset Block Obstruction FiveFrame Five Merge
variable {α : Type*} [DecidableEq α] {N A H : System α} {g : ℕ → α}
  {i j : ℕ} {e : Finset α} {x : α}

def core (N A : System α) (g : ℕ → α) := insert (top g) (trimmed N A g)
def ends (N A : System α) (g : ℕ → α) := offPair N A g 4 ∪ offPair N A g 5
def markedArm (N A : System α) (g : ℕ → α) (i : ℕ) := insert (g 0) (offPair N A g i)

local notation "B" => del N (verts A)
local notation "P" => offPair N A g
local notation "V" => top g
local notation "G" => core N A g
local notation "R" => merged (N \ A) (g 0) (g 3)
local notation "T" => trimmed N A g
local notation "D" => markedArm N A g

variable (d : CleanColumn N A g)
include d

theorem sing : ∀ i ∈ rim, {i} ∈ groups N A g := by rw [d.groups_eq,d.single_eq];decide

theorem diagram (h : FiveHost H N A) : Diagram N A g :=
  ⟨d.toFiveFrame,d.sing _ (by decide),d.sing _ (by decide),d.sing _ (by decide),
    h.apart d.toFiveFrame d.single_eq,h.apart12 d.toFiveFrame d.single_eq⟩

theorem linear (h : FiveHost H N A) : IsL3 G := by
  have sub : G ⊆ insert V R := insert_subset_insert _ (del_subset _ _)
  have lin := (d.diagram h).linear
  exact ⟨fun _ he => lin.card3 _ (sub he),fun _ he _ hf => lin.linear _ (sub he) _ (sub hf)⟩

theorem supported (hi : i ∈ rim) : P i ⊆ verts B := by
  obtain ⟨j,ij⟩ := (show ∀ i ∈ rim, ∃ j ∈ rim, {i,j} ∈ linkedPairs by decide) _ hi
  obtain ⟨W,wb,real⟩ := (d.witness i j ij.2).2
  exact fun _ h => Exterior.support_mono wb (mem_sdiff.mp (real.symm.witness.terminals h)).1

theorem ends_sub : ends N A g ⊆ verts B :=
  union_subset (d.supported (by decide)) (d.supported (by decide))

theorem ends_card : (ends N A g).card = 4 := by
  rw [ends,card_union_of_disjoint (d.apart _ (by decide) _ (by decide) (by decide)),
    (d.single (d.sing 4 (by decide))).1,(d.single (d.sing 5 (by decide))).1]

theorem outside : verts N = verts A ∪ verts B := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨e,he,xe⟩ := in_verts_iff.mp hx
    by_cases xa : x ∈ verts A
    · exact mem_union_left _ xa
    apply mem_union_right
    by_cases ed : Disjoint e (verts A)
    · exact mem_verts_of_mem (mem_filter.mpr ⟨he,ed⟩) xe
    have old : e ∈ N \ A := mem_sdiff.mpr ⟨he,fun ea => xa (mem_verts_of_mem ea xe)⟩
    obtain ⟨y,ye,ya⟩ := not_disjoint_iff.mp ed
    obtain ⟨i,hi,rfl⟩ := d.rim_of_external old ye ya
    apply d.supported hi
    rw [offPair,d.arm_eq hi old ye]
    exact mem_sdiff.mpr ⟨xe,xa⟩
  exact union_subset (Exterior.support_mono d.sub) (Exterior.support_mono (del_subset _ _))

theorem exterior_sub : B ⊆ T := by
  intro e he
  obtain ⟨en,ed⟩ := mem_filter.mp he
  have old : e ∈ N \ A := mem_sdiff.mpr ⟨en,fun ea => (mem_sdiff.mp (d.base_removed ea)).2 he⟩
  have fix : ∀ y ∈ e, send (g 0) (g 3) y = id y := fun y h =>
    ite_eq_right (fun eq : y = g 3 => disjoint_left.mp ed h (eq.symm ▸ (d.point (by decide)).1))
  refine mem_filter.mpr ⟨mem_image.mpr ⟨e,old,(image_congr fix).trans image_id⟩,?_⟩
  apply ed.mono_right
  have hb := d.label.edge (show {6,4,5} ∈ five by decide)
  exact fun x hx => mem_verts_of_mem hb (by simpa only [bot,image_insert,image_singleton] using hx)

theorem top_sub : V ⊆ verts A := fun _ hx =>
  ((model_load d.toFiveFrame).2 _ (mem_union_left _ hx)).1

theorem bottom_arms (hi : i ∈ ({4,5} : Finset ℕ)) :
    insert (g i) (P i) ∈ R ∧ g i ∈ bot g ∧ insert (g i) (P i) ∉ T := by
  have ir := (show ({4,5} : Finset ℕ) ⊆ rim by decide) hi
  obtain ⟨_,dis,old⟩ := d.single (d.sing i ir)
  have neq : g i ≠ g 3 := fun e => (show 3 ∉ ({4,5} : Finset ℕ) by decide)
    (d.inj ((show rim ⊆ seven by decide) ir) (by decide) e ▸ hi)
  have fix : ∀ y ∈ P i, send (g 0) (g 3) y = id y := fun y h =>
    ite_eq_right (fun eq : y = g 3 => disjoint_left.mp dis h (eq.symm ▸ (d.point (by decide)).1))
  have ib : g i ∈ bot g := mem_insert_of_mem (by simpa using mem_image_of_mem g hi)
  refine ⟨mem_image.mpr ⟨_,old,?_⟩,ib,fun h =>
    disjoint_left.mp (mem_filter.mp h).2 (mem_insert_self _ _) ib⟩
  rw [image_insert,(image_congr fix).trans image_id,show send _ _ (g i) = g i from ite_eq_right neq]

theorem folded :
    R = insert (insert (g 4) (P 4)) (insert (insert (g 5) (P 5)) T) := by
  refine Subset.antisymm ?_ (insert_subset (d.bottom_arms (by decide)).1
    (insert_subset (d.bottom_arms (by decide)).1 (del_subset _ _)))
  intro e he
  by_cases dis : Disjoint e (bot g)
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨he,dis⟩))
  obtain ⟨x,xe,xb⟩ := not_disjoint_iff.mp dis
  have neq : x ≠ g 0 := by
    intro eq
    simp only [bot,mem_insert,mem_singleton,eq] at xb
    rcases xb with b|b|b <;> exact (pair_ne d.toFiveFrame (by decide) (by decide) (by decide)) b
  have u := fun f (hf : f ∈ R) (xf : x ∈ f) =>
    card_le_one.mp (model_low d.toFiveFrame ((model_load d.toFiveFrame).2 _
      (mem_union_right _ xb)).1 neq) _ (mem_filter.mpr ⟨he,xe⟩) _ (mem_filter.mpr ⟨hf,xf⟩)
  simp only [bot,mem_insert,mem_singleton] at xb
  rcases xb with rfl|rfl|rfl
  · exact ((model_six d.toFiveFrame).2 (mem_verts_of_mem he xe)).elim
  · exact mem_insert.mpr (Or.inl (u _ (d.bottom_arms (by decide)).1 (mem_insert_self _ _)))
  exact mem_insert_of_mem (mem_insert.mpr (Or.inl (u _ (d.bottom_arms (by decide)).1 (mem_insert_self _ _))))

theorem edges (h : FiveHost H N A) : (G).card + 6 = N.card := by
  have orig := model_old_linear d.toFiveFrame
  have count : (R).card = (N \ A).card := card_image_of_injOn
    (model_inj orig ((d.diagram h).identified.linear orig))
  have neq : insert (g 4) (P 4) ≠ insert (g 5) (P 5) := by
    intro eq
    have mem := eq ▸ (show g 4 ∈ insert (g 4) (P 4) from mem_insert_self _ _)
    exact (mem_insert.mp mem).elim (pair_ne d.toFiveFrame (by decide) (by decide) (by decide))
      (fun v => (mem_sdiff.mp v).2 (d.point (by decide)).1)
  have vt : V ∉ T := fun h => model_top d.toFiveFrame (mem_insert_of_mem (mem_filter.mp h).1)
  rw [d.folded,card_insert_of_notMem (fun k => (mem_insert.mp k).elim neq
    (d.bottom_arms (by decide)).2.2),card_insert_of_notMem (d.bottom_arms (by decide)).2.2] at count
  rw [core,card_insert_of_notMem vt]
  have := card_sdiff_add_card_eq_card d.sub
  have := d.card
  omega

theorem trim_cases (h : FiveHost H N A) (he : e ∈ T) :
    e ∈ B ∨ e = D 0 ∨ e = D 3 ∨ e = insert (g 1) (P 1) ∨ e = insert (g 2) (P 2) := by
  have a := d.diagram h
  by_cases eb : e ∈ B
  · exact Or.inl eb
  right
  obtain ⟨x,xe,xv⟩ := not_disjoint_iff.mp (fun q => eb (a.off he q))
  have er := (mem_filter.mp he).1
  simp only [top,mem_insert,mem_singleton] at xv
  rcases xv with rfl|rfl|rfl
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp er
    rcases model_original xe with zu|zu
    · exact Or.inl (a.single_z hu a.zero zu (Or.inl rfl))
    exact Or.inr (Or.inl (a.single_z hu (d.sing _ (by decide)) zu (Or.inr rfl)))
  · exact Or.inr (Or.inr (Or.inl (a.port_unique (by decide) er xe)))
  exact Or.inr (Or.inr (Or.inr (a.port_unique (by decide) er xe)))

theorem marked_mem (h : FiveHost H N A) (hi : i ∈ ({0,3} : Finset ℕ)) : D i ∈ T := by
  have ir := (show ({0,3} : Finset ℕ) ⊆ rim by decide) hi
  have a := d.diagram h
  obtain ⟨_,dis,old⟩ := d.single (d.sing i ir)
  refine mem_filter.mpr ⟨mem_image.mpr ⟨_,old,a.single_z old (d.sing i ir)
    (mem_insert_self _ _) (by simpa only [mem_insert,mem_singleton] using hi)⟩,?_⟩
  rw [markedArm,disjoint_insert_left]
  exact ⟨disjoint_left.mp a.disjoint_rows (mem_insert_self _ _),
    dis.mono_right (fun _ hx => a.row_sub (mem_union_right _ hx))⟩

theorem support_core (h : FiveHost H N A) : verts G = V ∪ verts B := by
  rw [core,verts_insert]
  refine Subset.antisymm (union_subset subset_union_left ?_)
    (union_subset_union (Subset.refl _) (Exterior.support_mono d.exterior_sub))
  intro x hx
  obtain ⟨e,he,xe⟩ := in_verts_iff.mp hx
  have arm (i j : ℕ) (ir : i ∈ rim) (jv : g j ∈ V) (hx : x ∈ insert (g j) (P i)) :
      x ∈ V ∪ verts B := (mem_insert.mp hx).elim (fun eq => mem_union_left _ (eq.symm ▸ jv))
        (fun hp => mem_union_right _ (d.supported ir hp))
  rcases d.trim_cases h he with eb|rfl|rfl|rfl|rfl
  · exact mem_union_right _ (mem_verts_of_mem eb xe)
  · exact arm 0 0 (by decide) (by simp [top]) xe
  · exact arm 3 0 (by decide) (by simp [top]) xe
  · exact arm 1 1 (by decide) (by simp [top]) xe
  exact arm 2 2 (by decide) (by simp [top]) xe

omit d in
theorem exterior_disjoint (N A : System α) : Disjoint (verts A) (verts (del N (verts A))) := by
  apply disjoint_left.mpr
  intro x xa xb
  obtain ⟨e,he,xe⟩ := in_verts_iff.mp xb
  exact disjoint_left.mp (mem_filter.mp he).2 xe xa

theorem points_core (h : FiveHost H N A) : (verts G).card + 4 = (verts N).card := by
  have dis := exterior_disjoint N A
  rw [d.support_core h,d.outside,card_union_of_disjoint (dis.mono_left d.top_sub),
    card_union_of_disjoint dis,d.points,(d.diagram h).top_card]
  omega

theorem size_core (h : FiveHost H N A) : size G + 10 = size N := by
  have := d.points_core h
  have := d.edges h
  unfold size
  omega

theorem compare {U : Finset α} (tr : IsTransversal G U) (hit : g 4 ∈ U ∨ g 5 ∈ U)
    (left : g 4 ∈ U ∨ (P 4 ∩ U).Nonempty) (right : g 5 ∈ U ∨ (P 5 ∩ U).Nonempty) :
    tau N ≤ U.card + 1 := by
  apply comparison d.toFiveFrame
  intro e he
  rw [Five.model,d.folded] at he
  simp only [mem_insert] at he
  rcases he with rfl|rfl|rfl|rfl|he
  · exact tr _ (mem_insert_self _ _)
  · rcases hit with ht|ht
    · exact ⟨_,mem_inter.mpr ⟨by simp [bot],ht⟩⟩
    exact ⟨_,mem_inter.mpr ⟨by simp [bot],ht⟩⟩
  · rcases left with ht|⟨x,hx⟩
    · exact ⟨_,mem_inter.mpr ⟨mem_insert_self _ _,ht⟩⟩
    exact ⟨x,mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩⟩
  · rcases right with ht|⟨x,hx⟩
    · exact ⟨_,mem_inter.mpr ⟨mem_insert_self _ _,ht⟩⟩
    exact ⟨x,mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩⟩
  exact tr _ (mem_insert_of_mem he)

omit d in
private theorem enlarge {U : Finset α} (tr : IsTransversal G U) (y : α) :
    IsTransversal G (insert y U) := by
  intro e he
  obtain ⟨x,hx⟩ := tr _ he
  exact ⟨_,mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_insert_of_mem (mem_inter.mp hx).2⟩⟩

theorem tau_lower (h : FiveHost H N A) : tau N ≤ tau G + 3 := by
  obtain ⟨U,⟨tr,eq⟩,_⟩ := exists_tauSet (E:=G) (fun e he => card_pos.mp (by rw [(d.linear h).card3 _ he];decide))
  have c := d.compare (enlarge (enlarge tr (g 5)) (g 4))
    (Or.inl (mem_insert_self _ _)) (Or.inl (mem_insert_self _ _))
    (Or.inl (mem_insert_of_mem (mem_insert_self _ _)))
  have := card_insert_le (g 5) U
  have := card_insert_le (g 4) (insert (g 5) U)
  omega

theorem tau_hit {U : Finset α} (tr : IsTransversal G U)
    (hit : (ends N A g ∩ U).Nonempty) : tau N ≤ U.card + 2 := by
  obtain ⟨x,hx⟩ := hit
  obtain ⟨xe,xu⟩ := mem_inter.mp hx
  rcases mem_union.mp xe with xp|xp
  · have c := d.compare (enlarge tr (g 5)) (Or.inr (mem_insert_self _ _))
      (Or.inr ⟨x,mem_inter.mpr ⟨xp,mem_insert_of_mem xu⟩⟩) (Or.inl (mem_insert_self _ _))
    have := card_insert_le (g 5) U
    omega
  have c := d.compare (enlarge tr (g 4)) (Or.inl (mem_insert_self _ _))
    (Or.inl (mem_insert_self _ _)) (Or.inr ⟨x,mem_inter.mpr ⟨xp,mem_insert_of_mem xu⟩⟩)
  have := card_insert_le (g 4) U
  omega

theorem value_core (h : FiveHost H N A) :
    value unitCost G = 23 + 9 * (tau G : ℤ) - 9 * tau N := by
  have val := h.val
  have := d.points_core h
  have := d.edges h
  rw [ordinary_value] at val ⊢
  omega

end JSP621.Score.CleanColumn
