module
public import JSP621.TerminalTriple

/-!
The minimal nonsparse family in §8.3 is unique. The intersection of
two obstructions contains the inserted edge, so the one-unit lower
bound for gaps already proves uniqueness by submodularity.
-/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {H G N C D : System α} {T : Finset α} {v : α}

structure Circuit (N C : System α) : Prop where
  sub : C ⊆ N
  ne : C.Nonempty
  bad : (verts C).card < C.card + 2
  minimal : ∀ R ⊂ C, R.Nonempty → R.card + 2 ≤ (verts R).card

theorem exists_circuit (bad : ¬ Sparse N) : ∃ C, Circuit N C := by
  classical
  have ex : ∃ n : ℕ, ∃ C ⊆ N, C.Nonempty ∧ (verts C).card < C.card + 2 ∧ C.card = n := by
    unfold Sparse at bad
    push Not at bad
    obtain ⟨V,hv,b⟩ := bad
    let C := N.filter (· ⊆ V)
    have sub : verts C ⊆ V := by
      intro x hx
      obtain ⟨e,he,xe⟩ := in_verts_iff.mp hx
      exact (mem_filter.mp he).2 xe
    change V.card < C.card + 2 at b
    exact ⟨_,C,filter_subset _ _,card_pos.mp (by omega),(card_le_card sub).trans_lt b,rfl⟩
  obtain ⟨C,sub,ne,bad,eq⟩ := Nat.find_spec ex
  refine ⟨C,sub,ne,bad,?_⟩
  intro R s r
  by_contra! no
  have := Nat.find_min' ex (show ∃ C ⊆ N, C.Nonempty ∧ (verts C).card < C.card + 2 ∧
    C.card = R.card from ⟨R,s.1.trans sub,r,no,rfl⟩)
  exact this.not_gt ((card_lt_card s).trans_eq eq)

theorem Circuit.nonsparse (c : Circuit N C) (hl : IsL3 N) : ¬ Sparse C := by
  intro sp
  obtain ⟨e,he⟩ := c.ne
  have ge := card_le_card (show e ⊆ verts C from fun _ h => mem_verts_of_mem he h)
  rw [hl.card3 _ (c.sub he)] at ge
  have b := sp (verts C) (by omega)
  rw [filter_true_of_mem (fun _ hf _ h => mem_verts_of_mem hf h)] at b
  exact c.bad.not_ge b

theorem Circuit.exact_gap (c : Circuit (insert T G) C) (a : TerminalTriple H G T) :
    (verts C).card = C.card + 1 :=
  le_antisymm (by have := c.bad;omega) (a.gap c.sub c.ne)

theorem Circuit.contains (c : Circuit (insert T G) C) (a : TerminalTriple H G T) : T ∈ C :=
  a.essential c.sub (fun good => c.nonsparse a.linear good.2.1)

theorem TerminalTriple.circuit_unique (a : TerminalTriple H G T) (c : Circuit (insert T G) C)
    (d : Circuit (insert T G) D) : C = D := by
  have n : (C ∩ D).Nonempty := ⟨T,mem_inter.mpr ⟨c.contains a,d.contains a⟩⟩
  have m := a.gap (union_subset c.sub d.sub) (c.ne.mono subset_union_left)
  rw [verts_union] at m
  have sub : verts (C ∩ D) ⊆ verts C ∩ verts D :=
    subset_inter (verts_mono inter_subset_left) (verts_mono inter_subset_right)
  have gap : (verts (C ∩ D)).card < (C ∩ D).card + 2 := by
    have := card_le_card sub
    have := card_union_add_card_inter C D
    have := card_union_add_card_inter (verts C) (verts D)
    have := c.exact_gap a
    have := d.exact_gap a
    omega
  have left : C ⊆ C ∩ D := by
    by_contra no
    exact gap.not_ge (c.minimal _ ⟨inter_subset_left,no⟩ n)
  have right : D ⊆ C ∩ D := by
    by_contra no
    exact gap.not_ge (d.minimal _ ⟨inter_subset_right,no⟩ n)
  exact Subset.antisymm (left.trans inter_subset_right) (right.trans inter_subset_left)

theorem TerminalTriple.only_circuit (a : TerminalTriple H G T)
    (bad : ¬ Sparse (insert T G)) : ∃! C, Circuit (insert T G) C := by
  obtain ⟨C,c⟩ := exists_circuit bad
  exact ⟨C,c,fun _ d => a.circuit_unique d c⟩

theorem Circuit.min_deg (c : Circuit N C) (hl : IsL3 N) (hv : v ∈ verts C) :
    2 ≤ deg C v := by
  by_contra! low
  obtain ⟨e,he,ve⟩ := in_verts_iff.mp hv
  have nv : v ∉ verts (C.erase e) := by
    intro hm
    obtain ⟨r,hr,vr⟩ := in_verts_iff.mp hm
    exact (mem_erase.mp hr).1 (card_le_one.mp (show deg C v ≤ 1 by omega)
      _ (mem_filter.mpr ⟨mem_of_mem_erase hr,vr⟩) _ (mem_filter.mpr ⟨he,ve⟩))
  have n : (C.erase e).Nonempty := by
    have := card_le_card (show e ⊆ verts C from fun _ h => mem_verts_of_mem he h)
    rw [hl.card3 _ (c.sub he)] at this
    have := c.bad
    exact card_pos.mp (by rw [card_erase_of_mem he];omega)
  have less : verts (C.erase e) ⊂ verts C :=
    ⟨verts_mono (erase_subset _ _),fun s => nv (s hv)⟩
  have b := c.minimal _ (erase_ssubset he) n
  rw [card_erase_of_mem he] at b
  have := card_lt_card less
  have := c.bad
  omega

theorem survives_delete (hl : IsL3 N) (sub : C ⊆ N) (lo : ∀ x ∈ verts C, 2 ≤ deg C x)
    (v : α) : verts (del C {v}) = (verts C).erase v := by
  ext x
  constructor
  · intro h
    exact mem_erase.mpr ⟨fun eq => disjoint_left.mp (disjoint_verts_del _ _) h
      (mem_singleton.mpr eq),verts_mono (del_subset _ _) h⟩
  intro hx
  obtain ⟨ne,hx⟩ := mem_erase.mp hx
  obtain ⟨e,he,f,hf,ef⟩ := one_lt_card.mp (lo _ hx)
  obtain ⟨he,xe⟩ := mem_filter.mp he
  obtain ⟨hf,xf⟩ := mem_filter.mp hf
  by_cases ve : v ∈ e
  · have vf : v ∉ f := fun hit => ef (eq_of_two_common hl (sub he) (sub hf) ne xe ve xf hit)
    exact mem_verts_of_mem (mem_del_of_not_mem hf vf) xf
  exact mem_verts_of_mem (mem_del_of_not_mem he ve) xe

theorem Circuit.after_delete (c : Circuit (insert T G) C) (a : TerminalTriple H G T)
    (hv : v ∈ verts C) (dv : deg C v ≤ 3) :
    verts (del C {v}) = (verts C).erase v ∧ Connected (del C {v}) := by
  have support := survives_delete a.linear c.sub (fun _ => c.min_deg a.linear) v
  have count : (verts (del C {v})).card = (del C {v}).card + deg C v := by
    have := card_eq_card_del_add_deg C v
    rw [support,card_erase_of_mem hv,c.exact_gap a]
    omega
  have n : (del C {v}).Nonempty := by
    obtain ⟨e,he⟩ := c.ne
    have := card_le_card (show e ⊆ verts C from fun _ h => mem_verts_of_mem he h)
    rw [a.linear.card3 _ (c.sub he)] at this
    have pos : (verts (del C {v})).Nonempty :=
      card_pos.mp (by rw [support,card_erase_of_mem hv];omega)
    obtain ⟨x,hx⟩ := pos
    obtain ⟨r,hr,_⟩ := in_verts_iff.mp hx
    exact ⟨r,hr⟩
  refine ⟨support,n,?_⟩
  intro A B na nb dis eq
  have sa : A ⊆ del C {v} := eq ▸ subset_union_left
  have sb : B ⊆ del C {v} := eq ▸ subset_union_right
  have := c.minimal _ (lt_of_le_of_lt sa (del_strict hv)) na
  have := c.minimal _ (lt_of_le_of_lt sb (del_strict hv)) nb
  rw [← eq,verts_union,card_union_of_disjoint dis] at count
  have := card_union_add_card_inter (verts A) (verts B)
  omega

end JSP621.Score
