module
public import JSP621.FirstQ
public import JSP621.MarkTransfer

/-!
Identification of two incompatible vertices, §6 of the supplied P3
argument. For the cover and connectivity arguments neither vertex
has to be a leaf. Edge injectivity follows from criticality alone
once the cover number is unchanged.
-/
@[expose] public section
namespace JSP621.Merge
open E757 PA757 Finset Packing Score
variable {α : Type*} [DecidableEq α] {C : System α} {x y : α}

def send (x y z : α) := if z = y then x else z

def merged (C : System α) (x y : α) : System α := C.image (Finset.image (send x y))

theorem project {T : Finset α} (ht : IsTransversal C T) (x y : α) :
    IsTransversal (merged C x y) (T.image (send x y)) := by
  intro e he
  obtain ⟨b,hb,rfl⟩ := mem_image.mp he
  obtain ⟨z,hz⟩ := ht b hb
  exact ⟨send x y z,mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hz).1,
    mem_image_of_mem _ (mem_inter.mp hz).2⟩⟩

theorem tau_le (hne : ∀ e ∈ C, e.Nonempty) (x y : α) :
    tau (merged C x y) ≤ tau C := by
  obtain ⟨T,ht,_⟩ := exists_tauSet hne
  exact (tau_le_card (project ht.1 x y)).trans (card_image_le.trans ht.2.le)

theorem nonempty (hne : ∀ e ∈ C, e.Nonempty) (x y : α) :
    ∀ e ∈ merged C x y, e.Nonempty := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  exact (hne a ha).image _

/-- Lifting a smaller cover would give an optimal cover of C through
both identified vertices. -/
theorem tau_eq (hne : ∀ e ∈ C, e.Nonempty) (hi : Incomp C x y) :
    tau (merged C x y) = tau C := by
  refine le_antisymm (tau_le hne x y) ?_
  obtain ⟨T,ht,_⟩ := exists_tauSet (nonempty hne x y)
  have lift : ∀ e ∈ C, ∃ z ∈ e, send x y z ∈ T := by
    intro e he
    obtain ⟨z,hz⟩ := ht.1 _ (mem_image_of_mem (image (send x y)) he)
    obtain ⟨hz,hm⟩ := mem_inter.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact ⟨a,ha,hm⟩
  by_cases hx : x ∈ T
  · have htr : IsTransversal C (insert y T) := by
      intro e he
      obtain ⟨z,hz,hm⟩ := lift e he
      refine ⟨z,mem_inter.mpr ⟨hz,?_⟩⟩
      by_cases hy : z = y
      · exact mem_insert.mpr (Or.inl hy)
      exact mem_insert_of_mem (by simpa [send,hy] using hm)
    have := ht.2
    have := tau_le_card htr
    have := card_insert_le y T
    by_contra! h
    exact hi _ ⟨htr,by omega⟩ ⟨mem_insert_of_mem hx,mem_insert_self _ _⟩
  have htr : IsTransversal C T := by
    intro e he
    obtain ⟨z,hz,hm⟩ := lift e he
    by_cases hy : z = y
    · exact (hx (by simpa [send,hy] using hm)).elim
    exact ⟨z,mem_inter.mpr ⟨hz,by simpa [send,hy] using hm⟩⟩
  exact (tau_le_card htr).trans ht.2.le

theorem critical (hne : ∀ e ∈ C, e.Nonempty) (cr : Critical C) (hi : Incomp C x y) :
    Critical (merged C x y) := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  have hu := fun b (h : b ∈ C.erase a) => hne b (mem_of_mem_erase h)
  have hs : (merged C x y).erase (a.image (send x y)) ⊆ merged (C.erase a) x y := by
    intro f hf
    obtain ⟨hn,hf⟩ := mem_erase.mp hf
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
    exact mem_image_of_mem _ (mem_erase.mpr ⟨fun h => hn (h ▸ rfl),hb⟩)
  rw [tau_eq hne hi]
  exact ((tau_mono (nonempty hu x y) hs).trans (tau_le hu x y)).trans_lt (cr _ ha)

theorem edge_inj (hne : ∀ e ∈ C, e.Nonempty) (cr : Critical C) (hi : Incomp C x y) :
    Set.InjOn (Finset.image (send x y)) ↑C := by
  intro a ha b hb heq
  by_contra h
  have hs : merged C x y ⊆ merged (C.erase a) x y := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    by_cases hm : f = a
    · rw [hm,heq]
      exact mem_image_of_mem _ (mem_erase.mpr ⟨Ne.symm h,hb⟩)
    exact mem_image_of_mem _ (mem_erase.mpr ⟨hm,hf⟩)
  have hu := fun b (hm : b ∈ C.erase a) => hne b (mem_of_mem_erase hm)
  have hl := ((tau_mono (nonempty hu x y) hs).trans (tau_le hu x y)).trans_lt (cr _ ha)
  exact (tau_eq hne hi).not_lt hl

theorem connected (co : Connected C) (x y : α) : Connected (merged C x y) := by
  refine ⟨co.1.image _,?_⟩
  intro A B hA hB hd he
  let L := fun S : System α => C.filter (fun e => e.image (send x y) ∈ S)
  have hn : ∀ S ⊆ merged C x y, S.Nonempty → (L S).Nonempty := by
    rintro S hs ⟨e,he⟩
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (hs he)
    exact ⟨b,mem_filter.mpr ⟨hb,he⟩⟩
  have hdis : Disjoint (L A) (L B) :=
    disjoint_left.mpr fun _ ha hb => disjoint_left.mp hd (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hu : L A ∪ L B = C := by
    refine Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _)) ?_
    intro e hm
    have hi : e.image (send x y) ∈ A ∪ B := by rw [he]; exact mem_image_of_mem _ hm
    exact mem_union.mpr ((mem_union.mp hi).imp (fun h => mem_filter.mpr ⟨hm,h⟩)
      (fun h => mem_filter.mpr ⟨hm,h⟩))
  have link := co.2 _ _ (hn A (by rw [← he]; exact subset_union_left) hA)
    (hn B (by rw [← he]; exact subset_union_right) hB) hdis hu
  obtain ⟨z,hz⟩ := card_pos.mp link
  have hv : ∀ S, z ∈ verts (L S) → send x y z ∈ verts S := by
    intro S h
    obtain ⟨e,he,hze⟩ := in_verts_iff.mp h
    exact mem_verts_of_mem (mem_filter.mp he).2 (mem_image_of_mem _ hze)
  exact card_pos.mpr ⟨send x y z,mem_inter.mpr ⟨hv A (mem_inter.mp hz).1,hv B (mem_inter.mp hz).2⟩⟩

theorem support (hx : x ∈ verts C) (ne : x ≠ y) :
    verts (merged C x y) = (verts C).erase y := by
  ext z
  constructor
  · intro hz
    obtain ⟨e,he,hze⟩ := in_verts_iff.mp hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hze
    by_cases h : w = y
    · simpa [send,h] using (mem_erase.mpr ⟨ne,hx⟩ : x ∈ (verts C).erase y)
    exact mem_erase.mpr (by simpa [send,h] using And.intro h (mem_verts_of_mem hb hw))
  intro hz
  obtain ⟨hz,hv⟩ := mem_erase.mp hz
  obtain ⟨e,he,hze⟩ := in_verts_iff.mp hv
  have h := mem_verts_of_mem (mem_image_of_mem (image (send x y)) he)
    (mem_image_of_mem (send x y) hze)
  simpa [merged,send,hz] using h

theorem counts (hne : ∀ e ∈ C, e.Nonempty) (cr : Critical C)
    (hx : x ∈ verts C) (hy : y ∈ verts C) (ne : x ≠ y) (hi : Incomp C x y) :
    size (merged C x y) + 1 = size C ∧ value unitCost (merged C x y) = value unitCost C + 2 := by
  have hm : (merged C x y).card = C.card := card_image_of_injOn (edge_inj hne cr hi)
  have hv : (verts (merged C x y)).card + 1 = (verts C).card := by
    rw [support hx ne,card_erase_of_mem hy]
    have := card_pos.mpr ⟨y,hy⟩
    omega
  unfold size
  rw [ordinary_value,ordinary_value,tau_eq hne hi]
  omega

end JSP621.Merge
