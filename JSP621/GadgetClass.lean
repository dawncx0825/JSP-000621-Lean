module
public import JSP621.GridTable
public import JSP621.GridSparse

/-! The five replacement edges preserve ClassQ, and no block can
use any of them, including a block in a proper subfamily. -/
@[expose] public section
namespace JSP621.Gadget
open E757 PA757 Finset Block Score
variable {α : Type*} [DecidableEq α] {g : Fin 9 → α} {H O : System α}

theorem trace_union (hg : Function.Injective g) (hd : Disjoint (V g) (verts H)) :
    traces (R g ∪ H) (V g) := by
  have zero : ∀ e ∈ H, (e ∩ V g).card = 0 := by
    intro e he
    exact card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp
      (hd.symm.mono_left (fun _ h => mem_verts_of_mem he h)))
  have tab : traces grid fresh := by decide
  constructor
  · intro e he
    rcases mem_union.mp he with he|he
    · have := new_size hg he;omega
    rw [zero _ he]; decide
  intro e he pos f hf eq
  have he := (mem_union.mp he).resolve_right (fun h => pos.ne' (zero _ h))
  have hf := (mem_union.mp hf).resolve_right (fun h => pos.ne' (eq.trans (zero _ h)))
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
  rw [fresh_image,← image_inter _ _ hg,card_image_of_injective _ hg] at pos
  rw [fresh_image,← image_inter _ _ hg,← image_inter _ _ hg,
    card_image_of_injective _ hg,card_image_of_injective _ hg] at eq
  rw [← image_inter _ _ hg,card_image_of_injective _ hg]
  exact (tab.2 _ ha pos _ hb eq).imp_left (congrArg (Finset.image g))

theorem zero_old (hg : Function.Injective g) :
    ∀ e ∈ R g ∪ H, (e ∩ V g).card = 0 → e ∈ H := by
  intro e he eq
  exact (mem_union.mp he).resolve_left (fun h => by have := new_size hg h;omega)

theorem no_touch (hg : Function.Injective g) (hd : Disjoint (V g) (verts H))
    (_hc : ClassQ H) {a : Score.Occ α} (ha : Score.Valid O (R g ∪ H) a) : a.1 ⊆ H := by
  obtain ⟨_,hb,k,p,hp,he,_⟩ := ha
  rw [he] at hb ⊢
  have sub : ∀ e ∈ base k, e ⊆ ends ∪ interior := by
    intro e hm x hx
    rw [← (incidence k).2.1]
    exact mem_biUnion.mpr ⟨e,hm,hx⟩
  exact image_subset_iff.mpr (transfer_test hp sub (block_test k)
    (image_subset_iff.mp hb) (trace_union hg hd) (zero_old hg))

theorem closed (hg : Function.Injective g) (hd : Disjoint (V g) (verts H))
    (hc : ClassQ H) : ClassQ (R g ∪ H) := by
  refine ⟨⟨union_linear hg hd hc,?_⟩,grid_sparse hg hd hc,?_⟩
  · rintro p hp ⟨h0,h1,h2,h3,h4⟩
    have all : ∀ e ∈ sp, e.image p ∈ R g ∪ H := by
      intro e he
      simp only [sp,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl|rfl|rfl <;>
        simp only [image_insert,image_singleton] <;> assumption
    have old := transfer_test (hp.injOn (s := ↑(univ : Finset (Fin 7))))
      (fun _ _ => subset_univ _) sp_test all (trace_union hg hd) (zero_old hg)
    apply hc.1.2 p hp
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [image_insert,image_singleton] using old {0,1,2} (by decide)
    · simpa only [image_insert,image_singleton] using old {0,3,4} (by decide)
    · simpa only [image_insert,image_singleton] using old {0,5,6} (by decide)
    · simpa only [image_insert,image_singleton] using old {1,3,5} (by decide)
    · simpa only [image_insert,image_singleton] using old {2,4,6} (by decide)
  rintro p hp ⟨h0,h1,h2,h3,h4,h5⟩
  have all : ∀ e ∈ cy, e.image p ∈ R g ∪ H := by
    intro e he
    simp only [cy,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [image_insert,image_singleton] <;> assumption
  have old := transfer_test (hp.injOn (s := ↑(univ : Finset (Fin 8))))
    (fun _ _ => subset_univ _) cy_test all (trace_union hg hd) (zero_old hg)
  apply hc.2.2 p hp
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [image_insert,image_singleton] using old {6,0,1} (by decide)
  · simpa only [image_insert,image_singleton] using old {7,1,2} (by decide)
  · simpa only [image_insert,image_singleton] using old {6,2,3} (by decide)
  · simpa only [image_insert,image_singleton] using old {7,3,4} (by decide)
  · simpa only [image_insert,image_singleton] using old {6,4,5} (by decide)
  · simpa only [image_insert,image_singleton] using old {7,5,0} (by decide)

end JSP621.Gadget
