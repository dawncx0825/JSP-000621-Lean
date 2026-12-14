module
public import JSP621.CopyMap

/-! Gap, valence and load at a distinguished edge for copies of F and Q. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
  {A B N : System α} {D : System β} {g : α → β} {T : Finset α}

namespace Copy

private theorem basics : ∀ A ∈ ({five,six} : Finset (System ℕ)),
    (A.card = 5 ∨ A.card = 6) ∧ Overlap.shape A := by decide +kernel

theorem count (a : Copy A) : A.card = 5 ∨ A.card = 6 := by
  obtain ⟨R,r,g,d⟩ := a
  rw [← d.card]
  exact (basics R r).1

theorem gap (a : Copy A) : (verts A).card = A.card + 2 := by
  obtain ⟨R,r,g,d⟩ := a
  rw [← d.points,← d.card]
  exact (basics R r).2.1

theorem low (a : Copy A) (x : α) (hx : x ∈ verts A) : 2 ≤ deg A x := by
  obtain ⟨R,r,g,d⟩ := a
  rw [← d.support] at hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rw [← d.degree hi]
  exact (basics R r).2.2.1 i hi

theorem hub (a : Copy A) (n : A.card = 6) (ht : T ∈ A) : ∃ x ∈ T, deg A x = 3 := by
  obtain ⟨R,r,g,d⟩ := a
  rw [← d.eq] at ht
  obtain ⟨e,he,rfl⟩ := mem_image.mp ht
  obtain ⟨i,hi,dg⟩ := (basics R r).2.2.2 (d.card.trans n) e he
  exact ⟨g i,mem_image_of_mem _ hi,(d.degree (mem_verts_of_mem he hi)).symm.trans dg⟩

theorem load (a : Copy A) (ht : T ∈ A) : A.card + 1 ≤ ∑ x ∈ T, deg A x := by
  obtain ⟨R,r,g,d⟩ := a
  rw [← d.eq] at ht
  obtain ⟨e,he,rfl⟩ := mem_image.mp ht
  rw [← d.card,sum_image (d.on_edge he)]
  exact (Overlap.anchor_load R r e he).trans (sum_le_sum fun i hi =>
    (d.degree (mem_verts_of_mem he hi)).le)

theorem strict_gap (a : Copy A) (s : B ⊂ A) (n : 2 ≤ B.card) :
    B.card + 3 ≤ (verts B).card := by
  obtain ⟨R,r,g,d⟩ := a
  obtain ⟨U,u,l⟩ := d.pull s.1
  rw [← l.card,← l.points]
  exact (Obstruction.gaps R r).2 U (mem_powerset.mpr u) (by rw [l.card];exact n)
    (by rw [l.card,d.card];exact card_lt_card s)

theorem no_circuit (a : Copy A) (hl : IsL3 N) (c : Circuit N B) (s : B ⊆ A) : False := by
  obtain ⟨e,he⟩ := c.ne
  have := card_le_card (show e ⊆ verts B from fun _ h => mem_verts_of_mem he h)
  rw [hl.card3 _ (c.sub he)] at this
  have := c.bad
  rcases eq_or_ssubset_of_subset s with rfl|proper
  · have := a.gap;omega
  have := a.strict_gap proper (by omega)
  omega

theorem image (a : Copy A) (d : Label A D g) : Copy D := by
  obtain ⟨R,r,f,l⟩ := a
  exact ⟨R,r,g ∘ f,l.comp d⟩

end Copy

theorem Label.shape {R : System ℕ} {r : ℕ → α} (d : Label R A r)
    (a : Copy A) : Overlap.shape R := by
  refine ⟨d.points.trans (a.gap.trans (by rw [d.card])),?_,?_⟩
  · intro i hi
    exact (a.low _ (d.vertex hi)).trans (d.degree hi).ge
  intro six e he
  obtain ⟨x,hx,hg⟩ := a.hub (d.card.symm.trans six) (d.edge he)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨i,hi,(d.degree (mem_verts_of_mem he hi)).trans hg⟩

theorem Label.load (d : Label A D g) (a : Copy D) (ht : T ∈ A) :
    A.card + 1 ≤ ∑ i ∈ T, deg A i := by
  have := a.load (d.edge ht)
  rw [sum_image (d.on_edge ht),← d.card] at this
  exact this.trans (sum_le_sum fun i hi => (d.degree (mem_verts_of_mem ht hi)).ge)

end JSP621.Score
