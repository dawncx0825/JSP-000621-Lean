module

public import Solution

@[expose] public section

/-! Equality in the midpoint count. The injectivity argument adapts
Erdos757EightFifteenths.card_add_two_le (Gilson via Ouahchi, Apache-2.0). -/

namespace JSP621
open E757 Erdos757EightFifteenths
variable {F : Finset ℝ}

theorem mid_injective (h : Is45 (F : Set ℝ)) :
    Set.InjOn mid ↑(apEdges F) := by
  intro e he f hf heq
  obtain ⟨x, y, z, hx, _, hz, hxy, hyz, hs, rfl⟩ := mem_apEdges.mp he
  obtain ⟨u, v, w, hu, _, hw, huv, hvw, ht, rfl⟩ := mem_apEdges.mp hf
  rw [mid_eq hxy hyz hs, mid_eq huv hvw ht] at heq
  subst v
  rcases weakSidon h hx hz hu hw (by linarith) (by linarith) (by linarith) with
    ⟨rfl, rfl⟩ | ⟨he', _⟩
  · rfl
  · linarith

/-- Saturation forces every interior point to be the unique midpoint of
an arithmetic progression in the set. -/
theorem midpoint_saturation (h : Is45 (F : Set ℝ)) (hne : F.Nonempty)
    (hs : (apEdges F).card + 2 = F.card)
    {a : ℝ} (ha : a ∈ F) (hl : F.min' hne < a) (hu : a < F.max' hne) :
    ∃! e, e ∈ apEdges F ∧ mid e = a := by
  let I := (F.erase (F.min' hne)).erase (F.max' hne)
  have sub : (apEdges F).image mid ⊆ I := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨u, v, w, hu', hv, hw, huv, hvw, ht, rfl⟩ := mem_apEdges.mp he
    rw [mid_eq huv hvw ht]
    exact Finset.mem_erase.mpr ⟨(hvw.trans_le (F.le_max' w hw)).ne,
      Finset.mem_erase.mpr ⟨(lt_of_le_of_lt (F.min'_le u hu') huv).ne',hv⟩⟩
  have hi : F.max' hne ∈ F.erase (F.min' hne) :=
    Finset.mem_erase.mpr ⟨(hl.trans hu).ne', F.max'_mem hne⟩
  have eq : (apEdges F).image mid = I := by
    apply Finset.eq_of_subset_of_card_le sub
    unfold I
    rw [Finset.card_image_of_injOn (mid_injective h), Finset.card_erase_of_mem hi,
      Finset.card_erase_of_mem (F.min'_mem hne)]
    omega
  have ha' : a ∈ I := Finset.mem_erase.mpr ⟨hu.ne, Finset.mem_erase.mpr ⟨hl.ne',ha⟩⟩
  rw [← eq] at ha'
  obtain ⟨e, he, hy⟩ := Finset.mem_image.mp ha'
  exact ⟨e, ⟨he,hy⟩, fun f hf => mid_injective h hf.1 he (hf.2.trans hy.symm)⟩

end JSP621
