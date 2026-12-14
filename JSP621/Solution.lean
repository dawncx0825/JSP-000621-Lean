module
public import JSP621.LastHub
public import JSP621.HubCubic
public import JSP621.Main

/-! The sharp Sidon proportion for finite real (4,5)-sets.
The last two bounds on the degree of the shared hub are incompatible. -/
@[expose] public section
namespace JSP621
open E757 Erdos757EightFifteenths

/-- The universal cover inequality, including the empty set. -/
theorem five_ninths_cover :
    ∀ F : Finset ℝ, Is45 (F : Set ℝ) → 9 * tau (apEdges F) ≤ 4 * F.card := by
  by_contra h
  obtain ⟨H,G,A,D,T,g,d,sm,four⟩ := Score.four_hub_of_failure (fun t => h (target_iff.mp t))
  have three := d.hub_cubic sm four.le
  exact (by decide : (4 : ℕ) ≠ 3) (four.symm.trans three)

/-- A Sidon subset of size at least five ninths exists for every input. -/
theorem five_ninths_admissible : Erdos757.IsAdmissible (5 / 9) :=
  admissible_iff.mpr five_ninths_cover

/-- Erdős problem 757. The largest universally admissible proportion is 5/9. -/
theorem erdos_757 : (5 / 9 : ℝ) = sSup {c | Erdos757.IsAdmissible c} :=
  le_antisymm
    (le_csSup ⟨1, fun _ hc => admissible_le_one hc⟩ five_ninths_admissible)
    upper

theorem solved : Erdos757.Target := erdos_757

end JSP621
