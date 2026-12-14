module
public import JSP621.QUnfold
public import JSP621.QSeparated
public import JSP621.QFinish

/-! The Q obstruction is impossible in the terminal branch. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block Obstruction
variable {α : Type*} [DecidableEq α] {H G A : System α} {g : ℕ → α}
  {T f l : Finset α} {x y t : α}

theorem Label.no_six (la : Label six A g) (a : Terminal H G f l x y t)
    (h : FirstQ H) (j : Joint H) (d : TerminalTriple H G T)
    (rob : Robust (insert T G)) (sa : A ⊆ insert T G) : False := by
  have cp : Copy A := ⟨six,by simp,g,la⟩
  have ta := d.essential sa (cp.not_class (Subset.refl _))
  have sr := d.old.sub (show insert T G \ A ⊆ G from fun e he =>
    (mem_insert.mp (mem_sdiff.mp he).1).resolve_left (fun eq => (mem_sdiff.mp he).2 (eq.symm ▸ ta)))
  have sn := d.small
  have pool : ∃ Y : Finset α, 2 ≤ Y.card ∧ Disjoint Y (verts (insert T G)) :=
    ⟨{x,y},(card_pair a.data.xy).ge,by rw [d.support];exact a.data.fresh.symm.mono_left (subset_insert _ _)⟩
  apply (la.single_arms d h j rob sa).finish h d.crit d.co rob (by omega) sr d.val
  intro W z b
  obtain ⟨S,sm,le,hit,far⟩ := b.special h d.crit d.co rob sn.le sr d.val pool
  exact b.separate (b.ext_value h d.crit d.co rob (by omega) sr d.val).2 sm le hit far

theorem TerminalTriple.has_five (d : TerminalTriple H G T) (a : Terminal H G f l x y t)
    (h : FirstQ H) (j : Joint H) (rob : Robust (insert T G)) :
    ∃ A ⊆ insert T G, ∃ g, Label five A g := by
  obtain ⟨A,sa,S,hs,g,la⟩ := d.has_copy h j rob
  rw [mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl
  · exact ⟨A,sa,g,la⟩
  exact (la.no_six a h j d rob sa).elim
end JSP621.Score
