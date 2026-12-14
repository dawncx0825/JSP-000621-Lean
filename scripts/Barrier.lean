import JSP621

/- A seven-point obstruction to an unrestricted insertion lemma.
No claim of a full minimal counterexample is made. -/
namespace JSP621.Barrier
open Finset E757 PA757
abbrev V := Fin 7
def R : System V := {{0,1,2},{0,3,4},{0,5,6},{1,3,5}}
def U : Finset V := {2,4,6}

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem linear : IsL3 (insert U R) := by
  constructor <;> decide +kernel

theorem sparse : Sparse (insert U R) := by
  have chk : ∀ S ∈ (univ : Finset V).powerset, 2 ≤ S.card →
      ((insert U R).filter (· ⊆ S)).card + 2 ≤ S.card := by decide +kernel
  exact fun S => chk _ (mem_powerset.mpr (subset_univ S))

theorem free : F7Free R := by
  intro g hg
  rintro ⟨h1,h2,h3,h4,h5⟩
  let M : System V := insert U R
  have sub : M.image (image g) ⊆ R := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    simp only [M,U,R,mem_insert,mem_singleton] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> simp only [image_insert,image_singleton]
    · exact h5
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have c := card_le_card sub
  rw [card_image_of_injective _ (image_injective hg)] at c
  exact (by decide : ¬ (insert U R).card ≤ R.card) c

theorem noQ : QFree R := by
  intro g hg
  have h := Fintype.card_le_of_injective g hg
  simp [V] at h

theorem good : ClassQ R :=
  ⟨⟨(by constructor <;> decide +kernel),free⟩,sparse_subset sparse (subset_insert _ _),noQ⟩

theorem isF : ¬ F7Free (insert U R) := by
  intro h
  exact h id Function.injective_id (by decide)

theorem census : ∀ T ∈ (univ : Finset V).powerset,
    (∀ e ∈ R, (e ∩ T).Nonempty) → 2 ≤ T.card ∧
      (T.card = 2 → Disjoint U T) := by decide +kernel

theorem value : tau R = 2 := by
  obtain ⟨S,hS,_⟩ := exists_tauSet good.1.edges_nonempty
  have lo := (census S (mem_powerset.mpr (subset_univ _)) hS.1).1
  have hi := tau_le_card (show IsTransversal R ({0,1} : Finset V) from by
    unfold IsTransversal
    decide)
  have eq : ({0,1} : Finset V).card = 2 := by decide
  have := hS.2
  omega

theorem unavailable (x : V) (hx : x ∈ U) : ¬ Available R x := by
  rintro ⟨T,hT,hxT⟩
  have dj := (census T (mem_powerset.mpr (subset_univ _)) hT.1).2 (hT.2.trans value)
  exact disjoint_left.mp dj hx hxT

theorem after (x y : V) (hx : x ∈ U) (ne : x ≠ y) : Available (del R {x}) y := by
  have chk : ∀ i ∈ U, ∀ j : V, i ≠ j →
      ∃ T ∈ (univ : Finset V).powersetCard 2, j ∈ T ∧
        ∀ e ∈ del R {i}, (e ∩ T).Nonempty := by decide +kernel
  obtain ⟨T,ht,hj,he⟩ := chk x hx y ne
  have tv := tau_del_of_forced good.1.edges_nonempty (y := x)
    (fun S hS hs => unavailable _ hx ⟨S,hS,hs⟩)
  exact ⟨T,⟨he,(mem_powersetCard.mp ht).2.trans (tv.trans value).symm⟩,hj⟩

theorem no_repair : ¬ ∃ T ⊆ U, T.card = 3 ∧ ClassQ (insert T R) := by
  rintro ⟨T,ht,c,ok⟩
  have eq := eq_of_subset_of_card_le ht (c.symm ▸ (by decide : U.card ≤ 3))
  exact isF (eq ▸ ok.1.2)

#print axioms good
#print axioms linear
#print axioms sparse
#print axioms unavailable
#print axioms after
#print axioms no_repair
end JSP621.Barrier
