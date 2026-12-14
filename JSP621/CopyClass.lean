module
public import JSP621.CopyMap

/-! Equivalence of the two labeled obstructions with failure of F- or
Q-freeness. The order of F's seven labels differs between conventions. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Block Obstruction
variable {α : Type*} [DecidableEq α] {A N : System α}

private def wrap : Fin 7 → ℕ := ![6,0,1,2,3,4,5]

private theorem seven_inj : ∀ i j, wrap i = wrap j → i = j := by decide +kernel

private theorem seven_all : ∀ i, wrap i ∈ five.biUnion id := by decide +kernel

private theorem eight_all : ∀ i : Fin 8, i.val ∈ six.biUnion id := by decide +kernel

theorem Copy.bad (a : Copy A) : ¬ (F7Free A ∧ QFree A) := by
  obtain ⟨S,hs,g,d⟩ := a
  rintro ⟨hf,hq⟩
  rw [mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl
  · apply hf (g ∘ wrap) (fun i j eq => seven_inj i j (d.inj (seven_all i) (seven_all j) eq))
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [image_insert,image_singleton] using! d.edge (show {6,0,1} ∈ five by decide)
    · simpa only [image_insert,image_singleton] using! d.edge (show {6,2,3} ∈ five by decide)
    · simpa only [image_insert,image_singleton] using! d.edge (show {6,4,5} ∈ five by decide)
    · simpa only [image_insert,image_singleton] using! d.edge (show {0,2,4} ∈ five by decide)
    simpa only [image_insert,image_singleton] using! d.edge (show {1,3,5} ∈ five by decide)
  apply hq (g ∘ Fin.val) (fun i j eq => Fin.ext (d.inj (eight_all i) (eight_all j) eq))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [image_insert,image_singleton] using! d.edge (show {6,0,1} ∈ six by decide)
  · simpa only [image_insert,image_singleton] using! d.edge (show {7,1,2} ∈ six by decide)
  · simpa only [image_insert,image_singleton] using! d.edge (show {6,2,3} ∈ six by decide)
  · simpa only [image_insert,image_singleton] using! d.edge (show {7,3,4} ∈ six by decide)
  · simpa only [image_insert,image_singleton] using! d.edge (show {6,4,5} ∈ six by decide)
  simpa only [image_insert,image_singleton] using! d.edge (show {7,5,0} ∈ six by decide)

theorem Copy.not_class (a : Copy A) (s : A ⊆ N) : ¬ ClassQ N := by
  intro ok
  have cl := ok.sub s
  exact a.bad ⟨cl.1.2,cl.2.2⟩

private def unwrap (i : ℕ) : Fin 7 := Fin.ofNat 7 (i+1)

private theorem seven_back : ∀ i ∈ five.biUnion id, ∀ j ∈ five.biUnion id,
    unwrap i = unwrap j → i = j := by decide +kernel

private theorem eight_back : ∀ i ∈ six.biUnion id, ∀ j ∈ six.biUnion id,
    Fin.ofNat 8 i = Fin.ofNat 8 j → i = j := by decide +kernel

theorem copy_of_bad (bad : ¬ (F7Free N ∧ QFree N)) : ∃ A ⊆ N, Copy A := by
  by_cases free : F7Free N
  · have fail : ¬ QFree N := fun h => bad ⟨free,h⟩
    unfold QFree at fail
    push Not at fail
    obtain ⟨g,hg,h0,h1,h2,h3,h4,h5⟩ := fail
    let f := g ∘ Fin.ofNat 8
    refine ⟨six.image (image f),?_,six,by simp,f,
      fun i hi j hj eq => eight_back i hi j hj (hg eq),rfl⟩
    intro r hr
    obtain ⟨r,hr0,rfl⟩ := mem_image.mp hr
    simp only [six,mem_insert,mem_singleton] at hr0
    rcases hr0 with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [image_insert,image_singleton]
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    exact h5
  obtain ⟨g,hg,sub⟩ := exists_copy_of_not_F7Free free
  let f := g ∘ unwrap
  refine ⟨five.image (image f),?_,five,by simp,f,
    fun i hi j hj eq => seven_back i hi j hj (hg eq),rfl⟩
  simp only [five,image_insert,image_singleton]
  exact sub

end JSP621.Score
