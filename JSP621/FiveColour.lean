module
public import JSP621.MixClass

/-! A two-colour obstruction test for the row used after a common
off-point. Outside the new row only the x-arm can mix colours.
The two z-arms have opposite colours. -/
@[expose] public section
namespace JSP621.Score.Five
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {G : System α} {x y z : α} {L : Finset α}

structure Colour (G : System α) (x y z : α) (L : Finset α) : Prop where
  low : ∀ e ∈ G, x ∈ e → ∀ f ∈ G, x ∈ f → e = f
  left : ∀ e ∈ G, x ∈ e → ∃ t ∈ e, t ∈ L ∧ t ∉ ({x,y,z} : Finset α)
  right : ∀ e ∈ G, y ∈ e → ∀ t ∈ e, t ≠ z → t ∉ L
  mono : ∀ e ∈ G, x ∉ e → ∀ t ∈ e, t ≠ z → ∀ u ∈ e, u ≠ z → (t ∈ L ↔ u ∈ L)
  diff : ∀ e ∈ G, z ∈ e → ∀ f ∈ G, z ∈ f → e ≠ f →
    ∀ t ∈ e, t ≠ z → ∀ u ∈ f, u ≠ z → (t ∈ L ↔ u ∉ L)

private def spokes : System (Fin 7) :=
  {{0,1,2},{0,3,4},{0,5,6},{1,3,5},{2,4,6}}

private def ring : System (Fin 8) :=
  {{6,0,1},{7,1,2},{6,2,3},{7,3,4},{6,4,5},{7,5,0}}

private abbrev tests {n : ℕ} (R : System (Fin n)) :=
  ∀ T ∈ R, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ z ∈ T, z ≠ x → z ≠ y →
    let U := R.erase T
    (∀ e ∈ U, x ∈ e → ∀ f ∈ U, x ∈ f → e = f) →
    ∀ L ∈ (univ \ T).powerset,
    (∀ e ∈ U, x ∈ e → ∃ t ∈ e, t ∈ L) →
    (∀ e ∈ U, y ∈ e → ∀ t ∈ e, t ≠ z → t ∉ L) →
    (∀ e ∈ U, x ∉ e → ∀ t ∈ e, t ≠ z → ∀ u ∈ e, u ≠ z → (t ∈ L ↔ u ∈ L)) →
    (∀ e ∈ U, z ∈ e → ∀ f ∈ U, z ∈ f → e ≠ f →
      ∀ t ∈ e, t ≠ z → ∀ u ∈ f, u ≠ z → (t ∈ L ↔ u ∉ L)) → False

set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem sp : tests spokes := by decide +kernel
private theorem ri : tests ring := by decide +kernel

private theorem old_edges {n : ℕ} {R : System (Fin n)} {g : Fin n → α}
    (tab : tests R) (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y)
    (out : Disjoint L {x,y,z}) (c : Colour G x y z L)
    (hg : Function.Injective g) (all : ∀ a ∈ R, a.image g ∈ insert {z,x,y} G) :
    ∀ a ∈ R, a.image g ∈ G := by
  intro T ht
  apply (mem_insert.mp (all T ht)).resolve_left
  intro eq
  have old : ∀ a ∈ R.erase T, a.image g ∈ G := by
    intro a h
    obtain ⟨na,ar⟩ := mem_erase.mp h
    exact (mem_insert.mp (all a ar)).resolve_left (fun h => na (image_injective hg (h.trans eq.symm)))
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (show x ∈ T.image g by rw [eq];simp)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (show y ∈ T.image g by rw [eq];simp)
  obtain ⟨k,hk,rfl⟩ := mem_image.mp (show z ∈ T.image g by rw [eq];simp)
  let S := univ.filter (fun a => g a ∈ L)
  have mem : ∀ a, a ∈ S ↔ g a ∈ L := by simp [S]
  have sub : S ⊆ univ \ T := by
    intro a ha
    refine mem_sdiff.mpr ⟨mem_univ _,fun h => disjoint_left.mp out ((mem a).mp ha) ?_⟩
    have q := mem_image_of_mem g h
    rw [eq] at q
    simp only [mem_insert,mem_singleton] at q ⊢
    tauto
  apply tab T ht i hi j hj (fun e => xy (congrArg g e)) k hk
    (fun e => zx (congrArg g e)) (fun e => zy (congrArg g e))
    (fun _ he hx _ hf hy => image_injective hg (c.low _ (old _ he)
      (mem_image_of_mem g hx) _ (old _ hf) (mem_image_of_mem g hy)))
    S (mem_powerset.mpr sub)
  · intro e he ie
    obtain ⟨s,hs,sl,_⟩ := c.left _ (old _ he) (mem_image_of_mem g ie)
    obtain ⟨t,te,rfl⟩ := mem_image.mp hs
    exact ⟨t,te,(mem _).mpr sl⟩
  · intro e he je t te ne
    rw [mem]
    exact c.right _ (old _ he) (mem_image_of_mem g je) _ (mem_image_of_mem g te) (hg.ne ne)
  · intro e he ni t te nt u ue nu
    rw [mem,mem]
    exact c.mono _ (old _ he) (by
      intro h
      obtain ⟨a,ha,eq⟩ := mem_image.mp h
      exact ni (hg eq ▸ ha))
      _ (mem_image_of_mem g te) (hg.ne nt) _ (mem_image_of_mem g ue) (hg.ne nu)
  intro e he ke f hf kf ne t te nt u uf nu
  rw [mem,mem]
  exact c.diff _ (old _ he) (mem_image_of_mem g ke) _ (old _ hf) (mem_image_of_mem g kf)
    ((image_injective hg).ne ne) _ (mem_image_of_mem g te) (hg.ne nt)
    _ (mem_image_of_mem g uf) (hg.ne nu)

theorem Colour.free (c : Colour G x y z L) (hc : ClassQ G)
    (hT : ({z,x,y} : Finset α).card = 3)
    (lin : ∀ e ∈ G, (e ∩ {z,x,y}).card ≤ 1)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) (out : Disjoint L {x,y,z}) :
    InA (insert {z,x,y} G) ∧ QFree (insert {z,x,y} G) := by
  refine ⟨⟨IsL3_insert hc.1.1 hT lin,?_⟩,?_⟩
  · rintro g hg ⟨h0,h1,h2,h3,h4⟩
    have all : ∀ e ∈ spokes, e.image g ∈ insert {z,x,y} G := by
      intro e he
      simp only [spokes,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl|rfl|rfl <;>
        simp only [image_insert,image_singleton] <;> assumption
    have old := old_edges sp xy zx zy out c hg all
    apply hc.1.2 g hg
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [image_insert,image_singleton] using old {0,1,2} (by decide)
    · simpa only [image_insert,image_singleton] using old {0,3,4} (by decide)
    · simpa only [image_insert,image_singleton] using old {0,5,6} (by decide)
    · simpa only [image_insert,image_singleton] using old {1,3,5} (by decide)
    · simpa only [image_insert,image_singleton] using old {2,4,6} (by decide)
  rintro g hg ⟨h0,h1,h2,h3,h4,h5⟩
  have all : ∀ e ∈ ring, e.image g ∈ insert {z,x,y} G := by
    intro e he
    simp only [ring,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [image_insert,image_singleton] <;> assumption
  have old := old_edges ri xy zx zy out c hg all
  apply hc.2.2 g hg
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [image_insert,image_singleton] using old {6,0,1} (by decide)
  · simpa only [image_insert,image_singleton] using old {7,1,2} (by decide)
  · simpa only [image_insert,image_singleton] using old {6,2,3} (by decide)
  · simpa only [image_insert,image_singleton] using old {7,3,4} (by decide)
  · simpa only [image_insert,image_singleton] using old {6,4,5} (by decide)
  · simpa only [image_insert,image_singleton] using old {7,5,0} (by decide)

end JSP621.Score.Five
