module
public import JSP621.Realized
public import JSP621.FivePeel

/-! The two labeled patterns left by a forbidden copy at a fresh
degree-two point. The finite tables give the embeddings for each
possible rim label. -/
@[expose] public section
namespace JSP621.Score.FiveFrame
open E757 PA757 Finset Block Obstruction Exterior
variable {α : Type*} [DecidableEq α] {B D : System α} {X Y : Finset α} {z : α}
  {i : ℕ} {S : System ℕ}

private def flabel : ℕ → Fin 6 → ℕ
  | 0 => ![6,1,2,4,3,5]
  | 1 => ![6,0,3,5,2,4]
  | 2 => ![6,3,0,4,1,5]
  | 3 => ![6,2,1,5,0,4]
  | 4 => ![6,5,0,2,1,3]
  | _ => ![6,4,1,3,0,2]

private def qlabel : ℕ → Fin 7 → ℕ
  | 0 => ![6,1,7,5,2,3,4]
  | 1 => ![6,0,7,2,5,4,3]
  | 2 => ![6,3,7,1,4,5,0]
  | 3 => ![6,2,7,4,1,0,5]
  | 4 => ![6,5,7,3,0,1,2]
  | _ => ![6,4,7,0,3,2,1]

private abbrev pattern {n : ℕ} [NeZero n] (W : System (Fin n))
    (S : System ℕ) (i : ℕ) (p : Fin n → ℕ) :=
  (∀ j k, p j = p k → j = k) ∧ (∀ j, p j ∈ verts S ∧ p j ≠ i) ∧
  (∀ e ∈ W, e.image p ∈ S) ∧ {i,p 0,p 1} ∈ S ∧ {i,p 2,p 3} ∈ S ∧
  (0 : Fin n) ≠ 2 ∧ (0 : Fin n) ≠ 3

set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
private theorem ftab : ∀ i ∈ verts five, deg five i ≤ 2 →
    pattern FRows five i (flabel i) := by decide +kernel
private theorem qtab : ∀ i ∈ verts six, deg six i ≤ 2 →
    pattern QRows six i (qlabel i) := by decide +kernel

private theorem lift {n : ℕ} [NeZero n] {W : System (Fin n)} {p : Fin n → ℕ}
    {g : ℕ → α} (tab : pattern W S i p) (hi : i ∈ verts S)
    (lab : Label S D g) (fresh : g i ∉ verts B)
    (sub : D ⊆ insert (insert (g i) X) (insert (insert (g i) Y) B))
    (nx : g i ∉ X) (ny : g i ∉ Y) :
    ∃ f : Fin n ↪ α, W.map (rowEmbedding f) ⊆ B ∧
      ((X = {f 0,f 1} ∧ Y = {f 2,f 3}) ∨ (Y = {f 0,f 1} ∧ X = {f 2,f 3})) := by
  obtain ⟨inj,inside,old,left,right,n02,n03⟩ := tab
  let f : Fin n ↪ α := ⟨g ∘ p,fun j k eq => inj j k
    (lab.inj (inside j).1 (inside k).1 eq)⟩
  have avoid : ∀ j, f j ≠ g i := fun j eq =>
    (inside j).2 (lab.inj (inside j).1 hi eq)
  have arms : ∀ j k, {i,p j,p k} ∈ S → {f j,f k} = X ∨ {f j,f k} = Y := by
    intro j k hm
    have edge : insert (g i) ({f j,f k} : Finset α) ∈ D := by
      simpa only [image_insert,image_singleton] using! lab.edge hm
    have s := sub edge
    rw [mem_insert,mem_insert] at s
    have z : g i ∉ ({f j,f k} : Finset α) := by simp [(avoid j).symm,(avoid k).symm]
    have cut : ∀ U : Finset α, g i ∉ U →
        insert (g i) ({f j,f k} : Finset α) = insert (g i) U → {f j,f k} = U := by
      intro U nz eq
      have er := congrArg (fun V : Finset α => V.erase (g i)) eq
      simpa only [erase_insert z,erase_insert nz] using er
    rcases s with h|h|h
    · exact Or.inl (cut X nx h)
    · exact Or.inr (cut Y ny h)
    exact (fresh (mem_verts_of_mem h (mem_insert_self _ _))).elim
  refine ⟨f,?_,?_⟩
  · intro e he
    obtain ⟨r,hr,rfl⟩ := mem_map.mp he
    have hm : r.map f ∈ D := by
      rw [map_eq_image]
      have h := lab.edge (old r hr)
      rw [image_image] at h
      exact h
    have s := sub hm
    rw [mem_insert,mem_insert] at s
    have nz : g i ∉ r.map f := by
      intro hv
      obtain ⟨j,_,eq⟩ := mem_map.mp hv
      exact avoid j eq
    exact (s.resolve_left (fun eq => nz (eq.symm ▸ mem_insert_self _ _))).resolve_left
      (fun eq => nz (eq.symm ▸ mem_insert_self _ _))
  have diff : ({f 0,f 1} : Finset α) ≠ {f 2,f 3} := by
    intro eq
    have h : f 0 ∈ ({f 2,f 3} : Finset α) := eq ▸ mem_insert_self _ _
    exact (mem_insert.mp h).elim (f.injective.ne n02) (fun h => f.injective.ne n03 (mem_singleton.mp h))
  rcases arms _ _ left with u|u <;> rcases arms _ _ right with v|v
  · exact (diff (u.trans v.symm)).elim
  · exact Or.inl ⟨u.symm,v.symm⟩
  · exact Or.inr ⟨u.symm,v.symm⟩
  exact (diff (u.trans v.symm)).elim

theorem realized_of_copy (a : Copy D) (cl : ClassQ B) (fresh : z ∉ verts B)
    (sub : D ⊆ insert (insert z X) (insert (insert z Y) B)) (nx : z ∉ X) (ny : z ∉ Y) :
    ∃ W ⊆ B, Realized W X Y := by
  have zd : z ∈ verts D := by
    by_contra out
    apply a.not_class (N := B) _ cl
    intro e he
    have s := sub he
    rw [mem_insert,mem_insert] at s
    rcases s with rfl|rfl|s
    · exact (out (mem_verts_of_mem he (mem_insert_self _ _))).elim
    · exact (out (mem_verts_of_mem he (mem_insert_self _ _))).elim
    exact s
  have lo : deg D z ≤ 2 := by
    refine (card_le_card (t := {insert z X,insert z Y}) ?_).trans card_le_two
    intro e he
    obtain ⟨he,ze⟩ := mem_filter.mp he
    have s := sub he
    rw [mem_insert,mem_insert] at s
    rw [mem_insert,mem_singleton]
    exact s.imp_right fun h => h.resolve_right (fun h => fresh (mem_verts_of_mem h ze))
  obtain ⟨S,hs,g,d⟩ := a
  rw [←d.support] at zd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp zd
  rw [←d.degree hi] at lo
  rw [mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl
  · obtain ⟨f,hf,eq⟩ := lift (ftab i hi lo) hi d fresh sub nx ny
    exact ⟨_,hf,Or.inl ⟨f,rfl,eq⟩⟩
  obtain ⟨f,hf,eq⟩ := lift (qtab i hi lo) hi d fresh sub nx ny
  exact ⟨_,hf,Or.inr ⟨f,rfl,eq⟩⟩

end JSP621.Score.FiveFrame
