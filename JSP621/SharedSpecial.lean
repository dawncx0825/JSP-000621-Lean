module
public import JSP621.SharedPivot

/-! Induction for the component containing the common row. Varying the
centre forces incompatible interior labels on the very same block. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] [Infinite α] {H G A D C : System α}
    {g : ℕ → α} {T : Finset α}

theorem FirstQ.shared_special (first : FirstQ H) (tc : T ∈ C) (cl : ClassQ (C.erase T))
    (cr : Critical C) (co : Connected C) (lin : IsL3 C) (sm : size C + 5 < size H) :
    SharedSpecial C T := by
  by_contra bad
  have nt := lin.card3 _ tc
  obtain ⟨X,xu,nx⟩ := (verts C).finite_toSet.infinite_compl.exists_subset_card_eq 3
  have ds : Disjoint X (verts C) := disjoint_left.mpr fun _ h => xu h
  have all : ∀ z ∈ T, Crown.Witness C T z := by
    intro z zt
    obtain ⟨b,c,bc,eq⟩ := card_eq_two.mp (show (T.erase z).card = 2 by
      rw [card_erase_of_mem zt,nt])
    have te : T = {z,b,c} := by rw [←eq,insert_erase zt]
    have bt : b ∈ T := by rw [te];simp
    have ct : c ∈ T := by rw [te];simp
    have zb : z ≠ b := (mem_erase.mp (show b ∈ T.erase z by rw [eq];simp)).1.symm
    have zc : z ≠ c := (mem_erase.mp (show c ∈ T.erase z by rw [eq];simp)).1.symm
    have dx : Disjoint X {z,b,c} := te ▸ ds.mono_right (show T ⊆ verts C from
      fun _ h => mem_verts_of_mem tc h)
    obtain ⟨g,hg,hx,ht,hz,hb,hc⟩ := Crown.label nx dx bc zb zc
    have tg := ht.trans te.symm
    have ok : Crown.old g (C.erase T) = C := by rw [Crown.old,tg,insert_erase tc]
    have v := Crown.shared (G := C.erase T) first hg
      (by rwa [ok,hx]) (by rw [tg];exact notMem_erase _ _) cl (by rwa [ok]) (by rwa [ok])
      (by rw [tg];exact fun _ h => lin.linear _ (mem_of_mem_erase h) _ tc (mem_erase.mp h).1)
      (by rwa [ok]) (by rwa [ok,tg])
    rwa [ok,tg,hz] at v
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨a,va,fa,ta,_,miss⟩ := all x hx
  obtain ⟨z,zt,zo⟩ := not_subset.mp miss
  obtain ⟨b,vb,_,tb,zi,_⟩ := all z zt
  have hit : ¬Disjoint a.2 b.2 := fun hd =>
    disjoint_left.mp (va.disjoint_base vb hd (fun _ h => (lin.card3 _ h).le)) ta tb
  have eq := va.intact_overlap vb fa hit
  have one := va.end_one (mem_sdiff.mpr ⟨mem_verts_of_mem ta zt,zo⟩)
  have two := (show Valid b.1 b.1 b from ⟨Subset.refl _,Subset.refl _,vb.2.2⟩).degree zi
  rw [eq] at one
  omega

theorem SharedRow.induction (d : SharedRow H G A D T g) : SharedInd (insert T G) T := by
  intro S s cr co ts
  have cl : ClassQ (S.erase T) := d.tr.old.sub fun _ h =>
    (mem_insert.mp (s.1 (mem_of_mem_erase h))).resolve_left (mem_erase.mp h).1
  have lin : IsL3 S := ⟨fun _ h => d.tr.linear.card3 _ (s.1 h),
    fun _ h _ k => d.tr.linear.linear _ (s.1 h) _ (s.1 k)⟩
  exact d.first.shared_special ts cl cr co lin (by rw [←d.tr.small];exact Nat.add_lt_add_right (size_strict s) _)

end JSP621.Score
