import SmallCore

/- This uses the finite certificates from Pan Arabica Systems.
The classification step follows Tables.facts17 (Finish17.lean, by Ada Folio
and Andre N.). The two block witnesses are checked directly on each row. -/
namespace JSP621
open E757 PA757 PA757.Review Erdos757EightFifteenths Finset Score Packing Block
open PA757.Review.Tables

variable {O C : System ℝ}
namespace Check17

private theorem listed (a : Admissible C) (c : Connected C) (b : slack C = 0)
    (n : (verts C).card = 17) (m : C.card = 13) (t : tau C = 7) :
    Shown cell17_Rows C := by
  have cf := cut_free a.ha a.hs (by omega) c
  have v : Psi.Vector C 17 13 7 := ⟨n,m,t⟩
  have s : Tables.Instance C 17 13 7 := ⟨a.ha,cf,n.ge,m.symm,t.ge,by omega⟩
  by_cases d : Subcubic C
  · have al := Allowed.of_connected a.ha d (noncubic_of_sparse a.ha a.hs c.1) c
    exact certify.sound s plain_verified (plain_charts (rooted17 al cf v))
  obtain ⟨x,dx⟩ := high_of_not_subcubic a (by omega) d
  exact certify.sound s raised_verified (raised17 a c b n dx)

private def indexed (G : Grid) : System ℕ := (G.map List.toFinset).toFinset

private abbrev check (G : Grid) (k : Fin 3) (p : ℕ → ℕ) :=
  (ends ∪ interior).image p ⊆ range 17 ∧
  ((ends ∪ interior).image p).card = (ends ∪ interior).card ∧
  edges k p ⊆ indexed G ∧
  Disjoint (verts (indexed G \ edges k p)) (inside p)

private def label (l : List ℕ) (i : ℕ) := l[i]?.getD 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rows {G : Grid} (h : G ∈ cell17_Rows) :
    bounded 17 G ∧ ∃ k : Fin 3, ∃ p : ℕ → ℕ, ∃ l : Fin 3, ∃ q : ℕ → ℕ,
      check G k p ∧ check G l q ∧ Disjoint (inside p) (inside q) := by
  simp only [cell17_Rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,0,label [0,2,1,7,8,3,5,6,4,9],
      0,label [0,1,0,14,15,10,12,13,11,16],by decide +kernel⟩
  · exact ⟨by decide,0,label [0,2,1,7,8,3,5,6,4,9],
      0,label [0,2,0,14,15,10,12,13,11,16],by decide +kernel⟩
  · exact ⟨by decide,0,label [0,2,1,7,8,3,5,6,4,9],
      0,label [0,0,1,14,15,10,12,13,11,16],by decide +kernel⟩
  · exact ⟨by decide,0,label [0,2,1,7,8,3,5,6,4,9],
      1,label [0,0,1,15,13,14,16,12,10,11],by decide +kernel⟩
  · exact ⟨by decide,0,label [0,2,1,7,8,3,5,6,4,9],
      1,label [0,0,2,15,13,14,16,12,10,11],by decide +kernel⟩
  · exact ⟨by decide,1,label [0,1,2,8,6,7,9,5,3,4],
      1,label [0,0,1,15,13,14,16,12,10,11],by decide +kernel⟩
  · exact ⟨by decide,2,label [0,1,2,5,8,3,6,4,9,7],
      2,label [0,0,1,10,13,11,14,12,16,15],by decide +kernel⟩
  · exact ⟨by decide,0,label [0,2,1,7,8,3,5,6,4,9],
      2,label [0,0,1,10,13,11,14,12,16,15],by decide +kernel⟩
  · exact ⟨by decide,0,label [0,2,1,7,8,3,5,6,4,9],
      2,label [0,0,2,10,13,11,14,12,16,15],by decide +kernel⟩
  · exact ⟨by decide,1,label [0,1,2,8,6,7,9,5,3,4],
      2,label [0,0,1,10,13,11,14,12,16,15],by decide +kernel⟩

private theorem transport {G : Grid} {k : Fin 3} {p : ℕ → ℕ} {f : ℕ → ℝ}
    (h : check G k p) (hf : Chart C G 17 f) (sub : C ⊆ O) :
    ∃ u : Occ ℝ, Valid O C u ∧ score C u.1 u.2 = 2 ∧ u.2 = (inside p).image f := by
  obtain ⟨hr,hc,hs,hd⟩ := h
  have bound : ∀ i ∈ ends ∪ interior, p i ∈ range 17 :=
    fun i hi => hr (mem_image_of_mem _ hi)
  have hg : Set.InjOn (f ∘ p) ↑(ends ∪ interior) := by
    intro i hi j hj h
    exact card_image_iff.mp hc hi hj (hf.inj (bound i hi) (bound j hj) h)
  have eq : C = (indexed G).image (Finset.image f) := by
    rw [hf.eq]
    ext e
    simp [indexed,put,List.toFinset_map]
  have he : (edges k p).image (Finset.image f) = edges k (f ∘ p) := by
    simp only [edges,image_image,Function.comp_def]
  have hb : edges k (f ∘ p) ⊆ C := by
    rw [eq,← he]
    exact Finset.image_mono _ hs
  have hz : contacts C k (f ∘ p) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨e,x⟩ hm
    obtain ⟨hem,hx⟩ := mem_sigma.mp hm
    obtain ⟨hem,hout⟩ := mem_sdiff.mp hem
    rw [eq] at hem
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hem
    have hn : u ∉ edges k p := fun h => hout (he ▸ mem_image_of_mem _ h)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp hx).1
    obtain ⟨j,hj,hji⟩ := mem_image.mp (mem_inter.mp hx).2
    have hi17 : i ∈ range 17 := by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
      exact mem_range.mpr (within hf.small hr (List.mem_toFinset.mp hi))
    have hpi : p j = i := hf.inj (bound j (mem_union_right _ hj)) hi17 hji
    exact disjoint_left.mp hd (mem_verts_of_mem (mem_sdiff.mpr ⟨hu,hn⟩) hi)
      (hpi ▸ mem_image_of_mem p hj)
  refine ⟨(edges k (f ∘ p),inside (f ∘ p)),⟨hb.trans sub,hb,k,f ∘ p,hg,rfl,rfl⟩,?_,?_⟩
  · change 2 - (contacts C k (f ∘ p)).card = 2
    rw [hz,card_empty,Nat.sub_zero]
  simp only [inside,image_image,Function.comp_def]

end Check17

/-- The ten charts, including the four raised ones, all contain two intact
blocks with disjoint interiors. -/
theorem seventeen_score (a : Admissible C) (c : Connected C) (sub : C ⊆ O)
    (b : slack C = 0) (n : (verts C).card = 17) (m : C.card = 13) (t : tau C = 7)
    {P : Finset (Occ ℝ)} (hp : Maximizing O C P) : 4 ≤ amount C P := by
  obtain ⟨G,hG,mo⟩ := Check17.listed a c b n m t
  obtain ⟨h17,k,p,l,q,hk,hl,hd⟩ := Check17.rows hG
  obtain ⟨f,hf⟩ := mo.chart h17 n.ge
  obtain ⟨u,hu,su,eu⟩ := Check17.transport hk hf sub
  obtain ⟨v,hv,sv,ev⟩ := Check17.transport hl hf sub
  have hdis : Disjoint u.2 v.2 := by
    rw [eu,ev]
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,hji⟩ := mem_image.mp hy
    have hi' := hk.1 ((Finset.image_mono _ (subset_union_right (s₁ := ends) (s₂ := interior))) hi)
    have hj' := hl.1 ((Finset.image_mono _ (subset_union_right (s₁ := ends) (s₂ := interior))) hj)
    exact disjoint_left.mp hd hi ((hf.inj hj' hi' hji) ▸ hj)
  have hne : u ≠ v := by
    intro h
    obtain ⟨x,hx⟩ := hu.nonempty
    exact disjoint_left.mp hdis hx (h ▸ hx)
  have fam : Family O C {u,v} := by
    constructor
    · simp [hu,hv]
    intro x hx y hy hn
    simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (hn rfl).elim
    · exact hdis
    · exact hdis.symm
    · exact (hn rfl).elim
  have := hp.2.2 _ fam
  simpa [amount,total,hne,su,sv] using this

theorem seventeen_core (a : Admissible C) (c : Connected C) (r : Critical C)
    (sub : C ⊆ O) (n : (verts C).card = 17) (m : C.card = 13) (t : tau C = 7) :
    Core unitCost O C := by
  intro P hp
  have b : slack C = 0 := by unfold slack; omega
  have h4 := seventeen_score a c sub b n m t hp
  refine ⟨Or.inl ?_,?_⟩
  · unfold excess
    rw [ordinary_value]
    omega
  intro _ u hu
  exact (tight_score a.ha a.hs r (by omega) (hp.1.1 u hu) (hp.2.1 u hu)).1


/-- Up to eighteen vertices only the order-fifteen row with slack one
still needs a separate argument. -/
theorem next_core_except (a : Admissible C) (c : Connected C) (r : Critical C)
    (sub : C ⊆ O) (hn : (verts C).card ≤ 18)
    (except : (verts C).card = 15 → C.card = 11 → tau C = 6 → Core unitCost O C) :
    Core unitCost O C := by
  by_cases hv : value unitCost C ≤ 1
  · intro P hp
    unfold excess
    refine ⟨Or.inl (by omega),?_⟩
    intro he u hu
    have hpos := hp.2.1 u hu
    have hle := valid_score_le hp (hp.1.1 u hu)
    omega
  by_cases h14 : (verts C).card ≤ 14
  · exact small_core a c r sub h14
  have ht := sparse_inequality a.ha a.hs
  have hm := sparse_count a.ha a.hs c.1
  have h2 := r.twice_tau a.ha.edges_nonempty c
  rw [ordinary_value] at hv
  have ub : tau C ≤ 7 := by omega
  have cases : ((verts C).card = 15 ∧ C.card = 11 ∧ tau C = 6) ∨
      ((verts C).card = 17 ∧ C.card = 13 ∧ tau C = 7) := by
    interval_cases tau C <;> omega
  rcases cases with ⟨n,m,t⟩|⟨n,m,t⟩
  · exact except n m t
  exact seventeen_core a c r sub n m t

#print axioms seventeen_score
#print axioms seventeen_core
#print axioms next_core_except
end JSP621
