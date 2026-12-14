module
public import JSP621.Hinge
/-! The crossing replacement raises the transversal number by exactly
one. A saving at either old triple determines a saving at the new arms. -/
@[expose] public section
namespace JSP621.Hinge
open E757 PA757 Finset
variable {α : Type*} [DecidableEq α] {g : Fin 7 → α} {G : System α} {S : Finset α}

theorem extend (ht : (T g ∩ S).Nonempty) (he : (E g ∩ S).Nonempty) :
    ∃ p, IsTransversal (R g) (insert p S) := by
  by_cases h : g 3 ∈ S
  · refine ⟨g 1,?_⟩
    intro e he
    rw [layout,mem_insert,mem_insert,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl
    · exact ⟨g 1,by simp [row]⟩
    · exact ⟨g 3,by simp [h]⟩
    · exact ⟨g 1,by simp⟩
    exact ⟨g 3,by simp [h]⟩
  by_cases b : g 4 ∈ S
  · refine ⟨g 2,?_⟩
    intro e he
    rw [layout,mem_insert,mem_insert,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl
    · exact ⟨g 2,by simp [row]⟩
    · exact ⟨g 4,by simp [b]⟩
    · exact ⟨g 4,by simp [b]⟩
    exact ⟨g 2,by simp⟩
  obtain ⟨p,hp⟩ := ht
  obtain ⟨q,hq⟩ := he
  simp only [T,E,image_insert,image_singleton,mem_inter,mem_insert,mem_singleton] at hp hq
  have c : g 5 ∈ S := by grind
  have u : g 6 ∈ S := by grind
  refine ⟨g 0,?_⟩
  intro e he
  rw [layout,mem_insert,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact ⟨g 0,by simp [row]⟩
  · exact ⟨g 0,by simp⟩
  · exact ⟨g 5,by simp [c]⟩
  exact ⟨g 6,by simp [u]⟩

theorem single (hg : Function.Injective g) (hs : IsTransversal (R g) S)
    (one : (S ∩ row g).card ≤ 1) : (T g ∩ S).Nonempty ∧ (E g ∩ S).Nonempty := by
  rw [layout] at hs
  obtain ⟨p,hp⟩ := hs _ (mem_insert_of_mem (mem_insert_self _ _))
  obtain ⟨q,hq⟩ := hs _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
  obtain ⟨r,hr⟩ := hs _ (mem_insert_of_mem (mem_insert_of_mem
    (mem_insert_of_mem (mem_singleton_self _))))
  simp only [mem_inter,mem_insert,mem_singleton] at hp hq hr
  by_cases h : g 3 ∈ S
  · exact ⟨⟨g 3,by simp [T,h]⟩,⟨g 3,by simp [E,h]⟩⟩
  by_cases b : g 4 ∈ S
  · exact ⟨⟨g 4,by simp [T,b]⟩,⟨g 4,by simp [E,b]⟩⟩
  have x : g 0 ∈ S := by grind
  have x' : g 0 ∈ S ∩ row g := by simp [row,x]
  have y : g 1 ∉ S := fun h => (by decide : (0 : Fin 7) ≠ 1)
    (hg (card_le_one.mp one _ x' _ (by simp [row,h])))
  have z : g 2 ∉ S := fun h => (by decide : (0 : Fin 7) ≠ 2)
    (hg (card_le_one.mp one _ x' _ (by simp [row,h])))
  have c : g 5 ∈ S := by grind
  have u : g 6 ∈ S := by grind
  exact ⟨⟨g 5,by simp [T,c]⟩,⟨g 6,by simp [E,u]⟩⟩

theorem exact_cost (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (hn : ∀ e ∈ G, e.Nonempty) : tau (swap g G) = tau (old g G) + 1 := by
  have on' : ∀ e ∈ old g G, e.Nonempty := by
    intro e h
    rw [old,mem_insert,mem_insert] at h
    rcases h with rfl|rfl|h
    · exact ⟨g 3,by simp [T]⟩
    · exact ⟨g 3,by simp [E]⟩
    exact hn _ h
  have sn : ∀ e ∈ swap g G, e.Nonempty := by
    intro e h
    exact (mem_union.mp h).elim (fun he => by
      obtain ⟨z,hz⟩ := touches he
      exact ⟨z,(mem_inter.mp hz).1⟩) (hn e)
  apply le_antisymm
  · obtain ⟨U,hU,_⟩ := exists_tauSet on'
    obtain ⟨p,hit⟩ := extend (hU.1 _ (mem_insert_self _ _))
      (hU.1 _ (mem_insert_of_mem (mem_insert_self _ _)))
    have tr : IsTransversal (swap g G) (insert p U) :=
      fun _ h => (mem_union.mp h).elim (hit _)
        (fun he => isTransversal_mono (subset_insert _ _) hU.1 _
          (mem_insert_of_mem (mem_insert_of_mem he)))
    rw [← hU.2]
    exact (tau_le_card tr).trans (card_insert_le _ _)
  obtain ⟨U,hU,_⟩ := exists_tauSet sn
  have hit : IsTransversal (R g) U := fun _ h => hU.1 _ (mem_union_left _ h)
  have tr : IsTransversal G (U \ row g) := by
    intro e he
    obtain ⟨z,hz⟩ := hU.1 e (mem_union_right _ he)
    obtain ⟨hz,hzu⟩ := mem_inter.mp hz
    exact ⟨z,mem_inter.mpr ⟨hz,mem_sdiff.mpr ⟨hzu,
      disjoint_right.mp hd (mem_verts_of_mem he hz)⟩⟩⟩
  have := hU.2
  have := card_sdiff_add_card_inter U (row g)
  by_cases one : (U ∩ row g).card ≤ 1
  · obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := single hg hit one
    obtain ⟨pt,pu⟩ := mem_inter.mp hp
    obtain ⟨qe,qu⟩ := mem_inter.mp hq
    have all : IsTransversal (old g G) (U \ row g) := by
      intro e he
      rw [old,mem_insert,mem_insert] at he
      rcases he with rfl|rfl|he
      · exact ⟨p,mem_inter.mpr ⟨pt,mem_sdiff.mpr ⟨pu,disjoint_right.mp (disjoint hg)
          (mem_union_left _ pt)⟩⟩⟩
      · exact ⟨q,mem_inter.mpr ⟨qe,mem_sdiff.mpr ⟨qu,disjoint_right.mp (disjoint hg)
          (mem_union_right _ qe)⟩⟩⟩
      exact tr _ he
    have := tau_le_card all
    have ne : 0 < (U ∩ row g).card := card_pos.mpr (by
      rw [inter_comm]
      exact hit _ (by rw [layout];simp))
    omega
  have all : IsTransversal (old g G) (insert (g 3) (U \ row g)) := by
    intro e he
    rw [old,mem_insert,mem_insert] at he
    rcases he with rfl|rfl|he
    · exact ⟨g 3,by simp [T]⟩
    · exact ⟨g 3,by simp [E]⟩
    exact isTransversal_mono (subset_insert _ _) tr _ he
  have := tau_le_card all
  have := card_insert_le (g 3) (U \ row g)
  omega

theorem critical (hg : Function.Injective g) (hd : Disjoint (row g) (verts G))
    (hn : ∀ e ∈ G, e.Nonempty) (nt : T g ∉ G) (ne' : E g ∉ G)
    (cr : Critical (old g G)) : Critical (swap g G) := by
  have on' : ∀ e ∈ old g G, e.Nonempty := by
    intro e h
    rw [old,mem_insert,mem_insert] at h
    rcases h with rfl|rfl|h
    · exact ⟨g 3,by simp [T]⟩
    · exact ⟨g 3,by simp [E]⟩
    exact hn _ h
  have tm : T g ∈ old g G := mem_insert_self _ _
  have em : E g ∈ old g G := mem_insert_of_mem (mem_insert_self _ _)
  have savings : ∀ d ∈ old g G, ∃ W, IsTransversal ((old g G).erase d) W ∧
      W.card < tau (old g G) ∧ Disjoint d W := by
    intro d hd
    obtain ⟨W,hw,_⟩ := exists_tauSet (E := (old g G).erase d)
      (fun e he => on' e (mem_of_mem_erase he))
    have lt := hw.2.trans_lt (cr d hd)
    refine ⟨W,hw.1,lt,?_⟩
    by_contra no
    have h : IsTransversal (old g G) W := by
      intro e he
      by_cases eq : e = d
      · exact not_disjoint_iff_nonempty_inter.mp (eq.symm ▸ no)
      exact hw.1 _ (mem_erase.mpr ⟨eq,he⟩)
    exact lt.not_ge (tau_le_card h)
  intro e he
  rw [exact_cost hg hd hn]
  have use : ∀ d ∈ old g G, ∀ W, IsTransversal ((old g G).erase d) W →
      W.card < tau (old g G) → (d ∉ G ∨ d = e) →
      ∀ p, (∀ f ∈ R g, f ≠ e → (f ∩ insert p W).Nonempty) →
      tau ((swap g G).erase e) < tau (old g G) + 1 := by
    intro d _ W hw lt cond p hit
    have tr : IsTransversal ((swap g G).erase e) (insert p W) := by
      intro f hf
      obtain ⟨ne,hm⟩ := mem_erase.mp hf
      rcases mem_union.mp hm with h|h
      · exact hit _ h ne
      exact isTransversal_mono (subset_insert _ _) hw _
        (mem_erase.mpr ⟨fun eq => cond.elim (fun n => n (eq ▸ h)) (fun eq' => ne (eq.trans eq')),
          mem_insert_of_mem (mem_insert_of_mem h)⟩)
    exact ((tau_le_card tr).trans (card_insert_le _ _)).trans_lt (Nat.add_lt_add_right lt _)
  rcases mem_union.mp he with hr|ho
  · obtain ⟨W,hw,lt,ds⟩ := savings _ tm
    obtain ⟨z,hz⟩ := hw _ (mem_erase.mpr ⟨(ne hg).symm,em⟩)
    have nh := disjoint_left.mp ds (show g 3 ∈ T g by simp [T])
    have nb := disjoint_left.mp ds (show g 4 ∈ T g by simp [T])
    simp only [mem_inter,E,image_insert,image_singleton,mem_insert,mem_singleton] at hz
    have u : g 6 ∈ W := by grind
    rw [layout,mem_insert,mem_insert,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · refine use _ tm W hw lt (Or.inl nt) (g 4) ?_
      intro f hf nf
      rw [layout,mem_insert,mem_insert,mem_insert,mem_singleton] at hf
      rcases hf with eq|rfl|rfl|rfl
      · exact (nf eq).elim
      · exact ⟨g 4,by simp⟩
      · exact ⟨g 4,by simp⟩
      exact ⟨g 6,by simp [u]⟩
    · refine use _ tm W hw lt (Or.inl nt) (g 1) ?_
      intro f hf nf
      rw [layout,mem_insert,mem_insert,mem_insert,mem_singleton] at hf
      rcases hf with rfl|eq|rfl|rfl
      · exact ⟨g 1,by simp [row]⟩
      · exact (nf eq).elim
      · exact ⟨g 1,by simp⟩
      exact ⟨g 6,by simp [u]⟩
    · refine use _ tm W hw lt (Or.inl nt) (g 0) ?_
      intro f hf nf
      rw [layout,mem_insert,mem_insert,mem_insert,mem_singleton] at hf
      rcases hf with rfl|rfl|eq|rfl
      · exact ⟨g 0,by simp [row]⟩
      · exact ⟨g 0,by simp⟩
      · exact (nf eq).elim
      exact ⟨g 6,by simp [u]⟩
    obtain ⟨U,hu,lt',ds'⟩ := savings _ em
    obtain ⟨z,hz⟩ := hu _ (mem_erase.mpr ⟨ne hg,tm⟩)
    have nh' := disjoint_left.mp ds' (show g 3 ∈ E g by simp [E])
    have nb' := disjoint_left.mp ds' (show g 4 ∈ E g by simp [E])
    simp only [mem_inter,T,image_insert,image_singleton,mem_insert,mem_singleton] at hz
    have c : g 5 ∈ U := by grind
    refine use _ em U hu lt' (Or.inl ne') (g 0) ?_
    intro f hf nf
    rw [layout,mem_insert,mem_insert,mem_insert,mem_singleton] at hf
    rcases hf with rfl|rfl|rfl|eq
    · exact ⟨g 0,by simp [row]⟩
    · exact ⟨g 0,by simp⟩
    · exact ⟨g 5,by simp [c]⟩
    exact (nf eq).elim
  have eo : e ∈ old g G := mem_insert_of_mem (mem_insert_of_mem ho)
  obtain ⟨U,hu,lt,_⟩ := savings _ eo
  obtain ⟨p,tr⟩ := extend (hu _ (mem_erase.mpr ⟨fun eq => nt (eq ▸ ho),tm⟩))
    (hu _ (mem_erase.mpr ⟨fun eq => ne' (eq ▸ ho),em⟩))
  exact use _ eo U hu lt (Or.inr rfl) p (fun _ h _ => tr _ h)
end JSP621.Hinge
