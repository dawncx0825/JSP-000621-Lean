module
public import JSP621.FirstQ
public import JSP621.LeafSides

/-! If the new edge can be discarded, at most two critical components
contain the old arms. All the remaining components use strict matching
in H. The loss of the fresh point t gives the final strict inequality. -/
@[expose] public section
namespace JSP621.Leaf
open E757 PA757 Finset Packing Block Score
variable {α : Type*} [DecidableEq α] {H K : System α} {k : Fin 3} {g : ℕ → α}
  {f l : Finset α} {t : α} {i j : ℕ}

theorem retain (h : FirstQ H) (hz : Blank H) (hi : 2 ≤ value unitCost H)
    (ar : TwoArms H k g f l i j) (hg : Set.InjOn g ↑(ends ∪ interior))
    (hb : edges k g ⊆ H) (d : Data (del H (inside g)) f l (g i) (g j) t)
    (hd : tau H = tau (del H (inside g)) + 4) :
    let M := swap (del H (inside g)) f l (g i) (g j) t
    ∀ K ⊆ M, tau K = tau M → Critical K → {t,g i,g j} ∈ K := by
  intro M K hk tk ck
  by_contra absent
  obtain ⟨cl,sm⟩ := swap_closed ar hg hb h.cl d
  have mlt : size M < size H := by unfold M; omega
  have ha := h.cl.1
  have hm : K ⊆ insert f (insert l (del H (inside g))) := fun e he =>
    (mem_insert.mp (hk he)).resolve_left (fun eq => absent (eq ▸ he))
  have ks := hm
  rw [delete_base ar hb] at ks
  let U := ({compOf K (g i),compOf K (g j)} : Finset (System α))
  have nu : U.card ≤ 2 := by
    exact (card_insert_le _ _).trans (by rw [card_singleton])
  have hn := (cl.1.mono hk).edges_nonempty
  have old : ∀ C ∈ comps K, C ∉ U → C ⊂ H ∧ verts C ⊆ verts H \ inside g := by
    intro C hc n
    have cs := (isClosedIn_of_mem_comps hc).1
    have nmem : ∀ z ∈ verts C, compOf K z ∈ U → False := by
      intro z hz hu
      have hv := verts_mono cs hz
      have hcomp : compOf K z ∈ comps K := mem_comps.mpr ⟨z,hv,rfl⟩
      have he : C ≠ compOf K z := fun eq => n (eq.symm ▸ hu)
      exact disjoint_left.mp (disjoint_verts_of_comps hc hcomp he) hz (mem_verts_compOf hv)
    have sc : C ⊆ del H (inside g) := by
      intro e he
      rcases mem_insert.mp (hm (cs he)) with eq|hl
      · subst e
        exact (nmem _ (mem_verts_of_mem he ar.first) (by simp [U])).elim
      rcases mem_insert.mp hl with eq|hl
      · subst e
        exact (nmem _ (mem_verts_of_mem he ar.flip.first) (by simp [U])).elim
      exact hl
    have nh : (inside g).Nonempty := ⟨g i,mem_image_of_mem _ ar.pos⟩
    exact ⟨lt_of_le_of_lt sc (del_ssubset (interior_support hb) nh),fun z hz =>
      mem_sdiff.mpr ⟨verts_mono (sc.trans (del_subset H _)) hz,
        disjoint_left.mp (disjoint_verts_del H _) (verts_mono sc hz)⟩⟩
  have sum := side_sum ar hb hg ha h.co h.cr d hz h.ih K hk ck U
    (fun C hc _ => h.smaller M cl mlt C ((isClosedIn_of_mem_comps hc).1.trans hk)
      (ck.component hn hc) (component_connected hn hc)) old
  have te := d.tau_swap (ha.mono (del_subset H _)).edges_nonempty
  have td : tau H = tau K + 2 := by unfold M at tk; omega
  have vlt : verts K ⊂ verts M := by
    refine ⟨verts_mono hk,?_⟩
    intro rev
    have tm : t ∈ verts M :=
      mem_verts_of_mem (show {t,g i,g j} ∈ M from mem_insert_self _ _) (by simp)
    exact d.fresh_leaf (verts_mono hm (rev tm))
  have cv := card_lt_card vlt
  have hv : (verts M).card + 4 ≤ (verts H).card := (comparison ar hg hb t).1
  have he : (edges k g).card = 6 := by
    unfold edges
    rw [card_image_of_injOn (labels_inj hg k)]
    exact (incidence k).1
  have := card_sdiff_add_card_eq_card hb
  have := card_sdiff_add_card_eq_card ks
  rw [ordinary_value] at hi sum
  omega

end JSP621.Leaf
