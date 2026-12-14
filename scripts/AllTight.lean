import Final67
import JSP621.Arithmetic

/- Uses Pan Arabica Systems' order-78 overlay. The induction follows
   PA757.Review.tight_through (Tight.lean, by Ada Folio and Andre N.).
   The return to the bounded subcubic theorem follows Transfer78.lean.
   We only need slack zero, where the numerical cap is 36. -/
open E757 PA757 PA757.Review PA757.Review.Psi Erdos757EightFifteenths
namespace JSP621

theorem all_tight (n : ℕ) : TightThrough n := by
  induction n with
  | zero =>
    intro H a c b hv
    have := sparse_count a.ha a.hs c.1
    exfalso
    omega
  | succ n ih =>
    intro H a c b hv
    by_cases d : Subcubic H
    · have al := Allowed.of_connected a.ha d (noncubic_of_sparse a.ha a.hs c.1) c
      have cf := cut_free a.ha a.hs (by omega) c
      have prior : Prior (H.card + 1) := no_challenge.outer Tables.local_checked
      have pos := prior H al cf (by omega)
      rw [val_z] at pos
      have sp := sparse_count a.ha a.hs c.1
      have eq := (Num.identities (verts H).card H.card (tau H)).1
      change Num.b (verts H).card H.card (tau H) = 0 at b
      have cap : (verts H).card ≤ 36 := by omega
      exact subcubic_tight Tables.psi_checked Tables.no21_checked a c b d (by omega)
    obtain ⟨x,dx⟩ := high_of_not_subcubic a (by omega) d
    have k := raised a (by omega) dx
    refine k.tight_step Tables.small_checked c b dx (Finset.Subset.antisymm touch_sub
      (connected_meeting_links c (del_strict (mem_verts_of_deg_pos (by omega))))) ?_
    intro C hc
    have sub := (isClosedIn_of_mem_comps hc).1
    have := Finset.card_le_card (verts_mono sub)
    have := k.order
    exact ih C (k.s.adm.sub sub) (connected_component k.s.adm.ha hc)
      (component_tight k.s.adm (k.b.trans b) hc) (by omega)

/-- Every zero-slack system satisfies the sharp proportional bound,
even with arbitrarily many components. -/
theorem zero_slack_bound {H : System ℝ} (a : Admissible H) (b : slack H = 0) :
    9 * tau H ≤ 4 * (verts H).card := by
  have h : ∀ C ∈ comps H, 9 * tau C ≤ 4 * (verts C).card := by
    intro C hc
    have row := (all_tight (verts C).card C (a.sub (isClosedIn_of_mem_comps hc).1)
      (connected_component a.ha hc) (component_tight a b hc) le_rfl).1
    unfold Num.tightRows at row
    omega
  have total := Finset.sum_le_sum h
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← tau_eq_sum_comps a.ha.edges_nonempty,
    sum_card_verts_comps a.ha.edges_nonempty] at total
  exact total

/-- Improves the I11 numerator for all orders under a proportional failure. -/
theorem strict_obstruction {F : Finset ℝ} (h : Is45 (F : Set ℝ))
    (bad : 4 * F.card < 9 * tau (apEdges F)) :
    56 ≤ F.card ∧ 11 * tau (apEdges F) + 5 ≤ 5 * F.card ∧
    11 * (9 * tau (apEdges F) - 4 * F.card) + 18 * (F.card - (apEdges F).card) +
      27 * (F.card - (verts (apEdges F)).card) + 9 ≤ F.card := by
  have a := ap_admissible h
  have hv := Finset.card_le_card (ap_verts_subset F)
  have hm := (obstruction h bad).2.2.2
  have pos : 0 < slack (apEdges F) := by
    by_contra! neg
    have := zero_slack_bound a (le_antisymm neg a.nn)
    omega
  unfold slack at pos
  omega

#print axioms all_tight
#print axioms zero_slack_bound
#print axioms strict_obstruction

/-- A uniform additive improvement over I11 on eligible real inputs past
the last possible connected tight order. Isolated vertices are counted. -/
theorem gain {F : Finset ℝ} (h : Is45 (F : Set ℝ)) (hn : 26 ≤ F.card) :
    ∃ S : Finset ℝ, S ⊆ F ∧ _root_.IsSidon (S : Set ℝ) ∧ 6 * F.card + 5 ≤ 11 * S.card := by
  obtain ⟨S,hs,safe,eq⟩ := sidon_complement h
  refine ⟨S,hs,safe,?_⟩
  by_contra! neg
  have a := ap_admissible h
  have hv := Finset.card_le_card (ap_verts_subset F)
  have hi := sparse_inequality a.ha a.hs
  have hc := card_add_two_ncomp_le a.ha.1.card3 a.hs
  have hne : (apEdges F).Nonempty := by
    rcases (apEdges F).eq_empty_or_nonempty with he | he
    · rw [he,tau_empty] at eq
      omega
    exact he
  have hc' := one_le_ncomp a.ha.edges_nonempty hne
  have con := connected_of_ncomp a.ha (by omega)
  have sl : slack (apEdges F) = 0 := by unfold slack; omega
  have row := (all_tight F.card _ a con sl hv).1
  unfold Num.tightRows at row
  omega
#print axioms gain
end JSP621
