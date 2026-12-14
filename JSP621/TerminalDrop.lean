module
public import JSP621.TerminalFree

/-! Only components of the actual deletion need to satisfy the
induction hypothesis. This permits deleting through an obstruction. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing Block
variable {α : Type*} [DecidableEq α] {H G N : System α} {T : Finset α}
  {x y t : α} {f l : Finset α} {k : Fin 3} {g : ℕ → α}

theorem cut_cost (h : FirstQ H) (co : Connected N) (cr : Critical N) (lin : IsL3 N)
    (sizeN : size N < size H) (vn : value unitCost N = 3)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ N)
    (cl : ClassQ (del N (inside g)))
    (zero : ∀ b, Valid N N b → b.1 ⊆ del N (inside g) → 2 ≤ (positions (N \ b.1) b.2).card) :
    tau (del N (inside g)) + 4 ≤ tau N := by
  let D := del N (inside g)
  have hn : ∀ e ∈ N, e.Nonempty := fun e he =>
    card_pos.mp (by rw [lin.card3 _ he];decide)
  obtain ⟨K,hk,ht,ck⟩ := reduce_critical cl.1.edges_nonempty
  have kn := (cl.1.mono hk).edges_nonempty
  have sub : D ⊆ N := del_subset _ _
  have ss : K ⊂ N := lt_of_le_of_lt hk (del_ssubset (interior_support hb)
    ⟨g 3,mem_image_of_mem _ (by decide : 3 ∈ interior)⟩)
  have ih : ∀ C ⊆ K, Critical C → Connected C → Core unitCost N C := by
    intro C sc cc cd
    exact (ClassRestriction (sc.trans ss.1)).mpr ((ClassRestriction (sc.trans hk)).mp
      (h.smaller D cl ((size_sub sub).trans_lt sizeN) C (sc.trans hk) cc cd))
  have piece : ∀ C ∈ comps K, ∃ c, Slots N C c ∧
      2 * value unitCost C ≤ (c : ℤ) + (incidences N C).card := by
    intro C hm
    have sk := (isClosedIn_of_mem_comps hm).1
    have sc := lt_of_le_of_lt sk ss
    have cc := ck.component kn hm
    have cd := component_connected kn hm
    obtain ⟨Q,hq⟩ := exists_maximizing N C
    obtain ⟨c,cap,le⟩ := weak_piece unitCost co hn cr sc cd.1 cc (ih _ sk cc cd) hq
      (fun pos => weak_intact unitCost (fun _ _ => le_rfl) cd
        (fun _ he => hn _ (sc.1 he)) cc (fun _ he => (lin.card3 _ (sc.1 he)).le)
        pos (fun A sa => ih A (sa.1.trans sk)) Q hq.1) (b := 0) (by decide) (by simp)
    have val : amount N Q = 0 := by
      apply sum_eq_zero
      intro b hm
      have vb := hq.1.1 _ hm
      exact Nat.sub_eq_zero_of_le (zero _ (vb.mono sc.1) (vb.2.1.trans (sk.trans hk)))
    rw [val] at le
    exact ⟨c,cap,by omega⟩
  have hv : (verts K).card + 7 ≤ (verts N).card := by
    have hi : (inside g).card = 7 := by
      unfold inside
      rw [card_image_of_injOn (hg.mono (coe_subset.mpr subset_union_right))]
      decide
    have := card_le_card (verts_mono hk)
    have := card_verts_eq_del (interior_support hb)
    omega
  by_contra early
  have hn' : 2 * value unitCost K < (links N K).card + ((incidences N K).card : ℤ) := by
    rcases K.eq_empty_or_nonempty with emp|ne
    · have lo := card_le_card hb
      unfold edges at lo
      rw [card_image_of_injOn (labels_inj hg k),(incidence k).1] at lo
      have hv0 : value unitCost K = 0 := by simp [emp,value,tau_empty,verts]
      rw [ordinary_value] at vn hv0
      rw [emp,card_empty] at hv0
      rw [emp] at ht hv
      exfalso
      by_cases high : tau (del N (inside g)) + 4 ≤ tau N
      · exact early high
      omega
    have agg := weak_aggregate unitCost co hn cr ss ne (fun _ => 0) (by
      intro C hm
      obtain ⟨c,cap,le⟩ := piece C hm
      exact ⟨c,cap,by simpa using le⟩)
    simp only [sum_const_zero,Nat.cast_zero,zero_add] at agg
    omega
  have := block_contacts_budget (fun _ he => (lin.card3 _ he).le) hg hb hk
  have := card_sdiff_add_card_eq_card ss.1
  rw [ordinary_value] at vn hn'
  omega

theorem TerminalTriple.old_sub (q : TerminalTriple H G T)
    (hit : ¬ Disjoint T (inside g)) : del (insert T G) (inside g) ⊆ G := by
  intro e he
  obtain ⟨he,dis⟩ := mem_filter.mp he
  exact (mem_insert.mp he).resolve_left fun eq => hit (eq ▸ dis)

theorem Terminal.through (a : Terminal H G f l x y t) (h : FirstQ H) (z : Blank H)
    (eq : value unitCost H = 2) (ts : T ⊆ terminals f l x y) (n : T.card = 3)
    (hg : Set.InjOn g ↑(ends ∪ interior)) (hb : edges k g ⊆ insert T G)
    (hit : ¬ Disjoint T (inside g)) :
    tau (del (insert T G) (inside g)) + 4 ≤ tau (insert T G) := by
  obtain ⟨q,old⟩ := a.insertion h z eq ts n
  have sm := q.small
  have ds := q.old_sub hit
  exact cut_cost h q.co q.crit q.linear (by omega) q.val hg hb (q.old.sub ds)
    (fun b vb sub => old b ⟨sub.trans ds,vb.2⟩)

theorem Terminal.blank (a : Terminal H G f l x y t) (h : FirstQ H) (z : Blank H)
    (eq : value unitCost H = 2) (ts : T ⊆ terminals f l x y) (n : T.card = 3) :
    Blank (insert T G) := by
  obtain ⟨q,old⟩ := a.insertion h z eq ts n
  intro Q hq
  apply sum_eq_zero
  intro b hb
  apply Nat.sub_eq_zero_of_le
  have vb := hq.1 b hb
  by_cases tb : T ∈ b.1
  · have hit : ¬ Disjoint T b.2 := by
      have := vb.two_inside tb
      intro d
      rw [disjoint_iff_inter_eq_empty.mp d,card_empty] at this
      omega
    obtain ⟨_,sub,k,g,hg,he,hi⟩ := vb
    rw [he] at sub
    rw [hi] at hit
    rw [he,hi]
    change 2 ≤ (contacts (insert T G) k g).card
    by_contra! bad
    have lo := a.through h z eq ts n hg sub hit
    have hn : ∀ e ∈ insert T G, e.Nonempty := fun _ he =>
      card_pos.mp (by rw [q.linear.card3 _ he];decide)
    have := Block.drop q.crit hn hg sub (by omega)
    omega
  exact old b ⟨fun _ hm => (mem_insert.mp (vb.1 hm)).resolve_left (fun e => tb (e ▸ hm)),vb.2⟩

end JSP621.Score
