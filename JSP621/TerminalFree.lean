module
public import JSP621.ShortFinish
public import JSP621.TerminalTriple
public import JSP621.TwoCases

/-! The terminal pairs are free of old edges. Inserting any three
terminals produces a critical linear system of value three, with
all forbidden subfamilies passing through the inserted edge. -/
@[expose] public section
namespace JSP621.Score
open E757 PA757 Finset Packing
variable {α : Type*} [DecidableEq α] {H G : System α}
  {x y t : α} {f l T : Finset α}

theorem Terminal.once (a : Terminal H G f l x y t) (h : FirstQ H) (z : Blank H) :
    ∀ e ∈ G, (e ∩ terminals f l x y).card ≤ 1 := by
  by_contra! bad
  obtain ⟨u,v,w,r,s,d⟩ := a.short_of_pair h bad
  exact d.impossible h z

theorem Terminal.insertion (a : Terminal H G f l x y t) (h : FirstQ H) (z : Blank H)
    (eq : value unitCost H = 2) (ts : T ⊆ terminals f l x y) (n : T.card = 3) :
    TerminalTriple H G T ∧ (∀ b, Valid G (insert T G) b →
      2 ≤ (positions (insert T G \ b.1) b.2).card) := by
  have d := a.triple h z eq (a.once h z) ts n
  refine ⟨d,fun b hb => ?_⟩
  have s := hb.1.trans a.sub.2.2
  have vs := (show Valid G G b from ⟨hb.1,hb.1,hb.2.2⟩).support
  have hi := h.three_contacts z b ⟨s,s,hb.2.2⟩
  have lo := a.load h.cl.1 ts n vs
  have p := pos_cut s b.2
  have q := pos_cut hb.2.1 b.2
  have add : (positions (insert T G) b.2).card =
      (T ∩ b.2).card + (positions G b.2).card := by
    unfold positions
    rw [card_sigma,card_sigma,sum_insert d.new]
  omega

theorem forced_triples (neg : ¬ Erdos757.Target) :
    ∃ H : System ℝ, FirstQ H ∧ (PositiveCase H ∨
      (Blank H ∧ value unitCost H = 2 ∧ ∃ G f l x y t, Terminal H G f l x y t ∧
        (∀ e ∈ G, (e ∩ terminals f l x y).card ≤ 1) ∧
        (∃ T ⊆ terminals f l x y, T.card = 3) ∧
        ∀ T ⊆ terminals f l x y, T.card = 3 → TerminalTriple H G T)) := by
  obtain ⟨H,h,alt⟩ := two_cases_of_failure neg
  refine ⟨H,h,alt.imp_right ?_⟩
  rintro ⟨z,eq,_,_,G,f,l,x,y,t,a,_,_,_,n,_⟩
  exact ⟨z,eq,G,f,l,x,y,t,a,a.once h z,exists_subset_card_eq n,
    fun _ ts c => (a.insertion h z eq ts c).1⟩
end JSP621.Score
