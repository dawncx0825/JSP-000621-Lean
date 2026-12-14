module
public import Std
@[expose] public section

/-! Local geometry for the ordinary P=3 descent. The colour of a point
is the component after deleting a splitting cubic point. -/
namespace JSP621.P3
variable {V : Type} {E : V → V → V → Prop}

/-- At a splitting vertex all incident off-pairs cross, while a surviving
edge has just one colour. The ternary relation E allows all permutations. -/
structure Split (E : V → V → V → Prop) (u : V) where
  side : V → Bool
  cross : ∀ {x y}, E u x y → side x ≠ side y
  same : ∀ {x y z}, E x y z → x ≠ u → y ≠ u → z ≠ u → side x = side y

/-- For the split at w on w u x, use another crossing edge w b a
with b on the side of x. The path x -> b in that side misses u. -/
theorem adjacent_splits {u w x a b : V} (s : Split E u)
    (edge : E u w x) (other : E w b a)
    (nw : w ≠ u) (nb : b ≠ u) (na : a ≠ u)
    (path : s.side x = s.side b) : False :=
  s.cross edge ((s.same other nw nb na).trans path.symm)

/-- At the hub of a candidate Q, its other three edges remain a star
after deletion, including when a merged rim point is split again.
Choose any intact off-pair of the first hub. -/
theorem no_Q {h k x y a b : V} (s : Split E h)
    (edge : E h x y) (left : E x k a) (right : E y k b)
    (nx : x ≠ h) (ny : y ≠ h) (nk : k ≠ h) (na : a ≠ h) (nb : b ≠ h) :
    False := s.cross edge ((s.same left nx nk na).trans (s.same right ny nk nb).symm)

/-- F with merged rim point. The spoke containing the merged point
has a cubic hub. If the two arms have the same type then the row has
a cubic point too. Its two other vertices are on the two intact spokes.
'forbid' is obtained from adjacent_splits for cubic neighbours of lows. -/
theorem no_F {h p q x y : V} (cub : V → Prop)
    (hub : cub h) (sameType : cub h → cub p ∨ cub q)
    (spokeP : E h p x) (spokeQ : E h q y)
    (forbid : ∀ {b c}, E h b c → cub b → False) :
    False := (sameType hub).elim (forbid spokeP) (forbid spokeQ)

/-- Cover comparison for identifying two incompatible leaves.
Restricting a minimum after the merge either gives an old cover of
the same size or gives a cover one larger containing both leaves. -/
theorem identify {A B : Type} (old : A → Nat) (new : B → Nat)
    (both : A → Prop) {t u : Nat}
    (lower : ∀ x, t ≤ old x) (opt : ∃ y, new y = u)
    (incompat : ∀ x, old x = t → ¬both x)
    (lift : ∀ y, ∃ x, old x ≤ new y ∨ (old x ≤ new y+1 ∧ both x))
    (project : ∀ x, ∃ y, new y ≤ old x)
    (oldOpt : ∃ x, old x = t) (newLower : ∀ y, u ≤ new y) : u = t := by
  obtain ⟨y, hy⟩ := opt
  obtain ⟨x, hx⟩ := lift y
  obtain ⟨z, hz⟩ := oldOpt
  obtain ⟨w, hw⟩ := project z
  have := newLower w
  have := lower x
  rcases hx with h | ⟨h,hb⟩
  · omega
  · have hn : old x ≠ t := fun e => incompat x e hb
    omega

/- In the one-piece case, two links may each have two contacts in the
intact interior. Both can be hit for three, without using either end.
Block labels and base triples are those of Liu, Table 2.1. -/
namespace Double
abbrev Edge := List Nat
def base (b : Bool) : List Edge :=
  if b then [[1,3,4],[2,3,5],[3,6,7],[4,6,8],[5,6,9],[7,8,9]]
  else [[1,3,4],[2,3,5],[3,6,7],[4,6,8],[4,7,9],[5,8,9]]
def interior := [3,4,5,6,7,8,9]
def meets (s t : Edge) : Bool := s.any fun x => t.contains x
def low (b : Bool) := interior.filter fun x =>
  ((base b).filter fun e => e.contains x).length ≤ 2
def pairs (b : Bool) : List Edge := (low b).flatMap fun x =>
  ((low b).filter fun y => x < y &&
    !(base b).any (fun e => e.contains x && e.contains y)).map fun y => [x,y]
def layouts (b : Bool) : List (Edge × Edge) := (pairs b).flatMap fun e =>
  ((pairs b).filter fun f => !(meets e f)).map fun f => (e,f)
def choices : List Edge := interior.flatMap fun x =>
  interior.flatMap fun y => interior.map fun z => [x,y,z]
def works (b : Bool) (a : Edge × Edge) : Bool :=
  choices.any fun t => (a.1 :: a.2 :: base b).all (meets t)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem two_double : ∀ b : Bool, (layouts b).all (works b) = true := by decide +kernel
theorem nonempty : ∀ b : Bool, 0 < (layouts b).length := by decide +kernel
theorem third_row : (([[1,8,3],[2,8,4],[8,5,6],[8,7,9],[3,5,7],[4,6,9]] : List Edge).filter
    (fun e => e.contains 8) ).length = 4 := by decide +kernel
end Double
end JSP621.P3
