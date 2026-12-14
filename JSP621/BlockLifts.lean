module

public import JSP621.Blocks

/-!
The five-edge obstruction in Liu §10.2. Deleting any of its five triples
makes precisely the four other vertices available in a two-point cover.
Replacing the deleted edge by two arms sharing one of its vertices produces
a block. The relabeling is explicit for each of the three geometric cases.
-/

@[expose] public section

namespace JSP621.Block

def five : Finset (Finset ℕ) := {{6,0,1}, {6,2,3}, {6,4,5}, {0,2,4}, {1,3,5}}

def seven : Finset ℕ := Finset.range 7

def savings (T : Finset ℕ) : Finset (Finset ℕ) :=
  (seven.powersetCard 2).filter fun Y => ∀ e ∈ five.erase T, (e ∩ Y).Nonempty

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem five_omission : ∀ T ∈ five,
    (savings T).biUnion id = seven \ T ∧
    ∀ R ∈ seven.powerset, R.card < 2 → ¬ ∀ e ∈ five.erase T, (e ∩ R).Nonempty := by
  decide +kernel

def lifted (a b c : ℕ) : Finset (Finset ℕ) :=
  insert {7, a, b} (insert {8, a, c} (five.erase {a,b,c}))

/-- A spoke lifted at the hub gives the third row of Table 2.1, a spoke
lifted at a rim point gives the first, and a row gives the second. -/
def kind (a b c : ℕ) : Fin 3 :=
  if a = 6 then 2 else if b = 6 ∨ c = 6 then 0 else 1

/-- Number the other two columns cyclically from the column containing x. -/
abbrev nextColumn (x i : ℕ) : Prop := (x / 2 + 1) % 3 = i / 2

def label (a b c i : ℕ) : ℕ :=
  if i = 7 then (if kind a b c = 0 ∧ c = 6 then 2 else 1)
  else if i = 8 then (if kind a b c = 0 ∧ c = 6 then 1 else 2)
  else if a = 6 then
    if i = 6 then 8 else if i = b then 3 else if i = c then 4
    else if nextColumn b i then (if i % 2 = b % 2 then 5 else 6)
    else (if i % 2 = b % 2 then 7 else 9)
  else if b = 6 ∨ c = 6 then
    if i = 6 then 4 else if i = a then 3 else if i / 2 = a / 2 then 5
    else if nextColumn a i then (if i % 2 = a % 2 then 6 else 8)
    else (if i % 2 = a % 2 then 7 else 9)
  else
    if i = 6 then 6 else if i = a then 3 else if i = b then 4 else if i = c then 5
    else if i / 2 = a / 2 then 7 else if i / 2 = b / 2 then 8 else 9

/-- Six orderings of each of the five possible deleted triples. -/
theorem lift_correct : ∀ T ∈ five, ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, {a,b,c} = T →
    (∀ i ∈ Finset.range 9, ∀ j ∈ Finset.range 9, label a b c i = label a b c j → i = j) ∧
    seven.image (label a b c) = interior ∧
    ({7,8} : Finset ℕ).image (label a b c) = ends ∧
    (lifted a b c).image (Finset.image (label a b c)) = base (kind a b c) := by
  decide +kernel

end JSP621.Block
