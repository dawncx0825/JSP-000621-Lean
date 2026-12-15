import JSP621.Solution
import Lean

open Lean
#print axioms JSP621.erdos_757

run_cmd do
  let env := (← getEnv).checked.get
  let mut seen : NameSet := {}
  let mut todo := [`JSP621.erdos_757]
  repeat
    let n :: ns := todo | break
    todo := ns
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let some e := ci.value? (allowOpaque := true) | continue
    for m in e.getUsedConstants do
      if m.toString.contains "JSP621" then
        IO.println s!"{n} {m}"
        todo := m :: todo
