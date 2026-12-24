import Full

/- Diagnostic only. Emit the actual materialized finite task in zero-based
   Lean order, with literals rendered as signed one-based integers. -/
open StripsPilot.Full
def lit (i : Nat) (v : Bool) := (if v then "+" else "-") ++ toString (i+1)

def exportTask (L k : Nat) : IO Unit := do
  if h : 0 < k then
    let T := materialize (bounded (L:=L) h) (goal k L)
    IO.println s!"task {L} {k} {dist k L}"
    for a in T.ops do
      IO.println s!"action {lit a.read.val a.needs} {lit a.write.val a.value}"
    IO.println ("goal " ++ String.ofList ((List.finRange (L+k+6)).map fun i =>
      if T.goal i then '1' else '0'))

def main : IO Unit := do
  for (L,k) in [(3,2),(4,4),(5,1),(5,2),(6,3),(7,2)] do
    exportTask L k
