import All.Table
namespace StripsPilot.Full.All
def valid (s : Hub) := (lookup s).isSome
def rate (v : Bit) : Nat := if v.val = 0 ∨ v.val = 3 then 2 else if v.val < 4 then 4 else 8
def Vec.get (u : Vec) (v : Bit) : Nat :=
  match v.val with
  | 0 => u.a | 1 => u.b | 2 => u.c | 3 => u.d | 4 => u.e | 5 => u.x | _ => u.z
def growRate (s : Hub) (v : Bit) :=
  if (lookup s).any Entry.grows then rate v else 0
def val (s : Hub) (r : Nat) (v : Bit) :=
  match lookup s with
  | none => 0
  | some e =>
    (if r = 0 then e.zero else if odd r then e.one else e.two).get v +
    ((r-1)/2)*growRate s v
def sum (f : Bit → Nat) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6
def unit (s : Hub) (r : Nat) := sum (val s r)
def charge (a : Action Bit) (v : Bit) := if v = a.write then 1 else 0
def indices : List Bit := List.finRange 7
def phases := [0,1,2,3]
def edge (s : Hub) (a : Action Bit) :=
  if s a.read = a.needs ∧ s a.write ≠ a.value then
    let t := a.apply s
    valid t && indices.all fun v =>
      decide (growRate t v ≤ growRate s v) &&
      [0,1,2].all fun r => decide (val t r v ≤ val s r v + charge a v)
  else true

-- At stages 2 and 3 an incoming edge has to stay tight under every
-- subsequent two-demand shift. At 0 and 1 only the intercept matters.
def tight (s t : Hub) (r : Nat) :=
  decide (r < 2) || indices.all fun v => decide (growRate s v = growRate t v)
def back (s : Hub) (a : Action Bit) := fun v => if v = a.write then !a.value else s v
def incoming (s : Hub) (r : Nat) (a : Action Bit) :=
  let t := back s a
  decide (s a.write = a.value ∧ t a.read = a.needs) && valid t &&
  tight s t r && indices.all fun v => decide (val s r v = val t r v + charge a v)
def equalHub (s t : Hub) := indices.all fun v => s v == t v
def witness (s : Hub) (r : Nat) :=
  (decide (r = 0) && equalHub s start) ||
  (decide (0 < r) && guardFor (odd (r-1)) s &&
    indices.all fun v => decide (val s r v = val s (r-1) v)) ||
  actions.any (incoming s r)
def check (s : Hub) :=
  !valid s || (actions.all (edge s) && phases.all fun r =>
    witness s r &&
    indices.all fun v => decide (val s (r-1) v ≤ val s r v ∧
      (0 < r → guardFor (odd (r-1)) s = true → val s r v ≤ val s (r-1) v)))
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768
theorem checked : exhaustive check = true := by decide +kernel
end StripsPilot.Full.All
