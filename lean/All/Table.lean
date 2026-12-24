import Full
namespace StripsPilot.Full.All
structure Vec where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  x : Nat
  z : Nat
structure Entry where
  zero : Vec
  one : Vec
  two : Vec
  grows : Bool
-- Candidate data only. Checked by the kernel in Checks.lean.
def lookup (s : Hub) : Option Entry :=
  (if s 0 then (if s 1 then (if s 2 then (if s 3 then (if s 4 then (if s 5 then (if s 6 then some ⟨⟨1,3,3,1,7,7,7⟩,⟨1,3,3,1,7,7,7⟩,⟨3,7,7,3,15,15,15⟩,true⟩ else
    some ⟨⟨1,3,3,1,7,7,6⟩,⟨1,3,3,1,7,7,6⟩,⟨3,7,7,3,15,15,14⟩,true⟩) else
    (if s 6 then none else
    some ⟨⟨1,3,3,1,7,6,6⟩,⟨1,3,3,1,7,6,6⟩,⟨3,7,7,3,15,14,14⟩,true⟩)) else
    (if s 5 then none else
    (if s 6 then none else
    some ⟨⟨1,3,3,1,6,6,6⟩,⟨1,3,3,1,6,6,6⟩,⟨3,7,7,3,14,14,14⟩,true⟩))) else
    none) else
    (if s 3 then (if s 4 then (if s 5 then (if s 6 then some ⟨⟨1,3,2,1,5,5,5⟩,⟨1,3,2,1,5,5,5⟩,⟨3,7,6,3,13,13,13⟩,true⟩ else
    some ⟨⟨1,3,2,1,5,5,6⟩,⟨1,3,2,1,5,5,6⟩,⟨3,7,6,3,13,13,14⟩,true⟩) else
    (if s 6 then none else
    some ⟨⟨1,3,2,1,5,6,6⟩,⟨1,3,2,1,5,6,6⟩,⟨3,7,6,3,13,14,14⟩,true⟩)) else
    (if s 5 then none else
    (if s 6 then none else
    some ⟨⟨1,3,2,1,6,6,6⟩,⟨1,3,2,1,6,6,6⟩,⟨3,7,6,3,14,14,14⟩,true⟩))) else
    (if s 4 then (if s 5 then (if s 6 then some ⟨⟨1,1,0,0,1,1,1⟩,⟨1,1,0,0,1,1,1⟩,⟨1,1,0,0,1,1,1⟩,false⟩ else
    none) else
    none) else
    none))) else
    (if s 2 then (if s 3 then (if s 4 then none else
    (if s 5 then none else
    (if s 6 then none else
    some ⟨⟨1,0,1,1,0,0,0⟩,⟨1,0,1,1,0,0,0⟩,⟨1,0,1,1,0,0,0⟩,false⟩))) else
    (if s 4 then none else
    (if s 5 then none else
    (if s 6 then none else
    some ⟨⟨1,0,1,0,0,0,0⟩,⟨1,0,1,0,0,0,0⟩,⟨1,0,1,0,0,0,0⟩,false⟩)))) else
    (if s 3 then (if s 4 then (if s 5 then (if s 6 then some ⟨⟨1,2,2,1,5,5,5⟩,⟨1,2,2,1,5,5,5⟩,⟨3,6,6,3,13,13,13⟩,true⟩ else
    some ⟨⟨1,2,2,1,5,5,4⟩,⟨1,2,2,1,5,5,4⟩,⟨3,6,6,3,13,13,12⟩,true⟩) else
    (if s 6 then none else
    some ⟨⟨1,2,2,1,5,4,4⟩,⟨1,2,2,1,5,4,4⟩,⟨3,6,6,3,13,12,12⟩,true⟩)) else
    (if s 5 then none else
    (if s 6 then none else
    some ⟨⟨1,2,2,1,4,4,4⟩,⟨1,2,2,1,4,4,4⟩,⟨3,6,6,3,12,12,12⟩,true⟩))) else
    (if s 4 then (if s 5 then (if s 6 then some ⟨⟨1,0,0,0,1,1,1⟩,⟨1,0,0,0,1,1,1⟩,⟨1,0,0,0,1,1,1⟩,false⟩ else
    some ⟨⟨1,0,0,0,1,1,0⟩,⟨1,0,0,0,1,1,0⟩,⟨1,0,0,0,1,1,0⟩,false⟩) else
    (if s 6 then none else
    some ⟨⟨1,0,0,0,1,0,0⟩,⟨1,0,0,0,1,0,0⟩,⟨1,0,0,0,1,0,0⟩,false⟩)) else
    (if s 5 then none else
    (if s 6 then none else
    some ⟨⟨1,0,0,0,0,0,0⟩,⟨1,0,0,0,0,0,0⟩,⟨1,0,0,0,0,0,0⟩,false⟩)))))) else
    (if s 1 then (if s 2 then (if s 3 then (if s 4 then (if s 5 then (if s 6 then some ⟨⟨0,1,1,1,3,3,3⟩,⟨2,3,3,1,7,7,7⟩,⟨2,5,5,3,11,11,11⟩,true⟩ else
    some ⟨⟨0,1,1,1,3,3,2⟩,⟨2,3,3,1,7,7,6⟩,⟨2,5,5,3,11,11,10⟩,true⟩) else
    (if s 6 then none else
    some ⟨⟨0,1,1,1,3,2,2⟩,⟨2,3,3,1,7,6,6⟩,⟨2,5,5,3,11,10,10⟩,true⟩)) else
    (if s 5 then none else
    (if s 6 then none else
    some ⟨⟨0,1,1,1,2,2,2⟩,⟨2,3,3,1,6,6,6⟩,⟨2,5,5,3,10,10,10⟩,true⟩))) else
    (if s 4 then (if s 5 then (if s 6 then some ⟨⟨0,1,1,0,3,3,3⟩,⟨2,5,5,2,11,11,11⟩,⟨2,5,5,2,11,11,11⟩,true⟩ else
    some ⟨⟨0,1,1,0,3,3,2⟩,⟨2,5,5,2,11,11,10⟩,⟨2,5,5,2,11,11,10⟩,true⟩) else
    (if s 6 then none else
    some ⟨⟨0,1,1,0,3,2,2⟩,⟨2,5,5,2,11,10,10⟩,⟨2,5,5,2,11,10,10⟩,true⟩)) else
    (if s 5 then none else
    (if s 6 then none else
    some ⟨⟨0,1,1,0,2,2,2⟩,⟨2,5,5,2,10,10,10⟩,⟨2,5,5,2,10,10,10⟩,true⟩)))) else
    (if s 3 then (if s 4 then (if s 5 then (if s 6 then some ⟨⟨0,1,2,1,3,3,3⟩,⟨2,3,4,1,7,7,7⟩,⟨2,5,6,3,11,11,11⟩,true⟩ else
    some ⟨⟨0,1,2,1,3,3,4⟩,⟨2,3,4,1,7,7,8⟩,⟨2,5,6,3,11,11,12⟩,true⟩) else
    (if s 6 then none else
    some ⟨⟨0,1,2,1,3,4,4⟩,⟨2,3,4,1,7,8,8⟩,⟨2,5,6,3,11,12,12⟩,true⟩)) else
    (if s 5 then none else
    (if s 6 then none else
    some ⟨⟨0,1,2,1,4,4,4⟩,⟨2,3,4,1,8,8,8⟩,⟨2,5,6,3,12,12,12⟩,true⟩))) else
    (if s 4 then (if s 5 then (if s 6 then some ⟨⟨0,1,0,0,1,1,1⟩,⟨2,5,4,2,9,9,9⟩,⟨2,5,4,2,9,9,9⟩,true⟩ else
    some ⟨⟨0,1,0,0,1,1,2⟩,⟨2,5,4,2,9,9,10⟩,⟨2,5,4,2,9,9,10⟩,true⟩) else
    (if s 6 then none else
    some ⟨⟨0,1,0,0,1,2,2⟩,⟨2,5,4,2,9,10,10⟩,⟨2,5,4,2,9,10,10⟩,true⟩)) else
    (if s 5 then none else
    (if s 6 then none else
    some ⟨⟨0,1,0,0,2,2,2⟩,⟨2,5,4,2,10,10,10⟩,⟨2,5,4,2,10,10,10⟩,true⟩))))) else
    (if s 2 then (if s 3 then (if s 4 then none else
    (if s 5 then none else
    (if s 6 then none else
    some ⟨⟨0,0,1,1,0,0,0⟩,⟨2,0,1,1,0,0,0⟩,⟨2,0,1,1,0,0,0⟩,false⟩))) else
    (if s 4 then none else
    (if s 5 then none else
    (if s 6 then none else
    some ⟨⟨0,0,1,0,0,0,0⟩,⟨2,0,1,0,0,0,0⟩,⟨2,0,1,0,0,0,0⟩,false⟩)))) else
    (if s 3 then (if s 4 then (if s 5 then (if s 6 then some ⟨⟨0,2,2,1,5,5,5⟩,⟨2,4,4,1,9,9,9⟩,⟨2,6,6,3,13,13,13⟩,true⟩ else
    some ⟨⟨0,2,2,1,5,5,4⟩,⟨2,4,4,1,9,9,8⟩,⟨2,6,6,3,13,13,12⟩,true⟩) else
    (if s 6 then none else
    some ⟨⟨0,2,2,1,5,4,4⟩,⟨2,4,4,1,9,8,8⟩,⟨2,6,6,3,13,12,12⟩,true⟩)) else
    (if s 5 then none else
    (if s 6 then none else
    some ⟨⟨0,2,2,1,4,4,4⟩,⟨2,4,4,1,8,8,8⟩,⟨2,6,6,3,12,12,12⟩,true⟩))) else
    (if s 4 then (if s 5 then (if s 6 then some ⟨⟨0,0,0,0,1,1,1⟩,⟨2,4,4,2,9,9,9⟩,⟨2,4,4,2,9,9,9⟩,true⟩ else
    some ⟨⟨0,0,0,0,1,1,0⟩,⟨2,4,4,2,9,9,8⟩,⟨2,4,4,2,9,9,8⟩,true⟩) else
    (if s 6 then none else
    some ⟨⟨0,0,0,0,1,0,0⟩,⟨2,4,4,2,9,8,8⟩,⟨2,4,4,2,9,8,8⟩,true⟩)) else
    (if s 5 then none else
    (if s 6 then none else
    some ⟨⟨0,0,0,0,0,0,0⟩,⟨2,4,4,2,8,8,8⟩,⟨2,4,4,2,8,8,8⟩,true⟩)))))))
end StripsPilot.Full.All
