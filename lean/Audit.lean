import All
#print axioms StripsPilot.verified
#print axioms StripsPilot.controller_lower_bound
#check StripsPilot.controller_lower_bound
#print axioms StripsPilot.controller_exact
#check StripsPilot.controller_exact

open StripsPilot.Full
#print axioms constructed
#print axioms designated_exact
#print axioms finite_family
#print axioms family_upper
#print axioms main_bound
#print axioms no_half_quadratic_bound
#check constructed
#check finite_family
#check main_bound
#check counterexamples
#check no_half_quadratic_bound

-- Small worked cases and the previous threshold.
example : ∃ T : Task 10, Minimum T 89 := main_bound 10 (by decide)
example : ∃ T : Task 13, Minimum T 161 := main_bound 13 (by decide)
example : ∃ T : Task 100, Minimum T 11185 := main_bound 100 (by decide)
example : 13*13+11*13 < 2*bound 13 := by decide

-- Milestone 3. Audit the controller tables and the unrestricted quantifiers.
open StripsPilot.Full.All
#print axioms checked
#print axioms mixed
#print axioms capped
#print axioms goalProfile
#print axioms simultaneous
#print axioms uniqueFarthest
#print axioms reachableCount
#print axioms allStates
#print axioms StripsPilot.Full.All.main
#check StripsPilot.Full.All.main
#check goalProfile

example : Count (accessible (system 2 5 (by decide))) 1760 :=
  reachableCount 2 5 (by decide)
example : Count (accessible (system 1 1 (by decide))) 90 :=
  reachableCount 1 1 (by decide)
example : Distance (system 2 5 (by decide)) (view 13 (goal 2 5)) 161 :=
  (farthest 2 5 (by decide) (by decide)).1
