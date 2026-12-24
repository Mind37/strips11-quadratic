import StripsPilot.Data

namespace StripsPilot
open Row

/-- On a controller action the potential may increase by at most the charge.
    No action may leave the certified region or return from dead to live. -/
def edgeOK (src dst : Row) (dx : Nat) : Bool :=
  match src, dst with
  | outside, _ => true
  | _, outside => false
  | _, dead => true
  | dead, live .. => false
  | live e o f g, live a b c d =>
    decide (a ≤ e+1 ∧ b ≤ o+1 ∧ c ≤ f+dx ∧ d ≤ g+dx)

/-- Observing a demand is free, so the potential must drop by the slope. -/
def guardOK (src : Row) (plus minus : Bool) : Bool :=
  match src with
  | live e o f g =>
    decide ((plus = true → o+18 ≤ e ∧ g+4 ≤ f) ∧
            (minus = true → e+18 ≤ o ∧ f+4 ≤ g))
  | _ => true

def checkState (s : Hub) : Bool :=
  guardOK (row s) (guardFor false s) (guardFor true s) &&
  actions.all fun a =>
    if s a.read = a.needs then
      edgeOK (row s) (row (a.apply s)) (flipX s (a.apply s))
    else true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem verified : exhaustive checkState = true := by decide +kernel

theorem stepOK (s : Hub) (a : Action Bit) (ha : a ∈ actions) (en : a.enabled s) :
    edgeOK (row s) (row (a.apply s)) (flipX s (a.apply s)) = true := by
  have h := exhaustive_sound verified s
  unfold checkState at h
  rw [Bool.and_eq_true] at h
  have he := List.all_eq_true.mp h.2 a ha
  simpa only [if_pos (show s a.read = a.needs from en)] using he

theorem demandOK (s : Hub) :
    guardOK (row s) (guardFor false s) (guardFor true s) = true := by
  have h := exhaustive_sound verified s
  unfold checkState at h
  rw [Bool.and_eq_true] at h
  exact h.1

end StripsPilot
