import StripsPilot.Model
import StripsPilot.Routes

namespace StripsPilot

/-- Check each instruction and compare the entire final configuration. -/
def replay (goal : Hub) (R N X : Nat) (s : Hub) (r n x : Nat) : List Nat → Bool
  | [] => decide (r = R ∧ n = N ∧ x = X ∧ ∀ i : Fin 7, s i = goal i)
  | j :: js =>
    if h : j < actions.length then
      let a := actions[j]
      decide (s a.read = a.needs) &&
        replay goal R N X (a.apply s) r (n+1) (x+flipX s (a.apply s)) js
    else
      (j == 16) && guardFor (r % 2 == 1) s && replay goal R N X s (r+1) n x js

theorem replay_sound {g s : Hub} {R N X r n x : Nat} (js : List Nat)
    (w : Walk s r n x) (pass : replay g R N X s r n x js = true) :
    Walk g R N X := by
  induction js generalizing s r n x with
  | nil =>
    simp only [replay, decide_eq_true_eq] at pass
    obtain ⟨rfl,rfl,rfl,eq⟩ := pass
    rw [← funext eq]
    exact w
  | cons j js ih =>
    rw [replay] at pass
    split at pass
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at pass
      exact ih (w.step _ (List.getElem_mem _) pass.1) pass.2
    · simp only [Bool.and_eq_true] at pass
      exact ih (w.observe pass.1.2) pass.2

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem baseEven : Walk (target false) 0 29 7 :=
  replay_sound evenFinish Walk.beginAt (by decide +kernel)
theorem baseOdd : Walk (target true) 1 47 11 :=
  replay_sound oddFinish Walk.beginAt (by decide +kernel)
theorem loop : Walk start 2 36 8 :=
  replay_sound cycle2 Walk.beginAt (by decide +kernel)

/-- Prepending the two-observation loop preserves every subsequent guard. -/
theorem prepend {s r n x} (w : Walk s r n x) : Walk s (2+r) (36+n) (8+x) := by
  induction w with
  | beginAt => exact loop
  | step _ a ha en ih =>
    simpa only [Nat.add_assoc] using ih.step a ha en
  | @observe s r n x _ hg ih =>
    have eq : (2+r)%2 = r%2 := by omega
    simpa only [Nat.add_assoc] using ih.observe (by rw [eq]; exact hg)

/-- Equality in both lower bounds is attained by the very same walk. -/
theorem attain (r : Nat) : Walk (target (r % 2 == 1)) r (18*r+29) (4*r+7) := by
  match r with
  | 0 => exact baseEven
  | 1 => exact baseOdd
  | r+2 =>
    have w := prepend (attain r)
    rw [show (r+2)%2 = r%2 by omega, show 18*(r+2)+29 = 36+(18*r+29) by omega,
        show 4*(r+2)+7 = 8+(4*r+7) by omega]
    rw [Nat.add_comm 2 r] at w
    exact w

end StripsPilot
