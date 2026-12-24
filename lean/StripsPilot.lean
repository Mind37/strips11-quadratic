import StripsPilot.Certificate
import StripsPilot.Witness

namespace StripsPilot
open Row

/-- A lower bound along arbitrary walks, including prefixes with no observations.
    The offsets 36 and 8 are the initial even potentials. -/
def invariant (q : Row) (r n x : Nat) : Prop :=
  match q with
  | outside => False
  | dead => True
  | live e o f g =>
    18*r + (if r % 2 = 1 then o else e) ≤ n + 36 ∧
    4*r + (if r % 2 = 1 then g else f) ≤ x + 8

private theorem move {q t : Row} {r n x dx : Nat}
    (h : invariant q r n x) (ok : edgeOK q t dx = true) :
    invariant t r (n+1) (x+dx) := by
  cases q <;> cases t <;> simp [invariant, edgeOK] at * <;>
    by_cases par : r % 2 = 1 <;> simp [par] at h ⊢ <;> omega

private theorem see {q : Row} {r n x : Nat} {s : Hub}
    (h : invariant q r n x)
    (ok : guardOK q (guardFor false s) (guardFor true s) = true)
    (hg : guardFor (r % 2 == 1) s = true) :
    invariant q (r+1) n x := by
  cases q with
  | outside => exact False.elim h
  | dead => trivial
  | live e o f g =>
    simp only [guardOK, decide_eq_true_eq] at ok
    simp only [invariant] at h ⊢
    by_cases odd : r % 2 = 1
    · have a := ok.2 (by simpa [odd] using hg)
      have b : (r+1) % 2 ≠ 1 := by omega
      simp only [if_pos odd, if_neg b] at h ⊢
      omega
    · have even : r % 2 = 0 := by omega
      have a := ok.1 (by simpa [even] using hg)
      have b : (r+1) % 2 = 1 := by omega
      simp only [if_neg odd, if_pos b] at h ⊢
      omega

theorem walk_invariant {s : Hub} {r n x : Nat} (w : Walk s r n x) :
    invariant (row s) r n x := by
  induction w with
  | beginAt =>
    change 18*0 + 36 ≤ 0 + 36 ∧ 4*0 + 8 ≤ 0 + 8
    decide
  | step _ a ha en ih => exact move ih (stepOK _ a ha en)
  | observe _ hg ih => exact see ih (demandOK _) hg

/-- For every number of alternating demands, a walk to the designated
    endpoint needs at least 18r+29 controller actions and 4r+7 x flips. -/
theorem controller_lower_bound {r n x : Nat}
    (w : Walk (target (r % 2 == 1)) r n x) :
    18*r + 29 ≤ n ∧ 4*r + 7 ≤ x := by
  have h := walk_invariant w
  by_cases odd : r % 2 = 1
  · rw [show (r % 2 == 1) = true by simp [odd]] at h
    change invariant (live 47 65 11 15) r n x at h
    simp only [invariant, if_pos odd] at h
    omega
  · have even : r % 2 = 0 := by omega
    rw [show (r % 2 == 1) = false by simp [even]] at h
    change invariant (live 65 47 15 11) r n x at h
    simp only [invariant, if_neg odd] at h
    omega

end StripsPilot

/-- The exact controller theorem, with no input certificates as hypotheses. -/
theorem StripsPilot.controller_exact (r : Nat) :
    StripsPilot.Walk (StripsPilot.target (r % 2 == 1)) r (18*r + 29) (4*r + 7) ∧
    ∀ n x, StripsPilot.Walk (StripsPilot.target (r % 2 == 1)) r n x →
      18*r + 29 ≤ n ∧ 4*r + 7 ≤ x :=
  ⟨StripsPilot.attain r, fun _ _ w => StripsPilot.controller_lower_bound w⟩
