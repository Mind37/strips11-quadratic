import Full.Finite

namespace StripsPilot.Full

/-- The specific finite task, with the triangular term written as in the paper. -/
theorem constructed (k L : Nat) (hk : 0 < k) (hl : 0 < L) :
    Minimum (materialize (bounded hk) (goal k L) : Task (L+k+6))
      (L*(L+1)/2 + (14+4*k)*L + 22+7*k) := by
  have h := tri_mul L
  rw [show L*(L+1)/2 = tri L by omega]
  exact transfer (bounded hk) (goal_tail k L) (designated_exact hk hl)

/-- The exact family as finite STRIPS instances with an all-off start. -/
theorem finite_family (k L : Nat) (hk : 0 < k) (hl : 0 < L) :
    ∃ T : Task (L+k+6), Minimum T (tri L + (14+4*k)*L + 22+7*k) :=
  ⟨materialize (bounded hk) (goal k L), transfer (bounded hk) (goal_tail k L)
    (designated_exact hk hl)⟩

/-- For every n ≥ 10 some finite task has this exact shortest length.
    The numerator is positive here, and Nat division implements the floor. -/
theorem main_bound (n : Nat) (hn : 10 ≤ n) :
    ∃ T : Task n, Minimum T ((64*n*n - 136*n - 31)/56) := by
  obtain ⟨hl,hk,sz,_⟩ := split_bounds hn
  have h := finite_family _ _ hk hl
  change ∃ T : Task (track n + copies n + 6), Minimum T (dist (copies n) (track n)) at h
  rw [sz,optimized hn] at h
  exact h

/-- An explicit sufficient threshold, not claimed minimal. -/
theorem beats (C n : Nat) (hn : 2*C+10 ≤ n) :
    n*n+2*C*n < 2*bound n := by
  have size : (2*C+10)*n ≤ n*n := Nat.mul_le_mul_right n hn
  rw [Nat.add_mul,Nat.mul_assoc] at size
  unfold bound
  simp only [Nat.mul_assoc]
  omega

/-- Above the threshold the examples are solvable but EVERY solution
    violates the proposed upper bound. No division by two is rounded. -/
theorem counterexamples (C n : Nat) (hn : 2*C+10 ≤ n) :
    ∃ T : Task n, (∃ p, Solves T p) ∧
      ∀ p, Solves T p → n*n + 2*C*n < 2*p.length := by
  obtain ⟨T,⟨p,hp,_⟩,lo⟩ := main_bound n (by omega)
  refine ⟨T,⟨p,hp⟩,?_⟩
  intro q hq
  have h : bound n ≤ q.length := lo q hq
  have := beats C n hn
  omega

theorem no_half_quadratic_bound :
    ¬ ∃ C : Nat, ∀ n : Nat, ∀ T : Task n, (∃ p, Solves T p) →
      ∃ p, Solves T p ∧ 2*p.length ≤ n*n + 2*C*n := by
  rintro ⟨C,h⟩
  obtain ⟨T,sol,all⟩ := counterexamples C (2*C+10) (Nat.le_refl _)
  obtain ⟨p,hp,le⟩ := h _ T sol
  exact Nat.not_lt_of_ge le (all p hp)
end StripsPilot.Full
