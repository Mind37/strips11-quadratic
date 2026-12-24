import Full.Exact
namespace StripsPilot.Full

def bound (n : Nat) := (64*n*n - 136*n - 31)/56
def track (n : Nat) := (8*n-26)/14
def copies (n : Nat) := n - track n - 6

/-- The nearest integer to (8n-33)/14, taking the larger in a tie. -/
theorem split_bounds {n : Nat} (hn : 10 ≤ n) :
    0 < track n ∧ 0 < copies n ∧ track n + copies n + 6 = n ∧
    14*track n+33 ≤ 8*n+7 ∧ 8*n ≤ 14*track n+33+7 := by
  unfold copies track
  omega

/-- Completed square with no truncated subtractions. -/
theorem square (k L n : Nat) (sz : L+k+6 = n) :
    56*dist k L + 136*n + 31 + (14*L+33)*(14*L+33) + (8*n)*(8*n)
    = 64*n*n + 2*(14*L+33)*(8*n) := by
  subst n
  unfold dist
  have h := tri_mul L
  grind

theorem family_upper (k L n : Nat) (sz : L+k+6 = n) :
    dist k L ≤ bound n := by
  have h := square k L n sz
  have sq : 2*(14*L+33)*(8*n) ≤ (14*L+33)*(14*L+33)+(8*n)*(8*n) := by
    rcases Nat.le_total (14*L+33) (8*n) with e|e
    · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le e
      rw [hu]; grind
    · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le e
      rw [hu]; grind
  unfold bound; omega

theorem rounded {a b : Nat} (ab : a ≤ b+7) (ba : b ≤ a+7) :
    a*a+b*b ≤ 2*a*b + 49 := by
  rcases Nat.le_total a b with e|e
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le e
    have hu : u ≤ 7 := by omega
    have := Nat.mul_le_mul hu hu
    grind
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le e
    have hu : u ≤ 7 := by omega
    have := Nat.mul_le_mul hu hu
    grind

theorem optimized {n : Nat} (hn : 10 ≤ n) :
    dist (copies n) (track n) = bound n := by
  obtain ⟨_,_,sz,h1,h2⟩ := split_bounds hn
  apply Nat.le_antisymm (family_upper _ _ _ sz)
  have h := square _ _ _ sz
  have sq := rounded h1 h2
  unfold bound; omega

theorem lower_bound (n : Nat) (hn : 10 ≤ n) : Example n (bound n) := by
  obtain ⟨hl,hk,sz,_⟩ := split_bounds hn
  have h := family hk hl
  rw [sz, optimized hn] at h
  exact h
end StripsPilot.Full
