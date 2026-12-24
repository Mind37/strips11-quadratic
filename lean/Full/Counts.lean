import Full.Order
namespace StripsPilot.Full
abbrev F := Nat → Nat
def bump (f : F) (j : Nat) : F := fun i => if i = j then f i + 1 else f i
def total (f : F) : Nat → Nat
  | 0 => 0
  | i+1 => total f i + f i

theorem total_bump (f : F) (i n : Nat) :
    total (bump f i) n = total f n + (if i < n then 1 else 0) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, total]
    unfold bump
    (repeat' split) <;> omega

/-- Track values record the parity of flip counts. Copying cannot make a
    downstream count exceed its predecessor. -/
def Track (k L : Nat) (s : S) (t : F) :=
  (∀ j, j < L → s (6+k+j) = odd (t j)) ∧
  (∀ j, j+1 < L → t (j+1) ≤ t j)

variable {k L n i j : Nat} {s : S} {t : F}

theorem Track.unchanged (h : Track k L s t) {v : Nat} (hv : v < 6+k) (b : Bool) :
    Track k L (put s v b) t := by
  refine ⟨fun j hj => ?_,h.2⟩
  rw [put,if_neg (show 6+k+j ≠ v by omega), h.1 j hj]

theorem Track.advance (h : Track k L s t) {b : Bool} (hi : i < L)
    (c : s (6+k+i) ≠ b) (en : ∀ j, i = j+1 → s (6+k+j) = b) :
    Track k L (put s (6+k+i) b) (bump t i) := by
  constructor
  · intro j hj
    by_cases e : j = i
    · subst j; rw [h.1 i hi] at c
      simp [put,bump]; cases b <;> simp_all
    · simp [put,bump,e,h.1 j hj]
  · intro j hj
    have m := h.2 j hj
    have lt : i = j+1 → t (j+1) ≠ t j := by
      intro e eq
      subst i
      have u := en j rfl
      rw [h.1 j (by omega)] at u
      rw [h.1 (j+1) hj, eq, u] at c
      contradiction
    unfold bump; (repeat' split) <;> omega

/-- Adjacent goal bits disagree, making all these inequalities strict. -/
theorem Track.lower (h : Track k L (goal k L) t) (j : Nat) (hj : j < L) :
    L-j ≤ t j := by
  have parity (i : Nat) (hi : i < L) : odd (t i) = odd (L-i) := by
    have p := (h.1 i hi).symm
    rw [goal, pack_track, word, Nat.min_eq_right (by omega)] at p
    exact p
  suffices ∀ m i, i < L → L-i = m → m ≤ t i from this _ j hj rfl
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro i hi e
    have p := parity i hi
    rw [e,odd_next] at p
    by_cases last : i+1 = L
    · by_cases zeroFlips : t i = 0 <;> try omega
      simp [zeroFlips,show m=0 by omega,odd] at p
    · have q := parity (i+1) (by omega)
      rw [show L-(i+1) = m by omega] at q
      have ne : t i ≠ t (i+1) := by
        intro eq
        rw [eq,q] at p
        cases odd m <;> simp_all
      have := ih (i+1) (by omega) (by omega)
      have := h.2 i (by omega)
      omega

theorem track_total (h : Track k L (goal k L) t) : tri L ≤ total t L := by
  suffices ∀ i, i ≤ L → tri L ≤ total t i + tri (L-i) by simpa [tri] using this L (by omega)
  intro i
  induction i with
  | zero => simp [total]
  | succ i ih =>
    intro hi
    have b := ih (by omega)
    rw [show L-i = L-(i+1)+1 by omega, tri] at b
    have := h.lower i (by omega)
    rw [total]; omega
end StripsPilot.Full
