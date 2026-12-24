import Full.Task
namespace StripsPilot.Full

/-- Ones form an initial interval, including the two boundaries. -/
def Ordered (k : Nat) (s : S) :=
  ∀ i j, 4 ≤ i → i ≤ j → j ≤ 5+k → s j = true → s i = true

variable {k L i j n : Nat} {s : S}

theorem Ordered.off (o : Ordered k s) (a b : Nat)
    (lo : 4 ≤ a) (h : a ≤ b) (hi : b ≤ 5+k) (e : s a = false) : s b = false := by
  cases t : s b with
  | false => rfl
  | true => have := o a b lo h hi t; simp_all

theorem Ordered.upd (o : Ordered k s) {v : Nat} {b : Bool}
    (left : 4 < v → v ≤ 5+k → b = true → s (v-1) = true)
    (right : 4 ≤ v → v < 5+k → b = false → s (v+1) = false) :
    Ordered k (put s v b) := by
  intro i j hi hij hj e
  unfold put at *
  split at e <;> split
  · exact e
  · exact o i (v-1) hi (by omega) (by omega) (left (by omega) (by omega) e)
  · cases b with
    | true => rfl
    | false =>
      have m := o (v+1) j (by omega) (by omega) hj e
      have t := right (by omega) (by omega) rfl
      simp_all
  · exact o i j hi hij hj e

theorem path_order (hk : 0 < k) (p : Path (Allowed k L) s n) : Ordered k s := by
  induction p with
  | init => intro i j _ _ _ h; exact h
  | @step s n _ a ha en _ ih =>
    apply ih.upd
    · cases ha with
      | hub a ha hw =>
        have h : ∀ a ∈ actions, a.write.val = 6 → a.value = true → a.read.val = 5 ∧ a.needs = true := by
          simp [actions] <;> decide
        simp only [outer] at en ⊢
        intro l _ e
        have v : a.write.val = 6 := by unfold addr at l; (repeat' split at l) <;> omega
        obtain ⟨u,w⟩ := h a ha v e
        simp [addr,u,w,v] at en ⊢
        rwa [show 4+k = 5+(k-1) by omega]
      | up i hi => simp only at en ⊢; intros; rw [show 5+i-1 = 4+i by omega]; exact en
      | write p hl => simp [emit] <;> omega
      | _ => simp <;> omega
    · cases ha with
      | hub a ha hw =>
        have h : ∀ a ∈ actions, a.write.val = 4 → a.value = false → a.read.val = 5 ∧ a.needs = false := by
          simp [actions] <;> decide
        simp only [outer] at en ⊢
        intro l r e
        have v : a.write.val = 4 := by unfold addr at l r; (repeat' split at *) <;> omega
        obtain ⟨u,w⟩ := h a ha v e
        simpa [addr,u,w,v] using en
      | down i hi => simp only at en ⊢; intros; rw [show 5+i+1 = 6+i by omega]; exact en
      | write p hl => simp [emit] <;> omega
      | _ => simp <;> omega

theorem outer_enabled (o : Ordered k s) (hi : i < k) (a : Action Bit)
    (en : s (outer k a).read = a.needs) : proj k i s a.read = a.needs := by
  change s (addr k (if a.needs then k-1 else 0) a.read) = a.needs at en
  unfold proj
  by_cases h : a.read.val = 5
  · cases b : a.needs <;> simp [addr,h,b] at en ⊢
    · exact o.off 5 (5+i) (by omega) (by omega) (by omega) en
    · exact o (5+i) (5+(k-1)) (by omega) (by omega) (by omega) en
  · rw [same h k i (if a.needs then k-1 else 0)]; exact en

end StripsPilot.Full
