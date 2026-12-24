import All.Bounds
namespace StripsPilot.Full.All
variable {s t : Hub} {r b m : Nat} {a : Action Bit}
theorem decomp (r : Nat) :
    ∃ b m, b ∈ [0,1,2] ∧ (b=0 → m=0) ∧ r=b+2*m := by
  by_cases h : r=0
  · exact ⟨0,0,by simp,by simp,by omega⟩
  by_cases e : r%2=1
  · exact ⟨1,r/2,by simp,by simp,by omega⟩
  exact ⟨2,(r-1)/2,by simp,by simp,by omega⟩

theorem parity (b m : Nat) : odd (b+2*m) = odd b := by
  unfold odd; rw [show (b+2*m)%2=b%2 by omega]

theorem shift (s : Hub) (v : Bit) (h : b = 0 → m=0) :
    val s (b+2*m) v = val s b v + m*growRate s v := by
  unfold val
  rw [parity, show (b+2*m-1)/2 = (b-1)/2+m by omega]
  simp only [show (b+2*m=0) = (b=0) by apply propext; omega]
  cases e : lookup s with
  | none => simp [growRate,e]
  | some u => simp [Nat.add_mul,Nat.add_assoc]

theorem shiftSum (s : Hub) (h : b=0 → m=0) :
    unit s (b+2*m) = unit s b + m*sum (growRate s) := by
  simp only [unit,sum,shift _ _ h,Nat.mul_add]; omega

theorem eqHub {s t : Hub} (e : equalHub s t = true) : s = t := by
  funext v
  exact beq_iff_eq.mp (List.all_eq_true.mp e v (List.mem_finRange v))

theorem localCheck (hs : valid s = true) :
    (actions.all (edge s) && phases.all fun r =>
    witness s r &&
    indices.all fun v => decide (val s (r-1) v ≤ val s r v ∧
      (0 < r → guardFor (odd (r-1)) s = true → val s r v ≤ val s (r-1) v))) = true := by
  simpa [check,hs] using exhaustive_sound checked s

theorem advance (hs : valid s = true) (ha : a ∈ actions) (en : a.enabled s)
    (ch : s a.write ≠ a.value) (r : Nat) :
    valid (a.apply s) = true ∧ ∀ v, val (a.apply s) r v ≤ val s r v + charge a v := by
  have c := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (localCheck hs)).1 a ha
  simp only [edge,if_pos (And.intro (show s a.read = a.needs from en) ch),
    Bool.and_eq_true_iff] at c
  refine ⟨c.1,fun v => ?_⟩
  obtain ⟨b,m,hb,hm,rfl⟩ := decomp r
  have d := List.all_eq_true.mp c.2 v (List.mem_finRange v)
  rw [Bool.and_eq_true_iff] at d
  have := Nat.mul_le_mul_left m (of_decide_eq_true d.1)
  have := of_decide_eq_true (List.all_eq_true.mp d.2 b hb)
  rw [shift _ _ hm,shift _ _ hm]; omega

theorem next (hs : valid s = true) (r : Nat) (v : Bit) :
    val s r v ≤ val s (r+1) v ∧
    (guardFor (odd r) s = true → val s (r+1) v ≤ val s r v) := by
  obtain ⟨b,m,hb,hm,rfl⟩ := decomp r
  have h : b+1 ∈ phases := by simp [phases] at *; omega
  have c := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (localCheck hs)).2 _ h
  have d := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp c).2 v (List.mem_finRange v))
  simp only [Nat.add_sub_cancel] at d
  rw [parity,show b+2*m+1=b+1+2*m by omega,shift _ _ hm,shift _ _ (by omega : b+1=0 → m=0)]
  exact ⟨Nat.add_le_add_right d.1 _,fun hg => Nat.add_le_add_right (d.2 (by omega) hg) _⟩

theorem mono (hs : valid s = true) {i j : Nat} (h : i ≤ j) (v : Bit) :
    val s i v ≤ val s j v := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (next hs _ v).1

theorem limits (hs : valid s = true) (r : Nat) :
    unit s r ≤ 18*r+29 ∧ val s r 5 ≤ 4*r+7 ∧
    (unit s r = 18*r+29 → s = target (odd r)) := by
  have c := exhaustive_sound capped s
  simp only [cap,hs,Bool.not_true,Bool.false_or,Bool.and_eq_true_iff,decide_eq_true_eq] at c
  obtain ⟨b,m,hb,hm,rfl⟩ := decomp r
  have d := List.all_eq_true.mp c.2 b hb
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,Bool.or_eq_true] at d
  have u := Nat.mul_le_mul_left m c.1.1
  have x := Nat.mul_le_mul_left m c.1.2
  rw [shiftSum _ hm,shift _ _ hm,parity]
  exact ⟨by omega,by omega,fun e => eqHub (d.2.resolve_left (by omega))⟩

theorem mix (h : free s = true) (r : Nat) :
    valid (swap s) = true ∧ (∀ v, v ≠ 5 → val s r v = val (swap s) r v) ∧
    (val s r 5 = val (swap s) r 5 + 1 ∨ val (swap s) r 5 = val s r 5 + 1) := by
  have c := exhaustive_sound mixed s
  simp only [mixOK,h,Bool.not_true,Bool.false_or,Bool.and_eq_true_iff] at c
  obtain ⟨b,m,hb,hm,rfl⟩ := decomp r
  have aux (v : Bit) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp c.2 v (List.mem_finRange v))
  refine ⟨c.1,fun v ne => ?_,?_⟩
  · have d := List.all_eq_true.mp (aux v).2 b hb
    rw [if_neg ne] at d
    rw [shift _ _ hm,shift _ _ hm,of_decide_eq_true d,of_decide_eq_true (aux v).1]
  · have d := List.all_eq_true.mp (aux 5).2 b hb
    rw [if_pos rfl,decide_eq_true_eq] at d
    rw [shift _ _ hm,shift _ _ hm,of_decide_eq_true (aux 5).1]; omega
end StripsPilot.Full.All
