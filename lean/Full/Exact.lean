import Full.Lift
import Full.Lower
namespace StripsPilot.Full
variable {k L n r x : Nat} {s : Hub}

/-- The first r observations write prefixes of lengths L, L-1, ..., L-r+1. -/
def spent (L r : Nat) := tri L - tri (L-r)
theorem tri_mono {i j : Nat} (le : i ≤ j) : tri i ≤ tri j := by
  induction le with
  | refl => omega
  | step _ ih => rw [tri]; omega

theorem spent_next (h : r < L) : spent L (r+1) = spent L r + (L-r) := by
  have a := tri_mono (show L-r ≤ L by omega)
  have e : tri (L-r) = tri (L-(r+1))+(L-r) := by
    conv => lhs; rw [show L-r = L-(r+1)+1 by omega, tri]
    omega
  unfold spent; omega

/-- Realize controller observations by track actions and each change of
    the representative by k single-copy changes. Redundant writes may be skipped. -/
theorem expand (hk : 0 < k) (w : Walk s r n x) (hr : r ≤ L) :
    Within (Allowed k L) (pack k s (word L r)) (n+(k-1)*x+spent L r) := by
  induction w with
  | beginAt =>
    have eq : pack k start (word L 0) = fun _ => false := by
      funext j; unfold pack; (repeat' split) <;> rfl
    rw [eq]; exact ⟨0,Path.init,by omega⟩
  | @observe s r n x _ hg ih =>
    have q := lift_obs hk (show r < L by omega) hg (ih (by omega))
    rw [spent_next (show r < L by omega), ← Nat.add_assoc]; exact q
  | @step s r n x _ a ha en ih =>
    have prev := ih hr
    by_cases hw : a.write.val = 5
    · have eq : a.write = 5 := Fin.ext hw
      by_cases e : s 5 = a.value
      · have st : a.apply s = s := by
          funext j; simp only [Action.apply,eq]; split <;> grind
        rw [st]
        obtain ⟨m,p,h⟩ := prev
        exact ⟨m,p,by simp [flipX]; omega⟩
      · have dx : flipX s (a.apply s) = 1 := by simp [flipX,Action.apply,eq,e]
        rw [dx,Nat.mul_add,Nat.mul_one]
        have h := lift_inner hk a ha hw en prev
        rw [show n+1+((k-1)*x+(k-1))+spent L r = n+(k-1)*x+spent L r+k by omega]
        exact h
    · have dx : flipX s (a.apply s) = 0 := by
        have ne : (5 : Bit) ≠ a.write := fun e => hw (by rw [← e]; rfl)
        simp [flipX,Action.apply,ne]
      rw [dx,Nat.add_zero x]
      rw [show n+1+(k-1)*x+spent L r = n+(k-1)*x+spent L r+1 by omega]
      exact lift_hub hk a ha hw en prev

theorem designated_exact (hk : 0 < k) (hl : 0 < L) :
    Shortest (Allowed k L) (goal k L) (dist k L) := by
  have reach := expand hk (attain L) (Nat.le_refl L)
  have eq : (18*L+29)+(k-1)*(4*L+7)+spent L L = dist k L := by
    obtain ⟨u,rfl⟩ : ∃ u, k = u+1 := ⟨k-1,by omega⟩
    simp [spent,tri,dist]; grind
  rw [eq] at reach
  obtain ⟨m,p,h⟩ := reach
  have e := Nat.le_antisymm h (lower hk hl p)
  exact ⟨e ▸ p,fun _ q => lower hk hl q⟩

theorem family (hk : 0 < k) (hl : 0 < L) : Example (L+k+6) (dist k L) :=
  ⟨Allowed k L, goal k L, bounded hk, goal_tail k L, designated_exact hk hl⟩
end StripsPilot.Full
