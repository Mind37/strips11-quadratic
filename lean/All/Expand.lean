import All.Lower
namespace StripsPilot.Full.All
theorem expandWord {k L r n x : Nat} {s : Hub} {t : F} (shape : Shape L t) (hk : 0 < k) (w : Walk s r n x) (hr : r ≤ t 0) :
    Within (Allowed k L) (pack k s (trackWord (slice t r))) (n+(k-1)*x+total (slice t r) L) := by
  induction w with
  | beginAt =>
    have eq : pack k start (trackWord (slice t 0)) = fun _ => false := by
      funext j; unfold pack; (repeat' split) <;> rfl
    rw [eq]; exact ⟨0,Path.init,by omega⟩
  | @observe s r n x _ hg ih =>
    exact observeTrack hk shape (by omega) hg (ih (by omega))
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
        rw [show n+1+((k-1)*x+(k-1))+total (slice t r) L = n+(k-1)*x+total (slice t r) L+k by omega]
        exact h
    · have dx : flipX s (a.apply s) = 0 := by
        have ne : (5 : Bit) ≠ a.write := fun e => hw (by rw [← e]; rfl)
        simp [flipX,Action.apply,ne]
      rw [dx,Nat.add_zero x]
      rw [show n+1+(k-1)*x+total (slice t r) L = n+(k-1)*x+total (slice t r) L+1 by omega]
      exact lift_hub hk a ha hw en prev

variable {k L n : Nat} {s : S}
theorem partialUp {p : Nat} (hp : p ≤ k) (w : Within (Allowed k L) s n) (e : s 4 = true) :
    Within (Allowed k L) (fill s 5 p true) (n+p) := by
  apply forward w
  intro i hi
  refine ⟨_,Allowed.up i (by omega),rfl,rfl,?_⟩
  change fill s 5 i true (4+i) = true
  cases i with
  | zero => simpa using e
  | succ i => unfold fill; rw [if_pos (by omega)]

theorem partialDown (w : Within (Allowed k L) s n) (e : s (5+k) = false) :
    ∀ m, m ≤ k → Within (Allowed k L) (fill s (5+(k-m)) m false) (n+m) := by
  intro m
  induction m with
  | zero => intro; simpa using w
  | succ m ih =>
    intro hm
    let i := k-(m+1)
    have eq : 5+(k-m) = 6+i := by unfold i; omega
    have prev := ih (by omega)
    rw [eq] at prev
    have en : fill s (6+i) m false (6+i) = false := by
      unfold fill; split
      · rfl
      · rw [show 6+i = 5+k by omega]; exact e
    have q := prev.move _ (Allowed.down i (by unfold i; omega)) en
    have last : put (fill s (6+i) m false) (5+i) false = fill s (5+i) (m+1) false := by
      funext j; unfold put fill; (repeat' split) <;> first | omega | rfl
    rw [last] at q
    exact q

end StripsPilot.Full.All
