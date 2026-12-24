import Full.Task
namespace StripsPilot.Full
variable {k L n : Nat} {s : S}

def Within (P : A → Prop) (s : S) (n : Nat) := ∃ m, Path P s m ∧ m ≤ n

theorem Within.move {P : A → Prop} (p : Within P s n) (a : A) (ha : P a)
    (en : s a.read = a.needs) : Within P (put s a.write a.value) (n+1) := by
  obtain ⟨m,q,h⟩ := p
  by_cases e : s a.write = a.value
  · have eq : put s a.write a.value = s := by
      funext j; unfold put; split <;> grind
    rw [eq]; exact ⟨m,q,by omega⟩
  · exact ⟨m+1,q.step a ha en e,by omega⟩

def fill (s : S) (l m : Nat) (b : Bool) : S := fun i =>
  if l ≤ i ∧ i < l+m then b else s i

@[simp] theorem fill_zero (s : S) (l : Nat) (b : Bool) : fill s l 0 b = s := by
  funext i; unfold fill; split <;> first | omega | rfl

theorem grow (s : S) (l m : Nat) (b : Bool) :
    put (fill s l m b) (l+m) b = fill s l (m+1) b := by
  funext i; unfold put fill; (repeat' split) <;> first | omega | rfl

theorem forward {P : A → Prop} (w : Within P s n) (l m : Nat) (b : Bool)
    (rules : ∀ i, i < m → ∃ a, P a ∧ a.write = l+i ∧ a.value = b ∧
      fill s l i b a.read = a.needs) :
    Within P (fill s l m b) (n+m) := by
  induction m with
  | zero => simpa using w
  | succ m ih =>
    obtain ⟨a,h,v,t,en⟩ := rules m (by omega)
    have q := (ih (fun i hi => rules i (by omega))).move a h en
    rw [v,t,grow] at q
    exact q

theorem up_sweep (w : Within (Allowed k L) s n) (e : s 4 = true) :
    Within (Allowed k L) (fill s 5 k true) (n+k) := by
  apply forward w
  intro i hi
  refine ⟨_,Allowed.up i hi,rfl,rfl,?_⟩
  change fill s 5 i true (4+i) = true
  cases i with
  | zero => simpa using e
  | succ i => unfold fill; rw [if_pos (by omega)]

theorem down_sweep (w : Within (Allowed k L) s n) (e : s (5+k) = false) :
    Within (Allowed k L) (fill s 5 k false) (n+k) := by
  suffices ∀ m, m ≤ k → Within (Allowed k L) (fill s (5+(k-m)) m false) (n+m) by
    simpa using this k (by omega)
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

theorem write_sweep {r : Nat} (w : Within (Allowed k L) s n) (hr : r < L)
    (en : s (emit k (odd r)).read = (emit k (odd r)).needs) :
    Within (Allowed k L) (fill s (6+k) (L-r) (!odd r)) (n+(L-r)) := by
  apply forward w
  intro i hi
  cases i with
  | zero =>
    refine ⟨_,Allowed.write (odd r) (by omega),rfl,rfl,?_⟩
    rw [fill_zero]; exact en
  | succ i =>
    refine ⟨_,Allowed.copy i (!odd r) (by omega),rfl,rfl,?_⟩
    change fill s (6+k) (i+1) (!odd r) (6+k+i) = _
    unfold fill; rw [if_pos (by omega)]
end StripsPilot.Full
