import All.Expand
namespace StripsPilot.Full.All
variable {k L m i : Nat} {s : Hub} {t : F} {w : S}

def left (k m : Nat) (s : Hub) := if s 5 then k-m else 0
def changed (k m : Nat) (s : Hub) (i : Nat) :=
  left k m s ≤ i ∧ i < left k m s + m
instance (k m : Nat) (s : Hub) (i : Nat) : Decidable (changed k m s i) := by
  unfold changed; infer_instance
def finish (k m : Nat) (s : Hub) (w : S) :=
  fill (pack k s w) (5+left k m s) m (!s 5)
structure Recipe (k L m : Nat) (s : Hub) (t : F) : Prop where
  shape : Shape L t
  validBase : valid s = true
  small : m < k
  extra : 0 < m → free s = true ∧ val (swap s) (t 0) 5 = val s (t 0) 5 + 1

theorem region (hm : m ≤ k) (s : Hub) : left k m s + m ≤ k := by
  unfold left; split <;> omega
theorem projectFinish (hi : i < k) (hm : m ≤ k) (s : Hub) (w : S) :
    proj k i (finish k m s w) = if changed k m s i then swap s else s := by
  funext v
  have := region hm s
  have e : (5+left k m s ≤ addr k i v ∧ addr k i v < 5+left k m s+m) ↔
      (changed k m s i ∧ v = 5) := by
    unfold changed addr; rw [Fin.ext_iff,show (5 : Bit).val=5 by rfl]; (repeat' split) <;> omega
  simp only [proj,finish,fill,e,pack_at hi]
  by_cases j : changed k m s i <;> by_cases d : v = 5 <;> simp [j,d,swap]

@[simp] theorem trackFinish (hm : m ≤ k) (s : Hub) (w : S) (i : Nat) :
    finish k m s w (6+k+i) = w i := by
  have := region hm s
  simp [finish,fill,show ¬6+k+i < 5+left k m s+m by omega]

def price (k L m : Nat) (s : Hub) (t : F) :=
  unit s (t 0) + (k-1)*val s (t 0) 5 + total t L + m

theorem upper (h : Recipe k L m s t) :
    Within (Allowed k L) (finish k m s (trackWord t)) (price k L m s t) := by
  have hk := h.small
  have q := expandWord h.shape (show 0 < k by omega) (attainAll s (t 0) h.validBase) (Nat.le_refl _)
  have e : slice t (t 0) = t := by
    funext i; exact Nat.min_eq_right (decreasing h.shape (Nat.zero_le i))
  rw [e] at q
  by_cases z : m=0
  · simpa [finish,price,z] using q
  have b := (h.extra (by omega)).1
  simp [free] at b
  unfold finish price left
  cases c : s 5
  · simp only [ Bool.false_eq_true, if_false, Nat.add_zero,Bool.not_false]
    exact partialUp (by omega) q ((pack_at (by omega : 0 < k) s _ 4).trans b.1.2)
  · simp only [ if_true,Bool.not_true]
    exact partialDown q ((pack_at (by omega : 0 < k) s _ 6).trans b.2) m (by omega)

-- The vector is in physical address order, including the unused zero tail.
def profile (k m : Nat) (s : Hub) (t : F) : F := fun j =>
  if h : j < 5 then val s (t 0) ⟨j,by omega⟩ else
  if j < 5+k then val s (t 0) 5 + (if changed k m s (j-5) then 1 else 0) else
  if j = 5+k then val s (t 0) 6 else t (j-(6+k))

theorem profAt (hi : i < k) (h : Recipe k L m s t) (v : Bit) :
    profile k m s t (addr k i v) =
    val (proj k i (finish k m s (trackWord t))) (t 0) v := by
  have hk := h.small
  rw [projectFinish hi (by omega)]
  have e : profile k m s t (addr k i v) =
      val s (t 0) v + (if changed k m s i ∧ v = 5 then 1 else 0) := by
    by_cases a : v.val = 6
    · have u : v = 6 := Fin.ext a
      subst v; rw [show addr k i 6=5+k by rfl]; simp [profile,show (6 : Bit) ≠ 5 by decide,show ¬5+k < 5 by omega]
    by_cases b : v.val = 5
    · have u : v = 5 := Fin.ext b
      subst v; rw [show addr k i 5=5+i by rfl]; simp [profile,show ¬5+i < 5 by omega,show 5+i < 5+k by omega]
    have ne : v ≠ 5 := fun e => b (by rw [e]; rfl)
    simp [profile,addr,a,b,ne,show v.val < 5 by omega]
  rw [e]
  by_cases c : changed k m s i
  · have q := h.extra (by unfold changed at c; omega)
    rw [if_pos c]
    by_cases d : v = 5
    · simp [c,d,q.2]
    · simpa [d] using (mix q.1 (t 0)).2.1 v d
  · simp [c]

theorem profileTotal (h : Recipe k L m s t) :
    total (profile k m s t) (L+k+6) = price k L m s t := by
  let f := profile k m s t
  have hk := h.small
  have rg := region (by omega : m ≤ k) s
  have a (j : Nat) (hj : j ≤ k) :
      total f (5+j) = total f 5 + j*val s (t 0) 5 + min (j-left k m s) m := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : f (5+j) = val s (t 0) 5 + (if changed k m s j then 1 else 0) := by
        simp [f,profile,show ¬5+j < 5 by omega,show 5+j < 5+k by omega]
      rw [Nat.add_succ,total,ih (by omega),e,Nat.succ_mul]
      by_cases c : changed k m s j <;> simp only [c,if_true,if_false] <;> unfold changed at c <;> omega
  have b (j : Nat) : total f (6+k+j) = total f (6+k) + total t j := by
    induction j with
    | zero => simp [total]
    | succ j ih =>
      have e : f (6+k+j) = t j := by
        simp [f,profile,show ¬6+k+j < 5 by omega,show ¬6+k+j < 5+k by omega,show 6+k+j ≠ 5+k by omega]
      rw [Nat.add_succ,total,ih,e,total]; omega
  have e : f (5+k) = val s (t 0) 6 := by simp [f,profile,show ¬5+k < 5 by omega]
  have z : total f 5 = val s (t 0) 0 + val s (t 0) 1 + val s (t 0) 2 +
      val s (t 0) 3 + val s (t 0) 4 := by
    change 0 + val s (t 0) 0 + _ + _ + _ + _ = _
    rw [Nat.zero_add]; rfl
  change total f _ = _
  rw [show L+k+6=6+k+L by omega,b,show 6+k=5+k+1 by omega,total,e,a k (by omega),z,
    Nat.min_eq_right (by omega)]
  unfold price unit sum
  have u := Nat.sub_mul k 1 (val s (t 0) 5)
  rw [Nat.one_mul] at u
  have := Nat.mul_le_mul_right (val s (t 0) 5) (show 1 ≤ k by omega)
  rw [Nat.one_mul] at this
  omega
end StripsPilot.Full.All
