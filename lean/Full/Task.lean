import StripsPilot
namespace StripsPilot.Full

/-- Addresses below n are the Boolean variables. A bounded action set cannot
    read or modify the unused tail of the array. -/
abbrev S := State Nat
abbrev A := Action Nat
def Bounded (n : Nat) (P : A → Prop) :=
  ∀ a, P a → a.read < n ∧ a.write < n ∧ a.read ≠ a.write

def put (s : S) (i : Nat) (b : Bool) : S := fun j => if j = i then b else s j

inductive Path (P : A → Prop) : S → Nat → Prop where
  | init : Path P (fun _ => false) 0
  | step {s n} (p : Path P s n) (a : A) (ha : P a)
      (en : s a.read = a.needs) (chg : s a.write ≠ a.value) :
      Path P (put s a.write a.value) (n+1)

def Shortest (P : A → Prop) (g : S) (d : Nat) :=
  Path P g d ∧ ∀ n, Path P g n → d ≤ n

def Example (n d : Nat) := ∃ P g, Bounded n P ∧ (∀ i, n ≤ i → g i = false) ∧ Shortest P g d

def odd (i : Nat) := i % 2 == 1
@[simp] theorem odd_next (i : Nat) : odd (i+1) = !odd i := by
  unfold odd
  by_cases h : i%2 = 1
  · simp [h, show (i+1)%2 = 0 by omega]
  · simp [show i%2 = 0 by omega, show (i+1)%2 = 1 by omega]

/-- Zero-based layout: h0..h4, x[0]..x[k-1], z, c[0]..c[L-1]. -/
def addr (k i : Nat) (v : Bit) : Nat :=
  if v.val = 6 then 5+k else if v.val = 5 then 5+i else v.val

def proj (k i : Nat) (s : S) : Hub := fun v => s (addr k i v)
/-- An outer action that reads the representative positively needs the
    last copy on. A negative test needs the first copy off. -/
def outer (k : Nat) (a : Action Bit) : A :=
  ⟨addr k (if a.needs then k-1 else 0) a.read, a.needs, addr k 0 a.write, a.value⟩
def emit (k : Nat) (p : Bool) : A :=
  ⟨if p then 3 else 0, !p, 6+k, !p⟩

inductive Allowed (k L : Nat) : A → Prop where
  | hub (a : Action Bit) (ha : a ∈ actions) (hw : a.write.val ≠ 5) : Allowed k L (outer k a)
  | up (i : Nat) (hi : i < k) : Allowed k L ⟨4+i,true,5+i,true⟩
  | down (i : Nat) (hi : i < k) : Allowed k L ⟨6+i,false,5+i,false⟩
  | write (p : Bool) (hl : 0 < L) : Allowed k L (emit k p)
  | copy (i : Nat) (b : Bool) (hi : i+1 < L) : Allowed k L ⟨6+k+i,b,6+k+(i+1),b⟩

theorem addr_inj {k i : Nat} (hi : i < k) (a b : Bit) :
    addr k i a = addr k i b ↔ a = b := by
  rw [Fin.ext_iff]; simp only [addr]; (repeat' split) <;> omega

theorem same {v : Bit} (h : v.val ≠ 5) (k i j : Nat) : addr k i v = addr k j v := by
  simp [addr,h]

theorem bounded {k L : Nat} (hk : 0 < k) : Bounded (L+k+6) (Allowed k L) := by
  intro a ha
  cases ha with
  | hub a ha hw =>
    have h := wellFormed a ha
    have hn := mt Fin.ext h
    simp only [outer, addr]; (repeat' split) <;> omega
  | write p hl => simp only [emit]; (repeat' split) <;> omega
  | _ => simp only; omega

def pack (k : Nat) (s : Hub) (w : Nat → Bool) : S := fun j =>
  if h : j < 5 then s ⟨j, by omega⟩ else
  if j < 5+k then s 5 else if j = 5+k then s 6 else w (j-(6+k))

@[simp] theorem pack_at {k i : Nat} (hi : i < k) (s : Hub) (w : S) (v : Bit) :
    pack k s w (addr k i v) = s v := by
  unfold pack addr
  (repeat' split) <;> first | omega | (congr 1 <;> apply Fin.ext <;> omega)

@[simp] theorem pack_track (k : Nat) (s : Hub) (w : S) (i : Nat) :
    pack k s w (6+k+i) = w i := by
  simp [pack,show ¬6+k+i < 5 by omega, show ¬6+k+i < 5+k by omega,
    show 6+k+i ≠ 5+k by omega]

/-- After r prefix writes, track cell i was written min(r,L-i) times. -/
def word (L r : Nat) : S := fun i => odd (min r (L-i))
def goal (k L : Nat) := pack k (target (odd L)) (word L L)
theorem goal_tail (k L i : Nat) (h : L+k+6 ≤ i) : goal k L i = false := by
  obtain ⟨j,rfl⟩ : ∃ j, i = 6+k+j := ⟨i-(6+k),by omega⟩
  rw [goal, pack_track]; simp [word,show L-j=0 by omega,odd]

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + (n+1)

theorem tri_mul (n : Nat) : 2 * tri n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tri]; grind

def dist (k L : Nat) := tri L + (14+4*k)*L + 22+7*k
end StripsPilot.Full
