import Std

/- Independent encoding of the controller part of Table 1 at k = 1.
   Bit order: h0 h1 h2 h3 h4 x z. A guard observation is a track write
   opportunity, not an extra action of the controller. -/
namespace StripsPilot

abbrev State (V : Type) := V → Bool
structure Action (V : Type) where
  read : V
  needs : Bool
  write : V
  value : Bool

def Action.enabled {V : Type} (a : Action V) (s : State V) : Prop :=
  s a.read = a.needs

def Action.apply {V : Type} [DecidableEq V] (a : Action V) (s : State V) : State V :=
  fun i => if i = a.write then a.value else s i

abbrev Bit := Fin 7
abbrev Hub := State Bit

def actions : List (Action Bit) := [
  ⟨2,true,0,false⟩, ⟨1,true,4,true⟩, ⟨2,false,4,true⟩, ⟨4,false,1,false⟩,
  ⟨4,false,2,true⟩, ⟨2,true,3,true⟩, ⟨1,false,0,true⟩, ⟨1,false,3,false⟩,
  ⟨6,true,1,true⟩, ⟨6,true,2,false⟩, ⟨3,true,6,false⟩, ⟨0,false,6,false⟩,
  ⟨4,true,5,true⟩, ⟨5,false,4,false⟩, ⟨5,true,6,true⟩, ⟨6,false,5,false⟩ ]

theorem wellFormed : ∀ a ∈ actions, a.read ≠ a.write := by
  have h : actions.all (fun a => decide (a.read ≠ a.write)) = true := by decide
  exact fun a ha => of_decide_eq_true (List.all_eq_true.mp h a ha)

def bits (a b c d e f g : Bool) : Hub :=
  fun i => match i.val with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => g

def start : Hub := fun _ => false
def target (odd : Bool) := bits (!odd) true true (!odd) true true true

/-- Parity of the number already observed: even requires a plus next. -/
def guardFor (odd : Bool) (s : Hub) : Bool := if odd then !(s 3) else s 0

def flipX (s t : Hub) : Nat := if s 5 = t 5 then 0 else 1

/-- Any interleaving of legal controller actions and alternating observations.
    We even permit redundant writes, charging one action but no flip. -/
inductive Walk : Hub → Nat → Nat → Nat → Prop where
  | beginAt : Walk start 0 0 0
  | step {s r n x} (w : Walk s r n x) (a : Action Bit)
      (ha : a ∈ actions) (en : a.enabled s) :
      Walk (a.apply s) r (n+1) (x + flipX s (a.apply s))
  | observe {s r n x} (w : Walk s r n x) (hg : guardFor (r % 2 == 1) s = true) :
      Walk s (r+1) n x

/-- Enumerate all Boolean assignments without relying on a mask conversion. -/
def both (f : Bool → Bool) := f false && f true
def exhaustive (p : Hub → Bool) :=
  both fun a => both fun b => both fun c => both fun d =>
  both fun e => both fun f => both fun g => p (bits a b c d e f g)

theorem pick {f : Bool → Bool} (h : both f = true) (b : Bool) : f b = true := by
  cases b
  · exact (Bool.and_eq_true _ _ ▸ h : f false = true ∧ f true = true).1
  · exact (Bool.and_eq_true _ _ ▸ h : f false = true ∧ f true = true).2

theorem exhaustive_sound {p : Hub → Bool} (h : exhaustive p = true) (s : Hub) :
    p s = true := by
  have eq : bits (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) = s := by
    funext i
    have hi : ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide
    rcases hi i with h|h|h|h|h|h|h <;> subst i <;> rfl
  have a := pick (pick (pick (pick (pick (pick (pick h (s 0)) (s 1)) (s 2)) (s 3)) (s 4)) (s 5)) (s 6)
  exact eq ▸ a
end StripsPilot
