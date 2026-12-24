import Full.Optimize
import Full.Rules
namespace StripsPilot.Full

/-- Ordinary STRIPS task with a finite action list and complete Boolean goal. -/
structure Task (n : Nat) where
  ops : List (Action (Fin n))
  goal : State (Fin n)
  distinct : ∀ a ∈ ops, a.read ≠ a.write

variable {n : Nat}
abbrev Op (n : Nat) := Action (Fin n)
abbrev Assignment (n : Nat) := State (Fin n)

/-- Lists execute from left to right. Enabled actions may write an already-held
    value. This makes the lower bound valid even in that convention. -/
inductive Exec (T : Task n) : Assignment n → List (Op n) → Assignment n → Prop where
  | done (s) : Exec T s [] s
  | cons {s t rest} (a : Op n) (ha : a ∈ T.ops) (e : a.enabled s)
      (tail : Exec T (a.apply s) rest t) : Exec T s (a :: rest) t

def Solves (T : Task n) (plan : List (Op n)) := Exec T (fun _ => false) plan T.goal

/-- Existence at d and a lower bound for all solving lists. -/
def Minimum (T : Task n) (d : Nat) :=
  (∃ plan, Solves T plan ∧ plan.length = d) ∧ ∀ plan, Solves T plan → d ≤ plan.length

theorem Exec.snoc {T : Task n} {s t p} (h : Exec T s p t)
    (a : Op n) (ha : a ∈ T.ops) (en : a.enabled t) :
    Exec T s (p ++ [a]) (a.apply t) := by
  induction h with
  | done => exact .cons a ha en (.done _)
  | cons b hb e _ ih => exact .cons b hb e (ih en)

def allOps (n : Nat) : List (Op n) :=
  (List.finRange n).flatMap fun i =>
  (List.finRange n).flatMap fun j =>
  [true,false].flatMap fun b => [true,false].map fun c => ⟨i,b,j,c⟩

theorem contains (a : Op n) : a ∈ allOps n := by
  obtain ⟨i,b,j,c⟩ := a
  refine List.mem_flatMap.mpr ⟨i,List.mem_finRange i,?_⟩
  refine List.mem_flatMap.mpr ⟨j,List.mem_finRange j,?_⟩
  refine List.mem_flatMap.mpr ⟨b,by cases b <;> simp,?_⟩
  exact List.mem_map.mpr ⟨c,by cases c <;> simp,rfl⟩

def widen (a : Op n) : A := ⟨a.read.val,a.needs,a.write.val,a.value⟩
def view (n : Nat) (s : S) : Assignment n := fun i => s i.val

deriving instance DecidableEq for StripsPilot.Action

instance allowedDec (k L : Nat) : DecidablePred (Allowed k L) := fun a =>
  decidable_of_iff (a ∈ rules k L) (rules_iff k L a)

variable {P : A → Prop} {g : S} [DecidablePred P]
def materialize (bd : Bounded n P) (g : S) : Task n := by
  exact {
    ops := (allOps n).filter (fun a => decide (P (widen a)))
    goal := view n g
    distinct := by
      intro a ha e
      have ne := (bd _ (of_decide_eq_true (List.mem_filter.mp ha).2)).2.2
      exact ne (congrArg Fin.val e) }

theorem op_iff (bd : Bounded n P) (a : Op n) :
    a ∈ (materialize bd g).ops ↔ P (widen a) := by
  simp [materialize, contains]

theorem view_put (a : Op n) (s : S) :
    view n (put s a.write.val a.value) = a.apply (view n s) := by
  funext i; simp [view,put,Action.apply,Fin.ext_iff]

theorem path_list (bd : Bounded n P) (g : S) {s m} (p : Path P s m) :
    ∃ plan, Exec (materialize bd g) (fun _ => false) plan (view n s) ∧ plan.length = m := by
  induction p with
  | init => exact ⟨[],.done _,rfl⟩
  | @step s m _ a ha en chg ih =>
    obtain ⟨l,h,e⟩ := ih
    have b := bd a ha
    let op : Op n := ⟨⟨a.read,b.1⟩,a.needs,⟨a.write,b.2.1⟩,a.value⟩
    have r := h.snoc op ((op_iff bd op).mpr ha) en
    rw [← view_put] at r
    exact ⟨l ++ [op],r,by simp [e]⟩

theorem list_path (bd : Bounded n P) {s t l}
    (p : Exec (materialize bd g) s l t) {u m} (h : Within P u m) (eq : s = view n u) :
    ∃ v, Within P v (m+l.length) ∧ t = view n v := by
  induction p generalizing u m with
  | done => exact ⟨u,h,eq⟩
  | @cons s t rest a ha en _ ih =>
    rw [eq] at en
    have h' := h.move (widen a) ((op_iff bd a).mp ha) en
    obtain ⟨v,r,f⟩ := ih h' (by rw [eq]; exact (view_put a u).symm)
    exact ⟨v,by rw [List.length_cons,show m+(rest.length+1)=m+1+rest.length by omega]; exact r,f⟩

omit [DecidablePred P] in
theorem tail_off (bd : Bounded n P) {s m} (p : Path P s m) (i : Nat) (hi : n ≤ i) :
    s i = false := by
  induction p with
  | init => rfl
  | step _ a ha _ _ ih =>
    have := (bd _ ha).2.1
    rw [put,if_neg (by omega)]; exact ih

theorem transfer {d : Nat} (bd : Bounded n P) (tail : ∀ i, n ≤ i → g i = false)
    (opt : Shortest P g d) : Minimum (materialize bd g) d := by
  constructor
  · exact path_list bd g opt.1
  intro l h
  obtain ⟨v,⟨m,p,le⟩,eq⟩ := list_path bd h
    (u:=fun _ => false) (m:=0) ⟨0,.init,by omega⟩ rfl
  have e : g = v := by
    funext i
    by_cases b : i < n
    · exact congrFun eq ⟨i,b⟩
    · rw [tail i (by omega),tail_off bd p i (by omega)]
  rw [← e] at p
  have := opt.2 m p
  omega
end StripsPilot.Full
