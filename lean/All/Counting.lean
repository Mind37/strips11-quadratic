import All.Optimal
namespace StripsPilot.Full.All
variable {α β γ : Type} {P : α → Prop} {Q : β → Prop} {n m : Nat}
/-- An exact count is an exhaustive, duplicate-free list. -/
def Count (P : α → Prop) (n : Nat) :=
  ∃ l : List α, l.Nodup ∧ l.length = n ∧ ∀ a, a ∈ l ↔ P a

theorem Count.iff (a : Count P n) {R : α → Prop} (e : ∀ x, P x ↔ R x) :
    Count R n := by
  obtain ⟨l,h,b,c⟩ := a
  exact ⟨l,h,b,fun x => (c x).trans (e x)⟩

theorem Count.add (a : Count P n) {R : α → Prop} (b : Count R m)
    (d : ∀ x, P x → R x → False) : Count (fun x => P x ∨ R x) (n+m) := by
  obtain ⟨l,h,r,e⟩ := a
  obtain ⟨j,u,s,f⟩ := b
  refine ⟨l++j,List.nodup_append.mpr ⟨h,u,?_⟩,by simp [r,s],by simp [e,f]⟩
  rintro x hx y hy rfl
  exact d x ((e x).mp hx) ((f x).mp hy)

theorem Count.map (a : Count P n) (f : α → β)
    (inj : ∀ x y, P x → P y → f x = f y → x = y) :
    Count (fun u => ∃ x, P x ∧ f x = u) n := by
  obtain ⟨l,h,r,e⟩ := a
  refine ⟨l.map f,?_,by simp [r],by simp [e]⟩
  suffices ∀ j : List α, j.Nodup → (∀ x ∈ j, P x) → (j.map f).Nodup from
    this l h (fun x => (e x).mp)
  intro j
  induction j with
  | nil => simp
  | cons x j ih =>
    intro q z
    obtain ⟨ne,v⟩ := List.nodup_cons.mp q
    have a : ∀ y ∈ j, P y := fun y hy => z y (by simp [hy])
    refine List.nodup_cons.mpr ⟨?_,ih v a⟩
    intro hx
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hx
    exact ne (inj y x (a y hy) (z x (by simp)) eq ▸ hy)

theorem Count.mul (a : Count P n) (b : Count Q m) :
    Count (fun x : α × β => P x.1 ∧ Q x.2) (n*m) := by
  obtain ⟨l,h,r,e⟩ := a
  subst n
  simp only [← e]
  clear e
  induction l with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons x l ih =>
    obtain ⟨ne,v⟩ := List.nodup_cons.mp h
    have d := b.map (fun y => (x,y)) (by simp)
    rw [List.length_cons,Nat.succ_mul]
    apply ((ih v).add d ?_).iff
    · rintro ⟨u,w⟩; simp; grind
    · rintro ⟨u,w⟩ h ⟨y,_,eq⟩; simp_all

def prepend (b : Bool) (w : S) : S
  | 0 => b
  | j+1 => w j

theorem words (L : Nat) : Count (Tail L) (2^L) := by
  induction L with
  | zero =>
    refine ⟨[fun _ => false],by simp,rfl,fun w => ?_⟩
    simp only [List.mem_singleton]
    exact ⟨fun e i _ => congrFun e i,fun h => funext (fun i => h i (by omega))⟩
  | succ L ih =>
    have b : Count (fun _ : Bool => True) 2 :=
      ⟨[false,true],by decide,rfl,by intro u; cases u <;> simp⟩
    rw [Nat.pow_succ]
    apply ((ih.mul b).map (fun p => prepend p.2 p.1) ?_).iff
    · intro w
      constructor
      · rintro ⟨⟨u,c⟩,⟨h,_⟩,rfl⟩ (_|i) hi
        · omega
        · exact h i (by omega)
      · intro h
        exact ⟨(fun i => w (i+1),w 0),⟨fun i hi => h _ (by omega),trivial⟩,
          by funext j; cases j <;> rfl⟩
    · rintro ⟨u,c⟩ ⟨w,d⟩ _ _ e
      exact Prod.ext (funext fun i => congrFun e (i+1)) (congrFun e 0)

-- All 128 assignments in a fixed order. Equality here is extensional.
def hubs : List Hub :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
  [false,true].flatMap fun c => [false,true].flatMap fun d =>
  [false,true].flatMap fun e => [false,true].flatMap fun f =>
  [false,true].map fun g => bits a b c d e f g

def key (s : Hub) := indices.map s
def base (s : Hub) := free s && !s 5
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem keys : (hubs.map key).Nodup := by decide +kernel
theorem full (s : Hub) : s ∈ hubs := by
  have e : exhaustive (fun t => hubs.any (equalHub t)) = true := by decide +kernel
  obtain ⟨t,h,q⟩ := List.any_eq_true.mp (exhaustive_sound e s)
  exact (eqHub q).symm ▸ h

theorem controllers (f : Hub → Bool) (j : Nat) (h : (hubs.filter f).length = j) :
    Count (fun s => f s = true) j := by
  have nd : hubs.Nodup := by
    have z := keys
    unfold List.Nodup at *
    rw [List.pairwise_map] at z
    exact z.imp (fun {a b} ne eq => ne (congrArg key eq))
  exact ⟨_,List.Pairwise.filter f nd,h,by simp [full]⟩

theorem codes (k : Nat) (hk : 0 < k) :
    Count (fun y : Hub × Nat => Code k y.1 y.2) (35+10*k) := by
  have a := (controllers valid 45 (by decide +kernel)).map (fun s => (s,0)) (by simp)
  have b := controllers base 10 (by decide +kernel)
  have c : Count (fun i => i < k-1) (k-1) :=
    ⟨List.range _,List.nodup_range,List.length_range,fun i => List.mem_range⟩
  have d := (b.mul c).map (fun y => (y.1,y.2+1)) (by rintro ⟨s,i⟩ ⟨t,j⟩; simp)
  rw [show 35+10*k=45+10*(k-1) by omega]
  apply (a.add d ?_).iff
  · rintro ⟨s,(_|p)⟩ <;> simp [Code,base,free,hk] <;> grind
  · rintro _ ⟨s,_,rfl⟩ ⟨⟨t,i⟩,_,e⟩; simp at e
end StripsPilot.Full.All
