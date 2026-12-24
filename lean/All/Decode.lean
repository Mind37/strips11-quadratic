import All.Recipe
namespace StripsPilot.Full.All
variable {k L p n : Nat} {s : Hub} {w u : S}

/-- Use the last interior variable as representative, and record how many
earlier variables disagree with it. Zero covers both uniform patterns. -/
def Code (k : Nat) (s : Hub) (p : Nat) :=
  valid s = true ∧ p < k ∧ (0 < p → free s = true ∧ s 5 = false)
def Tail (L : Nat) (w : S) := ∀ j, L ≤ j → w j = false

theorem normal (h : Code k s p) (a : Tail L w) :
    ∃ b m t, Recipe k L m b t ∧ finish k p s w = finish k m b (trackWord t) := by
  obtain ⟨t,shape,rfl⟩ := shapeExists w L a
  obtain ⟨v,hp,f⟩ := h
  by_cases z : p = 0
  · exact ⟨s,p,t,⟨shape,v,hp,by omega⟩,rfl⟩
  obtain ⟨e,b⟩ := f (by omega)
  obtain ⟨vs,_,eq|eq⟩ := mix e (t 0)
  · have ee : free (swap s) = true := by
      simp [free] at e
      simp [free,vs,swap,e]
    have inv : swap (swap s) = s := by funext j; simp [swap]; split <;> simp_all
    refine ⟨swap s,k-p,t,⟨shape,vs,by omega,fun _ => ⟨ee,by rw [inv]; exact eq⟩⟩,?_⟩
    apply ext_state (by omega : 0 < k)
    · intro i hi x
      change proj k i (finish k p s (trackWord t)) x = proj k i (finish k (k-p) (swap s) (trackWord t)) x
      rw [projectFinish hi (by omega),projectFinish hi (by omega),inv]
      have c : changed k (k-p) (swap s) i ↔ ¬changed k p s i := by
        simp [changed,left,swap,b]; omega
      by_cases j : changed k p s i <;> simp [c,j]
    · intro i; rw [trackFinish (by omega),trackFinish (by omega)]
  · exact ⟨s,p,t,⟨shape,v,hp,fun _ => ⟨e,eq⟩⟩,rfl⟩

theorem pathTail (hk : 0 < k) (q : Path (Allowed k L) u n) : Tail (L+k+6) u := by
  induction q with
  | init => exact fun _ _ => rfl
  | step _ a ha _ _ ih =>
    intro j hj
    have := (bounded hk a ha).2.1
    rw [put,if_neg (by omega),ih j hj]

theorem splitPoint (_hk : 0 < k) (o : Ordered k u) :
    ∃ p, p ≤ k ∧ ∀ i, i < k → (u (5+i) = true ↔ i < p) := by
  suffices ∀ m, m ≤ k → ∃ p, p ≤ m ∧ ∀ i, i < m → (u (5+i) = true ↔ i < p) from
    this k (Nat.le_refl _)
  intro m
  induction m with
  | zero => exact fun _ => ⟨0,by omega,by intros; omega⟩
  | succ m ih =>
    intro hm
    cases e : u (5+m)
    · obtain ⟨p,b,c⟩ := ih (by omega)
      refine ⟨p,by omega,fun i hi => ?_⟩
      by_cases z : i=m
      · subst i; simp [e]; omega
      exact c i (by omega)
    · exact ⟨m+1,by omega,fun i hi => ⟨fun _ => hi,fun _ =>
        o (5+i) (5+m) (by omega) (by omega) (by omega) e⟩⟩

theorem decode (hk : 0 < k) (q : Path (Allowed k L) u n) :
    ∃ s p w, Code k s p ∧ Tail L w ∧ finish k p s w = u := by
  let s := proj k (k-1) u
  have o := path_order hk q
  obtain ⟨p,hp,cut⟩ := splitPoint hk o
  obtain ⟨f,pf,_⟩ := record hk q
  have vs : valid s = true := (labels (by omega : k-1 < k) pf).2.1
  let j := if p=k then 0 else p
  have hj : j < k := by unfold j; split <;> omega
  have b : s 5 = true ↔ p=k := by
    change u (5+(k-1)) = true ↔ _
    rw [cut _ (by omega)]; omega
  have ex (h : 0 < j) : free s = true ∧ s 5 = false := by
    have a := (cut 0 hk).2 (by unfold j at h; split at h <;> omega)
    have d : s 5 = false := by
      cases g : s 5
      · rfl
      · have := b.mp g; simp [j,this] at h
    have l : s 4 = true := o 4 5 (by omega) (by omega) (by omega) a
    have r : s 6 = false := o.off (5+(k-1)) (5+k) (by omega) (by omega) (by omega) d
    exact ⟨by simp [free,vs,l,r],d⟩
  refine ⟨s,j,fun i => u (6+k+i),⟨vs,hj,ex⟩,fun i hi => pathTail hk q _ (by omega),?_⟩
  apply ext_state hk
  · intro i hi v
    change proj k i (finish k j s (fun i => u (6+k+i))) v = _
    rw [projectFinish hi (by omega)]
    by_cases x : v=5
    · subst v
      change (if changed k j s i then swap s else s) 5 = u (5+i)
      apply Bool.eq_iff_iff.mpr
      rw [cut i hi]
      by_cases e : p=k
      · have z : j = 0 := if_pos e
        have ne : ¬changed k j s i := by unfold changed; omega
        rw [if_neg ne]; exact iff_of_true (b.mpr e) (by omega)
      · have d : s 5 = false := by cases g : s 5 <;> grind
        have z : j = p := if_neg e
        have c : changed k j s i ↔ i < p := by simp [changed,left,d,z]
        by_cases lt : i < p
        · rw [if_pos (c.mpr lt)]; simp [swap,d,lt]
        · rw [if_neg (mt c.mp lt)]; simp [d,lt]
    · have ne : v.val ≠ 5 := fun e => x (Fin.ext e)
      have eq : s v = u (addr k i v) := by unfold s proj; rw [same ne k (k-1) i]
      split <;> simp [swap,x,eq]
  · intro i; rw [trackFinish (by omega)]
end StripsPilot.Full.All
