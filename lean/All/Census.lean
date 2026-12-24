import All.Counting
namespace StripsPilot.Full.All
variable {k L p q : Nat} {s b : Hub} {w u : S}

theorem lastProj (h : Code k s p) (w : S) :
    proj k (k-1) (finish k p s w) = s := by
  have a := h.2.1
  rw [projectFinish (by omega) (by omega),if_neg]
  by_cases z : p=0
  · unfold changed; omega
  have e := (h.2.2 (by omega)).2
  simp [changed,left,e]; omega

theorem prefixDiff (h : Code k s p) (w : S) (i : Nat) (hi : i<k) :
    finish k p s w (5+i) ≠ s 5 ↔ i < p := by
  have a := h.2.1
  change proj k i (finish k p s w) 5 ≠ _ ↔ _
  rw [projectFinish hi (by omega)]
  have e : changed k p s i ↔ i<p := by
    by_cases z : p=0
    · unfold changed; omega
    simp [changed,left,(h.2.2 (by omega)).2]
  by_cases d : i<p
  · rw [if_pos (e.mpr d)]; simp [swap,d]
  rw [if_neg (mt e.mp d)]; simp [d]

theorem inject (a : Code k s p) (d : Code k b q) (e : finish k p s w = finish k q b u) :
    s=b ∧ p=q ∧ w=u := by
  have eq := lastProj a w
  rw [e,lastProj d u] at eq
  subst b
  have ap := a.2.1
  have dq := d.2.1
  have z (i : Nat) (hi : i<k) : i<p ↔ i<q := by rw [← prefixDiff a w i hi,e,prefixDiff d u i hi]
  refine ⟨rfl,by have := z p ap; have := z q dq; omega,?_⟩
  funext i; rw [← trackFinish (by omega : p≤k) s w i,e,trackFinish (by omega)]

def Reach (k L : Nat) (u : S) := ∃ n, Path (Allowed k L) u n
theorem census (hk : 0 < k) : Count (Reach k L) ((35+10*k)*2^L) := by
  apply (((codes k hk).mul (words L)).map (fun z => finish k z.1.2 z.1.1 z.2) ?_).iff
  · intro u
    constructor
    · rintro ⟨⟨⟨s,p⟩,w⟩,⟨c,a⟩,rfl⟩
      obtain ⟨b,m,t,h,e⟩ := normal c a
      change Reach k L (finish k p s w)
      rw [e]; exact ⟨_,(exactPrice h).1⟩
    · rintro ⟨n,p⟩
      obtain ⟨s,j,w,c,a,e⟩ := decode hk p
      exact ⟨((s,j),w),⟨c,a⟩,e⟩
  · rintro ⟨⟨s,p⟩,w⟩ ⟨⟨b,q⟩,u⟩ ⟨a,_⟩ ⟨d,_⟩ e
    obtain ⟨rfl,rfl,rfl⟩ := inject a d e
    rfl

def system (k L : Nat) (hk : 0 < k) : Task (L+k+6) :=
  materialize (bounded hk) (goal k L)
def accessible {n : Nat} (T : Task n) (u : Assignment n) :=
  ∃ l, Exec T (fun _ => false) l u

theorem viewInj (hk : 0 < k) (a : Reach k L w) (b : Reach k L u)
    (e : view (L+k+6) w = view (L+k+6) u) : w=u := by
  funext i
  by_cases h : i<L+k+6
  · exact congrFun e ⟨i,h⟩
  rw [pathTail hk a.choose_spec i (by omega),pathTail hk b.choose_spec i (by omega)]

theorem reachableCount (k L : Nat) (hk : 0 < k) :
    Count (accessible (system k L hk)) ((35+10*k)*2^L) := by
  apply ((census (L:=L) hk).map (view (L+k+6)) (fun _ _ => viewInj hk)).iff
  intro x
  constructor
  · rintro ⟨s,⟨n,p⟩,rfl⟩
    obtain ⟨l,h,_⟩ := path_list (bounded hk) (goal k L) p
    exact ⟨l,h⟩
  · rintro ⟨l,h⟩
    obtain ⟨s,⟨n,p,_⟩,e⟩ := list_path (bounded hk) (g:=goal k L) h
      (u:=fun _ => false) (m:=0) ⟨0,.init,by omega⟩ rfl
    exact ⟨s,⟨n,p⟩,e.symm⟩
end StripsPilot.Full.All
