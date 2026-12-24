import All.Goal
namespace StripsPilot.Full.All
variable {k L n : Nat}

/-- Replay a finite plan. Enabled writes of an already-held value cost
one action but contribute zero actual flips. -/
def replay (u : Assignment n) (f : F) : List (Op n) → F
  | [] => f
  | a :: l => replay (a.apply u)
      (if u a.write = a.value then f else bump f a.write.val) l

def flips (l : List (Op n)) := replay (fun _ => false) (fun _ => 0) l

theorem replaySnoc {T : Task n} {u v l} (h : Exec T u l v) (a : Op n) (f : F)
    (chg : v a.write ≠ a.value) :
    replay u f (l++[a]) = bump (replay u f l) a.write.val := by
  induction h generalizing f with
  | done => simp [replay,chg]
  | cons b _ _ _ ih => simp only [List.cons_append,replay]; exact ih _ chg

theorem witnessList (hk : 0 < k) {u f} (p : Counted k L u f) :
    ∃ l, Exec (system k L hk) (fun _ => false) l (view (L+k+6) u) ∧
      flips l = f ∧ l.length = total f (L+k+6) := by
  induction p with
  | init =>
    refine ⟨[],.done _,rfl,?_⟩
    generalize L+k+6 = j
    change 0 = _; induction j <;> simp [total] <;> assumption
  | @step s f p a ha en ch ih =>
    obtain ⟨l,q,e,d⟩ := ih
    have b := bounded hk a ha
    let op : Op (L+k+6) := ⟨⟨a.read,b.1⟩,a.needs,⟨a.write,b.2.1⟩,a.value⟩
    have r := q.snoc op ((op_iff (bounded hk) op).mpr ha) en
    rw [← view_put] at r
    refine ⟨_,r,?_,?_⟩
    · unfold flips at *
      rw [replaySnoc q op _ ch,e]
    · simp [d,total_bump,op,b.2.1]

theorem fromList (hk : 0 < k) {x y l} (p : Exec (system k L hk) x l y)
    {u f} (h : Counted k L u f) (e : x = view (L+k+6) u) :
    ∃ w, Counted k L w (replay x f l) ∧ y = view (L+k+6) w ∧
      total (replay x f l) (L+k+6) ≤ total f (L+k+6) + l.length := by
  induction p generalizing u f with
  | done => exact ⟨u,h,e,Nat.le_refl _⟩
  | @cons x y l a ha en p ih =>
    rw [replay]
    have ha' : Allowed k L (widen a) := (op_iff (bounded hk) a).mp ha
    split
    · next eq =>
      have id : a.apply x = x := by funext i; unfold Action.apply; split <;> grind
      obtain ⟨w,c,b,d⟩ := ih h (id.trans e)
      exact ⟨w,c,b,by rw [List.length_cons]; omega⟩
    · next ne =>
      rw [e] at en ne
      have c := h.step (widen a) ha' en ne
      obtain ⟨w,g,b,d⟩ := ih c (by rw [e]; exact (view_put a u).symm)
      refine ⟨w,g,b,?_⟩
      rw [total_bump,if_pos (bounded hk _ ha').2.1] at d
      rw [List.length_cons]; exact Nat.le_trans d (by omega)

theorem measured (hk : 0 < k) {y l} (p : Exec (system k L hk) (fun _ => false) l y) :
    ∃ u, Counted k L u (flips l) ∧ y = view (L+k+6) u ∧ total (flips l) (L+k+6) ≤ l.length := by
  have z (j : Nat) : total (fun _ => 0) j = 0 := by induction j <;> simp_all [total]
  simpa only [z,Nat.zero_add,flips] using fromList hk p .init rfl

/-- Finite semantics. The same plan minimizes every flip count and its
length equals their sum. This includes all reachable complete assignments. -/
theorem allStates (k L : Nat) (hk : 0 < k) (y : Assignment (L+k+6))
    (hy : accessible (system k L hk) y) :
    ∃ l, Exec (system k L hk) (fun _ => false) l y ∧
      l.length = total (flips l) (L+k+6) ∧
      ∀ p, Exec (system k L hk) (fun _ => false) p y →
        l.length ≤ p.length ∧ (∀ j, j < L+k+6 → flips l j ≤ flips p j) ∧
        (l.length = p.length → ∀ j, j < L+k+6 → flips l j = flips p j) := by
  obtain ⟨a,r⟩ := hy
  obtain ⟨u,c,e,_⟩ := measured hk r
  obtain ⟨f,q,_,mins,_⟩ := simultaneous hk (forget hk c)
  obtain ⟨l,b,h,d⟩ := witnessList hk q
  subst y
  refine ⟨l,b,by rw [h,d],fun p hp => ?_⟩
  obtain ⟨v,g,bv,le⟩ := measured hk hp
  have eq := viewInj hk ⟨_,forget hk c⟩ ⟨_,forget hk g⟩ bv
  subst v
  have low (j : Nat) (hj : j<L+k+6) := (mins j hj).2 _ g
  have bounds := totals low
  rw [h,d]
  exact ⟨by omega,low,fun _ => bounds.2 (by omega)⟩
end StripsPilot.Full.All
