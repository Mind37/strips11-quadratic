import All.Lists

/-! Theorem 1 of the paper, with finite addresses and literal action lists.
See also All/Goal.lean for the individual counts in Corollary 15. -/
namespace StripsPilot.Full.All

def Distance {n : Nat} (T : Task n) (y : Assignment n) (d : Nat) :=
  (∃ l, Exec T (fun _ => false) l y ∧ l.length = d) ∧
  ∀ p, Exec T (fun _ => false) p y → d ≤ p.length

theorem farthest (k L : Nat) (hk : 0 < k) (hl : 0 < L) :
    Distance (system k L hk) (view (L+k+6) (goal k L)) (dist k L) ∧
    ∀ y, accessible (system k L hk) y →
      ∃ d, Distance (system k L hk) y d ∧ d ≤ dist k L ∧
        (d = dist k L ↔ y = view (L+k+6) (goal k L)) := by
  have q := uniqueFarthest hk hl
  refine ⟨transfer (bounded hk) (goal_tail k L) q.1,?_⟩
  rintro y ⟨l,b⟩
  obtain ⟨u,c,e,_⟩ := measured hk b
  subst y
  obtain ⟨f,_,opt,_⟩ := simultaneous hk (forget hk c)
  have a := q.2 _ _ opt
  refine ⟨_,?_,a.1,a.2.trans ⟨fun eq => congrArg _ eq,
    viewInj hk ⟨_,opt.1⟩ ⟨_,q.1.1⟩⟩⟩
  obtain ⟨p,h,d⟩ := path_list (bounded hk) (goal k L) opt.1
  refine ⟨⟨p,h,d⟩,fun z hz => ?_⟩
  obtain ⟨v,g,ev,le⟩ := measured hk hz
  have eq := viewInj hk ⟨_,opt.1⟩ ⟨_,forget hk g⟩ ev
  subst v
  exact Nat.le_trans (opt.2 _ (forget hk g)) le

/-- The three conclusions together, for the very same finite task. -/
theorem main (k L : Nat) (hk : 0 < k) (hl : 0 < L) :
    let T := system k L hk
    Count (accessible T) ((35+10*k)*2^L) ∧
    Distance T T.goal (dist k L) ∧
    ∀ y, accessible T y →
      ∃ l, Exec T (fun _ => false) l y ∧ Distance T y l.length ∧
        l.length ≤ dist k L ∧ (l.length = dist k L ↔ y = T.goal) ∧
        l.length = total (flips l) (L+k+6) ∧
        ∀ p, Exec T (fun _ => false) p y →
          (∀ j, j < L+k+6 → flips l j ≤ flips p j) ∧
          (l.length = p.length → ∀ j, j < L+k+6 → flips l j = flips p j) := by
  have f := farthest k L hk hl
  refine ⟨reachableCount k L hk,f.1,fun y hy => ?_⟩
  obtain ⟨d,⟨⟨p,a,e⟩,minD⟩,le,iffD⟩ := f.2 y hy
  obtain ⟨l,b,h,low⟩ := allStates k L hk y hy
  have eq := Nat.le_antisymm (Nat.le_trans (low p a).1 (Nat.le_of_eq e)) (minD l b)
  exact ⟨l,b,⟨⟨l,b,rfl⟩,fun u hu => (low u hu).1⟩,eq ▸ le,
    by rw [eq]; exact iffD,h,fun u hu => (low u hu).2⟩
end StripsPilot.Full.All
