import All.Attain
namespace StripsPilot.Full.All
variable {k L n r i : Nat} {s : Hub} {t : F}

-- A minimal track profile drops by either zero or one between neighbours.
structure Shape (L : Nat) (t : F) : Prop where
  tail : ∀ i, L ≤ i → t i = 0
  step : ∀ i, t (i+1) ≤ t i ∧ t i ≤ t (i+1)+1

def trackWord (t : F) : S := fun i => odd (t i)
def slice (t : F) (r : Nat) : F := fun i => min r (t i)
theorem shapeExists (w : S) (L : Nat) (tail : ∀ i, L ≤ i → w i = false) :
    ∃ t, Shape L t ∧ trackWord t = w := by
  induction L generalizing w with
  | zero =>
    refine ⟨fun _ => 0,⟨fun _ _ => rfl,fun _ => by simp⟩,?_⟩
    funext i; rw [tail i (by omega)]; rfl
  | succ L ih =>
    obtain ⟨u,h,e⟩ := ih (fun i => w (i+1)) (fun i hi => tail _ (by omega))
    let a := if odd (u 0) = w 0 then u 0 else u 0+1
    let t : F := fun i => match i with | 0 => a | j+1 => u j
    refine ⟨t,⟨?_,?_⟩,?_⟩
    · rintro (_|i) hi
      · omega
      · exact h.tail i (by omega)
    · rintro (_|i)
      · change u 0 ≤ a ∧ a ≤ u 0+1
        unfold a; split <;> omega
      · exact h.step i
    · funext i; cases i with
      | zero =>
        change odd a = w 0
        unfold a; split
        · assumption
        · rw [odd_next]; cases j : odd (u 0) <;> cases f : w 0 <;> simp_all
      | succ i => exact congrFun e i

theorem decreasing (h : Shape L t) {i j : Nat} (le : i ≤ j) : t j ≤ t i := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (h.step _).1 ih

theorem minimumTrack (h : Shape L t) (u : F) (j : Nat)
    (p : ∀ i, i < L → odd (t i) = odd (u i))
    (d : ∀ i, i+1 < L → u (i+1) ≤ u i) : t j ≤ u j := by
  suffices ∀ m i, L ≤ i+m → t i ≤ u i from this L j (by omega)
  intro m
  induction m with
  | zero => intro i hi; rw [h.tail i (by omega)]; omega
  | succ m ih =>
    intro i hi
    by_cases e : L ≤ i
    · rw [h.tail i e]; omega
    have le : t (i+1) ≤ u i := by
      by_cases a : L ≤ i+1
      · rw [h.tail _ a]; omega
      exact Nat.le_trans (ih (i+1) (by omega)) (d i (by omega))
    have b := h.step i
    have q := p i (by omega)
    apply Classical.byContradiction; intro bad
    rw [show t i = u i+1 by omega,odd_next] at q
    cases a : odd (u i) <;> simp [a] at q

theorem shapeBound (h : Shape L t) (j : Nat) : t j ≤ L-j := by
  suffices ∀ m i, L ≤ i+m → t i ≤ m from this _ j (by omega)
  intro m
  induction m with
  | zero => intro i hi; rw [h.tail i (by omega)]; omega
  | succ m ih =>
    intro i hi
    have := ih (i+1) (by omega)
    have := h.step i
    omega

theorem cut (h : Shape L t) (hr : r < t 0) :
    ∃ m, 0 < m ∧ m ≤ L ∧ ∀ i, i < m ↔ r < t i := by
  have aux : ∀ n, t n ≤ r → ∃ m, m ≤ n ∧ ∀ i, i < m ↔ r < t i := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn
      by_cases e : t n ≤ r
      · obtain ⟨m,u,v⟩ := ih e; exact ⟨m,by omega,v⟩
      refine ⟨n+1,by omega,fun i => ⟨?_,?_⟩⟩
      · intro hi; have := decreasing h (show i ≤ n by omega); omega
      · intro hi
        apply Classical.byContradiction; intro bad
        have := decreasing h (show n+1 ≤ i by omega)
        omega
  obtain ⟨m,a,b⟩ := aux L (by rw [h.tail L (by omega)]; omega)
  exact ⟨m,(b 0).mpr hr,a,b⟩

theorem observeTrack (hk : 0 < k) (h : Shape L t) (hr : r < t 0)
    (hg : guardFor (odd r) s = true)
    (w : Within (Allowed k L) (pack k s (trackWord (slice t r))) (n+total (slice t r) L)) :
    Within (Allowed k L) (pack k s (trackWord (slice t (r+1)))) (n+total (slice t (r+1)) L) := by
  obtain ⟨m,pos,le,cutoff⟩ := cut h hr
  let u := pack k s (trackWord (slice t r))
  have q : Within (Allowed k L) (fill u (6+k) m (!odd r)) (n+total (slice t r) L+m) := by
    apply forward w
    intro i hi
    cases i with
    | zero =>
      refine ⟨_,Allowed.write (odd r) (by omega),rfl,rfl,?_⟩
      rw [fill_zero]
      cases b : odd r
      · rw [b] at hg; exact (pack_at hk s _ 0).trans hg
      · rw [b] at hg; simp [guardFor] at hg; exact (pack_at hk s _ 3).trans hg
    | succ i =>
      refine ⟨_,Allowed.copy i (!odd r) (by omega),rfl,rfl,?_⟩
      change fill u (6+k) (i+1) (!odd r) (6+k+i) = _
      unfold fill; rw [if_pos (by omega)]
  have e : fill u (6+k) m (!odd r) = pack k s (trackWord (slice t (r+1))) := by
    apply ext_state hk
    · intro i hi v
      have ne : ¬6+k ≤ addr k i v := by unfold addr; (repeat' split) <;> omega
      simp only [fill,u,ne,false_and,if_false,pack_at hi]
    · intro i
      have := cutoff i
      simp only [fill,u,pack_track,trackWord,slice]
      split
      · rw [Nat.min_eq_left (by omega),odd_next]
      · rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
  have f (j : Nat) : total (slice t (r+1)) j = total (slice t r) j + min j m := by
    induction j with
    | zero => simp [total]
    | succ i ih =>
      have := cutoff i
      rw [total,ih,total]; unfold slice; omega
  rw [e,Nat.add_assoc] at q
  rw [f,Nat.min_eq_right le]; exact q
end StripsPilot.Full.All
