import Full.Sweep
namespace StripsPilot.Full
variable {k L n r : Nat} {s : Hub} {w : S}

theorem ext_state {s t : S} (hk : 0 < k)
    (hc : ∀ i, i < k → ∀ a, s (addr k i a) = t (addr k i a))
    (ht : ∀ i, s (6+k+i) = t (6+k+i)) : s = t := by
  funext j
  by_cases low : j < 5
  · have u := hc 0 hk ⟨j,by omega⟩
    simpa [addr,show j ≠ 6 by omega,show j ≠ 5 by omega] using u
  by_cases mid : j < 5+k
  · have u := hc (j-5) (by omega) 5
    change s (5+(j-5)) = t (5+(j-5)) at u
    rwa [show 5+(j-5)=j by omega] at u
  by_cases z : j = 5+k
  · subst j; exact hc 0 hk 6
  have u := ht (j-(6+k))
  rwa [show 6+k+(j-(6+k))=j by omega] at u

theorem lift_hub (hk : 0 < k) (a : Action Bit) (ha : a ∈ actions) (hw : a.write.val ≠ 5)
    (en : a.enabled s) (p : Within (Allowed k L) (pack k s w) n) :
    Within (Allowed k L) (pack k (a.apply s) w) (n+1) := by
  have en' : pack k s w (outer k a).read = (outer k a).needs := by
    have h : (if a.needs then k-1 else 0) < k := by split <;> omega
    exact (pack_at h _ _ _).trans en
  have q := p.move _ (Allowed.hub a ha hw) en'
  suffices put (pack k s w) (outer k a).write (outer k a).value = pack k (a.apply s) w by
    rwa [this] at q
  apply ext_state hk
  · intro i hi v
    simp only [put,outer,same hw k 0 i,addr_inj hi,pack_at hi,Action.apply]
  · intro i
    have ne : 6+k+i ≠ (outer k a).write := by
      simp only [outer,addr]; (repeat' split) <;> omega
    simp [put,ne]

theorem lift_inner (hk : 0 < k) (a : Action Bit) (ha : a ∈ actions) (hw : a.write.val = 5)
    (en : a.enabled s) (p : Within (Allowed k L) (pack k s w) n) :
    Within (Allowed k L) (pack k (a.apply s) w) (n+k) := by
  have kinds : ∀ b ∈ actions, b.write.val = 5 →
      (b.read = 4 ∧ b.needs = true ∧ b.value = true) ∨
      (b.read = 6 ∧ b.needs = false ∧ b.value = false) := by
    simp [actions] <;> decide
  have q : Within (Allowed k L) (fill (pack k s w) 5 k a.value) (n+k) := by
    unfold Action.enabled at en
    rcases kinds a ha hw with ⟨r,b,v⟩|⟨r,b,v⟩
    · rw [r,b] at en; rw [v]
      apply up_sweep p
      exact (pack_at hk s w 4).trans en
    · rw [r,b] at en; rw [v]
      apply down_sweep p
      exact (pack_at hk s w 6).trans en
  suffices fill (pack k s w) 5 k a.value = pack k (a.apply s) w by rwa [this] at q
  apply ext_state hk
  · intro i hi v
    have eq : (5 ≤ addr k i v ∧ addr k i v < 5+k) ↔ v = a.write := by
      rw [Fin.ext_iff]; unfold addr; (repeat' split) <;> omega
    simp only [fill,eq,pack_at hi,Action.apply]
  · intro i; simp [fill,show ¬6+k+i < 5+k by omega]

theorem lift_obs (hk : 0 < k) (hr : r < L)
    (hg : guardFor (odd r) s = true) (p : Within (Allowed k L) (pack k s (word L r)) n) :
    Within (Allowed k L) (pack k s (word L (r+1))) (n+(L-r)) := by
  have en : pack k s (word L r) (emit k (odd r)).read = (emit k (odd r)).needs := by
    cases b : odd r
    · rw [b] at hg; exact (pack_at hk s (word L r) 0).trans hg
    · rw [b] at hg; simp [guardFor] at hg
      exact (pack_at hk s (word L r) 3).trans hg
  have q := write_sweep p hr en
  suffices fill (pack k s (word L r)) (6+k) (L-r) (!odd r) = pack k s (word L (r+1)) by
    rwa [this] at q
  apply ext_state hk
  · intro i hi v
    have ne : ¬6+k ≤ addr k i v := by unfold addr; (repeat' split) <;> omega
    simp only [fill,ne,false_and,if_false,pack_at hi]
  · intro i
    simp only [fill,pack_track,word]
    split
    · rw [Nat.min_eq_left (by omega),odd_next]
    · rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
end StripsPilot.Full
