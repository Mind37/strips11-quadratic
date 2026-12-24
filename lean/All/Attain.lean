import All.Phase
namespace StripsPilot.Full.All
variable {s : Hub}
theorem zeroVal : valid start = true ∧ ∀ v, val start 0 v = 0 := by decide +kernel
theorem chargeSum : ∀ i : Bit, sum (fun v => if v = i then 1 else 0) = 1 := by decide

theorem attainAll (s : Hub) (r : Nat) (hs : valid s = true) :
    Walk s r (unit s r) (val s r 5) := by
  suffices ∀ n, ∀ (s : Hub) r, valid s = true → unit s r + r < n →
      Walk s r (unit s r) (val s r 5) from this _ s r hs (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro s r hs lt
    obtain ⟨b,m,hb,hm,rfl⟩ : ∃ b m, b ∈ phases ∧ (b<2 → m=0) ∧ r=b+2*m := by
      cases r with
      | zero => exact ⟨0,0,by simp [phases],by simp,rfl⟩
      | succ r =>
        obtain ⟨b,m,hb,hm,rfl⟩ := decomp r
        exact ⟨b+1,m,by simp [phases] at *; omega,by intros; omega,by omega⟩
    have c := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (localCheck hs)).2 b hb
    have d := (Bool.and_eq_true_iff.mp c).1
    simp only [witness,Bool.or_eq_true,Bool.and_eq_true_iff,decide_eq_true_eq,List.any_eq_true] at d
    rcases d with (⟨e,u⟩|⟨⟨pos,hg⟩,eq⟩)|⟨a,ha,ok⟩
    · have z := hm (by omega)
      subst b m
      rw [eqHub u]
      exact Walk.beginAt
    · let p := b-1+2*m
      have e (v : Bit) : val s (b+2*m) v = val s p v := by
        unfold p
        rw [shift _ _ (by omega : b=0 → m=0),shift _ _ (by omega : b-1=0 → m=0),
          of_decide_eq_true (List.all_eq_true.mp eq v (List.mem_finRange v))]
      have u : unit s (b+2*m) = unit s p := by unfold unit; rw [funext e]
      have w := ih s p hs (by unfold p at *; omega)
      have g : guardFor (odd p) s = true := by unfold p; rw [parity]; exact hg
      have q := w.observe g
      rw [u,e,show b+2*m=p+1 by unfold p; omega]
      exact q
    · let t := back s a
      simp only [incoming,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨ev,en⟩,vt⟩,tg⟩,eq⟩ := ok
      have e (v : Bit) : val s (b+2*m) v = val t (b+2*m) v + charge a v := by
        have j := of_decide_eq_true (List.all_eq_true.mp eq v (List.mem_finRange v))
        change val s b v = val t b v + charge a v at j
        rw [shift _ _ (by omega : b=0 → m=0),shift _ _ (by omega : b=0 → m=0),j]
        by_cases small : b<2
        · simp [hm small]
        · simp only [tight,decide_eq_true_eq,Bool.or_eq_true] at tg
          rw [of_decide_eq_true (List.all_eq_true.mp (tg.resolve_left small) v (List.mem_finRange v))]
          unfold t; omega
      have u : unit s (b+2*m) = unit t (b+2*m) + 1 := by
        have z : sum (charge a) = 1 := chargeSum a.write
        simp only [unit,sum,e] at *
        omega
      have w := ih t (b+2*m) vt (by omega)
      have q := w.step a ha en
      have st : a.apply t = s := by
        funext v; simp only [Action.apply,t,back]; split <;> grind
      have dx : flipX t s = charge a 5 := by
        unfold flipX charge t back
        by_cases j : (5 : Bit) = a.write
        · rw [j,ev]; simp
        · simp [j]
      rw [st,dx] at q
      rw [u,e]; exact q
end StripsPilot.Full.All
