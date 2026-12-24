import Full.Counts
namespace StripsPilot.Full
variable {k L i j n : Nat} {s : S}

theorem proj_put (hi : i < k) (v : Bit) (b : Bool) :
    proj k i (put s (addr k i v) b) =
    fun u => if u = v then b else proj k i s u := by
  funext u; simp only [proj,put,addr_inj hi]

theorem proj_skip {v : Nat} {b : Bool} (h : ∀ a, addr k i a ≠ v) :
    proj k i (put s v b) = proj k i s := by
  funext a; simp [proj,put,h]

theorem proj_outside (hi : i < k) {v : Nat} {b : Bool} (h : 6+k ≤ v) :
    proj k i (put s v b) = proj k i s := by
  apply proj_skip; intro a; unfold addr; (repeat' split) <;> omega

theorem inner_walk (hi : i < k) (hj : j < k) {r m : Nat} {f : F} {b : Bool}
    (o : Ordered k s)
    (en : (if b then s (4+j) else s (6+j)) = b)
    (chg : s (5+j) ≠ b)
    (w : Walk (proj k i s) r (m+f i) (f i)) :
    Walk (proj k i (put s (5+j) b)) r (m+bump f j i) (bump f j i) := by
  by_cases eq : i = j
  · subst j
    let a : Action Bit := if b then ⟨4,true,5,true⟩ else ⟨6,false,5,false⟩
    have ha : a ∈ actions := by cases b <;> simp [a,actions]
    have he : a.enabled (proj k i s) := by
      cases b
      · change s (5+k) = false
        exact o.off (6+i) (5+k) (by omega) (by omega) (by omega) en
      · change s 4 = true
        exact o 4 (4+i) (by omega) (by omega) (by omega) en
    have pa : a.apply (proj k i s) = proj k i (put s (5+i) b) := by
      have u := proj_put (s:=s) hi 5 b
      rw [show addr k i 5 = 5+i by rfl] at u
      cases b <;> exact u.symm
    have dx : flipX (proj k i s) (a.apply (proj k i s)) = 1 := by
      cases b <;> exact if_neg chg
    have t := w.step a ha he
    rw [dx,pa] at t
    simpa [bump,Nat.add_assoc] using t
  · have h : ∀ a, addr k i a ≠ 5+j := by
      intro a; unfold addr; (repeat' split) <;> omega
    rw [proj_skip h]; simpa [bump,eq] using w

/-- Partition the actions into boundary and hub steps m, interior counts f
    and track counts t. Every representative i gives a reference walk whose
    demand count is the actual number of flips of c[0]. -/
def Account (k L : Nat) (s : S) (n : Nat) : Prop :=
  ∃ (m : Nat) (f t : F), n = m + total f k + total t L ∧ Track k L s t ∧
    ∀ i, i < k → Walk (proj k i s) (t 0) (m+f i) (f i)

theorem account (hk : 0 < k) (p : Path (Allowed k L) s n) : Account k L s n := by
  induction p with
  | init =>
    have z (j : Nat) : total (fun _ => 0) j = 0 := by induction j <;> simp_all [total]
    refine ⟨0,fun _ => 0,fun _ => 0,by simp [z],⟨fun _ _ => rfl,fun _ _ => Nat.le_refl _⟩,?_⟩
    exact fun _ _ => Walk.beginAt
  | @step s n p a ha en chg ih =>
    obtain ⟨m,f,t,cost,tr,ws⟩ := ih
    have o := path_order hk p
    cases ha with
    | hub a ha hw =>
      have bd : (outer k a).write < 6+k := by
        simp only [outer,addr]; (repeat' split) <;> omega
      refine ⟨m+1,f,t,by omega,tr.unchanged bd _,?_⟩
      intro i hi
      have h := (ws i hi).step a ha (outer_enabled o hi a en)
      have dx : flipX (proj k i s) (a.apply (proj k i s)) = 0 := by
        have ne : (5 : Bit) ≠ a.write := by intro e; exact hw (by rw [← e]; rfl)
        simp [flipX, Action.apply,ne]
      rw [dx,Nat.add_zero,show m+f i+1=m+1+f i by omega] at h
      simp only [outer,same hw k 0 i,proj_put hi]
      exact h
    | up j hj =>
      refine ⟨m,bump f j,t,?_,tr.unchanged (show 5+j < 6+k by omega) true,?_⟩
      · rw [total_bump,if_pos hj]; omega
      · exact fun i hi => inner_walk hi hj o en chg (ws i hi)
    | down j hj =>
      refine ⟨m,bump f j,t,?_,tr.unchanged (show 5+j < 6+k by omega) false,?_⟩
      · rw [total_bump,if_pos hj]; omega
      · exact fun i hi => inner_walk hi hj o en chg (ws i hi)
    | write b hl =>
      refine ⟨m,f,bump t 0,?_,tr.advance (i:=0) hl chg (by intros; omega),?_⟩
      · rw [total_bump,if_pos hl]; omega
      intro i hi
      have e : odd (t 0) = b := by
        have e := tr.1 0 hl
        change s (6+k) ≠ !b at chg
        rw [← e]; cases b <;> simp_all
      rw [proj_outside hi (show 6+k ≤ (emit k b).write from Nat.le_refl _)]
      apply (ws i hi).observe
      change guardFor (odd (t 0)) _ = true
      rw [e]
      cases b
      · exact en
      · change (!(s 3)) = true
        change s 3 = false at en
        simp [en]
    | copy j b hj =>
      refine ⟨m,f,bump t (j+1),?_,tr.advance hj chg ?_,?_⟩
      · rw [total_bump,if_pos hj]; omega
      · intro a e; rw [show a = j by omega]; exact en
      · intro i hi
        rw [proj_outside hi (show 6+k ≤ 6+k+(j+1) by omega)]
        simpa [bump] using ws i hi

theorem copies_lower (f : F) (d u : Nat) (h : ∀ i, i < u+1 → d ≤ f i) :
    f 0 + u*d ≤ total f (u+1) := by
  induction u with
  | zero => simp [total]
  | succ u ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h (u+1) (by omega)
    rw [total,Nat.succ_mul]; omega

/-- The projected walk may have extra demands. The parity of c[0] fixes
    the correct endpoint even then. Count the first copy with the hub and
    charge the others separately to avoid counting any flip twice. -/
theorem lower (hk : 0 < k) (hl : 0 < L)
    (p : Path (Allowed k L) (goal k L) n) : dist k L ≤ n := by
  obtain ⟨m,f,t,cost,tr,ws⟩ := account hk p
  have big : L ≤ t 0 := by simpa using tr.lower 0 hl
  have parity : odd (t 0) = odd L := by
    have e := (tr.1 0 hl).symm
    rw [goal,pack_track,word] at e
    simpa using e
  have each (i : Nat) (hi : i < k) : 18*L+29 ≤ m+f i ∧ 4*L+7 ≤ f i := by
    have e : proj k i (goal k L) = target (odd (t 0)) := by
      rw [parity]; funext v; exact pack_at hi _ _ _
    have w := ws i hi
    rw [e] at w
    have := controller_lower_bound w
    omega
  have a := each 0 hk
  have b := track_total tr
  obtain ⟨u,rfl⟩ : ∃ u, k = u+1 := ⟨k-1,by omega⟩
  have c := copies_lower f (4*L+7) u (fun i hi => (each i hi).2)
  unfold dist; grind
end StripsPilot.Full
