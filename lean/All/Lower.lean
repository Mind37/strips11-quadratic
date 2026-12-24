import All.Track
namespace StripsPilot.Full.All
variable {k L n i j : Nat} {s : S} {f : F}

-- Record every actual change. Path forgets the counters.
inductive Counted (k L : Nat) : S → F → Prop where
  | init : Counted k L (fun _ => false) (fun _ => 0)
  | step {s : S} {f : F} (p : Counted k L s f) (a : A) (ha : Allowed k L a)
      (en : s a.read = a.needs) (chg : s a.write ≠ a.value) :
      Counted k L (put s a.write a.value) (bump f a.write)

theorem forget (hk : 0 < k) (p : Counted k L s f) :
    Path (Allowed k L) s (total f (L+k+6)) := by
  induction p with
  | init =>
    have z (j : Nat) : total (fun _ => 0) j = 0 := by induction j <;> simp_all [total]
    rw [z]; exact .init
  | step _ a ha en chg ih =>
    rw [total_bump,if_pos (bounded hk a ha).2.1]; exact ih.step a ha en chg

theorem record (hk : 0 < k) (p : Path (Allowed k L) s n) :
    ∃ f, Counted k L s f ∧ total f (L+k+6) = n := by
  induction p with
  | init =>
    refine ⟨_,.init,?_⟩
    generalize L+k+6 = m
    induction m <;> simp_all [total]
  | step _ a ha en chg ih =>
    obtain ⟨f,q,e⟩ := ih
    exact ⟨_,q.step a ha en chg,by rw [total_bump,e,if_pos (bounded hk a ha).2.1]⟩

def cells (k : Nat) (f : F) : F := fun j => f (6+k+j)
def Label (k i : Nat) (s : S) (f : F) :=
  valid (proj k i s) = true ∧ ∀ v, val (proj k i s) (cells k f 0) v ≤ f (addr k i v)

theorem stepLabel (hi : i < k) (l : Label k i s f) (a : Action Bit)
    (ha : a ∈ actions) (en : a.enabled (proj k i s)) (ch : s (addr k i a.write) ≠ a.value) :
    Label k i (put s (addr k i a.write) a.value) (bump f (addr k i a.write)) := by
  have q := advance l.1 ha en ch (cells k f 0)
  have ne : 6+k+0 ≠ addr k i a.write := by unfold addr; (repeat' split) <;> omega
  unfold Label; rw [proj_put hi]
  refine ⟨q.1,fun v => ?_⟩
  have le := Nat.le_trans (q.2 v) (Nat.add_le_add_right (l.2 v) (charge a v))
  change val (a.apply (proj k i s)) _ v ≤ _
  simp only [cells,bump,ne,if_false,addr_inj hi]
  unfold cells charge at le; split at le <;> split <;> first | omega | grind

theorem innerLabel (hi : i < k) (hj : j < k) (l : Label k i s f) (o : Ordered k s)
    {b : Bool} (en : (if b then s (4+j) else s (6+j)) = b) (ch : s (5+j) ≠ b) :
    Label k i (put s (5+j) b) (bump f (5+j)) := by
  by_cases eq : i = j
  · subst j
    cases b
    · exact stepLabel hi l ⟨6,false,5,false⟩ (by simp [actions])
        (o.off (6+i) (5+k) (by omega) (by omega) (by omega) en) ch
    · exact stepLabel hi l ⟨4,true,5,true⟩ (by simp [actions])
        (o 4 (4+i) (by omega) (by omega) (by omega) en) ch
  have h : ∀ a, addr k i a ≠ 5+j := by
    intro a; unfold addr; (repeat' split) <;> omega
  simpa only [Label,proj_skip h,cells,bump,h,show 6+k+0 ≠ 5+j by omega,if_false] using
    (show Label k i s f from l)

theorem labels (hi : i < k) (p : Counted k L s f) :
    Track k L s (cells k f) ∧ Label k i s f := by
  induction p with
  | init => exact ⟨⟨fun _ _ => rfl,fun _ _ => Nat.le_refl _⟩,zeroVal.1,
      fun v => Nat.le_of_eq (zeroVal.2 v)⟩
  | @step s f p a ha en ch ih =>
    obtain ⟨tr,l⟩ := ih
    have o := path_order (by omega) (forget (by omega) p)
    have stay (v : Nat) (hv : v < 6+k) (b : Bool) :
        Track k L (put s v b) (cells k (bump f v)) := by
      have eq : cells k (bump f v) = cells k f := by
        funext j; simp [cells,bump,show 6+k+j ≠ v by omega]
      rw [eq]; exact tr.unchanged hv b
    have go (j : Nat) : cells k (bump f (6+k+j)) = bump (cells k f) j := by
      funext u; simp [cells,bump]
    have ne (v : Bit) (j : Nat) : addr k i v ≠ 6+k+j := by
      unfold addr; (repeat' split) <;> omega
    cases ha with
    | hub a ha hw =>
      refine ⟨stay _ (by simp only [outer,addr]; (repeat' split) <;> omega) _,?_⟩
      simp only [outer,same hw k 0 i] at ch ⊢
      exact stepLabel hi l a ha (outer_enabled o hi a en) ch
    | up j hj => exact ⟨stay _ (by simp; omega) _,innerLabel hi hj l o en ch⟩
    | down j hj => exact ⟨stay _ (by simp; omega) _,innerLabel hi hj l o en ch⟩
    | copy j b hj =>
      simp only [go,Label,proj_skip (fun v => ne v (j+1))]
      refine ⟨tr.advance hj ch ?_,l.1,?_⟩
      · intro u e; rw [show u = j by omega]; exact en
      · intro v; simpa [bump,ne] using l.2 v
    | write b hl =>
      have e : odd (cells k f 0) = b := by
        have e := tr.1 0 hl
        change s (6+k) ≠ !b at ch
        rw [← e]; cases b <;> simp_all
      have g : guardFor (odd (cells k f 0)) (proj k i s) = true := by
        rw [e]; cases b
        · exact en
        · change (!(s 3)) = true
          change s 3 = false at en
          simp [en]
      change Track k L (put s (6+k+0) (!b)) (cells k (bump f (6+k+0))) ∧
        Label k i (put s (6+k+0) (!b)) (bump f (6+k+0))
      rw [go,Label,go,proj_skip (fun v => ne v 0)]
      refine ⟨tr.advance (i:=0) hl ch (by intros; omega),l.1,fun v => ?_⟩
      simp only [bump,if_neg (ne v 0)]
      exact Nat.le_trans ((next l.1 _ v).2 g) (l.2 v)
end StripsPilot.Full.All
