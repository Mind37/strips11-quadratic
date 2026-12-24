import All.Census
namespace StripsPilot.Full.All
variable {k L : Nat}
def goalCost (r : Nat) (v : Bit) :=
  if v.val = 0 ∨ v.val = 3 then r+1 else if v.val < 4 then 2*r+3 else 4*r+7

theorem targetValues (hl : 0 < L) (v : Bit) :
    val (target (odd L)) L v = goalCost L v := by
  have finite : ∀ b ∈ [1,2], ∀ v : Bit, val (target (odd b)) b v = goalCost b v ∧
      growRate (target (odd b)) v = rate v := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro b h; rcases h with rfl|rfl <;> decide +kernel
  obtain ⟨b,m,hb,hm,rfl⟩ := decomp L
  have a := finite b (by simp at hb ⊢; omega) v
  rw [parity,shift _ _ hm,a.1,a.2]
  unfold rate goalCost; (repeat' split) <;> omega

theorem goalRecipe (hk : 0 < k) (L : Nat) :
    Recipe k L 0 (target (odd L)) (fun i => L-i) ∧
    finish k 0 (target (odd L)) (trackWord (fun i => L-i)) = goal k L := by
  constructor
  · exact ⟨⟨fun i hi => by omega,fun i => by omega⟩,by cases odd L <;> decide +kernel,hk,by omega⟩
  · have e : trackWord (fun i => L-i) = word L L := by
      funext i; simp [trackWord,word,Nat.min_eq_right (show L-i ≤ L by omega)]
    rw [finish,fill_zero,e]; rfl

/-- h0,h3 cost L+1; h1,h2 cost 2L+3; h4, each chosen copy and z cost 4L+7.
Track addresses are zero-based, so the last track cell costs one. -/
theorem goalProfile (hk : 0 < k) (hl : 0 < L) :
    (∀ i, i<k → ∀ v, MinimumFlips k L (goal k L) (addr k i v) (goalCost L v)) ∧
    (∀ i, i<L → MinimumFlips k L (goal k L) (6+k+i) (L-i)) := by
  obtain ⟨h,e⟩ := goalRecipe hk L
  rw [← e]
  have opt := exactPrice h
  obtain ⟨f,c,d⟩ := record hk opt.1
  have aux (j : Nat) (hj : j<L+k+6) : MinimumFlips k L
      (finish k 0 (target (odd L)) (trackWord (fun i => L-i))) j
      (profile k 0 (target (odd L)) (fun i => L-i) j) :=
    ⟨⟨f,c,((totals (below h c)).2 ((profileTotal h).trans d.symm) j hj).symm⟩,
      fun g r => below h r j hj⟩
  constructor
  · intro i hi v
    have b := aux (addr k i v) (by unfold addr; (repeat' split) <;> omega)
    rw [profAt hi h,projectFinish hi (by omega),if_neg (by unfold changed; omega),
      Nat.sub_zero,targetValues hl] at b
    exact b
  · intro i hi
    simpa [profile,show ¬6+k+i < 5 by omega,show ¬6+k+i < 5+k by omega,
      show 6+k+i ≠ 5+k by omega] using aux (6+k+i) (by omega)
end StripsPilot.Full.All
