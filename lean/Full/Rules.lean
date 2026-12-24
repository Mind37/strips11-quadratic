import Full.Task
namespace StripsPilot.Full

/-- Executable action list. Used to cross-check the paper's example files. -/
def rules (k L : Nat) : List A :=
  ((actions.filter (fun a => decide (a.write.val ≠ 5))).map (outer k)) ++
  ((List.range k).flatMap fun i =>
    [⟨4+i,true,5+i,true⟩,⟨6+i,false,5+i,false⟩]) ++
  (if L = 0 then [] else [emit k true,emit k false]) ++
  ((List.range (L-1)).flatMap fun i =>
    [⟨6+k+i,true,6+k+(i+1),true⟩,⟨6+k+i,false,6+k+(i+1),false⟩])

theorem rules_iff (k L : Nat) (a : A) : a ∈ rules k L ↔ Allowed k L a := by
  simp only [rules,List.mem_append,List.mem_map,List.mem_filter,List.mem_flatMap,
    List.mem_range,List.mem_cons,List.not_mem_nil,or_false,decide_eq_true_eq]
  constructor
  · rintro (((⟨b,⟨hb,hw⟩,rfl⟩|⟨i,hi,rfl|rfl⟩)|e)|⟨i,hi,rfl|rfl⟩)
    · exact .hub b hb hw
    · exact .up i hi
    · exact .down i hi
    · split at e
      · simp at e
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at e
        rcases e with rfl|rfl
        · exact .write true (by omega)
        · exact .write false (by omega)
    · exact .copy i true (by omega)
    · exact .copy i false (by omega)
  · intro h
    cases h with
    | hub b hb hw => exact .inl (.inl (.inl ⟨b,⟨hb,hw⟩,rfl⟩))
    | up i hi => exact .inl (.inl (.inr ⟨i,hi,.inl rfl⟩))
    | down i hi => exact .inl (.inl (.inr ⟨i,hi,.inr rfl⟩))
    | write p hl =>
      left; right; cases p <;> simp [show L ≠ 0 by omega]
    | copy i b hi =>
      right; refine ⟨i,by omega,?_⟩; cases b <;> simp

end StripsPilot.Full
