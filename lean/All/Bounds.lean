import All.Checks
namespace StripsPilot.Full.All

def swap (s : Hub) : Hub := fun v => if v = 5 then !s 5 else s v
def free (s : Hub) := valid s && s 4 && !s 6
def mixOK (s : Hub) :=
  !free s || (valid (swap s) && indices.all fun v =>
    decide (growRate s v = growRate (swap s) v) &&
    [0,1,2].all fun r =>
      if v = 5 then decide (val s r v = val (swap s) r v + 1 ∨
          val (swap s) r v = val s r v + 1)
      else decide (val s r v = val (swap s) r v))
def cap (s : Hub) :=
  !valid s || (decide (sum (growRate s) ≤ 36 ∧ growRate s 5 ≤ 8) &&
    [0,1,2].all fun r =>
      decide (unit s r ≤ 18*r+29 ∧ val s r 5 ≤ 4*r+7) &&
      (decide (unit s r < 18*r+29) || equalHub s (target (odd r))))
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
theorem mixed : exhaustive mixOK = true := by decide +kernel
theorem capped : exhaustive cap = true := by decide +kernel
end StripsPilot.Full.All
