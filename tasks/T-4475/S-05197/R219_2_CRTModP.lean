import Mathlib.Tactic.Ring

namespace R219_2

/-- CRT lift congruence modulo p over ℤ:
    (kp + p * (u * (kq - kp))) - kp = p * (u * (kq - kp)). -/
theorem crt_lift_mod_p (kp kq p u : ℤ) :
    (kp + p * (u * (kq - kp))) - kp = p * (u * (kq - kp)) := by
  ring

end R219_2
