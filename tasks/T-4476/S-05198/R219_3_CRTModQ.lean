import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R219_3

/-- CRT lift congruence modulo q from Bezout identity u*p + v*q = 1 over ℤ:
    (kp + p * (u * (kq - kp))) - kq = -q * (v * (kq - kp)). -/
theorem crt_lift_mod_q (kp kq p q u v : ℤ) (hbez : u * p + v * q = 1) :
    (kp + p * (u * (kq - kp))) - kq = -q * (v * (kq - kp)) := by
  linear_combination (kq - kp) * hbez

end R219_3
