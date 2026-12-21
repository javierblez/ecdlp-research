import Mathlib

theorem j0_sextic_param_sq (u b : ℤ) :
    (u ^ 6 * b) ^ 2 = u ^ 12 * b ^ 2 := by
  ring
