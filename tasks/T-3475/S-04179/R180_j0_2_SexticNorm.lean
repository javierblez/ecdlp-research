import Mathlib.Tactic.Ring

namespace R180_j0_2

/-- Sextic twist Cornacchia norm invariance for j=0 curves:
    (t + 3*y)^2 + 3*(t - y)^2 = 4*(t^2 + 3*y^2). -/
theorem j0_sextic_twist_norm_invariance (t y : ℤ) :
    (t + 3 * y) ^ 2 + 3 * (t - y) ^ 2 = 4 * (t ^ 2 + 3 * y ^ 2) := by
  ring

end R180_j0_2
