import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-- If `4*p = t^2 + 3*y^2`, then `4*(p + 1 - t) = (t - 2)^2 + 3*y^2`. -/
theorem j0_frobenius_order_norm (p t y : ℤ) (h : 4 * p = t ^ 2 + 3 * y ^ 2) :
    4 * (p + 1 - t) = (t - 2) ^ 2 + 3 * y ^ 2 := by
  have hexp : (t - 2) ^ 2 + 3 * y ^ 2 = (t ^ 2 + 3 * y ^ 2) - 4 * t + 4 := by ring
  linarith
