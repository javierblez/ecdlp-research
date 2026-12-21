import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-- For all integers `a` and `b`, `(a + b)^2 ≤ 2 * (a^2 + b^2)`. -/
theorem glv_squared_triangle (a b : ℤ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h : 2 * (a ^ 2 + b ^ 2) - (a + b) ^ 2 = (a - b) ^ 2 := by ring
  have hs : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  linarith
