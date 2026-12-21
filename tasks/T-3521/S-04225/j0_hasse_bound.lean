import Mathlib.Tactic.Linarith

/-- Cornacchia's equation `4*p = t^2 + 3*y^2` implies the Hasse bound `t^2 ≤ 4*p`. -/
theorem j0_hasse_bound (p t y : ℤ) (h : 4 * p = t ^ 2 + 3 * y ^ 2) : t ^ 2 ≤ 4 * p := by
  have hy : 0 ≤ y ^ 2 := sq_nonneg y
  linarith
