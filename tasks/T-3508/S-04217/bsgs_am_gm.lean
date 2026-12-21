import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-- For all integers `m` and `k`, `4 * m * k ≤ (m + k) ^ 2`. -/
theorem bsgs_am_gm_tradeoff (m k : ℤ) : 4 * m * k ≤ (m + k) ^ 2 := by
  have h : (m + k) ^ 2 - 4 * m * k = (m - k) ^ 2 := by ring
  have hs : 0 ≤ (m - k) ^ 2 := sq_nonneg (m - k)
  linarith
