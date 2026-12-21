import Mathlib

/-- For every natural number `k`, `2 * k - k = k`. -/
theorem floyd_index_diff (k : ℕ) : 2 * k - k = k := by
  omega
