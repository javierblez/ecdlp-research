import Mathlib

theorem j0_order_nonneg (p t y : ℤ)
    (h : 4 * p = t ^ 2 + 3 * y ^ 2) :
    0 ≤ p + 1 - t := by
  nlinarith [sq_nonneg (t - 2), sq_nonneg y]
