import Mathlib

theorem pasta_cycle_order_sum (p q : ℤ) :
    (p + 1 - (p + 1 - q)) + (q + 1 - (q + 1 - p)) = p + q := by
  ring
