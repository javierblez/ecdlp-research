import Mathlib.Tactic.Ring

namespace R180_j0_3

/-- Exact Frobenius trace cancellation across j=0 twist families. -/
theorem j0_sextic_twist_order_balance (p t y : ℤ) :
    2 * (p + 1 - t) + 2 * (p + 1 + t) +
      (2 * (p + 1) - (t + 3 * y)) + (2 * (p + 1) + (t + 3 * y)) = 8 * (p + 1) := by
  ring

end R180_j0_3
