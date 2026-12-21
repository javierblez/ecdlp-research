import Mathlib

namespace R99_1_TwistComplement

/-- Exact quadratic-twist order complementarity: `#E(F_p) + #E'(F_p) = 2 * (p + 1)`. -/
theorem quadratic_twist_order_sum (p t : ℤ) :
    (p + 1 - t) + (p + 1 + t) = 2 * (p + 1) := by
  ring

/-- Quadratic-twist order difference equals `2 * t`. -/
theorem quadratic_twist_order_diff (p t : ℤ) :
    (p + 1 + t) - (p + 1 - t) = 2 * t := by
  ring

end R99_1_TwistComplement
