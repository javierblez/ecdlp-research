import Mathlib.Tactic

namespace ECDLP.R280J0

/-- Curve and quadratic-twist order product identity on j=0 curves:
    from `4 * p = t^2 + 3 * y^2`, `(p + 1 - t) * (p + 1 + t) = (p - 1)^2 + 3 * y^2`. -/
theorem j0_twist_order_product (p t y : ℤ)
    (hcm : 4 * p = t ^ 2 + 3 * y ^ 2) :
    (p + 1 - t) * (p + 1 + t) = (p - 1) ^ 2 + 3 * y ^ 2 := by
  linear_combination hcm

end ECDLP.R280J0
