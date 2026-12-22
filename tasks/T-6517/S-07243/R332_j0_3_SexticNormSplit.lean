import Mathlib.Tactic

namespace ECDLP.R332J0

/-- Exact Eisenstein norm representation of `j = 0` curve order: `4*(p + 1 - t) = (t - 2)^2 + 3*v^2`. -/
theorem j0_order_eisenstein_norm (p t v : ℤ) (h : 4 * p = t ^ 2 + 3 * v ^ 2) :
    4 * (p + 1 - t) = (t - 2) ^ 2 + 3 * v ^ 2 := by
  linear_combination h

end ECDLP.R332J0
