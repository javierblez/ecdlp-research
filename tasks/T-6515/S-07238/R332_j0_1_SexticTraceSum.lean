import Mathlib.Tactic

namespace ECDLP.R332J0

/-- Exact sextic-twist trace second-moment identity on `j = 0` (`4*p = t^2 + 3*v^2`): sum of `(2*t_k)^2 = 48*p`. -/
theorem j0_sextic_trace_sq_sum (p t v : ℤ) (h : 4 * p = t ^ 2 + 3 * v ^ 2) :
    (2 * t) ^ 2 + (-2 * t) ^ 2 + (t + 3 * v) ^ 2 + (-(t + 3 * v)) ^ 2 +
      (t - 3 * v) ^ 2 + (-(t - 3 * v)) ^ 2 = 48 * p := by
  linear_combination -12 * h

end ECDLP.R332J0
