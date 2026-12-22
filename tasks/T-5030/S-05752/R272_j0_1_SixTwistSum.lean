import Mathlib.Tactic

namespace ECDLP.R272J0

/-- Sum and sum-of-squares of the 6 scaled Frobenius traces
    `{2t, -2t, t+3y, t-3y, -t+3y, -t-3y}` for the 6 sextic twists of a j=0 curve
    satisfying `4 * p = t^2 + 3 * y^2`. -/
theorem j0_six_twist_trace_moments {R : Type*} [CommRing R]
    (p t y : R)
    (hcm : 4 * p = t ^ 2 + 3 * y ^ 2) :
    (2 * t + (-2 * t) + (t + 3 * y) + (t - 3 * y) + (-t + 3 * y) + (-t - 3 * y) = 0) ∧
    ((2 * t) ^ 2 + (-2 * t) ^ 2 + (t + 3 * y) ^ 2 + (t - 3 * y) ^ 2 +
      (-t + 3 * y) ^ 2 + (-t - 3 * y) ^ 2 = 48 * p) := by
  refine ⟨by ring, ?_⟩
  linear_combination -12 * hcm

end ECDLP.R272J0
