import Mathlib.Tactic

namespace ECDLP.R307J0

/-- Exact order sum identity across all six sextic twists of a `j = 0` curve (`2 * sum(#E_i) = 12*(p + 1)`). -/
theorem j0_sextic_twist_order_sum {R : Type*} [CommRing R] (p t y : R) :
    2 * ((p + 1 - t) + (p + 1 + t)) +
    ((2 * p + 2 - (t + 3 * y)) + (2 * p + 2 + (t + 3 * y))) +
    ((2 * p + 2 - (t - 3 * y)) + (2 * p + 2 + (t - 3 * y))) = 12 * (p + 1) := by
  ring

end ECDLP.R307J0
