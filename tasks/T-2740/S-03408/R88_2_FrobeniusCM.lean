import Mathlib

namespace R88_2_FrobeniusCM

/-- Hasse bound directly from the `j = 0` CM norm equation `4 * p = t^2 + 3 * v^2`:
`t^2 ≤ 4 * p`. -/
theorem hasse_bound_from_cm (p t v : ℤ) (hcm : 4 * p = t ^ 2 + 3 * v ^ 2) :
    t ^ 2 ≤ 4 * p := by
  nlinarith [sq_nonneg v]

/-- Exact Eisenstein-norm group-order identity: if `4 * p = t^2 + 3 * v^2`, then
`4 * (p + 1 - t) = (t - 2)^2 + 3 * v^2`. -/
theorem group_order_eisenstein_norm (p t v : ℤ) (hcm : 4 * p = t ^ 2 + 3 * v ^ 2) :
    4 * (p + 1 - t) = (t - 2) ^ 2 + 3 * v ^ 2 := by
  linarith

/-- Nonnegativity of `#E(F_p) = p + 1 - t` directly from `4 * p = t^2 + 3 * v^2`. -/
theorem group_order_nonneg_from_cm (p t v : ℤ) (hcm : 4 * p = t ^ 2 + 3 * v ^ 2) :
    0 ≤ p + 1 - t := by
  have h := group_order_eisenstein_norm p t v hcm
  nlinarith [sq_nonneg (t - 2), sq_nonneg v]

end R88_2_FrobeniusCM
