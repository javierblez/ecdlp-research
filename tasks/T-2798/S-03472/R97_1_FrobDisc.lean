import Mathlib

namespace R97_1_FrobDisc

/-- Exact Frobenius characteristic polynomial discriminant on `j = 0` CM curves:
`4 * p = t^2 + 3 * v^2 → t^2 - 4 * p = -3 * v^2`. -/
theorem frobenius_disc_eq_neg_three_sq (p t v : ℤ) (h : 4 * p = t ^ 2 + 3 * v ^ 2) :
    t ^ 2 - 4 * p = -3 * v ^ 2 := by
  linarith

/-- Nonpositivity of the Frobenius discriminant `t^2 - 4 * p ≤ 0`. -/
theorem frobenius_disc_nonpos (p t v : ℤ) (h : 4 * p = t ^ 2 + 3 * v ^ 2) :
    t ^ 2 - 4 * p ≤ 0 := by
  nlinarith [sq_nonneg v]

end R97_1_FrobDisc
