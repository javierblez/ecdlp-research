import Mathlib.Tactic

namespace ECDLP.R871

/-- Frobenius discriminant identity for a `j = 0` curve with CM norm equation
`4p = t^2 + 3v^2`: the discriminant is `t^2 - 4p = -3v^2`. -/
theorem frobenius_discriminant_eq_neg_three_sq (p t v : ℤ)
    (h : 4 * p = t ^ 2 + 3 * v ^ 2) :
    t ^ 2 - 4 * p = -3 * v ^ 2 := by
  linarith

/-- The Frobenius discriminant is nonpositive and of the form `-3 * v^2`. -/
theorem frobenius_discriminant_nonpositive (p t v : ℤ)
    (h : 4 * p = t ^ 2 + 3 * v ^ 2) :
    t ^ 2 - 4 * p ≤ 0 := by
  rw [frobenius_discriminant_eq_neg_three_sq p t v h]
  nlinarith [sq_nonneg v]

end ECDLP.R871
