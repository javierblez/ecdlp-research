import Mathlib.Tactic

namespace ECDLP.R871

/-- Imaginary Frobenius-component bound from the `j = 0` CM norm equation
`4p = t^2 + 3v^2`: the imaginary component satisfies `3v^2 ≤ 4p`. -/
theorem imaginary_frobenius_bound (p t v : ℤ) (h : 4 * p = t ^ 2 + 3 * v ^ 2) :
    3 * v ^ 2 ≤ 4 * p := by
  rw [h]
  nlinarith [sq_nonneg t]

/-- The complementary trace part `t^2` is also bounded by `4p`. -/
theorem real_frobenius_part_bound (p t v : ℤ) (h : 4 * p = t ^ 2 + 3 * v ^ 2) :
    t ^ 2 ≤ 4 * p := by
  rw [h]
  nlinarith [sq_nonneg v]

end ECDLP.R871
