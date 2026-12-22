import Mathlib.Tactic

namespace ECDLP.R871

/-- Hasse bound from the `j = 0` CM norm equation `4p = t^2 + 3v^2`:
the Frobenius trace satisfies `t^2 ≤ 4p`. -/
theorem hasse_trace_bound_from_cm (p t v : ℤ) (h : 4 * p = t ^ 2 + 3 * v ^ 2) :
    t ^ 2 ≤ 4 * p := by
  rw [h]
  nlinarith [sq_nonneg v]

/-- Equivalently, the Frobenius discriminant is `-3v^2 ≤ 0`. -/
theorem frobenius_discriminant_nonpositive (p t v : ℤ)
    (h : 4 * p = t ^ 2 + 3 * v ^ 2) : t ^ 2 - 4 * p ≤ 0 := by
  have hb := hasse_trace_bound_from_cm p t v h
  linarith

end ECDLP.R871
