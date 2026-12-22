import Mathlib.Tactic

namespace ECDLP.R288J0

/-- Brier-Joye x-only differential addition quadratic factorization on j=0 curves:
    the two roots of the Semaev f_3 quadratic in `x` are `x(P + Q)` and `x(P - Q)`. -/
theorem j0_xonly_diff_add {R : Type*} [CommRing R]
    (x1 x2 b xp xm x : R)
    (hs : (x1 - x2) ^ 2 * (xp + xm) = 2 * (x1 * x2 * (x1 + x2) + 2 * b))
    (hp : (x1 - x2) ^ 2 * (xp * xm) = (x1 * x2) ^ 2 - 4 * b * (x1 + x2)) :
    (x1 - x2) ^ 2 * (x - xp) * (x - xm) =
      (x1 - x2) ^ 2 * x ^ 2 - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x +
      ((x1 * x2) ^ 2 - 4 * b * (x1 + x2)) := by
  linear_combination -x * hs + hp

end ECDLP.R288J0
