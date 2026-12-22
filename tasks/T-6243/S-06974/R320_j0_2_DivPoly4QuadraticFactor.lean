import Mathlib.Tactic

namespace ECDLP.R320J0

/-- Exact `sqrt(3)` quadratic factorization of the `j = 0` 4-torsion polynomial `x^6 + 20*b*x^3 - 8*b^2`. -/
theorem j0_divpoly4_sqrt3_factor {R : Type*} [CommRing R]
    (x b s : R) (hs : s ^ 2 = 3) :
    x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 =
      (x ^ 3 + (10 - 6 * s) * b) * (x ^ 3 + (10 + 6 * s) * b) := by
  linear_combination 36 * b ^ 2 * hs

end ECDLP.R320J0
