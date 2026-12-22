import Mathlib.Tactic

namespace ECDLP.R320J0

/-- Exact `j = 0` CM `mu_3`-invariance of the 4-torsion division polynomial factor `f_4(x) = x^6 + 20*b*x^3 - 8*b^2`. -/
theorem j0_divpoly4_cm_invariance {R : Type*} [CommRing R]
    (x b w : R) (hw : w ^ 3 = 1) :
    (w * x) ^ 6 + 20 * b * (w * x) ^ 3 - 8 * b ^ 2 = x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 := by
  linear_combination (x ^ 6 * (w ^ 3 + 1) + 20 * b * x ^ 3) * hw

end ECDLP.R320J0
