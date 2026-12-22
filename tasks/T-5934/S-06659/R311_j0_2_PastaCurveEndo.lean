import Mathlib.Tactic

namespace ECDLP.R311J0

/-- Pasta (`y^2 = x^3 + 5`) `j = 0` CM endomorphism `(x, y) |-> (zeta * x, y)` preserves the curve under `zeta^2 + zeta + 1 = 0`. -/
theorem j0_pasta_endo_preserve {R : Type*} [CommRing R]
    (x y zeta : R)
    (hcur : y ^ 2 = x ^ 3 + 5)
    (hz : zeta ^ 2 + zeta + 1 = 0) :
    y ^ 2 = (zeta * x) ^ 3 + 5 := by
  linear_combination hcur - x ^ 3 * (zeta - 1) * hz

end ECDLP.R311J0
