import Mathlib.Tactic

namespace ECDLP.R247J0

/-- Eisenstein CM norm identity for j=0 curves:
    given `4 * p = t^2 + 3 * y^2`, the group order `p + 1 - t` satisfies
    `4 * (p + 1 - t) = (t - 2)^2 + 3 * y^2`, i.e., `#E(F_p) = N(pi - 1)` in Z[omega]. -/
theorem j0_cm_order_norm {R : Type*} [CommRing R]
    (p t y : R)
    (hcm : 4 * p = t ^ 2 + 3 * y ^ 2) :
    4 * (p + 1 - t) = (t - 2) ^ 2 + 3 * y ^ 2 := by
  linear_combination hcm

end ECDLP.R247J0
