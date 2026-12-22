import Mathlib.Tactic

namespace ECDLP.R247J0

/-- Cyclotomic Phi_6(p) identity from the j=0 CM norm `4 * p = t^2 + 3 * y^2`:
    `16 * (p^2 - p + 1) = (t^2 + 3 * y^2 - 2)^2 + 12`. -/
theorem j0_phi6_cm_norm {R : Type*} [CommRing R]
    (p t y : R)
    (hcm : 4 * p = t ^ 2 + 3 * y ^ 2) :
    16 * (p ^ 2 - p + 1) = (t ^ 2 + 3 * y ^ 2 - 2) ^ 2 + 12 := by
  linear_combination (4 * p + t ^ 2 + 3 * y ^ 2 - 4) * hcm

end ECDLP.R247J0
