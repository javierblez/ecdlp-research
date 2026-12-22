import Mathlib.Tactic

namespace ECDLP.R325J0

/-- Exact BLS24 `G_1` curve order and cofactor factorization `3 * (p + 1 - (z + 1)) = (z - 1)^2 * Phi_24(z)`. -/
theorem j0_bls24_curve_order {R : Type*} [CommRing R]
    (p z : R) (hp : 3 * p = (z - 1) ^ 2 * (z ^ 8 - z ^ 4 + 1) + 3 * z) :
    3 * (p + 1 - (z + 1)) = (z - 1) ^ 2 * (z ^ 8 - z ^ 4 + 1) := by
  linear_combination hp

end ECDLP.R325J0
