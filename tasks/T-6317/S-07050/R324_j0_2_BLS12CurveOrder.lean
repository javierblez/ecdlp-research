import Mathlib.Tactic

namespace ECDLP.R324J0

/-- Exact BLS12 `G_1` curve order and cofactor factorization `3 * (p + 1 - (z + 1)) = (z - 1)^2 * Phi_12(z)`. -/
theorem j0_bls12_curve_order {R : Type*} [CommRing R]
    (p z : R) (hp : 3 * p = (z - 1) ^ 2 * (z ^ 4 - z ^ 2 + 1) + 3 * z) :
    3 * (p + 1 - (z + 1)) = (z - 1) ^ 2 * (z ^ 4 - z ^ 2 + 1) := by
  linear_combination hp

end ECDLP.R324J0
