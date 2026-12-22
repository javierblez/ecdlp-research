import Mathlib.Tactic

namespace ECDLP.R326J0

/-- Exact BLS48 `G_1` curve order and cofactor factorization `3 * (p + 1 - (z + 1)) = (z - 1)^2 * Phi_48(z)`. -/
theorem j0_bls48_curve_order {R : Type*} [CommRing R]
    (p z : R) (hp : 3 * p = (z - 1) ^ 2 * (z ^ 16 - z ^ 8 + 1) + 3 * z) :
    3 * (p + 1 - (z + 1)) = (z - 1) ^ 2 * (z ^ 16 - z ^ 8 + 1) := by
  linear_combination hp

end ECDLP.R326J0
