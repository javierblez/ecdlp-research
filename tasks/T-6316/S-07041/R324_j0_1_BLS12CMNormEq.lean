import Mathlib.Tactic

namespace ECDLP.R324J0

/-- Exact BLS12 `j = 0` CM norm equation `3 * (4*p - (z + 1)^2) = ((z - 1) * (2*z^2 - 1))^2`. -/
theorem j0_bls12_cm_norm_eq {R : Type*} [CommRing R]
    (p z : R) (hp : 3 * p = (z - 1) ^ 2 * (z ^ 4 - z ^ 2 + 1) + 3 * z) :
    3 * (4 * p - (z + 1) ^ 2) = ((z - 1) * (2 * z ^ 2 - 1)) ^ 2 := by
  linear_combination 4 * hp

end ECDLP.R324J0
