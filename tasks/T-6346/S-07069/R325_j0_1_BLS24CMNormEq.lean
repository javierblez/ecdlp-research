import Mathlib.Tactic

namespace ECDLP.R325J0

/-- Exact BLS24 (`k=24`, `j=0`) CM norm equation `3 * (4*p - (z + 1)^2) = ((z - 1) * (2*z^4 - 1))^2`. -/
theorem j0_bls24_cm_norm_eq {R : Type*} [CommRing R]
    (p z : R) (hp : 3 * p = (z - 1) ^ 2 * (z ^ 8 - z ^ 4 + 1) + 3 * z) :
    3 * (4 * p - (z + 1) ^ 2) = ((z - 1) * (2 * z ^ 4 - 1)) ^ 2 := by
  linear_combination 4 * hp

end ECDLP.R325J0
