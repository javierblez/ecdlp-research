import Mathlib.Tactic

namespace ECDLP.R326J0

/-- Exact BLS48 (`k=48`, `j=0`) 256-bit-security CM norm equation `3 * (4*p - (z + 1)^2) = ((z - 1) * (2*z^8 - 1))^2`. -/
theorem j0_bls48_cm_norm_eq {R : Type*} [CommRing R]
    (p z : R) (hp : 3 * p = (z - 1) ^ 2 * (z ^ 16 - z ^ 8 + 1) + 3 * z) :
    3 * (4 * p - (z + 1) ^ 2) = ((z - 1) * (2 * z ^ 8 - 1)) ^ 2 := by
  linear_combination 4 * hp

end ECDLP.R326J0
