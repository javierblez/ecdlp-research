import Mathlib.Tactic

namespace ECDLP.R267J0

/-- BLS24 exact Eisenstein CM norm polynomial identity (`4 * p = t^2 + 3 * y^2`):
    given `3 * p = (u - 1)^2 * (u^8 - u^4 + 1) + 3 * u` and `t = u + 1`,
    we have `12 * p = 3 * t^2 + ((u - 1) * (2 * u^4 - 1))^2`. -/
theorem bls24_cm_norm_poly {R : Type*} [CommRing R]
    (u p t : R)
    (hp : 3 * p = (u - 1) ^ 2 * (u ^ 8 - u ^ 4 + 1) + 3 * u)
    (ht : t = u + 1) :
    12 * p = 3 * t ^ 2 + ((u - 1) * (2 * u ^ 4 - 1)) ^ 2 := by
  rw [ht]
  linear_combination 4 * hp

end ECDLP.R267J0
