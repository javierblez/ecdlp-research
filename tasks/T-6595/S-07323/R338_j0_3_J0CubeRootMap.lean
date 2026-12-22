import Mathlib.Tactic

namespace ECDLP.R338J0

/-- Direct cube-root hash-to-curve identity on `j = 0` (`p = 2 mod 3`): `x^3 = u^2 - b` implies `u^2 = x^3 + b`. -/
theorem j0_cuberoot_map {R : Type*} [CommRing R] (x u b : R) (h : x ^ 3 = u ^ 2 - b) :
    u ^ 2 = x ^ 3 + b := by
  linear_combination -h

end ECDLP.R338J0
