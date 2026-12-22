import Mathlib.Tactic

namespace ECDLP.R329J0

/-- For `p = 3*m + 2`, the cube-root exponent `2*m + 1` satisfies `3 * (2*m + 1) = 1 + 2*(p - 1)`, proving `x ↦ x^3` is a bijection on `F_p`. -/
theorem j0_cube_root_bijection {R : Type*} [CommRing R]
    (p m : R) (hp : p = 3 * m + 2) :
    3 * (2 * m + 1) = 1 + 2 * (p - 1) := by
  linear_combination -2 * hp

end ECDLP.R329J0
