import Mathlib.Tactic

namespace ECDLP.R295J0

/-- Inverse birational map from `j = 0` Short-Weierstrass `v^2 = u^3 - 432 * c^2` to Fermat cubic `X^3 + Y^3 = c * Z^3`. -/
theorem j0_weierstrass_to_fermat {R : Type*} [CommRing R]
    (u v c : R) (h : v ^ 2 = u ^ 3 - 432 * c ^ 2) :
    (36 * c + v) ^ 3 + (36 * c - v) ^ 3 = c * (6 * u) ^ 3 := by
  linear_combination 216 * c * h

end ECDLP.R295J0
