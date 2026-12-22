import Mathlib.Tactic

namespace ECDLP.R295J0

/-- Projective birational map from Fermat cubic `X^3 + Y^3 = c * Z^3` to `j = 0` Short-Weierstrass `v^2 = u^3 - 432 * c^2`. -/
theorem j0_fermat_to_weierstrass {R : Type*} [CommRing R]
    (X Y Z c : R) (h : X ^ 3 + Y ^ 3 = c * Z ^ 3) :
    (36 * c * (X - Y)) ^ 2 * (X + Y) = (12 * c * Z) ^ 3 - 432 * c ^ 2 * (X + Y) ^ 3 := by
  linear_combination 1728 * c ^ 2 * h

end ECDLP.R295J0
