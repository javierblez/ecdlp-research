import Mathlib.Tactic

namespace ECDLP.R318J0

/-- Exact inverse birational map from `j=0` Weierstrass curve `Y^2 = X^3 - 432 * d^2` to twisted Fermat cubic `U^3 + V^3 = d * W^3`. -/
theorem weierstrass_j0_to_fermat {R : Type*} [CommRing R]
    (X Y d : R) (h : Y ^ 2 = X ^ 3 - 432 * d ^ 2) :
    (36 * d + Y) ^ 3 + (36 * d - Y) ^ 3 = d * (6 * X) ^ 3 := by
  linear_combination 216 * d * h

end ECDLP.R318J0
