import Mathlib.Tactic

namespace ECDLP.R274J0

/-- Inverse birational map from the j=0 Weierstrass curve `y^2 = x^3 - 432 * c^2`
    to the projective Fermat cubic `U^3 + V^3 = c * W^3` via `U = 36*c + y`, `V = 36*c - y`, `W = 6*x`. -/
theorem j0_weierstrass_to_fermat {R : Type*} [CommRing R]
    (x y c : R)
    (hw : y ^ 2 = x ^ 3 - 432 * c ^ 2) :
    (36 * c + y) ^ 3 + (36 * c - y) ^ 3 = c * (6 * x) ^ 3 := by
  linear_combination 216 * c * hw

end ECDLP.R274J0
