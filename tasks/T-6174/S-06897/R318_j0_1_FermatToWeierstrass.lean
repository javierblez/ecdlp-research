import Mathlib.Tactic

namespace ECDLP.R318J0

/-- Exact birational map from twisted Fermat cubic `U^3 + V^3 = d * W^3` to `j=0` Weierstrass curve `Y^2 = X^3 - 432 * d^2`. -/
theorem fermat_to_weierstrass_j0 {R : Type*} [CommRing R]
    (U V W d : R) (h : U ^ 3 + V ^ 3 = d * W ^ 3) :
    (36 * d * (U - V)) ^ 2 * (U + V) = (12 * d * W) ^ 3 - 432 * d ^ 2 * (U + V) ^ 3 := by
  linear_combination 1728 * d ^ 2 * h

end ECDLP.R318J0
