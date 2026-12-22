import Mathlib.Tactic

namespace ECDLP.R257J0

/-- Exact birational map from the twisted Fermat-Hessian cubic `X^3 + Y^3 + d * Z^3 = 0`
    to the j=0 Weierstrass curve `y^2 = x^3 - 432 * d^2` (cleared denominators):
    `(36*d*(X - Y))^2 * (X + Y) - ((-12*d*Z)^3 - 432*d^2*(X + Y)^3) = 1728*d^2*(X^3 + Y^3 + d*Z^3)`. -/
theorem hessian_to_j0_weierstrass {R : Type*} [CommRing R]
    (X Y Z d : R) :
    (36 * d * (X - Y)) ^ 2 * (X + Y) - ((-12 * d * Z) ^ 3 - 432 * d ^ 2 * (X + Y) ^ 3) =
      1728 * d ^ 2 * (X ^ 3 + Y ^ 3 + d * Z ^ 3) := by
  ring

end ECDLP.R257J0
