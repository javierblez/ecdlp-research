import Mathlib.Tactic

namespace ECDLP.R257J0

/-- Inverse birational map from the j=0 Weierstrass curve `y^2 = x^3 - 432 * d^2`
    to the twisted Fermat-Hessian cubic `X^3 + Y^3 + d * Z^3 = 0`:
    setting `X = 36*d + y`, `Y = 36*d - y`, `Z = -6*x` yields
    `X^3 + Y^3 + d * Z^3 = 216 * d * (y^2 - (x^3 - 432 * d^2))`. -/
theorem j0_weierstrass_to_hessian {R : Type*} [CommRing R]
    (x y d : R) :
    (36 * d + y) ^ 3 + (36 * d - y) ^ 3 + d * (-6 * x) ^ 3 =
      216 * d * (y ^ 2 - (x ^ 3 - 432 * d ^ 2)) := by
  ring

end ECDLP.R257J0
