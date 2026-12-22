import Mathlib.Tactic

namespace ECDLP.R266J0

/-- Barreto-Naehrig exact Eisenstein CM norm (`4 * p(u) = t(u)^2 + 3 * y(u)^2`):
    `4*(36u^4 + 36u^3 + 24u^2 + 6u + 1) = (6u^2 + 1)^2 + 3*(6u^2 + 4u + 1)^2`. -/
theorem bn_cm_norm_poly {R : Type*} [CommRing R]
    (u : R) :
    4 * (36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1) =
      (6 * u ^ 2 + 1) ^ 2 + 3 * (6 * u ^ 2 + 4 * u + 1) ^ 2 := by
  ring

end ECDLP.R266J0
