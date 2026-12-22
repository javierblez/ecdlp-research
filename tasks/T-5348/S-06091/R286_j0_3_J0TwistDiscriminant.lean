import Mathlib.Tactic

namespace ECDLP.R286J0

/-- Weight-12 modular scaling of the j=0 Weierstrass discriminant `Delta = -432 * b^2`
    under sextic twist `b |-> b * u^6`. -/
theorem j0_discriminant_weight12 {R : Type*} [CommRing R]
    (b u : R) :
    -432 * (b * u ^ 6) ^ 2 = u ^ 12 * (-432 * b ^ 2) := by
  ring

end ECDLP.R286J0
