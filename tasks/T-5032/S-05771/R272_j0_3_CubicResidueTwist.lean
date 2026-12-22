import Mathlib.Tactic

namespace ECDLP.R272J0

/-- Sextic-twist isomorphism map `(x, y) |-> (u^2 * x, u^3 * y)` between `y^2 = x^3 + b`
    and its sextic twist `Y^2 = X^3 + b * u^6`. -/
theorem j0_sextic_twist_iso {R : Type*} [CommRing R]
    (x y b u : R)
    (hcurve : y ^ 2 = x ^ 3 + b) :
    (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + b * u ^ 6 := by
  linear_combination u ^ 6 * hcurve

end ECDLP.R272J0
