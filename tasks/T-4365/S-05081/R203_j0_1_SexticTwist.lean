import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R203_j0_1

/-- Sextic twist isomorphism on j=0 elliptic curves:
    if y^2 = x^3 + b, then (u^3*y)^2 = (u^2*x)^3 + b*u^6 over any CommRing. -/
theorem j0_sextic_twist_iso {R : Type*} [CommRing R] (b x y u : R)
    (hcurve : y ^ 2 = x ^ 3 + b) :
    (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + b * u ^ 6 := by
  linear_combination u ^ 6 * hcurve

end R203_j0_1
