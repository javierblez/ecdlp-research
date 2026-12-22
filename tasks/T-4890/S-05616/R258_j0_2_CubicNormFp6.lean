import Mathlib.Tactic

namespace ECDLP.R258J0

/-- Cubic norm cofactor identity in `F_{p^6} = F_{p^2}[v] / (v^3 - xi)`:
    given `v^3 = xi`, multiplying `a0 + a1*v + a2*v^2` by its cofactor
    `(a0^2 - xi*a1*a2) + (xi*a2^2 - a0*a1)*v + (a1^2 - a0*a2)*v^2`
    yields the base-field norm `a0^3 + xi*a1^3 + xi^2*a2^3 - 3*xi*a0*a1*a2`. -/
theorem fp6_cubic_norm_cofactor {R : Type*} [CommRing R]
    (a0 a1 a2 v xi : R)
    (hv3 : v ^ 3 = xi) :
    (a0 + a1 * v + a2 * v ^ 2) *
      ((a0 ^ 2 - xi * a1 * a2) + (xi * a2 ^ 2 - a0 * a1) * v + (a1 ^ 2 - a0 * a2) * v ^ 2) =
    a0 ^ 3 + xi * a1 ^ 3 + xi ^ 2 * a2 ^ 3 - 3 * xi * a0 * a1 * a2 := by
  linear_combination
    (a1 ^ 3 - 2 * a0 * a1 * a2 + xi * a2 ^ 3 + a2 * (a1 ^ 2 - a0 * a2) * v) * hv3

end ECDLP.R258J0
