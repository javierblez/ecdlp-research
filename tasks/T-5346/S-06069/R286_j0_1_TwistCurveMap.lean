import Mathlib.Tactic

namespace ECDLP.R286J0

/-- Quadratic twist isomorphism `(x, y) |-> (d*x, d*s*y)` between `y^2 = x^3 + b`
    and `Y^2 = X^3 + b*d^3` when `s^2 = d`. -/
theorem j0_quad_twist_iso {R : Type*} [CommRing R]
    (x y b d s : R)
    (hc : y ^ 2 = x ^ 3 + b)
    (hs : s ^ 2 = d) :
    (d * s * y) ^ 2 = (d * x) ^ 3 + b * d ^ 3 := by
  linear_combination d ^ 3 * hc + d ^ 2 * y ^ 2 * hs

end ECDLP.R286J0
