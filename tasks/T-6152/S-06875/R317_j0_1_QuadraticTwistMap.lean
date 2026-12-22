import Mathlib.Tactic

namespace ECDLP.R317J0

/-- Exact quadratic twist isomorphism `E_b -> E_{b*d^3}` for `j = 0` curves via `(x, y) -> (d*x, d*s*y)` with `s^2 = d`. -/
theorem j0_quadratic_twist_map {R : Type*} [CommRing R]
    (x y b d s : R) (hcur : y ^ 2 = x ^ 3 + b) (hs : s ^ 2 = d) :
    (d * s * y) ^ 2 = (d * x) ^ 3 + b * d ^ 3 := by
  linear_combination d ^ 2 * y ^ 2 * hs + d ^ 3 * hcur

end ECDLP.R317J0
