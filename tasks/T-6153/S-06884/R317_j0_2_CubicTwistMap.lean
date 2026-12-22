import Mathlib.Tactic

namespace ECDLP.R317J0

/-- Exact cubic twist isomorphism `E_b -> E_{b*c^2}` for `j = 0` curves via `(x, y) -> (u^2*x, c*y)` with `u^3 = c`. -/
theorem j0_cubic_twist_map {R : Type*} [CommRing R]
    (x y b c u : R) (hcur : y ^ 2 = x ^ 3 + b) (hc : u ^ 3 = c) :
    (c * y) ^ 2 = (u ^ 2 * x) ^ 3 + b * c ^ 2 := by
  linear_combination c ^ 2 * hcur - x ^ 3 * (u ^ 3 + c) * hc

end ECDLP.R317J0
