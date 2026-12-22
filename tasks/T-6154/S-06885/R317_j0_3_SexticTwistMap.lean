import Mathlib.Tactic

namespace ECDLP.R317J0

/-- Exact sextic twist isomorphism `E_b -> E_{b*w}` (BN254 / BLS12-381 `G_2` twist) via `(x, y) -> (u^2*x, u^3*y)` with `u^6 = w`. -/
theorem j0_sextic_twist_map {R : Type*} [CommRing R]
    (x y b w u : R) (hcur : y ^ 2 = x ^ 3 + b) (hw : u ^ 6 = w) :
    (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + b * w := by
  linear_combination u ^ 6 * hcur + b * hw

end ECDLP.R317J0
