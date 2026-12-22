import Mathlib.Tactic

namespace ECDLP.R292J0

/-- Exact `F_{p^6} -> F_{p^2}` cubic norm / inversion adjugate identity under `v^3 = xi`. -/
theorem j0_fp6_norm_cubic {R : Type*} [CommRing R]
    (a0 a1 a2 v xi : R)
    (hv : v ^ 3 = xi) :
    (a0 + a1 * v + a2 * v ^ 2) *
      ((a0 ^ 2 - xi * a1 * a2) + (xi * a2 ^ 2 - a0 * a1) * v + (a1 ^ 2 - a0 * a2) * v ^ 2) =
      a0 ^ 3 + xi * a1 ^ 3 + xi ^ 2 * a2 ^ 3 - 3 * xi * a0 * a1 * a2 := by
  linear_combination (a1 ^ 3 - 2 * a0 * a1 * a2 + xi * a2 ^ 3 + (a1 ^ 2 * a2 - a0 * a2 ^ 2) * v) * hv

end ECDLP.R292J0
