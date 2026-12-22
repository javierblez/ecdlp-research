import Mathlib.Tactic

namespace ECDLP.R305J0

/-- Exact `mu_3` CM equivariance `psi_3(w*x) = w * psi_3(x)` under `w^3 = 1` on `j = 0` curves. -/
theorem j0_divpoly3_cm_orbit {R : Type*} [CommRing R]
    (x b w : R) (hw : w ^ 3 = 1) :
    3 * (w * x) * ((w * x) ^ 3 + 4 * b) = w * (3 * x * (x ^ 3 + 4 * b)) := by
  linear_combination 3 * w * x ^ 4 * hw

end ECDLP.R305J0
