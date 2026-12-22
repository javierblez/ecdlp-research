import Mathlib.Tactic

namespace ECDLP.R293J0

/-- Exact `F_{p^{12}} / F_{p^6}` conjugate norm `(a + b*w)*(a - b*w) = a^2 - v*b^2` under `w^2 = v`. -/
theorem j0_fp12_conj_norm {R : Type*} [CommRing R]
    (a b w v : R) (hw : w ^ 2 = v) :
    (a + b * w) * (a - b * w) = a ^ 2 - v * b ^ 2 := by
  linear_combination -b ^ 2 * hw

end ECDLP.R293J0
