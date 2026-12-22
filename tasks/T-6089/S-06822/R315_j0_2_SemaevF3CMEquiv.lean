import Mathlib.Tactic

namespace ECDLP.R315J0

/-- Exact `j = 0` CM `mu_3`-equivariance of Semaev `f_3`: `f_3(w*x1, w*x2, w*x3) = w * f_3(x1, x2, x3)` for `w^3 = 1`. -/
theorem j0_semaev_f3_cm_equiv {R : Type*} [CommRing R]
    (x1 x2 x3 b w : R) (hw : w ^ 3 = 1) :
    ((w * x1) * (w * x2) + (w * x1) * (w * x3) + (w * x2) * (w * x3)) ^ 2 -
      4 * (w * x1 + w * x2 + w * x3) * ((w * x1) * (w * x2) * (w * x3) + b) =
      w * ((x1 * x2 + x1 * x3 + x2 * x3) ^ 2 - 4 * (x1 + x2 + x3) * (x1 * x2 * x3 + b)) := by
  linear_combination
    (w * (x1 * x2 + x1 * x3 + x2 * x3) ^ 2 - 4 * w * (x1 + x2 + x3) * (x1 * x2 * x3)) * hw

end ECDLP.R315J0
