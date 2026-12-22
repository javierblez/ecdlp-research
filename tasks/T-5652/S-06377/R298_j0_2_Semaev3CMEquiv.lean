import Mathlib.Tactic

namespace ECDLP.R298J0

def f3 {R : Type*} [CommRing R] (x1 x2 x3 b : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * ((x1 + x2) * x1 * x2 + 2 * b) * x3 +
    ((x1 * x2) ^ 2 - 4 * b * (x1 + x2))

/-- Exact `j = 0` CM equivariance `f_3(w*x1, w*x2, w*x3, b) = w * f_3(x1, x2, x3, b)` under `w^3 = 1`. -/
theorem j0_semaev3_cm_equiv {R : Type*} [CommRing R] (x1 x2 x3 b w : R) (hw : w ^ 3 = 1) :
    f3 (w * x1) (w * x2) (w * x3) b = w * f3 x1 x2 x3 b := by
  unfold f3
  linear_combination
    ((x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 + x2) * x1 * x2 * x3 + (x1 * x2) ^ 2) * w * hw

end ECDLP.R298J0
