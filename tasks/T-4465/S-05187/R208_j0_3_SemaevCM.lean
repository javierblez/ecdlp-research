import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R208_j0_3

def f3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 +
  (x1 * x2) ^ 2 - 4 * b * (x1 + x2)

/-- CM automorphism weight-1 equivariance of the j=0 Semaev 3rd summation polynomial:
    w^3 = 1 -> f3(w*x1, w*x2, w*x3) = w * f3(x1, x2, x3) over any CommRing. -/
theorem semaev_f3_cm_equiv {R : Type*} [CommRing R] (b x1 x2 x3 w : R) (hw : w ^ 3 = 1) :
    f3 b (w * x1) (w * x2) (w * x3) = w * f3 b x1 x2 x3 := by
  unfold f3
  linear_combination (w * ((x1 - x2) ^ 2 * x3 ^ 2 - 2 * x1 * x2 * (x1 + x2) * x3 + (x1 * x2) ^ 2)) * hw

end R208_j0_3
