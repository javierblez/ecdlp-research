import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R207_j0_3

/-- CM automorphism equivariance of the degree-3 Velu isogeny numerator:
    w^3 = 1 -> (w * x)^3 + 4 * b = x^3 + 4 * b over any CommRing. -/
theorem velu_3isog_cm_equiv {R : Type*} [CommRing R] (b x w : R) (hw : w ^ 3 = 1) :
    (w * x) ^ 3 + 4 * b = x ^ 3 + 4 * b := by
  linear_combination x ^ 3 * hw

end R207_j0_3
