import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R213_j0_1

/-- Twisted Edwards point negation (-x, y) preserves a*x^2 + y^2 = 1 + d*x^2*y^2
    over any CommRing. -/
theorem edwards_neg_on_curve {R : Type*} [CommRing R] (a d x y : R)
    (h : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    a * (-x) ^ 2 + y ^ 2 = 1 + d * (-x) ^ 2 * y ^ 2 := by
  linear_combination h

end R213_j0_1
