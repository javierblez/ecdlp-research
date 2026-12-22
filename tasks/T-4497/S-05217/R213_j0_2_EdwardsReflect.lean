import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R213_j0_2

/-- Twisted Edwards 2-torsion reflection (x, -y) preserves a*x^2 + y^2 = 1 + d*x^2*y^2
    over any CommRing. -/
theorem edwards_reflect_y {R : Type*} [CommRing R] (a d x y : R)
    (h : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    a * x ^ 2 + (-y) ^ 2 = 1 + d * x ^ 2 * (-y) ^ 2 := by
  linear_combination h

end R213_j0_2
