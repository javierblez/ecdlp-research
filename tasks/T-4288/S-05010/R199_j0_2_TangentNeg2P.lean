import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R199_j0_2

/-- Tangent line at P=(x1,y1) on y^2 = x^3 + b vanishes at -2P=(x3, y3)
    when 2*y1*lam = 3*x1^2, x3 = lam^2 - 2*x1, and y3 = lam*(x3 - x1) + y1. -/
theorem tangent_line_vanishes_at_neg2P {R : Type*} [CommRing R] (x1 y1 lam x3 y3 : R)
    (hlam : 2 * y1 * lam = 3 * x1 ^ 2) (_hx3 : x3 = lam ^ 2 - 2 * x1)
    (hy3 : y3 = lam * (x3 - x1) + y1) :
    2 * y1 * (y3 - y1) - 3 * x1 ^ 2 * (x3 - x1) = 0 := by
  linear_combination 2 * y1 * hy3 + (x3 - x1) * hlam

end R199_j0_2
