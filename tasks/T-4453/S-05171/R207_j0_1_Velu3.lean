import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R207_j0_1

/-- Exact denominator-cleared degree-3 Velu isogeny curve preservation from
    E: y^2 = x^3 + b to E': Y^2 = X^3 - 27*b via X = (x^3 + 4*b)/x^2, Y = y*(x^3 - 8*b)/x^3
    over any CommRing. -/
theorem velu_3isog_j0_on_curve {R : Type*} [CommRing R] (b x y : R)
    (hcurve : y ^ 2 = x ^ 3 + b) :
    (y * (x ^ 3 - 8 * b)) ^ 2 = (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6 := by
  linear_combination (x ^ 3 - 8 * b) ^ 2 * hcurve

end R207_j0_1
