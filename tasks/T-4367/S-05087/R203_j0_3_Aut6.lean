import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R203_j0_3

/-- Order-6 automorphism (x, y) -> (w*x, -y) preserves y^2 = x^3 + b
    whenever w^3 = 1 over any CommRing. -/
theorem j0_cm_aut6_invariant {R : Type*} [CommRing R] (b x y w : R)
    (hcurve : y ^ 2 = x ^ 3 + b) (hw : w ^ 3 = 1) :
    (-y) ^ 2 = (w * x) ^ 3 + b := by
  linear_combination hcurve - x ^ 3 * hw

end R203_j0_3
