import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R209_j0_3

/-- Non-zero 3-torsion root characterization on j=0 curves:
    x^3 = -4*b -> 3*x^4 + 12*b*x = 0 over any CommRing. -/
theorem divpoly3_j0_cube_root {R : Type*} [CommRing R] (b x : R) (hx : x ^ 3 = -4 * b) :
    3 * x ^ 4 + 12 * b * x = 0 := by
  linear_combination 3 * x * hx

end R209_j0_3
