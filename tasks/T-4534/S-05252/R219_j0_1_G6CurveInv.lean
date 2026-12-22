import Mathlib.Tactic

namespace J0G6CurveInv

theorem j0_cube_root_curve_invariance {R : Type*} [CommRing R]
    (w x b : R) (hw : w ^ 2 + w + 1 = 0) :
    (w * x) ^ 3 + b = x ^ 3 + b := by
  have hw3 : w ^ 3 - 1 = 0 := by linear_combination (w - 1) * hw
  linear_combination x ^ 3 * hw3

end J0G6CurveInv
