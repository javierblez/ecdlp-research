import Mathlib.Tactic

namespace J0HessianEisenstein

theorem hessian_eisenstein_split {R : Type*} [CommRing R]
    (w x y z : R) (hw : w ^ 2 + w + 1 = 0) :
    (x + w * y + w ^ 2 * z) * (x + w ^ 2 * y + w * z) =
    x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x := by
  have hw3 : w ^ 3 - 1 = 0 := by linear_combination (w - 1) * hw
  linear_combination (x * y + x * z + (w ^ 2 - w + 1) * y * z) * hw + (y ^ 2 + z ^ 2) * hw3

end J0HessianEisenstein
