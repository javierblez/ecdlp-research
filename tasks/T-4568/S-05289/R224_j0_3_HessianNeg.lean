import Mathlib.Tactic

namespace J0HessianNegSym

theorem hessian_neg_symmetry {R : Type*} [CommRing R] (d x y z : R) :
    y ^ 3 + x ^ 3 + z ^ 3 - 3 * d * y * x * z =
    x ^ 3 + y ^ 3 + z ^ 3 - 3 * d * x * y * z := by
  ring

end J0HessianNegSym
