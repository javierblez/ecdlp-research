import Mathlib.Tactic

namespace J0MillerConst

theorem j0_miller_sparse_const {R : Type*} [CommRing R]
    (xT yT b : R) (hon : yT ^ 2 = xT ^ 3 + b) :
    3 * xT ^ 3 - 2 * yT ^ 2 = yT ^ 2 - 3 * b := by
  linear_combination -3 * hon

end J0MillerConst
