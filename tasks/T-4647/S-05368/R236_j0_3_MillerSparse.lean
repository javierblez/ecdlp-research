import Mathlib.Tactic

namespace J0MillerSparseLine

theorem j0_miller_sparse_tangent {R : Type*} [CommRing R]
    (xT yT xP yP b : R) (hon : yT ^ 2 = xT ^ 3 + b) :
    2 * yT * (yP - yT) - 3 * xT ^ 2 * (xP - xT) =
    2 * yT * yP - 3 * xT ^ 2 * xP + (yT ^ 2 - 3 * b) := by
  linear_combination -3 * hon

end J0MillerSparseLine
