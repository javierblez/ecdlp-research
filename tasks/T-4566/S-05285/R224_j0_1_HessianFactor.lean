import Mathlib.Tactic

namespace J0HessianCubicFactor

theorem hessian_cubic_factor {R : Type*} [CommRing R] (x y z : R) :
    x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z =
    (x + y + z) * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) := by
  ring

end J0HessianCubicFactor
