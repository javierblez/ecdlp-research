import Mathlib.Tactic

namespace Fp6CubicProduct

theorem fp6_cubic_product {R : Type*} [CommRing R]
    (v xi a0 a1 a2 b0 b1 b2 : R) (hv : v ^ 3 = xi) :
    (a0 + a1 * v + a2 * v ^ 2) * (b0 + b1 * v + b2 * v ^ 2) =
    (a0 * b0 + (a1 * b2 + a2 * b1) * xi) +
    (a0 * b1 + a1 * b0 + a2 * b2 * xi) * v +
    (a0 * b2 + a1 * b1 + a2 * b0) * v ^ 2 := by
  linear_combination ((a1 * b2 + a2 * b1) + a2 * b2 * v) * hv

end Fp6CubicProduct
