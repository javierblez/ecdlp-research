import Mathlib.Tactic

namespace ECDLP.R277J0

/-- Exact j=0 doubling ordinate numerator:
    `8 * y^3 * y2 = x^6 + 20 * b * x^3 - 8 * b^2`. -/
theorem j0_double_y_num {R : Type*} [CommRing R]
    (x y b x2 y2 : R)
    (hc : y ^ 2 = x ^ 3 + b)
    (hx : 4 * y ^ 2 * x2 = x * (x ^ 3 - 8 * b))
    (hy : 2 * y * (y2 + y) = 3 * x ^ 2 * (x - x2)) :
    8 * y ^ 3 * y2 = x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 := by
  linear_combination 4 * y ^ 2 * hy - 3 * x ^ 2 * hx + (12 * x ^ 3 - 8 * y ^ 2 - 8 * (x ^ 3 + b)) * hc

end ECDLP.R277J0
