import Mathlib.Tactic

namespace ECDLP.R277J0

/-- Exact j=0 doubling abscissa numerator:
    on `y^2 = x^3 + b`, `4*y^2*x2 = 9*x^4 - 8*x*y^2` simplifies to `4*y^2*x2 = x*(x^3 - 8*b)`. -/
theorem j0_double_x_num {R : Type*} [CommRing R]
    (x y b x2 : R)
    (hc : y ^ 2 = x ^ 3 + b)
    (hx : 4 * y ^ 2 * x2 = 9 * x ^ 4 - 8 * x * y ^ 2) :
    4 * y ^ 2 * x2 = x * (x ^ 3 - 8 * b) := by
  linear_combination hx - 8 * x * hc

end ECDLP.R277J0
