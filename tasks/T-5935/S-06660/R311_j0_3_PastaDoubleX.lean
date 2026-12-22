import Mathlib.Tactic

namespace ECDLP.R311J0

/-- Exact Pasta (`y^2 = x^3 + 5`) doubling `x`-coordinate numerator identity `4*y^2*x_{2P} = x*(x^3 - 40)`. -/
theorem j0_pasta_double_x_num {R : Type*} [CommRing R]
    (x y : R) (hcur : y ^ 2 = x ^ 3 + 5) :
    (3 * x ^ 2) ^ 2 - 8 * x * y ^ 2 = x * (x ^ 3 - 40) := by
  linear_combination -8 * x * hcur

end ECDLP.R311J0
