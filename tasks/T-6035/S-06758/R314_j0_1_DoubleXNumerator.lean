import Mathlib.Tactic

namespace ECDLP.R314J0

/-- Exact `j = 0` doubling `x`-coordinate numerator `4 * y^2 * x_{2P} = x * (x^3 - 8 * b)`. -/
theorem j0_double_x_numerator {R : Type*} [CommRing R]
    (x y b lam x2 : R)
    (hcur : y ^ 2 = x ^ 3 + b)
    (hlam : 2 * y * lam = 3 * x ^ 2)
    (hx2 : x2 = lam ^ 2 - 2 * x) :
    4 * y ^ 2 * x2 = x * (x ^ 3 - 8 * b) := by
  linear_combination 4 * y ^ 2 * hx2 + (2 * y * lam + 3 * x ^ 2) * hlam - 8 * x * hcur

end ECDLP.R314J0
