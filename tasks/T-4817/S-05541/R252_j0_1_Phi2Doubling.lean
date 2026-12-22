import Mathlib.Tactic

namespace ECDLP.R252J0

/-- Exact j=0 doubling abscissa numerator `phi_2(x) = x^4 - 8*b*x`:
    for `y^2 = x^3 + b`, `(3*x^2)^2 - 2*x*(4*y^2) = x^4 - 8*b*x`. -/
theorem j0_phi2_doubling_num {R : Type*} [CommRing R]
    (x y b : R)
    (hE : y ^ 2 = x ^ 3 + b) :
    (3 * x ^ 2) ^ 2 - 2 * x * (4 * y ^ 2) = x ^ 4 - 8 * b * x := by
  linear_combination -8 * x * hE

end ECDLP.R252J0
