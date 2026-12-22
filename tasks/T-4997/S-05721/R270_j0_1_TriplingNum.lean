import Mathlib.Tactic

namespace ECDLP.R270J0

/-- Exact j=0 Weierstrass point-tripling abscissa numerator `psi_3^2 * x - psi_2 * psi_4`:
    for `y^2 = x^3 + b`, `(3*x*(x^3 + 4*b))^2 * x - (2*y)*(4*y*(x^6 + 20*b*x^3 - 8*b^2)) =
    x^9 - 96*b*x^6 + 48*b^2*x^3 + 64*b^3`. -/
theorem j0_tripling_abscissa_num {R : Type*} [CommRing R]
    (x y b : R)
    (hE : y ^ 2 = x ^ 3 + b) :
    (3 * x * (x ^ 3 + 4 * b)) ^ 2 * x - (2 * y) * (4 * y * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2)) =
      x ^ 9 - 96 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3 := by
  linear_combination -8 * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) * hE

end ECDLP.R270J0
