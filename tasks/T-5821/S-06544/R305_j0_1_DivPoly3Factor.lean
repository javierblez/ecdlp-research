import Mathlib.Tactic

namespace ECDLP.R305J0

/-- Exact 3-division polynomial `psi_3(x) = 3*x*(x^3 + 4*b)` characterization `4*y^2*(x_{2P} - x) = -psi_3(x)` on `j = 0`. -/
theorem j0_divpoly3_char {R : Type*} [CommRing R]
    (x y b : R) (h : y ^ 2 = x ^ 3 + b) :
    (3 * x ^ 2) ^ 2 - 8 * x * y ^ 2 - 4 * x * y ^ 2 = -(3 * x * (x ^ 3 + 4 * b)) := by
  linear_combination -12 * x * h

end ECDLP.R305J0
