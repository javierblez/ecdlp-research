import Mathlib.Tactic

namespace ECDLP.R252J0

/-- Exact j=0 4-division polynomial factor `psi_4 / (4*y) = x^6 + 20*b*x^3 - 8*b^2`:
    for `y^2 = x^3 + b`, the cleared-denominator doubling ordinate `8*y^3 * y(2*P)` equals
    `x^6 + 20*b*x^3 - 8*b^2`, vanishing precisely on primitive 4-torsion points. -/
theorem j0_psi4_doubling_y_num {R : Type*} [CommRing R]
    (x y b : R)
    (hE : y ^ 2 = x ^ 3 + b) :
    3 * x ^ 2 * (4 * x * y ^ 2 - (x ^ 4 - 8 * b * x)) - 8 * y ^ 4 =
      x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 := by
  have h4 : y ^ 4 = (x ^ 3 + b) ^ 2 := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hE]
  rw [h4, hE]
  ring

end ECDLP.R252J0
