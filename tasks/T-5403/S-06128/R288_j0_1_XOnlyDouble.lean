import Mathlib.Tactic

namespace ECDLP.R288J0

/-- Brier-Joye y-free x-only doubling on j=0 Weierstrass curves `y^2 = x^3 + b`:
    `4 * (x^3 + b) * x2 = x^4 - 8 * b * x`. -/
theorem j0_xonly_double {R : Type*} [CommRing R]
    (x y b x2 : R)
    (hc : y ^ 2 = x ^ 3 + b)
    (hd : 4 * y ^ 2 * x2 = x ^ 4 - 8 * b * x) :
    4 * (x ^ 3 + b) * x2 = x ^ 4 - 8 * b * x := by
  rw [← hc]
  exact hd

end ECDLP.R288J0
