import Mathlib.Tactic

namespace ECDLP.R245J0

/-- Cleared-denominator Velu 3-isogeny equation on j=0 curves `y^2 = x^3 + b`:
    with `Xn = x^3 + 4*b` and `Yn = y * (x^3 - 8*b)`,
    we have `Yn^2 - Xn^3 = -27 * b * x^6`, proving `Y^2 = X^3 - 27*b`. -/
theorem velu3_j0_curve_eq {R : Type*} [CommRing R]
    (x y b : R)
    (hE : y ^ 2 = x ^ 3 + b) :
    (y * (x ^ 3 - 8 * b)) ^ 2 - (x ^ 3 + 4 * b) ^ 3 = -27 * b * x ^ 6 := by
  linear_combination (x ^ 3 - 8 * b) ^ 2 * hE

end ECDLP.R245J0
