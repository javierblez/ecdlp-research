import Mathlib.Tactic

namespace ECDLP.R320J0

/-- Any root of the `j = 0` 4-torsion polynomial `x^6 + 20*b*x^3 - 8*b^2 = 0` doubles to an exact 2-torsion point `phi_2(x)^3 + 64*b*(x^3 + b)^3 = 0`. -/
theorem j0_divpoly4_to_2torsion {R : Type*} [CommRing R]
    (x b : R) (h : x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 = 0) :
    (x ^ 4 - 8 * b * x) ^ 3 + 64 * b * (x ^ 3 + b) ^ 3 = 0 := by
  linear_combination (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) * h

end ECDLP.R320J0
