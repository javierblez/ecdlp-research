import Mathlib.Tactic

namespace ECDLP.R290J0

/-- Completed-square form of the j=0 4-division polynomial factor `psi_4 / (4*y)`:
    `x^6 + 20*b*x^3 - 8*b^2 = (x^3 + 10*b)^2 - 108*b^2`. -/
theorem j0_psi4_completed_sq {R : Type*} [CommRing R]
    (x b : R) :
    x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 = (x ^ 3 + 10 * b) ^ 2 - 108 * b ^ 2 := by
  ring

end ECDLP.R290J0
