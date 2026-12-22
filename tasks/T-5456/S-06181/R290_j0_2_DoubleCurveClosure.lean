import Mathlib.Tactic

namespace ECDLP.R290J0

/-- Exact j=0 doubling curve-closure polynomial identity (`omega_2^2 = phi_2^3 + b * (psi_2^2)^3`):
    `(x^6 + 20*b*x^3 - 8*b^2)^2 = (x^4 - 8*b*x)^3 + 64 * b * (x^3 + b)^3`. -/
theorem j0_double_curve_closure {R : Type*} [CommRing R]
    (x b : R) :
    (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) ^ 2 =
      (x ^ 4 - 8 * b * x) ^ 3 + 64 * b * (x ^ 3 + b) ^ 3 := by
  ring

end ECDLP.R290J0
