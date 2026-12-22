import Mathlib.Tactic

namespace ECDLP.R275J0

/-- Exact factorization of the j=0 3-division polynomial `psi_3(x) = 3*x^4 + 12*b*x = 3*x*(x^3 + 4*b)`,
    exposing the inflection roots `x = 0` and `x^3 = -4*b`. -/
theorem j0_psi3_factor {R : Type*} [CommRing R]
    (x b : R) :
    3 * x ^ 4 + 12 * b * x = 3 * x * (x ^ 3 + 4 * b) := by
  ring

end ECDLP.R275J0
