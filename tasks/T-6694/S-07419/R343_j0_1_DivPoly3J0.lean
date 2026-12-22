import Mathlib.Tactic

namespace ECDLP.R343J0

/-- Exact 3-division polynomial factorization on $j = 0$: $\psi_3(x) = 3 x^4 + 12 b x = 3 x (x^3 + 4 b)$. -/
theorem j0_divpoly3_factor {R : Type*} [CommRing R] (x b : R) :
    3 * x ^ 4 + 12 * b * x = 3 * x * (x ^ 3 + 4 * b) := by
  ring

end ECDLP.R343J0
