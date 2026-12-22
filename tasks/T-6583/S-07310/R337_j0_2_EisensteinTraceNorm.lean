import Mathlib.Tactic

namespace ECDLP.R337J0

/-- Exact Eisenstein Frobenius order formula `N(pi - 1) = N(pi) + 1 - Tr(pi)` for `pi = a + b*w`. -/
theorem j0_eisenstein_frob_order {R : Type*} [CommRing R] (a b : R) :
    (a - 1) ^ 2 - (a - 1) * b + b ^ 2 = (a ^ 2 - a * b + b ^ 2) + 1 - (2 * a - b) := by
  ring

end ECDLP.R337J0
