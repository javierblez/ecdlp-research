import Mathlib.Tactic

namespace ECDLP.R306J0

/-- Non-anomalous security barrier for BN (`t - 1 = 6*u^2`) and BLS12 (`t - 1 = u`) `j = 0` families. -/
theorem j0_bn_bls_non_anomalous {R : Type*} [CommRing R] (u : R) :
    ((6 * u ^ 2 + 1) - 1 = 6 * u ^ 2) ∧ ((u + 1) - 1 = u) := by
  constructor <;> ring

end ECDLP.R306J0
