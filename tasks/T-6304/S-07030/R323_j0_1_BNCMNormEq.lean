import Mathlib.Tactic

namespace ECDLP.R323J0

/-- Exact Barreto-Naehrig (BN) `j = 0` CM norm equation `4*p(u) - t(u)^2 = 3*(6*u^2 + 4*u + 1)^2`. -/
theorem j0_bn_cm_norm_eq {R : Type*} [CommRing R] (u : R) :
    4 * (36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1) - (6 * u ^ 2 + 1) ^ 2 =
      3 * (6 * u ^ 2 + 4 * u + 1) ^ 2 := by
  ring

end ECDLP.R323J0
