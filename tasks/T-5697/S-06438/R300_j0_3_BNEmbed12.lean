import Mathlib.Tactic

namespace ECDLP.R300J0

/-- Exact `k = 12` embedding-degree factorization `Phi_12(6*u^2) = r_BN(u) * r_BN(-u)` for all BN curves. -/
theorem j0_bn_embed12_factor {R : Type*} [CommRing R] (u : R) :
    (6 * u ^ 2) ^ 4 - (6 * u ^ 2) ^ 2 + 1 =
      (36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1) *
      (36 * u ^ 4 - 36 * u ^ 3 + 18 * u ^ 2 - 6 * u + 1) := by
  ring

end ECDLP.R300J0
