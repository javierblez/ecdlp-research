import Mathlib.Tactic

namespace ECDLP.R300J0

/-- Exact Barreto-Naehrig (BN) `j = 0` curve order `p + 1 - t = r` and `D = -3` CM norm equation `4*p - t^2 = 3*y^2`. -/
theorem j0_bn_order_cm {R : Type*} [CommRing R] (u : R) :
    ((36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1) + 1 - (6 * u ^ 2 + 1) =
      36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1) ∧
    (4 * (36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1) - (6 * u ^ 2 + 1) ^ 2 =
      3 * (6 * u ^ 2 + 4 * u + 1) ^ 2) := by
  constructor <;> ring

end ECDLP.R300J0
