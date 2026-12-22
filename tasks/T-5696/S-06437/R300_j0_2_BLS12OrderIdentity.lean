import Mathlib.Tactic

namespace ECDLP.R300J0

/-- Exact BLS12 `j = 0` curve order `3*(p + 1 - t) = (u - 1)^2 * r` and `D = -3` CM norm equation. -/
theorem j0_bls12_order_cm {R : Type*} [CommRing R] (u p : R)
    (hp : 3 * p = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) + 3 * u) :
    (3 * (p + 1 - (u + 1)) = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1)) ∧
    (3 * (4 * p - (u + 1) ^ 2) = ((u - 1) * (2 * u ^ 2 - 1)) ^ 2) := by
  constructor
  · linear_combination hp
  · linear_combination 4 * hp

end ECDLP.R300J0
