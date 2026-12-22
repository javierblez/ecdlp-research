import Mathlib.Tactic

namespace ECDLP.R292J0

/-- Exact `F_{p^6} = F_{p^2}[v]/(v^3 - xi)` multiplication formula for BLS12-381 & BN254 pairing towers. -/
theorem j0_fp6_mul_expand {R : Type*} [CommRing R]
    (a0 a1 a2 b0 b1 b2 v xi : R)
    (hv : v ^ 3 = xi) :
    (a0 + a1 * v + a2 * v ^ 2) * (b0 + b1 * v + b2 * v ^ 2) =
      (a0 * b0 + xi * (a1 * b2 + a2 * b1)) +
      (a0 * b1 + a1 * b0 + xi * a2 * b2) * v +
      (a0 * b2 + a1 * b1 + a2 * b0) * v ^ 2 := by
  linear_combination (a1 * b2 + a2 * b1 + a2 * b2 * v) * hv

end ECDLP.R292J0
