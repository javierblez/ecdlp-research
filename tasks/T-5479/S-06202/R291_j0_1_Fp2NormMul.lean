import Mathlib.Tactic

namespace ECDLP.R291J0

/-- Exact `F_{p^2}` norm multiplicativity for `F_p[u]/(u^2 - beta)` (used in BLS12-381 & BN254 `F_{p^2}` arithmetic). -/
theorem j0_fp2_norm_mul {R : Type*} [CommRing R]
    (a1 b1 a2 b2 beta : R) :
    (a1 ^ 2 - beta * b1 ^ 2) * (a2 ^ 2 - beta * b2 ^ 2) =
      (a1 * a2 + beta * b1 * b2) ^ 2 - beta * (a1 * b2 + a2 * b1) ^ 2 := by
  ring

end ECDLP.R291J0
