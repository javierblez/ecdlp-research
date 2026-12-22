import Mathlib.Tactic

namespace ECDLP.R297J0

/-- Exact Eisenstein norm `N(a + b*w) = a^2 - a*b + b^2` multiplicativity for `j = 0` CM endomorphism ring `Z[w]`. -/
theorem j0_eis_norm_mul {R : Type*} [CommRing R]
    (a1 b1 a2 b2 : R) :
    (a1 ^ 2 - a1 * b1 + b1 ^ 2) * (a2 ^ 2 - a2 * b2 + b2 ^ 2) =
      (a1 * a2 - b1 * b2) ^ 2 - (a1 * a2 - b1 * b2) * (a1 * b2 + b1 * a2 - b1 * b2) +
      (a1 * b2 + b1 * a2 - b1 * b2) ^ 2 := by
  ring

end ECDLP.R297J0
