import Mathlib.Tactic

namespace ECDLP.R321J0

/-- Exact Eisenstein norm multiplicativity in `Z[w]` (`w^2 + w + 1 = 0`) for `j = 0` GLV endomorphism rings. -/
theorem j0_eisenstein_norm_mul {R : Type*} [CommRing R] (a1 b1 a2 b2 : R) :
    (a1 * a2 - b1 * b2) ^ 2 - (a1 * a2 - b1 * b2) * (a1 * b2 + b1 * a2 - b1 * b2) +
      (a1 * b2 + b1 * a2 - b1 * b2) ^ 2 =
      (a1 ^ 2 - a1 * b1 + b1 ^ 2) * (a2 ^ 2 - a2 * b2 + b2 ^ 2) := by
  ring

end ECDLP.R321J0
