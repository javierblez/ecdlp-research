import Mathlib.Tactic

namespace ECDLP.R329J0

/-- Brahmagupta-Fibonacci norm multiplicativity in the supersingular Frobenius subring `Z[pi] ⊂ End(E)` (`pi^2 = -p`). -/
theorem j0_deuring_endo_norm {R : Type*} [CommRing R] (a1 b1 a2 b2 p : R) :
    (a1 * a2 - p * b1 * b2) ^ 2 + p * (a1 * b2 + b1 * a2) ^ 2 =
      (a1 ^ 2 + p * b1 ^ 2) * (a2 ^ 2 + p * b2 ^ 2) := by
  ring

end ECDLP.R329J0
