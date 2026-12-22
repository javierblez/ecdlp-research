import Mathlib.Tactic

namespace ECDLP.R248J0

/-- Projective point-at-infinity preservation for RCB j=0 doubling:
    at `(X, Y, Z) = (0, Y, 0)`, the complete doubling outputs `(0, Y^4, 0)` without branching. -/
theorem rcb_j0_infinity_preserved {R : Type*} [CommRing R]
    (Y b : R) :
    (2 * (0 : R) * Y * (Y ^ 2 - 9 * b * (0 : R) ^ 2) = 0) ∧
    (Y ^ 4 + 18 * b * Y ^ 2 * (0 : R) ^ 2 - 27 * b ^ 2 * (0 : R) ^ 4 = Y ^ 4) ∧
    (8 * Y ^ 3 * (0 : R) = 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

end ECDLP.R248J0
