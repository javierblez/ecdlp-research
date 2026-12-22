import Mathlib.Tactic

namespace ECDLP.R287J0

/-- Norm invariance of Eisenstein integers `Z[omega]` under multiplication by unit `omega`
    `(a, b) |-> (-b, a - b)` and unit norm `N(1 + omega) = 1`. -/
theorem j0_eisenstein_unit_norm {R : Type*} [CommRing R]
    (a b : R) :
    ((-b) ^ 2 - (-b) * (a - b) + (a - b) ^ 2 = a ^ 2 - a * b + b ^ 2) ∧
    ((1 : R) ^ 2 - 1 * 1 + 1 ^ 2 = 1) := by
  exact ⟨by ring, by ring⟩

end ECDLP.R287J0
