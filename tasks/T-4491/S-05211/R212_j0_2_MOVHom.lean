import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Group

namespace R212_j0_2

/-- Target-group exponent homomorphism g^(a + b) = g^a * g^b over any CommGroup GT. -/
theorem mov_pairing_zpow_add {GT : Type*} [CommGroup GT] (g : GT) (a b : ℤ) :
    g ^ (a + b) = g ^ a * g ^ b := by
  rw [zpow_add]

end R212_j0_2
