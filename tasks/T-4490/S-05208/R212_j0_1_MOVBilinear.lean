import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Group

namespace R212_j0_1

/-- Target-group bilinearity exponent composition (g^a)^b = g^(a*b) over any CommGroup GT,
    underpinning the Weil/Tate pairing MOV reduction e(a•P, b•Q) = e(P, Q)^(a*b). -/
theorem mov_pairing_zpow_mul {GT : Type*} [CommGroup GT] (g : GT) (a b : ℤ) :
    (g ^ a) ^ b = g ^ (a * b) := by
  rw [← zpow_mul]

end R212_j0_1
