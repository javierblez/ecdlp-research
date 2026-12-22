import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R224_1

/-- Bulletproofs IPA scalar inner-product folding identity when u * v = 1:
    (u*a1 + v*a2)*(v*b1 + u*b2) = u^2*(a1*b2) + (a1*b1 + a2*b2) + v^2*(a2*b1). -/
theorem ipa_scalar_fold (a1 a2 b1 b2 u v : ℤ) (huv : u * v = 1) :
    (u * a1 + v * a2) * (v * b1 + u * b2) =
    u ^ 2 * (a1 * b2) + (a1 * b1 + a2 * b2) + v ^ 2 * (a2 * b1) := by
  linear_combination (a1 * b1 + a2 * b2) * huv

end R224_1
