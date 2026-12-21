import Mathlib.Tactic.Ring

namespace R204_1

/-- 2-element Montgomery batch inversion identity: inverting a*b once yields
    a^(-1) = b * (a*b)^(-1) and b^(-1) = a * (a*b)^(-1). -/
theorem batch_inv_two (a b inv_ab : ℤ) :
    a * (b * inv_ab) = (a * b) * inv_ab ∧ b * (a * inv_ab) = (a * b) * inv_ab := by
  exact ⟨by ring, by ring⟩

end R204_1
