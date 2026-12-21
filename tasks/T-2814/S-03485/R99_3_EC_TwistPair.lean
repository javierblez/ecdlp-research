import Mathlib

namespace R99_3_EC_TwistPair

/-- Exact parity of `#E(F_p) + #E'(F_p)`: `2 ∣ ((p + 1 - t) + (p + 1 + t))`. -/
theorem twist_order_sum_even (p t : ℤ) :
    2 ∣ ((p + 1 - t) + (p + 1 + t)) := by
  refine ⟨p + 1, ?_⟩
  ring

end R99_3_EC_TwistPair
