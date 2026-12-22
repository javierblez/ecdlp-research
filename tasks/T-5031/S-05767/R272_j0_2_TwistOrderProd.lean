import Mathlib.Tactic

namespace ECDLP.R272J0

/-- Quadratic-twist and cubic-twist group-order pairing sums on j=0 curves:
    `(p+1-t) + (p+1+t) = 2*(p+1)` and `(2*(p+1)-(t+3y)) + (2*(p+1)-(t-3y)) = 4*(p+1) - 2*t`. -/
theorem j0_twist_order_pair_sums {R : Type*} [CommRing R]
    (p t y : R) :
    ((p + 1 - t) + (p + 1 + t) = 2 * (p + 1)) ∧
    ((2 * (p + 1) - (t + 3 * y)) + (2 * (p + 1) - (t - 3 * y)) = 4 * (p + 1) - 2 * t) := by
  exact ⟨by ring, by ring⟩

end ECDLP.R272J0
