import Mathlib.Tactic

namespace ECDLP.R264J0

/-- Cleared-denominator product `64 * (x1^3 + b) * (x2^3 + b)` for `x1 + x2 = -1`, `z = x1 - x2`:
    `64 * (x1^3 + b) * (x2^3 + b) = (1 - z^2)^3 - 16 * b * (1 + 3 * z^2) + 64 * b^2`. -/
theorem svdw_rhs_pair_product {R : Type*} [CommRing R]
    (x1 x2 z b : R)
    (hprod : 4 * (x1 * x2) = 1 - z ^ 2)
    (hcube : 4 * (x1 ^ 3 + x2 ^ 3) = -1 - 3 * z ^ 2) :
    64 * (x1 ^ 3 + b) * (x2 ^ 3 + b) = (1 - z ^ 2) ^ 3 - 16 * b * (1 + 3 * z ^ 2) + 64 * b ^ 2 := by
  have h3 : 64 * (x1 * x2) ^ 3 = (1 - z ^ 2) ^ 3 := by
    rw [← hprod]
    ring
  linear_combination h3 + 16 * b * hcube

end ECDLP.R264J0
