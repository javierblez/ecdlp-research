import Mathlib.Tactic

namespace ECDLP.R285J0

/-- BLS12 subgroup-order divisibility:
    from `3*p = (x - 1)^2 * (x^4 - x^2 + 1) + 3*x` and `t = x + 1`,
    `3 * (p + 1 - (x + 1)) = (x - 1)^2 * (x^4 - x^2 + 1)`. -/
theorem j0_bls12_order_div {R : Type*} [CommRing R]
    (p x : R)
    (hp : 3 * p = (x - 1) ^ 2 * (x ^ 4 - x ^ 2 + 1) + 3 * x) :
    3 * (p + 1 - (x + 1)) = (x - 1) ^ 2 * (x ^ 4 - x ^ 2 + 1) := by
  linear_combination hp

end ECDLP.R285J0
