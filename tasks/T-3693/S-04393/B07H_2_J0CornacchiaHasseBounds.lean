import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B07H_2

/-- Direct Cornacchia proof of Hasse's bound on `j = 0` curves:
    `4*p = t^2 + 3*y^2` immediately forces `t^2 ≤ 4*p` and `3*y^2 ≤ 4*p`. -/
theorem j0_cornacchia_hasse_bound (p t y : ℤ) (hcm : 4 * p = t ^ 2 + 3 * y ^ 2) :
    t ^ 2 ≤ 4 * p ∧ 3 * y ^ 2 ≤ 4 * p := by
  constructor <;> nlinarith [sq_nonneg t, sq_nonneg y]

/-- Exact curve-times-quadratic-twist product identity on `j = 0`:
    `(p + 1 - t) * (p + 1 + t) = (p - 1)^2 + 3*y^2` whenever `4*p = t^2 + 3*y^2`. -/
theorem j0_curve_twist_product (p t y : ℤ) (hcm : 4 * p = t ^ 2 + 3 * y ^ 2) :
    (p + 1 - t) * (p + 1 + t) = (p - 1) ^ 2 + 3 * y ^ 2 := by
  nlinarith

/-- Strict Hasse positivity of both `#E(F_p) = p + 1 - t` and `#E'(F_p) = p + 1 + t`
    for every `p ≥ 2` with `t^2 ≤ 4*p`. -/
theorem j0_order_strictly_pos (p t : ℤ) (hp : 2 ≤ p) (hhasse : t ^ 2 ≤ 4 * p) :
    0 < p + 1 - t ∧ 0 < p + 1 + t := by
  have hsq : t ^ 2 < (p + 1) ^ 2 := by nlinarith
  constructor <;> nlinarith

end B07H_2
