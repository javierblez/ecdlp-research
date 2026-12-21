import Mathlib

namespace R117_2_KangarooOpt

/-- Exact Pollard-Kangaroo AM-GM lower bound for mean jump size `m > 0` on interval width `W`:
`4 * W ≤ (W / (2 * m) + 2 * m)^2`, attained at the optimal mean jump `m = sqrt(W) / 2`
giving expected work `2 * sqrt(W)`. -/
theorem kangaroo_mean_jump_am_gm (W m : ℚ) (hm : 0 < m) :
    4 * W ≤ (W / (2 * m) + 2 * m) ^ 2 := by
  have hmne : (2 * m) ≠ 0 := by linarith
  have hsq : 0 ≤ (W / (2 * m) - 2 * m) ^ 2 := sq_nonneg _
  have hprod : (W / (2 * m)) * (2 * m) = W := div_mul_cancel₀ W hmne
  nlinarith

/-- Full-interval specialization: when `W = r`, Pollard-Kangaroo requires at least
`2 * sqrt(r)` expected steps (`4 * r ≤ T^2`). -/
theorem kangaroo_full_group_lower_bound (r m : ℚ) (hm : 0 < m) :
    4 * r ≤ (r / (2 * m) + 2 * m) ^ 2 :=
  kangaroo_mean_jump_am_gm r m hm

end R117_2_KangarooOpt
