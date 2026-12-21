import Mathlib.Tactic.Linarith

/-!
# R172.2: BSGS Space-Time Tradeoff AM-GM Lower Bound
Over `ℤ`, if `n ≤ b * g`, then `4 * n ≤ (b + g)^2`.
-/

theorem bsgs_amgm_query_lower_bound (b g n : ℤ) (hcov : n ≤ b * g) :
    4 * n ≤ (b + g) ^ 2 := by
  have hsq : 0 ≤ (b - g) ^ 2 := sq_nonneg (b - g)
  nlinarith
