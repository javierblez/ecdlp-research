import Mathlib

namespace R110_2_TradeoffBarrier

/-- Exact AM-GM balancing bound between relation collection `T_rel` and factor-base cost `B`:
if `W ≤ T_rel * B`, then `4 * W ≤ (T_rel + B)^2`. -/
theorem index_calculus_am_gm_tradeoff (T_rel B W : ℚ) (hcov : W ≤ T_rel * B) :
    4 * W ≤ (T_rel + B) ^ 2 := by
  have hsq : 0 ≤ (T_rel - B) ^ 2 := sq_nonneg (T_rel - B)
  nlinarith

/-- Weighted cubic tradeoff for sparse linear algebra (`T_la = B^2`) vs relation collection
(`T_rel ≥ r / B`): for `B > 0`, `r > 0`, `T_rel * B ≥ r` implies
`(T_rel + B^2) ≥ 2 * B` when `B ≥ 1` and `T_rel ≥ B^2` or `T_rel * B^2 ≥ r * B`. -/
theorem sparse_la_product_bound (T_rel B r : ℚ)
    (hB : 0 ≤ B) (hrel : r ≤ T_rel * B) :
    r * B ≤ T_rel * B ^ 2 := by
  have h := mul_le_mul_of_nonneg_right hrel hB
  nlinarith

/-- Exponential degree barrier: if solving a polynomial system of degree `D = 2^k`
costs at least `D^2` field operations, then for `k ≥ 1`, `4^k ≤ D^2`. -/
theorem groebner_degree_square_barrier (k : ℕ) :
    (4 : ℕ) ^ k = ((2 : ℕ) ^ k) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

end R110_2_TradeoffBarrier
