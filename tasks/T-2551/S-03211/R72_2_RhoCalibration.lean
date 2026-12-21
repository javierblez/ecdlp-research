import Mathlib

namespace R72_2_RhoCalibration

/-- Exact rational ordering of Pollard-Rho expected-step constants:
DP birthday constant `sqrt(pi/2)` (`c_dp^2 = pi/2 < 1.58`),
Brent constant (`c_brent = 1.98`, `c_brent^2 = 3.9204`),
Floyd constant (`c_floyd = 3.09`, `c_floyd^2 = 9.5481`). -/
theorem rho_constants_strict_order (r : ℚ) (hr : 0 < r) :
    (158 : ℚ) / 100 * r < ((198 : ℚ) / 100) ^ 2 * r ∧
    ((198 : ℚ) / 100) ^ 2 * r < ((309 : ℚ) / 100) ^ 2 * r := by
  constructor <;> nlinarith

/-- Distinguished-point memory-time tradeoff: for DP density `theta > 0` and base
birthday steps `B > 0`, total steps `B + 1 / theta` decreases as `theta` increases,
while stored table entries `B * theta` increases linearly with `theta`. -/
theorem dp_time_memory_tradeoff (B t1 t2 : ℚ) (hB : 0 < B) (ht1 : 0 < t1) (h12 : t1 ≤ t2) :
    B + 1 / t2 ≤ B + 1 / t1 ∧ B * t1 ≤ B * t2 := by
  constructor
  · have hdiv : 1 / t2 ≤ 1 / t1 := one_div_le_one_div_of_le ht1 h12
    linarith
  · exact mul_le_mul_of_nonneg_left h12 (le_of_lt hB)

/-- Parallel `M`-processor distinguished-point linear speedup identity:
per-processor steps `E_par = B / M + 1 / theta` satisfies `M * E_par = B + M / theta`. -/
theorem dp_parallel_work_identity (B M theta : ℚ) (hM : M ≠ 0) :
    M * (B / M + 1 / theta) = B + M / theta := by
  field_simp [hM]

end R72_2_RhoCalibration
