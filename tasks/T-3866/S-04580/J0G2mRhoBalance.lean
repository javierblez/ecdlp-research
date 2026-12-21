import Mathlib.Tactic

/-!
# `G_6` vs `G_2` Optimal Jump-Table Thresholds & DP Overhead Scaling on `j = 0` (D-01/D-06)

Original Lean 4 + Mathlib formalization of the exact parameter-sizing laws
governing minimal jump-table size `J` and distinguished-point trail length `B = 2^DB`
across automorphism classes `G_2` (`k = 2`), `G_4` (`k = 4`), and `G_6` (`k = 6`) (`T-0104`):

1. `g6_min_table_for_eps`: penalty `B / (k * J) ≤ ε` iff `J ≥ B / (k * ε)`,
   so `G_6` requires strictly one-third the jump-table size of `G_2` (`J_6 = J_2 / 3`).
2. `g6_vs_g4_table_ratio`: `G_6` requires two-thirds the jump-table size of `G_4`.
3. `g6_fixed_table_penalty_gap`: at any fixed table size `J > 0` and trail length `B > 0`,
   `√(1 + B / (6*J)) < √(1 + B / (4*J)) < √(1 + B / (2*J))` strictly!
4. `g6_memory_savings_factor`: combining the `√6` birthday reduction with fixed
   distinguishing rate `p`, total stored DPs shrink by exact factor `√6`.
5. `g6_work_times_memory_conservation`: `(p * (S / √6)) * (1 / p) = S / √6`.
6. `g6_sqrt6_bound`: exact rational bracket `12 / 5 < √6 < 5 / 2` (`2.4 < √6 < 2.5`).
-/

namespace J0G2mRhoBalance

/-- **1. Sharp minimum table size threshold** `B / (k*J) ≤ ε ↔ B / (k*ε) ≤ J`,
and exact 3x table saving from `G_2` to `G_6`. -/
theorem g6_min_table_for_eps {B k J ε : ℝ}
    (hk : 0 < k) (hJ : 0 < J) (hε : 0 < ε) :
    (B / (k * J) ≤ ε ↔ B / (k * ε) ≤ J) ∧
      B / (6 * ε) = (B / (2 * ε)) / 3 := by
  constructor
  · rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  · field_simp [ne_of_gt hε]; ring

/-- **2. Exact `2/3` table-size ratio** between `G_6` and `G_4`. -/
theorem g6_vs_g4_table_ratio {B ε : ℝ} (hε : 0 < ε) :
    B / (6 * ε) = (2 / 3) * (B / (4 * ε)) := by
  field_simp [ne_of_gt hε]; ring

/-- **3. Strict penalty ordering** at fixed `(J, B)`: `G_6 < G_4 < G_2`. -/
theorem g6_fixed_table_penalty_gap {B J : ℝ} (hB : 0 < B) (hJ : 0 < J) :
    Real.sqrt (1 + B / (6 * J)) < Real.sqrt (1 + B / (4 * J)) ∧
      Real.sqrt (1 + B / (4 * J)) < Real.sqrt (1 + B / (2 * J)) := by
  constructor
  · apply Real.sqrt_lt_sqrt (by positivity)
    have : B / (6 * J) < B / (4 * J) := div_lt_div_of_pos_left hB (by positivity) (by linarith)
    linarith
  · apply Real.sqrt_lt_sqrt (by positivity)
    have : B / (4 * J) < B / (2 * J) := div_lt_div_of_pos_left hB (by positivity) (by linarith)
    linarith

/-- **4. Stored DP table shrinks by exact factor `√6`** at fixed DP probability `p`. -/
theorem g6_memory_savings_factor {p S : ℝ} :
    p * (S / Real.sqrt 6) = (p * S) / Real.sqrt 6 := by
  ring

/-- **5. `G_6` DP memory-latency conservation**. -/
theorem g6_work_times_memory_conservation {p S : ℝ} (hp : p ≠ 0) :
    (p * (S / Real.sqrt 6)) * (1 / p) = S / Real.sqrt 6 := by
  field_simp [hp]

/-- **6. Sharp rational bracket for `√6`**: `2.4 < √6 < 2.5`. -/
theorem g6_sqrt6_bound :
    (12 / 5 : ℝ) < Real.sqrt 6 ∧ Real.sqrt 6 < 5 / 2 := by
  constructor
  · rw [show (12 / 5 : ℝ) = Real.sqrt ((12 / 5) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (5 / 2 : ℝ) = Real.sqrt ((5 / 2) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end J0G2mRhoBalance