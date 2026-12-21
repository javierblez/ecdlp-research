import Mathlib.Tactic

/-!
# Universal `G_{2m}` DP Pollard-Rho Escape-Penalty and Phase-Transition Laws (D-01/D-06)

Original Lean 4 + Mathlib formalization of the exact analytical laws for
non-confluent vs confluent history-avoiding distinguished-point (DP) Pollard rho
on curves with automorphism group `|G| ∈ {2, 4, 6}` and `J` r-adding steps:

1. `escape_hazard_scaling`: `p_e(k, J) = 1 / (k * J)` halves whenever `J` doubles
   and divides by `m` when passing from `G_2` (`k = 2`) to `G_{2m}` (`k = 2 * m`).
2. `nonconfluent_penalty_factor`: for `k, J, B > 0`, the ratio of the non-confluent
   DP complexity law `√(π / (2*k)) * √(1 + B / (k*J))` to the confluent baseline
   `√(π / (2*k))` equals `√(1 + B / (k*J))` identically.
3. `nonconfluent_strictly_worse`: for every `k, J, B > 0`,
   `1 < √(1 + B / (k * J))` (any positive non-confluent escape hazard strictly
   degrades DP trail merging).
4. `penalty_monotone_in_J`: increasing `J` (`0 < J1 ≤ J2`) strictly lowers or
   preserves the penalty ratio at fixed `k, B > 0`.
5. `penalty_monotone_in_B`: increasing the DP trail length `B = 2^DB` (`0 < B1 ≤ B2`)
   monotonically amplifies the penalty ratio.
6. `penalty_exact_ratio_at_s`: whenever `B = k * J * s` (`s ≥ 0`), the penalty ratio
   equals `√(1 + s)` (e.g., `s = 63` gives exact `8x` slowdown; `s = 3` gives `2x`).
-/

namespace G2mEscapePhaseLaw

/-- **1. Escape-hazard scaling law** `p_e(k, J) = 1 / (k * J)`. -/
theorem escape_hazard_scaling {k J m : ℝ} (hk : k ≠ 0) (hJ : J ≠ 0) (hm : m ≠ 0) :
    1 / (k * (2 * J)) = (1 / (k * J)) / 2 ∧
      1 / ((2 * m) * J) = (1 / (2 * J)) / m := by
  constructor <;> field_simp [hk, hJ, hm]

/-- **2. Exact non-confluent DP penalty ratio** equals `√(1 + B / (k * J))`. -/
theorem nonconfluent_penalty_factor {k J B : ℝ} (hk : 0 < k) (hJ : 0 < J) (hB : 0 ≤ B) :
    (Real.sqrt (Real.pi / (2 * k)) * Real.sqrt (1 + B / (k * J))) /
        Real.sqrt (Real.pi / (2 * k)) =
      Real.sqrt (1 + B / (k * J)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hne : Real.sqrt (Real.pi / (2 * k)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp [hne]

/-- **3. Strict degradation under any positive non-confluent escape hazard**. -/
theorem nonconfluent_strictly_worse {k J B : ℝ} (hk : 0 < k) (hJ : 0 < J) (hB : 0 < B) :
    1 < Real.sqrt (1 + B / (k * J)) := by
  have hpos : 0 < B / (k * J) := by positivity
  calc (1 : ℝ) = Real.sqrt 1 := by norm_num
    _ < Real.sqrt (1 + B / (k * J)) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)

/-- **4. Monotonicity in table size `J`**: larger `J` reduces the penalty ratio. -/
theorem penalty_monotone_in_J {k J1 J2 B : ℝ}
    (hk : 0 < k) (hJ1 : 0 < J1) (hJ : J1 ≤ J2) (hB : 0 ≤ B) :
    Real.sqrt (1 + B / (k * J2)) ≤ Real.sqrt (1 + B / (k * J1)) := by
  apply Real.sqrt_le_sqrt
  have hmul : k * J1 ≤ k * J2 := mul_le_mul_of_nonneg_left hJ (le_of_lt hk)
  have hdiv : B / (k * J2) ≤ B / (k * J1) := div_le_div_of_nonneg_left hB (by positivity) hmul
  linarith

/-- **5. Monotonicity in DP interval `B = 2^DB`**: deeper DP trails amplify the penalty. -/
theorem penalty_monotone_in_B {k J B1 B2 : ℝ}
    (hk : 0 < k) (hJ : 0 < J) (hB : B1 ≤ B2) :
    Real.sqrt (1 + B1 / (k * J)) ≤ Real.sqrt (1 + B2 / (k * J)) := by
  apply Real.sqrt_le_sqrt
  have hdiv : B1 / (k * J) ≤ B2 / (k * J) := div_le_div_of_nonneg_right hB (by positivity)
  linarith

/-- **6. Exact closed-form penalty when `B = k * J * s`**. -/
theorem penalty_exact_ratio_at_s {k J s : ℝ} (hk : k ≠ 0) (hJ : J ≠ 0) :
    Real.sqrt (1 + (k * J * s) / (k * J)) = Real.sqrt (1 + s) := by
  congr 1
  field_simp [hk, hJ]

end G2mEscapePhaseLaw
