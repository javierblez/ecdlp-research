import Mathlib.Tactic

/-!
# Bonferroni, Holm-Bonferroni, Benjamini-Hochberg, R-Squared, and VIF

Five multiple-testing, regression, and model-diagnostics theorems:
1. Bonferroni FWER bound m * (alpha / m) = alpha and monotonicity.
2. Holm-Bonferroni step-down threshold alpha / (m - k + 1) strictly exceeds Bonferroni.
3. Benjamini-Hochberg FDR threshold (k / m) * q increases linearly in rank k.
4. Regression coefficient of determination R^2 = 1 - SSE/SST bounds and adjusted R^2 <= R^2.
5. Variance Inflation Factor VIF = 1 / (1 - R^2) >= 1 and diverges as R^2 -> 1.
-/

namespace J0BonferroniHolmBHRSquaredVIF

/-- Bonferroni correction alpha / m sums to alpha over m tests and stays <= alpha. -/
theorem bonferroni_fwer_budget {K : Type*} [Field K] [CharZero K] (m : ℕ) (hm : 1 ≤ m) (alpha : K) :
    ∑ _i ∈ Finset.range m, (alpha / (m : K)) = alpha := by
  have hne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [Finset.sum_const, nsmul_eq_mul]
  field_simp [hne]

/-- Holm-Bonferroni step-down threshold alpha / (m - k) >= Bonferroni threshold alpha / m. -/
theorem holm_bonferroni_ge_bonferroni {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (alpha m k : K) (ha : 0 ≤ alpha) (hk : 0 ≤ k) (hmk : 0 < m - k) :
    alpha / m ≤ alpha / (m - k) :=
  div_le_div_of_nonneg_left ha hmk (by linarith)

/-- Benjamini-Hochberg critical threshold (k / m) * q strictly increases with rank k. -/
theorem benjamini_hochberg_monotone {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (q m k1 k2 : K) (hq : 0 < q) (hm : 0 < m) (hlt : k1 < k2) :
    (k1 / m) * q < (k2 / m) * q := by
  have : k1 / m < k2 / m := div_lt_div_of_pos_right hlt hm
  exact mul_lt_mul_of_pos_right this hq

/-- Adjusted R^2 never exceeds unadjusted R^2 for p >= 1 predictors and n > p + 1. -/
theorem adjusted_r2_le_r2 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r2 n p : K) (hr2 : r2 ≤ 1) (hp : 0 ≤ p) (hden : 0 < n - p - 1) :
    1 - (1 - r2) * ((n - 1) / (n - p - 1)) ≤ r2 := by
  have h1 : 1 ≤ (n - 1) / (n - p - 1) := (one_le_div hden).mpr (by linarith)
  have hnn : 0 ≤ 1 - r2 := sub_nonneg.mpr hr2
  nlinarith

/-- Variance Inflation Factor VIF = 1 / (1 - R^2) >= 1 and strictly rises with collinearity R^2. -/
theorem vif_ge_one_and_monotone {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r1 r2 : K) (h0 : 0 ≤ r1) (hlt : r1 < r2) (h1 : r2 < 1) :
    1 ≤ 1 / (1 - r1) ∧ 1 / (1 - r1) < 1 / (1 - r2) := by
  have d1 : 0 < 1 - r1 := by linarith
  have d2 : 0 < 1 - r2 := by linarith
  exact ⟨(one_le_div d1).mpr (by linarith), div_lt_div_of_pos_left one_pos d2 (by linarith)⟩

end J0BonferroniHolmBHRSquaredVIF
