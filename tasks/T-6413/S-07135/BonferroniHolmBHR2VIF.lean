import Mathlib.Tactic

/-!
# Bonferroni, Holm-Bonferroni, Benjamini-Hochberg, Adjusted R^2, and VIF

Five multiple-testing and regression-diagnostics theorems:
1. Bonferroni budget sum = alpha.
2. Holm-Bonferroni step-down threshold >= Bonferroni.
3. Benjamini-Hochberg rank-linear monotonicity.
4. Adjusted R^2 <= unadjusted R^2.
5. VIF >= 1 and strictly increasing with R^2.
-/

namespace BonferroniHolmBHR2VIF

theorem bonferroni_sum {K : Type*} [Field K] [CharZero K] (m : ℕ) (hm : 1 ≤ m) (alpha : K) :
    ∑ _i ∈ Finset.range m, (alpha / (m : K)) = alpha := by
  have hne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [Finset.sum_const, nsmul_eq_mul]
  field_simp [hne]

theorem holm_ge_bonferroni {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (alpha m k : K) (ha : 0 ≤ alpha) (hk : 0 ≤ k) (hmk : 0 < m - k) :
    alpha / m ≤ alpha / (m - k) :=
  div_le_div_of_nonneg_left ha hmk (by linarith)

theorem bh_threshold_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q m k1 k2 : K) (hq : 0 < q) (hm : 0 < m) (hlt : k1 < k2) :
    (k1 / m) * q < (k2 / m) * q :=
  mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt hm) hq

theorem adj_r2_le_r2 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r2 n p : K) (hr2 : r2 ≤ 1) (hp : 0 ≤ p) (hden : 0 < n - p - 1) :
    1 - (1 - r2) * ((n - 1) / (n - p - 1)) ≤ r2 := by
  have h1 : 1 ≤ (n - 1) / (n - p - 1) := (one_le_div hden).mpr (by linarith)
  have hnn : 0 ≤ 1 - r2 := sub_nonneg.mpr hr2
  nlinarith

theorem vif_bounds_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r1 r2 : K) (hlt : r1 < r2) (h1 : r2 < 1) (h0 : 0 ≤ r1) :
    1 ≤ 1 / (1 - r1) ∧ 1 / (1 - r1) < 1 / (1 - r2) := by
  have d1 : 0 < 1 - r1 := by linarith
  have d2 : 0 < 1 - r2 := by linarith
  exact ⟨(one_le_div d1).mpr (by linarith), div_lt_div_of_pos_left one_pos d2 (by linarith)⟩

end BonferroniHolmBHR2VIF
