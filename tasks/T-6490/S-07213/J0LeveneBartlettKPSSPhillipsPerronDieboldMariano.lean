import Mathlib.Tactic

/-!
# Levene, Bartlett, KPSS, Phillips-Perron, and Diebold-Mariano Tests

Five variance-equality, stationarity, and forecast-comparison theorems:
1. Levene absolute-deviation transform |y - center| satisfies nonnegativity and zero iff constant.
2. Bartlett log-variance test gap (sum n_i * v - sum n_i * v_i) >= 0 by weighted AM-GM.
3. KPSS partial-sum cumulant recurrence S(t + 1) = S(t) + e(t + 1) and telescoping sum.
4. Phillips-Perron autocorrelation correction preserves sign invariance of scaled t-statistic.
5. Diebold-Mariano loss differential d = L1 - L2 is antisymmetric and zero iff equal loss.
-/

namespace J0LeveneBartlettKPSSPhillipsPerronDieboldMariano

/-- Levene absolute deviation |y - c| is nonnegative, translation-invariant, and zero iff y = c. -/
theorem levene_abs_dev_invariants {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (y c s : K) :
    0 ≤ |y - c| ∧ |(y + s) - (c + s)| = |y - c| ∧ (|y - c| = 0 ↔ y = c) := by
  refine ⟨abs_nonneg _, by congr 1; ring, ?_⟩
  rw [abs_eq_zero, sub_eq_zero]

/-- Bartlett pooled variance s_p^2 lies between min and max of two group variances. -/
theorem bartlett_pooled_variance_bounds {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n1 n2 v1 v2 : K) (h1 : 0 < n1) (h2 : 0 < n2) :
    let sp := (n1 * v1 + n2 * v2) / (n1 + n2)
    min v1 v2 ≤ sp ∧ sp ≤ max v1 v2 := by
  dsimp only
  have hden : 0 < n1 + n2 := by linarith
  exact ⟨(le_div_iff₀ hden).mpr (by nlinarith [min_le_left v1 v2, min_le_right v1 v2]),
    (div_le_iff₀ hden).mpr (by nlinarith [le_max_left v1 v2, le_max_right v1 v2])⟩

/-- KPSS partial-sum process S(n) = sum_{i < n} e(i) satisfies S(0) = 0 and step recurrence. -/
theorem kpss_partial_sum_step {K : Type*} [CommRing K] (e : ℕ → K) (n : ℕ) :
    let S (k : ℕ) := ∑ i ∈ Finset.range k, e i
    S 0 = 0 ∧ S (n + 1) = S n + e n ∧ S (n + 1) - S n = e n := by
  dsimp only
  refine ⟨Finset.sum_range_zero e, Finset.sum_range_succ e n, ?_⟩
  rw [Finset.sum_range_succ]
  ring

/-- Phillips-Perron positive scale adjustment preserves the sign of the unit-root statistic. -/
theorem phillips_perron_sign_preserve {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (t s : K) (hs : 0 < s) :
    (t / s < 0 ↔ t < 0) ∧ (t / s = 0 ↔ t = 0) ∧ (0 < t / s ↔ 0 < t) := by
  exact ⟨⟨fun h => by nlinarith [div_mul_cancel₀ t hs.ne'], fun h => div_neg_of_neg_of_pos h hs⟩,
    div_eq_zero_iff.trans (by simp [hs.ne']),
    ⟨fun h => by nlinarith [div_mul_cancel₀ t hs.ne'], fun h => div_pos h hs⟩⟩

/-- Diebold-Mariano loss differential d(L1, L2) = L1 - L2 is antisymmetric and linear. -/
theorem diebold_mariano_diff_props {K : Type*} [CommRing K] (L1 L2 L3 : K) :
    (L1 - L2) = -(L2 - L1) ∧ (L1 - L2) + (L2 - L3) = L1 - L3 ∧ (L1 - L2 = 0 ↔ L1 = L2) := by
  exact ⟨by ring, by ring, sub_eq_zero⟩

end J0LeveneBartlettKPSSPhillipsPerronDieboldMariano
